#!/usr/bin/env python3
"""Write ChallengeDefs.lean and Challenge.lean from the library sources.

Run from the package root, after `lake build AnisotropicLocalLaws`:

    python3 scripts/comparator/generate.py --list          # writes .lake/claims.txt
    lake env lean scripts/comparator/Reach.lean            # writes .lake/reach.tsv
    python3 scripts/comparator/generate.py                 # writes the Challenge files

ChallengeDefs.lean holds every definition the compared statements use and Challenge.lean the
statements themselves, each copied from its library file inside the same namespace, opens and
variables. Names are the library's own, so the comparator compares them with the library directly.
"""
import collections, functools, json, pathlib, re, shutil, sys

import yaml

START = re.compile(r"(@\[|/--|/-|--|(noncomputable |private |protected |nonrec |partial )*"
                   r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|example|open|end|section|"
                   r"namespace|variable|universe|omit|include|set_option|attribute|import|local|scoped|"
                   r"notation|irreducible_def|public|module|run_cmd|macro|syntax)\b|#)")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|nonrec|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\b", re.M)


# `import Mathlib` offers an instance that the library file does not import. Without this line the
# statement would contain another proof that multiplication of complex numbers is continuous.
BEFORE = {"AnisotropicLocalLaws.J_hasDerivAt_z": "attribute [-instance] PolynormableSpace.continuousSMul in\n"}


def chunks(text):
    """Top-level commands as (first line, last line, text); a doc comment, an attribute and a
    command ending in `in` belong to the command that follows."""
    lines, out, cur, depth, glue = text.split("\n"), [], [], 0, False
    for no, line in enumerate(lines, 1):
        if depth == 0 and line and not line[0].isspace() and START.match(line) and cur and not glue:
            out.append((cur[0][0], cur[-1][0], "\n".join(l for _, l in cur)))
            cur = []
        cur.append((no, line))
        before = depth
        depth += len(re.findall(r"/-", line)) - len(re.findall(r"-/", line))
        if line.strip():
            body = "\n".join(l for _, l in cur)
            code = re.sub(r"/-.*?-/", "", body, flags=re.S).strip()
            doc = body.lstrip().startswith("/--")
            glue = depth == 0 and ((not code and doc) or re.search(r"(^|\s)in$", code) is not None
                                   and re.match(r"(omit|open|set_option|include|variable|attribute)\b", code.split("\n")[-1]) is not None
                                   or re.fullmatch(r"@\[[^\]]*\]", code) is not None)
    if cur:
        out.append((cur[0][0], cur[-1][0], "\n".join(l for _, l in cur)))
    return out


def cut_proof(text):
    """The statement part of a theorem: everything before its top-level `:=` or `where`."""
    m = DECL.search(re.sub(r"/-.*?-/", lambda k: re.sub(r"[^\n]", " ", k[0]), text, flags=re.S))
    i, depth = m.end(), 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and re.match(r"\swhere\s", text[i:i + 7]):
            return text[:i].rstrip()
        elif text.startswith(":=", i) and depth == 0:
            line = text[text.rfind("\n", 0, i) + 1:i]
            if not re.search(r"\b(let|letI|haveI|have)\b[^;]*$", line):
                return text[:i].rstrip()
        i += 1
    raise SystemExit("no proof found in\n" + text)


def order(mods, root):
    seen, out = set(), []
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        f = root / (m.replace(".", "/") + ".lean")
        for d in re.findall(r"^import (AnisotropicLocalLaws\S*)", f.read_text(), re.M):
            visit(d)
        out.append(m)
    visit("AnisotropicLocalLaws")
    return [m for m in out if m in mods]


@functools.cache
def imported(module, root):
    """The project modules that a module imports, directly or not."""
    seen, todo = set(), [module]
    while todo:
        f = root / (todo.pop().replace(".", "/") + ".lean")
        for d in re.findall(r"^import (AnisotropicLocalLaws\S*)", f.read_text(), re.M):
            if d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def render(module, root, keep, stated, known):
    """The part of one module that is kept: its context commands and the wanted declarations."""
    parts, stack = [], [[]]
    for first, last, text in chunks((root / (module.replace(".", "/") + ".lean")).read_text()):
        text = text.rstrip()
        code = re.sub(r"/-.*?-/", "", text, flags=re.S).strip()
        word = code.split()[0] if code.split() else ""
        if not code or word in ("import", "example", "#print", "#check") or code.startswith("--"):
            continue
        if re.match(r"(noncomputable )?section\b|namespace\b", code):
            stack.append([text, []])
        elif word == "end":
            head, body = stack.pop()
            target = stack[-1][1] if len(stack) > 1 else stack[0]
            if any(k == "decl" for k, _ in body):
                target.append(("decl", "\n\n".join([head] + [t for _, t in body] + [text])))
        else:
            target = stack[-1][1] if len(stack) > 1 else stack[0]
            if DECL.search(code) and not re.match(r"(open|variable|universe|local notation)\b.*(?<! in)$", code.split("\n")[0]):
                hits = [n for n, a, b in keep.get(module, ()) if a <= last and b >= first]
                say = [n for n, a, b in stated.get(module, ()) if a <= last and b >= first]
                if say:
                    target.append(("decl", "".join(BEFORE.get(n, "") for n in say) + cut_proof(text) + " := by\n  sorry"))
                elif hits:
                    target.append(("decl", text))
            elif word == "attribute":
                names = re.sub(r"^attribute\s*\[[^\]]*\]", "", code).split()
                names = [n for n in names if any(k == n or k.endswith("." + n) or k.endswith("." + n.rsplit(".", 1)[0])
                                                 for k in known)]
                if names:
                    target.append(("ctx", re.match(r"attribute\s*\[[^\]]*\]", code)[0] + " " + " ".join(names)))
            elif "notation" in code.split("\n")[0]:
                used = code.split("=>")[-1].strip()
                if any(k.endswith(used) for k in known):
                    target.append(("ctx", text))
            elif not (word == "set_option" and "maxHeartbeats" in code):
                target.append(("ctx", text))
    while len(stack) > 1:  # a section left open at the end of the file
        head, body = stack.pop()
        target = stack[-1][1] if len(stack) > 1 else stack[0]
        if any(k == "decl" for k, _ in body):
            target.append(("decl", "\n\n".join([head] + [t for _, t in body] + ["end"])))
    if not any(k == "decl" for k, _ in stack[0]):
        return None
    return "\n\n".join(t for _, t in stack[0])


def main():
    root = pathlib.Path(".")
    claims = [c for c in yaml.safe_load((root / "claims.yaml").read_text())["claims"]]
    if sys.argv[1:] == ["--list"]:
        (root / ".lake" / "claims.txt").write_text("\n".join(c["decl"] for c in claims) + "\n")
        return
    theorems = {c["decl"] for c in claims if c["kind"] in ("theorem", "lemma")}
    keep, stated = collections.defaultdict(list), collections.defaultdict(list)
    known, ranged, mods = set(), set(), set()
    for row in (root / ".lake" / "reach.tsv").read_text().splitlines():
        kind, name, module, a, b = row.split("\t")[:5]
        known.add(name)
        if a == "0":
            continue
        ranged.add(name)
        mods.add(module)
        (stated if kind == "claim" else keep)[module].append((name, int(a), int(b)))
    got = {n for v in stated.values() for n, _, _ in v}
    if got != theorems:
        raise SystemExit(f"claims without a source range: {sorted(theorems - got)[:5]}")
    mods = order(mods, root)
    claimed = {n for v in stated.values() for n, _, _ in v}
    def spaces(names):
        return {".".join(n.split(".")[:i]) for n in names for i in range(1, n.count(".") + 1)}

    def fix(text, namespaces):
        """Drop from `open` lines the project namespaces that the copy does not declare."""
        def one(m):
            names = [w for w in m[2].split() if not (is_project(w) and not present(w, namespaces))]
            return m[1] + " ".join(names) if names else ""
        def picked(m):
            names = [w for w in m[2].split() if any(n.endswith(m[1] + "." + w) for n in ranged)]
            return f"open {m[1]} ({' '.join(names)})" if names else ""
        text = re.sub(r"^open (\S+) \(([^)]*)\)$", picked, text, flags=re.M)
        text = re.sub(r"^(open (?:scoped )?)([A-Z][\w.' ]*)$", one, text, flags=re.M)
        return re.sub(r"\n{3,}", "\n\n", text)

    project = {n for f in (root / "AnisotropicLocalLaws").rglob("*.lean")
               for n in re.findall(r"^namespace (\S+)", f.read_text(), re.M)}
    def is_project(w):
        return any(p == w or p.endswith("." + w) for p in project) and w not in ("Matrix", "Real", "Complex")
    def present(w, namespaces):
        return any(p == w or p.endswith("." + w) for p in namespaces)

    defs = {m: p for m in mods if (p := render(m, root, keep, {}, known))}
    thms = {m: f"section -- {m}\n\n{p}\n\nend" for m in mods if (p := render(m, root, {}, stated, known))}
    short = lambda m: "ChallengeDefs." + m.removeprefix("AnisotropicLocalLaws.")
    shutil.rmtree(root / "ChallengeDefs", ignore_errors=True)
    for m, d in defs.items():
        every = {k for k in imported(m, root) if k in defs}
        used = sorted(short(k) for k in every if not any(k in imported(j, root) for j in every))
        f = root / (short(m).replace(".", "/") + ".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text("\n".join(["import Mathlib"] + ["import " + k for k in used]) + "\n\n" + DEFS_HEAD.format(m)
                     + fix(d, spaces(ranged - claimed)) + "\n")
    (root / "ChallengeDefs.lean").write_text("\n".join("import " + short(m) for m in sorted(defs)) + UMBRELLA)
    (root / "Challenge.lean").write_text(THMS_HEAD + "\n\n".join(fix(t, spaces(ranged)) for t in thms.values()) + "\n")
    cfg = json.loads((root / "comparator.json").read_text())
    names = [c["decl"] for c in claims if c["decl"] in theorems]
    cfg["theorem_names"] = names
    (root / "comparator.json").write_text(json.dumps(cfg, indent=2) + "\n")
    print(len(defs), "modules with definitions,", len(thms), "with statements,", len(names), "theorems")


DEFS_HEAD = """/-! Definitions copied from `{}` by `scripts/comparator/generate.py`. -/

"""
UMBRELLA = """

/-! # Definitions used by the compared statements

Generated by `scripts/comparator/generate.py`. Each file under `ChallengeDefs/` holds the definitions
copied from the library file of the same name, under the library's own names. None of them imports
the library.
-/
"""
THMS_HEAD = """import ChallengeDefs

/-! # The compared statements

Generated by `scripts/comparator/generate.py`: every theorem listed in `claims.yaml`, stated without
its proof. The comparator checks that the library proves exactly these statements.
-/

"""
if __name__ == "__main__":
    main()
