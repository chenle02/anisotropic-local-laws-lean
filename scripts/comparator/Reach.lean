import AnisotropicLocalLaws

/-! Lists every library constant that the types of the claimed declarations use, with its source lines. -/

open Lean Elab Command
def rootOK (m : Name) : Bool := (`AnisotropicLocalLaws).isPrefixOf m
run_cmd do
  let env ← getEnv
  let decls := (← IO.FS.lines ".lake/claims.txt").filter (· ≠ "")
  let modOf (n : Name) : Name := ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous
  let mut seen : NameSet := {}
  let mut todo : List (Name × Name) := []
  let mut out : Array String := #[]
  for l in decls do
    let n := l.trimAscii.toString.toName
    let some c := env.find? n | out := out.push s!"MISSING {l}"; continue
    match c with
    | .thmInfo _ => for u in c.type.getUsedConstants do todo := (u, n) :: todo
    | _ => todo := (n, n) :: todo
  let rangeOf (n : Name) : CommandElabM (Nat × Nat) := do
    match ← findDeclarationRanges? n with
    | some r => return (r.range.pos.line, r.range.endPos.line)
    | none => return (0, 0)
  for l in decls do
    let n := l.trimAscii.toString.toName
    if let some (.thmInfo _) := env.find? n then
      let r ← rangeOf n
      out := out.push s!"claim\t{n}\t{modOf n}\t{r.1}\t{r.2}\t"
  while !todo.isEmpty do
    let (n, parent) := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let m := modOf n
    unless rootOK m do continue
    let some c := env.find? n | continue
    -- a shared proof `X._proof_k` is made by `X`, so `X` is needed too
    if n.isInternalDetail then
      let mut p := n
      while p.isInternalDetail do p := p.getPrefix
      if env.contains p && !seen.contains p then todo := (p, n) :: todo
    let kind := match c with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
    let rng := (← findDeclarationRanges? n).map fun (r : DeclarationRanges) => (r.range.pos.line, r.range.endPos.line)
    out := out.push s!"{kind}\t{n}\t{m}\t{rng.map (·.1) |>.getD 0}\t{rng.map (·.2) |>.getD 0}\t{parent}"
    let mut us := c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then us := us ++ v.getUsedConstants
    if let .inductInfo i := c then us := us ++ i.ctors.toArray
    if let .ctorInfo i := c then us := us.push i.induct
    if let .recInfo i := c then us := us.push i.getMajorInduct
    for u in us do unless seen.contains u do todo := (u, n) :: todo
  IO.FS.writeFile ".lake/reach.tsv" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"{out.size}"
