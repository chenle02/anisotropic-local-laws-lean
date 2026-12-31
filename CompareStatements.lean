import Lean

/-! # Direct comparison of the Challenge with the library

Loads `Challenge` and `AnisotropicLocalLaws` as two separate environments. For every theorem listed in
`comparator.json` it checks that both state exactly the same type, and that every constant of this
package reachable from that type is the same declaration on both sides: same kind, universe
parameters, type and value. Usage: `lake env lean --run CompareStatements.lean`.
-/

open Lean

def modOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous

/-- The parts of a declaration that must agree. -/
def same (a b : ConstantInfo) : Option String :=
  if a.levelParams != b.levelParams then some "universe parameters"
  else if a.type != b.type then some "type"
  else match a, b with
    | .defnInfo x, .defnInfo y =>
      if x.value != y.value then some "value" else if x.safety != y.safety then some "safety" else none
    | .thmInfo x, .thmInfo y => if x.value != y.value then some "proof" else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors != y.ctors || x.numParams != y.numParams || x.numIndices != y.numIndices || x.all != y.all
      then some "inductive data" else none
    | .ctorInfo x, .ctorInfo y =>
      if x.induct != y.induct || x.cidx != y.cidx || x.numParams != y.numParams || x.numFields != y.numFields
      then some "constructor data" else none
    | .recInfo x, .recInfo y => if x.rules != y.rules then some "recursor rules" else none
    | .opaqueInfo x, .opaqueInfo y => if x.value != y.value then some "value" else none
    | _, _ => some "kind"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let lib ← importModules #[{ module := `AnisotropicLocalLaws }] {}
  let ch ← importModules #[{ module := `Challenge }] {}
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let bad ← IO.mkRef (0 : Nat)
  let say (s : String) : IO Unit := do bad.modify (· + 1); IO.println s!"PROBLEM {s}"
  let listed : NameSet := names.foldl (fun s n => s.insert n.toName) {}
  for m in ch.header.moduleNames do
    if (`AnisotropicLocalLaws).isPrefixOf m || m == `Solution then say s!"the Challenge loads {m}"
  let own (n : Name) : Bool := modOf ch n == `Challenge || modOf ch n == `ChallengeDefs
    || (`AnisotropicLocalLaws).isPrefixOf (modOf lib n)
  let mut todo : Array Name := #[]
  for n in listed do
    match ch.find? n, lib.find? n with
    | some (.thmInfo a), some (.thmInfo b) =>
      if a.levelParams != b.levelParams || a.type != b.type then say s!"statement differs: {n}"
      unless a.value.getUsedConstants.contains ``sorryAx do say s!"not left open in the Challenge: {n}"
      todo := todo ++ a.type.getUsedConstants ++ b.type.getUsedConstants
    | _, _ => say s!"not a theorem on both sides: {n}"
  let mut seen : NameSet := {}
  let mut count := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !own n then continue
    seen := seen.insert n
    count := count + 1
    if listed.contains n then say s!"a statement uses the listed theorem {n}"
    match ch.find? n, lib.find? n with
    | some a, some b =>
      if let some why := same a b then say s!"{n}: {why}"
      for c in #[a, b] do
        todo := todo ++ c.type.getUsedConstants
        if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
        if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
        if let .ctorInfo i := c then todo := todo.push i.induct
    | some _, none => say s!"{n}: not in the library"
    | none, _ => say s!"{n}: not in the Challenge"
  let k ← bad.get
  IO.println s!"compared {listed.size} statements and {count} constants they use, {k} problem(s)"
  return if k == 0 then 0 else 1
