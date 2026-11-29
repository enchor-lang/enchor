import Choreff
-- Dead-code report: `lake env lean scripts/Reach.lean` (from formal/) writes
-- unreached.tsv (every user declaration the roots do not reach) and maximal.tsv
-- (those no other declaration uses).  Keep `rootShort` in sync with Choreff/Results.lean.
open Lean Meta Elab Command

/-- Root names, matched as a suffix of the full name (`ChoreoStep.preservation`). -/
def rootShort : List String :=
  ["TypedEC.fill_typed", "TypedC.decompose_fill",
   "ChoreoStep.preservation", "TypedC.progress", "TypedC.progress_eff",
   "ProcRed.preservation", "ProcStep.preservation",
   "ProjCExp.modularity", "proj_type_preservation", "proj_wfProcDefs", "proj_wfEffSigs",
   "projection_normal",
   "projection_completeness", "projection_soundness",
   "Prophecy.completeness", "Prophecy.soundness",
   -- back the paper's claim that an outside observer's merged clauses form an offer
   "MergeExp.observer_ne_bot",
   "weak_bisim_complete", "weak_bisim_sound", "deadlock_freedom",
   -- stated in the submitted paper draft; under review
   "exists_normalForm", "exists_commuteNF", "NormalForm.unique_decomp"]

/-- Modules all of whose theorems are roots (the examples). -/
def rootModules : List Name := [`Choreff.Examples.Tightness]

def isChoreff (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Choreff
  | none => false

/-- Neighbours: used constants, plus inductive ↔ constructors, structure ↔ projections. -/
def nbrs (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut out := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v => out := out ++ v.ctors.toArray
  | .ctorInfo v => out := out.push v.induct
  | _ => pure ()
  if let some si := getStructureInfo? env n then
    out := out ++ si.fieldInfo.map (·.projFn)
  -- equation lemmas / aux decls named under `n` (e.g. `n.proof_1`, `n.match_1`)
  return out

elab "#reach" : command => do
  let env ← getEnv
  let all := env.constants.toList.map (·.1) |>.filter (isChoreff env)
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
  let userName (n : Name) : Name := (privateToUserName? n).getD n
  let roots := all.filter fun n =>
    rootShort.any fun r => (userName n).toString.endsWith ("." ++ r) ||
    (rootModules.contains (modOf n) && (env.find? n matches some (.thmInfo _)))
  logInfo m!"roots found: {roots}"
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for m in nbrs env n do
      if !seen.contains m then stack := stack.push m
  -- user-facing unreached decls: have a declaration range, not internal, not a ctor
  let mut lines : Array String := #[]
  for n in all do
    if seen.contains n || (userName n).isInternalDetail then continue
    let some ci := env.find? n | continue
    if ci matches .ctorInfo _ then continue
    let some rng ← findDeclarationRanges? n | continue
    let some mi := env.getModuleIdxFor? n | continue
    -- auto-generated (recOn, casesOn, noConfusion, ctor `.elim`, ...): same position as its parent
    if let some prng ← findDeclarationRanges? n.getPrefix then
      if prng.range.pos == rng.range.pos then continue
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind"
      | .opaqueInfo _ => "opq" | .axiomInfo _ => "ax" | _ => "other"
    -- is it used by some other (unreached) Choreff decl? (to find maximal dead trees)
    let r := rng.range
    lines := lines.push s!"{env.header.moduleNames[mi.toNat]!}\t{r.pos.line}\t{kind}\t{userName n}\t{r.pos.column}\t{r.endPos.line}\t{r.endPos.column}"
  IO.FS.writeFile "unreached.tsv" (String.intercalate "\n" lines.toList)
  -- usage counts among *all* Choreff decls, to identify maximal dead nodes
  let mut used : NameSet := {}
  for n in all do
    for m in nbrs env n do
      if m != n then used := used.insert m
  let maximal := lines.filter fun l =>
    let n := (l.splitOn "\t")[3]!.toName
    !used.contains n
  IO.FS.writeFile "maximal.tsv" (String.intercalate "\n" maximal.toList)
  logInfo m!"total {all.length}, reached {seen.size}, unreached user decls {lines.size}, maximal {maximal.size}"

#reach
