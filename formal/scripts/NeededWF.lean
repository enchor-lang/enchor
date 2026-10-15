import Choreff
-- Which well-formedness hypotheses (`WFEffSigs` / `WFProcDefs`, Choreo or Network) does each
-- declaration really need?  `lake env lean scripts/NeededWF.lean` (from formal/).
--
-- A WF argument of a declaration is *needed* if its proof term (or a later binder's type)
-- uses it other than as an argument passed to an *unneeded* WF position of another
-- declaration.  Computed as a greatest fixpoint: start with every WF argument unneeded,
-- mark needed what is used, repeat until stable.  Uses through recursors, `match` and
-- structural recursion count as needed (conservative).
open Lean Meta Elab Command

def wfHeads : List Name :=
  [``Choreff.Choreo.WFEffSigs, ``Choreff.Choreo.WFProcDefs,
   ``Choreff.Network.WFEffSigs, ``Choreff.Network.WFProcDefs]

/-- Positions (in the full binder telescope) of WF arguments of a declaration's type. -/
def wfPositions (ty : Expr) : MetaM (Array Nat) :=
  forallTelescope ty fun xs _ => do
    let mut out := #[]
    for i in [0:xs.size] do
      let t ← whnfR (← inferType xs[i]!)
      if let some c := t.getAppFn.constName? then
        if wfHeads.contains c then out := out.push i
    return out

/-- Does `e` use the fvar `x`, ignoring arguments at unneeded WF positions of callees? -/
partial def usesFVar (unneeded : Std.HashMap Name (Array Nat)) (x : FVarId) (e : Expr) : Bool :=
  if !e.containsFVar x then false else
  match e with
  | .fvar y => y == x
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let skip : Array Nat := match f.constName? with
      | some c => unneeded.getD c #[]
      | none => #[]
    (usesFVar unneeded x f) || (Id.run do
      for i in [0:args.size] do
        if !skip.contains i && usesFVar unneeded x args[i]! then return true
      return false)
  | .lam _ t b _ | .forallE _ t b _ => usesFVar unneeded x t || usesFVar unneeded x b
  | .letE _ t v b _ => usesFVar unneeded x t || usesFVar unneeded x v || usesFVar unneeded x b
  | .mdata _ b => usesFVar unneeded x b
  | .proj _ _ b => usesFVar unneeded x b
  | _ => true

elab "#neededWF" : command => do
  let env ← getEnv
  let decls := env.constants.toList.filter fun (n, ci) =>
    (match env.getModuleIdxFor? n with
     | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Choreff
     | none => false) &&
    (ci.value? (allowOpaque := true)).isSome && !(ci matches .ctorInfo _)
  -- candidate WF positions per declaration
  let mut cand : Std.HashMap Name (Array Nat) := {}
  for (n, ci) in decls do
    let ps ← liftTermElabM <| wfPositions ci.type
    if !ps.isEmpty then cand := cand.insert n ps
  -- greatest fixpoint
  let mut unneeded := cand
  let mut changed := true
  while changed do
    changed := false
    for (n, ps) in unneeded.toList do
      let some ci := env.find? n | continue
      let some v := ci.value? (allowOpaque := true) | continue
      let ps' ← liftTermElabM <| forallTelescope ci.type fun xs body => do
        -- instantiate the value with the same fvars
        let vb := v.beta xs
        let mut keep := #[]
        for i in ps do
          let x := xs[i]!.fvarId!
          let laterTys ← (xs.extract (i+1) xs.size).mapM (fun e => inferType e)
          let used := usesFVar unneeded x vb || laterTys.any (fun (t : Expr) => t.containsFVar x) ||
            body.containsFVar x
          if !used then keep := keep.push i
        return keep
      if ps'.size != ps.size then
        changed := true
        unneeded := unneeded.insert n ps'
  -- report
  let mut lines : Array String := #[]
  for (n, ps) in cand.toList do
    let un := unneeded.getD n #[]
    let some ci := env.find? n | continue
    let names ← liftTermElabM <| forallTelescope ci.type fun xs _ =>
      ps.mapM fun i => do
        let d ← xs[i]!.fvarId!.getDecl
        return s!"{d.userName}{if d.binderInfo.isExplicit then "" else "(impl)"}{if un.contains i then ":UNNEEDED" else ":needed"}"
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
    lines := lines.push s!"{m}\t{(privateToUserName? n).getD n}\t{" ".intercalate names.toList}"
  IO.FS.writeFile "neededWF.tsv" ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
  logInfo m!"{cand.size} declarations with WF arguments; {(unneeded.toList.filter (!·.2.isEmpty)).length} with some unneeded"

#neededWF
