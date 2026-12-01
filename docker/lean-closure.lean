/-
Prints the import closure of `EnChor`, one module per line. Used by
docker/prune-lake.sh; run from formal/ after `lake build` with

  lake env lean --run ../docker/lean-closure.lean
-/
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `EnChor }] {} (loadExts := false)
  for m in env.header.moduleNames do
    IO.println m
