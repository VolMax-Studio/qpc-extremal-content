import QpcMulti
import Lean
open Lean Elab Meta

-- Reviewer-owned sweep over the actual S0.16 root import.
#eval show MetaM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n := 0
  let mut nonstd : Array (Name × Array Name) := #[]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for (nm, _ci) in env.constants.map₁.toList do
    if nm.isInternal then continue
    match env.getModuleIdxFor? nm with
    | some idx =>
      if (mods[idx.toNat]!).toString.startsWith "QpcMulti" then
        n := n + 1
        let axs ← collectAxioms nm
        if axs.any (fun a => !(allowed.contains a)) then
          nonstd := nonstd.push (nm, axs)
    | none => pure ()
  IO.println s!"constants checked: {n}"
  IO.println s!"constants with non-standard axioms: {nonstd.size}"
  for (nm, axs) in nonstd do
    IO.println s!"  {nm}: {axs}"
