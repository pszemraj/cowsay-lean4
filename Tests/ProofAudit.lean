import Cowsay.Properties
import Lean

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let name := ``Cowsay.prepareLines_wrapped_correct
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless allowed.contains ax do
      throwError "{name} depends on forbidden axiom {ax}"
  logInfo m!"{name}: {axioms.toList}"
