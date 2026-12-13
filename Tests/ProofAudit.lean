import Cowsay.Properties
import Lean

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : List Name := [``Cowsay.prepareLines_spec_iff,
    ``Cowsay.renderBubble_refines, ``Cowsay.renderMessage_spec_iff,
    ``Cowsay.prepareLines_wrapped_correct, ``Cowsay.Spec.GreedyRows.deterministic,
    ``Cowsay.Spec.Prepared.deterministic, ``Cowsay.Spec.Message.deterministic,
    ``Cowsay.Spec.tabs_correct, ``Cowsay.Spec.TabExpansion.deterministic,
    ``Cowsay.Spec.bubble_layout, ``Cowsay.Spec.bubble_newline_count]
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    logInfo m!"{name}: {axioms.toList}"
