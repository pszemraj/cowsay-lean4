import Cowsay.Properties
import Lean

open Lean Elab Command

/-- Reject any nonstandard axiom transitively used by a public rendering theorem. -/
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems : List Name := [
    ``Cowsay.repeatChar_length,
    ``Cowsay.padRight_length,
    ``Cowsay.padRight_length_of_le,
    ``Cowsay.length_le_longestLine,
    ``Cowsay.longestLine_le_iff,
    ``Cowsay.renderRow_length,
    ``Cowsay.rendered_member_length,
    ``Cowsay.renderRow_recovers_content,
    ``Cowsay.renderBubble_length,
    ``Cowsay.renderBubble_say_think_same_length,
    ``Cowsay.renderMessage_length,
    ``Cowsay.renderMessage_recovers_art]
  for name in theorems do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    logInfo m!"{name}: {axioms.toList}"
