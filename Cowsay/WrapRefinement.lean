import Cowsay.Wrap
import Cowsay.WrapSpec

/-! Refinement of the production accumulator loop to the independent greedy
relation. Search correctness includes maximality, not only membership. -/
set_option warningAsError true

namespace Cowsay

private theorem lastSpace_maximal {chars : List Char} {position : Nat}
    (h : Wrap.lastSpace chars = some position) :
    position < chars.length ∧ chars[position]? = some ' ' ∧
      ∀ later, position < later → later < chars.length → chars[later]? ≠ some ' ' := by
  unfold Wrap.lastSpace at h
  cases hi : chars.reverse.findIdx? (· == ' ') with
  | none => simp [hi] at h
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at h
    subst position
    obtain ⟨hlt, hspace, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have hilt : i < chars.length := by simpa using hlt
    have hg : chars.reverse[i]? = some ' ' :=
      List.getElem?_eq_some_iff.mpr ⟨hlt, by simpa using hspace⟩
    rw [List.getElem?_reverse hilt] at hg
    refine ⟨by omega, hg, ?_⟩
    intro later hp hlater hget
    have hk : chars.length - 1 - later < i := by omega
    have hreverse : chars.reverse[chars.length - 1 - later]? = some ' ' := by
      rw [List.getElem?_reverse (by omega)]
      have hh : chars.length - 1 - (chars.length - 1 - later) = later := by omega
      simpa [hh] using hget
    have hneq : chars.reverse[chars.length - 1 - later] ≠ ' ' := by
      simpa using hfirst (chars.length - 1 - later) hk
    exact hneq (List.getElem?_eq_some_iff.mp hreverse).2

private theorem lastSpace_absent {chars : List Char}
    (h : Wrap.lastSpace chars = none) : ∀ position : Nat, chars[position]? ≠ some ' ' := by
  unfold Wrap.lastSpace at h
  have hn : chars.reverse.findIdx? (· == ' ') = none := by simpa using h
  have hn' := List.findIdx?_eq_none_iff.mp hn
  intro position hget
  have hm : ' ' ∈ chars := List.mem_of_getElem? hget
  have hh := hn' ' ' (List.mem_reverse.mpr hm)
  simp at hh

/-- The production reverse search selects exactly the last eligible separator. -/
theorem lastSpace_rightmost {capacity : Nat} {chars : List Char} {position : Nat}
    (h : Wrap.lastSpace (chars.take (capacity + 1)) = some position) :
    Spec.RightmostSpace capacity chars position := by
  obtain ⟨hp, hg, hlast⟩ := lastSpace_maximal h
  have hp' : position ≤ capacity := by
    simp only [List.length_take] at hp
    omega
  refine ⟨hp', ?_, ?_⟩
  · simpa [List.getElem?_take, show position < capacity + 1 by omega] using hg
  · intro later hpl hlcap hget
    have hl : later < chars.length := (List.getElem?_eq_some_iff.mp hget).1
    apply hlast later hpl (by simp only [List.length_take]; omega)
    simpa [List.getElem?_take, show later < capacity + 1 by omega] using hget

/-- Absence of a separator is proved for every position in the lookahead. -/
theorem lastSpace_noSpace {capacity : Nat} {chars : List Char}
    (h : Wrap.lastSpace (chars.take (capacity + 1)) = none) :
    Spec.NoSpace capacity chars := by
  intro position hp hget
  apply lastSpace_absent h position
  simpa [List.getElem?_take, show position < capacity + 1 by omega] using hget

private theorem wrapAux_refines (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel)
    (acc : List (List Char)) :
    ∃ rows, Spec.GreedyRows capacity chars rows ∧
      Wrap.wrapAux capacity positive fuel chars enough acc = acc.reverse ++ rows := by
  induction fuel generalizing chars acc with
  | zero => omega
  | succ fuel ih =>
    by_cases he : chars = []
    · subst chars
      exact ⟨[], .empty, by simp [Wrap.wrapAux]⟩
    by_cases hs : chars = [' ']
    · subst chars
      exact ⟨[], .space, by simp [Wrap.wrapAux]⟩
    by_cases ht : chars.drop capacity = []
    · have hf : chars.length ≤ capacity := List.drop_eq_nil_iff.mp ht
      refine ⟨[chars], .fitted he hs hf, ?_⟩
      simp [Wrap.wrapAux, he, hs, ht, List.take_of_length_le hf]
    have hlong : capacity < chars.length := by
      have hh : ¬chars.length ≤ capacity := fun h => ht (List.drop_eq_nil_iff.mpr h)
      omega
    cases hp : Wrap.lastSpace (chars.take (capacity + 1)) with
    | none =>
      obtain ⟨rows, hrows, hrec⟩ := ih (chars.drop capacity) (by
        simp only [List.length_drop]
        omega) (chars.take capacity :: acc)
      refine ⟨chars.take capacity :: rows, .hard hs hlong (lastSpace_noSpace hp) hrows, ?_⟩
      simp only [Wrap.wrapAux, dite_eq_right he, ite_eq_right hs, ite_eq_right ht, hp]
      rw [hrec]
      simp [List.reverse_cons, List.append_assoc]
    | some position =>
      have hchoice := lastSpace_rightmost hp
      by_cases hend : chars.drop (position + 1) = []
      · refine ⟨[chars.take position ++ [' ']], .trailing hs hlong hchoice hend, ?_⟩
        simp [Wrap.wrapAux, he, hs, ht, hp, hend]
      · obtain ⟨rows, hrows, hrec⟩ := ih (chars.drop (position + 1)) (by
          simp only [List.length_drop]
          omega) (chars.take position :: acc)
        refine ⟨chars.take position :: rows, .atSpace hs hlong hchoice hend hrows, ?_⟩
        simp only [Wrap.wrapAux, dite_eq_right he, ite_eq_right hs, ite_eq_right ht, hp,
          ite_eq_right hend]
        rw [hrec]
        simp [List.reverse_cons, List.append_assoc]

/-- The actual loop, with any valid recursion budget, satisfies all rules of
the independent greedy specification. -/
theorem wrapAux_greedyRows (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel) :
    Spec.GreedyRows capacity chars
      (Wrap.wrapAux capacity positive fuel chars enough []) := by
  obtain ⟨rows, hrows, hresult⟩ := wrapAux_refines capacity positive fuel chars enough []
  simpa using hresult ▸ hrows

/-- Any rows satisfying the specification are exactly the production result,
including the surrounding accumulator. -/
theorem wrapAux_eq_of_greedyRows (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel)
    (acc : List (List Char)) {rows : List (List Char)}
    (hrows : Spec.GreedyRows capacity chars rows) :
    Wrap.wrapAux capacity positive fuel chars enough acc = acc.reverse ++ rows := by
  obtain ⟨actual, hactual, hresult⟩ := wrapAux_refines capacity positive fuel chars enough acc
  rw [hactual.deterministic hrows] at hresult
  exact hresult

/-- A complete characterization, not only a collection of necessary output
invariants. The right side determines every character and every row break. -/
theorem wrapAux_greedyRows_iff (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel)
    (rows : List (List Char)) :
    Spec.GreedyRows capacity chars rows ↔
      Wrap.wrapAux capacity positive fuel chars enough [] = rows := by
  constructor
  · intro h
    simpa using wrapAux_eq_of_greedyRows capacity positive fuel chars enough [] h
  · intro h
    rw [← h]
    exact wrapAux_greedyRows capacity positive fuel chars enough

end Cowsay
