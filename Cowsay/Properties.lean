import Cowsay.Wrap
import Cowsay.MessageRefinement
import Cowsay.NoWrapProperties
import Cowsay.RenderProperties
import Init.Data.List.Sublist
import Init.Data.String.Length
import Lean.Elab.Tactic.Omega

/-!
Supporting character-conservation and row-shape invariants for wrapped input.
The exact semantic contracts are proved in the imported PreparationRefinement,
RenderRefinement and MessageRefinement modules. These weaker invariants alone
do not specify word boundaries or greedy breaks.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Cowsay

open Wrap

private def significant (chars : List Char) : List Char :=
  chars.filter fun c => !asciiSpace c

private def payload (rows : List (List Char)) : List Char :=
  (rows.map significant).flatten

@[simp] private theorem significant_nil : significant [] = [] := rfl
@[simp] private theorem significant_space : significant [' '] = [] := by decide
@[simp] private theorem significant_lf : significant ['\n'] = [] := by decide
@[simp] private theorem significant_append (a b : List Char) :
    significant (a ++ b) = significant a ++ significant b := by
  simp [significant]
private theorem significant_cons (c : Char) (cs : List Char) :
    significant (c :: cs) = significant [c] ++ significant cs := by
  change significant ([c] ++ cs) = _
  exact significant_append _ _
private theorem significant_singleton_of_space (c : Char) (h : asciiSpace c = true) :
    significant [c] = [] := by
  simp [significant, h]

@[simp] private theorem significant_space_cons (cs : List Char) :
    significant (' ' :: cs) = significant cs := by
  rw [significant_cons, significant_space]
  simp

@[simp] private theorem payload_nil : payload [] = [] := rfl
@[simp] private theorem payload_cons (r : List Char) (rs : List (List Char)) :
    payload (r :: rs) = significant r ++ payload rs := rfl
@[simp] private theorem payload_append (a b : List (List Char)) :
    payload (a ++ b) = payload a ++ payload b := by simp [payload]

private theorem normalizeAux_payload (chars : List Char) (previous : Bool) (acc : List Char) :
    significant (normalizeAux chars previous acc) =
      significant acc.reverse ++ significant chars := by
  induction chars generalizing previous acc with
  | nil => simp [normalizeAux]
  | cons c rest ih =>
    simp only [normalizeAux]
    rw [significant_cons c rest]
    split
    · rename_i h
      have hc := significant_singleton_of_space c h
      cases previous <;>
        simp [ih, hc, List.reverse_cons, List.append_assoc]
    · rw [ih]
      simp [List.reverse_cons, List.append_assoc]

private theorem paragraphScan_payload (chars : List Char) (skipping : Bool)
    (current : List Char) (acc : List (List Char)) :
    payload (paragraphScan chars skipping current acc) =
      payload acc.reverse ++ significant current.reverse ++ significant chars := by
  induction chars generalizing skipping current acc with
  | nil => simp [paragraphScan, List.reverse_cons, List.append_assoc]
  | cons c rest ih =>
    simp only [paragraphScan]
    rw [significant_cons c rest]
    split
    · rename_i h
      have hc := significant_singleton_of_space c (Bool.and_eq_true_iff.mp h).2
      rw [ih]
      simp [hc, List.append_assoc]
    · split
      · rename_i h
        have hc : c = '\n' := by simpa using (Bool.and_eq_true_iff.mp h).1
        subst c
        rw [ih]
        simp [List.reverse_cons, List.append_assoc]
      · rw [ih]
        simp [List.reverse_cons, List.append_assoc]

private theorem payload_reverse_dropWhile (rows : List (List Char)) :
    payload ((rows.dropWhile List.isEmpty).reverse) = payload rows.reverse := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    by_cases hr : r = []
    · subst r
      simp [List.dropWhile_cons, ih, List.reverse_cons]
    · have he : r.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr
      simp [List.dropWhile_cons, he]

@[simp] private theorem dropTrailingEmpty_payload (rows : List (List Char)) :
    payload (dropTrailingEmpty rows) = payload rows := by
  simp [dropTrailingEmpty, payload_reverse_dropWhile]

private theorem mem_dropTrailingEmpty {rows : List (List Char)} {row : List Char}
    (h : row ∈ dropTrailingEmpty rows) : row ∈ rows := by
  have h' : row ∈ rows.reverse.dropWhile List.isEmpty := by
    simpa [dropTrailingEmpty] using h
  have hs : List.Sublist (rows.reverse.dropWhile List.isEmpty) rows.reverse :=
    List.dropWhile_sublist _
  exact List.mem_reverse.mp (hs.subset h')

private theorem lastSpace_some {chars : List Char} {position : Nat}
    (h : lastSpace chars = some position) :
    chars[position]? = some ' ' := by
  unfold lastSpace at h
  cases hi : chars.reverse.findIdx? (· == ' ') with
  | none => simp [hi] at h
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at h
    subst position
    obtain ⟨hlt, hspace, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have hg : chars.reverse[i]? = some ' ' :=
      List.getElem?_eq_some_iff.mpr ⟨hlt, by simpa using hspace⟩
    rw [List.getElem?_reverse (by simpa using hlt)] at hg
    exact hg

private theorem chosenSpace {chars : List Char} {capacity position : Nat}
    (h : lastSpace (chars.take (capacity + 1)) = some position) :
    position ≤ capacity ∧ chars[position]? = some ' ' := by
  have hget := lastSpace_some h
  rw [List.getElem?_take] at hget
  split at hget
  · rename_i hp
    exact ⟨by omega, hget⟩
  · contradiction

private theorem splitAtSpace {chars : List Char} {position : Nat}
    (h : chars[position]? = some ' ') :
    significant chars =
      significant (chars.take position) ++ significant (chars.drop (position + 1)) := by
  have hs := List.take_append_drop (position + 1) chars
  rw [List.take_add_one, h] at hs
  have hh := congrArg significant hs
  simpa [List.append_assoc] using hh.symm

private def fits (capacity : Nat) (row : List Char) : Prop :=
  row.length ≤ capacity ∨ (row.length = capacity + 1 ∧ row.getLast? = some ' ')

private def rowsFit (capacity : Nat) (rows : List (List Char)) : Prop :=
  ∀ row ∈ rows, row.length ≤ capacity

/-- Only a final row of a paragraph may use the compatibility exception. -/
private def paragraphFits (capacity : Nat) (rows : List (List Char)) : Prop :=
  ∃ before last, rows = before ++ last ∧ last.length ≤ 1 ∧
    rowsFit capacity before ∧ ∀ row ∈ last, fits capacity row

private theorem finishedFits (capacity : Nat) (acc last : List (List Char))
    (ha : rowsFit capacity acc) (hl : last.length ≤ 1)
    (hf : ∀ row ∈ last, fits capacity row) :
    paragraphFits capacity (acc.reverse ++ last) := by
  refine ⟨acc.reverse, last, rfl, hl, ?_, hf⟩
  intro row hm
  exact ha row (List.mem_reverse.mp hm)

private theorem paragraphFits_row {capacity : Nat} {rows : List (List Char)}
    (h : paragraphFits capacity rows) : ∀ row ∈ rows, fits capacity row := by
  obtain ⟨before, last, rfl, _, hp, hl⟩ := h
  intro row hm
  rcases List.mem_append.mp hm with hm | hm
  · exact Or.inl (hp row hm)
  · exact hl row hm

private theorem rowsFit_cons {capacity : Nat} {row : List Char} {acc : List (List Char)}
    (hr : row.length ≤ capacity) (ha : rowsFit capacity acc) :
    rowsFit capacity (row :: acc) := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hr
  · exact ha r hm

private theorem wrapAux_correct (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel)
    (acc : List (List Char)) (ha : rowsFit capacity acc) :
    payload (wrapAux capacity positive fuel chars enough acc) =
      payload acc.reverse ++ significant chars ∧
    paragraphFits capacity (wrapAux capacity positive fuel chars enough acc) := by
  induction fuel generalizing chars acc with
  | zero => omega
  | succ fuel ih =>
    by_cases he : chars = []
    · subst chars
      have hb := finishedFits capacity acc [] ha (by simp) (by simp)
      simpa [wrapAux] using hb
    · by_cases hs : chars = [' ']
      · subst chars
        have hb := finishedFits capacity acc [] ha (by simp) (by simp)
        simpa [wrapAux] using hb
      · rw [wrapAux]
        simp only [dite_eq_right he, ite_eq_right hs]
        by_cases ht : chars.drop capacity = []
        · simp only [ite_eq_left ht]
          have htake : chars.take capacity = chars := by
            simpa [ht] using List.take_append_drop capacity chars
          have hr : (chars.take capacity).length ≤ capacity := by
            simp only [List.length_take]; omega
          constructor
          · simp [List.reverse_cons, htake]
          · rw [List.reverse_cons]
            apply finishedFits capacity acc [chars.take capacity] ha (by simp)
            intro row hm
            simp only [List.mem_singleton] at hm
            subst row
            exact Or.inl hr
        · simp only [ite_eq_right ht]
          cases hp : lastSpace (chars.take (capacity + 1)) with
          | none =>
            simp only [hp]
            have hr : (chars.take capacity).length ≤ capacity := by
              simp only [List.length_take]; omega
            have hrec := ih (chars.drop capacity) (by
              have hn : 0 < chars.length := by cases chars <;> simp_all
              simp only [List.length_drop]; omega)
                (chars.take capacity :: acc) (rowsFit_cons hr ha)
            constructor
            · rw [hrec.1, List.reverse_cons, payload_append, payload_cons, payload_nil,
                List.append_nil, List.append_assoc, ← significant_append,
                List.take_append_drop]
            · exact hrec.2
          | some position =>
            simp only [hp]
            obtain ⟨hpos, hget⟩ := chosenSpace hp
            have hsplit := splitAtSpace hget
            have hr : (chars.take position).length ≤ capacity := by
              simp only [List.length_take]; omega
            by_cases hend : chars.drop (position + 1) = []
            · simp only [ite_eq_left hend]
              constructor
              · simp [List.reverse_cons, hsplit, hend, List.append_assoc]
              · rw [List.reverse_cons]
                apply finishedFits capacity acc [chars.take position ++ [' ']] ha (by simp)
                intro row hm
                simp only [List.mem_singleton] at hm
                subst row
                have hlen : (chars.take position ++ [' ']).length ≤ capacity + 1 := by
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  omega
                by_cases hfit : (chars.take position ++ [' ']).length ≤ capacity
                · exact Or.inl hfit
                · exact Or.inr ⟨by omega, by simp⟩
            · simp only [ite_eq_right hend]
              have hrec := ih (chars.drop (position + 1)) (by
                have hn : 0 < chars.length := by cases chars <;> simp_all
                simp only [List.length_drop]; omega)
                  (chars.take position :: acc) (rowsFit_cons hr ha)
              constructor
              · rw [hrec.1]
                simp [List.reverse_cons, hsplit, List.append_assoc]
              · exact hrec.2

private theorem wrapParagraph_correct (width : Nat) (chars : List Char) :
    payload (wrapParagraph width chars) = significant chars ∧
    paragraphFits (max 1 (width - 1)) (wrapParagraph width chars) := by
  unfold wrapParagraph
  have hh := wrapAux_correct (max 1 (width - 1)) (by omega)
    ((normalizeAux chars false []).length + 1) (normalizeAux chars false [])
    (Nat.lt_succ_self _) [] (by simp [rowsFit])
  constructor
  · rw [hh.1]
    simp [normalizeAux_payload]
  · exact hh.2

@[simp] private theorem ensureRows_payload (rows : List (List Char)) :
    payload (ensureRows rows) = payload rows := by
  by_cases h : rows = [] <;> simp [ensureRows, h]

private theorem ensureRows_nonempty (rows : List (List Char)) : ensureRows rows ≠ [] := by
  by_cases h : rows = [] <;> simp [ensureRows, h]

private theorem ensureRows_fits {capacity : Nat} {rows : List (List Char)}
    (h : ∀ row ∈ rows, fits capacity row) :
    ∀ row ∈ ensureRows rows, fits capacity row := by
  intro row hm
  by_cases he : rows = []
  · simp [ensureRows, he] at hm
    subst row
    exact Or.inl (by simp)
  · exact h row (by simpa [ensureRows, he] using hm)

private theorem joinedTail_payload (rows : List (List (List Char))) :
    payload (rows.flatMap (fun q => [] :: q)) = (rows.map payload).flatten := by
  induction rows with
  | nil => rfl
  | cons r rest ih => simp [ih]

private theorem joinParagraphs_payload (rows : List (List (List Char))) :
    payload (joinParagraphs rows) = (rows.map payload).flatten := by
  cases rows <;> simp [joinParagraphs, joinedTail_payload]

private theorem paragraphs_payload (width : Nat) (paragraphs : List (List Char)) :
    ( (paragraphs.map (fun p => ensureRows (wrapParagraph width p))).map payload).flatten =
      payload paragraphs := by
  induction paragraphs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.flatten_cons, payload_cons, ensureRows_payload,
      (wrapParagraph_correct width p).1, ih]

private theorem joinParagraphs_fits {capacity : Nat} {rows : List (List (List Char))}
    (h : ∀ paragraph ∈ rows, ∀ row ∈ paragraph, fits capacity row) :
    ∀ row ∈ joinParagraphs rows, fits capacity row := by
  cases rows with
  | nil => simp [joinParagraphs]
  | cons p rest =>
    intro row hm
    simp only [joinParagraphs, List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨q, hq, hm⟩
    · exact h p (by simp) row hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl (by simp)
      · exact h q (by simp [hq]) row hm

private theorem prepareWrappedRows_correct (width : Nat) (chars : List Char) :
    payload (prepareWrappedRows width chars) = significant chars ∧
    prepareWrappedRows width chars ≠ [] ∧
    ∀ row ∈ prepareWrappedRows width chars, fits (max 1 (width - 1)) row := by
  unfold prepareWrappedRows
  constructor
  · simp only [ensureRows_payload, dropTrailingEmpty_payload, joinParagraphs_payload,
      paragraphs_payload, paragraphScan_payload, List.reverse_nil, payload_nil,
      significant_nil, List.nil_append]
  · refine ⟨ensureRows_nonempty _, ?_⟩
    apply ensureRows_fits
    intro row hm
    apply joinParagraphs_fits _ row (mem_dropTrailingEmpty hm)
    intro paragraph hp
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hp
    exact ensureRows_fits (paragraphFits_row (wrapParagraph_correct width p).2)


/-! In addition to preserving the significant-character stream, ensure that
no ASCII formatting controls survive inside a prepared row. -/

private def cleanRow (row : List Char) : Prop :=
  ∀ c ∈ row, c = ' ' ∨ asciiSpace c = false

private def cleanRows (rows : List (List Char)) : Prop :=
  ∀ row ∈ rows, cleanRow row

@[simp] private theorem cleanRow_nil : cleanRow [] := by
  simp [cleanRow]

@[simp] private theorem cleanRow_cons (c : Char) (cs : List Char) :
    cleanRow (c :: cs) ↔ (c = ' ' ∨ asciiSpace c = false) ∧ cleanRow cs := by
  simp [cleanRow, List.forall_mem_cons]

@[simp] private theorem cleanRow_reverse (cs : List Char) :
    cleanRow cs.reverse ↔ cleanRow cs := by
  simp [cleanRow]

@[simp] private theorem cleanRow_append (a b : List Char) :
    cleanRow (a ++ b) ↔ cleanRow a ∧ cleanRow b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ha c hc
    · exact hb c hc

@[simp] private theorem cleanRows_append (a b : List (List Char)) :
    cleanRows (a ++ b) ↔ cleanRows a ∧ cleanRows b := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)),
      fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩
  · rintro ⟨ha, hb⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ha r hr
    · exact hb r hr

@[simp] private theorem cleanRows_nil : cleanRows [] := by
  simp [cleanRows]

@[simp] private theorem cleanRows_cons (row : List Char) (rows : List (List Char)) :
    cleanRows (row :: rows) ↔ cleanRow row ∧ cleanRows rows := by
  simp [cleanRows, List.forall_mem_cons]

@[simp] private theorem cleanRows_reverse (rows : List (List Char)) :
    cleanRows rows.reverse ↔ cleanRows rows := by
  simp [cleanRows]

private theorem clean_take {cs : List Char} (h : cleanRow cs) (n : Nat) :
    cleanRow (cs.take n) :=
  fun c hm => h c (List.mem_of_mem_take hm)

private theorem clean_drop {cs : List Char} (h : cleanRow cs) (n : Nat) :
    cleanRow (cs.drop n) :=
  fun c hm => h c (List.mem_of_mem_drop hm)

private theorem normalizeAux_clean (cs : List Char) (previous : Bool) (acc : List Char)
    (ha : cleanRow acc) : cleanRow (normalizeAux cs previous acc) := by
  induction cs generalizing previous acc with
  | nil => simpa [normalizeAux] using ha
  | cons c rest ih =>
    simp only [normalizeAux]
    split
    · cases previous <;> apply ih <;> simp [ha]
    · rename_i hn
      have hc : asciiSpace c = false := by
        cases h : asciiSpace c <;> simp_all
      apply ih
      simp [hc, ha]

private theorem wrapAux_clean (capacity : Nat) (positive : 0 < capacity)
    (fuel : Nat) (chars : List Char) (enough : chars.length < fuel)
    (acc : List (List Char)) (hc : cleanRow chars) (ha : cleanRows acc) :
    cleanRows (wrapAux capacity positive fuel chars enough acc) := by
  induction fuel generalizing chars acc with
  | zero => omega
  | succ fuel ih =>
    by_cases he : chars = []
    · simpa [wrapAux, he] using ha
    · by_cases hs : chars = [' ']
      · simpa [wrapAux, hs] using ha
      · rw [wrapAux]
        simp only [dite_eq_right he, ite_eq_right hs]
        by_cases ht : chars.drop capacity = []
        · simp [ht, clean_take hc capacity, ha]
        · simp only [ite_eq_right ht]
          cases hp : lastSpace (chars.take (capacity + 1)) with
          | none =>
            simp only [hp]
            apply ih
            · exact clean_drop hc capacity
            · simp [clean_take hc capacity, ha]
          | some position =>
            simp only [hp]
            by_cases hend : chars.drop (position + 1) = []
            · simp [hend, clean_take hc position, ha]
            · simp only [ite_eq_right hend]
              apply ih
              · exact clean_drop hc (position + 1)
              · simp [clean_take hc position, ha]

private theorem wrapParagraph_clean (width : Nat) (cs : List Char) :
    cleanRows (wrapParagraph width cs) := by
  unfold wrapParagraph
  apply wrapAux_clean
  · exact normalizeAux_clean cs false [] cleanRow_nil
  · exact cleanRows_nil

private theorem ensureRows_clean {rows : List (List Char)} (h : cleanRows rows) :
    cleanRows (ensureRows rows) := by
  by_cases he : rows = [] <;> simp [ensureRows, he, h]

private theorem joinParagraphs_clean {rows : List (List (List Char))}
    (h : ∀ paragraph ∈ rows, cleanRows paragraph) :
    cleanRows (joinParagraphs rows) := by
  cases rows with
  | nil => simp [joinParagraphs]
  | cons p rest =>
    intro row hm
    simp only [joinParagraphs, List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨q, hq, hm⟩
    · exact h p (by simp) row hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact cleanRow_nil
      · exact h q (by simp [hq]) row hm

private theorem prepareWrappedRows_clean (width : Nat) (chars : List Char) :
    cleanRows (prepareWrappedRows width chars) := by
  unfold prepareWrappedRows
  apply ensureRows_clean
  intro row hm
  apply joinParagraphs_clean _ row (mem_dropTrailingEmpty hm)
  intro paragraph hp
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hp
  exact ensureRows_clean (wrapParagraph_clean width p)

/-- Conservation and shape contract for the production wrapped preparation.
The six ASCII whitespace characters are specified literally, independently
of the implementation classifier. All other Unicode scalars are preserved
in sequence. Rows are nonempty as a list, respect the effective width
(up to the documented trailing-space exception), and contain no ASCII
formatting whitespace other than literal spaces. -/
theorem prepareLines_wrapped_correct (config : Config) (message : String)
    (h : config.noWrap = false) :
    let lines := prepareLines config message
    let capacity := max 1 (config.width - 1)
    (lines.map (fun line => line.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')))).flatten =
      message.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')) ∧
    lines ≠ [] ∧
    (∀ line ∈ lines, line.length ≤ capacity ∨
      (line.length = capacity + 1 ∧ line.toList.getLast? = some ' ')) ∧
    ∀ line ∈ lines, ∀ c ∈ line.toList,
      c = ' ' ∨ (c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c') = false := by
  have hh := prepareWrappedRows_correct config.width message.toList
  have hclean := prepareWrappedRows_clean config.width message.toList
  simp only [prepareLines, h, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_map, Function.comp_def, String.toList_ofList]
    exact hh.1
  · simpa using hh.2.1
  · intro line hm
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hm
    simpa [fits, String.length_ofList, String.toList_ofList] using hh.2.2 row hr
  · intro line hm c hc
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hm
    rw [String.toList_ofList] at hc
    rcases hclean row hr c hc with hs | hs
    · exact Or.inl hs
    · right
      have hs' : (c == ' ' || (c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')) = false := by
        simpa [asciiSpace, Bool.or_assoc] using hs
      exact (Bool.or_eq_false_iff.mp hs').2

end Cowsay
