import Mathlib

/-!
# Ray multiplicity bound (Volume 4, S3, C3 — EDGE-Public, function-field-ramanujan-and-reciprocity, 04-temperedness, paper.md L208)

Manuscript statement (EDGE-Public, `04-temperedness/paper.md`, line 208):
for a map `p : ℕ → X` whose equal values occur only at indices differing by `< k`
(i.e. `∀ i j, p i = p j → j < i + k`), every fibre inside a finite set of indices
`t = s.filter (fun i => p i = x)` has at most `k` elements (empty fibres allowed).

Proof: if the fibre `t` is nonempty, let `m = t.min'`.  For every `i ∈ t` we have
`p m = p i = x`, so the hypothesis yields `i < m + k`, and minimality yields `m ≤ i`;
hence `t ⊆ Finset.Ico m (m + k)`, whose cardinality is `k`.  Otherwise `t = ∅`.
-/

theorem Conjectures.GeneralizedRamanujan.RayMultiplicity : (by
  classical
  exact ∀ (X : Type) [DecidableEq X] (p : ℕ → X) (k : ℕ), (∀ i j, p i=p j → j < i+k) → ∀ (s : Finset ℕ) (x : X), (s.filter fun i => p i=x).card ≤ k) := by
  classical
  intro X _ p k h s x
  set t := s.filter (fun i => p i = x) with ht
  by_cases hne : t.Nonempty
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image t id hne
    have hsub : t ⊆ Finset.Ico m (m + k) := by
      intro i hi
      have hpi : p i = x := (Finset.mem_filter.mp hi).2
      have hpm : p m = x := (Finset.mem_filter.mp hm).2
      have hlt : i < m + k := h m i (hpm.trans hpi.symm)
      exact Finset.mem_Ico.mpr ⟨hmin i hi, hlt⟩
    calc t.card ≤ (Finset.Ico m (m + k)).card := Finset.card_le_card hsub
      _ = k := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp
