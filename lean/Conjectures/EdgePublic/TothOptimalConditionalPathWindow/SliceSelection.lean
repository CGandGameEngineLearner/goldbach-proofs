import Mathlib

namespace TothOCW

open Finset
open scoped Classical

/-- After discarding at most half of the indices, some surviving index
has energy at most twice the original bound on the mean. -/
lemma choose_small_energy {m : ℕ} (hm : 0 < m) (e : Fin m → ℝ)
    (he : ∀ i, 0 ≤ e i) (bad : Finset (Fin m))
    (hbad : 2 * bad.card ≤ m) {A : ℝ} (hA : 0 ≤ A)
    (hmean : (∑ i, e i) / (m : ℝ) ≤ A) :
    ∃ i, i ∉ bad ∧ e i ≤ 2 * A := by
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp hmean
  let S : Finset (Fin m) := univ \ bad
  have hc : S.card = m - bad.card := by
    rw [show S = univ \ bad from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hc' : (m : ℝ) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast (show m ≤ 2 * S.card by omega)
  by_contra! h
  have hlt : ∑ _i ∈ S, 2 * A < ∑ i ∈ S, e i :=
    sum_lt_sum_of_nonempty hS fun i hi => h i (mem_sdiff.mp hi).2
  rw [sum_const, nsmul_eq_mul] at hlt
  have hb := (hlt.trans_le (sum_le_univ_sum_of_nonneg he)).trans_le hs
  linarith only [hb, mul_le_mul_of_nonneg_left hc' hA]

/-- Intervals indexed by distinct round numbers are disjoint, so the number
of rounds containing a forced jump is bounded by the number of jumps. -/
lemma rounds_meeting_card_le {m n : ℕ} (w : ℕ) (r : Fin m → ℕ) (hr : Function.Injective r)
    (J : Finset (Fin n)) :
    (univ.filter (fun i => ∃ j ∈ J, w * r i ≤ j.val ∧ j.val < w * (r i + 1))).card ≤ J.card := by
  classical
  let B := univ.filter (fun i => ∃ j ∈ J, w * r i ≤ j.val ∧ j.val < w * (r i + 1))
  have hex : ∀ i : B, ∃ j ∈ J, w * r i ≤ j.val ∧ j.val < w * (r i + 1) :=
    fun i => (mem_filter.mp i.property).2
  choose f hf hf' using hex
  have hinj : Function.Injective f := by
    intro a b heq
    have ha := hf' a
    have hb := hf' b
    rw [heq] at ha
    have hab := Nat.lt_of_mul_lt_mul_left (ha.1.trans_lt hb.2)
    have hba := Nat.lt_of_mul_lt_mul_left (hb.1.trans_lt ha.2)
    exact Subtype.ext (hr (by omega))
  have hc := card_le_card (show univ.image f ⊆ J from
    fun _ h => by obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact hf i)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hc
  exact hc

end TothOCW
