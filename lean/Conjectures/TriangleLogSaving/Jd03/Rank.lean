import Conjectures.TriangleLogSaving.Jd03.Rows

open Finset
open JRSeven (D I q cut)
namespace JD03

noncomputable def value (d : ℕ → ℝ) (i : ℕ) :=
  ∑ x ∈ D, if side i x then -d x else d x

-- Only column 81 changes. On each modified row the old score exceeds
-- the new one by the same scalar, so there are only two unknowns.
lemma score_eq (d : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    C28.score d i = value d i + (if i ∈ B then 2 * d 81 else 0) := by
  rw [← C28.readout]
  let a := if i ∈ B then 2 * d 81 else 0
  calc
    _ = ∑ x ∈ D, ((if side i x then -d x else d x) + if x = 81 then a else 0) := by
      refine sum_congr rfl fun x hx => ?_
      by_cases h : x = 81
      · subst x
        by_cases hb : i ∈ B
        · have hn : 81 ∉ C28.R i := by
            rw [← C28.bit hi, was_absent i hb]
            decide
          simp [hn, a, hb, at_center hb]
          ring
        · simp [old_entry hi hx (.inr hb), a, hb]
      · simp [h, old_entry hi hx (.inl h)]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left (by decide : 81 ∈ D)]
      rfl

def coeff (l : Fin 4) : ℤ := ∑ i ∈ B, C28.vec i l

-- The first two JR06 row relations detect the missing score and the
-- column correction independently for every choice of the erased row.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma minor : ∀ e ∈ I, C28.vec e 0 * coeff 1 ≠ C28.vec e 1 * coeff 0 := by
  decide +kernel

lemma relation (d : ℕ → ℝ) {e : ℕ} (he : e ∈ I)
    (h : ∀ i ∈ I, i ≠ e → value d i = 0) (l : Fin 4) :
    (C28.vec e l : ℝ) * value d e + (coeff l : ℝ) * (2 * d 81) = 0 := by
  have hb : B ⊆ I := filter_subset _ _
  have term (i : ℕ) (hi : i ∈ I) :
      (C28.vec i l : ℝ) * C28.score d i =
        (if i = e then (C28.vec i l : ℝ) * value d e else 0) +
        (if i ∈ B then (C28.vec i l : ℝ) * (2 * d 81) else 0) := by
    rw [score_eq d hi, mul_add, mul_ite, mul_zero]
    by_cases eq : i = e
    · simp [eq]
    · simp [eq, h i hi eq]
  have ha := C28.annihilate d l
  change (∑ i ∈ I, (C28.vec i l : ℝ) * C28.score d i) = 0 at ha
  rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq', ite_eq_left he, sum_ite_mem,
    inter_eq_right.mpr hb, ← sum_mul] at ha
  simpa only [coeff, Int.cast_sum] using ha

lemma recover (d : ℕ → ℝ) {e : ℕ} (he : e ∈ I)
    (h : ∀ i ∈ I, i ≠ e → value d i = 0) : ∀ x ∈ D, d x = 0 := by
  have r := relation d he h 0
  have s := relation d he h 1
  have det : (C28.vec e 0 : ℝ) * coeff 1 - (C28.vec e 1 : ℝ) * coeff 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast minor e he
  have erased : value d e = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination (coeff 1 : ℝ) * r - (coeff 0 : ℝ) * s
  have delta : 2 * d 81 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination (C28.vec e 0 : ℝ) * s - (C28.vec e 1 : ℝ) * r
  apply C28.from_zero
  intro i hi
  have hv : value d i = 0 := if eq : i = e then eq.symm ▸ erased else h i hi eq
  rw [score_eq d hi, hv, delta, ite_self, add_zero]

lemma vanish (d : ℕ → ℝ) (i : ℕ)
    (h : (∑ p ∈ PhaseRows.rowset, if p ∈ cut (M i) then -d p else d p) = 0) :
    value (d ∘ q) i = 0 := by
  rw [← JRSeven.imageQ, sum_image inj_q] at h
  have h' : (∑ x ∈ D, if side i x ≠ flips.testBit i then -d (q x) else d (q x)) = 0 :=
    by
      refine Eq.trans ?_ h
      exact sum_congr rfl fun x hx => by simp only [read i x hx]
  cases hs : flips.testBit i
  · simpa [value, hs] using h'
  · have ht := congrArg Neg.neg h'
    rw [← sum_neg_distrib, neg_zero] at ht
    unfold value
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro x _
    cases side i x <;> simp [hs]

lemma full (E : Finset ℕ) (hE : E ∈ H) (d : ℕ → ℝ)
    (h : ∀ V ∈ H.erase E,
      (∑ p ∈ PhaseRows.rowset, if p ∈ cut V then -d p else d p) = 0) :
    ∀ p ∈ PhaseRows.rowset, d p = 0 := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hE
  have hv : ∀ i ∈ I, i ≠ e → value (d ∘ q) i = 0 := by
    intro i hi ne
    exact vanish d i (h _ (mem_erase.mpr ⟨fun hm => ne (inj_M hi he hm), mem_image_of_mem M hi⟩))
  intro p hp
  rw [← JRSeven.imageQ] at hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  exact recover (d ∘ q) he hv x hx

end JD03
