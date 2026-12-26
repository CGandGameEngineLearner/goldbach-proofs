import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Rounding
import Conjectures.Erdos.DissociatedMetricGap.Range

open Finset
namespace Gap963

/-- One anchor works at all scales, with a one-sided interval of prescribed length. -/
theorem common_anchor (U : Finset ℕ) {z : ℕ} (hz : 0 < z) (hu : U.Nonempty)
    (hle : ∀ u ∈ U, u ≤ z) :
    ∃ a ∈ U, ∀ s : ℕ, 0 < s →
      U.card ≤ 2*s*(U.filter (fun x => a ≤ x ∧ s * (x - a) ≤ z)).card := by
  let below := fun a => U.filter (fun x => x < a)
  let v := fun a : ℕ => (U.card : ℤ)*a - 2*z*(below a).card
  obtain ⟨a,ha,hm⟩ := exists_max_image U v hu
  refine ⟨a,ha,?_⟩
  intro s hs
  let C := U.filter (fun x => a ≤ x ∧ s * (x-a) ≤ z)
  let B := U.filter (fun x => z < s * (x-a))
  by_cases hB : B.Nonempty
  · let y := B.min' hB
    obtain ⟨hy,ht⟩ := mem_filter.mp (show y ∈ B from B.min'_mem hB)
    have hya : a ≤ y := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at ht
      omega
    have hsub : below y ⊆ below a ∪ C := by
      intro x hx
      obtain ⟨hx,hxy⟩ := mem_filter.mp hx
      rcases lt_or_ge x a with hxa|hxa
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hxa⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hx,hxa,?_⟩)
        exact le_of_not_gt fun h => hxy.not_ge (B.min'_le _ (mem_filter.mpr ⟨hx,h⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hscore := hm y hy
    unfold v at hscore
    have hgap : U.card * (y-a) ≤ 2*z*C.card := by
      have hh : ((below y).card : ℤ) ≤ (below a).card + (C.card : ℤ) := by exact_mod_cast hc
      have ht' : (U.card : ℤ) * ((y:ℤ)-a) ≤ 2*z*(C.card:ℤ) := by
        linarith only [hscore,mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(z:ℤ) by positivity)]
      zify [hya]
      exact ht'
    apply le_of_mul_le_mul_left _ hz
    calc
      _ ≤ s * (U.card * (y-a)) := by
        rw [mul_left_comm, mul_comm z]
        exact Nat.mul_le_mul_left _ ht.le
      _ ≤ s * (2*z*C.card) := Nat.mul_le_mul_left _ hgap
      _ = _ := by unfold C; ring
  · have hmin : below (U.min' hu) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact (mem_filter.mp hx).2.not_ge (U.min'_le x (mem_filter.mp hx).1)
    have ha0 : 0 ≤ v a := by
      apply le_trans _ (hm _ (U.min'_mem hu))
      simp only [v,hmin,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      positivity
    have hlow : 2*(below a).card ≤ U.card := by
      unfold v at ha0
      apply le_of_mul_le_mul_left _ hz
      have hle' : (a:ℤ) ≤ z := by exact_mod_cast hle _ ha
      zify
      linarith only [ha0, mul_le_mul_of_nonneg_left hle' (Int.natCast_nonneg U.card)]
    have hc : U ⊆ below a ∪ C := by
      intro x hx
      rcases lt_or_ge x a with hxa|hxa
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hxa⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,hxa,le_of_not_gt
          (fun hw => hB ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩)⟩)
    have hsum := (card_le_card hc).trans (card_union_le _ _)
    exact le_trans (show U.card ≤ 2*C.card by omega)
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*s))

variable {I : Type} [Fintype I]

private theorem lower_spread {z a : ℕ} (x s : I → ℕ)
    (hs : ∀ i, 0 < s i)
    (hss : (∑ i, 1 / (s i : ℝ)) ≤ 1/16)
    (hx : ∀ i, a ≤ x i ∧ s i * (x i - a) ≤ z)
    (e : I → ℤ) (he : ∀ i, |e i| ≤ 1) (hbal : ∑ i, e i = 0) :
    16 * |∑ i, e i * (x i : ℤ)| ≤ (z : ℤ) := by
  have hsum : (∑ i, (e i : ℝ)) = 0 := by exact_mod_cast hbal
  have hrow (i : I) : |(e i : ℝ) * ((x i : ℝ) - a)| ≤ 1 / (s i : ℝ) * z := by
    obtain ⟨ha,hb⟩ := hx i
    have hxa : (a:ℝ) ≤ x i := by exact_mod_cast ha
    have hxb : (s i : ℝ) * ((x i : ℝ) - a) ≤ z := by
      have h : (s i : ℝ) * ((x i - a : ℕ):ℝ) ≤ z := by exact_mod_cast hb
      rwa [Nat.cast_sub ha] at h
    have he' : |(e i:ℝ)| ≤ 1 := by exact_mod_cast he i
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxa)]
    refine (mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hxa)).trans ?_
    have hsi : 0 < (s i : ℝ) := by exact_mod_cast hs i
    field_simp
    linarith only [hxb]
  have hh : |∑ i, (e i : ℝ) * ((x i : ℝ) - a)| ≤ 1/16 * (z : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hrow i)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hss (by positivity)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero] at hh
  have hl : 16 * |∑ i, (e i:ℝ)*(x i:ℝ)| ≤ z := by linarith only [hh]
  exact_mod_cast hl

private theorem upper_spread {z r : ℕ} (hr : 0 < r) (y : Fin r → ℕ)
    (hy : ∀ j, (4:ℤ)*r*|(y j : ℤ) - z| ≤ z)
    (d : Fin r → ℤ) (hd : ∀ j, |d j| ≤ 1) :
    4 * |(∑ j, d j * (y j : ℤ)) - (∑ j, d j) * z| ≤ (z : ℤ) := by
  rw [sum_mul, ← sum_sub_distrib]
  simp only [← mul_sub]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℤ) by exact_mod_cast hr)
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum, mul_comm (r:ℤ)]
  refine le_trans (b := ∑ _ : Fin r, (z : ℤ)) (sum_le_sum ?_) (by simp)
  intro j _
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd j) (abs_nonneg _)) (by positivity)) ?_
  simpa using hy j

/-- Separate centering of the two blocks converts a lower count constraint
    into an upper count constraint, even under bounded perturbations. -/
theorem force_balance {z a K r : ℕ} (hz : 4*K ≤ z) (hzp : 0 < z) (hr : 0 < r)
    (x s : I → ℕ) (y : Fin r → ℕ) (hs : ∀ i, 0 < s i)
    (hss : (∑ i, 1 / (s i : ℝ)) ≤ 1/16)
    (hx : ∀ i, a ≤ x i ∧ s i * (x i - a) ≤ z)
    (hy : ∀ j, (4:ℤ)*r*|(y j : ℤ) - z| ≤ z)
    (e : I → ℤ) (d : Fin r → ℤ)
    (he : ∀ i, |e i| ≤ 1) (hd : ∀ j, |d j| ≤ 1)
    (hbal : ∑ i, e i = 0)
    (ht : |(∑ i, e i * (x i : ℤ)) + ∑ j, d j * (y j : ℤ)| ≤ (K:ℤ)) :
    ∑ j, d j = 0 := by
  have h₁ := lower_spread x s hs hss hx e he hbal
  have h₂ := upper_spread hr y hy d hd
  have hx' := abs_le.mp ht
  have hl := le_abs_self (∑ i, e i * (x i:ℤ))
  have hl' := neg_le_abs (∑ i, e i * (x i:ℤ))
  have hu := le_abs_self ((∑ j, d j * (y j : ℤ)) - (∑ j, d j) * z)
  have hu' := neg_le_abs ((∑ j, d j * (y j : ℤ)) - (∑ j, d j) * z)
  by_contra h
  have hh := abs_pos.mpr h
  have ht' := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ |∑ j, d j| by omega)
    (Int.natCast_nonneg z)
  rw [← abs_of_nonneg (Int.natCast_nonneg z),← abs_mul,abs_of_nonneg (Int.natCast_nonneg z),
    one_mul] at ht'
  exact (not_lt_of_ge ht') (abs_lt.mpr (by constructor <;> omega))

end Gap963
