import Conjectures.TriangleLogSaving.Bh03.Powers

noncomputable section

namespace BH26

open PowTail

private lemma abs_mono_exp {f : ℕ → ℝ} {r s : ℝ} (h : Abs f r) (hrs : r ≤ s) :
    Abs f s := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (wt_nn _ _)) (fun n => ?_) h
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hrs) (Real.log_natCast_nonneg n))

private lemma b_abs_right (P : ℕ → Bool) {s : ℝ} (hs : 1 < s) :
    Abs (b P) s := by
  obtain ⟨t,ht,hts⟩ := exists_between hs
  have hsum := (Real.summable_nat_rpow.mpr (neg_lt_neg ht)).mul_left (s-t)⁻¹
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (wt_nn _ _)) (fun n => ?_) hsum
  by_cases hn : n = 0
  · simp [hn, b, gen]
    positivity
  · have hpow : (n : ℝ)^(-t) = wt t n := by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      rfl
    calc
      _ = (|b P n| * wt (s-t) n) * wt t n := by rw [mul_assoc, ← wt_add, sub_add_cancel]
      _ ≤ (s-t)⁻¹ * wt t n :=
        mul_le_mul_of_nonneg_right (b_growth P (sub_pos.mpr hts) n) (wt_nn _ _)
      _ = _ := by rw [hpow]

private lemma a_abs_and_sq {P : ℕ → Bool} {s : ℝ}
    (hb : Abs (b P) s) (hb2 : Sq (b P) s) (he : Abs (e P) s) (he2 : Sq (e P) s) :
    Abs (a P) s ∧ Sq (a P) s := by
  have hadd (n : ℕ) : a P n = b P n + e P n := by unfold e; ring
  unfold Abs at hb he
  unfold Sq at hb2 he2
  constructor
  · refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (wt_nn _ _)) (fun n => ?_) (hb.add he)
    rw [hadd, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (wt_nn _ _)
  · refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (sq_nonneg _) (wt_nn _ _)) (fun n => ?_) ((hb2.add he2).mul_left 2)
    rw [hadd, ← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (wt_nn _ _)
    nlinarith [sq_nonneg (b P n - e P n)]

/-- The common right half-plane for the signed and primitive coefficients.
The abscissa for the proper powers is at most half as large. -/
theorem edge_exists (P : ℕ → Bool) : ∃ α : ℝ, Edge P α := by
  let D : Set ℝ := {s | 0 < s ∧ Abs (b P) s}
  have hD : D.Nonempty := ⟨2, by norm_num, b_abs_right P (by norm_num)⟩
  have hbound : BddBelow D := ⟨0, fun _ hs => hs.1.le⟩
  let α := sInf D
  have hzero : 0 ≤ α := le_csInf hD fun _ hs => hs.1.le
  have hone : α ≤ 1 := by
    by_contra! h
    obtain ⟨s,hs,hsa⟩ := exists_between h
    exact (not_lt_of_ge (csInf_le hbound (show s ∈ D from
      ⟨zero_lt_one.trans hs, b_abs_right P hs⟩))) hsa
  have hb (s : ℝ) (hs : α < s) : Abs (b P) s := by
    obtain ⟨r,hr,hrs⟩ := exists_lt_of_csInf_lt hD hs
    exact abs_mono_exp hr.2 hrs.le
  have he (s : ℝ) (hs : α/2 < s) : Abs (e P) s := by
    exact e_abs P (by linarith) (hb (2*s) (by linarith))
  have he' (s : ℝ) (hs : α/2 < s) : Abs (e P) s ∧ Sq (e P) s := by
    obtain ⟨r,hr,hrs⟩ := exists_between hs
    exact ⟨he s hs, sq_of_growth (he r hr) (e_growth P (sub_pos.mpr hrs))⟩
  refine ⟨α, hzero, hone, ?_, he', ?_⟩
  · intro s hs
    obtain ⟨r,hr,hrs⟩ := exists_between hs
    have hb2 : Sq (b P) s := sq_of_growth (hb r hr)
      ⟨(s-r)⁻¹, b_growth P (sub_pos.mpr hrs)⟩
    obtain ⟨ha,ha2⟩ := he' s (by linarith)
    exact ⟨hb s hs, hb2, a_abs_and_sq (hb s hs) hb2 ha ha2⟩
  · intro s hs hsa habs
    exact (not_lt_of_ge (csInf_le hbound (show s ∈ D from ⟨hs, habs⟩))) hsa

end BH26
