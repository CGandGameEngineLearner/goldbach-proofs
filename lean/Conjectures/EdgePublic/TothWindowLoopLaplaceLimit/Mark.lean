import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Rotate
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Mesh

noncomputable section
namespace Loop8

variable {d : ℕ}

def mark (F : ℕ → Paths d → ℝ) (k : ℕ) (p : Paths d) : ℝ :=
  1 - Real.exp (-score F k p)

theorem mark_nonneg (F : ℕ → Paths d → ℝ)
    (hr : ∀ k p, F k p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (p : Paths d) :
    0 ≤ mark F k p := by
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (score_mem F k (hr k) p).1))

private lemma exp_neg_diff_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by
  have h := Real.add_one_le_exp (x-y)
  have h₁ := mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr hxy)
  linarith

private lemma exp_neg_diff_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(1 - Real.exp (-x)) - (1 - Real.exp (-y))| ≤ |x-y| := by
  rw [sub_sub_sub_cancel_left]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact exp_neg_diff_le hx h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact exp_neg_diff_le hy h

private lemma score_modulus (F : ℕ → Paths d → ℝ) (k : ℕ)
    (hl : ∀ (p q : Paths d) (u : ℝ), 0 ≤ u →
      (∀ t i, |p t i - q t i| ≤ u) → |F k p - F k q| ≤ u)
    (p q : Paths d) (u : ℝ) (hu : 0 ≤ u) (hpq : ∀ t i, |p t i - q t i| ≤ u) :
    |score F k p - score F k q| ≤ u := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa [score] using hu
  unfold score
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    div_le_iff₀ (by positivity : (0 : ℝ) < k), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => u) (fun _ _ => hl _ _ u hu ?_)).trans ?_
  · exact fun _ i => hpq _ i
  simp [mul_comm]

theorem mark_good (F : ℕ → Paths d → ℝ) (hF : ∀ k, Measurable (F k))
    (hr : ∀ k p, F k p ∈ Set.Icc (0 : ℝ) 1)
    (hl : ∀ k (p q : Paths d) (u : ℝ), 0 ≤ u →
      (∀ t i, |p t i - q t i| ≤ u) → |F k p - F k q| ≤ u)
    (k : ℕ) : LoopObs.Good (k := k) (mark F k) := by
  refine ⟨measurable_const.sub (score_meas F k (hF k)).neg.exp, ?_, ?_, ?_⟩
  · intro p
    rw [abs_of_nonneg (mark_nonneg F hr k p)]
    exact sub_le_self _ (Real.exp_pos _).le
  · intro p q u hu hpq
    exact (exp_neg_diff_abs (score_mem F k (hr k) p).1 (score_mem F k (hr k) q).1).trans
      (score_modulus F k (hl k) p q u hu hpq)
  · intro p
    unfold mark LoopObs.clamped
    rw [score_clip]

end Loop8
