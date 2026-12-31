import Mathlib

-- The weights agree with the Poisson averages in the public
-- Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep
-- (Apache-2.0). The grouping argument uses Mathlib's antidiagonal equivalence.
namespace History726
noncomputable section
open Finset

def po (u : ℝ) (i : ℕ) : ℝ := Real.exp (-u) * (u^i / (i.factorial:ℝ))

theorem po_nonneg {u : ℝ} (hu : 0 ≤ u) (i : ℕ) : 0 ≤ po u i := by
  unfold po
  positivity

theorem po_sum (u : ℝ) : ∑' i, po u i = 1 := by
  unfold po
  rw [tsum_mul_left,show (∑' i : ℕ, u^i/(i.factorial:ℝ)) = Real.exp u by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
    ← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem po_summable (u : ℝ) : Summable (po u) :=
  (Real.summable_pow_div_factorial u).mul_left _

theorem po_bounded (u : ℝ) (hu : 0 ≤ u) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    Summable (fun i => po u i * f i) := by
  apply Summable.of_norm_bounded (po_summable u)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (po_nonneg hu i)]
  exact mul_le_of_le_one_right (po_nonneg hu i) (hf i)

theorem po_pair_summable (u : ℝ) (hu : 0 ≤ u) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    Summable (fun p : ℕ × ℕ => po u p.1 * (po u p.2 * f p.1 p.2)) := by
  apply Summable.of_norm_bounded
    ((po_summable u).mul_of_nonneg (po_summable u) (po_nonneg hu) (po_nonneg hu))
  intro p
  rw [Real.norm_eq_abs,← mul_assoc,abs_mul,abs_of_nonneg
    (mul_nonneg (po_nonneg hu p.1) (po_nonneg hu p.2))]
  exact mul_le_of_le_one_right
    (mul_nonneg (po_nonneg hu p.1) (po_nonneg hu p.2)) (hf p.1 p.2)

theorem po_convolution (u : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, po u p.1 * po u p.2) = po (u+u) n := by
  unfold po
  rw [(Commute.refl u).add_pow' n,sum_div,mul_sum,neg_add,Real.exp_add]
  apply sum_congr rfl
  intro p hp
  rw [nsmul_eq_mul,← mem_antidiagonal.mp hp,Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

private theorem po_diagonal {f : ℕ × ℕ → ℝ} (h : Summable f) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) (∑' p, f p) := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  have h' := e.summable_iff.mpr h
  have h'' := h'.hasSum.sigma (fun n => hasSum_fintype _)
  rw [← e.tsum_eq f]
  simpa [e,Function.comp_def,HasAntidiagonal.sigmaAntidiagonalEquivProd,
    Finset.sum_attach] using h''

theorem po_moment (v : ℝ) : HasSum (fun n : ℕ => po v n * (1+n)) (1+v) := by
  have h : HasSum (fun n : ℕ => po v n * n) v := by
    have hx : HasSum (fun n : ℕ => v * po v n) v := by
      simpa [po_sum] using ((po_summable v).hasSum.mul_left v)
    have hshift : HasSum (fun n : ℕ => po v (n+1) * ((n+1:ℕ):ℝ)) v := by
      refine hx.congr_fun (fun i => ?_)
      unfold po
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      field_simp [Nat.factorial_ne_zero]
    apply (hasSum_nat_add_iff' (f:=fun i : ℕ => po v i * i) 1).mp
    simpa using hshift
  simpa [mul_add,po_sum] using (po_summable v).hasSum.add h

set_option maxHeartbeats 800000 in
theorem pair_poisson (u : ℝ) (hu : 0 ≤ u) (f : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (A : ℝ)
    (_hA : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ 1) (hy : ∀ n, |y n| ≤ 1)
    (he : ∀ i j, |f i j - y (i+j)| ≤ A * (1+((i+j:ℕ):ℝ))) :
    |(∑' i, po u i * ∑' j, po u j * f i j) - ∑' n, po (u+u) n * y n| ≤ A*(1+(u+u)) := by
  have hpair := po_pair_summable u hu f hf
  have hdiag := po_diagonal hpair
  have heq := hdiag.tsum_eq
  rw [hpair.tsum_prod] at heq
  simp only [tsum_mul_left] at heq
  rw [← heq, ← hdiag.summable.tsum_sub (po_bounded _ (add_nonneg hu hu) y hy)]
  have hs := hdiag.summable.sub (po_bounded _ (add_nonneg hu hu) y hy)
  have hh := (po_moment (u+u)).mul_left A
  rw [← Real.norm_eq_abs, ← hh.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum ?_ hh.summable)
  intro n
  rw [Real.norm_eq_abs,← po_convolution,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg
    (mul_nonneg (po_nonneg hu p.1) (po_nonneg hu p.2))]
  have h := he p.1 p.2
  rw [mem_antidiagonal.mp hp] at h
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (po_nonneg hu p.1) (po_nonneg hu p.2))).trans ?_
  exact le_of_eq (by ring)

end
end History726
