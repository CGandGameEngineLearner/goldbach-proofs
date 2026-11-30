import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import New.Congruences.FirstOrder.DifferenceBounds

/-!
# The terms of a cone sum: holomorphy in the summation variable and a size bound

For prerequisite DR-2 of the Shintani–Cassou-Noguès route to `ERH.DeligneRibetInput`. The terms of
a cone sum in one variable are `m ↦ ∏_τ (a_τ m + b_τ) ^ (-s)` with `a_τ, b_τ > 0`
(`τ` runs over the real embeddings; the product is a norm). Here:

* `New.OddPart.CassouNogues.coneTerm`: the function `w ↦ ∏_τ (a_τ w + b_τ) ^ (-s)` of a complex
  variable `w`;
* `differentiableOn_coneTerm`: it is holomorphic on the half-plane `Re w > -c` as soon as
  `a_τ c ≤ b_τ` for all `τ`;
* `norm_cpow_neg_le`: `‖z ^ (-s)‖ ≤ ‖z‖ ^ (-Re s) · exp(π |Im s|)`;
* `norm_coneTerm_le`: if every `‖a_τ w + b_τ‖` lies between `lo_τ · u` and `hi_τ · u`, then
  `‖coneTerm a b s w‖ ≤ (∏_τ (lo_τ ^ (-σ) + hi_τ ^ (-σ)) · exp(π |Im s|)) · (u ^ (-σ)) ^ r`,
  `σ = Re s`, `r` the number of factors.

These are the two hypotheses of `norm_eulerSeq_le_of_differentiableOn` for the cone terms.
-/

namespace New.OddPart.CassouNogues

lemma norm_cpow_neg_le {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ‖z ^ (-s)‖ ≤ ‖z‖ ^ (-s.re) * Real.exp (Real.pi * |s.im|) := by
  rw [Complex.norm_cpow_of_ne_zero hz, Complex.neg_re, Complex.neg_im, div_eq_mul_inv,
    ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have h3 : -(Complex.arg z * -s.im) = Complex.arg z * s.im := by ring
  have h1 : Complex.arg z * s.im ≤ |Complex.arg z| * |s.im| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |Complex.arg z| * |s.im| ≤ Real.pi * |s.im| :=
    mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  rw [h3]
  exact h1.trans h2

lemma rpow_le_add_of_mem_Icc {lo hi x : ℝ} (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (p : ℝ) :
    x ^ p ≤ lo ^ p + hi ^ p := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (hlo.le.trans h1) h2 hp).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hlo.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hlo h1 hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hlo.le.trans (h1.trans h2)) _))

variable {T : Type*} [Fintype T]

/-- The term of a cone sum as a function of a complex summation variable. -/
noncomputable def coneTerm (a b : T → ℝ) (s w : ℂ) : ℂ :=
  ∏ τ, ((a τ : ℂ) * w + (b τ : ℂ)) ^ (-s)

lemma re_linear_pos {a b c : ℝ} (ha : 0 < a) (hc : a * c ≤ b) {w : ℂ} (hw : -c < w.re) :
    0 < ((a : ℂ) * w + (b : ℂ)).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have h := mul_lt_mul_of_pos_left hw ha
  linarith

lemma differentiableOn_coneTerm (a b : T → ℝ) (c : ℝ) (ha : ∀ τ, 0 < a τ)
    (hc : ∀ τ, a τ * c ≤ b τ) (s : ℂ) :
    DifferentiableOn ℂ (coneTerm a b s) {w : ℂ | -c < w.re} := by
  intro w hw
  have hw' : -c < w.re := hw
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold coneTerm
  refine DifferentiableAt.fun_finsetProd fun τ _ ↦ ?_
  refine DifferentiableAt.cpow_const (by fun_prop) ?_
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (re_linear_pos (ha τ) (hc τ) hw')

lemma norm_coneTerm_le (a b : T → ℝ) (s w : ℂ) (u : ℝ) (hu : 0 < u) (lo hi : T → ℝ)
    (hlo : ∀ τ, 0 < lo τ) (h1 : ∀ τ, lo τ * u ≤ ‖(a τ : ℂ) * w + (b τ : ℂ)‖)
    (h2 : ∀ τ, ‖(a τ : ℂ) * w + (b τ : ℂ)‖ ≤ hi τ * u) :
    ‖coneTerm a b s w‖ ≤
      (∏ τ, ((lo τ) ^ (-s.re) + (hi τ) ^ (-s.re)) * Real.exp (Real.pi * |s.im|)) *
        (u ^ (-s.re)) ^ Fintype.card T := by
  have hterm : ∀ τ, ‖((a τ : ℂ) * w + (b τ : ℂ)) ^ (-s)‖ ≤
      ((lo τ) ^ (-s.re) + (hi τ) ^ (-s.re)) * Real.exp (Real.pi * |s.im|) * u ^ (-s.re) := by
    intro τ
    have hpos : 0 < lo τ * u := mul_pos (hlo τ) hu
    have hz : (a τ : ℂ) * w + (b τ : ℂ) ≠ 0 := by
      intro h0
      have h5 := h1 τ
      rw [h0, norm_zero] at h5
      exact absurd h5 (not_le.2 hpos)
    have hhi : 0 ≤ hi τ := by
      have h3 := (hpos.le.trans (h1 τ)).trans (h2 τ)
      exact nonneg_of_mul_nonneg_left h3 hu
    have h4 := rpow_le_add_of_mem_Icc hpos (h1 τ) (h2 τ) (-s.re)
    rw [Real.mul_rpow (hlo τ).le hu.le, Real.mul_rpow hhi hu.le, ← add_mul] at h4
    calc ‖((a τ : ℂ) * w + (b τ : ℂ)) ^ (-s)‖
        ≤ ‖(a τ : ℂ) * w + (b τ : ℂ)‖ ^ (-s.re) * Real.exp (Real.pi * |s.im|) :=
          norm_cpow_neg_le hz s
      _ ≤ (((lo τ) ^ (-s.re) + (hi τ) ^ (-s.re)) * u ^ (-s.re)) *
            Real.exp (Real.pi * |s.im|) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = _ := by ring
  unfold coneTerm
  rw [Complex.norm_prod]
  calc ∏ τ, ‖((a τ : ℂ) * w + (b τ : ℂ)) ^ (-s)‖
      ≤ ∏ τ, (((lo τ) ^ (-s.re) + (hi τ) ^ (-s.re)) * Real.exp (Real.pi * |s.im|) *
          u ^ (-s.re)) :=
        Finset.prod_le_prod₀ (fun τ _ ↦ norm_nonneg _) fun τ _ ↦ hterm τ
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end New.OddPart.CassouNogues
