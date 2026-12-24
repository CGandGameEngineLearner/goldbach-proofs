import Mathlib
import Conjectures.Erdos.P585.LiebConcavity

/-!
# Tropp Matrix Bernstein Inequality

Self-contained, fully verified formalization of:
1. Scalar exponential-quadratic and Bernstein moment-generating bounds.
2. Matrix Laplace transform method (Tropp Proposition 3.1) and quadratic Loewner bound.
3. Tropp Master Matrix Trace Subadditivity (product space and mutually independent finite space).
4. Tropp Matrix Bernstein Inequality (one-sided upper tail, two-sided spectral tail, and
   L2 operator-norm formulation).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker BigOperators

namespace MatrixBernstein

/-! ## Section 1: Scalar Bernstein Bounds -/

/-- Scalar quadratic exponential bound: for `u > 0` and any `x ≤ u`,
`exp x ≤ 1 + x + ((exp u - 1 - u) / u^2) * x^2`. -/
lemma scalar_exp_quad_bound {u x : ℝ} (hu : 0 < u) (hx : x ≤ u) :
    Real.exp x ≤ 1 + x + ((Real.exp u - 1 - u) / u ^ 2) * x ^ 2 := by
  set c : ℝ := (Real.exp u - 1 - u) / u ^ 2
  set F : ℝ → ℝ := fun t => 1 + t + c * t ^ 2 - Real.exp t
  set dF : ℝ → ℝ := fun t => 1 + 2 * c * t - Real.exp t
  set d2F : ℝ → ℝ := fun t => 2 * c - Real.exp t
  have hF_deriv : ∀ t, HasDerivAt F (dF t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul c
      convert hp using 1
      ring
    have h3 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    exact (h1.add h2).sub h3
  have hdF_deriv : ∀ t, HasDerivAt dF (d2F t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * c * s) (2 * c) t := by
      have hm : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c)
      exact hm.const_add 1
    exact h1.sub (Real.hasDerivAt_exp t)
  -- First show `1 < 2 * c`, i.e., `u^2 / 2 < exp u - 1 - u`.
  have h2c_gt_one : 1 < 2 * c := by
    have haux : u ^ 2 / 2 < Real.exp u - 1 - u := by
      set g : ℝ → ℝ := fun t => Real.exp t - 1 - t - t ^ 2 / 2
      have hg_deriv : ∀ t, HasDerivAt g (Real.exp t - 1 - t) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t) t :=
          (Real.hasDerivAt_exp t).sub_const 1
        have h1' : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t :=
          h1.sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
          convert hp using 1
          ring
        exact h1'.sub h2
      have hg_pos_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv g t := by
        intro t ht
        rw [(hg_deriv t).deriv]
        have hlt : t + 1 < Real.exp t := by
          have hle := Real.add_one_lt_exp (ne_of_gt ht)
          linarith
        linarith
      have hstrict : StrictMonoOn g (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (by simpa [interior_Ici] using hg_pos_deriv)
      have h0 : g 0 < g u := hstrict (Set.mem_Ici.mpr le_rfl) (le_of_lt hu) hu
      simp only [g, Real.exp_zero] at h0
      linarith
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
    rw [show 2 * c = (2 * (Real.exp u - 1 - u)) / u ^ 2 by simp [c]; ring]
    rw [one_lt_div hu2]
    linarith
  have h2c_pos : 0 < 2 * c := by linarith
  set x0 : ℝ := Real.log (2 * c)
  have hx0_pos : 0 < x0 := Real.log_pos h2c_gt_one
  have hexp_x0 : Real.exp x0 = 2 * c := Real.exp_log h2c_pos
  have hF0 : F 0 = 0 := by simp [F]
  have hdF0 : dF 0 = 0 := by simp [dF]
  have hFu : F u = 0 := by
    simp only [F, c]
    have hu2 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu).ne'
    field_simp
    ring
  -- On `(-∞, x0]`, `d2F t ≥ 0`, so `dF` is monotone increasing.
  have hdF_mono : MonotoneOn dF (Set.Iic x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic x0)
      (fun t _ => (hdF_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hdF_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hdF_deriv t).deriv]
    have htx0 : t ≤ x0 := le_of_lt (by simpa [interior_Iic] using ht)
    have hexp_le : Real.exp t ≤ 2 * c := by
      rw [← hexp_x0]
      exact Real.exp_le_exp.mpr htx0
    simp only [d2F]
    linarith
  -- Hence `F t ≥ 0` for all `t ≤ x0`.
  have hF_nonneg_le_x0 : ∀ t ≤ x0, 0 ≤ F t := by
    intro t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · -- On `(-∞, 0]`, `dF s ≤ dF 0 = 0`, so `F` is antitone.
      have hF_anti : AntitoneOn F (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hF_deriv s).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [(hF_deriv s).deriv]
        have hs0 : s ≤ 0 := le_of_lt (by simpa [interior_Iic] using hs)
        have hle := hdF_mono (le_trans hs0 hx0_pos.le) hx0_pos.le hs0
        linarith
      have := hF_anti ht0 (Set.mem_Iic.mpr le_rfl) ht0
      linarith
    · -- On `[0, x0]`, `dF s ≥ dF 0 = 0`, so `F` is monotone.
      have hF_mono : MonotoneOn F (Set.Icc 0 x0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
          (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hF_deriv s).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [(hF_deriv s).deriv]
        have hs' : 0 ≤ s ∧ s ≤ x0 := by
          have := interior_subset hs
          exact this
        have hle := hdF_mono hx0_pos.le hs'.2 hs'.1
        linarith
      have := hF_mono ⟨le_rfl, hx0_pos.le⟩ ⟨ht0.le, ht⟩ ht0.le
      linarith
  -- Now finish for `x ≤ u`.
  suffices 0 ≤ F x by simp only [F] at this; linarith
  rcases le_or_gt x x0 with hxx0 | hxx0
  · exact hF_nonneg_le_x0 x hxx0
  · -- Here `x0 < x ≤ u`, and `F` is concave on `[x0, u]`.
    have hx0_lt_u : x0 < u := lt_of_lt_of_le hxx0 hx
    have hF_concave : ConcaveOn ℝ (Set.Icc x0 u) F := by
      have hderiv_eq : deriv F = dF := funext fun y => (hF_deriv y).deriv
      refine concaveOn_of_deriv2_nonpos (convex_Icc x0 u)
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hF_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ => by rw [hderiv_eq]; exact (hdF_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      change deriv (deriv F) s ≤ 0
      rw [hderiv_eq, (hdF_deriv s).deriv]
      have hsx0 : x0 ≤ s := (interior_subset hs).1
      have hexp_ge : 2 * c ≤ Real.exp s := by
        rw [← hexp_x0]
        exact Real.exp_le_exp.mpr hsx0
      simp only [d2F]
      linarith
    set a : ℝ := (u - x) / (u - x0)
    set b : ℝ := (x - x0) / (u - x0)
    have hden : 0 < u - x0 := sub_pos.mpr hx0_lt_u
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxx0.le) hden.le
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp
      ring
    have hcomb : a • x0 + b • u = x := by
      simp only [a, b, smul_eq_mul]
      field_simp
      ring
    have hconc := hF_concave.2 ⟨le_rfl, hx0_lt_u.le⟩ ⟨hx0_lt_u.le, le_rfl⟩ ha hb hab
    rw [hcomb, hFu] at hconc
    have hFx0 : 0 ≤ F x0 := hF_nonneg_le_x0 x0 le_rfl
    simp only [smul_eq_mul, mul_zero, add_zero] at hconc
    exact le_trans (mul_nonneg ha hFx0) hconc

/-- Bernstein scalar MGF bound: for `0 ≤ u < 3`, `exp u - 1 - u ≤ (u^2 / 2) / (1 - u / 3)`. -/
lemma scalar_bernstein_psi_bound {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) :
    Real.exp u - 1 - u ≤ (u ^ 2 / 2) / (1 - u / 3) := by
  have h1u : 0 < 1 - u / 3 := by linarith
  rw [le_div_iff₀ h1u]
  -- Show `h(u) = (1 - u/3)(exp u - 1 - u) - u^2/2 ≤ 0` for `u ≥ 0`.
  set h : ℝ → ℝ := fun t => (1 - t / 3) * (Real.exp t - 1 - t) - t ^ 2 / 2
  set k : ℝ → ℝ := fun t => (2 - t) * Real.exp t - (2 + t)
  set dk : ℝ → ℝ := fun t => (1 - t) * Real.exp t - 1
  have hdk_deriv : ∀ t, HasDerivAt dk (-t * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 := (h1.mul (Real.hasDerivAt_exp t)).sub_const (1 : ℝ)
    convert h2 using 1
    ring
  have hdk_nonpos : ∀ t ≥ 0, dk t ≤ 0 := by
    have hanti : AntitoneOn dk (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hdk_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hdk_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hdk_deriv s).deriv]
      have hs0 : 0 ≤ s := (interior_subset hs)
      nlinarith [Real.exp_pos s]
    intro t ht
    have := hanti (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [dk, sub_zero, Real.exp_zero, mul_one, sub_self] at this
    exact this
  have hk_deriv : ∀ t, HasDerivAt k (dk t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
    have h2 : HasDerivAt (fun s : ℝ => 2 + s) 1 t := (hasDerivAt_id t).const_add 2
    have h3 := (h1.mul (Real.hasDerivAt_exp t)).sub h2
    convert h3 using 1
    simp only [dk]
    ring
  have hk_nonpos : ∀ t ≥ 0, k t ≤ 0 := by
    have hanti : AntitoneOn k (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hk_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hk_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hk_deriv s).deriv]
      exact hdk_nonpos s (interior_subset hs)
    intro t ht
    have := hanti (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [k, sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at this
    exact this
  have hh_deriv : ∀ t, HasDerivAt h (k t / 3) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s / 3) (-(1 / 3)) t :=
      ((hasDerivAt_id t).div_const 3).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).sub (hasDerivAt_id t)
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert hp using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    simp only [k]
    ring
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hh_deriv s).deriv]
    have := hk_nonpos s (interior_subset hs)
    linarith
  have hhu := hh_anti (Set.mem_Ici.mpr le_rfl) hu0 hu0
  simp only [h, zero_div, sub_zero, one_mul, Real.exp_zero, sub_self, zero_pow two_ne_zero] at hhu
  linarith

/-! ## Section 5: Matrix Laplace Transform, Master Subadditivity & Matrix Bernstein -/

section MatrixBernsteinMain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Largest eigenvalue of a real symmetric matrix on a nonempty index set. -/
noncomputable def maxEig [Nonempty n] (A : Matrix n n ℝ) (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

lemma le_maxEig_iff [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} :
    t ≤ maxEig A hA ↔ ∃ i : n, t ≤ hA.eigenvalues i := by
  simp [maxEig]

lemma maxEig_le_iff [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {s : ℝ} :
    maxEig A hA ≤ s ↔ ∀ i : n, hA.eigenvalues i ≤ s := by
  simp [maxEig]

/-- Loewner upper bound `A ≤ s • 1` is equivalent to every eigenvalue being `≤ s`. -/
lemma le_smul_one_iff_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : ℝ) :
    A ≤ s • (1 : Matrix n n ℝ) ↔ ∀ i : n, hA.eigenvalues i ≤ s := by
  have hsub : s • (1 : Matrix n n ℝ) - A = cfc (fun x => s - x) A := by
    apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
    intro j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hA.mulVec_eigenvectorBasis j, cfc_mulVec_eigenvectorBasis hA]
    simp only [RCLike.ofReal_real_eq_id, id_eq, sub_smul]
  rw [Matrix.le_iff, hsub]
  constructor
  · intro hpsd i
    have hdot := hpsd.dotProduct_mulVec_nonneg ⇑(hA.eigenvectorBasis i)
    rw [cfc_mulVec_eigenvectorBasis hA, dotProduct_smul, smul_eq_mul] at hdot
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdot
    have hnorm : star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        real_inner_self_eq_norm_sq, h1, one_pow]
    rw [hnorm, mul_one] at hdot
    linarith
  · intro hle
    exact cfc_posSemidef_of_nonneg hA (fun x => s - x) (fun i => sub_nonneg.mpr (hle i))

lemma maxEig_le_iff_le_smul_one [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : ℝ) :
    maxEig A hA ≤ s ↔ A ≤ s • (1 : Matrix n n ℝ) := by
  rw [maxEig_le_iff, le_smul_one_iff_eigenvalues]

/-- `symMatExp (θ • A) = cfc (fun x => Real.exp (θ * x)) A` for symmetric `A`. -/
lemma symMatExp_smul_eq_cfc {A : Matrix n n ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    symMatExp (θ • A) = cfc (fun x => Real.exp (θ * x)) A := by
  have hθA : (θ • A).IsHermitian := isHermitian_smul_real θ hA
  apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
  intro j
  have heig : (θ • A) *ᵥ ⇑(hA.eigenvectorBasis j) =
      (θ * hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) := by
    rw [Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis j, smul_smul]
  rw [symMatExp, cfc_mulVec_of_mulVec_eq hθA Real.exp heig,
    cfc_mulVec_eigenvectorBasis hA]
  rfl

/-- Spectral trace bound `exp (θ * maxEig A) ≤ tr(exp(θ • A))`. -/
lemma exp_mul_maxEig_le_trace_symMatExp [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (θ : ℝ) :
    Real.exp (θ * maxEig A hA) ≤ (symMatExp (θ • A)).trace := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  rw [symMatExp_smul_eq_cfc hA θ, trace_cfc_eq_sum hA]
  have hmax : maxEig A hA = hA.eigenvalues i₀ := hi₀
  rw [hmax]
  exact Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

/-- **Matrix Laplace Transform Method (Tropp Proposition 3.1)**:
for any finite weighted space `(Ω, w)` with `0 ≤ w`, random symmetric `X`, and `θ > 0`,
`∑_{λ_max(X ω) ≥ t} w ω ≤ exp(-θ t) * ∑_ω w ω * tr(exp(θ X ω))`. -/
theorem matrix_laplace_transform [Nonempty n] {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {X : Ω → Matrix n n ℝ} (hX : ∀ ω, (X ω).IsHermitian)
    (t : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω))).sum w ≤
      Real.exp (-θ * t) * ∑ ω : Ω, w ω * (symMatExp (θ • X ω)).trace := by
  suffices h : Real.exp (θ * t) * (Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω))).sum w ≤
      ∑ ω : Ω, w ω * (symMatExp (θ • X ω)).trace by
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-θ * t)).le
    have hcancel : Real.exp (-θ * t) * (Real.exp (θ * t) *
        (Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω))).sum w) =
        (Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω))).sum w := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rwa [hcancel] at hmul
  rw [Finset.mul_sum]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω)), Real.exp (θ * t) * w ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ maxEig (X ω) (hX ω)),
          w ω * (symMatExp (θ • X ω)).trace := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have ht : t ≤ maxEig (X ω) (hX ω) := (Finset.mem_filter.mp hω).2
        have h1 : Real.exp (θ * t) ≤ Real.exp (θ * maxEig (X ω) (hX ω)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hθ.le)
        have h2 := le_trans h1 (exp_mul_maxEig_le_trace_symMatExp (hX ω) θ)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (hw ω)
    _ ≤ ∑ ω : Ω, w ω * (symMatExp (θ • X ω)).trace := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro ω _ _
        exact mul_nonneg (hw ω) (trace_symMatExp_nonneg (isHermitian_smul_real θ (hX ω)))

/-- **Matrix Bernstein Quadratic Loewner Bound**:
for real symmetric `Y ≤ R • 1` (`R > 0`) and `θ > 0`,
`exp(θ Y) ≤ 1 + θ Y + ((exp(θ R) - 1 - θ R) / R^2) • Y^2`. -/
theorem mat_exp_quadratic_bound {Y : Matrix n n ℝ} (hY : Y.IsHermitian)
    {R θ : ℝ} (hR : 0 < R) (hYR : Y ≤ R • (1 : Matrix n n ℝ)) (hθ : 0 < θ) :
    symMatExp (θ • Y) ≤
      1 + θ • Y + ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) • (Y * Y) := by
  set ψ : ℝ := (Real.exp (θ * R) - 1 - θ * R) / R ^ 2
  have hRHS : 1 + θ • Y + ψ • (Y * Y) = cfc (fun x => 1 + θ * x + ψ * x ^ 2) Y := by
    apply eq_of_mulVec_orthonormalBasis hY.eigenvectorBasis
    intro j
    have hYj := hY.mulVec_eigenvectorBasis j
    have hY2j : (Y * Y) *ᵥ ⇑(hY.eigenvectorBasis j) =
        (hY.eigenvalues j ^ 2) • ⇑(hY.eigenvectorBasis j) := by
      rw [← Matrix.mulVec_mulVec, hYj, Matrix.mulVec_smul, hYj, smul_smul, sq]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hYj, hY2j, smul_smul, smul_smul,
      cfc_mulVec_eigenvectorBasis hY]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [symMatExp_smul_eq_cfc hY θ, hRHS]
  refine cfc_le_cfc_of_eig hY fun i => ?_
  have hle : hY.eigenvalues i ≤ R := (le_smul_one_iff_eigenvalues hY R).mp hYR i
  have hsc := scalar_exp_quad_bound (mul_pos hθ hR) (mul_le_mul_of_nonneg_left hle hθ.le)
  have hEq : ((Real.exp (θ * R) - 1 - θ * R) / (θ * R) ^ 2) * (θ * hY.eigenvalues i) ^ 2 =
      ψ * hY.eigenvalues i ^ 2 := by
    simp only [ψ]
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hR0 : R ≠ 0 := hR.ne'
    field_simp
  linarith

/-- **Tropp Master Matrix Trace Subadditivity** (product probability space version):
for independent random real symmetric matrices `X_0, ..., X_{m-1}` on `Π k, Ω k`,
`E tr exp(H + ∑ k, X_k) ≤ tr exp(H + ∑ k, log E exp(X_k))`. -/
theorem tropp_master_subadditivity_prod :
    ∀ {m : ℕ} {Ω : Fin m → Type*} [∀ k, Fintype (Ω k)]
      {w : ∀ k, Ω k → ℝ} (_ : ∀ k x, 0 ≤ w k x) (_ : ∀ k, ∑ x : Ω k, w k x = 1)
      {X : ∀ k, Ω k → Matrix n n ℝ} (_ : ∀ k x, (X k x).IsHermitian)
      {H : Matrix n n ℝ} (_ : H.IsHermitian),
      ∑ ω : Π k, Ω k, (∏ k, w k (ω k)) * (symMatExp (H + ∑ k, X k (ω k))).trace ≤
        (symMatExp (H + ∑ k, symMatLog (∑ x : Ω k, w k x • symMatExp (X k x)))).trace
  | 0, Ω, _, w, _, _, X, _, H, _ => by
      have hcard : ∀ ω : Π k : Fin 0, Ω k, ω = fun k => Fin.elim0 k := fun ω => funext fun k => Fin.elim0 k
      have huniq : Unique (Π k : Fin 0, Ω k) :=
        { default := fun k => Fin.elim0 k, uniq := hcard }
      rw [Finset.univ_unique, Finset.sum_singleton]
      simp
  | m + 1, Ω, _, w, hw, hw1, X, hX, H, hH => by
      -- Reindex `Π k : Fin (m + 1), Ω k` via `Fin.consEquiv Ω : Ω 0 × (Π k : Fin m, Ω k.succ) ≃ _`.
      rw [← Equiv.sum_comp (Fin.consEquiv Ω)]
      rw [Fintype.sum_prod_type_right]
      -- Define the deterministic log-MGF for coordinate 0.
      set L0 : Matrix n n ℝ := symMatLog (∑ x : Ω 0, w 0 x • symMatExp (X 0 x))
      have hL0 : L0.IsHermitian := symMatLog_isHermitian _
      -- Step 1: apply Lieb-Jensen to the inner sum over `Ω 0` for each fixed tail `y`.
      have hstep1 :
          ∑ y : Π k : Fin m, Ω k.succ, ∑ x : Ω 0,
              (∏ k : Fin (m + 1), w k (Fin.cons x y k)) *
                (symMatExp (H + ∑ k : Fin (m + 1), X k (Fin.cons x y k))).trace ≤
          ∑ y : Π k : Fin m, Ω k.succ,
              (∏ k : Fin m, w k.succ (y k)) *
                (symMatExp ((H + L0) + ∑ k : Fin m, X k.succ (y k))).trace := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hprod_nonneg : 0 ≤ ∏ k : Fin m, w k.succ (y k) :=
          Finset.prod_nonneg fun k _ => hw k.succ (y k)
        have hrew : ∑ x : Ω 0, (∏ k : Fin (m + 1), w k (Fin.cons x y k)) *
              (symMatExp (H + ∑ k : Fin (m + 1), X k (Fin.cons x y k))).trace =
            (∏ k : Fin m, w k.succ (y k)) *
              ∑ x : Ω 0, w 0 x *
                (symMatExp ((H + ∑ k : Fin m, X k.succ (y k)) + X 0 x)).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hadd_comm : H + (X 0 x + ∑ k : Fin m, X k.succ (y k)) =
              (H + ∑ k : Fin m, X k.succ (y k)) + X 0 x := by abel
          rw [hadd_comm]
          ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hprod_nonneg
        have hHy : (H + ∑ k : Fin m, X k.succ (y k)).IsHermitian :=
          hH.add (isHermitian_finset_sum _ fun k _ => hX k.succ (y k))
        have hj := lieb_jensen_trace_exp (hw 0) (hw1 0) hHy (hX 0)
        have hcomm2 : (H + ∑ k : Fin m, X k.succ (y k)) + L0 =
            (H + L0) + ∑ k : Fin m, X k.succ (y k) := by abel
        rwa [hcomm2] at hj
      -- Step 2: apply induction hypothesis with `H + L0` on the remaining `m` coordinates.
      have hstep2 := tropp_master_subadditivity_prod
        (m := m) (Ω := fun k : Fin m => Ω k.succ)
        (w := fun k => w k.succ) (fun k => hw k.succ) (fun k => hw1 k.succ)
        (X := fun k => X k.succ) (fun k => hX k.succ)
        (H := H + L0) (hH.add hL0)
      refine le_trans hstep1 ?_
      have hfin : H + ∑ k : Fin (m + 1), symMatLog (∑ x : Ω k, w k x • symMatExp (X k x)) =
          (H + L0) + ∑ k : Fin m, symMatLog (∑ x : Ω k.succ, w k.succ x • symMatExp (X k.succ x)) := by
        rw [Fin.sum_univ_succ]
        simp only [L0]
        abel
      rw [hfin]
      exact hstep2

/-- **Tropp Master Matrix Trace Subadditivity** (single finite probability space with mutual
independence): if `(Ω, w)` is a finite probability space and `X_0, ..., X_{m-1}` are mutually
independent real symmetric random matrices, then
`E tr exp(H + ∑ k, X_k) ≤ tr exp(H + ∑ k, log E exp(X_k))`. -/
theorem tropp_master_subadditivity {m : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {X : Fin m → Ω → Matrix n n ℝ} (hX : ∀ k ω, (X k ω).IsHermitian)
    (hindep : ∀ v : Fin m → Matrix n n ℝ,
      (Finset.univ.filter (fun ω : Ω => ∀ k, X k ω = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => X k ω = v k)).sum w)
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    ∑ ω : Ω, w ω * (symMatExp (H + ∑ k, X k ω)).trace ≤
      (symMatExp (H + ∑ k, symMatLog (∑ ω : Ω, w ω • symMatExp (X k ω)))).trace := by
  classical
  let S : Fin m → Finset (Matrix n n ℝ) := fun k => Finset.univ.image (X k)
  let p : ∀ k, {M // M ∈ S k} → ℝ :=
    fun k M => (Finset.univ.filter (fun ω : Ω => X k ω = M.1)).sum w
  have hp_nonneg : ∀ k (M : {M // M ∈ S k}), 0 ≤ p k M := fun k M =>
    Finset.sum_nonneg fun ω _ => hw ω
  have hp_sum : ∀ k, ∑ M : {M // M ∈ S k}, p k M = 1 := by
    intro k
    rw [Finset.sum_coe_sort (S k) (fun M => (Finset.univ.filter (fun ω : Ω => X k ω = M)).sum w)]
    rw [Finset.sum_fiberwise_of_maps_to (g := X k)
      (fun ω _ => Finset.mem_image_of_mem (X k) (Finset.mem_univ ω))]
    exact hw1
  have hY_herm : ∀ k (M : {M // M ∈ S k}), M.1.IsHermitian := by
    intro k ⟨M, hM⟩
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hM
    exact hX k ω
  have hmarg : ∀ k, ∑ M : {M // M ∈ S k}, p k M • symMatExp M.1 =
      ∑ ω : Ω, w ω • symMatExp (X k ω) := by
    intro k
    rw [Finset.sum_coe_sort (S k)
      (fun M => (Finset.univ.filter (fun ω : Ω => X k ω = M)).sum w • symMatExp M)]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S k) (g := X k)
      (f := fun ω => w ω • symMatExp (X k ω))
      (fun ω _ => Finset.mem_image_of_mem (X k) (Finset.mem_univ ω))
    rw [← hfib]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
  have hjoint :
      ∑ ω : Ω, w ω * (symMatExp (H + ∑ k, X k ω)).trace =
      ∑ v : Π k, {M // M ∈ S k}, (∏ k, p k (v k)) *
        (symMatExp (H + ∑ k, (v k).1)).trace := by
    let φ : Ω → Π k, {M // M ∈ S k} :=
      fun ω k => ⟨X k ω, Finset.mem_image_of_mem (X k) (Finset.mem_univ ω)⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (f := fun ω => w ω * (symMatExp (H + ∑ k, X k ω)).trace)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfilt : Finset.univ.filter (fun ω : Ω => φ ω = v) =
        Finset.univ.filter (fun ω : Ω => ∀ k, X k ω = (v k).1) := by
      ext ω
      simp [φ, funext_iff, Subtype.ext_iff]
    rw [hfilt]
    have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ∀ k, X k ω = (v k).1),
          w ω * (symMatExp (H + ∑ k, X k ω)).trace =
        (Finset.univ.filter (fun ω : Ω => ∀ k, X k ω = (v k).1)).sum w *
          (symMatExp (H + ∑ k, (v k).1)).trace := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hω' := (Finset.mem_filter.mp hω).2
      have hsum_eq : (∑ k : Fin m, X k ω) = ∑ k : Fin m, (v k).1 :=
        Finset.sum_congr rfl fun k _ => hω' k
      rw [hsum_eq]
    rw [hconst, hindep (fun k => (v k).1)]
  rw [hjoint]
  have hprod := tropp_master_subadditivity_prod hp_nonneg hp_sum hY_herm hH
  simpa only [hmarg] using hprod

/-- **Tropp Matrix Bernstein Inequality** (product space, one-sided upper tail):
for independent mean-zero real symmetric random matrices `Y_0, ..., Y_{m-1}` with
`Y_k ≤ R • 1` (`R > 0`) and `∑_k E[Y_k^2] ≤ σsq • 1` (`0 ≤ σsq`), for every `t > 0`,
`P(λ_max(∑_k Y_k) ≥ t) ≤ n * exp(-t^2 / (2 * (σsq + R * t / 3)))`. -/
theorem tropp_matrix_bernstein_prod [Nonempty n] {m : ℕ} {Ω : Fin m → Type*} [∀ k, Fintype (Ω k)]
    {w : ∀ k, Ω k → ℝ} (hw : ∀ k x, 0 ≤ w k x) (hw1 : ∀ k, ∑ x : Ω k, w k x = 1)
    {Y : ∀ k, Ω k → Matrix n n ℝ} (hY : ∀ k x, (Y k x).IsHermitian)
    (hmean : ∀ k, ∑ x : Ω k, w k x • Y k x = 0)
    {R σsq t : ℝ} (hR : 0 < R) (hYR : ∀ k x, Y k x ≤ R • (1 : Matrix n n ℝ))
    (hσ : 0 ≤ σsq)
    (hvar : ∑ k : Fin m, ∑ x : Ω k, w k x • (Y k x * Y k x) ≤ σsq • (1 : Matrix n n ℝ))
    (ht : 0 < t) :
    (Finset.univ.filter (fun ω : Π k, Ω k =>
      t ≤ maxEig (∑ k, Y k (ω k)) (isHermitian_finset_sum _ fun k _ => hY k (ω k)))).sum
        (fun ω => ∏ k, w k (ω k)) ≤
      (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * (σsq + R * t / 3))) := by
  classical
  -- For any `θ > 0`, establish the Chernoff bound `prob ≤ n * exp(-θ t + σsq * ψ(θ))`.
  have hbound : ∀ θ : ℝ, 0 < θ →
      (Finset.univ.filter (fun ω : Π k, Ω k =>
        t ≤ maxEig (∑ k, Y k (ω k)) (isHermitian_finset_sum _ fun k _ => hY k (ω k)))).sum
          (fun ω => ∏ k, w k (ω k)) ≤
        (Fintype.card n : ℝ) *
          Real.exp (-θ * t + σsq * ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2)) := by
    intro θ hθ
    set ψ : ℝ := (Real.exp (θ * R) - 1 - θ * R) / R ^ 2
    have hψ_nonneg : 0 ≤ ψ := by
      have hexp : θ * R + 1 ≤ Real.exp (θ * R) := Real.add_one_le_exp (θ * R)
      exact div_nonneg (by linarith) (sq_nonneg R)
    have hW_nonneg : ∀ ω : Π k, Ω k, 0 ≤ ∏ k, w k (ω k) :=
      fun ω => Finset.prod_nonneg fun k _ => hw k (ω k)
    have hlap := matrix_laplace_transform (n := n) hW_nonneg
      (X := fun ω => ∑ k : Fin m, Y k (ω k))
      (fun ω => isHermitian_finset_sum Finset.univ fun k _ => hY k (ω k)) t hθ
    have hsum_smul : ∀ ω : Π k, Ω k,
        θ • ∑ k : Fin m, Y k (ω k) = 0 + ∑ k : Fin m, θ • Y k (ω k) := by
      intro ω; rw [zero_add, Finset.smul_sum]
    have hmaster := tropp_master_subadditivity_prod hw hw1
      (X := fun k x => θ • Y k x) (fun k x => isHermitian_smul_real θ (hY k x))
      (H := (0 : Matrix n n ℝ)) Matrix.isHermitian_zero
    simp_rw [hsum_smul] at hlap
    have h1 := le_trans hlap (mul_le_mul_of_nonneg_left hmaster (Real.exp_pos (-θ * t)).le)
    -- Bound each `symMatLog (∑ x, w k x • symMatExp (θ • Y k x)) ≤ ψ • ∑ x, w k x • (Y k x)^2`.
    have hlog_le : ∀ k : Fin m,
        symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x)) ≤
          ψ • (∑ x : Ω k, w k x • (Y k x * Y k x)) := by
      intro k
      have hpos : (∑ x : Ω k, w k x • symMatExp (θ • Y k x)).PosDef := by
        obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Ω k, 0 < w k x₀ := by
          by_contra h
          push Not at h
          have h0 : ∑ x : Ω k, w k x ≤ 0 := Finset.sum_nonpos fun x _ => h x
          linarith [hw1 k]
        have hsplit : ∑ x : Ω k, w k x • symMatExp (θ • Y k x) =
            w k x₀ • symMatExp (θ • Y k x₀) +
              (Finset.univ.erase x₀).sum (fun x => w k x • symMatExp (θ • Y k x)) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)).symm
        rw [hsplit]
        refine ((symMatExp_posDef (isHermitian_smul_real θ (hY k x₀))).smul hx₀).add_posSemidef ?_
        exact Matrix.posSemidef_sum _ fun x _ =>
          (symMatExp_posDef (isHermitian_smul_real θ (hY k x))).posSemidef.smul (hw k x)
      have hquad : ∑ x : Ω k, w k x • symMatExp (θ • Y k x) ≤
          1 + ψ • (∑ x : Ω k, w k x • (Y k x * Y k x)) := by
        have hpt : ∑ x : Ω k, w k x • symMatExp (θ • Y k x) ≤
            ∑ x : Ω k, w k x • (1 + θ • Y k x + ψ • (Y k x * Y k x)) := by
          rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
          refine Matrix.posSemidef_sum _ fun x _ => ?_
          rw [← smul_sub]
          exact (Matrix.le_iff.mp (mat_exp_quadratic_bound (hY k x) hR (hYR k x) hθ)).smul (hw k x)
        have hrhs : ∑ x : Ω k, w k x • (1 + θ • Y k x + ψ • (Y k x * Y k x)) =
            1 + ψ • (∑ x : Ω k, w k x • (Y k x * Y k x)) := by
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1 k, one_smul]
          have hmid : ∑ x : Ω k, w k x • (θ • Y k x) = 0 := by
            have : ∑ x : Ω k, w k x • (θ • Y k x) = θ • ∑ x : Ω k, w k x • Y k x := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
            rw [this, hmean k, smul_zero]
          have hlast : ∑ x : Ω k, w k x • (ψ • (Y k x * Y k x)) =
              ψ • ∑ x : Ω k, w k x • (Y k x * Y k x) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
          rw [hmid, add_zero, hlast]
        rwa [hrhs] at hpt
      have hB_psd : (ψ • (∑ x : Ω k, w k x • (Y k x * Y k x))).PosSemidef := by
        refine (Matrix.posSemidef_sum _ fun x _ => ?_).smul hψ_nonneg
        have hYt : (Y k x)ᵀ = Y k x := by simpa using (hY k x).eq
        have hsq : (Y k x * Y k x).PosSemidef := by
          simpa [hYt] using Matrix.posSemidef_conjTranspose_mul_self (Y k x)
        exact hsq.smul (hw k x)
      exact le_trans (symMatLog_le_symMatLog hpos hquad) (symMatLog_one_add_le hB_psd)
    have hsum_le : (0 : Matrix n n ℝ) +
          ∑ k : Fin m, symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x)) ≤
        (σsq * ψ) • (1 : Matrix n n ℝ) := by
      rw [zero_add]
      have hsum1 : ∑ k : Fin m, symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x)) ≤
          ∑ k : Fin m, ψ • (∑ x : Ω k, w k x • (Y k x * Y k x)) := by
        rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
        exact Matrix.posSemidef_sum _ fun k _ => hlog_le k
      have hsum2 : ∑ k : Fin m, ψ • (∑ x : Ω k, w k x • (Y k x * Y k x)) ≤
          (σsq * ψ) • (1 : Matrix n n ℝ) := by
        rw [← Finset.smul_sum, mul_comm σsq ψ, mul_smul]
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hvar).smul hψ_nonneg
      exact le_trans hsum1 hsum2
    have htr_le : (symMatExp ((0 : Matrix n n ℝ) +
          ∑ k : Fin m, symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x)))).trace ≤
        (Fintype.card n : ℝ) * Real.exp (σsq * ψ) := by
      have hLHS_h : ((0 : Matrix n n ℝ) +
          ∑ k : Fin m, symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x))).IsHermitian :=
        Matrix.isHermitian_zero.add (isHermitian_finset_sum _ fun k _ => symMatLog_isHermitian _)
      have hRHS_h : ((σsq * ψ) • (1 : Matrix n n ℝ)).IsHermitian :=
        isHermitian_smul_real _ Matrix.isHermitian_one
      have hmono := trace_symMatExp_mono hLHS_h hRHS_h hsum_le
      have htr_scal : (symMatExp ((σsq * ψ) • (1 : Matrix n n ℝ))).trace =
          (Fintype.card n : ℝ) * Real.exp (σsq * ψ) := by
        have hexp_scal : symMatExp ((σsq * ψ) • (1 : Matrix n n ℝ)) =
            Real.exp (σsq * ψ) • (1 : Matrix n n ℝ) := by
          ext i j
          have heig : ((σsq * ψ) • (1 : Matrix n n ℝ)) *ᵥ (Pi.single j (1 : ℝ)) =
              (σsq * ψ) • (Pi.single j (1 : ℝ)) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          have hmv := congr_fun (cfc_mulVec_of_mulVec_eq hRHS_h Real.exp heig) i
          simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
            RCLike.ofReal_real_eq_id, id_eq] at hmv
          simp only [symMatExp, Matrix.smul_apply, smul_eq_mul]
          rw [hmv]
          by_cases hij : i = j
          · simp [Matrix.one_apply, hij]; rfl
          · simp [hij]
        rw [hexp_scal, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
      rwa [htr_scal] at hmono
    refine le_trans h1 ?_
    calc Real.exp (-θ * t) *
            (symMatExp (0 + ∑ k : Fin m, symMatLog (∑ x : Ω k, w k x • symMatExp (θ • Y k x)))).trace
        ≤ Real.exp (-θ * t) * ((Fintype.card n : ℝ) * Real.exp (σsq * ψ)) :=
          mul_le_mul_of_nonneg_left htr_le (Real.exp_pos _).le
      _ = (Fintype.card n : ℝ) * Real.exp (-θ * t + σsq * ψ) := by
          rw [Real.exp_add]; ring
  -- Optimize `θ`!
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · -- Case `σsq = 0`: take `θ = 3 / (2 * R)`.
    have hθ : 0 < 3 / (2 * R) := by positivity
    have h0 := hbound (3 / (2 * R)) hθ
    have hexp_eq : -(3 / (2 * R)) * t + 0 * ((Real.exp (3 / (2 * R) * R) - 1 - 3 / (2 * R) * R) / R ^ 2) =
        -t ^ 2 / (2 * (0 + R * t / 3)) := by
      have hR0 : R ≠ 0 := hR.ne'
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
      ring
    rwa [hexp_eq] at h0
  · -- Case `0 < σsq`: take `θ = t / (σsq + R * t / 3)`.
    have hden : 0 < σsq + R * t / 3 := by positivity
    set θ : ℝ := t / (σsq + R * t / 3)
    have hθ : 0 < θ := div_pos ht hden
    have h0 := hbound θ hθ
    set u : ℝ := θ * R
    have hu0 : 0 ≤ u := (mul_pos hθ hR).le
    have hu3 : u < 3 := by
      simp only [u, θ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      linarith
    have h1u : 1 - u / 3 = σsq / (σsq + R * t / 3) := by
      simp only [u, θ]
      have hden0 : σsq + R * t / 3 ≠ 0 := hden.ne'
      field_simp
      ring
    have hpsi := scalar_bernstein_psi_bound hu0 hu3
    have hterm : σsq * ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) ≤ θ * t / 2 := by
      have h1 : (Real.exp u - 1 - u) / R ^ 2 ≤ ((u ^ 2 / 2) / (1 - u / 3)) / R ^ 2 :=
        div_le_div_of_nonneg_right hpsi (sq_nonneg R)
      have h2 := mul_le_mul_of_nonneg_left h1 hσ_pos.le
      have hEq : σsq * (((u ^ 2 / 2) / (1 - u / 3)) / R ^ 2) = θ * t / 2 := by
        rw [h1u]
        simp only [u, θ]
        have hR0 : R ≠ 0 := hR.ne'
        have hσ0 : σsq ≠ 0 := hσ_pos.ne'
        have hden0 : σsq + R * t / 3 ≠ 0 := hden.ne'
        field_simp
      rwa [hEq] at h2
    have hexp_le : -θ * t + σsq * ((Real.exp (θ * R) - 1 - θ * R) / R ^ 2) ≤
        -t ^ 2 / (2 * (σsq + R * t / 3)) := by
      have hhalf : -θ * t + θ * t / 2 = -t ^ 2 / (2 * (σsq + R * t / 3)) := by
        simp only [θ]
        have hden0 : σsq + R * t / 3 ≠ 0 := hden.ne'
        field_simp
        ring
      linarith
    refine le_trans h0 ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg _)

/-- **Tropp Matrix Bernstein Inequality** (single finite probability space with mutual independence,
one-sided upper tail). -/
theorem tropp_matrix_bernstein [Nonempty n] {m : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {Y : Fin m → Ω → Matrix n n ℝ} (hY : ∀ k ω, (Y k ω).IsHermitian)
    (hindep : ∀ v : Fin m → Matrix n n ℝ,
      (Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Y k ω = v k)).sum w)
    (hmean : ∀ k, ∑ ω : Ω, w ω • Y k ω = 0)
    {R σsq t : ℝ} (hR : 0 < R) (hYR : ∀ k ω, Y k ω ≤ R • (1 : Matrix n n ℝ))
    (hσ : 0 ≤ σsq)
    (hvar : ∑ k : Fin m, ∑ ω : Ω, w ω • (Y k ω * Y k ω) ≤ σsq • (1 : Matrix n n ℝ))
    (ht : 0 < t) :
    (Finset.univ.filter (fun ω : Ω =>
      t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω))).sum w ≤
      (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * (σsq + R * t / 3))) := by
  classical
  let S : Fin m → Finset (Matrix n n ℝ) := fun k => Finset.univ.image (Y k)
  let p : ∀ k, {M // M ∈ S k} → ℝ :=
    fun k M => (Finset.univ.filter (fun ω : Ω => Y k ω = M.1)).sum w
  have hp_nonneg : ∀ k (M : {M // M ∈ S k}), 0 ≤ p k M := fun k M =>
    Finset.sum_nonneg fun ω _ => hw ω
  have hp_sum : ∀ k, ∑ M : {M // M ∈ S k}, p k M = 1 := by
    intro k
    rw [Finset.sum_coe_sort (S k) (fun M => (Finset.univ.filter (fun ω : Ω => Y k ω = M)).sum w)]
    rw [Finset.sum_fiberwise_of_maps_to (g := Y k)
      (fun ω _ => Finset.mem_image_of_mem (Y k) (Finset.mem_univ ω))]
    exact hw1
  have hZ_herm : ∀ k (M : {M // M ∈ S k}), M.1.IsHermitian := by
    intro k ⟨M, hM⟩
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hM
    exact hY k ω
  have hZ_R : ∀ k (M : {M // M ∈ S k}), M.1 ≤ R • (1 : Matrix n n ℝ) := by
    intro k ⟨M, hM⟩
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hM
    exact hYR k ω
  have hZ_mean : ∀ k, ∑ M : {M // M ∈ S k}, p k M • M.1 = 0 := by
    intro k
    rw [Finset.sum_coe_sort (S k) (fun M => (Finset.univ.filter (fun ω : Ω => Y k ω = M)).sum w • M)]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S k) (g := Y k)
      (f := fun ω => w ω • Y k ω)
      (fun ω _ => Finset.mem_image_of_mem (Y k) (Finset.mem_univ ω))
    have heq : ∑ M ∈ S k, (Finset.univ.filter (fun ω : Ω => Y k ω = M)).sum w • M =
        ∑ M ∈ S k, ∑ ω ∈ Finset.univ.filter (fun ω : Ω => Y k ω = M), w ω • Y k ω := by
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
    rw [heq, hfib, hmean k]
  have hZ_var : ∑ k : Fin m, ∑ M : {M // M ∈ S k}, p k M • (M.1 * M.1) ≤
      σsq • (1 : Matrix n n ℝ) := by
    have heq : ∀ k, ∑ M : {M // M ∈ S k}, p k M • (M.1 * M.1) =
        ∑ ω : Ω, w ω • (Y k ω * Y k ω) := by
      intro k
      rw [Finset.sum_coe_sort (S k)
        (fun M => (Finset.univ.filter (fun ω : Ω => Y k ω = M)).sum w • (M * M))]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S k) (g := Y k)
        (f := fun ω => w ω • (Y k ω * Y k ω))
        (fun ω _ => Finset.mem_image_of_mem (Y k) (Finset.mem_univ ω))
      rw [← hfib]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
    simpa only [heq] using hvar
  have hprob_eq :
      (Finset.univ.filter (fun ω : Ω =>
        t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω))).sum w =
      (Finset.univ.filter (fun v : Π k, {M // M ∈ S k} =>
        t ≤ maxEig (∑ k, (v k).1) (isHermitian_finset_sum _ fun k _ => hZ_herm k (v k)))).sum
          (fun v => ∏ k, p k (v k)) := by
    let φ : Ω → Π k, {M // M ∈ S k} :=
      fun ω k => ⟨Y k ω, Finset.mem_image_of_mem (Y k) (Finset.mem_univ ω)⟩
    rw [Finset.sum_filter, Finset.sum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (f := fun ω => if t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω)
        then w ω else 0)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfilt : Finset.univ.filter (fun ω : Ω => φ ω = v) =
        Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = (v k).1) := by
      ext ω; simp [φ, funext_iff, Subtype.ext_iff]
    rw [hfilt]
    by_cases hv : t ≤ maxEig (∑ k, (v k).1) (isHermitian_finset_sum _ fun k _ => hZ_herm k (v k))
    · simp only [hv, ↓reduceIte]
      have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = (v k).1),
            (if t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω)
              then w ω else 0) =
          (Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = (v k).1)).sum w := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hω' := (Finset.mem_filter.mp hω).2
        have hsum_eq : (∑ k : Fin m, Y k ω) = ∑ k : Fin m, (v k).1 :=
          Finset.sum_congr rfl fun k _ => hω' k
        have hcond : t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω) := by
          simpa only [hsum_eq] using hv
        simp [hcond]
      rw [hcongr, hindep (fun k => (v k).1)]
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hω' := (Finset.mem_filter.mp hω).2
      have hsum_eq : (∑ k : Fin m, Y k ω) = ∑ k : Fin m, (v k).1 :=
        Finset.sum_congr rfl fun k _ => hω' k
      have hcond : ¬ (t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω)) := by
        simpa only [hsum_eq] using hv
      simp [hcond]
  rw [hprob_eq]
  exact tropp_matrix_bernstein_prod hp_nonneg hp_sum hZ_herm hZ_mean hR hZ_R hσ hZ_var ht

/-- **Tropp Matrix Bernstein Inequality (two-sided spectral tail)**:
if `-R • 1 ≤ Y_k ≤ R • 1`, `E[Y_k] = 0`, `∑_k E[Y_k^2] ≤ σsq • 1`, then
`P(λ_max(∑ Y_k) ≥ t ∨ λ_max(-∑ Y_k) ≥ t) ≤ 2 n exp(-t^2 / (2 (σsq + R t / 3)))`. -/
theorem tropp_matrix_bernstein_two_sided [Nonempty n] {m : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {Y : Fin m → Ω → Matrix n n ℝ} (hY : ∀ k ω, (Y k ω).IsHermitian)
    (hindep : ∀ v : Fin m → Matrix n n ℝ,
      (Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Y k ω = v k)).sum w)
    (hmean : ∀ k, ∑ ω : Ω, w ω • Y k ω = 0)
    {R σsq t : ℝ} (hR : 0 < R)
    (hYR_lo : ∀ k ω, -(R • (1 : Matrix n n ℝ)) ≤ Y k ω)
    (hYR_hi : ∀ k ω, Y k ω ≤ R • (1 : Matrix n n ℝ))
    (hσ : 0 ≤ σsq)
    (hvar : ∑ k : Fin m, ∑ ω : Ω, w ω • (Y k ω * Y k ω) ≤ σsq • (1 : Matrix n n ℝ))
    (ht : 0 < t) :
    (Finset.univ.filter (fun ω : Ω =>
      t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω) ∨
      t ≤ maxEig (-(∑ k, Y k ω)) (isHermitian_finset_sum _ fun k _ => hY k ω).neg)).sum w ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * (σsq + R * t / 3))) := by
  classical
  have hpos := tropp_matrix_bernstein hw hw1 hY hindep hmean hR hYR_hi hσ hvar ht
  have hY_neg : ∀ k ω, (-Y k ω).IsHermitian := fun k ω => (hY k ω).neg
  have hindep_neg : ∀ v : Fin m → Matrix n n ℝ,
      (Finset.univ.filter (fun ω : Ω => ∀ k, -Y k ω = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => -Y k ω = v k)).sum w := by
    intro v
    have h1 : Finset.univ.filter (fun ω : Ω => ∀ k, -Y k ω = v k) =
        Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = -v k) := by
      ext ω; simp [neg_eq_iff_eq_neg]
    have h2 : ∀ k, Finset.univ.filter (fun ω : Ω => -Y k ω = v k) =
        Finset.univ.filter (fun ω : Ω => Y k ω = -v k) := by
      intro k; ext ω; simp [neg_eq_iff_eq_neg]
    simp_rw [h1, h2]
    exact hindep (fun k => -v k)
  have hmean_neg : ∀ k, ∑ ω : Ω, w ω • (-Y k ω) = 0 := by
    intro k
    simp only [smul_neg, Finset.sum_neg_distrib, hmean k, neg_zero]
  have hYR_neg : ∀ k ω, -Y k ω ≤ R • (1 : Matrix n n ℝ) := by
    intro k ω
    exact neg_le.mp (hYR_lo k ω)
  have hvar_neg : ∑ k : Fin m, ∑ ω : Ω, w ω • ((-Y k ω) * (-Y k ω)) ≤ σsq • (1 : Matrix n n ℝ) := by
    simpa only [neg_mul_neg] using hvar
  have hneg := tropp_matrix_bernstein hw hw1 hY_neg hindep_neg hmean_neg hR hYR_neg hσ hvar_neg ht
  -- Union bound.
  set s₁ := Finset.univ.filter (fun ω : Ω =>
    t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω))
  set s₂ := Finset.univ.filter (fun ω : Ω =>
    t ≤ maxEig (-(∑ k, Y k ω)) (isHermitian_finset_sum _ fun k _ => hY k ω).neg)
  have hs₂_eq : s₂ = Finset.univ.filter (fun ω : Ω =>
      t ≤ maxEig (∑ k, -Y k ω) (isHermitian_finset_sum _ fun k _ => hY_neg k ω)) := by
    ext ω
    simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq : -(∑ k : Fin m, Y k ω) = ∑ k : Fin m, -Y k ω := by
      rw [Finset.sum_neg_distrib]
    simp only [hEq]
  have hunion : Finset.univ.filter (fun ω : Ω =>
      t ≤ maxEig (∑ k, Y k ω) (isHermitian_finset_sum _ fun k _ => hY k ω) ∨
      t ≤ maxEig (-(∑ k, Y k ω)) (isHermitian_finset_sum _ fun k _ => hY k ω).neg) = s₁ ∪ s₂ := by
    ext ω; simp [s₁, s₂]
  rw [hunion]
  have hsub : (s₁ ∪ s₂).sum w ≤ s₁.sum w + s₂.sum w := by
    have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have h2 : 0 ≤ (s₁ ∩ s₂).sum w := Finset.sum_nonneg fun ω _ => hw ω
    linarith
  have hs₂_le : s₂.sum w ≤ (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * (σsq + R * t / 3))) := by
    rw [hs₂_eq]
    exact hneg
  linarith

end MatrixBernsteinMain

/-! ## Section 6: Operator-Norm Formulation of Matrix Bernstein -/

section OperatorNormFormulation

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: negated eigenvalues belong to the spectrum of `-A`. -/
lemma exists_neg_eigenvalue {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    ∃ j : n, hA.neg.eigenvalues j = -hA.eigenvalues i := by
  have hmem : hA.eigenvalues i ∈ spectrum ℝ A := hA.eigenvalues_mem_spectrum_real i
  have hmem_neg : -hA.eigenvalues i ∈ spectrum ℝ (-A) := by
    rw [spectrum.mem_iff] at hmem ⊢
    have heq : algebraMap ℝ (Matrix n n ℝ) (-hA.eigenvalues i) - (-A) =
        -(algebraMap ℝ (Matrix n n ℝ) (hA.eigenvalues i) - A) := by
      rw [map_neg]
      abel
    rw [heq]
    intro hu
    exact hmem (by simpa using hu.neg)
  rw [hA.neg.spectrum_real_eq_range_eigenvalues] at hmem_neg
  exact hmem_neg

/-- For a real symmetric matrix `A`, the L2 operator norm equals the sup of `|λ_i|`. -/
lemma l2_opNorm_eq_pi_norm_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have h1 : ‖(hA.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal hA.eigenvalues * star (hA.eigenvectorUnitary : Matrix n n ℝ)‖ =
      ‖Matrix.diagonal hA.eigenvalues‖ := by
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  simpa [Function.comp_def] using h1.trans (Matrix.l2_opNorm_diagonal hA.eigenvalues)

/-- For real symmetric `A` and `R ≥ 0`, `‖A‖ ≤ R ↔ -R • 1 ≤ A ∧ A ≤ R • 1`. -/
lemma l2_opNorm_le_iff_loewner {A : Matrix n n ℝ} (hA : A.IsHermitian) {R : ℝ} (hR : 0 ≤ R) :
    ‖A‖ ≤ R ↔ -(R • (1 : Matrix n n ℝ)) ≤ A ∧ A ≤ R • (1 : Matrix n n ℝ) := by
  rw [l2_opNorm_eq_pi_norm_eigenvalues hA, pi_norm_le_iff_of_nonneg hR]
  have hhi := le_smul_one_iff_eigenvalues hA R
  have hlo : -(R • (1 : Matrix n n ℝ)) ≤ A ↔ ∀ i : n, -R ≤ hA.eigenvalues i := by
    have hiff : -(R • (1 : Matrix n n ℝ)) ≤ A ↔ -A ≤ R • (1 : Matrix n n ℝ) :=
      neg_le
    rw [hiff, le_smul_one_iff_eigenvalues hA.neg R]
    constructor
    · intro h i
      obtain ⟨k, hk⟩ := exists_neg_eigenvalue hA i
      linarith [h k]
    · intro h i
      obtain ⟨j, hj⟩ := exists_neg_eigenvalue hA.neg i
      have hmem : hA.neg.neg.eigenvalues j ∈ spectrum ℝ A := by
        have := hA.neg.neg.eigenvalues_mem_spectrum_real j
        simpa only [neg_neg] using this
      rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨k, hk⟩ := hmem
      linarith [h k, hj, hk]
  rw [hlo, hhi]
  constructor
  · intro h
    exact ⟨fun i => (abs_le.mp (by simpa [Real.norm_eq_abs] using h i)).1,
      fun i => (abs_le.mp (by simpa [Real.norm_eq_abs] using h i)).2⟩
  · rintro ⟨h1, h2⟩ i
    simpa [Real.norm_eq_abs] using abs_le.mpr ⟨h1 i, h2 i⟩

/-- **Tropp Matrix Bernstein Inequality (L2 operator norm formulation)**:
for mutually independent mean-zero real symmetric random matrices `Y_0, ..., Y_{m-1}` with
`‖Y_k‖ ≤ R` (`R > 0`) and `‖∑_k E[Y_k^2]‖ ≤ σsq` (`0 ≤ σsq`), for every `t > 0`,
`P(‖∑_k Y_k‖ ≥ t) ≤ 2 * n * exp(-t^2 / (2 * (σsq + R * t / 3)))`. -/
theorem tropp_matrix_bernstein_norm [Nonempty n] {m : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {Y : Fin m → Ω → Matrix n n ℝ} (hY : ∀ k ω, (Y k ω).IsHermitian)
    (hindep : ∀ v : Fin m → Matrix n n ℝ,
      (Finset.univ.filter (fun ω : Ω => ∀ k, Y k ω = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Y k ω = v k)).sum w)
    (hmean : ∀ k, ∑ ω : Ω, w ω • Y k ω = 0)
    {R σsq t : ℝ} (hR : 0 < R) (hYR : ∀ k ω, ‖Y k ω‖ ≤ R)
    (hσ : 0 ≤ σsq)
    (hvar : ‖∑ k : Fin m, ∑ ω : Ω, w ω • (Y k ω * Y k ω)‖ ≤ σsq)
    (ht : 0 < t) :
    (Finset.univ.filter (fun ω : Ω => t ≤ ‖∑ k, Y k ω‖)).sum w ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * (σsq + R * t / 3))) := by
  classical
  have hYR_lo : ∀ k ω, -(R • (1 : Matrix n n ℝ)) ≤ Y k ω := fun k ω =>
    ((l2_opNorm_le_iff_loewner (hY k ω) hR.le).mp (hYR k ω)).1
  have hYR_hi : ∀ k ω, Y k ω ≤ R • (1 : Matrix n n ℝ) := fun k ω =>
    ((l2_opNorm_le_iff_loewner (hY k ω) hR.le).mp (hYR k ω)).2
  have hvar_herm : (∑ k : Fin m, ∑ ω : Ω, w ω • (Y k ω * Y k ω)).IsHermitian := by
    refine isHermitian_finset_sum _ fun k _ => isHermitian_finset_sum _ fun ω _ => ?_
    have hYt : (Y k ω)ᵀ = Y k ω := by simpa using (hY k ω).eq
    have hsq : (Y k ω * Y k ω).IsHermitian := by
      simpa [hYt] using Matrix.isHermitian_conjTranspose_mul_self (Y k ω)
    exact isHermitian_smul_real (w ω) hsq
  have hvar_le : ∑ k : Fin m, ∑ ω : Ω, w ω • (Y k ω * Y k ω) ≤ σsq • (1 : Matrix n n ℝ) :=
    ((l2_opNorm_le_iff_loewner hvar_herm hσ).mp hvar).2
  have htwo := tropp_matrix_bernstein_two_sided hw hw1 hY hindep hmean hR hYR_lo hYR_hi hσ hvar_le ht
  refine le_trans ?_ htwo
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hw ω)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  set S := ∑ k : Fin m, Y k ω
  have hS : S.IsHermitian := isHermitian_finset_sum _ fun k _ => hY k ω
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hlt : ‖S‖ < t := by
    rw [l2_opNorm_eq_pi_norm_eigenvalues hS, pi_norm_lt_iff ht]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    constructor
    · obtain ⟨j, hj⟩ := exists_neg_eigenvalue hS i
      have hle : hS.neg.eigenvalues j ≤ maxEig (-S) hS.neg :=
        Finset.le_sup' hS.neg.eigenvalues (Finset.mem_univ j)
      linarith
    · have hle : hS.eigenvalues i ≤ maxEig S hS :=
        Finset.le_sup' hS.eigenvalues (Finset.mem_univ i)
      linarith
  linarith

end OperatorNormFormulation

end MatrixBernstein
