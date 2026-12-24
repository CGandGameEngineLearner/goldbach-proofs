import Mathlib
import Conjectures.Erdos.P585.ProbFoundations

/-!
# Bernstein, Multiplicative Chernoff, and Section 9 Even-Cycle Packing

Self-contained probabilistic concentration and graph-theoretic packing toolkit in
`Conjectures.Erdos.P585`, building on `Conjectures.Erdos.P585.ProbFoundations`:
1. Scalar Bernstein's inequality (`bernstein_exp_bound`, `bernstein_mgf_lemma`,
   `bernstein_ineq`, `bernstein_ineq_lower`, `bernstein_ineq_abs`,
   `bernstein_ineq_centered`) for mutually independent bounded random variables.
2. Multiplicative Chernoff bounds (`chernoff_unit_mgf`, `chernoff_upper`,
   `chernoff_upper_large_exp`, `chernoff_upper_large`, `chernoff_lower`,
   `chernoff_two_sided`) for mutually independent `[0, 1]`-valued random variables.
3. Section 9 even-cycle existence and greedy vertex-disjoint short-cycle packing
   (`CycleIn`, `even_length_of_isBipartite`, `bipartite_exists_even_cycle`,
   `bipartite_exists_even_cycle_of_excess`, `greedy_disjoint_cycles`,
   `sec9_even_cycle_packing_step`).
-/

namespace Conjectures.Erdos.P585

/-! ## Section 1: Scalar Bernstein's Inequality -/

/-- For all `u ≤ 0`, `exp u ≤ 1 + u + u^2 / 2`. -/
lemma exp_le_one_add_add_half_sq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
  let h' : ℝ → ℝ := fun x => 1 + x - Real.exp x
  have hh_deriv : ∀ x, HasDerivAt h (h' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const 2 using 1
      ring
    exact (h1.add h2).sub (Real.hasDerivAt_exp x)
  have hh_diff : Differentiable ℝ h := fun x => (hh_deriv x).differentiableAt
  have hh_anti : Antitone h :=
    antitone_of_deriv_nonpos hh_diff (fun x => by
      rw [(hh_deriv x).deriv]
      simp only [h']
      linarith [Real.add_one_le_exp x])
  have h0 : h 0 ≤ h u := hh_anti hu
  have hzero : h 0 = 0 := by simp [h]
  rw [hzero] at h0
  simp only [h] at h0
  linarith

/-- Helper derivative for `(a - x / 3) * exp x`. -/
lemma hasDerivAt_sub_div_three_mul_exp (a x : ℝ) :
    HasDerivAt (fun y : ℝ => (a - y / 3) * Real.exp y)
      ((a - 1 / 3 - x / 3) * Real.exp x) x := by
  have hd : HasDerivAt (fun y : ℝ => a + (-(1 / 3)) * y) (-(1 / 3)) x := by
    have h1 := (hasDerivAt_id x).const_mul (-(1 / 3 : ℝ))
    rw [mul_one] at h1
    exact h1.const_add a
  have hlin : HasDerivAt (fun y : ℝ => a - y / 3) (-(1 / 3)) x := by
    have hfun : (fun y : ℝ => a + (-(1 / 3)) * y) = (fun y : ℝ => a - y / 3) := by
      ext y; ring
    rwa [hfun] at hd
  have hmul := hlin.mul (Real.hasDerivAt_exp x)
  have hder : -(1 / 3) * Real.exp x + (a - x / 3) * Real.exp x =
      (a - 1 / 3 - x / 3) * Real.exp x := by ring
  rwa [hder] at hmul

/-- For all `u ≥ 0`, `(1 - u / 3) * exp u ≤ 1 + (2 / 3) * u + u^2 / 6`. -/
lemma exp_mul_one_sub_div_three_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (1 - u / 3) * Real.exp u ≤ 1 + 2 / 3 * u + u ^ 2 / 6 := by
  let f₀ : ℝ → ℝ := fun x => 1 + 2 / 3 * x + x ^ 2 / 6 - (1 - x / 3) * Real.exp x
  let f₁ : ℝ → ℝ := fun x => 2 / 3 + x / 3 - (2 / 3 - x / 3) * Real.exp x
  let f₂ : ℝ → ℝ := fun x => 1 / 3 - (1 / 3 - x / 3) * Real.exp x
  let f₃ : ℝ → ℝ := fun x => x / 3 * Real.exp x
  have hf₂_deriv : ∀ x, HasDerivAt f₂ (f₃ x) x := by
    intro x
    have h1 := hasDerivAt_const x ((1 : ℝ) / 3)
    have h2 := hasDerivAt_sub_div_three_mul_exp ((1 : ℝ) / 3) x
    convert h1.sub h2 using 1
    simp only [f₃]
    ring
  have hf₁_deriv : ∀ x, HasDerivAt f₁ (f₂ x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => 2 / 3 + y / 3) (1 / 3) x := by
      have hd : HasDerivAt (fun y : ℝ => y / 3) (1 / 3) x := by
        simpa using (hasDerivAt_id x).div_const 3
      exact hd.const_add (2 / 3)
    have h2 := hasDerivAt_sub_div_three_mul_exp ((2 : ℝ) / 3) x
    convert hlin.sub h2 using 1
    simp only [f₂]
    ring
  have hf₀_deriv : ∀ x, HasDerivAt f₀ (f₁ x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => 1 + 2 / 3 * y) (2 / 3) x := by
      have hd : HasDerivAt (fun y : ℝ => 2 / 3 * y) (2 / 3) x := by
        simpa using (hasDerivAt_id x).const_mul (2 / 3)
      exact hd.const_add 1
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 6) (x / 3) x := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const 6 using 1
      ring
    have h2 := hasDerivAt_sub_div_three_mul_exp 1 x
    convert (hlin.add hsq).sub h2 using 1
    simp only [f₁]
    ring
  have hf₂_diff : Differentiable ℝ f₂ := fun x => (hf₂_deriv x).differentiableAt
  have hf₁_diff : Differentiable ℝ f₁ := fun x => (hf₁_deriv x).differentiableAt
  have hf₀_diff : Differentiable ℝ f₀ := fun x => (hf₀_deriv x).differentiableAt
  have hf₂_nn : ∀ x, 0 ≤ x → 0 ≤ f₂ x := by
    have hmono : MonotoneOn f₂ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hf₂_diff.continuous.continuousOn
        hf₂_diff.differentiableOn (fun x hx => by
          rw [(hf₂_deriv x).deriv]
          have hx0 : (0 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
          simp only [f₃]
          positivity)
    intro x hx
    have h0 : f₂ 0 = 0 := by simp [f₂]
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    linarith
  have hf₁_nn : ∀ x, 0 ≤ x → 0 ≤ f₁ x := by
    have hmono : MonotoneOn f₁ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hf₁_diff.continuous.continuousOn
        hf₁_diff.differentiableOn (fun x hx => by
          rw [(hf₁_deriv x).deriv]
          exact hf₂_nn x (Set.mem_Ici.mp (interior_subset hx)))
    intro x hx
    have h0 : f₁ 0 = 0 := by simp [f₁]
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    linarith
  have hf₀_nn : ∀ x, 0 ≤ x → 0 ≤ f₀ x := by
    have hmono : MonotoneOn f₀ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hf₀_diff.continuous.continuousOn
        hf₀_diff.differentiableOn (fun x hx => by
          rw [(hf₀_deriv x).deriv]
          exact hf₁_nn x (Set.mem_Ici.mp (interior_subset hx)))
    intro x hx
    have h0 : f₀ 0 = 0 := by simp [f₀]
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    linarith
  have h := hf₀_nn u hu
  simp only [f₀] at h
  linarith

/-- Elementary Bernstein exponential bound:
for all `u : ℝ` with `|u| < 3`, `exp u ≤ 1 + u + u^2 / (2 * (1 - |u| / 3))`. -/
lemma bernstein_exp_bound {u : ℝ} (hu : |u| < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - |u| / 3)) := by
  have hden_pos : 0 < 1 - |u| / 3 := by linarith
  rcases le_total 0 u with hu0 | hu0
  · have habs : |u| = u := abs_of_nonneg hu0
    rw [habs] at hden_pos ⊢
    have hmul := exp_mul_one_sub_div_three_le_of_nonneg hu0
    have hdiv : Real.exp u ≤ (1 + 2 / 3 * u + u ^ 2 / 6) / (1 - u / 3) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hid : (1 + 2 / 3 * u + u ^ 2 / 6) / (1 - u / 3) =
        1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
      have hne : 1 - u / 3 ≠ 0 := ne_of_gt hden_pos
      have hne3 : 3 - u ≠ 0 := by linarith
      field_simp [hne, hne3]
      ring
    linarith
  · have h1 := exp_le_one_add_add_half_sq_of_nonpos hu0
    have hle1 : 1 - |u| / 3 ≤ 1 := by
      have : 0 ≤ |u| / 3 := by positivity
      linarith
    have h2 : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - |u| / 3)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
      nlinarith [sq_nonneg u]
    linarith

/-- Bernstein MGF lemma: if `|X ω| ≤ M` (`M > 0`), `E[X] = 0`, `E[X^2] ≤ v`, and `0 ≤ t < 3 / M`,
then `E[exp(t * X)] ≤ exp(t^2 * v / (2 * (1 - M * t / 3)))`. -/
theorem bernstein_mgf_lemma {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (X : Ω → ℝ) (M v t : ℝ)
    (hM : 0 < M)
    (hbound : ∀ ω, |X ω| ≤ M)
    (hmean : P.expect X = 0)
    (hvar : P.expect (fun ω => (X ω) ^ 2) ≤ v)
    (ht0 : 0 ≤ t) (ht : t < 3 / M) :
    P.expect (fun ω => Real.exp (t * X ω)) ≤
      Real.exp (t ^ 2 * v / (2 * (1 - M * t / 3))) := by
  have hMt : M * t < 3 := by
    have h1 := (lt_div_iff₀ hM).mp ht
    linarith
  have hden_pos : 0 < 1 - M * t / 3 := by linarith
  have hpt : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + (t ^ 2 / (2 * (1 - M * t / 3))) * (X ω) ^ 2 := by
    intro ω
    have habs_le : |t * X ω| ≤ M * t := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc
        t * |X ω| ≤ t * M := mul_le_mul_of_nonneg_left (hbound ω) ht0
        _ = M * t := mul_comm t M
    have habs_lt : |t * X ω| < 3 := lt_of_le_of_lt habs_le hMt
    have h1 := bernstein_exp_bound habs_lt
    have hden_le : 1 - M * t / 3 ≤ 1 - |t * X ω| / 3 := by linarith
    have hden_ω : 0 < 1 - |t * X ω| / 3 := lt_of_lt_of_le hden_pos hden_le
    have h2 : (t * X ω) ^ 2 / (2 * (1 - |t * X ω| / 3)) ≤
        (t * X ω) ^ 2 / (2 * (1 - M * t / 3)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg (t * X ω)]
    have h3 : (t * X ω) ^ 2 / (2 * (1 - M * t / 3)) =
        (t ^ 2 / (2 * (1 - M * t / 3))) * (X ω) ^ 2 := by
      ring
    linarith
  have hexp_le : P.expect (fun ω => Real.exp (t * X ω)) ≤
      1 + t ^ 2 * v / (2 * (1 - M * t / 3)) := by
    have hmono := P.expect_mono hpt
    have hrhs : P.expect (fun ω => 1 + t * X ω + (t ^ 2 / (2 * (1 - M * t / 3))) * (X ω) ^ 2) =
        1 + (t ^ 2 / (2 * (1 - M * t / 3))) * P.expect (fun ω => (X ω) ^ 2) := by
      rw [P.expect_add, P.expect_add, P.expect_const, P.expect_smul, P.expect_smul,
        hmean, mul_zero, add_zero]
    rw [hrhs] at hmono
    have hcoeff_nn : 0 ≤ t ^ 2 / (2 * (1 - M * t / 3)) := by positivity
    have hvar_mul : (t ^ 2 / (2 * (1 - M * t / 3))) * P.expect (fun ω => (X ω) ^ 2) ≤
        t ^ 2 * v / (2 * (1 - M * t / 3)) := by
      have := mul_le_mul_of_nonneg_left hvar hcoeff_nn
      linarith [show (t ^ 2 / (2 * (1 - M * t / 3))) * v =
        t ^ 2 * v / (2 * (1 - M * t / 3)) by ring]
    linarith
  exact le_trans hexp_le (by linarith [Real.add_one_le_exp (t ^ 2 * v / (2 * (1 - M * t / 3)))])

/-- Scalar Bernstein's inequality (upper tail):
for mutually independent mean-zero random variables `X_i` with `|X_i| ≤ M` (`M > 0`),
`∑ E[X_i^2] ≤ V`, and `s ≥ 0`,
`P(∑ X_i ≥ s) ≤ exp(-s^2 / (2 * (V + M * s / 3)))`. -/
theorem bernstein_ineq {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (M V : ℝ)
    (hM : 0 < M)
    (hbound : ∀ i ω, |X i ω| ≤ M)
    (hmean : ∀ i, P.expect (X i) = 0)
    (hvar : ∑ i, P.expect (fun ω => (X i ω) ^ 2) ≤ V)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω)) ≤
      Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by
  have hV_nn : 0 ≤ V := le_trans
    (Finset.sum_nonneg (fun i _ => P.expect_nonneg (fun ω => sq_nonneg (X i ω)))) hvar
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [P.prob_le_one]
  · rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
    · have hsum0 : ∑ i : ι, P.expect (fun ω => (X i ω) ^ 2) = 0 :=
        le_antisymm (hV0 ▸ hvar)
          (Finset.sum_nonneg (fun i _ => P.expect_nonneg (fun ω => sq_nonneg (X i ω))))
      have heach0 : ∀ i : ι, P.expect (fun ω => (X i ω) ^ 2) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          P.expect_nonneg (fun ω => sq_nonneg (X j ω)))).mp hsum0 i (Finset.mem_univ i)
      have hprob0 : P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω)) = 0 := by
        unfold FinProbSpace.prob
        refine Finset.sum_eq_zero (fun ω hω => ?_)
        have hge : s ≤ ∑ i, X i ω := (Finset.mem_filter.mp hω).2
        rcases eq_or_lt_of_le (P.w_nonneg ω) with hw0 | hw_pos
        · exact hw0.symm
        · exfalso
          have hX0 : ∀ i, X i ω = 0 := by
            intro i
            have hterm : P.w ω * (X i ω) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ =>
                mul_nonneg (P.w_nonneg ω') (sq_nonneg (X i ω')))).mp
                (heach0 i) ω (Finset.mem_univ ω)
            have hsq0 : (X i ω) ^ 2 = 0 :=
              (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hw_pos)
            exact sq_eq_zero_iff.mp hsq0
          have hS0 : ∑ i, X i ω = 0 := Finset.sum_eq_zero (fun i _ => hX0 i)
          linarith
      rw [hprob0]
      exact le_of_lt (Real.exp_pos _)
    · let t : ℝ := s / (V + M * s / 3)
      have hden_pos : 0 < V + M * s / 3 := by positivity
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt hs_pos) (le_of_lt hden_pos)
      have ht_lt : t < 3 / M := by
        simp only [t]
        rw [div_lt_div_iff₀ hden_pos hM]
        nlinarith
      have hMt_lt : M * t < 3 := by
        have := (lt_div_iff₀ hM).mp ht_lt
        linarith
      have h1Mt_pos : 0 < 1 - M * t / 3 := by linarith
      have hmark := P.exp_markov_ineq
        (X := fun ω => ∑ i, X i ω) (lam := t) (t := s) ht0
      have hmgf : P.expect (fun ω => Real.exp (t * ∑ i, X i ω)) ≤
          Real.exp (t ^ 2 * V / (2 * (1 - M * t / 3))) := by
        have hrew : ∀ ω, Real.exp (t * ∑ i, X i ω) = ∏ i, Real.exp (t * X i ω) := fun ω => by
          rw [Finset.mul_sum, Real.exp_sum]
        simp_rw [hrew]
        rw [hind (fun i x => Real.exp (t * x))]
        have hterm : ∀ i, P.expect (fun ω => Real.exp (t * X i ω)) ≤
            Real.exp (t ^ 2 * P.expect (fun ω => (X i ω) ^ 2) / (2 * (1 - M * t / 3))) :=
          fun i => bernstein_mgf_lemma P (X i) M (P.expect (fun ω => (X i ω) ^ 2)) t
            hM (hbound i) (hmean i) le_rfl ht0 ht_lt
        calc
          ∏ i, P.expect (fun ω => Real.exp (t * X i ω))
              ≤ ∏ i, Real.exp (t ^ 2 * P.expect (fun ω => (X i ω) ^ 2) /
                  (2 * (1 - M * t / 3))) :=
            Finset.prod_le_prod₀
              (fun i _ => P.expect_nonneg (fun ω => le_of_lt (Real.exp_pos _)))
              (fun i _ => hterm i)
          _ = Real.exp (∑ i, t ^ 2 * P.expect (fun ω => (X i ω) ^ 2) /
                (2 * (1 - M * t / 3))) := (Real.exp_sum _ _).symm
          _ = Real.exp (t ^ 2 * (∑ i, P.expect (fun ω => (X i ω) ^ 2)) /
                (2 * (1 - M * t / 3))) := by
            congr 1
            rw [← Finset.sum_div, ← Finset.mul_sum]
          _ ≤ Real.exp (t ^ 2 * V / (2 * (1 - M * t / 3))) := by
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hvar (sq_nonneg t)) (by linarith)
      have hopt : -t * s + t ^ 2 * V / (2 * (1 - M * t / 3)) =
          -s ^ 2 / (2 * (V + M * s / 3)) := by
        have h1ne : 1 - M * t / 3 ≠ 0 := ne_of_gt h1Mt_pos
        have h2ne : V + M * s / 3 ≠ 0 := ne_of_gt hden_pos
        have hVne : V ≠ 0 := ne_of_gt hV_pos
        simp only [t] at h1ne ⊢
        field_simp [h1ne, h2ne, hVne]
        ring
      calc
        P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω))
            ≤ Real.exp (-t * s) * P.expect (fun ω => Real.exp (t * ∑ i, X i ω)) := hmark
        _ ≤ Real.exp (-t * s) * Real.exp (t ^ 2 * V / (2 * (1 - M * t / 3))) :=
              mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by
              rw [← Real.exp_add, hopt]

/-- Scalar Bernstein's inequality (lower tail):
`P(-∑ X_i ≥ s) ≤ exp(-s^2 / (2 * (V + M * s / 3)))`. -/
theorem bernstein_ineq_lower {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (M V : ℝ)
    (hM : 0 < M)
    (hbound : ∀ i ω, |X i ω| ≤ M)
    (hmean : ∀ i, P.expect (X i) = 0)
    (hvar : ∑ i, P.expect (fun ω => (X i ω) ^ 2) ≤ V)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ -(∑ i, X i ω))) ≤
      Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by
  have hind_neg : P.MutuallyIndep (fun i ω => -X i ω) := fun f =>
    hind (fun i x => f i (-x))
  have h := bernstein_ineq P (fun i ω => -X i ω) M V hM
    (fun i ω => by simpa [abs_neg] using hbound i ω)
    (fun i => by rw [P.expect_neg, hmean i, neg_zero])
    (by simpa [neg_sq] using hvar) hind_neg hs
  have hfilt : Finset.univ.filter (fun ω => s ≤ ∑ i, -X i ω) =
      Finset.univ.filter (fun ω => s ≤ -(∑ i, X i ω)) := by
    ext ω
    simp [Finset.sum_neg_distrib]
  rwa [hfilt] at h

/-- Scalar Bernstein's inequality (two-sided):
`P(|∑ X_i| ≥ s) ≤ 2 * exp(-s^2 / (2 * (V + M * s / 3)))`. -/
theorem bernstein_ineq_abs {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (M V : ℝ)
    (hM : 0 < M)
    (hbound : ∀ i ω, |X i ω| ≤ M)
    (hmean : ∀ i, P.expect (X i) = 0)
    (hvar : ∑ i, P.expect (fun ω => (X i ω) ^ 2) ≤ V)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, X i ω|)) ≤
      2 * Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by
  have hsub : Finset.univ.filter (fun ω => s ≤ |∑ i, X i ω|) ⊆
      Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω) ∪
      Finset.univ.filter (fun ω => s ≤ -(∑ i, X i ω)) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact le_abs.mp hω
  have hup := bernstein_ineq P X M V hM hbound hmean hvar hind hs
  have hlo := bernstein_ineq_lower P X M V hM hbound hmean hvar hind hs
  calc
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, X i ω|))
        ≤ P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω) ∪
            Finset.univ.filter (fun ω => s ≤ -(∑ i, X i ω))) := P.prob_mono hsub
    _ ≤ P.prob (Finset.univ.filter (fun ω => s ≤ ∑ i, X i ω)) +
          P.prob (Finset.univ.filter (fun ω => s ≤ -(∑ i, X i ω))) := P.prob_union_le _ _
    _ ≤ 2 * Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by linarith

/-- Centered two-sided Bernstein's inequality for uncentered mutually independent `X_i`:
if `|X_i - E[X_i]| ≤ M` (`M > 0`) and `∑ E[(X_i - E[X_i])^2] ≤ V`, then
`P(|∑ (X_i - E[X_i])| ≥ s) ≤ 2 * exp(-s^2 / (2 * (V + M * s / 3)))`. -/
theorem bernstein_ineq_centered {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ) (M V : ℝ)
    (hM : 0 < M)
    (hbound : ∀ i ω, |X i ω - P.expect (X i)| ≤ M)
    (hvar : ∑ i, P.expect (fun ω => (X i ω - P.expect (X i)) ^ 2) ≤ V)
    (hind : P.MutuallyIndep X) {s : ℝ} (hs : 0 ≤ s) :
    P.prob (Finset.univ.filter (fun ω => s ≤ |∑ i, (X i ω - P.expect (X i))|)) ≤
      2 * Real.exp (-s ^ 2 / (2 * (V + M * s / 3))) := by
  have hind' : P.MutuallyIndep (fun i ω => X i ω - P.expect (X i)) := fun f =>
    hind (fun i x => f i (x - P.expect (X i)))
  exact bernstein_ineq_abs P (fun i ω => X i ω - P.expect (X i)) M V hM hbound
    (fun i => by rw [P.expect_sub, P.expect_const, sub_self]) hvar hind' hs

/-! ## Section 2: Multiplicative Chernoff Bounds -/

/-- Universal MGF bound for a `[0, 1]`-valued random variable:
for any `t : ℝ`, `E[exp(t * X)] ≤ exp((exp t - 1) * E[X])`. -/
lemma chernoff_unit_mgf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (X : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ X ω) (h1 : ∀ ω, X ω ≤ 1) (t : ℝ) :
    P.expect (fun ω => Real.exp (t * X ω)) ≤ Real.exp ((Real.exp t - 1) * P.expect X) := by
  have hpt : ∀ ω, Real.exp (t * X ω) ≤ 1 + (Real.exp t - 1) * X ω := by
    intro ω
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (show 0 ≤ 1 - X ω by linarith [h1 ω]) (h0 ω) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : X ω * t = t * X ω := mul_comm (X ω) t
    rw [harg] at hconv
    linarith
  have hexp : P.expect (fun ω => Real.exp (t * X ω)) ≤ 1 + (Real.exp t - 1) * P.expect X := by
    calc
      P.expect (fun ω => Real.exp (t * X ω))
          ≤ P.expect (fun ω => 1 + (Real.exp t - 1) * X ω) := P.expect_mono hpt
      _ = 1 + (Real.exp t - 1) * P.expect X := by
        rw [P.expect_add, P.expect_const, P.expect_smul]
  exact le_trans hexp (by linarith [Real.add_one_le_exp ((Real.exp t - 1) * P.expect X)])

/-- Sum-MGF bound for mutually independent `[0, 1]`-valued random variables `X_i`:
for any `t : ℝ`, `E[exp(t * ∑ X_i)] ≤ exp((exp t - 1) * ∑ E[X_i])`. -/
lemma chernoff_sum_mgf {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) (t : ℝ) :
    P.expect (fun ω => Real.exp (t * ∑ i, X i ω)) ≤
      Real.exp ((Real.exp t - 1) * ∑ i, P.expect (X i)) := by
  have hrew : ∀ ω, Real.exp (t * ∑ i, X i ω) = ∏ i, Real.exp (t * X i ω) := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hrew]
  rw [hind (fun i x => Real.exp (t * x))]
  calc
    ∏ i, P.expect (fun ω => Real.exp (t * X i ω))
        ≤ ∏ i, Real.exp ((Real.exp t - 1) * P.expect (X i)) :=
      Finset.prod_le_prod₀
        (fun i _ => P.expect_nonneg (fun ω => le_of_lt (Real.exp_pos _)))
        (fun i _ => chernoff_unit_mgf P (X i) (h0 i) (h1 i) t)
    _ = Real.exp (∑ i, (Real.exp t - 1) * P.expect (X i)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((Real.exp t - 1) * ∑ i, P.expect (X i)) := by
      rw [← Finset.mul_sum]

/-- Elementary calculus inequality for upper multiplicative Chernoff:
for `0 ≤ δ ≤ 1`, `δ - (1 + δ) * log (1 + δ) ≤ -δ^2 / 3`. -/
lemma chernoff_upper_exponent_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ - (1 + δ) * Real.log (1 + δ) ≤ -δ ^ 2 / 3 := by
  let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  let g' : ℝ → ℝ := fun x => Real.log (1 + x) - 2 / 3 * x
  let g'' : ℝ → ℝ := fun x => 1 / (1 + x) - 2 / 3
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x := by
    intro x hx
    have hpos : (1 : ℝ) + x ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := hlin.log hpos
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := hlin.mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 3) (2 / 3 * x) x := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const 3 using 1
      ring
    have hcomb := (hmul.sub (hasDerivAt_id x)).sub hsq
    have hder : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 / 3 * x = g' x := by
      simp only [g']
      field_simp [hpos]
      ring
    rwa [hder] at hcomb
  have hg'_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g' (g'' x) x := by
    intro x hx
    have hpos : (1 : ℝ) + x ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := hlin.log hpos
    have h23 : HasDerivAt (fun y : ℝ => 2 / 3 * y) (2 / 3) x := by
      simpa using (hasDerivAt_id x).const_mul (2 / 3)
    exact hlog.sub h23
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hcube : (Real.exp (2 / 3)) ^ 3 < 8 := by
      have h3 : (Real.exp (2 / 3)) ^ 3 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      rw [h3]
      nlinarith [Real.exp_pos 1]
    by_contra hgt
    push Not at hgt
    have h23 : (2 : ℝ) ^ 3 < (Real.exp (2 / 3)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    norm_num at h23
    linarith
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
    fun x hx => (hg'_deriv x hx.1).continuousAt.continuousWithinAt
  have hg'_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' x := by
    intro x hx
    rcases le_total x (1 / 2) with hx_le | hx_ge
    · have hmono : MonotoneOn g' (Set.Icc (0 : ℝ) (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (hg'_cont.mono (Set.Icc_subset_Icc_right (by norm_num)))
          (fun y hy =>
            (hg'_deriv y (interior_subset hy).1).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' := interior_subset hy
            rw [(hg'_deriv y hy'.1).deriv]
            simp only [g'']
            have h1y : 0 < 1 + y := by linarith [hy'.1]
            rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h1y]
            linarith [hy'.2])
      have h0 : g' 0 = 0 := by simp [g']
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx_le⟩ hx.1
      linarith
    · have hanti : AntitoneOn g' (Set.Icc (1 / 2 : ℝ) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
          (hg'_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))
          (fun y hy =>
            (hg'_deriv y (by linarith [(interior_subset hy).1])).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' := interior_subset hy
            rw [(hg'_deriv y (by linarith [hy'.1])).deriv]
            simp only [g'']
            have h1y : 0 < 1 + y := by linarith [hy'.1]
            rw [sub_nonpos, div_le_div_iff₀ h1y (by norm_num : (0 : ℝ) < 3)]
            linarith [hy'.1])
      have h1 : 0 ≤ g' 1 := by
        simp only [g']
        norm_num
        linarith
      have := hanti ⟨hx_ge, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      linarith
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hg_deriv x hx'.1).deriv]
        exact hg'_nn x hx')
  have h0 : g 0 = 0 := by simp [g]
  have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  rw [h0] at hge
  simp only [g] at hge
  linarith

/-- Multiplicative Chernoff upper tail (`0 ≤ δ ≤ 1`):
for mutually independent `[0, 1]`-valued `X_i` with `μ = ∑ E[X_i]`,
`P(∑ X_i ≥ (1 + δ) * μ) ≤ exp(-δ^2 * μ / 3)`. -/
theorem chernoff_upper {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.prob (Finset.univ.filter (fun ω => (1 + δ) * (∑ i, P.expect (X i)) ≤ ∑ i, X i ω)) ≤
      Real.exp (-δ ^ 2 * (∑ i, P.expect (X i)) / 3) := by
  let μ : ℝ := ∑ i, P.expect (X i)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg (fun i _ => P.expect_nonneg (h0 i))
  let t : ℝ := Real.log (1 + δ)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmark := P.exp_markov_ineq
    (X := fun ω => ∑ i, X i ω) (lam := t) (t := (1 + δ) * μ) ht0
  have hmgf := chernoff_sum_mgf P X h0 h1 hind t
  have hexp_t : Real.exp t = 1 + δ := Real.exp_log h1δ_pos
  have hexp_le : -t * ((1 + δ) * μ) + (Real.exp t - 1) * μ ≤ -δ ^ 2 * μ / 3 := by
    rw [hexp_t]
    have hcoeff := chernoff_upper_exponent_bound hδ0 hδ1
    have hmul := mul_le_mul_of_nonneg_right hcoeff hμ_nn
    simp only [t]
    linarith
  calc
    P.prob (Finset.univ.filter (fun ω => (1 + δ) * μ ≤ ∑ i, X i ω))
        ≤ Real.exp (-t * ((1 + δ) * μ)) * P.expect (fun ω => Real.exp (t * ∑ i, X i ω)) := hmark
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp ((Real.exp t - 1) * μ) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-t * ((1 + δ) * μ) + (Real.exp t - 1) * μ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * μ / 3) := Real.exp_le_exp.mpr hexp_le

/-- Multiplicative Chernoff large upper tail (exponential form):
if `R ≥ 2 * e * ∑ E[X_i]`, then `P(∑ X_i ≥ R) ≤ exp(-R * log 2)`. -/
theorem chernoff_upper_large_exp {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {R : ℝ}
    (hR : 2 * Real.exp 1 * (∑ i, P.expect (X i)) ≤ R) :
    P.prob (Finset.univ.filter (fun ω => R ≤ ∑ i, X i ω)) ≤
      Real.exp (-R * Real.log 2) := by
  let μ : ℝ := ∑ i, P.expect (X i)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg (fun i _ => P.expect_nonneg (h0 i))
  let t : ℝ := Real.log 2 + 1
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hexp_t : Real.exp t = 2 * Real.exp 1 := by
    simp only [t]
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hmark := P.exp_markov_ineq (X := fun ω => ∑ i, X i ω) (lam := t) (t := R) ht0
  have hmgf := chernoff_sum_mgf P X h0 h1 hind t
  have hle : -t * R + (Real.exp t - 1) * μ ≤ -R * Real.log 2 := by
    rw [hexp_t]
    simp only [t]
    linarith
  calc
    P.prob (Finset.univ.filter (fun ω => R ≤ ∑ i, X i ω))
        ≤ Real.exp (-t * R) * P.expect (fun ω => Real.exp (t * ∑ i, X i ω)) := hmark
    _ ≤ Real.exp (-t * R) * Real.exp ((Real.exp t - 1) * μ) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-t * R + (Real.exp t - 1) * μ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-R * Real.log 2) := Real.exp_le_exp.mpr hle

/-- Multiplicative Chernoff large upper tail (`2^(-R)` form):
if `R ≥ 2 * e * ∑ E[X_i]`, then `P(∑ X_i ≥ R) ≤ (2 : ℝ) ^ (-R)`. -/
theorem chernoff_upper_large {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {R : ℝ}
    (hR : 2 * Real.exp 1 * (∑ i, P.expect (X i)) ≤ R) :
    P.prob (Finset.univ.filter (fun ω => R ≤ ∑ i, X i ω)) ≤ (2 : ℝ) ^ (-R) := by
  have h := chernoff_upper_large_exp P X h0 h1 hind hR
  have hpow : (2 : ℝ) ^ (-R) = Real.exp (-R * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rwa [hpow]

/-- Multiplicative Chernoff lower tail (valid for all `0 ≤ δ`, in particular `0 < δ ≤ 1`):
for mutually independent `[0, 1]`-valued `X_i` with `μ = ∑ E[X_i]`,
`P(∑ X_i ≤ (1 - δ) * μ) ≤ exp(-δ^2 * μ / 2)`. -/
theorem chernoff_lower {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    P.prob (Finset.univ.filter (fun ω => ∑ i, X i ω ≤ (1 - δ) * (∑ i, P.expect (X i)))) ≤
      Real.exp (-δ ^ 2 * (∑ i, P.expect (X i)) / 2) := by
  let μ : ℝ := ∑ i, P.expect (X i)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg (fun i _ => P.expect_nonneg (h0 i))
  have hfilt : Finset.univ.filter (fun ω => ∑ i, X i ω ≤ (1 - δ) * μ) =
      Finset.univ.filter (fun ω => -((1 - δ) * μ) ≤ -(∑ i, X i ω)) := by
    ext ω
    simp
  rw [hfilt]
  have hmark := P.exp_markov_ineq
    (X := fun ω => -(∑ i, X i ω)) (lam := δ) (t := -((1 - δ) * μ)) hδ0
  have hmgf : P.expect (fun ω => Real.exp (δ * -(∑ i, X i ω))) ≤
      Real.exp ((Real.exp (-δ) - 1) * μ) := by
    have hrew : ∀ ω, δ * -(∑ i, X i ω) = (-δ) * ∑ i, X i ω := fun ω => by ring
    simp_rw [hrew]
    exact chernoff_sum_mgf P X h0 h1 hind (-δ)
  have hexp_neg : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
    have h := exp_le_one_add_add_half_sq_of_nonpos (show -δ ≤ 0 by linarith)
    linarith [show (-δ) ^ 2 = δ ^ 2 by ring]
  have hle : -δ * -((1 - δ) * μ) + (Real.exp (-δ) - 1) * μ ≤ -δ ^ 2 * μ / 2 := by
    have hcoeff : δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -δ ^ 2 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hμ_nn
    linarith
  calc
    P.prob (Finset.univ.filter (fun ω => -((1 - δ) * μ) ≤ -(∑ i, X i ω)))
        ≤ Real.exp (-δ * -((1 - δ) * μ)) *
            P.expect (fun ω => Real.exp (δ * -(∑ i, X i ω))) := hmark
    _ ≤ Real.exp (-δ * -((1 - δ) * μ)) * Real.exp ((Real.exp (-δ) - 1) * μ) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-δ * -((1 - δ) * μ) + (Real.exp (-δ) - 1) * μ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * μ / 2) := Real.exp_le_exp.mpr hle

/-- Two-sided multiplicative Chernoff bound (`0 ≤ δ ≤ 1`):
`P(|∑ X_i - μ| ≥ δ * μ) ≤ 2 * exp(-δ^2 * μ / 3)`. -/
theorem chernoff_two_sided {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (P : FinProbSpace Ω) (X : ι → Ω → ℝ)
    (h0 : ∀ i ω, 0 ≤ X i ω) (h1 : ∀ i ω, X i ω ≤ 1)
    (hind : P.MutuallyIndep X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.prob (Finset.univ.filter (fun ω =>
      δ * (∑ i, P.expect (X i)) ≤ |∑ i, X i ω - ∑ i, P.expect (X i)|)) ≤
      2 * Real.exp (-δ ^ 2 * (∑ i, P.expect (X i)) / 3) := by
  let μ : ℝ := ∑ i, P.expect (X i)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg (fun i _ => P.expect_nonneg (h0 i))
  have hsub : Finset.univ.filter (fun ω => δ * μ ≤ |∑ i, X i ω - μ|) ⊆
      Finset.univ.filter (fun ω => (1 + δ) * μ ≤ ∑ i, X i ω) ∪
      Finset.univ.filter (fun ω => ∑ i, X i ω ≤ (1 - δ) * μ) := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hup := chernoff_upper P X h0 h1 hind hδ0 hδ1
  have hlo := chernoff_lower P X h0 h1 hind hδ0
  have hlo' : Real.exp (-δ ^ 2 * μ / 2) ≤ Real.exp (-δ ^ 2 * μ / 3) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ δ ^ 2 * μ := mul_nonneg (sq_nonneg δ) hμ_nn
    linarith
  calc
    P.prob (Finset.univ.filter (fun ω => δ * μ ≤ |∑ i, X i ω - μ|))
        ≤ P.prob (Finset.univ.filter (fun ω => (1 + δ) * μ ≤ ∑ i, X i ω) ∪
            Finset.univ.filter (fun ω => ∑ i, X i ω ≤ (1 - δ) * μ)) := P.prob_mono hsub
    _ ≤ P.prob (Finset.univ.filter (fun ω => (1 + δ) * μ ≤ ∑ i, X i ω)) +
          P.prob (Finset.univ.filter (fun ω => ∑ i, X i ω ≤ (1 - δ) * μ)) :=
          P.prob_union_le _ _
    _ ≤ 2 * Real.exp (-δ ^ 2 * μ / 3) := by linarith

/-! ## Section 3: Section 9 Even-Cycle Existence and Disjoint Short-Cycle Packing -/

/-- A simple cycle in a graph `G`, packaged with its base vertex, closed walk, and `IsCycle` proof. -/
structure CycleIn {V : Type*} (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

/-- The vertex set of a `CycleIn G`. -/
def CycleIn.verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} (C : CycleIn G) : Finset V :=
  C.walk.support.toFinset

/-- The number of distinct vertices in a cycle is at most its length (in fact equal). -/
lemma CycleIn.card_verts_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : CycleIn G) : C.verts.card ≤ C.walk.length := by
  unfold CycleIn.verts
  rcases C with ⟨u, w, hw⟩
  cases w with
  | nil => exact (hw.not_nil SimpleGraph.Walk.Nil.nil).elim
  | cons hadj q =>
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons]
    have hu_mem : u ∈ q.support := q.end_mem_support
    have htoFinset : (u :: q.support).toFinset = q.support.toFinset := by
      rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu_mem)]
    rw [htoFinset]
    calc
      q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le q.support
      _ = q.length + 1 := q.length_support

/-- Along any walk in a 2-colored graph, endpoints share a color iff the walk has even length. -/
lemma color_eq_iff_even_length {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    col u = col v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hne : col a ≠ col b := col.valid hadj
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ y ≠ z) := by decide
    have hflip : col a = col c ↔ col b ≠ col c := hfin2 (col a) (col b) (col c) hne
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, hflip, ← ih]

/-- Every closed walk in a bipartite graph has even length. -/
theorem even_length_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {v : V} (p : G.Walk v v) : Even p.length := by
  rcases hbip with ⟨col⟩
  exact (color_eq_iff_even_length col p).mp rfl

/-- Any finite bipartite graph with `|E(G)| > |V| - 1` contains an even cycle of length
between `4` and `|V|` (hence `≤ 2 * |V|`). -/
theorem bipartite_exists_even_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite)
    (hedge : Fintype.card V - 1 < G.edgeFinset.card) :
    ∃ C : CycleIn G, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ Fintype.card V := by
  have he_pos : 0 < G.edgeFinset.card := lt_of_le_of_lt (Nat.zero_le _) hedge
  have he_ne : G.edgeFinset.Nonempty := Finset.card_pos.mp he_pos
  have hne : Nonempty V := by
    rcases he_ne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u _ => exact ⟨u⟩
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hle : Fintype.card V ≤ G.edgeFinset.card := by omega
  have hncard : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact hle
  obtain ⟨v, c, hc⟩ := G.exists_isCycle_of_card_le hncard
  have heven : Even c.length := even_length_of_isBipartite hbip c
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h4 : 4 ≤ c.length := by
    rcases heven with ⟨k, hk⟩
    omega
  have hlen : c.length ≤ Fintype.card V := by
    have h := hc.length_le_natCard
    rwa [Nat.card_eq_fintype_card] at h
  exact ⟨⟨v, c, hc⟩, heven, h4, hlen⟩

/-- Excess-edge form: any finite bipartite graph on `m` vertices with `|E(G)| ≥ m + r`
(for `m > 0`, or `r ≥ 1`) contains an even cycle of length `≤ 2 * m` (in fact `≤ m`). -/
theorem bipartite_exists_even_cycle_of_excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {m r : ℕ}
    (hm : Fintype.card V = m)
    (hpos : 0 < m ∨ 1 ≤ r)
    (hedge : m + r ≤ G.edgeFinset.card) :
    ∃ C : CycleIn G, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ 2 * m := by
  have hlt : Fintype.card V - 1 < G.edgeFinset.card := by omega
  obtain ⟨C, heven, h4, hle⟩ := bipartite_exists_even_cycle G hbip hlt
  exact ⟨C, heven, h4, by omega⟩

/-- Lifting a cycle from an induced subgraph `G.induce (S : Set V)` into `G`,
preserving length and keeping all vertices inside `S`. -/
def CycleIn.liftInduce {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (v : S) (c : (G.induce (S : Set V)).Walk v v) (hc : c.IsCycle) : CycleIn G where
  base := v.1
  walk := c.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
  isCycle := hc.map Subtype.val_injective

lemma CycleIn.liftInduce_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (v : S) (c : (G.induce (S : Set V)).Walk v v) (hc : c.IsCycle) :
    (CycleIn.liftInduce v c hc).walk.length = c.length :=
  SimpleGraph.Walk.length_map _ _

lemma CycleIn.liftInduce_verts_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (v : S) (c : (G.induce (S : Set V)).Walk v v) (hc : c.IsCycle) :
    (CycleIn.liftInduce v c hc).verts ⊆ S := by
  intro x hx
  change x ∈ (c.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).support.toFinset at hx
  rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩
  exact y.2

/-- Union of vertex sets of a list of cycles. -/
def unionVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V} (Cs : List (CycleIn G)) :
    Finset V :=
  Cs.foldr (fun C acc => C.verts ∪ acc) ∅

lemma mem_unionVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {Cs : List (CycleIn G)} {x : V} :
    x ∈ unionVerts Cs ↔ ∃ C ∈ Cs, x ∈ C.verts := by
  induction Cs with
  | nil => simp [unionVerts]
  | cons C rest ih =>
    simp only [unionVerts, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

lemma card_unionVerts_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Cs : List (CycleIn G)) {L : ℕ} (hlen : ∀ C ∈ Cs, C.walk.length ≤ L) :
    (unionVerts Cs).card ≤ Cs.length * L := by
  induction Cs with
  | nil => simp [unionVerts]
  | cons C rest ih =>
    have hunfold : unionVerts (C :: rest) = C.verts ∪ unionVerts rest := rfl
    rw [hunfold, List.length_cons]
    have hC : C.verts.card ≤ L :=
      le_trans C.card_verts_le_length (hlen C (List.mem_cons_self))
    have hrest : (unionVerts rest).card ≤ rest.length * L :=
      ih (fun C' hC' => hlen C' (List.mem_cons_of_mem C hC'))
    have hunion : (C.verts ∪ unionVerts rest).card ≤ C.verts.card + (unionVerts rest).card :=
      Finset.card_union_le _ _
    have hmul : (rest.length + 1) * L = L + rest.length * L := by ring
    omega

/-- Greedy vertex-disjoint short-cycle extraction:
if every induced subgraph of `G` on `S : Finset V` with `|S| ≥ m / 2` (i.e., `m ≤ 2 * |S|`)
contains a cycle of length `≤ L`, then `G` contains at least `m / (2 * L)` pairwise
vertex-disjoint cycles of length `≤ L`. -/
theorem greedy_disjoint_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : ℕ)
    (hshort : ∀ S : Finset V, Fintype.card V ≤ 2 * S.card →
      ∃ (v : S) (c : (G.induce (S : Set V)).Walk v v), c.IsCycle ∧ c.length ≤ L) :
    ∃ Cs : List (CycleIn G),
      Fintype.card V / (2 * L) ≤ Cs.length ∧
      (∀ C ∈ Cs, C.walk.length ≤ L) ∧
      Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
  have hbuild : ∀ k ≤ Fintype.card V / (2 * L),
      ∃ Cs : List (CycleIn G),
        Cs.length = k ∧
        (∀ C ∈ Cs, C.walk.length ≤ L) ∧
        Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ k ih =>
      intro hk
      obtain ⟨Cs, hlenCs, hshortCs, hpairCs⟩ := ih (Nat.le_of_succ_le hk)
      let S : Finset V := Finset.univ \ unionVerts Cs
      have hL_pos : 0 < L := by
        by_contra hL0
        have hL_eq : L = 0 := by omega
        rw [hL_eq, mul_zero, Nat.div_zero] at hk
        omega
      have hmul_le : (k + 1) * (2 * L) ≤ Fintype.card V :=
        (Nat.le_div_iff_mul_le (by omega)).mp hk
      have hunion_le : (unionVerts Cs).card ≤ k * L := by
        rw [← hlenCs]
        exact card_unionVerts_le Cs hshortCs
      have hScard : S.card = Fintype.card V - (unionVerts Cs).card := by
        simp only [S, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hS_big : Fintype.card V ≤ 2 * S.card := by
        have h2 : 2 * (k * L) + 2 * L ≤ Fintype.card V := by
          have : (k + 1) * (2 * L) = 2 * (k * L) + 2 * L := by ring
          omega
        omega
      obtain ⟨v, c, hc, hclen⟩ := hshort S hS_big
      let C : CycleIn G := CycleIn.liftInduce v c hc
      have hClen : C.walk.length ≤ L := by
        rw [CycleIn.liftInduce_length]
        exact hclen
      have hCsub : C.verts ⊆ S := CycleIn.liftInduce_verts_subset v c hc
      have hCdisj : ∀ C' ∈ Cs, Disjoint C.verts C'.verts := by
        intro C' hC'
        rw [Finset.disjoint_left]
        intro x hxC hxC'
        have hxS : x ∈ S := hCsub hxC
        have hxU : x ∈ unionVerts Cs := mem_unionVerts.mpr ⟨C', hC', hxC'⟩
        exact (Finset.mem_sdiff.mp hxS).2 hxU
      refine ⟨C :: Cs, by simp [hlenCs], ?_, List.Pairwise.cons hCdisj hpairCs⟩
      intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hmem
      · exact hClen
      · exact hshortCs C' hmem
  obtain ⟨Cs, hlen, hshortCs, hpair⟩ := hbuild (Fintype.card V / (2 * L)) le_rfl
  exact ⟨Cs, le_of_eq hlen.symm, hshortCs, hpair⟩

/-- Section 9 disjoint even-cycle packing step:
if `G` is a finite bipartite graph on `m` vertices such that every induced subgraph on
`≥ m / 2` vertices contains a cycle of length `≤ L`, then `G` contains at least
`m / (2 * L)` pairwise vertex-disjoint EVEN cycles of length between `4` and `L`. -/
theorem sec9_even_cycle_packing_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (L : ℕ)
    (hshort : ∀ S : Finset V, Fintype.card V ≤ 2 * S.card →
      ∃ (v : S) (c : (G.induce (S : Set V)).Walk v v), c.IsCycle ∧ c.length ≤ L) :
    ∃ Cs : List (CycleIn G),
      Fintype.card V / (2 * L) ≤ Cs.length ∧
      (∀ C ∈ Cs, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ L) ∧
      Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
  obtain ⟨Cs, hcard, hlen, hpair⟩ := greedy_disjoint_cycles G L hshort
  refine ⟨Cs, hcard, ?_, hpair⟩
  intro C hC
  have heven : Even C.walk.length := even_length_of_isBipartite hbip C.walk
  have h3 : 3 ≤ C.walk.length := C.isCycle.three_le_length
  have h4 : 4 ≤ C.walk.length := by
    rcases heven with ⟨k, hk⟩
    omega
  exact ⟨heven, h4, hlen C hC⟩

end Conjectures.Erdos.P585
