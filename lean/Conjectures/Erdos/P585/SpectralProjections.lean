import Mathlib
import Conjectures.Erdos.P585.SpectralFoundations

/-!
# Spectral Projections, Non-Reversible Mixing, and Principal Submatrix Bounds for Erdos Problem 585

This file establishes three spectral toolkits bridging Sections 4, 6, and 7 of the proof:
1. Section 4 (4.2): Reversible random-walk projection, self-adjointness, pointwise Jensen
   inequality, `L²(d)` contraction, Dirichlet form identity, and energy bound
   (`reversible_rw_jensen_bound`).
2. Section 6 (6.2): Non-reversible `L²(π)` mixing decay, pointwise transition probability
   convergence (`nonreversible_mixing_bound`), and the factor-3 bridge initial-suffix comparison
   (`bridge_prefix_suffix_comparison`).
3. Section 7 Lemma 7.1: Self-adjoint principal submatrix spectral radius and Rayleigh quotient
   bounds from `ℓ`-step row-sum bounds (`principal_submatrix_spectral_radius`,
   `principal_submatrix_rayleigh_bound`), proved elementarily via log-convexity of operator
   moments and `schur_test_l2`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Reversible Random-Walk Projection and Jensen Inequality (Sec 4 (4.2)) -/

/-- Random-walk averaging operator `(P f)(u) = (1 / d(u)) ∑_v w(u, v) f(v)`. -/
noncomputable abbrev wRwOp {V : Type*} [Fintype V] (w : V → V → ℝ) (f : V → ℝ) (u : V) : ℝ :=
  (1 / weightedDeg w u) * ∑ v, w u v * f v

/-- Degree-weighted inner product `⟨f, g⟩_d = ∑_u d(u) f(u) g(u)`. -/
abbrev wDegInner {V : Type*} [Fintype V] (w : V → V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ u, weightedDeg w u * f u * g u

/-- Self-adjointness of the reversible random-walk operator `P` in `L²(d)`. -/
theorem rwOp_selfAdjoint {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f g : V → ℝ) :
    wDegInner w f (wRwOp w g) = wDegInner w (wRwOp w f) g := by
  have hlhs : wDegInner w f (wRwOp w g) = ∑ u, ∑ v, w u v * f u * g v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hd : weightedDeg w u ≠ 0 := ne_of_gt (hdeg u)
    have hcancel :
        weightedDeg w u * f u * ((1 / weightedDeg w u) * ∑ v, w u v * g v) =
          f u * ∑ v, w u v * g v := by
      field_simp [hd]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hrhs : wDegInner w (wRwOp w f) g = ∑ u, ∑ v, w u v * f v * g u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hd : weightedDeg w u ≠ 0 := ne_of_gt (hdeg u)
    have hcancel :
        weightedDeg w u * ((1 / weightedDeg w u) * ∑ v, w u v * f v) * g u =
          g u * ∑ v, w u v * f v := by
      field_simp [hd]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hw_symm v u]

/-- Pointwise Jensen inequality for the random-walk operator: `(P f)(u)² ≤ P(f²)(u)`. -/
theorem rwOp_sq_le_rwOp_sq {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) (u : V) :
    (wRwOp w f u) ^ 2 ≤ wRwOp w (fun v => (f v) ^ 2) u := by
  have hcs :
      (∑ v : V, Real.sqrt (w u v) * (Real.sqrt (w u v) * f v)) ^ 2 ≤
        (∑ v : V, Real.sqrt (w u v) ^ 2) *
          (∑ v : V, (Real.sqrt (w u v) * f v) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hcs' :
      (∑ v, w u v * f v) ^ 2 ≤
        weightedDeg w u * ∑ v, w u v * (f v) ^ 2 := by
    convert hcs using 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg u v)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.sq_sqrt (hw_nonneg u v)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nonneg u v)]
  have hd_pos : 0 < weightedDeg w u := hdeg u
  have hd_ne : weightedDeg w u ≠ 0 := ne_of_gt hd_pos
  have hmul :=
    mul_le_mul_of_nonneg_left hcs' (sq_nonneg (1 / weightedDeg w u))
  have hlhs :
      (wRwOp w f u) ^ 2 = (1 / weightedDeg w u) ^ 2 * (∑ v, w u v * f v) ^ 2 := by
    simp only [wRwOp, mul_pow]
  have hrhs :
      (1 / weightedDeg w u) ^ 2 * (weightedDeg w u * ∑ v, w u v * (f v) ^ 2) =
        wRwOp w (fun v => (f v) ^ 2) u := by
    simp only [wRwOp]
    field_simp [hd_ne]
  rw [hlhs, ← hrhs]
  exact hmul

/-- `L²(d)` contraction of the reversible random-walk operator: `⟨P f, P f⟩_d ≤ ⟨f, f⟩_d`. -/
theorem rwOp_l2_contraction {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) :
    wDegInner w (wRwOp w f) (wRwOp w f) ≤ wDegInner w f f := by
  calc wDegInner w (wRwOp w f) (wRwOp w f)
      = ∑ u, weightedDeg w u * (wRwOp w f u) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u, weightedDeg w u * wRwOp w (fun v => (f v) ^ 2) u := by
        refine Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (rwOp_sq_le_rwOp_sq w hw_nonneg hdeg f u)
            (le_of_lt (hdeg u))
    _ = ∑ u, ∑ v, w u v * (f v) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hd : weightedDeg w u ≠ 0 := ne_of_gt (hdeg u)
        simp only [wRwOp]
        field_simp [hd]
    _ = ∑ v, ∑ u, w u v * (f v) ^ 2 := Finset.sum_comm
    _ = wDegInner w f f := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : ∑ u, w u v * (f v) ^ 2 = (∑ u, w v u) * (f v) ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => by rw [hw_symm u v]
        rw [hsym]
        ring

/-- Dirichlet form identity: `⟨f, (I - P) f⟩_d = (1 / 2) ∑_u ∑_v w(u, v) (f(u) - f(v))²`. -/
theorem rwOp_dirichlet_eq {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) :
    wDegInner w f (fun u => f u - wRwOp w f u) =
      (1 / 2) * ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
  have hfp : wDegInner w f (wRwOp w f) = ∑ u, ∑ v, w u v * f u * f v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hd : weightedDeg w u ≠ 0 := ne_of_gt (hdeg u)
    have hcancel :
        weightedDeg w u * f u * ((1 / weightedDeg w u) * ∑ v, w u v * f v) =
          f u * ∑ v, w u v * f v := by
      field_simp [hd]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hlhs :
      wDegInner w f (fun u => f u - wRwOp w f u) =
        wDegInner w f f - wDegInner w f (wRwOp w f) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have h1 : ∑ u, ∑ v, w u v * (f u) ^ 2 = wDegInner w f f := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul]
    ring
  have h2 : ∑ u, ∑ v, w u v * (f v) ^ 2 = wDegInner w f f := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsym : ∑ u, w u v * (f v) ^ 2 = (∑ u, w v u) * (f v) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by rw [hw_symm u v]
    rw [hsym]
    ring
  have hexp :
      ∑ u, ∑ v, w u v * (f u - f v) ^ 2 =
        (∑ u, ∑ v, w u v * (f u) ^ 2) - 2 * (∑ u, ∑ v, w u v * f u * f v) +
          (∑ u, ∑ v, w u v * (f v) ^ 2) := by
    have hpt : ∀ u v : V,
        w u v * (f u - f v) ^ 2 =
          w u v * (f u) ^ 2 - 2 * (w u v * f u * f v) + w u v * (f v) ^ 2 := fun u v => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs, hfp, hexp, h1, h2]
  ring

/-- Nonnegativity of the Dirichlet form `⟨f, (I - P) f⟩_d ≥ 0`. -/
theorem rwOp_dirichlet_nonneg {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) :
    0 ≤ wDegInner w f (fun u => f u - wRwOp w f u) := by
  rw [rwOp_dirichlet_eq w hw_symm hdeg f]
  have hsum : 0 ≤ ∑ u, ∑ v, w u v * (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hw_nonneg u v) (sq_nonneg _)
  linarith only [hsum]

/-- Energy bound for `(I - P)`: `‖(I - P) f‖_d² ≤ 2 ⟨f, (I - P) f⟩_d`. -/
theorem rwOp_sub_norm_sq_le {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) :
    wDegInner w (fun u => f u - wRwOp w f u) (fun u => f u - wRwOp w f u) ≤
      2 * wDegInner w f (fun u => f u - wRwOp w f u) := by
  have hexpand_lhs :
      wDegInner w (fun u => f u - wRwOp w f u) (fun u => f u - wRwOp w f u) =
        wDegInner w f f - 2 * wDegInner w f (wRwOp w f) + wDegInner w (wRwOp w f) (wRwOp w f) := by
    have hpt : ∀ u : V,
        weightedDeg w u * (f u - wRwOp w f u) * (f u - wRwOp w f u) =
          weightedDeg w u * f u * f u - 2 * (weightedDeg w u * f u * wRwOp w f u) +
            weightedDeg w u * wRwOp w f u * wRwOp w f u := fun u => by ring
    simp_rw [wDegInner, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexpand_rhs :
      wDegInner w f (fun u => f u - wRwOp w f u) =
        wDegInner w f f - wDegInner w f (wRwOp w f) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hcontr := rwOp_l2_contraction w hw_symm hw_nonneg hdeg f
  linarith only [hexpand_lhs, hexpand_rhs, hcontr]

/-- Section 4 (4.2) reversible random-walk projection and Jensen package: combines self-adjointness,
pointwise Jensen, `L²(d)` contraction, Dirichlet form identity, nonnegativity, and the
`‖(I - P) f‖_d² ≤ 2 ⟨f, (I - P) f⟩_d` bound. -/
theorem reversible_rw_jensen_bound {V : Type*} [Fintype V]
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hdeg : ∀ u, 0 < weightedDeg w u)
    (f : V → ℝ) :
    (∀ g : V → ℝ, wDegInner w f (wRwOp w g) = wDegInner w (wRwOp w f) g) ∧
    (∀ u : V, (wRwOp w f u) ^ 2 ≤ wRwOp w (fun v => (f v) ^ 2) u) ∧
    wDegInner w (wRwOp w f) (wRwOp w f) ≤ wDegInner w f f ∧
    wDegInner w f (fun u => f u - wRwOp w f u) =
      (1 / 2) * ∑ u, ∑ v, w u v * (f u - f v) ^ 2 ∧
    0 ≤ wDegInner w f (fun u => f u - wRwOp w f u) ∧
    wDegInner w (fun u => f u - wRwOp w f u) (fun u => f u - wRwOp w f u) ≤
      2 * wDegInner w f (fun u => f u - wRwOp w f u) :=
  ⟨fun g => rwOp_selfAdjoint w hw_symm hdeg f g,
   fun u => rwOp_sq_le_rwOp_sq w hw_nonneg hdeg f u,
   rwOp_l2_contraction w hw_symm hw_nonneg hdeg f,
   rwOp_dirichlet_eq w hw_symm hdeg f,
   rwOp_dirichlet_nonneg w hw_symm hw_nonneg hdeg f,
   rwOp_sub_norm_sq_le w hw_symm hw_nonneg hdeg f⟩

/-! ## Section 2: Non-Reversible `L²(π)` Mixing and Bridge Factor-3 Comparison (Sec 6 (6.2)) -/

/-- Powers of a row-stochastic matrix remain row-stochastic. -/
private lemma matrix_pow_row_sum_one {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (hQ_row : ∀ i, ∑ j, Q i j = 1) (t : ℕ) (i : V) :
    ∑ j, (Q ^ t) i j = 1 := by
  induction t generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ']
    calc ∑ j, (Q * Q ^ t) i j
        = ∑ j, ∑ k, Q i k * (Q ^ t) k j := by
          refine Finset.sum_congr rfl fun j _ => Matrix.mul_apply
      _ = ∑ k, ∑ j, Q i k * (Q ^ t) k j := Finset.sum_comm
      _ = ∑ k, Q i k * ∑ j, (Q ^ t) k j := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, Q i k * 1 := by
          refine Finset.sum_congr rfl fun k _ => by rw [ih k]
      _ = 1 := by simpa using hQ_row i

/-- A transition matrix `Q` with stationary distribution `π` preserves `L₀²(π)`. -/
theorem markov_preserves_mean_zero {V : Type*} [Fintype V]
    (Q : Matrix V V ℝ) (π : V → ℝ)
    (hQ_stat : ∀ j, ∑ i, π i * Q i j = π j)
    (f : V → ℝ) (hf : ∑ i, π i * f i = 0) :
    ∑ i, π i * Q.mulVec f i = 0 := by
  calc ∑ i, π i * Q.mulVec f i
      = ∑ i, ∑ j, π i * Q i j * f j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, π i * Q i j * f j := Finset.sum_comm
    _ = ∑ j, (∑ i, π i * Q i j) * f j := by
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j, π j * f j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hQ_stat j]
    _ = 0 := hf

/-- All powers `Q ^ t` preserve `L₀²(π)`. -/
theorem markov_pow_preserves_mean_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ)
    (hQ_stat : ∀ j, ∑ i, π i * Q i j = π j)
    (t : ℕ) (f : V → ℝ) (hf : ∑ i, π i * f i = 0) :
    ∑ i, π i * (Q ^ t).mulVec f i = 0 := by
  induction t with
  | zero =>
    simpa [Matrix.one_mulVec] using hf
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact markov_preserves_mean_zero Q π hQ_stat ((Q ^ t).mulVec f) ih

/-- `t`-step `L²(π)` decay on mean-zero functions under an `L₀²(π)` contraction bound `ρ`. -/
theorem nonreversible_l2_decay {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) {ρ : ℝ}
    (hQ_stat : ∀ j, ∑ i, π i * Q i j = π j)
    (hρ : ∀ f : V → ℝ, ∑ i, π i * f i = 0 →
      ∑ i, π i * (Q.mulVec f i) ^ 2 ≤ ρ ^ 2 * ∑ i, π i * (f i) ^ 2)
    (t : ℕ) (f : V → ℝ) (hf : ∑ i, π i * f i = 0) :
    ∑ i, π i * ((Q ^ t).mulVec f i) ^ 2 ≤ ρ ^ (2 * t) * ∑ i, π i * (f i) ^ 2 := by
  induction t with
  | zero =>
    simp [Matrix.one_mulVec]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hmean : ∑ i, π i * (Q ^ t).mulVec f i = 0 :=
      markov_pow_preserves_mean_zero Q π hQ_stat t f hf
    have hstep := hρ ((Q ^ t).mulVec f) hmean
    calc ∑ i, π i * (Q.mulVec ((Q ^ t).mulVec f) i) ^ 2
        ≤ ρ ^ 2 * ∑ i, π i * ((Q ^ t).mulVec f i) ^ 2 := hstep
      _ ≤ ρ ^ 2 * (ρ ^ (2 * t) * ∑ i, π i * (f i) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      _ = ρ ^ (2 * (t + 1)) * ∑ i, π i * (f i) ^ 2 := by
          have hpow : ρ ^ 2 * ρ ^ (2 * t) = ρ ^ (2 * (t + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          rw [← mul_assoc, hpow]

/-- Section 6 (6.2) pointwise mixing bound for a non-reversible Markov chain with stationary
distribution `π` and `L₀²(π)` operator norm at most `ρ`:
`|(Q ^ t) i j - π j| ≤ ρ ^ t * √(π j / π i)`. -/
theorem nonreversible_mixing_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) {ρ : ℝ}
    (hπ_pos : ∀ i, 0 < π i)
    (hπ_sum : ∑ i, π i = 1)
    (hQ_row : ∀ i, ∑ j, Q i j = 1)
    (hQ_stat : ∀ j, ∑ i, π i * Q i j = π j)
    (hρ_nonneg : 0 ≤ ρ)
    (hρ : ∀ f : V → ℝ, ∑ i, π i * f i = 0 →
      ∑ i, π i * (Q.mulVec f i) ^ 2 ≤ ρ ^ 2 * ∑ i, π i * (f i) ^ 2)
    (t : ℕ) (i j : V) :
    |(Q ^ t) i j - π j| ≤ ρ ^ t * Real.sqrt (π j / π i) := by
  let f : V → ℝ := fun k => (if k = j then 1 else 0) - π j
  have hf_mean : ∑ k, π k * f k = 0 := by
    have hpt : ∀ k : V, π k * f k = (if k = j then π k else 0) - π k * π j := fun k => by
      simp only [f]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum]
    simp
  have hf_l2 : ∑ k, π k * (f k) ^ 2 ≤ π j := by
    have hpt : ∀ k : V,
        π k * (f k) ^ 2 =
          (if k = j then π k else 0) - 2 * π j * (if k = j then π k else 0) +
            π k * (π j) ^ 2 := fun k => by
      simp only [f]
      split_ifs <;> ring
    have heq : ∑ k, π k * (f k) ^ 2 = π j - (π j) ^ 2 := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hπ_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
      ring
    rw [heq]
    nlinarith [sq_nonneg (π j)]
  have hQtf_i : (Q ^ t).mulVec f i = (Q ^ t) i j - π j := by
    simp only [Matrix.mulVec, dotProduct, f]
    have hpt : ∀ k : V,
        (Q ^ t) i k * ((if k = j then 1 else 0) - π j) =
          (if k = j then (Q ^ t) i k else 0) - (Q ^ t) i k * π j := fun k => by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
      matrix_pow_row_sum_one Q hQ_row t i]
    simp
  have hdecay := nonreversible_l2_decay Q π hQ_stat hρ t f hf_mean
  have hterm :
      π i * ((Q ^ t) i j - π j) ^ 2 ≤ ∑ k, π k * ((Q ^ t).mulVec f k) ^ 2 := by
    rw [← hQtf_i]
    exact Finset.single_le_sum
      (fun k _ => mul_nonneg (le_of_lt (hπ_pos k)) (sq_nonneg _)) (Finset.mem_univ i)
  have hpi_bound : π i * ((Q ^ t) i j - π j) ^ 2 ≤ ρ ^ (2 * t) * π j := by
    calc π i * ((Q ^ t) i j - π j) ^ 2
        ≤ ∑ k, π k * ((Q ^ t).mulVec f k) ^ 2 := hterm
      _ ≤ ρ ^ (2 * t) * ∑ k, π k * (f k) ^ 2 := hdecay
      _ ≤ ρ ^ (2 * t) * π j := mul_le_mul_of_nonneg_left hf_l2 (pow_nonneg hρ_nonneg _)
  have hdiv : ((Q ^ t) i j - π j) ^ 2 ≤ ρ ^ (2 * t) * (π j / π i) := by
    have h1 : ((Q ^ t) i j - π j) ^ 2 ≤ (ρ ^ (2 * t) * π j) / π i :=
      (le_div_iff₀' (hπ_pos i)).mpr hpi_bound
    rwa [mul_div_assoc] at h1
  have hrhs_sq :
      (ρ ^ t * Real.sqrt (π j / π i)) ^ 2 = ρ ^ (2 * t) * (π j / π i) := by
    rw [mul_pow, ← pow_mul, mul_comm t 2,
      Real.sq_sqrt (div_nonneg (le_of_lt (hπ_pos j)) (le_of_lt (hπ_pos i)))]
  have hsq : |(Q ^ t) i j - π j| ^ 2 ≤ (ρ ^ t * Real.sqrt (π j / π i)) ^ 2 := by
    rw [sq_abs, hrhs_sq]
    exact hdiv
  have hrhs0 : 0 ≤ ρ ^ t * Real.sqrt (π j / π i) :=
    mul_nonneg (pow_nonneg hρ_nonneg t) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg ((Q ^ t) i j - π j)]

/-- Section 6 factor-3 bridge initial-suffix comparison: whenever two transition probabilities
`Q^t(i, j)` and `Q^t(i', j)` are within `(1 / 2) π(j)` of `π(j)`, both lie in
`[(1 / 2) π(j), (3 / 2) π(j)]` and their ratio is at most `3`. -/
theorem bridge_prefix_suffix_comparison {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (t : ℕ) (i i' j : V)
    (hπj : 0 < π j)
    (hi : |(Q ^ t) i j - π j| ≤ (1 / 2) * π j)
    (hi' : |(Q ^ t) i' j - π j| ≤ (1 / 2) * π j) :
    (1 / 2) * π j ≤ (Q ^ t) i j ∧
    (Q ^ t) i j ≤ (3 / 2) * π j ∧
    (Q ^ t) i j / (Q ^ t) i' j ≤ 3 := by
  have hi_bounds := abs_sub_le_iff.mp hi
  have hi'_bounds := abs_sub_le_iff.mp hi'
  have hlow : (1 / 2) * π j ≤ (Q ^ t) i j := by linarith only [hi_bounds.2]
  have hhigh : (Q ^ t) i j ≤ (3 / 2) * π j := by linarith only [hi_bounds.1]
  have hlow' : (1 / 2) * π j ≤ (Q ^ t) i' j := by linarith only [hi'_bounds.2]
  have hpos' : 0 < (Q ^ t) i' j := by linarith only [hlow', hπj]
  have hratio : (Q ^ t) i j / (Q ^ t) i' j ≤ 3 := by
    rw [div_le_iff₀ hpos']
    linarith only [hhigh, hlow']
  exact ⟨hlow, hhigh, hratio⟩

/-- Bridge factor-3 comparison deduced directly from the non-reversible `L²(π)` mixing bound
`nonreversible_mixing_bound`. -/
theorem bridge_prefix_suffix_comparison_of_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) {ρ : ℝ}
    (hπ_pos : ∀ k, 0 < π k)
    (hπ_sum : ∑ k, π k = 1)
    (hQ_row : ∀ k, ∑ m, Q k m = 1)
    (hQ_stat : ∀ m, ∑ k, π k * Q k m = π m)
    (hρ_nonneg : 0 ≤ ρ)
    (hρ : ∀ f : V → ℝ, ∑ k, π k * f k = 0 →
      ∑ k, π k * (Q.mulVec f k) ^ 2 ≤ ρ ^ 2 * ∑ k, π k * (f k) ^ 2)
    (t : ℕ) (i i' j : V)
    (ht_i : ρ ^ t * Real.sqrt (π j / π i) ≤ (1 / 2) * π j)
    (ht_i' : ρ ^ t * Real.sqrt (π j / π i') ≤ (1 / 2) * π j) :
    (1 / 2) * π j ≤ (Q ^ t) i j ∧
    (Q ^ t) i j ≤ (3 / 2) * π j ∧
    (Q ^ t) i j / (Q ^ t) i' j ≤ 3 := by
  have hi :=
    le_trans (nonreversible_mixing_bound Q π hπ_pos hπ_sum hQ_row hQ_stat hρ_nonneg hρ t i j) ht_i
  have hi' :=
    le_trans (nonreversible_mixing_bound Q π hπ_pos hπ_sum hQ_row hQ_stat hρ_nonneg hρ t i' j) ht_i'
  exact bridge_prefix_suffix_comparison Q π t i i' j (hπ_pos j) hi hi'

/-! ## Section 3: Self-Adjoint Principal Submatrix Spectral Radius Bound (Sec 7 Lemma 7.1) -/

/-- Powers of a symmetric matrix remain symmetric. -/
private lemma matrix_pow_symm {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ_symm : ∀ x y, Q x y = Q y x) (k : ℕ) (x y : X) :
    (Q ^ k) x y = (Q ^ k) y x := by
  induction k generalizing x y with
  | zero =>
    simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    have h1 : (Q ^ (k + 1)) x y = ∑ z, (Q ^ k) x z * Q z y := by
      rw [pow_succ, Matrix.mul_apply]
    have h2 : (Q ^ (k + 1)) y x = ∑ z, Q y z * (Q ^ k) z x := by
      rw [pow_succ', Matrix.mul_apply]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih x z, hQ_symm z y, mul_comm]

/-- Powers of an entrywise nonnegative matrix remain entrywise nonnegative. -/
private lemma matrix_pow_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ_nonneg : ∀ x y, 0 ≤ Q x y) (k : ℕ) (x y : X) :
    0 ≤ (Q ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ_nonneg z y)

/-- Self-adjointness of a symmetric matrix in the standard `ℓ²` inner product. -/
private lemma matrix_mulVec_selfAdjoint {X : Type*} [Fintype X]
    (Q : Matrix X X ℝ) (hQ_symm : ∀ x y, Q x y = Q y x) (g h : X → ℝ) :
    ∑ x, g x * Q.mulVec h x = ∑ x, Q.mulVec g x * h x := by
  calc ∑ x, g x * Q.mulVec h x
      = ∑ x, ∑ y, g x * Q x y * h y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ x, g x * Q x y * h y := Finset.sum_comm
    _ = ∑ y, Q.mulVec g y * h y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by rw [hQ_symm x y]; ring

/-- Log-convexity implies `(m 1 / m 0) ^ n ≤ m n / m 0` whenever `m 1 > 0`. -/
private lemma log_convex_ratio_pow_le {m : ℕ → ℝ}
    (hm_nonneg : ∀ k, 0 ≤ m k)
    (hlogconv : ∀ k, (m (k + 1)) ^ 2 ≤ m k * m (k + 2))
    (hm1_pos : 0 < m 1) :
    0 < m 0 ∧ ∀ n : ℕ, (m 1 / m 0) ^ n ≤ m n / m 0 := by
  have hm_succ_pos : ∀ k : ℕ, 0 < m (k + 1) := by
    intro k
    induction k with
    | zero => exact hm1_pos
    | succ k ih =>
      have hsq : 0 < (m (k + 1)) ^ 2 := sq_pos_of_pos ih
      have hprod : 0 < m k * m (k + 2) := lt_of_lt_of_le hsq (hlogconv k)
      rcases eq_or_lt_of_le (hm_nonneg (k + 2)) with h0 | hpos
      · rw [← h0, mul_zero] at hprod
        exact absurd hprod (lt_irrefl 0)
      · exact hpos
  have hm0_pos : 0 < m 0 := by
    have hsq : 0 < (m 1) ^ 2 := sq_pos_of_pos hm1_pos
    have hprod : 0 < m 0 * m 2 := lt_of_lt_of_le hsq (hlogconv 0)
    rcases eq_or_lt_of_le (hm_nonneg 0) with h0 | hpos
    · rw [← h0, zero_mul] at hprod
      exact absurd hprod (lt_irrefl 0)
    · exact hpos
  have hm_pos : ∀ k : ℕ, 0 < m k := fun k => by
    cases k with
    | zero => exact hm0_pos
    | succ k => exact hm_succ_pos k
  have hratio_mono : ∀ k : ℕ, m 1 / m 0 ≤ m (k + 1) / m k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep : m (k + 1) / m k ≤ m (k + 2) / m (k + 1) := by
        rw [div_le_div_iff₀ (hm_pos k) (hm_pos (k + 1))]
        have hlc := hlogconv k
        nlinarith only [hlc]
      exact le_trans ih hstep
  refine ⟨hm0_pos, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero, div_self (ne_of_gt hm0_pos)]
  | succ n ih =>
    rw [pow_succ]
    have hmul :
        (m 1 / m 0) ^ n * (m 1 / m 0) ≤ (m n / m 0) * (m (n + 1) / m n) :=
      mul_le_mul ih (hratio_mono n) (div_nonneg (hm_nonneg 1) (le_of_lt hm0_pos))
        (div_nonneg (hm_nonneg n) (le_of_lt hm0_pos))
    have hcancel : (m n / m 0) * (m (n + 1) / m n) = m (n + 1) / m 0 := by
      field_simp [ne_of_gt (hm_pos n), ne_of_gt hm0_pos]
    rwa [hcancel] at hmul

/-- Direct `ℓ`-step `ℓ²` operator norm bound for a symmetric nonnegative matrix `Q` whose `ℓ`-th
power has row sums at most `α`: `‖Q^ℓ f‖₂² ≤ α² ‖f‖₂²`. -/
theorem principal_submatrix_pow_l2_bound {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {α : ℝ} {ℓ : ℕ}
    (hα : 0 ≤ α)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (f : X → ℝ) :
    ∑ x, ((Q ^ ℓ).mulVec f x) ^ 2 ≤ α ^ 2 * ∑ x, (f x) ^ 2 := by
  have hQℓ_nonneg : ∀ x y, 0 ≤ (Q ^ ℓ) x y := matrix_pow_nonneg Q hQ_nonneg ℓ
  have hQℓ_symm : ∀ x y, (Q ^ ℓ) x y = (Q ^ ℓ) y x := matrix_pow_symm Q hQ_symm ℓ
  have hrow_abs : ∀ x, ∑ y, |(Q ^ ℓ) x y| ≤ α := fun x => by
    have heq : ∑ y, |(Q ^ ℓ) x y| = ∑ y, (Q ^ ℓ) x y :=
      Finset.sum_congr rfl fun y _ => abs_of_nonneg (hQℓ_nonneg x y)
    rw [heq]
    exact hrow x
  have hcol_abs : ∀ y, ∑ x, |(Q ^ ℓ) x y| ≤ α := fun y => by
    have heq : ∑ x, |(Q ^ ℓ) x y| = ∑ x, (Q ^ ℓ) y x :=
      Finset.sum_congr rfl fun x _ => by rw [hQℓ_symm x y, abs_of_nonneg (hQℓ_nonneg y x)]
    rw [heq]
    exact hrow y
  have hschur := schur_test_l2 (fun x y => (Q ^ ℓ) x y) hα hα hrow_abs hcol_abs f
  simpa [Matrix.mulVec, dotProduct, sq] using hschur

/-- Integer-power version of Section 7 Lemma 7.1: for symmetric nonnegative `Q` with `ℓ`-step row
sums at most `α` (`ℓ ≥ 1`), `‖Q f‖₂^(2ℓ) ≤ α² ‖f‖₂^(2ℓ)`. -/
theorem principal_submatrix_spectral_radius_pow {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {α : ℝ} {ℓ : ℕ}
    (hα : 0 ≤ α) (hℓ : 1 ≤ ℓ)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (f : X → ℝ) :
    (∑ x, (Q.mulVec f x) ^ 2) ^ ℓ ≤ α ^ 2 * (∑ x, (f x) ^ 2) ^ ℓ := by
  let m : ℕ → ℝ := fun k => ∑ x, ((Q ^ k).mulVec f x) ^ 2
  have hm0 : m 0 = ∑ x, (f x) ^ 2 := by
    simp [m, Matrix.one_mulVec]
  have hm1 : m 1 = ∑ x, (Q.mulVec f x) ^ 2 := by
    simp [m]
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hlogconv : ∀ k, (m (k + 1)) ^ 2 ≤ m k * m (k + 2) := by
    intro k
    let g : X → ℝ := (Q ^ k).mulVec f
    have h1 : (Q ^ (k + 1)).mulVec f = Q.mulVec g := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h2 : (Q ^ (k + 2)).mulVec f = Q.mulVec (Q.mulVec g) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, h1]
    have hinner : m (k + 1) = ∑ x, g x * Q.mulVec (Q.mulVec g) x := by
      calc m (k + 1)
          = ∑ x, Q.mulVec g x * Q.mulVec g x := by
            simp only [m, h1, sq]
        _ = ∑ x, g x * Q.mulVec (Q.mulVec g) x :=
            (matrix_mulVec_selfAdjoint Q hQ_symm g (Q.mulVec g)).symm
    have hcs :
        (∑ x, g x * Q.mulVec (Q.mulVec g) x) ^ 2 ≤
          (∑ x, (g x) ^ 2) * (∑ x, (Q.mulVec (Q.mulVec g) x) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    simpa only [m, hinner, h2, g] using hcs
  rw [← hm0, ← hm1]
  rcases eq_or_lt_of_le (hm_nonneg 1) with hm1_zero | hm1_pos
  · rw [← hm1_zero, zero_pow (by omega)]
    exact mul_nonneg (sq_nonneg α) (pow_nonneg (hm_nonneg 0) ℓ)
  · obtain ⟨hm0_pos, hpow_le⟩ := log_convex_ratio_pow_le hm_nonneg hlogconv hm1_pos
    have hℓ_bound : m ℓ ≤ α ^ 2 * m 0 := by
      simpa only [m, hm0] using
        principal_submatrix_pow_l2_bound Q hα hQ_symm hQ_nonneg hrow f
    have hratio : (m 1 / m 0) ^ ℓ ≤ α ^ 2 := by
      calc (m 1 / m 0) ^ ℓ
          ≤ m ℓ / m 0 := hpow_le ℓ
        _ ≤ (α ^ 2 * m 0) / m 0 := div_le_div_of_nonneg_right hℓ_bound (le_of_lt hm0_pos)
        _ = α ^ 2 := mul_div_cancel_right₀ (α ^ 2) (ne_of_gt hm0_pos)
    rw [div_pow, div_le_iff₀ (pow_pos hm0_pos ℓ)] at hratio
    exact hratio

/-- Section 7 Lemma 7.1 self-adjoint principal submatrix spectral radius bound:
if `Q` is symmetric and entrywise nonnegative with `∀ x, ∑ y, (Q ^ ℓ) x y ≤ α` (`0 < α`, `ℓ ≥ 1`),
then `‖Q f‖₂² ≤ α ^ (2 / ℓ) * ‖f‖₂²` for all `f : X → ℝ`. -/
theorem principal_submatrix_spectral_radius {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {α : ℝ} {ℓ : ℕ}
    (hα : 0 < α) (hℓ : 1 ≤ ℓ)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (f : X → ℝ) :
    ∑ x, (Q.mulVec f x) ^ 2 ≤ α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf0 : 0 ≤ ∑ x, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hQf0 : 0 ≤ ∑ x, (Q.mulVec f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rcases eq_or_lt_of_le hf0 with hf_zero | hf_pos
  · have hf_eq0 : ∀ x, f x = 0 := fun x => by
      have hle : (f x) ^ 2 ≤ 0 := by
        rw [hf_zero]
        exact Finset.single_le_sum (fun z _ => sq_nonneg (f z)) (Finset.mem_univ x)
      nlinarith [sq_nonneg (f x)]
    have hQf_zero : ∑ x, (Q.mulVec f x) ^ 2 = 0 := by
      simp [Matrix.mulVec, dotProduct, hf_eq0]
    rw [hQf_zero, ← hf_zero, mul_zero]
  · have hpow :=
      principal_submatrix_spectral_radius_pow Q (le_of_lt hα) hℓ hQ_symm hQ_nonneg hrow f
    have hratio_pow :
        ((∑ x, (Q.mulVec f x) ^ 2) / (∑ x, (f x) ^ 2)) ^ ℓ ≤ α ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hf_pos ℓ)]
      exact hpow
    set r : ℝ := (∑ x, (Q.mulVec f x) ^ 2) / (∑ x, (f x) ^ 2)
    have hr0 : 0 ≤ r := div_nonneg hQf0 (le_of_lt hf_pos)
    have hrpow_le : r ^ (ℓ : ℝ) ≤ α ^ (2 : ℝ) := by
      rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hratio_pow
    have hroot : (r ^ (ℓ : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤ (α ^ (2 : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hr0 _) hrpow_le (by positivity)
    have hlhs : (r ^ (ℓ : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) = r := by
      rw [← Real.rpow_mul hr0, mul_one_div_cancel (ne_of_gt hℓ_pos), Real.rpow_one]
    have hrhs : (α ^ (2 : ℝ)) ^ ((1 : ℝ) / (ℓ : ℝ)) = α ^ ((2 : ℝ) / (ℓ : ℝ)) := by
      rw [← Real.rpow_mul (le_of_lt hα), mul_one_div]
    rw [hlhs, hrhs] at hroot
    exact (div_le_iff₀ hf_pos).mp hroot

/-- Integer-power Rayleigh quotient bound for Section 7 Lemma 7.1:
`|⟨f, Q f⟩| ^ ℓ ≤ α * ‖f‖₂^(2ℓ)`. -/
theorem principal_submatrix_rayleigh_pow {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {α : ℝ} {ℓ : ℕ}
    (hα : 0 ≤ α) (hℓ : 1 ≤ ℓ)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (f : X → ℝ) :
    |∑ x, f x * Q.mulVec f x| ^ ℓ ≤ α * (∑ x, (f x) ^ 2) ^ ℓ := by
  have hcs :
      (∑ x, f x * Q.mulVec f x) ^ 2 ≤
        (∑ x, (f x) ^ 2) * (∑ x, (Q.mulVec f x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hpow := principal_submatrix_spectral_radius_pow Q hα hℓ hQ_symm hQ_nonneg hrow f
  have hf0 : 0 ≤ ∑ x, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsq :
      (|∑ x, f x * Q.mulVec f x| ^ ℓ) ^ 2 ≤ (α * (∑ x, (f x) ^ 2) ^ ℓ) ^ 2 := by
    calc (|∑ x, f x * Q.mulVec f x| ^ ℓ) ^ 2
        = ((∑ x, f x * Q.mulVec f x) ^ 2) ^ ℓ := by
          rw [← pow_mul, mul_comm ℓ 2, pow_mul, sq_abs]
      _ ≤ ((∑ x, (f x) ^ 2) * (∑ x, (Q.mulVec f x) ^ 2)) ^ ℓ :=
          pow_le_pow_left₀ (sq_nonneg _) hcs ℓ
      _ = (∑ x, (f x) ^ 2) ^ ℓ * (∑ x, (Q.mulVec f x) ^ 2) ^ ℓ := mul_pow _ _ ℓ
      _ ≤ (∑ x, (f x) ^ 2) ^ ℓ * (α ^ 2 * (∑ x, (f x) ^ 2) ^ ℓ) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hf0 ℓ)
      _ = (α * (∑ x, (f x) ^ 2) ^ ℓ) ^ 2 := by ring
  have hlhs0 : 0 ≤ |∑ x, f x * Q.mulVec f x| ^ ℓ := pow_nonneg (abs_nonneg _) ℓ
  have hrhs0 : 0 ≤ α * (∑ x, (f x) ^ 2) ^ ℓ := mul_nonneg hα (pow_nonneg hf0 ℓ)
  nlinarith only [hsq, hlhs0, hrhs0]

/-- Rayleigh quotient bound for Section 7 Lemma 7.1:
`|⟨f, Q f⟩| ≤ α ^ (1 / ℓ) * ‖f‖₂²`. -/
theorem principal_submatrix_rayleigh_bound {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) {α : ℝ} {ℓ : ℕ}
    (hα : 0 < α) (hℓ : 1 ≤ ℓ)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (hQ_nonneg : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, (Q ^ ℓ) x y ≤ α)
    (f : X → ℝ) :
    |∑ x, f x * Q.mulVec f x| ≤ α ^ ((1 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2 := by
  have hcs :
      (∑ x, f x * Q.mulVec f x) ^ 2 ≤
        (∑ x, (f x) ^ 2) * (∑ x, (Q.mulVec f x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hspec := principal_submatrix_spectral_radius Q hα hℓ hQ_symm hQ_nonneg hrow f
  have hf0 : 0 ≤ ∑ x, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hrpow_sq : (α ^ ((1 : ℝ) / (ℓ : ℝ))) ^ 2 = α ^ ((2 : ℝ) / (ℓ : ℝ)) := by
    rw [← Real.rpow_natCast (α ^ ((1 : ℝ) / (ℓ : ℝ))) 2, ← Real.rpow_mul (le_of_lt hα)]
    congr 1
    push_cast
    ring
  have hsq :
      |∑ x, f x * Q.mulVec f x| ^ 2 ≤ (α ^ ((1 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2) ^ 2 := by
    calc |∑ x, f x * Q.mulVec f x| ^ 2
        = (∑ x, f x * Q.mulVec f x) ^ 2 := sq_abs _
      _ ≤ (∑ x, (f x) ^ 2) * (∑ x, (Q.mulVec f x) ^ 2) := hcs
      _ ≤ (∑ x, (f x) ^ 2) * (α ^ ((2 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2) :=
          mul_le_mul_of_nonneg_left hspec hf0
      _ = (α ^ ((1 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2) ^ 2 := by
          rw [mul_pow, hrpow_sq]
          ring
  have hrhs0 : 0 ≤ α ^ ((1 : ℝ) / (ℓ : ℝ)) * ∑ x, (f x) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hα) _) hf0
  nlinarith only [hsq, abs_nonneg (∑ x, f x * Q.mulVec f x), hrhs0]

end Conjectures.Erdos.P585
