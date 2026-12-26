import Mathlib

/- Volume IV, C3, line 210. Separate generalized shift weights modulo the subspace of null sequences; on the boundary a nonzero geometric progression cannot tend to zero. -/

open Filter
open scoped Topology BigOperators

private theorem generalized_shift_zero
    (T : Module.End ℂ (ℕ → ℂ)) (hT : ∀ f n, T f n = f (n + 1))
    (z : ℂ) (hz : 1 ≤ ‖z‖) (k : ℕ) :
    ∀ f : ℕ → ℂ, Tendsto f atTop (𝓝 0) → ((T - z • 1) ^ k) f = 0 → f = 0 := by
  classical
  let A : Module.End ℂ (ℕ → ℂ) := T - z • 1
  have hA (f : ℕ → ℂ) (n : ℕ) : A f n = f (n + 1) - z * f n := by
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hT]
  induction k with
  | zero =>
    intro f hf hk
    simpa only [pow_zero, one_apply_eq_self] using hk
  | succ k ih =>
    intro f hf hk
    have hconv : Tendsto (A f) atTop (𝓝 0) := by
      change Tendsto (fun n => A f n) atTop (𝓝 0)
      have hshift := hf.comp (tendsto_add_atTop_nat 1)
      have hscale : Tendsto (fun n => z * f n) atTop (𝓝 (z * 0)) :=
        tendsto_const_nhds.mul hf
      simpa only [Function.comp_def, hA, mul_zero, sub_zero] using hshift.sub hscale
    have hkill : ((T - z • 1) ^ k) (A f) = 0 := by
      simpa only [A, pow_succ, mul_apply_eq_comp] using hk
    have hAz : A f = 0 := ih (A f) hconv hkill
    have hrec (n : ℕ) : f (n + 1) = z * f n := by
      have h := congrFun hAz n
      rw [hA] at h
      exact sub_eq_zero.mp h
    have hformula (n : ℕ) : f n = z ^ n * f 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hrec, ih, pow_succ]
        ring
    have hlower (n : ℕ) : ‖f 0‖ ≤ ‖f n‖ := by
      rw [hformula n, norm_mul, norm_pow]
      have hpow : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz
      nlinarith only [mul_le_mul_of_nonneg_right hpow (norm_nonneg (f 0))]
    have hn : Tendsto (fun n => ‖f n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hf.norm
    have hzeroNorm : ‖f 0‖ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hn
        (Eventually.of_forall hlower)) (norm_nonneg _)
    have hzero : f 0 = 0 := norm_eq_zero.mp hzeroNorm
    funext n
    change f n = 0
    rw [hformula n, hzero, mul_zero]

theorem Conjectures.GeneralizedRamanujan.RayWeightTest : (by
  classical
  exact ∀ (T : Module.End ℂ (ℕ → ℂ)), (∀ f n, T f n=f (n+1)) → ∀ (s : Finset ℂ) (v : ℂ → ℕ → ℂ), (∀ z ∈ s, ∃ k : ℕ, ((T-z • 1)^k) (v z)=0) → Summable (fun n => ‖∑ z ∈ s, v z n‖^2) → ∀ z ∈ s, v z ≠ 0 → ‖z‖ < 1) := by
  classical
  intro T hT s v hgen hsum
  let U : Submodule ℂ (ℕ → ℂ) := {
    carrier := {f | Tendsto f atTop (𝓝 0)}
    zero_mem' := tendsto_const_nhds, add_mem' := by
      intro f g hf hg
      change Tendsto (fun n => f n + g n) atTop (𝓝 0)
      simpa only [add_zero] using hf.add hg
    smul_mem' := by
      intro c f hf
      change Tendsto (fun n => c * f n) atTop (𝓝 0)
      simpa only [mul_zero] using tendsto_const_nhds.mul hf }
  have hInv : U ≤ U.comap T := by
    intro f hf
    change Tendsto (fun n => T f n) atTop (𝓝 0)
    simpa only [hT, Function.comp_def] using hf.comp (tendsto_add_atTop_nat 1)
  let Q : Module.End ℂ ((ℕ → ℂ) ⧸ U) := U.mapQ U T hInv
  have hQ (f : ℕ → ℂ) : Q (U.mkQ f) = U.mkQ (T f) := rfl
  have hpow (z : ℂ) (k : ℕ) (f : ℕ → ℂ) :
      ((Q - z • 1) ^ k) (U.mkQ f) = U.mkQ (((T - z • 1) ^ k) f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        hQ, map_sub, map_smul]
  have htotal : Tendsto (fun n => ∑ z ∈ s, v z n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h
  have hzero : U.mkQ (∑ z ∈ s, v z) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (by
      change Tendsto (∑ z ∈ s, v z) atTop (𝓝 0)
      have heq : (∑ z ∈ s, v z) = (fun n => ∑ z ∈ s, v z n) := by
        funext n
        simp only [Finset.sum_apply]
      rw [heq]
      exact htotal)
  have hsumQ : (∑ z ∈ s, U.mkQ (v z)) = 0 := by simpa only [map_sum] using hzero
  have hmem (z : ℂ) (hz : z ∈ s) : U.mkQ (v z) ∈ Q.maxGenEigenspace z := by
    obtain ⟨k, hk⟩ := hgen z hz
    apply (Module.End.mem_maxGenEigenspace Q z _).mpr
    exact ⟨k, by rw [hpow, hk, map_zero]⟩
  have hsep := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (fun z : ℂ => Q.maxGenEigenspace z)).mp
    (Module.End.independent_maxGenEigenspace Q) s (fun z => U.mkQ (v z)) hmem hsumQ
  intro z hz hv
  by_contra hnorm
  have hz1 : 1 ≤ ‖z‖ := le_of_not_gt hnorm
  have hzU : v z ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (hsep z hz)
  obtain ⟨k, hk⟩ := hgen z hz
  exact hv (generalized_shift_zero T hT z hz1 k (v z) hzU hk)
