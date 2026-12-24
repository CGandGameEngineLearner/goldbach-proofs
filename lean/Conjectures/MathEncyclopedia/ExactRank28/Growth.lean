import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Foundations
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
import Conjectures.MathEncyclopedia.ExactRank28.Zeros
import Conjectures.MathEncyclopedia.ExactRank28.Theta

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- RankBridge.Series
section
alias rankPowSucc := pow_succ'
noncomputable section
open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology
  vonMangoldt NumberField
namespace New
open scoped Classical
lemma FinPlace.one_lt_q {k : Type} [Field k] [NumberField k] (v : FinPlace k) : 1 < v.q :=
  NumberField.HeightOneSpectrum.one_lt_absNorm v

lemma mem_finPlacesAbove_iff {k : Type} [Field k] [NumberField k] {p : ℕ} (hp : p.Prime)
    {w : FinPlace k} : w ∈ finPlacesAbove k p ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  simp [finPlacesAbove, hp]

open OAI.NumberTheory.Transcendence.Artin in
lemma summable_absNorm_rpow {K : Type} [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-s) := by
  refine (Dedekind.weight_sum K (s := (s : ℂ)) (by simpa using hs)).summable.norm.congr ?_
  intro I
  by_cases h : Ideal.absNorm I = 0
  · have ht : -(s : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne')
    simp [Dedekind.weight, h, Complex.zero_cpow ht, Real.zero_rpow (neg_ne_zero.mpr (zero_lt_one.trans hs).ne')]
  · rw [Dedekind.weight, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
    simp
private lemma norm_neg_mul_cpow_le_rpow_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {σ : ℝ} {s : ℂ} (hσs : σ ≤ s.re)
    (v : FinPlace k) :
    ‖-(a v * (v.q : ℂ) ^ (-s))‖ ≤ (v.q : ℝ) ^ (-σ) := by
  rw [norm_neg, norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re]
  calc ‖a v‖ * (v.q : ℝ) ^ (-s.re)
      ≤ 1 * (v.q : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (ha v) (by positivity)
    _ = (v.q : ℝ) ^ (-s.re) := one_mul _
    _ ≤ (v.q : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (neg_le_neg hσs)

private lemma norm_log_one_add_neg_mul_cpow_le_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {σ : ℝ} {s : ℂ} (hσ : 1 ≤ σ)
    (hσs : σ ≤ s.re) (v : FinPlace k) :
    ‖Complex.log (1 + -(a v * (v.q : ℂ) ^ (-s)))‖ ≤ 2 * (v.q : ℝ) ^ (-σ) := by
  set w : ℂ := -(a v * (v.q : ℂ) ^ (-s))
  have h_le : ‖w‖ ≤ (v.q : ℝ) ^ (-σ) := norm_neg_mul_cpow_le_rpow_complex ha hσs v
  have h_inv : ‖w‖ ≤ (v.q : ℝ)⁻¹ := h_le.trans <| by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (neg_le_neg hσ)
  have h_half : ‖w‖ ≤ 1 / 2 := by
    rw [one_div]
    exact h_inv.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  calc ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
        linarith [Complex.norm_log_one_add_half_le_self h_half, norm_nonneg w]
    _ ≤ 2 * (v.q : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_left h_le zero_le_two

private lemma one_add_neg_mul_cpow_mem_slitPlane_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re)
    (v : FinPlace k) :
    1 + -(a v * (v.q : ℂ) ^ (-s)) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.2
  left
  have h_lt : ‖-(a v * (v.q : ℂ) ^ (-s))‖ < 1 := by
    calc ‖-(a v * (v.q : ℂ) ^ (-s))‖
        ≤ (v.q : ℝ) ^ (-1 : ℝ) := norm_neg_mul_cpow_le_rpow_complex ha hs v
      _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
      _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
  have h_re : -(‖-(a v * (v.q : ℂ) ^ (-s))‖) ≤ (-(a v * (v.q : ℂ) ^ (-s))).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [add_re, one_re]
  linarith

private lemma hasDerivAt_neg_tsum_log_euler {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ -∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z))))
      (-∑' v : FinPlace k, a v * Real.log v.q * (v.q : ℂ) ^ (-s) / (1 - a v * (v.q : ℂ) ^ (-s)))
      s := by
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, 1 < σ ∧ σ < s.re := exists_between hs
  let U : Set ℂ := {z : ℂ | σ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := hσs
  let u (v : FinPlace k) (z : ℂ) : ℂ := Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z)))
  let u' (v : FinPlace k) (z : ℂ) : ℂ :=
    a v * Real.log v.q * (v.q : ℂ) ^ (-z) / (1 - a v * (v.q : ℂ) ^ (-z))
  have hu_deriv (v : FinPlace k) (z : ℂ) (hz : z ∈ U) : HasDerivAt (u v) (u' v z) z := by
    have hq_pos : (0 : ℝ) < v.q := zero_lt_one.trans (mod_cast v.one_lt_q)
    have hq_ne : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans v.one_lt_q).ne'
    have h_cpow : HasDerivAt (fun w : ℂ ↦ (v.q : ℂ) ^ (-w))
        ((v.q : ℂ) ^ (-z) * Complex.log (v.q : ℂ) * (-1)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
      exact h1.const_cpow (Or.inl hq_ne)
    have h_inner : HasDerivAt (fun w : ℂ ↦ 1 + -(a v * (v.q : ℂ) ^ (-w)))
        (a v * Real.log v.q * (v.q : ℂ) ^ (-z)) z := by
      have h2 := ((h_cpow.const_mul (a v)).neg).const_add (1 : ℂ)
      convert h2 using 1
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
      ring
    have h_slit : 1 + -(a v * (v.q : ℂ) ^ (-z)) ∈ Complex.slitPlane :=
      one_add_neg_mul_cpow_mem_slitPlane_complex ha (hσ.le.trans hz.le) v
    simpa [u, u', sub_eq_add_neg] using h_inner.clog h_slit
  have h_sum_u : Summable fun v : FinPlace k ↦ 2 * (v.q : ℝ) ^ (-σ) :=
    ((summable_absNorm_rpow hσ).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
  have h_unif : TendstoUniformlyOn
      (fun (F : Finset (FinPlace k)) (z : ℂ) ↦ ∑ v ∈ F, u v z)
      (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) atTop U := by
    refine tendstoUniformlyOn_tsum h_sum_u fun v z hz ↦ ?_
    exact norm_log_one_add_neg_mul_cpow_le_complex ha hσ.le hz.le v
  have h_loc_unif := h_unif.tendstoLocallyUniformlyOn
  have h_diff_F (F : Finset (FinPlace k)) : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ v ∈ F, u v z) U :=
    fun z hz ↦ (DifferentiableAt.fun_sum fun v _ ↦ (hu_deriv v z hz).differentiableAt).differentiableWithinAt
  have h_diff_tsum : DifferentiableAt ℂ (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s :=
    (h_loc_unif.differentiableOn (Eventually.of_forall h_diff_F) hU_open).differentiableAt
      (hU_open.mem_nhds hsU)
  have h_deriv_lim :
      Tendsto (fun F : Finset (FinPlace k) ↦ deriv (fun z : ℂ ↦ ∑ v ∈ F, u v z) s) atTop
        (𝓝 (deriv (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s)) :=
    (h_loc_unif.deriv (Eventually.of_forall h_diff_F) hU_open).tendsto_at hsU
  have h_deriv_F (F : Finset (FinPlace k)) :
      deriv (fun z : ℂ ↦ ∑ v ∈ F, u v z) s = ∑ v ∈ F, u' v s :=
    (HasDerivAt.fun_sum fun v _ ↦ hu_deriv v s hsU).deriv
  have h_u'_summable : Summable (fun v : FinPlace k ↦ u' v s) := by
    set ε : ℝ := (s.re - 1) / 2 with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    have h_gt : 1 < s.re - ε := by rw [hε_def]; linarith
    have h_dom : Summable fun v : FinPlace k ↦ (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) :=
      ((summable_absNorm_rpow h_gt).comp_injective
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
    refine h_dom.of_norm_bounded fun v ↦ ?_
    have hq_nat_pos : 0 < v.q := zero_lt_one.trans v.one_lt_q
    have hq_pos : (0 : ℝ) < v.q := mod_cast hq_nat_pos
    have h_den : (1 / 2 : ℝ) ≤ ‖1 - a v * (v.q : ℂ) ^ (-s)‖ := by
      have h_le : ‖a v * (v.q : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        simpa [norm_neg, one_div] using
          (norm_neg_mul_cpow_le_rpow_complex ha hs.le v).trans
            ((Real.rpow_neg_one _).le.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q)))
      have h_sub := norm_sub_norm_le (1 : ℂ) (a v * (v.q : ℂ) ^ (-s))
      simp only [norm_one] at h_sub
      linarith
    have h_log_le : Real.log v.q ≤ (v.q : ℝ) ^ ε / ε := by
      have h1 : ε * Real.log v.q ≤ Real.exp (ε * Real.log v.q) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp _)
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos] at h1
      exact (le_div_iff₀ hε_pos).2 h1
    have h_num : ‖a v * Real.log v.q * (v.q : ℂ) ^ (-s)‖ ≤
        ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg _),
        Complex.norm_natCast_cpow_of_pos hq_nat_pos, neg_re]
      calc ‖a v‖ * Real.log v.q * (v.q : ℝ) ^ (-s.re)
          ≤ 1 * ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by
            gcongr
            · exact ha v
        _ = ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by ring
    calc ‖u' v s‖ = ‖a v * Real.log v.q * (v.q : ℂ) ^ (-s)‖ / ‖1 - a v * (v.q : ℂ) ^ (-s)‖ :=
          norm_div _ _
      _ ≤ ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) / (1 / 2) :=
          div_le_div₀ (by positivity) h_num (by positivity) h_den
      _ = (2 / ε) * ((v.q : ℝ) ^ ε * (v.q : ℝ) ^ (-s.re)) := by ring
      _ = (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
  have h_eq_deriv : deriv (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s = ∑' v : FinPlace k, u' v s := by
    simp_rw [h_deriv_F] at h_deriv_lim
    exact tendsto_nhds_unique h_deriv_lim h_u'_summable.hasSum
  exact (h_eq_deriv ▸ h_diff_tsum.hasDerivAt).neg

private lemma exponential_product {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace k => (1 - a v * (v.q : ℂ) ^ (-s))⁻¹)
      (Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-s))))) := by
  have h_sum_u : Summable fun v : FinPlace k ↦ 2 * (v.q : ℝ) ^ (-s.re) :=
    ((summable_absNorm_rpow hs).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
  have hsum : Summable (fun v => Complex.log (1 + -(a v * (v.q : ℂ) ^ (-s)))) :=
    h_sum_u.of_norm_bounded (norm_log_one_add_neg_mul_cpow_le_complex ha hs.le le_rfl)
  rw [Complex.exp_neg]
  simp only [sub_eq_add_neg]
  exact (hasProd_of_hasSum_log (fun v ↦ slitPlane_ne_zero
    (one_add_neg_mul_cpow_mem_slitPlane_complex ha hs.le v)) hsum.hasSum).inv₀ (exp_ne_zero _)

lemma ideal_series_exp {k : Type} [Field k] [NumberField k]
    {a : Ideal (𝓞 k) →*₀ ℂ} (ha : ∀ I, ‖a I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 k), a I * (I.absNorm : ℂ) ^ (-s)) =
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(a v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  exact (Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct k a ha s hs).2.1.unique
    (exponential_product (a := fun v : FinPlace k => a v.asIdeal) (fun v => ha _) hs)

private lemma hasSum_prod_logDeriv_of_mulHom {k : Type} [Field k] [NumberField k]
    {χI : Ideal (𝓞 k) →*₀ ℂ} (hχI : ∀ I : Ideal (𝓞 k), ‖χI I‖ ≤ 1)
    {P_prin : Prop} {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_dir : ∀ s : ℂ, 1 < s.re → L s = (if P_prin then s - 1 else 1) *
      ∑' I : Ideal (𝓞 k), χI I * (I.absNorm : ℂ) ^ (-s))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : FinPlace k × ℕ ↦
        (χI p.1.asIdeal) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) *
          ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s))
      ((if P_prin then 1 else 0) / (s - 1) - logDeriv L s) := by
  let a (v : FinPlace k) : ℂ := χI v.asIdeal
  have ha (v : FinPlace k) : ‖a v‖ ≤ 1 := hχI v.asIdeal
  let f (z : ℂ) : ℂ := -∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z)))
  let g (z : ℂ) : ℂ :=
    -∑' v : FinPlace k, a v * Real.log v.q * (v.q : ℂ) ^ (-z) / (1 - a v * (v.q : ℂ) ^ (-z))
  let E (z : ℂ) : ℂ := (if P_prin then z - 1 else 1) * Complex.exp (f z)
  have hf_deriv (z : ℂ) (hz : 1 < z.re) : HasDerivAt f (g z) z :=
    hasDerivAt_neg_tsum_log_euler ha hz
  have h_open : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have h_ev : L =ᶠ[𝓝 s] E := Filter.eventually_of_mem h_open fun z hz ↦
    by rw [hL_dir z hz, ideal_series_exp hχI hz]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have h_logDeriv : logDeriv L s = (if P_prin then 1 else 0) / (s - 1) + g s := by
    have h_eq_ld : logDeriv L s = logDeriv E s := by
      rw [logDeriv_apply, logDeriv_apply, h_ev.eq_of_nhds, h_ev.deriv_eq]
    rw [h_eq_ld]
    have h_ld_exp : logDeriv (fun z : ℂ ↦ Complex.exp (f z)) s = g s := by
      rw [logDeriv_apply, (hf_deriv s hs).cexp.deriv]
      field_simp [Complex.exp_ne_zero (f s)]
    have h_pref_ne : (if P_prin then s - 1 else 1) ≠ 0 := by
      split_ifs <;> simp [hs1]
    have h_pref_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if P_prin then z - 1 else 1) s := by
      split_ifs <;> fun_prop
    have h_mul : logDeriv E s =
        logDeriv (fun z : ℂ ↦ if P_prin then z - 1 else 1) s +
          logDeriv (fun z : ℂ ↦ Complex.exp (f z)) s :=
      logDeriv_mul (f := fun z : ℂ ↦ if P_prin then z - 1 else 1)
        (g := fun z : ℂ ↦ Complex.exp (f z)) s h_pref_ne (Complex.exp_ne_zero (f s))
        h_pref_diff (hf_deriv s hs).cexp.differentiableAt
    rw [h_mul, h_ld_exp]
    congr 1
    split_ifs <;> simp [logDeriv_apply]
  have h_geom (v : FinPlace k) :
      HasSum (fun j : ℕ ↦ (a v) ^ (j + 1) * (Real.log v.q : ℂ) * ((v.q ^ (j + 1) : ℕ) : ℂ) ^ (-s))
        (a v * Real.log v.q * (v.q : ℂ) ^ (-s) / (1 - a v * (v.q : ℂ) ^ (-s))) := by
    set w : ℂ := a v * (v.q : ℂ) ^ (-s)
    have hw : ‖w‖ < 1 := by
      have h1 := norm_neg_mul_cpow_le_rpow_complex ha hs.le v
      rw [norm_neg] at h1
      calc ‖w‖ ≤ (v.q : ℝ) ^ (-1 : ℝ) := h1
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
    have h_base := (hasSum_geometric_of_norm_lt_one hw).mul_left (a v * Real.log v.q * (v.q : ℂ) ^ (-s))
    rw [← div_eq_mul_inv] at h_base
    refine h_base.congr_fun fun j ↦ ?_
    have h_cpow_pow (m : ℕ) : ((v.q ^ m : ℕ) : ℂ) ^ (-s) = ((v.q : ℂ) ^ (-s)) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
    have h_cpow : ((v.q ^ (j + 1) : ℕ) : ℂ) ^ (-s) = (v.q : ℂ) ^ (-s) * ((v.q : ℂ) ^ (-s)) ^ j := by
      rw [h_cpow_pow, rankPowSucc]
    rw [h_cpow, rankPowSucc]
    simp only [w, mul_pow]
    ring
  have h_summable_prod :
      Summable (fun p : FinPlace k × ℕ ↦
        (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s)) := by
    let term (p : FinPlace k × ℕ) : ℂ :=
      (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s)
    have h_norm_term (p : FinPlace k × ℕ) :
        ‖term p‖ ≤ Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by
      have hq_nat_pos : 0 < p.1.q := zero_lt_one.trans p.1.one_lt_q
      have hq_pos : (0 : ℝ) < p.1.q := mod_cast hq_nat_pos
      have hq_pow_nat_pos : 0 < p.1.q ^ (p.2 + 1) := pow_pos hq_nat_pos _
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg _),
        Complex.norm_natCast_cpow_of_pos hq_pow_nat_pos, neg_re, Nat.cast_pow,
        ← Real.rpow_natCast_mul hq_pos.le, mul_comm (↑(p.2 + 1) : ℝ),
        Real.rpow_mul_natCast hq_pos.le]
      calc ‖a p.1‖ ^ (p.2 + 1) * Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1)
          ≤ 1 ^ (p.2 + 1) * Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by
            gcongr; exact ha p.1
        _ = Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by simp
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun v ↦ (h_geom v).summable.norm, ?_⟩
    set ε : ℝ := (s.re - 1) / 2 with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    have h_gt : 1 < s.re - ε := by rw [hε_def]; linarith
    have h_dom : Summable fun v : FinPlace k ↦ (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) :=
      ((summable_absNorm_rpow h_gt).comp_injective
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
    refine h_dom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun v ↦ ?_
    have hq_pos : (0 : ℝ) < v.q := zero_lt_one.trans (mod_cast v.one_lt_q)
    have h_r_lt : (v.q : ℝ) ^ (-s.re) < 1 := by
      calc (v.q : ℝ) ^ (-s.re) ≤ (v.q : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
    have h_r_le_half : (v.q : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (v.q : ℝ) ^ (-s.re) ≤ (v.q : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (mod_cast v.one_lt_q)
    have h_geom_r :
        HasSum (fun j : ℕ ↦ Real.log v.q * ((v.q : ℝ) ^ (-s.re)) ^ (j + 1))
          (Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re))) := by
      have h1 := (hasSum_geometric_of_lt_one (by positivity) h_r_lt).mul_left
        (Real.log v.q * (v.q : ℝ) ^ (-s.re))
      rw [← div_eq_mul_inv] at h1
      exact h1.congr_fun fun j ↦ by rw [rankPowSucc]; ring
    have h_tsum_le : ∑' j : ℕ, ‖term (v, j)‖ ≤
        Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re)) :=
      (Summable.tsum_le_tsum (fun j ↦ h_norm_term (v, j)) (h_geom v).summable.norm h_geom_r.summable).trans_eq
        h_geom_r.tsum_eq
    have h_log_le : Real.log v.q ≤ (v.q : ℝ) ^ ε / ε := by
      have h1 : ε * Real.log v.q ≤ Real.exp (ε * Real.log v.q) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp _)
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos] at h1
      exact (le_div_iff₀ hε_pos).2 h1
    calc ∑' j : ℕ, ‖term (v, j)‖
        ≤ Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re)) := h_tsum_le
      _ ≤ ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right h_log_le (by positivity)) (by positivity) (by linarith)
      _ = (2 / ε) * ((v.q : ℝ) ^ ε * (v.q : ℝ) ^ (-s.re)) := by ring
      _ = (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
  have h_eq : ∑' p : FinPlace k × ℕ,
      (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s) = -g s := by
    rw [h_summable_prod.tsum_prod]
    simp only [g, neg_neg]
    exact tsum_congr fun v ↦ (h_geom v).tsum_eq
  convert (h_eq ▸ h_summable_prod.hasSum) using 1
  rw [h_logDeriv]
  ring
lemma IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay
    {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (vonMangoldtRay k χ) s
      ((if χ.IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s) := by
  let χI : Ideal (𝓞 k) →*₀ ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_mul' := χ.map_mul'
      map_zero' := (χ.eq_zero_iff' ⊥).2 (Or.inl rfl) }
  have h_sum_prod :
      HasSum (fun p : FinPlace k × ℕ ↦
          (χ p.1.asIdeal) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s))
        ((if χ.IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s) :=
    hasSum_prod_logDeriv_of_mulHom (χI := χI) hχ hL.1 hL.2 hs
  have h_fiber := h_sum_prod.tsum_fiberwise (fun p : FinPlace k × ℕ ↦ p.1.q ^ (p.2 + 1))
  have h_fiber_eq (n : ℕ) :
      ∑' p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n},
          (χ p.1.1.asIdeal) ^ (p.1.2 + 1) * (Real.log p.1.1.q : ℂ) *
            ((p.1.1.q ^ (p.1.2 + 1) : ℕ) : ℂ) ^ (-s) =
        LSeries.term (vonMangoldtRay k χ) s n := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [LSeries.term_zero]
      have : IsEmpty {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = 0} :=
        ⟨fun ⟨⟨v, j⟩, hvj⟩ ↦ pow_ne_zero (j + 1) (zero_lt_one.trans v.one_lt_q).ne' hvj⟩
      exact tsum_empty
    · rw [LSeries.term_of_ne_zero hn0, vonMangoldtRay, ite_eq_right hn0, Finset.sum_div]
      have h_factor (p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n}) :
          (χ p.1.1.asIdeal) ^ (p.1.2 + 1) * (Real.log p.1.1.q : ℂ) *
              ((p.1.1.q ^ (p.1.2 + 1) : ℕ) : ℂ) ^ (-s) =
            (χ p.1.1.asIdeal) ^ (Nat.log p.1.1.q n) * (Real.log p.1.1.q : ℂ) / (n : ℂ) ^ s := by
        have hlog : Nat.log p.1.1.q n = p.1.2 + 1 := by
          obtain ⟨⟨v, j⟩, hvj⟩ := p
          dsimp only at hvj ⊢
          rw [← hvj, Nat.log_pow v.one_lt_q]
        rw [hlog, p.2, cpow_neg, div_eq_mul_inv]
      simp_rw [h_factor]
      let T : Finset (FinPlace k) :=
        (finPlacesAbove k n.minFac).filter fun v ↦ ∃ j : ℕ, j ≠ 0 ∧ v.q ^ j = n
      let h_eqv : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n} ≃ {v : FinPlace k // v ∈ T} :=
        { toFun p := ⟨p.1.1, by
            have hn1 : n ≠ 1 := by
              intro h1
              have hgt : 1 < p.1.1.q ^ (p.1.2 + 1) := one_lt_pow₀ p.1.1.one_lt_q (Nat.succ_ne_zero _)
              omega
            have hp : n.minFac.Prime := Nat.minFac_prime hn1
            have h_dvd_q : n.minFac ∣ p.1.1.q := by
              have h1 : n.minFac ∣ p.1.1.q ^ (p.1.2 + 1) := p.2.symm ▸ Nat.minFac_dvd n
              exact hp.dvd_of_dvd_pow h1
            have h_mem : (n.minFac : 𝓞 k) ∈ p.1.1.asIdeal := by
              have h_abs : Ideal.absNorm (p.1.1.asIdeal.under ℤ) = p.1.1.q.minFac := by
                have h_under_prime := Nat.absNorm_under_prime p.1.1.asIdeal
                have h_pow : Ideal.absNorm (p.1.1.asIdeal.under ℤ) ^ p.1.1.asIdeal.inertiaDeg ℤ =
                    p.1.1.q :=
                  (p.1.1.asIdeal.under ℤ).absNorm_pow_inertiaDeg p.1.1.asIdeal
                rw [← h_pow, h_under_prime.pow_minFac (p.1.1.asIdeal.inertiaDeg_pos ℤ).ne']
              have h_min_eq : p.1.1.q.minFac = n.minFac := by
                have h_le1 : p.1.1.q.minFac ≤ n.minFac := Nat.minFac_le_of_dvd hp.two_le h_dvd_q
                have h_dvd_n : p.1.1.q.minFac ∣ n :=
                  ((Nat.minFac_dvd _).trans (dvd_pow_self _ (Nat.succ_ne_zero _))).trans
                    (dvd_of_eq p.2)
                have h_le2 : n.minFac ≤ p.1.1.q.minFac :=
                  Nat.minFac_le_of_dvd (Nat.minFac_prime p.1.1.one_lt_q.ne').two_le h_dvd_n
                omega
              have h_mem_under : (n.minFac : ℤ) ∈ p.1.1.asIdeal.under ℤ := by
                have h_eq_span : p.1.1.asIdeal.under ℤ = Ideal.span {(n.minFac : ℤ)} := by
                  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (p.1.1.asIdeal.under ℤ)
                  have ha_abs : a.natAbs = n.minFac := by
                    have h_n := congrArg Ideal.absNorm ha
                    rw [h_abs, h_min_eq, Ideal.absNorm_span_singleton, Algebra.norm_self] at h_n
                    simpa using h_n.symm
                  rw [ha, Ideal.span_singleton_eq_span_singleton, ← ha_abs]
                  exact Int.associated_natAbs a
                rw [h_eq_span]
                exact Ideal.subset_span rfl
              simpa [Ideal.mem_under] using h_mem_under
            exact Finset.mem_filter.2 ⟨(mem_finPlacesAbove_iff hp).2 h_mem,
              ⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩⟩⟩
          invFun v :=
            have hex : ∃ j : ℕ, j ≠ 0 ∧ v.1.q ^ j = n := (Finset.mem_filter.1 v.2).2
            ⟨(v.1, hex.choose - 1), by
              have h1 := hex.choose_spec.1
              have h2 := hex.choose_spec.2
              rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]⟩
          left_inv p := by
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · dsimp only
              have h_pow_eq : p.1.1.q ^ (Exists.choose
                  (⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩ : ∃ j, j ≠ 0 ∧ p.1.1.q ^ j = n)) =
                  p.1.1.q ^ (p.1.2 + 1) :=
                (Exists.choose_spec
                  (⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩ : ∃ j, j ≠ 0 ∧ p.1.1.q ^ j = n)).2.trans
                  p.2.symm
              have h_eq := Nat.pow_right_injective p.1.1.one_lt_q h_pow_eq
              omega
          right_inv v := Subtype.ext rfl }
      have h_tsum_eq :
          (∑' p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n},
              (χ p.1.1.asIdeal) ^ (Nat.log p.1.1.q n) * (Real.log p.1.1.q : ℂ) / (n : ℂ) ^ s) =
            ∑' v : {v : FinPlace k // v ∈ T},
              (χ v.1.asIdeal) ^ (Nat.log v.1.q n) * (Real.log v.1.q : ℂ) / (n : ℂ) ^ s :=
        Equiv.tsum_eq h_eqv
          (fun v : {v : FinPlace k // v ∈ T} ↦
            (χ v.1.asIdeal) ^ (Nat.log v.1.q n) * (Real.log v.1.q : ℂ) / (n : ℂ) ^ s)
      rw [h_tsum_eq, tsum_fintype,
        Finset.sum_coe_sort T (fun v : FinPlace k ↦
          (χ v.asIdeal) ^ (Nat.log v.q n) * (Real.log v.q : ℂ) / (n : ℂ) ^ s),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
  rw [LSeriesHasSum]
  exact h_fiber.congr_fun fun n ↦ (h_fiber_eq n).symm

end New
end
end

-- BachClassGroup.LogDeriv
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z
    simp
  rwa [e] at h

variable (K : Type) [Field K] [NumberField K]

lemma discr_cast_eq : (((|NumberField.discr K| : ℤ)) : ℂ) = ((absDiscr K : ℝ) : ℂ) := by
  rw [absDiscr, ← Int.cast_abs, Complex.ofReal_intCast]

lemma zetaGammaFactor_eq [IsTotallyReal K] :
    AbelianQuotient.zetaGammaFactor K =
      fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ Module.finrank ℚ K := by
  funext z
  rw [AbelianQuotient.zetaGammaFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one,
    discr_cast_eq, IsTotallyReal.finrank]

lemma zetaGammaFactor_facts [IsTotallyReal K] {s : ℂ} (hs : 0 < s.re) :
    AbelianQuotient.zetaGammaFactor K s ≠ 0 ∧
    DifferentiableAt ℂ (AbelianQuotient.zetaGammaFactor K) s ∧
    logDeriv (AbelianQuotient.zetaGammaFactor K) s =
      (Real.log (absDiscr K) : ℂ) / 2 +
        (Module.finrank ℚ K : ℂ) * logDeriv Complex.Gammaℝ s := by
  rw [zetaGammaFactor_eq]
  have hD : ((absDiscr K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  have hΓ0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hΓd : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_Gammaℝ hs
  have hf : HasDerivAt (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2))
      (((absDiscr K : ℝ) : ℂ) ^ (s / 2) * Complex.log ((absDiscr K : ℝ) : ℂ) * (1 / 2)) s := by
    have h := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow
      (c := ((absDiscr K : ℝ) : ℂ)) (Or.inl hD)
    simpa using h
  have hf0 : ((absDiscr K : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hD)
  have hg0 : Complex.Gammaℝ s ^ Module.finrank ℚ K ≠ 0 := pow_ne_zero _ hΓ0
  have hgd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ z ^ Module.finrank ℚ K) s :=
    hΓd.pow _
  have hmul : logDeriv (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ Module.finrank ℚ K) s =
      logDeriv (fun z : ℂ => ((absDiscr K : ℝ) : ℂ) ^ (z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gammaℝ z ^ Module.finrank ℚ K) s :=
    logDeriv_fun_mul s hf0 hg0 hf.differentiableAt hgd
  refine ⟨mul_ne_zero hf0 hg0, hf.differentiableAt.mul hgd, ?_⟩
  rw [hmul, logDeriv_fun_pow hΓd, logDeriv_apply, hf.deriv,
    Complex.ofReal_log (absDiscr_pos K).le]
  field_simp

theorem logDerivCompletedL (hZ : CompletedLZeros K)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    LogDerivCompletedL K := by
  intro _ χ hχ Λ hΛ s hs
  obtain ⟨hL, hprod, -⟩ := hZ χ hχ Λ hΛ
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hL0 : New.entireRayHeckeL K χ s ≠ 0 :=
    evenRayNonzero χ hχ (by linarith)
  have hLd : DifferentiableAt ℂ (New.entireRayHeckeL K χ) s := hL.1 s
  obtain ⟨hG0, hGd, hGl⟩ := zetaGammaFactor_facts K hs0
  have hsum := New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay (hN χ hχ) hL hs
  have hev : Λ =ᶠ[𝓝 s] fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z := by
    have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs0] with z hz
    exact hprod z hz
  have hlog : logDeriv Λ s = logDeriv (fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z) s :=
    (logDeriv_congr_nhds hev).self_of_nhds
  convert hsum using 1
  rw [hlog]
  by_cases hP : χ.IsPrincipal
  · simp only [hP, ite_true]
    have h1 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s =
        1 / s + logDeriv (AbelianQuotient.zetaGammaFactor K) s := by
      have h := logDeriv_fun_mul (f := fun z : ℂ => z)
        (g := AbelianQuotient.zetaGammaFactor K) s hsne hG0 differentiableAt_fun_id hGd
      rw [h, logDeriv_id']
    have h2 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z)
        (g := New.entireRayHeckeL K χ) s (mul_ne_zero hsne hG0) hL0
        (differentiableAt_fun_id.mul hGd) hLd
    rw [h2, h1, hGl]
    ring
  · simp only [hP, ite_false, one_mul]
    have h2 : logDeriv (fun z : ℂ => AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (AbelianQuotient.zetaGammaFactor K) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := AbelianQuotient.zetaGammaFactor K)
        (g := New.entireRayHeckeL K χ) s hG0 hL0 hGd hLd
    rw [h2, hGl]
    ring

end Bach
end
end

-- DedekindZetaZeroFree.Analysis.Gamma.ElementaryNormBounds
section
section

namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory Set

lemma gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma gamma_norm_le_add_nat {s : ℂ} (hs : 1 ≤ |s.im|) (n : ℕ) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s+n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have him : (s+(n:ℂ)).im = s.im := by simp
    have hn : 1 ≤ ‖s+(n:ℂ)‖ := hs.trans (by simpa using Complex.abs_im_le_norm (s+(n:ℂ)))
    have hne : s+(n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hn)
    calc
      _ ≤ ‖Complex.Gamma (s+n)‖ := ih
      _ ≤ ‖s+(n:ℂ)‖*‖Complex.Gamma (s+n)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hn
      _ = ‖Complex.Gamma (s+(n+1:ℕ))‖ := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]

lemma complex_sin_norm_le_exp_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have hp : ‖Complex.exp (-s*Complex.I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using le_abs_self s.im
  have hm : ‖Complex.exp (s*Complex.I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using neg_le_abs s.im
  have hd := (norm_sub_le (Complex.exp (-s*Complex.I)) (Complex.exp (s*Complex.I))).trans
    (add_le_add hp hm)
  norm_num
  simp only [neg_mul] at hd
  linarith

lemma gamma_real_interval_bound {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, Real.Gamma x ≤ M := by
  have hc : ContinuousOn (fun x : ℝ => Complex.Gamma (x:ℂ)) (Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (Complex.continuousAt_Gamma (x:ℂ) ?_).comp Complex.continuous_ofReal.continuousAt
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at hr
    have : (0:ℝ) ≤ n := by positivity
    linarith [hx.1]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  exact (Complex.re_le_norm (Complex.Gamma (x:ℂ))).trans ((hM x hx).trans (le_max_left _ _))

end

end DedekindZetaZeroFree
end
end

-- DedekindZetaZeroFree.LFunctions.Hecke.ReciprocalGammaFactorStripBounds
section
section

namespace DedekindZetaZeroFree

private lemma gamma_inv_reflection {s : ℂ} (hs : s.im ≠ 0) :
    (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi := by
  have hGam : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero (fun m hm => hs (by rw [hm]; simp))
  have hGam1 : Complex.Gamma (1 - s) ≠ 0 := by
    refine Complex.Gamma_ne_zero (fun m hm => ?_)
    have : (1 - s).im = 0 := by rw [hm]; simp
    simp [Complex.sub_im] at this
    exact hs this
  have h := Complex.Gamma_mul_Gamma_one_sub s
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    exact mul_ne_zero hGam hGam1 h
  have h2 : Complex.Gamma (1 - s) =
      (Complex.Gamma s)⁻¹ * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) := by
    have := congrArg (fun x => (Complex.Gamma s)⁻¹ * x) h
    rw [← mul_assoc, inv_mul_cancel₀ hGam, one_mul] at this
    exact this
  rw [h2]
  field_simp

theorem gamma_inverse_strip_exp_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ G : ℝ, 0 < G ∧ ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im|) := by

  obtain ⟨n, hn⟩ : ∃ n : ℕ, b ≤ (n : ℝ) := ⟨Nat.ceil b, Nat.le_ceil b⟩

  obtain ⟨M, hMpos, hM⟩ :=
    gamma_real_interval_bound (a := 1 - b + n) (b := 1 - a + n) (by linarith)

  have hcont : Continuous fun p : ℝ × ℝ =>
      ‖(Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖ := by
    apply Continuous.norm
    exact Complex.differentiable_one_div_Gamma.continuous.comp (by continuity)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (M / Real.pi) (max C 1), ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro s hs
    obtain ⟨hsa, hsb⟩ := hs
    rcases le_or_gt (1 : ℝ) |s.im| with hbig | hsmall
    ·
      have him : s.im ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hbig; norm_num at hbig
      have him1 : 1 ≤ |(1 - s).im| := by
        have : (1 - s).im = -s.im := by simp
        rw [this, abs_neg]; exact hbig
      have hre : (1 - s + (n : ℂ)).re = 1 - s.re + (n : ℝ) := by simp
      have hpos : 0 < (1 - s + (n : ℂ)).re := by
        rw [hre]; linarith
      have hmem : (1 - s + (n : ℂ)).re ∈ Set.Icc (1 - b + n) (1 - a + n) := by
        rw [hre, Set.mem_Icc]; constructor <;> linarith
      have hGbound : ‖Complex.Gamma (1 - s)‖ ≤ M := by
        calc ‖Complex.Gamma (1 - s)‖ ≤ ‖Complex.Gamma (1 - s + (n : ℂ))‖ :=
              gamma_norm_le_add_nat him1 n
          _ ≤ Real.Gamma ((1 - s + (n : ℂ)).re) := gamma_norm_le_real hpos
          _ ≤ M := hM _ hmem
      have hSbound : ‖Complex.sin ((Real.pi : ℂ) * s)‖ ≤ Real.exp (Real.pi * |s.im|) := by
        have h := complex_sin_norm_le_exp_im ((Real.pi : ℂ) * s)
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos Real.pi_pos] at h
        exact h
      rw [gamma_inv_reflection him, norm_div, norm_mul]
      have hnorm : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [hnorm]
      calc ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin ((Real.pi : ℂ) * s)‖ / Real.pi
          ≤ M * Real.exp (Real.pi * |s.im|) / Real.pi := by
            apply div_le_div_of_nonneg_right _ Real.pi_pos.le
            exact mul_le_mul hGbound hSbound (norm_nonneg _) hMpos.le
        _ = M / Real.pi * Real.exp (Real.pi * |s.im|) := by ring
        _ ≤ max (M / Real.pi) (max C 1) * Real.exp (Real.pi * |s.im|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    ·
      have hGpos : 0 < max (M / Real.pi) (max C 1) :=
        lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
      have hmemK : (s.re, s.im) ∈ Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨hsa, hsb⟩,
          ⟨by linarith [neg_abs_le s.im, hsmall], by linarith [le_abs_self s.im, hsmall]⟩⟩
      have hCapp := hC (s.re, s.im) hmemK
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.re_add_im] at hCapp
      calc ‖(Complex.Gamma s)⁻¹‖ ≤ C := hCapp
        _ ≤ max (M / Real.pi) (max C 1) := le_trans (le_max_left C 1) (le_max_right _ _)
        _ = max (M / Real.pi) (max C 1) * 1 := (mul_one _).symm
        _ ≤ max (M / Real.pi) (max C 1) * Real.exp (Real.pi * |s.im|) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hGpos.le

theorem gammaC_inverse_strip_exp_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ GC : ℝ, 0 < GC ∧ ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b →
      ‖(Complex.Gammaℂ s)⁻¹‖ ≤ GC * Real.exp (Real.pi * |s.im|) := by
  obtain ⟨G, hGpos, hG⟩ := gamma_inverse_strip_exp_bound a b hab
  refine ⟨max (G * (2 * Real.pi) ^ b / 2) 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · intro s hs
    obtain ⟨hsa, hsb⟩ := hs
    have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring

    have hpow : ‖(2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹‖ = (2 * Real.pi) ^ s.re / 2 := by
      rw [norm_inv, norm_mul, hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.neg_re, Complex.norm_ofNat, Real.rpow_neg (by positivity)]
      field_simp
    have hle : (2 * Real.pi) ^ s.re ≤ (2 * Real.pi) ^ b :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hsb
    have hGs : ‖(Complex.Gamma s)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im|) := hG s ⟨hsa, hsb⟩
    rw [Complex.Gammaℂ_def]
    have hnorm : ‖(2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s)⁻¹‖ =
        ‖(2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ := by
      rw [mul_inv, norm_mul]
    rw [hnorm]
    calc ‖(2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖
        ≤ ((2 * Real.pi) ^ s.re / 2) * (G * Real.exp (Real.pi * |s.im|)) := by
          refine mul_le_mul hpow.le hGs (norm_nonneg _) ?_
          positivity
      _ ≤ ((2 * Real.pi) ^ b / 2) * (G * Real.exp (Real.pi * |s.im|)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hGpos.le (Real.exp_pos _).le)
          exact div_le_div_of_nonneg_right hle (by norm_num)
      _ = G * (2 * Real.pi) ^ b / 2 * Real.exp (Real.pi * |s.im|) := by ring
      _ ≤ max (G * (2 * Real.pi) ^ b / 2) 1 * Real.exp (Real.pi * |s.im|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end DedekindZetaZeroFree
end
end

-- RankBridge.Arch
section
noncomputable section
open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
namespace Bach.FiniteOrder

lemma gammaR_control : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
    ‖(Complex.Gammaℝ z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨G, hG, hg⟩ := gamma_inverse_strip_exp_bound (-1) 1 (by norm_num)
  refine ⟨Real.pi * G, by positivity, fun z hz hz' => ?_⟩
  have h : (z/2).re = z.re / 2 := by simp
  have hi : (z/2).im = z.im / 2 := by simp
  have he := hg (z/2) (by rw [h]; constructor <;> linarith)
  have hb : |(z/2).im| ≤ |z.im| := by rw [hi, abs_div]; norm_num
  rw [Complex.Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le,
    mul_assoc]
  apply mul_le_mul _ _ (norm_nonneg _) Real.pi_pos.le
  · apply Real.rpow_le_self_of_one_le (by linarith [Real.pi_gt_three])
    simp
    linarith
  · exact he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb Real.pi_pos.le)) hG.le)

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]

lemma differentiable_arch_inv :
    Differentiable ℂ (fun z => (zetaGammaFactor K z)⁻¹) := by
  rw [zetaGammaFactor_eq]
  simp only [mul_inv, ← inv_pow]
  refine Differentiable.mul ?_ (Complex.differentiable_Gammaℝ_inv.pow _)
  have hd := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hd)).inv
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hd))

lemma arch_control : ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
    ‖(zetaGammaFactor K z)⁻¹‖ ≤ C * Real.exp (B * |z.im|) := by
  let n := Module.finrank ℚ K
  have hd := absDiscr_pos K
  have hd1 : 1 ≤ absDiscr K := by
    unfold absDiscr
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  obtain ⟨G,hG,hg⟩ := gammaR_control
  refine ⟨absDiscr K * G^n, n * Real.pi, by positivity, by positivity,
    fun z hz hz' => ?_⟩
  rw [zetaGammaFactor_eq]
  simp only [mul_inv, ← inv_pow, norm_mul, norm_pow]
  rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hd, ← Real.rpow_neg hd.le,
    mul_assoc (n : ℝ), Real.exp_nat_mul, mul_assoc, ← mul_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hg z hz hz') n)
    (by positivity) hd.le
  apply Real.rpow_le_self_of_one_le hd1
  simp
  linarith

lemma arch_step {z : ℂ} (hz : z ≠ 0) : zetaGammaFactor K (z+2) =
    zetaGammaFactor K z * ((absDiscr K : ℂ) * (z / 2 / Real.pi) ^ Module.finrank ℚ K) := by
  have hd := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  rw [zetaGammaFactor_eq]
  simp only [show (z + 2) / 2 = z / 2 + 1 by ring,
    Complex.cpow_add _ _ hd, Complex.cpow_one, Complex.Gammaℝ_add_two hz]
  rw [show Complex.Gammaℝ z * z / 2 / Real.pi = Complex.Gammaℝ z * (z / 2 / Real.pi) by ring]
  rw [mul_pow]
  ring

lemma arch_step_inv {z : ℂ} (hz : z.re = -1/2) :
    (zetaGammaFactor K z)⁻¹ = (zetaGammaFactor K (z+2))⁻¹ *
      ((absDiscr K : ℂ) * (z / 2 / Real.pi) ^ Module.finrank ℚ K) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have hu := zetaGammaFactor_ne_zero K (s := z+2) (by simp; linarith)
  rw [arch_step K hz0] at hu ⊢
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hu), mul_one]

end Bach.FiniteOrder
end
end

-- RankBridge.Boundary
section
noncomputable section
open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped ComplexConjugate NumberField Classical
namespace Bach.FiniteOrder
variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
variable {χ : RayClassCharacter K ⊤} {Λ : ℂ → ℂ}

def bare (Λ : ℂ → ℂ) (z : ℂ) := Λ z * (zetaGammaFactor K z)⁻¹

lemma bare_exp (hg : ThetaGrowth Λ) : ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
    ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖bare K Λ z‖ ≤ C * (‖z‖ + 1)^2 * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨D, B, hD, hB, hd⟩ := arch_control K
  refine ⟨C*D, B, mul_pos hC hD, hB, fun z hz hz' => ?_⟩
  rw [bare, norm_mul]
  exact (mul_le_mul (hc z hz hz') (hd z hz hz') (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

lemma bare_right (hχ : ERH.IsEvenRayChar χ) (hΛ : IsCompletedL K χ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖bare K Λ z‖ ≤ C * (‖z‖+1)^2 := by
  let a (I : Ideal (𝓞 K)) := (I.absNorm : ℝ) ^ (-(3/2) : ℝ)
  have ht : Summable a := New.summable_absNorm_rpow (by norm_num)
  have ht0 : 0 ≤ ∑' I, a I := tsum_nonneg fun I => by dsimp only [a]; positivity
  refine ⟨(∑' I, a I) + 1, by positivity, fun z hz => ?_⟩
  have hs : 1 < z.re := by linarith
  have hser : ‖∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-z)‖ ≤ (∑' I, a I) + 1 := by
    refine (tsum_of_norm_bounded ht.hasSum ?_).trans (by linarith)
    intro I
    by_cases hb : I = ⊥
    · rw [hb, char_bot, zero_mul, norm_zero]
      dsimp only [a]
      positivity
    have hI := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb)
    rw [norm_mul, evenChar_norm_eq_one χ hχ hb, one_mul,
      Complex.norm_natCast_cpow_of_pos hI, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hI) (neg_le_neg hz)
  have hp : ‖if χ.IsPrincipal then z * (z - 1) else 1‖ ≤ (‖z‖ + 1)^2 := by
    split
    · rw [norm_mul, sq]
      exact mul_le_mul (by linarith) (by simpa using norm_sub_le z 1)
        (norm_nonneg _) (by positivity)
    · rw [norm_one]
      exact one_le_pow₀ (by simp)
  rw [bare, hΛ.eq_series z hs]
  have hγ := zetaGammaFactor_ne_zero K (zero_lt_one.trans hs)
  rw [mul_right_comm _ _ ((zetaGammaFactor K z)⁻¹), mul_inv_cancel_right₀ hγ,
      norm_mul, mul_comm _ ((‖z‖+1)^2)]
  exact mul_le_mul hp hser (norm_nonneg _) (by positivity)

lemma bare_left (hΛ : IsCompletedL K χ Λ) {z : ℂ} (hz : z.re = -1/2) :
    ‖bare K Λ z‖ ≤ ‖bare K Λ (z+2)‖ * (absDiscr K * ‖z+2‖^Module.finrank ℚ K) := by
  obtain ⟨u, hu, hf⟩ := hΛ.functional_equation
  have he : 1 - conj z = z+2 := by
    apply Complex.ext <;> simp <;> linarith
  have hs := congrArg norm (hf z)
  rw [he, RCLike.norm_conj, norm_mul, hu, one_mul] at hs
  have hz1 : ‖z / 2 / Real.pi‖ ≤ ‖z+2‖ := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_iff₀ Real.pi_pos, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have h1 : ‖z‖ ≤ ‖z + 2‖ + 2 := by simpa using norm_sub_le (z + 2) (2 : ℂ)
    nlinarith [Real.pi_gt_three, shift_large hz.ge]
  rw [bare, bare, arch_step_inv K hz, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (absDiscr_pos K).le, norm_pow, hs, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz1 _) (absDiscr_pos K).le

lemma bare_bounds (hχ : ERH.IsEvenRayChar χ) (hΛ : IsCompletedL K χ Λ) (hg : ThetaGrowth Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1/2 ≤ z.re →
      ‖bare K Λ z‖ ≤ C * ‖z+2‖^(Module.finrank ℚ K+2) := by
  obtain ⟨C,hC,hc⟩ := bare_right K hχ hΛ
  have hd := absDiscr_pos K
  let n := Module.finrank ℚ K
  let M := max (C*4*absDiscr K) (C*16)
  have hright (z : ℂ) (hz : 3/2 ≤ z.re) : ‖bare K Λ z‖ ≤ M * ‖z+2‖^(n+2) := by
    refine (hc z hz).trans ?_
    refine (mul_le_mul_of_nonneg_left (shift_square (by linarith : -1/2 ≤ z.re) n) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨M, lt_of_lt_of_le (by positivity : 0 < C*16) (le_max_right _ _), fun z hz => ?_⟩
  rcases le_total (3/2) z.re with h | h
  · exact hright z h
  have hdiff : Differentiable ℂ (bare K Λ) := hΛ.differentiable.mul (differentiable_arch_inv K)
  refine strip_power_bound _ hdiff n (bare_exp K hg) ?_ (fun w hw => hright w hw.ge) hz h
  intro w hw
  have hh : 3/2 ≤ (w+2).re := by simp; linarith
  have hs : (‖w+2‖ + 1)^2 ≤ 4 * ‖w+2‖^2 := by nlinarith [shift_large hw.ge]
  calc
    _ ≤ _ := bare_left K hΛ hw
    _ ≤ C * (4 * ‖w+2‖^2) * (absDiscr K * ‖w+2‖^n) :=
      mul_le_mul_of_nonneg_right ((hc _ hh).trans (mul_le_mul_of_nonneg_left hs hC.le))
        (by positivity)
    _ = (C*4*absDiscr K) * ‖w+2‖^(n+2) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Bach.FiniteOrder
end
end

-- RankBridge.Growth
section
noncomputable section
open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField Classical
namespace Bach.FiniteOrder
variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
variable {χ : RayClassCharacter K ⊤} {Λ L : ℂ → ℂ}

lemma bare_eq (hΛ : IsCompletedL K χ Λ) (hL : New.IsEntireRayHeckeL K χ L) :
    bare K Λ = fun z => (if χ.IsPrincipal then z else 1) * L z := by
  have hdiff : Differentiable ℂ (bare K Λ) := hΛ.differentiable.mul (differentiable_arch_inv K)
  have he : Differentiable ℂ (fun z => (if χ.IsPrincipal then z else 1) * L z) := by
    apply Differentiable.mul _ hL.1
    split_ifs
    · exact differentiable_id
    · exact differentiable_const _
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr he)
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  filter_upwards [hopen.mem_nhds h2] with z hz
  have hγ := zetaGammaFactor_ne_zero K (zero_lt_one.trans hz)
  rw [bare, hΛ.eq_series z hz, hL.2 z hz,
    mul_right_comm _ _ ((zetaGammaFactor K z)⁻¹), mul_inv_cancel_right₀ hγ]
  split_ifs <;> ring

theorem ray_vertical_bound (hχ : ERH.IsEvenRayChar χ) (hL : New.IsEntireRayHeckeL K χ L) :
    ∃ A : ℕ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → ‖L z‖ ≤ (4 + |z.im|)^A := by
  obtain ⟨Λ,hΛ,hg⟩ := thetaPackageGrowthA K χ hχ
  obtain ⟨C,hC,hc⟩ := bare_bounds K hχ hΛ hg
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hL.1.continuous.norm.continuousOn
  let n := Module.finrank ℚ K + 2
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (max D (C * 2^n)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨b+n, fun z hz hz' => ?_⟩
  have h1 : (1 : ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
  have h2 : max D (C * 2^n) ≤ (4 + |z.im|)^b :=
    hb.le.trans (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (abs_nonneg _)) _)
  rw [pow_add]
  rcases le_total ‖z‖ 1 with h | h
  · have hm : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using h
    have hd : ‖L z‖ ≤ D := hD ⟨z,hm,rfl⟩
    exact (hd.trans ((le_max_left _ _).trans h2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  · have hle : ‖L z‖ ≤ ‖bare K Λ z‖ := by
      rw [bare_eq K hΛ hL]
      split_ifs
      · rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) h
      · simp
    have hnorm : ‖z+2‖ ≤ 2 * (4+|z.im|) := by
      refine (norm_add_le z 2).trans ?_
      have ht := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hz] at ht
      norm_num
      linarith [abs_nonneg z.im]
    refine (hle.trans (hc z (by linarith))).trans ?_
    calc
      _ ≤ C * (2 * (4 + |z.im|))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm n) hC.le
      _ = C * 2^n * (4 + |z.im|)^n := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h2) (by positivity)
end Bach.FiniteOrder
end
end

-- RankBridge.Borel
section
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter ArithmeticFunction
  Moebius vonMangoldt LSeries
open scoped Classical NumberField

namespace New
lemma exists_primitive_on_ball {h : ℂ → ℂ} {c : ℂ} {R₁ R' : ℝ} (hR₁ : 0 < R₁) (hR₁R' : R₁ < R')
    (hh_diff : DifferentiableOn ℂ h (ball c R')) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ ∀ z ∈ ball c R₁, HasDerivAt L (h z) z := by
  let R₁' : NNReal := ⟨R₁, hR₁.le⟩
  have hR₁'_pos : 0 < R₁' := hR₁
  have hh_cl : DiffContOnCl ℂ h (ball c (R₁' : ℝ)) :=
    (hh_diff.mono (closedBall_subset_ball hR₁R')).diffContOnCl_ball subset_rfl
  have hps : HasFPowerSeriesOnBall h (cauchyPowerSeries h c R₁') c R₁' :=
    hh_cl.hasFPowerSeriesOnBall hR₁'_pos
  let a (n : ℕ) : ℂ := cauchyPowerSeries h c R₁' n (fun _ ↦ 1)
  have h_sum (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < R₁) : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := by
    let r' : NNReal := ⟨r, hr_pos.le⟩
    have h_r_lt : (r' : ENNReal) < (cauchyPowerSeries h c R₁').radius :=
      (ENNReal.coe_lt_coe.2 (show r' < R₁' from hr_lt)).trans_le hps.r_le
    refine ((cauchyPowerSeries h c R₁').summable_norm_mul_pow h_r_lt).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have h1 : ‖a n‖ ≤ ‖cauchyPowerSeries h c R₁' n‖ := by
      have h_op := (cauchyPowerSeries h c R₁' n).le_opNorm (fun _ ↦ (1 : ℂ))
      simpa only [norm_one, Finset.prod_const_one, mul_one] using h_op
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le n)
  let f (n : ℕ) (z : ℂ) : ℂ := a n / (n + 1 : ℂ) * (z - c) ^ (n + 1)
  let f' (n : ℕ) (z : ℂ) : ℂ := a n * (z - c) ^ n
  refine ⟨fun z ↦ ∑' n : ℕ, f n z, by simp [f], fun z₀ hz₀ ↦ ?_⟩
  set r : ℝ := (‖z₀ - c‖ + R₁) / 2
  have hz₀_lt : ‖z₀ - c‖ < R₁ := mem_ball_iff_norm.1 hz₀
  have hr_gt : ‖z₀ - c‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < R₁ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (norm_nonneg _).trans_lt hr_gt
  have h_sum_r : Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := h_sum r hr_pos hr_lt
  have h_deriv_term (n : ℕ) (y : ℂ) : HasDerivAt (f n) (f' n y) y := by
    have h_pow : HasDerivAt (fun z : ℂ ↦ (z - c) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (y - c) ^ n) y := by
      simpa only [Nat.add_sub_cancel, mul_one] using ((hasDerivAt_id' y).sub_const c).fun_pow (n + 1)
    refine (h_pow.const_mul (a n / (n + 1 : ℂ))).congr_deriv ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp only [f']
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ hn]
  have h_tsum : HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, f n z) (∑' n : ℕ, f' n z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected h_sum_r isOpen_ball (convex_ball c r).isPreconnected
      (fun n y _ ↦ h_deriv_term n y)
      (fun n y hy ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 hy).le n) (norm_nonneg _))
      (mem_ball_self hr_pos) (by simp [f]) (mem_ball_iff_norm.2 hr_gt)
  have h_eq_h : ∑' n : ℕ, f' n z₀ = h z₀ := by
    have h_mem_emetric : z₀ - c ∈ Metric.eball 0 (R₁' : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₁).2 hz₀_lt
    have h_s := hps.hasSum h_mem_emetric
    rw [add_sub_cancel] at h_s
    have h_term_eq (n : ℕ) : cauchyPowerSeries h c R₁' n (fun _ ↦ z₀ - c) = f' n z₀ := by
      have : (fun _ : Fin n ↦ z₀ - c) = fun _ : Fin n ↦ (z₀ - c) • (1 : ℂ) := by ext; simp
      rw [this, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    simp_rw [h_term_eq] at h_s
    exact h_s.tsum_eq
  rwa [h_eq_h] at h_tsum

lemma exists_holomorphic_log_on_ball {g : ℂ → ℂ} {c : ℂ} {R₁ R' : ℝ}
    (hR₁ : 0 < R₁) (hR₁R' : R₁ < R')
    (hg_diff : DifferentiableOn ℂ g (ball c R')) (hg_ne : ∀ z ∈ ball c R', g z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧
      (∀ z ∈ ball c R₁, HasDerivAt L (logDeriv g z) z) ∧
      ∀ z ∈ ball c R₁, g z = g c * Complex.exp (L z) := by
  have hh_diff : DifferentiableOn ℂ (logDeriv g) (ball c R') := by
    have hg_an : AnalyticOnNhd ℂ g (ball c R') := hg_diff.analyticOnNhd isOpen_ball
    exact fun z hz ↦ ((hg_an z hz).deriv.div (hg_an z hz) (hg_ne z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨L, hL_zero, hL_deriv⟩ := exists_primitive_on_ball hR₁ hR₁R' hh_diff
  refine ⟨L, hL_zero, hL_deriv, fun z hz ↦ ?_⟩
  let G (w : ℂ) : ℂ := Complex.exp (-L w) * g w
  have hG_deriv (w : ℂ) (hw : w ∈ ball c R₁) : HasDerivAt G 0 w := by
    have hw' : w ∈ ball c R' := Metric.ball_subset_ball hR₁R'.le hw
    have h_exp : HasDerivAt (fun u ↦ Complex.exp (-L u))
        (Complex.exp (-L w) * (-logDeriv g w)) w := (hL_deriv w hw).neg.cexp
    have h_g : HasDerivAt g (deriv g w) w :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
    have h_mul := h_exp.fun_mul h_g
    have h_zero : Complex.exp (-L w) * -logDeriv g w * g w + Complex.exp (-L w) * deriv g w = 0 := by
      rw [logDeriv_apply]
      have hg_w : g w ≠ 0 := hg_ne w hw'
      field_simp [hg_w]
      ring
    rwa [h_zero] at h_mul
  have hG_eq : G z = G c :=
    (convex_ball c R₁).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hG_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hG_deriv w hw).hasFDerivAt.fderiv]
        simp)
      hz (mem_ball_self hR₁)
  have hGc : G c = g c := by simp [G, hL_zero]
  rw [hGc] at hG_eq
  calc g z = Complex.exp (L z) * G z := by
        simp only [G, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = g c * Complex.exp (L z) := by rw [hG_eq, mul_comm]

set_option maxHeartbeats 1700000 in
theorem borel_caratheodory_norm_logDeriv_le {g : ℂ → ℂ} {c : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hM : 1 < M)
    (hg_diff : DifferentiableOn ℂ g (ball c R')) (hg_ne : ∀ w ∈ ball c R', g w ≠ 0)
    (hg_bound : ∀ w ∈ closedBall c R, ‖g w / g c‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball c R) :
    ‖logDeriv g z‖ ≤ 2 * Real.log M * R / (R - ‖z - c‖) ^ 2 := by
  set R₁ : ℝ := (R + R') / 2 with hR₁_def
  have hRR₁ : R < R₁ := by rw [hR₁_def]; linarith
  have hR₁R' : R₁ < R' := by rw [hR₁_def]; linarith
  obtain ⟨L, hLc, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_on_ball (hR.trans hRR₁) hR₁R' hg_diff hg_ne
  set A : ℝ := Real.log M
  have hA_pos : 0 < A := Real.log_pos hM
  have h_sub : closedBall c R ⊆ ball c R₁ := closedBall_subset_ball hRR₁
  have hL_re (w : ℂ) (hw : w ∈ closedBall c R) : (L w).re ≤ A := by
    have hw' : w ∈ ball c R₁ := h_sub hw
    have hgc : g c ≠ 0 := hg_ne c (mem_ball_self (hR.trans hRR'))
    have h_norm : rexp (L w).re = ‖g w / g c‖ := by
      rw [hL_exp w hw', mul_div_cancel_left₀ _ hgc, Complex.norm_exp]
    exact (Real.exp_le_exp.1 (h_norm.trans_le ((hg_bound w hw).trans_eq (Real.exp_log (by linarith)).symm)))
  have h_denom_ne (w : ℂ) (hw : w ∈ closedBall c R) : (2 * A : ℂ) - L w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at this
    linarith [hL_re w hw]
  let ψ (w : ℂ) : ℂ := L w / (2 * A - L w)
  have hψ_le_one (w : ℂ) (hw : w ∈ closedBall c R) : ‖ψ w‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (h_denom_ne w hw)),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      mul_zero, sub_zero]
    nlinarith only [hL_re w hw, hA_pos]
  have hψ_diff : DifferentiableOn ℂ ψ (closedBall c R) := fun w hw ↦
    ((hL_deriv w (h_sub hw)).differentiableAt.div
      ((differentiableAt_const _).sub (hL_deriv w (h_sub hw)).differentiableAt)
      (h_denom_ne w hw)).differentiableWithinAt
  have hψ_c : ψ c = 0 := by simp [ψ, hLc]
  have h_schwarz (w : ℂ) (hw : w ∈ closedBall c R) : ‖ψ w‖ ≤ ‖w - c‖ / R := by
    by_cases hwc : w = c
    · simp [hwc, hψ_c]
    have h_dslope_diff : DiffContOnCl ℂ (dslope ψ c) (ball c R) := by
      have h_dslope_on : DifferentiableOn ℂ (dslope ψ c) (ball c R) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).2
          (hψ_diff.mono ball_subset_closedBall)
      have h_cont_cl : ContinuousOn (dslope ψ c) (closedBall c R) := by
        intro u hu
        by_cases huc : u = c
        · subst huc
          exact (h_dslope_on.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt.continuousWithinAt
        · have h_eq : dslope ψ c =ᶠ[𝓝[closedBall c R] u] fun v ↦ (v - c)⁻¹ * (ψ v - ψ c) := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds huc)] with v hv
            rw [dslope_of_ne _ hv, slope_def_module, smul_eq_mul]
          refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h_eq
            (by rw [dslope_of_ne _ huc, slope_def_module, smul_eq_mul])
          exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.2 huc)).mul
            ((hψ_diff.continuousOn u hu).sub continuousWithinAt_const)
      refine ⟨h_dslope_on, ?_⟩
      rwa [closure_ball c hR.ne']
    have h_sphere : ∀ u ∈ sphere c R, ‖dslope ψ c u‖ ≤ 1 / R := by
      intro u hu
      have hu_norm : ‖u - c‖ = R := mem_sphere_iff_norm.1 hu
      have hu_ne : u ≠ c := sub_ne_zero.1 (by rw [← norm_ne_zero_iff, hu_norm]; exact hR.ne')
      rw [dslope_of_ne _ hu_ne, slope_def_field, hψ_c, sub_zero, norm_div, hu_norm]
      exact div_le_div_of_nonneg_right (hψ_le_one u (sphere_subset_closedBall hu)) hR.le
    have h_max : ‖dslope ψ c w‖ ≤ 1 / R := by
      by_cases hw_ball : w ∈ ball c R
      · exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_dslope_diff
          (fun u hu ↦ h_sphere u (by rwa [frontier_ball c hR.ne'] at hu))
          (subset_closure hw_ball)
      · have hw_sph : w ∈ sphere c R := by
          rw [mem_sphere_iff_norm]
          exact le_antisymm (mem_closedBall_iff_norm.1 hw)
            (not_lt.1 (by rwa [mem_ball_iff_norm] at hw_ball))
        exact h_sphere w hw_sph
    rw [dslope_of_ne _ hwc, slope_def_field, hψ_c, sub_zero, norm_div] at h_max
    have hwc_pos : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
    rw [div_le_iff₀ hwc_pos] at h_max
    exact h_max.trans_eq (by ring)
  set r : ℝ := ‖z - c‖
  have hr_lt : r < R := mem_ball_iff_norm.1 hz
  have hRr_pos : 0 < R - r := sub_pos.2 hr_lt
  
  have h_mobius (v ζ : ℂ) (hv : ‖v‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
      (1 : ℂ) + starRingEnd ℂ v * ζ ≠ 0 ∧
      ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ ≤ 1 ∧
      (‖ζ‖ < 1 → ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ < 1) := by
    have h_prod : ‖starRingEnd ℂ v * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt hv
    have h_den : (1 : ℂ) + starRingEnd ℂ v * ζ ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = ‖starRingEnd ℂ v * ζ‖ := by
        simpa [eq_neg_of_add_eq_zero_left h0] using (norm_one (α := ℂ)).symm
      linarith
    have h_diff_sq : ‖(1 : ℂ) + starRingEnd ℂ v * ζ‖ ^ 2 - ‖ζ + v‖ ^ 2 =
        (1 - ‖v‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im,
        conj_re, conj_im]
      ring
    have hv_sq : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hζ_sq : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have h_le : ‖(ζ + v) / (1 + starRingEnd ℂ v * ζ)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 h_den),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      nlinarith [h_diff_sq, hv_sq, hζ_sq]
    refine ⟨h_den, h_le, fun hζ_lt ↦ ?_⟩
    rw [norm_div, div_lt_one (norm_pos_iff.2 h_den),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hζ_sq_pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    nlinarith [h_diff_sq, hv_sq, hζ_sq_pos]
  let u : ℂ := (z - c) / (R : ℂ)
  have hu_norm : ‖u‖ = r / R := by
    simp [u, Complex.norm_real, Real.norm_of_nonneg hR.le, r]
  have hu_lt : ‖u‖ < 1 := by rw [hu_norm]; exact (div_lt_one hR).2 hr_lt
  let a : ℂ := ψ z
  have ha_le : ‖a‖ ≤ r / R := h_schwarz z (ball_subset_closedBall hz)
  have ha_lt : ‖a‖ < 1 := ha_le.trans_lt ((div_lt_one hR).2 hr_lt)
  let m_u (ζ : ℂ) : ℂ := (ζ + u) / (1 + starRingEnd ℂ u * ζ)
  let m_a (w : ℂ) : ℂ := (w + -a) / (1 + starRingEnd ℂ (-a) * w)
  let F (ζ : ℂ) : ℂ := m_a (ψ (c + (R : ℂ) * m_u ζ))
  have hm_u_mem_closed (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
      c + (R : ℂ) * m_u ζ ∈ closedBall c R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa using mem_closedBall_iff_norm.1 hζ
    exact (mul_le_mul_of_nonneg_left (h_mobius u ζ hu_lt hζ1).2.1 hR.le).trans_eq (mul_one R)
  have hm_u_mem_ball (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      c + (R : ℂ) * m_u ζ ∈ ball c R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hζ1 : ‖ζ‖ < 1 := by simpa using mem_ball_iff_norm.1 hζ
    exact (mul_lt_mul_of_pos_left ((h_mobius u ζ hu_lt hζ1.le).2.2 hζ1) hR).trans_eq (mul_one R)
  have hF_norm (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) : ‖F ζ‖ ≤ 1 :=
    (h_mobius (-a) (ψ (c + (R : ℂ) * m_u ζ)) (by simpa using ha_lt)
      (hψ_le_one _ (hm_u_mem_closed ζ hζ))).2.1
  have hm_u_diff : DifferentiableOn ℂ m_u (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    ((differentiableAt_id.add (differentiableAt_const u)).div
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id))
      (h_mobius u ζ hu_lt (by simpa using mem_closedBall_iff_norm.1 hζ)).1).differentiableWithinAt
  have hm_a_diff : DifferentiableOn ℂ m_a (closedBall (0 : ℂ) 1) := fun w hw ↦
    ((differentiableAt_id.add (differentiableAt_const (-a))).div
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id))
      (h_mobius (-a) w (by simpa using ha_lt)
        (by simpa using mem_closedBall_iff_norm.1 hw)).1).differentiableWithinAt
  have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    have h1 : ContinuousOn (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ) (closedBall 0 1) :=
      continuousOn_const.add (continuousOn_const.mul hm_u_diff.continuousOn)
    have h2 : ContinuousOn (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ)) (closedBall 0 1) :=
      hψ_diff.continuousOn.comp h1 hm_u_mem_closed
    have h3 : ContinuousOn F (closedBall 0 1) :=
      hm_a_diff.continuousOn.comp h2 fun ζ hζ ↦ by
        simpa [mem_closedBall_iff_norm] using hψ_le_one _ (hm_u_mem_closed ζ hζ)
    have h_on : DifferentiableOn ℂ F (ball 0 1) := by
      have h_lin : DifferentiableOn ℂ (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ) (ball 0 1) :=
        (differentiableOn_const c).add ((differentiableOn_const _).mul
          (hm_u_diff.mono ball_subset_closedBall))
      have h_mid : DifferentiableOn ℂ (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ)) (ball 0 1) :=
        (hψ_diff.mono ball_subset_closedBall).comp h_lin hm_u_mem_ball
      exact hm_a_diff.comp h_mid fun ζ hζ ↦ by
        simpa [mem_closedBall_iff_norm] using
          hψ_le_one _ (ball_subset_closedBall (hm_u_mem_ball ζ hζ))
    exact ⟨h_on, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have hF_deriv_le : ‖deriv F 0‖ ≤ 1 := by
    simpa only [div_one] using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hF_diff
      fun ζ hζ ↦ hF_norm ζ (sphere_subset_closedBall hζ)
  have hm_u0 : c + (R : ℂ) * m_u 0 = z := by
    simp [m_u, u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  have h_dm_u : HasDerivAt m_u ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ + u) 1 0 := by simpa using (hasDerivAt_id (0 : ℂ)).add_const u
    have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 : ℂ) + starRingEnd ℂ u * ζ) (starRingEnd ℂ u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ u)).const_add 1
    have h3 := h1.div h2 (by simp)
    refine h3.congr_deriv ?_
    have hcu : u * starRingEnd ℂ u = (‖u‖ ^ 2 : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [hcu]
  have h_dm_a : HasDerivAt m_a (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹) a := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w + -a) 1 a := by simpa using (hasDerivAt_id a).add_const (-a)
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + starRingEnd ℂ (-a) * w) (starRingEnd ℂ (-a)) a := by
      simpa using ((hasDerivAt_id a).const_mul (starRingEnd ℂ (-a))).const_add 1
    have hca : (1 : ℂ) + starRingEnd ℂ (-a) * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow]
      ring
    have hca_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by nlinarith [norm_nonneg a])
    have h3 := h1.div h2 (by rw [hca]; exact hca_ne)
    refine h3.congr_deriv ?_
    rw [hca]
    field_simp [hca_ne]
    ring
  have hψ_at_z : HasDerivAt ψ (deriv ψ z) z :=
    ((hψ_diff.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h_dF : HasDerivAt F
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ * (deriv ψ z * ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)))) 0 := by
    have h_inner : HasDerivAt (fun ζ : ℂ ↦ c + (R : ℂ) * m_u ζ)
        ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)) 0 := (h_dm_u.const_mul (R : ℂ)).const_add c
    have hψ_at_z' : HasDerivAt ψ (deriv ψ z) (c + (R : ℂ) * m_u 0) := by rwa [hm_u0]
    have h_mid : HasDerivAt (fun ζ : ℂ ↦ ψ (c + (R : ℂ) * m_u ζ))
        (deriv ψ z * ((R : ℂ) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ))) 0 := by
      simpa only [Function.comp_def] using hψ_at_z'.comp (0 : ℂ) h_inner
    have h_dm_a' : HasDerivAt m_a (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹) (ψ (c + (R : ℂ) * m_u 0)) := by
      simpa only [hm_u0, a] using h_dm_a
    simpa only [F, Function.comp_def] using h_dm_a'.comp (0 : ℂ) h_mid
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1u_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h_dψ_le : ‖deriv ψ z‖ ≤ (1 - ‖a‖ ^ 2) / (R * (1 - ‖u‖ ^ 2)) := by
    rw [h_dF.deriv, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h1a_pos.le, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg h1u_pos.le] at hF_deriv_le
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hF_deriv_le h1a_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1a_pos.ne', one_mul, mul_one] at this
    linarith
  
  have h_one_add_ne (w : ℂ) (hw : w ∈ ball c R) : (1 : ℂ) + ψ w ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = ‖ψ w‖ := by
      simpa [eq_neg_of_add_eq_zero_left h0] using (norm_one (α := ℂ)).symm
    have h2 : ‖ψ w‖ < 1 := (h_schwarz w (ball_subset_closedBall hw)).trans_lt
      ((div_lt_one hR).2 (mem_ball_iff_norm.1 hw))
    linarith
  have hL_eq_on : L =ᶠ[𝓝 z] fun w ↦ 2 * (A : ℂ) * ψ w / (1 + ψ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h1 := h_one_add_ne w hw
    have hd := h_denom_ne w (ball_subset_closedBall hw)
    rw [eq_div_iff h1]
    dsimp only [ψ]
    field_simp [hd]
    ring
  have h_dL : HasDerivAt L (2 * (A : ℂ) * deriv ψ z / (1 + a) ^ 2) z := by
    have h_num : HasDerivAt (fun w ↦ 2 * (A : ℂ) * ψ w) (2 * (A : ℂ) * deriv ψ z) z :=
      hψ_at_z.const_mul (2 * (A : ℂ))
    have h_den : HasDerivAt (fun w ↦ (1 : ℂ) + ψ w) (deriv ψ z) z := hψ_at_z.const_add 1
    have h_q := h_num.div h_den (h_one_add_ne z hz)
    refine (h_q.congr_of_eventuallyEq hL_eq_on).congr_deriv ?_
    have h1a : (1 : ℂ) + ψ z ≠ 0 := h_one_add_ne z hz
    dsimp only [a]
    field_simp [h1a]
    ring
  have h_logDeriv_eq : logDeriv g z = 2 * (A : ℂ) * deriv ψ z / (1 + a) ^ 2 := by
    rw [← (hL_deriv z (h_sub (ball_subset_closedBall hz))).deriv, h_dL.deriv]
  have h1a_sub_pos : 0 < 1 - ‖a‖ := sub_pos.2 ha_lt
  have h_norm_one_add : 1 - ‖a‖ ≤ ‖(1 : ℂ) + a‖ := by
    have h1 : 1 - ‖a‖ ≤ ‖(1 : ℂ) - (-a)‖ := by simpa using norm_sub_norm_le (1 : ℂ) (-a)
    rwa [sub_neg_eq_add] at h1
  have h_ratio_a : (1 + ‖a‖) / (1 - ‖a‖) ≤ (R + r) / (R - r) := by
    rw [div_le_div_iff₀ h1a_sub_pos hRr_pos]
    have har : ‖a‖ * R ≤ r := (le_div_iff₀ hR).1 ha_le
    nlinarith
  have h_u_denom : R * (1 - ‖u‖ ^ 2) = (R - r) * (R + r) / R := by
    rw [hu_norm]
    field_simp [hR.ne']
    ring
  calc ‖logDeriv g z‖
      = 2 * A * ‖deriv ψ z‖ / ‖(1 : ℂ) + a‖ ^ 2 := by
        rw [h_logDeriv_eq, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
    _ ≤ 2 * A * ((1 - ‖a‖ ^ 2) / (R * (1 - ‖u‖ ^ 2))) / (1 - ‖a‖) ^ 2 := by
        gcongr
    _ = 2 * A * R / ((R - r) * (R + r)) * ((1 + ‖a‖) / (1 - ‖a‖)) := by
        rw [h_u_denom]
        have hRpr : R + r ≠ 0 := by linarith [norm_nonneg (z - c)]
        field_simp [hR.ne', hRr_pos.ne', hRpr, h1a_sub_pos.ne']
        ring
    _ ≤ 2 * A * R / ((R - r) * (R + r)) * ((R + r) / (R - r)) := by
        have hRpr_pos : 0 < R + r := by linarith [norm_nonneg (z - c)]
        gcongr
    _ = 2 * A * R / (R - r) ^ 2 := by
        have hRpr : R + r ≠ 0 := by linarith [norm_nonneg (z - c)]
        field_simp [hRr_pos.ne', hRpr]

end New
end
end

-- RankBridge.Deriv
section
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter ArithmeticFunction
  vonMangoldt LSeries NumberField
open scoped Classical ComplexConjugate

namespace New

lemma IsEntireRayHeckeL.eq_exp_neg_tsum_log
    {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} {L : ℂ → ℂ}
    (hL : IsEntireRayHeckeL k χ L) (hχ : ∀ I, ‖χ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  let a : Ideal (𝓞 k) →*₀ ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_zero' := (χ.eq_zero_iff' ⊥).2 (Or.inl rfl)
      map_mul' := χ.map_mul' }
  rw [hL.2 s hs]
  exact congrArg _ (ideal_series_exp (a := a) hχ hs)

lemma norm_entireRayHeckeL_ge_of_one_lt_re {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {σ : ℝ} (hσ : 1 < σ) {c : ℂ} (hc : σ ≤ c.re) :
    min (σ - 1) 1 * rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-σ)) ≤ ‖L c‖ := by
  rw [hL.eq_exp_neg_tsum_log hχ (hσ.trans_le hc), norm_mul, Complex.norm_exp]
  have h_pref : min (σ - 1) 1 ≤ ‖if χ.IsPrincipal then c - 1 else 1‖ := by
    split_ifs
    · exact (min_le_left _ _).trans <|
        (by simp; linarith : σ - 1 ≤ (c - 1).re).trans (re_le_norm _)
    · simp
  have h_sum_q : Summable fun v : FinPlace k ↦ (v.q : ℝ) ^ (-σ) :=
    (summable_absNorm_rpow (K := k) hσ).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have h_w (v : FinPlace k) :
      ‖-(χ v.asIdeal * (v.q : ℂ) ^ (-c))‖ ≤ (v.q : ℝ) ^ (-σ) := by
    have hq_pos : 0 < v.q := zero_lt_one.trans v.one_lt_q
    rw [norm_neg, norm_mul, Complex.norm_natCast_cpow_of_pos hq_pos, neg_re]
    calc ‖χ v.asIdeal‖ * (v.q : ℝ) ^ (-c.re)
        ≤ 1 * (v.q : ℝ) ^ (-σ) :=
          mul_le_mul (hχ v.asIdeal)
            (Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith))
            (by positivity) zero_le_one
      _ = (v.q : ℝ) ^ (-σ) := one_mul _
  have h_half (v : FinPlace k) : ‖-(χ v.asIdeal * (v.q : ℂ) ^ (-c))‖ ≤ 1 / 2 :=
    (h_w v).trans <| (Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le)
      (by linarith : -σ ≤ -1)).trans <| by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (mod_cast v.one_lt_q)
  have h_log_summ : Summable fun v : FinPlace k ↦
      Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c))) :=
    (h_sum_q.mul_left (3 / 2)).of_norm_bounded fun v ↦
      (Complex.norm_log_one_add_half_le_self (h_half v)).trans
        (mul_le_mul_of_nonneg_left (h_w v) (by norm_num))
  have h_re_term (v : FinPlace k) :
      (Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re ≤ (v.q : ℝ) ^ (-σ) := by
    set w : ℂ := -(χ v.asIdeal * (v.q : ℂ) ^ (-c))
    have h1w_pos : 0 < ‖(1 : ℂ) + w‖ := by
      have h1 : 1 - ‖w‖ ≤ ‖(1 : ℂ) - (-w)‖ := by simpa using norm_sub_norm_le (1 : ℂ) (-w)
      rw [sub_neg_eq_add] at h1
      linarith [h_half v]
    rw [Complex.log_re]
    calc Real.log ‖(1 : ℂ) + w‖
        ≤ Real.log (1 + ‖w‖) :=
          Real.log_le_log h1w_pos ((norm_add_le (1 : ℂ) w).trans_eq (by rw [norm_one]))
      _ ≤ ‖w‖ := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖w‖)]
      _ ≤ (v.q : ℝ) ^ (-σ) := h_w v
  have h_re_tsum :
      (∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re ≤
        ∑' v : FinPlace k, (v.q : ℝ) ^ (-σ) := by
    rw [Complex.re_tsum h_log_summ]
    exact (Complex.reCLM.summable h_log_summ).tsum_le_tsum h_re_term h_sum_q
  have h_re_ge : -∑' v : FinPlace k, (v.q : ℝ) ^ (-σ) ≤
      (-∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-c)))).re := by
    rw [neg_re]; linarith
  exact mul_le_mul h_pref (Real.exp_le_exp.2 h_re_ge) (Real.exp_pos _).le (norm_nonneg _)

lemma norm_entireRayHeckeL_ge_of_re_eq_two {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {c : ℂ} (hc : 2 ≤ c.re) :
    rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ)) ≤ ‖L c‖ := by
  simpa [show min ((2 : ℝ) - 1) 1 = 1 by norm_num] using
    norm_entireRayHeckeL_ge_of_one_lt_re hχ hL (σ := 2) (by norm_num) hc

def rayConst {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : ℝ :=
  ∑' n, ‖LSeries.term (vonMangoldtRay k χ) 2 n‖

lemma norm_logDeriv_entireRayHeckeL_le_of_two_le_re {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logDeriv L s‖ ≤ rayConst χ + 1 := by
  have hs_one : 1 < s.re := by linarith
  have h_hasSum := hL.LSeriesHasSum_vonMangoldtRay hχ hs_one

  have htwo := hL.LSeriesHasSum_vonMangoldtRay hχ (s := 2) (by norm_num)
  have h_term (n : ℕ) :
      ‖LSeries.term (vonMangoldtRay k χ) s n‖ ≤ ‖LSeries.term (vonMangoldtRay k χ) 2 n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · exact le_rfl
    · simp only [Complex.re_ofNat]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hs)
  have h_series_le :
      ‖(if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv L s‖ ≤ rayConst χ := by
    rw [← h_hasSum.LSeries_eq, LSeries]
    exact tsum_of_norm_bounded htwo.summable.norm.hasSum h_term
  have h_pole_le : ‖(if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1)‖ ≤ 1 := by
    split_ifs
    · rw [one_div, norm_inv]
      exact inv_le_one_of_one_le₀ ((by rw [sub_re, one_re]; linarith : (1 : ℝ) ≤ (s - 1).re).trans
        (re_le_norm _))
    · simp
  have h_eq : logDeriv L s =
      (if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) -
        ((if χ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv L s) := by ring
  rw [h_eq]
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 650000 in
theorem norm_logDeriv_entireRayHeckeL_le_of_re_ge {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L)
    {σ_zf : ℝ} (hσ_zf : 0 ≤ σ_zf) (hσ_zf_lt : σ_zf < 2)
    (h_nz : ∀ s : ℂ, σ_zf < s.re → L s ≠ 0)
    (h_poly : ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
      ∀ w : ℂ, σ_zf ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A)
    {σ₀ : ℝ} (hσ₀ : σ_zf < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      L s ≠ 0 ∧ ‖logDeriv L s‖ ≤ C * Real.log (2 + |s.im|) := by
  obtain ⟨C₀, A, hC₀, hC₀_bound⟩ := h_poly
  set σ₁ : ℝ := min σ₀ 2
  have hσ₁ : σ_zf < σ₁ := lt_min hσ₀ hσ_zf_lt
  set R' : ℝ := 2 - σ_zf with hR'_def
  set R : ℝ := 2 - (σ₁ + σ_zf) / 2 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith [min_le_right σ₀ 2]
  have hRR' : R < R' := by rw [hR_def, hR'_def]; linarith
  set δ : ℝ := (σ₁ - σ_zf) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_low : ℝ := rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ))
  have hc_low_pos : 0 < c_low := Real.exp_pos _
  set B_ratio : ℝ := max 2 (C₀ * (2 : ℝ) ^ A / c_low)
  have hB_ge : 2 ≤ B_ratio := le_max_left _ _
  set K : ℕ := Nat.ceil (Real.log B_ratio / Real.log 2) + 1
  have h2K : B_ratio ≤ (2 : ℝ) ^ K := by
    have hlogB : Real.log B_ratio ≤ (K : ℝ) * Real.log 2 := by
      have hceil : Real.log B_ratio / Real.log 2 ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ hlog2).1 hceil
    rw [← Real.exp_log (by linarith : (0 : ℝ) < B_ratio), ← Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos, mul_comm]
    exact Real.exp_le_exp.2 hlogB
  set D : ℝ := rayConst χ + 1
  have hD_pos : 0 < D := by dsimp only [D, rayConst]; positivity
  set C : ℝ := max (D / Real.log 2) (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2)
  refine ⟨C, lt_of_lt_of_le (div_pos hD_pos hlog2) (le_max_left _ _), fun s hs ↦ ?_⟩
  have h_ne : L s ≠ 0 := h_nz s (hσ₀.trans_le hs)
  refine ⟨h_ne, ?_⟩
  have h_arg_ge : (2 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
  have h_log_ge : Real.log 2 ≤ Real.log (2 + |s.im|) := Real.log_le_log two_pos h_arg_ge
  by_cases hs2 : 2 ≤ s.re
  · exact (norm_logDeriv_entireRayHeckeL_le_of_two_le_re hχ hL hs2).trans <|
      (div_mul_cancel₀ D hlog2.ne').symm.trans_le <|
      mul_le_mul (le_max_left _ _) h_log_ge hlog2.le (by positivity)
  push Not at hs2
  let c : ℂ := ⟨2, s.im⟩
  have hc_re : c.re = 2 := rfl
  have h_ball_re (w : ℂ) (hw : w ∈ ball c R') : σ_zf < w.re := by
    have h1 := (abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [sub_re, hc_re, hR'_def] at h1
    linarith [(abs_lt.1 h1).1]
  have h_closed_re_hi (w : ℂ) (hw : w ∈ closedBall c R) : w.re ≤ 4 := by
    have h1 := (abs_re_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_re, hc_re] at h1
    have hR_le : R ≤ 2 := by rw [hR_def]; linarith
    linarith [(abs_le.1 h1).2]
  have h_closed_im (w : ℂ) (hw : w ∈ closedBall c R) : 2 + |w.im| ≤ 2 * (2 + |s.im|) := by
    have h1 := (abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_im] at h1
    have hR_le : R ≤ 2 := by rw [hR_def]; linarith
    have hw_im : |w.im| ≤ |s.im| + R := by
      have htri : |w.im| - |s.im| ≤ |w.im - s.im| := abs_sub_abs_le_abs_sub w.im s.im
      linarith
    linarith [abs_nonneg s.im]
  set M : ℝ := (2 + |s.im|) ^ (A + K)
  have hM_gt : 1 < M := one_lt_pow₀ (by linarith : (1 : ℝ) < 2 + |s.im|) (by omega)
  have hg_bound (w : ℂ) (hw : w ∈ closedBall c R) : ‖L w / L c‖ ≤ M := by
    have hw_lo : σ_zf ≤ w.re := (h_ball_re w (closedBall_subset_ball hRR' hw)).le
    have hw_hi : w.re ≤ 4 := h_closed_re_hi w hw
    have h_num : ‖L w‖ ≤ C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A := by
      calc ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A := hC₀_bound w hw_lo hw_hi
        _ ≤ C₀ * (2 * (2 + |s.im|)) ^ A :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (h_closed_im w hw) A) hC₀.le
        _ = C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A := by rw [mul_pow]; ring
    have h_den : c_low ≤ ‖L c‖ := norm_entireRayHeckeL_ge_of_re_eq_two hχ hL hc_re.ge
    rw [norm_div]
    calc ‖L w‖ / ‖L c‖ ≤ (C₀ * (2 : ℝ) ^ A * (2 + |s.im|) ^ A) / c_low :=
          div_le_div₀ (by positivity) h_num hc_low_pos h_den
      _ = (C₀ * (2 : ℝ) ^ A / c_low) * (2 + |s.im|) ^ A := by ring
      _ ≤ B_ratio * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ K * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right h2K (by positivity)
      _ ≤ (2 + |s.im|) ^ K * (2 + |s.im|) ^ A :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h_arg_ge K) (by positivity)
      _ = M := by rw [← pow_add, add_comm K A]
  have hs_dist : ‖s - c‖ = 2 - s.re := by
    rw [show s - c = ((s.re - 2 : ℝ) : ℂ) from Complex.ext (by simp [c]) (by simp [c]),
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
  have hs_σ₁ : σ₁ ≤ s.re := (min_le_left _ _).trans hs
  have hs_mem : s ∈ ball c R := by rw [mem_ball_iff_norm, hs_dist]; linarith
  have h_gap : δ ≤ R - ‖s - c‖ := by rw [hs_dist]; linarith
  have h_bc : ‖logDeriv L s‖ ≤
      (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2) * Real.log (2 + |s.im|) := by
    have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
    calc ‖logDeriv L s‖ ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 :=
          borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt
            hL.1.differentiableOn (fun w hw ↦ h_nz w (h_ball_re w hw)) hg_bound hs_mem
      _ ≤ 2 * Real.log M * R / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos)
            (pow_le_pow_left₀ hδ_pos.le h_gap 2)
      _ = (2 * ((A + K : ℕ) : ℝ) * R / δ ^ 2) * Real.log (2 + |s.im|) := by
          simp only [M, Real.log_pow]; ring
  exact h_bc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog2.trans_le h_log_ge).le)

end New

end
end
