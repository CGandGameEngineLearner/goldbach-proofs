import Conjectures.Goldbach.F8Direct.GmZcGroup07

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletBasics

theorem ne_one_of_isPrimitive_of_two_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hχ
  omega

theorem conj_apply_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    conj (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h1 : ‖χ u‖ = 1 := χ.unit_norm_eq_one u
    have hmul : χ u * conj (χ u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1, one_pow, Complex.ofReal_one]
    have hinv_mul : χ⁻¹ (u : ZMod q) * χ u = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    have hinv : χ⁻¹ (u : ZMod q) = (χ u)⁻¹ := eq_inv_of_mul_eq_one_left hinv_mul
    rw [hinv]
    exact eq_inv_of_mul_eq_one_right hmul
  · rw [χ.map_nonunit ha, χ⁻¹.map_nonunit ha, map_zero]

theorem inv_apply_eq_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = conj (χ a) :=
  (conj_apply_eq_inv χ a).symm

lemma even_inv_iff {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ⁻¹.Even ↔ χ.Even := by
  rw [DirichletCharacter.Even, DirichletCharacter.Even, ← conj_apply_eq_inv]
  constructor
  · intro h
    simpa using congrArg conj h
  · intro h
    rw [h, map_one]

theorem LSeries_conj {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (χ ·) (conj s) = conj (LSeries (χ⁻¹ ·) s) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  unfold LSeries.term
  split_ifs with hn
  · simp
  · rw [map_div₀, ← inv_apply_eq_conj, inv_inv]
    congr 1
    have hcpow : (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have harg : ((n : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hn_pos.le]
        exact Real.pi_ne_zero.symm
      have h0 := Complex.cpow_conj ((n : ℝ) : ℂ) s harg
      rw [Complex.conj_ofReal, Complex.ofReal_natCast] at h0
      exact h0
    exact hcpow

theorem LFunction_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ (conj s) = conj (DirichletCharacter.LFunction χ⁻¹ s) := by
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (by simpa using congrArg Inv.inv h)
  let f : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ z
  let g : ℂ → ℂ := fun z => conj (DirichletCharacter.LFunction χ⁻¹ (conj z))
  have hf : AnalyticOnNhd ℂ f Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hg_diff : Differentiable ℂ g := fun z => by
    have hz : HasDerivAt (DirichletCharacter.LFunction χ⁻¹)
        (deriv (DirichletCharacter.LFunction χ⁻¹) (conj z)) (conj z) :=
      (DirichletCharacter.differentiable_LFunction hχinv _).hasDerivAt
    simpa [g, Function.comp_def] using hz.conj_conj.differentiableAt
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg_diff.analyticAt z
  have heq_right : Set.EqOn f g {z : ℂ | 1 < z.re} := by
    intro z hz
    have hzre : 1 < z.re := hz
    dsimp [f, g]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzre,
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ (by simpa using hzre)]
    have hcon := congrArg conj (LSeries_conj χ⁻¹ hzre)
    simpa [inv_inv] using hcon.symm
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f z = g z := by
    have hnh : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (Filter.eventually_of_mem (nhdsWithin_le_nhds hnh) fun z hz => heq_right hz).frequently
  have heq : f (conj s) = g (conj s) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ (conj s))
  simpa [f, g, Complex.conj_conj] using heq

theorem completedLFunction_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.completedLFunction χ (conj s) =
      conj (DirichletCharacter.completedLFunction χ⁻¹ s) := by
  classical
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (by simpa using congrArg Inv.inv h)
  let f : ℂ → ℂ := fun z => DirichletCharacter.completedLFunction χ z
  let g : ℂ → ℂ := fun z => conj (DirichletCharacter.completedLFunction χ⁻¹ (conj z))
  have hf : AnalyticOnNhd ℂ f Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have hg_diff : Differentiable ℂ g := fun z => by
    have hz : HasDerivAt (DirichletCharacter.completedLFunction χ⁻¹)
        (deriv (DirichletCharacter.completedLFunction χ⁻¹) (conj z)) (conj z) :=
      (DirichletCharacter.differentiable_completedLFunction hχinv _).hasDerivAt
    simpa [g, Function.comp_def] using hz.conj_conj.differentiableAt
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg_diff.analyticAt z
  have heq_right : Set.EqOn f g {z : ℂ | 1 < z.re} := by
    intro z hz
    have hzre : 1 < z.re := hz
    have hcz : 1 < (conj z).re := by simpa using hzre
    have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hzre; simp at hzre; linarith
    have hcz0 : conj z ≠ 0 := by simpa using hz0
    dsimp [f, g]
    have hL1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (.inl hz0)
    have hL2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (conj z) (.inl hcz0)
    have hg1 : DirichletCharacter.gammaFactor χ z ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hg2 : DirichletCharacter.gammaFactor χ⁻¹ (conj z) ≠ 0 := by
      rw [DirichletCharacter.gammaFactor]
      split_ifs
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hfc1 : DirichletCharacter.completedLFunction χ z =
        DirichletCharacter.LFunction χ z * DirichletCharacter.gammaFactor χ z :=
      ((eq_div_iff hg1).mp hL1).symm
    have hfc2 : DirichletCharacter.completedLFunction χ⁻¹ (conj z) =
        DirichletCharacter.LFunction χ⁻¹ (conj z) * DirichletCharacter.gammaFactor χ⁻¹ (conj z) :=
      ((eq_div_iff hg2).mp hL2).symm
    have hgf : conj (DirichletCharacter.gammaFactor χ⁻¹ (conj z)) =
        DirichletCharacter.gammaFactor χ z := by
      have harg_pi : (Real.pi : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
        exact Real.pi_ne_zero.symm
      rw [DirichletCharacter.gammaFactor, DirichletCharacter.gammaFactor]
      simp only [even_inv_iff χ]
      split_ifs with h
      · rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
        have hpow : conj ((Real.pi : ℂ) ^ (-(conj z) / 2)) = (Real.pi : ℂ) ^ (-z / 2) := by
          have h1 : -(conj z) / 2 = conj (-z / 2) := by simp [map_ofNat]
          have h0 := Complex.cpow_conj (Real.pi : ℂ) (-z / 2) harg_pi
          rw [Complex.conj_ofReal] at h0
          rw [h1, h0, Complex.conj_conj]
        have hgam : conj (Complex.Gamma (conj z / 2)) = Complex.Gamma (z / 2) := by
          have h1 : conj z / 2 = conj (z / 2) := by simp [map_ofNat]
          rw [h1, ← Complex.Gamma_conj, Complex.conj_conj]
        rw [hpow, hgam]
      · rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
        have hpow : conj ((Real.pi : ℂ) ^ (-(conj z + 1) / 2)) = (Real.pi : ℂ) ^ (-(z + 1) / 2) := by
          have h1 : -(conj z + 1) / 2 = conj (-(z + 1) / 2) := by simp [map_ofNat]
          have h0 := Complex.cpow_conj (Real.pi : ℂ) (-(z + 1) / 2) harg_pi
          rw [Complex.conj_ofReal] at h0
          rw [h1, h0, Complex.conj_conj]
        have hgam : conj (Complex.Gamma ((conj z + 1) / 2)) = Complex.Gamma ((z + 1) / 2) := by
          have h1 : (conj z + 1) / 2 = conj ((z + 1) / 2) := by simp [map_ofNat]
          rw [h1, ← Complex.Gamma_conj, Complex.conj_conj]
        rw [hpow, hgam]
    rw [hfc1, hfc2, map_mul, hgf, ← LFunction_conj χ hχ (conj z), Complex.conj_conj]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f z = g z := by
    have hnh : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (Filter.eventually_of_mem (nhdsWithin_le_nhds hnh) fun z hz => heq_right hz).frequently
  have heq : f (conj s) = g (conj s) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ (conj s))
  simpa [f, g, Complex.conj_conj] using heq

theorem norm_LFunction_le_zeta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hprod1 := (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).norm
  have hprod2 := (riemannZeta_eulerProduct_hasProd hσ).norm
  apply le_of_tendsto_of_tendsto' hprod1 hprod2
  intro S
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  let a : ℝ := (p : ℝ) ^ (-s.re)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hpow_re : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
    simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
      (Complex.ofReal_cpow hp0.le (-s.re)).symm
  have hnorm_sub : ‖(p : ℂ) ^ (-s)‖ = a := by
    simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
  have hχp : ‖χ p‖ ≤ 1 := χ.norm_le_one (p : ZMod q)
  have hterm : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ a := by
    rw [norm_mul, hnorm_sub]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) hχp
  have hden1 : 1 - a ≤ ‖1 - χ p * (p : ℂ) ^ (-s)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
    rw [norm_one] at h1
    linarith
  have hden2 : ‖1 - (p : ℂ) ^ (-(s.re : ℂ))‖ = 1 - a := by
    rw [hpow_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
  rw [norm_inv, norm_inv, hden2]
  exact inv_anti₀ (sub_pos.mpr ha1) hden1

theorem LFunction_five_fourths_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + t * I)‖ < 23 / 5 := by
  have hs : 1 < ((5 / 4 : ℂ) + t * I).re := by simp; norm_num
  have h := norm_LFunction_le_zeta χ hs
  have hre : (((5 / 4 : ℂ) + t * I).re : ℂ) = ((5 / 4 : ℝ) : ℂ) := by simp
  rw [hre] at h
  exact h.trans_lt TernaryGoldbach.RSBounds.zeta_five_fourths_upper

theorem LFunction_six_fifths_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((6 / 5 : ℂ) + t * I)‖ ≤ 6 := by
  have hs : 1 < ((6 / 5 : ℂ) + t * I).re := by simp; norm_num
  have h := norm_LFunction_le_zeta χ hs
  have hre : (((6 / 5 : ℂ) + t * I).re : ℂ) = ((6 / 5 : ℝ) : ℂ) := by simp
  rw [hre] at h
  have hz := TernaryGoldbach.RSBounds.CenterNumerics.zeta_tail_upper (σ := 6 / 5)
    (by norm_num) (N := 1) (by norm_num)
  norm_num [TernaryGoldbach.RSBounds.CenterNumerics.rpowSum] at hz
  exact h.trans (by convert hz using 2; norm_num)

private theorem center_factor_le_of_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖(1 - (a : ℂ) ^ 2)⁻¹‖ ≤ ‖(1 - (a : ℂ))⁻¹‖ * ‖(1 - z)⁻¹‖ := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha1
  have h2 : 0 < 1 - a ^ 2 := by nlinarith
  have hz1 : 0 < ‖(1 : ℂ) - z‖ := by
    have : 1 - a ≤ ‖(1 : ℂ) - z‖ := by
      have hh := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at hh
      linarith
    linarith
  have htri : ‖(1 : ℂ) - z‖ ≤ 1 + a := by
    have hh := norm_sub_le (1 : ℂ) z
    rw [norm_one] at hh
    linarith
  have hreal1 : ‖(1 : ℂ) - (a : ℂ)‖ = 1 - a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg h1.le]
  have hreal2 : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg h2.le]
  rw [norm_inv, norm_inv, norm_inv, hreal1, hreal2, ← mul_inv]
  apply (inv_le_inv₀ h2 (mul_pos h1 hz1)).mpr
  nlinarith [mul_le_mul_of_nonneg_left htri h1.le]

theorem LFunction_norm_lower_five_fourths_3426 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    (1 : ℝ) / 3.426 ≤ ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + t * I)‖ := by
  let s : ℂ := (5 / 4 : ℂ) + t * I
  have hs : 1 < s.re := by simp [s]; norm_num
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have h2σ : 1 < (((2 * s.re : ℝ) : ℂ)).re := by simpa using (show 1 < 2 * s.re by linarith)
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hprod := (riemannZeta_eulerProduct_hasProd hσ).norm.mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).norm
  have hprod2 := (riemannZeta_eulerProduct_hasProd h2σ).norm
  have hlim : ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ ≤
      ‖riemannZeta (s.re : ℂ)‖ * ‖LSeries (χ ·) s‖ := by
    apply le_of_tendsto_of_tendsto' hprod2 hprod
    intro S
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    let a : ℝ := (p : ℝ) ^ (-s.re)
    have ha : 0 ≤ a := Real.rpow_nonneg hp0.le _
    have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
    have hpow : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
      simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow hp0.le (-s.re)).symm
    have hpow2 : (p : ℂ) ^ (-((2 * s.re : ℝ) : ℂ)) = (a : ℂ) ^ 2 := by
      rw [show -((2 * s.re : ℝ) : ℂ) = -(s.re : ℂ) * (2 : ℕ) by push_cast; ring,
        Complex.cpow_mul_nat, hpow]
    have hz : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ a := by
      rw [norm_mul, show ‖(p : ℂ) ^ (-s)‖ = a by
        simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
          Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) (χ.norm_le_one _)
    rw [hpow, hpow2]
    exact center_factor_le_of_le ha ha1 hz
  have hζ : 0 < ‖riemannZeta (s.re : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  have hratio : ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ / ‖riemannZeta (s.re : ℂ)‖ ≤
      ‖LSeries (χ ·) s‖ := (div_le_iff₀ hζ).mpr (by simpa only [mul_comm] using hlim)
  have hsre : s.re = 5 / 4 := by simp [s]
  rw [hsre] at hratio
  have h1 : 0 < ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have h2 : 0 < ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hrb := (div_lt_iff₀ h2).mp TernaryGoldbach.RSBounds.zeta_five_fourths_ratio_bounds.2
  have hc : (1 : ℝ) / 3.426 ≤
      ‖riemannZeta ((2 * (5 / 4) : ℝ) : ℂ)‖ / ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ := by
    rw [le_div_iff₀ h1]
    norm_num at hrb ⊢
    linarith
  exact hc.trans hratio

noncomputable def chiEulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-s))

lemma norm_chiEulerLog_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖chiEulerLog χ s‖ ≤ Real.log ‖riemannZeta (s.re : ℂ)‖ := by
  let r : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s.re)
  have hrs : Summable r := Nat.Primes.summable_rpow.mpr (by linarith)
  have hlogs : Summable (fun p => -Real.log (1 - r p)) := by
    simpa only [sub_eq_add_neg] using (Real.summable_log_one_add_of_summable hrs.neg).neg
  have he : Real.log ‖riemannZeta (s.re : ℂ)‖ =
      ∑' p : Nat.Primes, -Real.log (1 - r p) := by
    rw [← riemannZeta_eulerProduct_exp_log (by simpa using hs),
      show (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s.re : ℂ)))) =
        TernaryGoldbach.RSBounds.BacklundAnchor.eulerLog (s.re : ℂ) from rfl,
      TernaryGoldbach.RSBounds.BacklundAnchor.real_eulerLog hs,
      Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
  rw [he, chiEulerLog]
  apply tsum_of_norm_bounded hlogs.hasSum
  intro p
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hn : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ r p := by
    rw [norm_mul, show ‖(p : ℂ) ^ (-s)‖ = r p by
      simpa only [r, Complex.neg_re, Complex.ofReal_natCast] using
        Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) (χ.norm_le_one _)
  have hlt : r p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hbound := TernaryGoldbach.RSBounds.BacklundAnchor.norm_neg_log_one_sub_le
    (z := χ p * (p : ℂ) ^ (-s)) (hn.trans_lt hlt)
  refine hbound.trans ?_
  apply neg_le_neg
  exact Real.log_le_log (sub_pos.mpr hlt) (by linarith)

theorem re_LFunction_anchor_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 < (DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + t * I)).re := by
  let s : ℂ := (5 / 4 : ℂ) + t * I
  have hs : 1 < s.re := by simp [s]; norm_num
  have hre : s.re = 5 / 4 := by simp [s]
  have hb : ‖chiEulerLog χ s‖ < Real.pi / 2 :=
    (norm_chiEulerLog_le χ hs).trans_lt
      (by simpa [hre] using TernaryGoldbach.RSBounds.BacklundAnchor.log_zeta_five_fourths_lt_half_pi)
  have hi : |(chiEulerLog χ s).im| < Real.pi / 2 :=
    (Complex.abs_im_le_norm _).trans_lt hb
  have hc : 0 < Real.cos (chiEulerLog χ s).im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hi)
  change 0 < (DirichletCharacter.LFunction χ s).re
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs]
  change 0 < (Complex.exp (chiEulerLog χ s)).re
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hc

theorem LFunction_anchor_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + t * I) ≠ 0 := by
  intro h
  have hre := re_LFunction_anchor_pos χ t
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

set_option maxHeartbeats 800000 in
theorem vertical_integral_LFunction_five_fourths_le_pi {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (T : ℝ) :
    |(∫ t in (-T)..T,
        logDeriv (DirichletCharacter.LFunction χ) ((5 / 4 : ℂ) + t * I) * I).im| ≤
      Real.pi := by
  let L := DirichletCharacter.LFunction χ
  let F : ℝ → ℂ := fun t => Complex.log (L ((5 / 4 : ℂ) + t * I))
  have hL_diff : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hL_ana : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL_diff.analyticAt z
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt F (logDeriv L ((5 / 4 : ℂ) + t * I) * I) t := by
    intro t _
    have hre : 0 < (L ((5 / 4 : ℂ) + t * I)).re := re_LFunction_anchor_pos χ t
    have hline : HasDerivAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) I t := by
      have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
      simpa using (h.mul_const I).const_add (5 / 4 : ℂ)
    have hL : HasDerivAt L (deriv L ((5 / 4 : ℂ) + t * I)) ((5 / 4 : ℂ) + t * I) :=
      (hL_diff _).hasDerivAt
    have hcomp := hL.comp t hline
    have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl hre))).comp t hcomp
    refine hlog.congr_deriv ?_
    rw [logDeriv_apply]
    ring
  have hcont : Continuous fun t : ℝ => logDeriv L ((5 / 4 : ℂ) + t * I) * I := by
    have h1 : Continuous fun t : ℝ => (5 / 4 : ℂ) + t * I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h2 : Continuous L := hL_diff.continuous
    have h3 : Continuous (deriv L) :=
      continuousOn_univ.mp (hL_ana.deriv).continuousOn
    have h4 : ∀ t : ℝ, L ((5 / 4 : ℂ) + t * I) ≠ 0 := LFunction_anchor_ne_zero χ
    exact (((h3.comp h1).div (h2.comp h1) h4)).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-T) T)
  rw [hint]
  dsimp [F]
  simp only [Complex.log_im]
  have hpos1 : 0 < (L ((5 / 4 : ℂ) + T * I)).re := re_LFunction_anchor_pos χ T
  have hpos2 : 0 < (L ((5 / 4 : ℂ) + ((-T : ℝ) : ℂ) * I)).re := re_LFunction_anchor_pos χ (-T)
  have h1 : |(L ((5 / 4 : ℂ) + T * I)).arg| < Real.pi / 2 :=
    abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hpos1),
      Complex.arg_lt_pi_div_two_iff.mpr (.inl hpos1)⟩
  have h2 : |(L ((5 / 4 : ℂ) + ((-T : ℝ) : ℂ) * I)).arg| < Real.pi / 2 :=
    abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hpos2),
      Complex.arg_lt_pi_div_two_iff.mpr (.inl hpos2)⟩
  simpa using ((abs_sub _ _).trans (add_le_add h1.le h2.le)).trans_eq (by ring)


end DirichletBasics
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace GammaRatioAllT

lemma norm_sin_le_cosh_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.cosh z.im := by
  have he : Complex.sin z = -Complex.cos (z + (Real.pi : ℂ) / 2) := by
    rw [Complex.cos_add_pi_div_two, neg_neg]
  rw [he, norm_neg]
  have h := TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier.norm_cos_le_cosh_im
    (z + (Real.pi : ℂ) / 2)
  simpa using h

lemma norm_Gamma_le_one_of_Icc {w : ℂ} (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ ≤ 1 := by
  have hw0 : 0 < w.re := by linarith
  rw [Complex.Gamma_eq_integral hw0]
  have hnorm : ‖Complex.GammaIntegral w‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (w.re - 1) := by
    unfold Complex.GammaIntegral
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  have hGamma : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (w.re - 1) = Real.Gamma w.re := by
    rw [Real.Gamma_eq_integral hw0]
  have hconv : Real.Gamma w.re ≤ 1 := by
    let a : ℝ := 2 - w.re
    let b : ℝ := w.re - 1
    have ha : 0 ≤ a := by simp [a]; linarith
    have hb : 0 ≤ b := by simp [b]; linarith
    have hab : a + b = 1 := by simp [a, b]; ring
    have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hb hab
    have hpt : a • (1 : ℝ) + b • (2 : ℝ) = w.re := by simp [a, b, smul_eq_mul]; ring
    rw [hpt, Real.Gamma_one, Real.Gamma_two] at hc
    simpa [a, b, smul_eq_mul, hab] using hc
  exact (hnorm.trans_eq hGamma).trans hconv

lemma gammaFactor_one_sub_div_even {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * 2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) := by
  have hs2 : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    rcases h with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
      zero_mul, add_zero, Complex.intCast_im, Complex.intCast_re, zero_add] at him
    have : s.im = 0 := by nlinarith [Real.pi_pos]
    exact hs this
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hrefl : (Complex.Gamma (s / 2))⁻¹ =
      Complex.Gamma (1 - s / 2) * Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    have hG1s : Complex.Gamma (1 - s / 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact div_ne_zero hπ0 hs2 hr.symm
    have hinv : Complex.Gamma (s / 2) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s / 2)) / Complex.Gamma (1 - s / 2) :=
      eq_div_of_mul_eq hG1s hr
    rw [hinv]
    field_simp
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  have hadd : (1 - s) / 2 + 1 / 2 = 1 - s / 2 := by ring
  have h2u : 2 * ((1 - s) / 2) = 1 - s := by ring
  rw [hadd, h2u, show (1 : ℂ) - (1 - s) = s by ring] at hdup
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, div_eq_mul_inv, mul_inv]
  have hpi_pow : (Real.pi : ℂ) ^ (-(1 - s) / 2) * ((Real.pi : ℂ) ^ (-s / 2))⁻¹ =
      (Real.pi : ℂ) ^ (s - 1 / 2) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ0]
    congr 1; ring
  have h2pi : (2 * (Real.pi : ℂ)) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) :=
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity) _
  have h2s : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
    rw [Complex.cpow_sub _ _ h20, Complex.cpow_one]
    field_simp
  have hpi_sqrt : (Real.pi : ℂ) ^ (s - 1 / 2) * ↑√Real.pi / (Real.pi : ℂ) =
      (Real.pi : ℂ) ^ (s - 1) := by
    have hs1 : (↑√Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      norm_num
    rw [hs1, ← Complex.cpow_add _ _ hπ0, Complex.cpow_sub _ _ hπ0, Complex.cpow_one]
    congr 1; ring
  calc
    (Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
        (((Real.pi : ℂ) ^ (-s / 2))⁻¹ * (Complex.Gamma (s / 2))⁻¹)
      = ((Real.pi : ℂ) ^ (-(1 - s) / 2) * ((Real.pi : ℂ) ^ (-s / 2))⁻¹) *
          (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2)) *
          Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ) := by
        rw [hrefl]; ring
    _ = ((Real.pi : ℂ) ^ (s - 1 / 2) * ↑√Real.pi / (Real.pi : ℂ)) *
          ((2 : ℂ) ^ s * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s)) := by
        rw [hpi_pow, hdup, show (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 by ring]
        ring
    _ = (2 * (Real.pi : ℂ)) ^ (s - 1) * 2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) := by
        rw [hpi_sqrt, h2pi]
        calc
          (Real.pi : ℂ) ^ (s - 1) * ((2 : ℂ) ^ s * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s))
            = (Real.pi : ℂ) ^ (s - 1) * ((2 : ℂ) ^ (s - 1) * 2) *
                Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s) := by
              rw [h2s]; ring
          _ = _ := by ring

lemma gammaFactor_one_sub_div_odd {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gammaℝ (1 - s + 1) / Complex.Gammaℝ (s + 1) =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * 2 * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (1 - s) := by
  have hs2 : Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    rcases h with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
      Complex.add_im, Complex.one_im, add_zero, zero_mul, Complex.intCast_im,
      Complex.intCast_re] at him
    have : s.im = 0 := by nlinarith [Real.pi_pos]
    exact hs this
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hrefl : (Complex.Gamma ((s + 1) / 2))⁻¹ =
      Complex.Gamma ((1 - s) / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub ((s + 1) / 2)
    have h1u : 1 - (s + 1) / 2 = (1 - s) / 2 := by ring
    have hsin : Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) = Complex.cos ((Real.pi : ℂ) * s / 2) := by
      rw [show (Real.pi : ℂ) * ((s + 1) / 2) = (Real.pi : ℂ) * s / 2 + (Real.pi : ℂ) / 2 by ring,
        Complex.sin_add_pi_div_two]
    rw [h1u, hsin] at hr
    have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by rwa [← hsin]
    have hG1s : Complex.Gamma ((1 - s) / 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact div_ne_zero hπ0 hcos hr.symm
    have hinv : Complex.Gamma ((s + 1) / 2) =
        (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.Gamma ((1 - s) / 2) :=
      eq_div_of_mul_eq hG1s hr
    rw [hinv]
    field_simp
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  have hadd : (1 - s) / 2 + 1 / 2 = (1 - s + 1) / 2 := by ring
  have h2u : 2 * ((1 - s) / 2) = 1 - s := by ring
  rw [hadd, h2u, show (1 : ℂ) - (1 - s) = s by ring] at hdup
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, div_eq_mul_inv, mul_inv]
  have hpi_pow : (Real.pi : ℂ) ^ (-(1 - s + 1) / 2) * ((Real.pi : ℂ) ^ (-(s + 1) / 2))⁻¹ =
      (Real.pi : ℂ) ^ (s - 1 / 2) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ0]
    congr 1; ring
  have h2pi : (2 * (Real.pi : ℂ)) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) :=
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity) _
  have h2s : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
    rw [Complex.cpow_sub _ _ h20, Complex.cpow_one]
    field_simp
  have hpi_sqrt : (Real.pi : ℂ) ^ (s - 1 / 2) * ↑√Real.pi / (Real.pi : ℂ) =
      (Real.pi : ℂ) ^ (s - 1) := by
    have hs1 : (↑√Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      norm_num
    rw [hs1, ← Complex.cpow_add _ _ hπ0, Complex.cpow_sub _ _ hπ0, Complex.cpow_one]
    congr 1; ring
  calc
    (Real.pi : ℂ) ^ (-(1 - s + 1) / 2) * Complex.Gamma ((1 - s + 1) / 2) *
        (((Real.pi : ℂ) ^ (-(s + 1) / 2))⁻¹ * (Complex.Gamma ((s + 1) / 2))⁻¹)
      = ((Real.pi : ℂ) ^ (-(1 - s + 1) / 2) * ((Real.pi : ℂ) ^ (-(s + 1) / 2))⁻¹) *
          (Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 - s + 1) / 2)) *
          Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ) := by
        rw [hrefl]; ring
    _ = ((Real.pi : ℂ) ^ (s - 1 / 2) * ↑√Real.pi / (Real.pi : ℂ)) *
          ((2 : ℂ) ^ s * Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s)) := by
        rw [hpi_pow, hdup]
        ring
    _ = (2 * (Real.pi : ℂ)) ^ (s - 1) * 2 * Complex.cos ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) := by
        rw [hpi_sqrt, h2pi]
        calc
          (Real.pi : ℂ) ^ (s - 1) * ((2 : ℂ) ^ s * Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s))
            = (Real.pi : ℂ) ^ (s - 1) * ((2 : ℂ) ^ (s - 1) * 2) *
                Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s) := by
              rw [h2s]; ring
          _ = _ := by ring

open Classical in
theorem norm_gammaFactor_ratio_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.im ≠ 0) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ =
      (2 * Real.pi) ^ (s.re - 1) * 2 *
        (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
          else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) *
        ‖Complex.Gamma (1 - s)‖ := by
  rw [DirichletCharacter.gammaFactor, DirichletCharacter.gammaFactor]
  simp only [DirichletBasics.even_inv_iff χ]
  have h2pi_norm : ‖(2 * (Real.pi : ℂ)) ^ (s - 1)‖ = (2 * Real.pi) ^ (s.re - 1) := by
    have h0 : 0 < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h0]
    simp
  split_ifs with h
  · rw [gammaFactor_one_sub_div_even hs, norm_mul, norm_mul, norm_mul, h2pi_norm, Complex.norm_ofNat]
  · rw [gammaFactor_one_sub_div_odd hs, norm_mul, norm_mul, norm_mul, h2pi_norm, Complex.norm_ofNat]

lemma norm_gammaFactor_ratio_le_low {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.im ≠ 0) (hσ1 : -1 ≤ s.re) (hσ2 : s.re ≤ 0) (ht : |s.im| ≤ 7 / 5) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ ≤
      (17 / 10 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  classical
  rw [norm_gammaFactor_ratio_eq χ hs]
  have hG : ‖Complex.Gamma (1 - s)‖ ≤ 1 :=
    norm_Gamma_le_one_of_Icc (by simp; linarith) (by simp; linarith)
  have htrig : (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
      else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) ≤ Real.cosh (Real.pi * 7 / 10) := by
    have him : ((Real.pi : ℂ) * s / 2).im = Real.pi * s.im / 2 := by
      simp [Complex.div_ofNat_im, Complex.mul_im]
    have hch : Real.cosh (Real.pi * s.im / 2) ≤ Real.cosh (Real.pi * 7 / 10) := by
      apply Real.cosh_le_cosh.mpr
      have habs : |Real.pi * s.im / 2| = Real.pi * |s.im| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs, abs_of_pos (by positivity : 0 < Real.pi * 7 / 10)]
      nlinarith [Real.pi_pos]
    split_ifs
    · exact ((norm_sin_le_cosh_im _).trans_eq (by rw [him])).trans hch
    · exact ((TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier.norm_cos_le_cosh_im _).trans_eq
        (by rw [him])).trans hch
  have hcosh_num : Real.cosh (Real.pi * 7 / 10) ≤ 4.595 := by
    have hpi : Real.pi * 7 / 10 ≤ 2.205 := by nlinarith [Real.pi_lt_d4]
    have hc1 : Real.cosh (Real.pi * 7 / 10) ≤ Real.cosh 2.205 :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
        exact hpi)
    have hexp_pos : Real.exp 2.205 ≤ 9.071 := by
      have h0 := Real.exp_bound' (x := (0.735 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
      norm_num [Finset.sum_range_succ] at h0
      have h1 : Real.exp (0.735 : ℝ) ≤ 2.0855 := by linarith
      have h2 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 3
      rw [← Real.exp_nat_mul] at h2
      have h3 : (3 : ℕ) * (0.735 : ℝ) = 2.205 := by norm_num
      rw [h3] at h2
      linarith
    have hexp_neg : Real.exp (-2.205) ≤ 0.119 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (2.205 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ] at hsum
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hch_eq : Real.cosh (2.205 : ℝ) = (Real.exp 2.205 + Real.exp (-2.205)) / 2 := Real.cosh_eq 2.205
    linarith [hc1, hch_eq, hexp_pos, hexp_neg]
  have hp2 : 0 < 2 * Real.pi := by positivity
  have ht5 : 5 ≤ |s.im| + 5 := by linarith [abs_nonneg s.im]
  have hrhs_pow : ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) =
      (|s.im| + 5) ^ (1 / 2 - s.re) * (2 * Real.pi) ^ (s.re - 1 / 2) := by
    rw [Real.div_rpow (by linarith) hp2.le, div_eq_mul_inv,
      ← Real.rpow_neg hp2.le, neg_sub]
  have h5_pow : Real.sqrt 5 ≤ (|s.im| + 5) ^ (1 / 2 - s.re) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (by linarith)).trans
      (Real.rpow_le_rpow (by norm_num) ht5 (by linarith))
  have hsqrt_10pi : 5.603 ≤ Real.sqrt (10 * Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [Real.pi_gt_d4]
  have hsqrt_rel : Real.sqrt 5 * Real.sqrt (2 * Real.pi) = Real.sqrt (10 * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have h2pi_pow : (2 * Real.pi) ^ (s.re - 1) * Real.sqrt (2 * Real.pi) =
      (2 * Real.pi) ^ (s.re - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp2]
    congr 1; ring
  have hconst : 2 * Real.cosh (Real.pi * 7 / 10) ≤ (17 / 10 : ℝ) * Real.sqrt (10 * Real.pi) := by
    nlinarith [hcosh_num, hsqrt_10pi]
  have hstep1 : (2 * Real.pi) ^ (s.re - 1) * 2 *
      (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
        else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) *
      ‖Complex.Gamma (1 - s)‖ ≤ (2 * Real.pi) ^ (s.re - 1) * (2 * Real.cosh (Real.pi * 7 / 10)) := by
    have h0 : 0 ≤ (2 * Real.pi) ^ (s.re - 1) * 2 *
        (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
          else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) := by
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hp2.le _) (by norm_num)) ?_
      split_ifs <;> exact norm_nonneg _
    calc _ ≤ (2 * Real.pi) ^ (s.re - 1) * 2 *
          (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
            else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) * 1 :=
          mul_le_mul_of_nonneg_left hG h0
      _ ≤ (2 * Real.pi) ^ (s.re - 1) * 2 * Real.cosh (Real.pi * 7 / 10) * 1 := by
          gcongr
      _ = (2 * Real.pi) ^ (s.re - 1) * (2 * Real.cosh (Real.pi * 7 / 10)) := by ring
  calc
    _ ≤ (2 * Real.pi) ^ (s.re - 1) * (2 * Real.cosh (Real.pi * 7 / 10)) := hstep1
    _ ≤ (2 * Real.pi) ^ (s.re - 1) * ((17 / 10 : ℝ) * Real.sqrt (10 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hconst (Real.rpow_nonneg hp2.le _)
    _ = (17 / 10 : ℝ) * (Real.sqrt 5 * ((2 * Real.pi) ^ (s.re - 1) * Real.sqrt (2 * Real.pi))) := by
        rw [← hsqrt_rel]; ring
    _ = (17 / 10 : ℝ) * (Real.sqrt 5 * (2 * Real.pi) ^ (s.re - 1 / 2)) := by rw [h2pi_pow]
    _ ≤ (17 / 10 : ℝ) * ((|s.im| + 5) ^ (1 / 2 - s.re) * (2 * Real.pi) ^ (s.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h5_pow (Real.rpow_nonneg hp2.le _)) (by norm_num)
    _ = (17 / 10 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by rw [hrhs_pow]

lemma abs_digamma_re_sub_log_le_of_half {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 1 / 2 ≤ t) :
    |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 23 / (5 * t ^ 2) := by
  let w : ℂ := (a : ℂ) + t * I
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hre : w.re = a := by simp [w]
  have him : w.im = t := by simp [w]
  have hw : 0 < w.re := by simpa [hre] using ha0
  have hD : 0 < a ^ 2 + t ^ 2 := by positivity
  have hmain := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw
    (by rw [him, abs_of_pos ht0]; linarith)
  rw [him] at hmain
  have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
      a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
    have h := (Complex.abs_re_le_norm _).trans hmain
    simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
  have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
      Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
    have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      field_simp; ring
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
    have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
      div_le_div_of_nonneg_right ha2 (sq_nonneg t)
    ring_nf at hq hl0 hl1 ⊢
    constructor <;> linarith
  have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
      a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
  rw [abs_le] at hR ⊢
  change -(23 / (5 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
    (Complex.digamma w).re - Real.log t ≤ 23 / (5 * t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  ring_nf at hR hlog hi ⊢
  constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2, sq_nonneg t⁻¹]

lemma norm_Gamma_horizontal_le_of_half {a t : ℝ}
    (ha : 1 ≤ a) (ha' : a ≤ 3 / 2) (ht : 1 / 2 ≤ t) :
    ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      ‖Complex.Gamma (1 + t * I)‖ * t ^ (a - 1) * Real.exp ((a - 1) * 23 / (5 * t ^ 2)) := by
  let f : ℝ → ℝ := fun x => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖ - x * Real.log t
  let f' : ℝ → ℝ := fun x => (Complex.digamma ((x : ℂ) + t * I)).re - Real.log t
  have hd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), HasDerivWithinAt f (f' x)
      (Set.Icc (1 / 2 : ℝ) (3 / 2)) x := by
    intro x hx
    convert! ((TernaryGoldbach.RSBounds.BacklundGammaModulus.hasDerivAt_log_norm_Gamma (t := t)
      (by linarith [hx.1] : 0 < x)).sub
        ((hasDerivAt_id x).mul_const (Real.log t))).hasDerivWithinAt using 1
    simp [f']
  have hb : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ‖f' x‖ ≤ 23 / (5 * t ^ 2) := by
    intro x hx
    simpa [f', Real.norm_eq_abs] using abs_digamma_re_sub_log_le_of_half hx.1 hx.2 ht
  have h := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (x := 1) (y := a) (by norm_num) ⟨by linarith, ha'⟩
  have hdist : |a - 1| = a - 1 := abs_of_nonneg (by linarith)
  have hc : 0 ≤ 23 / (5 * t ^ 2) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (show ‖a - 1‖ ≤ a - 1 by simp [Real.norm_eq_abs, hdist]) hc)
  rw [Real.norm_eq_abs] at h'
  have hlog_le : Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
      Real.log ‖Complex.Gamma (1 + t * I)‖ - (a - 1) * Real.log t ≤
      (a - 1) * 23 / (5 * t ^ 2) := by
    have h2 := (abs_le.mp h').2
    dsimp [f] at h2
    norm_num at h2
    have heq : 23 / (5 * t ^ 2) * (a - 1) = (a - 1) * 23 / (5 * t ^ 2) := by ring
    linarith
  have hGa : 0 < ‖Complex.Gamma ((a : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hG1 : 0 < ‖Complex.Gamma (1 + t * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  have ht0 : 0 < t := by linarith
  have he := Real.exp_le_exp.mpr (show
    Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      Real.log ‖Complex.Gamma (1 + t * I)‖ + (a - 1) * Real.log t +
        (a - 1) * 23 / (5 * t ^ 2) by linarith)
  rw [Real.exp_log hGa, Real.exp_add, Real.exp_add, Real.exp_log hG1] at he
  rw [Real.rpow_def_of_pos ht0]
  simpa [mul_comm (a - 1) (Real.log t)] using he

lemma sqrt_cosh_ratio_le_high {t : ℝ} (ht : 7 / 5 ≤ t) :
    Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) ≤ 1.026 := by
  have hpi : 4.2 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
  have h42 : Real.exp (-Real.pi * t) ≤ Real.exp (-4.2) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp42 : Real.exp (-4.2 : ℝ) ≤ 1 / 40 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (4.2 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ] at hsum
    rw [show (-4.2 : ℝ) = -(4.2 : ℝ) by norm_num, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have he0 : 0 ≤ Real.exp (-Real.pi * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-Real.pi * t) ≤ 1 / 40 := h42.trans hexp42
  have hquot : (1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)) ≤ (41 / 39 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (Real.sqrt_le_sqrt hquot).trans ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))

lemma norm_gammaFactor_ratio_le_high_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ t : ℝ} (hσ1 : -(7 / 20 : ℝ) ≤ σ) (hσ2 : σ ≤ 0) (ht : 7 / 5 ≤ t) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - ((σ : ℂ) + t * I)) /
        DirichletCharacter.gammaFactor χ ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) *
        Real.exp ((-σ) * 23 / (5 * t ^ 2)) * 1.026 := by
  classical
  let s : ℂ := (σ : ℂ) + t * I
  have ht0 : 0 < t := by linarith
  have hs_im : s.im ≠ 0 := by simp [s, ht0.ne']
  have hs_re : s.re = σ := by simp [s]
  rw [norm_gammaFactor_ratio_eq χ hs_im, hs_re]
  have h1s : 1 - s = conj (((1 - σ : ℝ) : ℂ) + t * I) := by
    apply Complex.ext <;> simp [s]
  have hG : ‖Complex.Gamma (1 - s)‖ ≤
      ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) *
        Real.exp ((-σ) * 23 / (5 * t ^ 2)) := by
    rw [h1s, Complex.Gamma_conj, norm_conj]
    convert norm_Gamma_horizontal_le_of_half (a := 1 - σ) (t := t)
      (by linarith) (by linarith) (by linarith) using 2 <;> ring
  have htrig : (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
      else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) ≤ Real.cosh (Real.pi * t / 2) := by
    have him : ((Real.pi : ℂ) * s / 2).im = Real.pi * t / 2 := by
      simp [s, Complex.div_ofNat_im, Complex.mul_im]
    split_ifs
    · exact (norm_sin_le_cosh_im _).trans_eq (by rw [him])
    · exact (TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier.norm_cos_le_cosh_im _).trans_eq
        (by rw [him])
  have hp : 0 < 2 * Real.pi := by positivity
  have h2pi : (2 * Real.pi) ^ (σ - 1) * 2 = (2 * Real.pi) ^ σ / Real.pi := by
    rw [Real.rpow_sub hp, Real.rpow_one]; field_simp
  have hcosh := TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier.gamma_cosh_ratio_eq ht0
  have hpow := TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier.power_normalization ht0 σ
  have hhyp := sqrt_cosh_ratio_le_high ht
  calc
    (2 * Real.pi) ^ (σ - 1) * 2 *
        (if χ.Even then ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖
          else ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) *
        ‖Complex.Gamma (1 - s)‖
      ≤ ((2 * Real.pi) ^ σ / Real.pi) * Real.cosh (Real.pi * t / 2) *
          (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) *
            Real.exp ((-σ) * 23 / (5 * t ^ 2))) := by
        rw [← h2pi]; gcongr
    _ = ((2 * Real.pi) ^ σ * t ^ (-σ)) *
          (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi) *
          Real.exp ((-σ) * 23 / (5 * t ^ 2)) := by ring
    _ = ((2 * Real.pi) ^ σ * t ^ (-σ) * Real.sqrt (t / (2 * Real.pi))) *
          Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) *
          Real.exp ((-σ) * 23 / (5 * t ^ 2)) := by rw [hcosh]; ring
    _ ≤ (t / (2 * Real.pi)) ^ (1 / 2 - σ) * 1.026 * Real.exp ((-σ) * 23 / (5 * t ^ 2)) := by
        rw [hpow]; gcongr
    _ = (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp ((-σ) * 23 / (5 * t ^ 2)) * 1.026 := by
        ring

lemma exp_strip_const_le : Real.exp (23 / 49 : ℝ) * 1.026 ≤ 17 / 10 := by
  have h := Real.exp_bound' (x := (23 / 49 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_left_const_le : Real.exp (161 / 196 : ℝ) * 1.026 ≤ 5 / 2 := by
  have h := Real.exp_bound' (x := (161 / 196 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith


end GammaRatioAllT
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace GammaRatioAllT

private lemma norm_gammaFactor_ratio_conj_symm {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs_im : s.im ≠ 0) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - conj s) /
        DirichletCharacter.gammaFactor χ (conj s)‖ =
      ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) /
        DirichletCharacter.gammaFactor χ s‖ := by
  have him_conj : (conj s).im ≠ 0 := by simp [hs_im]
  rw [norm_gammaFactor_ratio_eq χ hs_im, norm_gammaFactor_ratio_eq χ him_conj]
  simp only [Complex.conj_re]
  have hc_arg : (Real.pi : ℂ) * conj s / 2 = conj ((Real.pi : ℂ) * s / 2) := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * conj s / 2)‖ =
      ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖ := by
    rw [hc_arg, Complex.sin_conj, Complex.norm_conj]
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * conj s / 2)‖ =
      ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ := by
    rw [hc_arg, Complex.cos_conj, Complex.norm_conj]
  have hG : ‖Complex.Gamma (1 - conj s)‖ = ‖Complex.Gamma (1 - s)‖ := by
    rw [show 1 - conj s = conj (1 - s) by simp, Complex.Gamma_conj, Complex.norm_conj]
  rw [hsin, hcos, hG]

theorem norm_gammaFactor_ratio_strip_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hσ : s.re = -(1 / 5 : ℝ)) (hs_im : s.im ≠ 0) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ ≤
      (17 / 10 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  by_cases ht_low : |s.im| ≤ 7 / 5
  · exact norm_gammaFactor_ratio_le_low χ hs_im (by linarith) (by linarith) ht_low
  · push Not at ht_low
    have habs_im : 7 / 5 ≤ |s.im| := ht_low.le
    have hs_eq : s = (s.re : ℂ) + s.im * I := (Complex.re_add_im s).symm
    have hpos_im : ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ =
        ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - ((s.re : ℂ) + |s.im| * I)) /
          DirichletCharacter.gammaFactor χ ((s.re : ℂ) + |s.im| * I)‖ := by
      by_cases him0 : 0 ≤ s.im
      · rw [abs_of_nonneg him0, ← hs_eq]
      · push Not at him0
        have hconj_s : ((s.re : ℂ) + |s.im| * I) = conj s := by
          rw [abs_of_neg him0]
          apply Complex.ext <;> simp
        rw [hconj_s, norm_gammaFactor_ratio_conj_symm χ hs_im]
    rw [hpos_im]
    have hbd := norm_gammaFactor_ratio_le_high_pos χ
      (σ := s.re) (t := |s.im|) (by linarith) (by linarith) habs_im
    have hexp_le : Real.exp ((-s.re) * 23 / (5 * |s.im| ^ 2)) ≤ Real.exp (23 / 49 : ℝ) := by
      apply Real.exp_le_exp.mpr
      rw [hσ]
      have hsq : (49 / 25 : ℝ) ≤ |s.im| ^ 2 := by nlinarith
      rw [show -(-(1 / 5 : ℝ)) * 23 / (5 * |s.im| ^ 2) = (23 / 25) / |s.im| ^ 2 by ring]
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq).trans_eq (by norm_num)
    have hpow_le : (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) ≤
        ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by linarith)
    calc
      ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - ((s.re : ℂ) + |s.im| * I)) /
          DirichletCharacter.gammaFactor χ ((s.re : ℂ) + |s.im| * I)‖
        ≤ (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) *
            Real.exp ((-s.re) * 23 / (5 * |s.im| ^ 2)) * 1.026 := hbd
      _ ≤ ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) *
            (Real.exp (23 / 49 : ℝ) * 1.026) := by
          have := mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
          nlinarith
      _ ≤ (17 / 10 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
          have := mul_le_mul_of_nonneg_left exp_strip_const_le
            (by positivity : 0 ≤ ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))
          linarith

theorem norm_gammaFactor_ratio_left_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hσ1 : -(7 / 20 : ℝ) ≤ s.re) (hσ2 : s.re ≤ -(1 / 5 : ℝ)) (hs_im : s.im ≠ 0) :
    ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ ≤
      (5 / 2 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
  by_cases ht_low : |s.im| ≤ 7 / 5
  · exact (norm_gammaFactor_ratio_le_low χ hs_im (by linarith) (by linarith) ht_low).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · push Not at ht_low
    have habs_im : 7 / 5 ≤ |s.im| := ht_low.le
    have hs_eq : s = (s.re : ℂ) + s.im * I := (Complex.re_add_im s).symm
    have hpos_im : ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - s) / DirichletCharacter.gammaFactor χ s‖ =
        ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - ((s.re : ℂ) + |s.im| * I)) /
          DirichletCharacter.gammaFactor χ ((s.re : ℂ) + |s.im| * I)‖ := by
      by_cases him0 : 0 ≤ s.im
      · rw [abs_of_nonneg him0, ← hs_eq]
      · push Not at him0
        have hconj_s : ((s.re : ℂ) + |s.im| * I) = conj s := by
          rw [abs_of_neg him0]
          apply Complex.ext <;> simp
        rw [hconj_s, norm_gammaFactor_ratio_conj_symm χ hs_im]
    rw [hpos_im]
    have hbd := norm_gammaFactor_ratio_le_high_pos χ
      (σ := s.re) (t := |s.im|) hσ1 (by linarith) habs_im
    have hexp_le : Real.exp ((-s.re) * 23 / (5 * |s.im| ^ 2)) ≤ Real.exp (161 / 196 : ℝ) := by
      apply Real.exp_le_exp.mpr
      have hns : (-s.re) * 23 ≤ (7 / 20 : ℝ) * 23 := by linarith
      have hsq : 5 * (49 / 25 : ℝ) ≤ 5 * |s.im| ^ 2 := by nlinarith
      exact (div_le_div₀ (by norm_num) hns (by positivity) hsq).trans_eq (by norm_num)
    have hpow_le : (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) ≤
        ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by linarith)
    calc
      ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - ((s.re : ℂ) + |s.im| * I)) /
          DirichletCharacter.gammaFactor χ ((s.re : ℂ) + |s.im| * I)‖
        ≤ (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) *
            Real.exp ((-s.re) * 23 / (5 * |s.im| ^ 2)) * 1.026 := hbd
      _ ≤ ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) *
            (Real.exp (161 / 196 : ℝ) * 1.026) := by
          have := mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
          nlinarith
      _ ≤ (5 / 2 : ℝ) * ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re) := by
          have := mul_le_mul_of_nonneg_left exp_left_const_le
            (by positivity : 0 ≤ ((|s.im| + 5) / (2 * Real.pi)) ^ (1 / 2 - s.re))
          linarith


end GammaRatioAllT
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace GammaRatioAllT

lemma norm_mellin_strip_bounded {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (ha : MellinConvergent F (a : ℂ)) (hb : MellinConvergent F (b : ℂ)) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → MellinConvergent F s → ‖mellin F s‖ ≤ C := by
  have h1 : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ ((a : ℂ) - 1) • F x‖) (Set.Ioc 0 1) :=
    (ha.mono_set Set.Ioc_subset_Ioi_self).norm
  have hI1 : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ ((b : ℂ) - 1) • F x‖) (Set.Ioi 1) :=
    (hb.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm
  refine ⟨(∫ x in Set.Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ ((a : ℂ) - 1) • F x‖) +
    (∫ x in Set.Ioi (1 : ℝ), ‖(x : ℂ) ^ ((b : ℂ) - 1) • F x‖), ?_⟩
  intro s hsa hsb hs_conv
  let g : ℝ → ℝ := fun x =>
    if x ≤ 1 then ‖(x : ℂ) ^ ((a : ℂ) - 1) • F x‖ else ‖(x : ℂ) ^ ((b : ℂ) - 1) • F x‖
  have hmaj : ∀ x ∈ Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) • F x‖ ≤ g x := by
    intro x hx
    dsimp [g]
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    split_ifs with hx1
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpart : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  have hu1 : IntegrableOn g (Set.Ioc 0 1) :=
    h1.congr_fun (fun x hx => (ite_eq_left_iff.mpr fun h => (h hx.2).elim).symm) measurableSet_Ioc
  have hu2 : IntegrableOn g (Set.Ioi 1) :=
    hI1.congr_fun (fun x hx => (ite_eq_right_iff.mpr fun h => (not_lt_of_ge h hx).elim).symm)
      measurableSet_Ioi
  have hint_piece : IntegrableOn g (Set.Ioi 0) := by
    rw [hpart]
    exact hu1.union hu2
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), g x =
      (∫ x in Set.Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ ((a : ℂ) - 1) • F x‖) +
      (∫ x in Set.Ioi (1 : ℝ), ‖(x : ℂ) ^ ((b : ℂ) - 1) • F x‖) := by
    rw [hpart, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hu1 hu2]
    congr 1
    · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        ite_eq_left_iff.mpr fun h => (h hx.2).elim
    · exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx =>
        ite_eq_right_iff.mpr fun h => (not_lt_of_ge h hx).elim
  unfold mellin
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  exact (MeasureTheory.setIntegral_mono_on hs_conv.norm hint_piece measurableSet_Ioi hmaj).trans_eq
    hint_eq

lemma norm_completedHurwitzZetaEven₀_strip_bounded (a : UnitAddCircle)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖HurwitzZeta.completedHurwitzZetaEven₀ a s‖ ≤ C := by
  have h1 : σ₁ / 2 ≤ σ₂ / 2 := by linarith
  have ha : MellinConvergent (HurwitzZeta.hurwitzEvenFEPair a).f_modif ((σ₁ / 2 : ℝ) : ℂ) :=
    ((HurwitzZeta.hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair.hasMellin _).1
  have hb : MellinConvergent (HurwitzZeta.hurwitzEvenFEPair a).f_modif ((σ₂ / 2 : ℝ) : ℂ) :=
    ((HurwitzZeta.hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair.hasMellin _).1
  obtain ⟨C, hC⟩ := norm_mellin_strip_bounded h1 ha hb
  refine ⟨C / 2, fun s hs1 hs2 => ?_⟩
  rw [HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀, norm_div, Complex.norm_ofNat]
  have hs_conv : MellinConvergent (HurwitzZeta.hurwitzEvenFEPair a).f_modif (s / 2) :=
    ((HurwitzZeta.hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair.hasMellin _).1
  exact div_le_div_of_nonneg_right (hC (s / 2) (by simp; linarith) (by simp; linarith) hs_conv)
    two_pos.le

lemma norm_completedHurwitzZetaOdd_strip_bounded (a : UnitAddCircle)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖HurwitzZeta.completedHurwitzZetaOdd a s‖ ≤ C := by
  have h1 : (σ₁ + 1) / 2 ≤ (σ₂ + 1) / 2 := by linarith
  have ha : MellinConvergent (HurwitzZeta.hurwitzOddFEPair a).f (((σ₁ + 1) / 2 : ℝ) : ℂ) :=
    ((HurwitzZeta.isStrong_hurwitzOddFEPair a).hasMellin _).1
  have hb : MellinConvergent (HurwitzZeta.hurwitzOddFEPair a).f (((σ₂ + 1) / 2 : ℝ) : ℂ) :=
    ((HurwitzZeta.isStrong_hurwitzOddFEPair a).hasMellin _).1
  obtain ⟨C, hC⟩ := norm_mellin_strip_bounded h1 ha hb
  refine ⟨C / 2, fun s hs1 hs2 => ?_⟩
  rw [HurwitzZeta.completedHurwitzZetaOdd,
    (HurwitzZeta.isStrong_hurwitzOddFEPair a).Λ_eq, norm_div, Complex.norm_ofNat]
  have hs_conv : MellinConvergent (HurwitzZeta.hurwitzOddFEPair a).f ((s + 1) / 2) :=
    ((HurwitzZeta.isStrong_hurwitzOddFEPair a).hasMellin _).1
  exact div_le_div_of_nonneg_right
    (hC ((s + 1) / 2) (by simp; linarith) (by simp; linarith) hs_conv) two_pos.le

lemma norm_completedLFunction_strip_bounded {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → 1 ≤ |s.im| →
      ‖DirichletCharacter.completedLFunction χ s‖ ≤ C := by
  have heven : ∀ j : ZMod q, ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ C :=
    fun j => norm_completedHurwitzZetaEven₀_strip_bounded _ hσ
  have hodd : ∀ j : ZMod q, ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ C :=
    fun j => norm_completedHurwitzZetaOdd_strip_bounded _ hσ
  choose Ce hCe using heven
  choose Co hCo using hodd
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let Q : ℝ := max ((q : ℝ) ^ (-σ₁)) ((q : ℝ) ^ (-σ₂))
  let Csum : ℝ := Q * (∑ j : ZMod q, max 0 (Ce j)) + Q * (∑ j : ZMod q, max 0 (Co j)) + Q + Q * q
  refine ⟨Csum, fun s hs1 hs2 him => ?_⟩
  have hq_norm : ‖(q : ℂ) ^ (-s)‖ ≤ Q := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    simp only [Complex.neg_re]
    have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
  have h1s : 1 ≤ ‖(1 : ℂ) - s‖ := by
    have h0 := Complex.abs_im_le_norm ((1 : ℂ) - s)
    have him1 : |(1 - s).im| = |s.im| := by simp [abs_neg]
    linarith
  have hs_n : 1 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  change ‖ZMod.completedLFunction (χ : ZMod q → ℂ) s‖ ≤ Csum
  rw [ZMod.completedLFunction_eq (χ : ZMod q → ℂ) s]
  have hn0 : ‖ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s‖ ≤
      Q * (∑ j : ZMod q, max 0 (Ce j)) + Q * (∑ j : ZMod q, max 0 (Co j)) := by
    rw [ZMod.completedLFunction₀]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul hq_norm ?_ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
        ((hCe j s hs1 hs2).trans (le_max_right 0 _))
    · rw [norm_mul]
      refine mul_le_mul hq_norm ?_ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
        ((hCo j s hs1 hs2).trans (le_max_right 0 _))
  have ht1 : ‖(q : ℂ) ^ (-s) * χ 0 / s‖ ≤ Q := by
    rw [norm_div, norm_mul]
    have hnum : ‖(q : ℂ) ^ (-s)‖ * ‖χ 0‖ ≤ Q * 1 :=
      mul_le_mul hq_norm (χ.norm_le_one 0) (norm_nonneg _) (by positivity)
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hs_n).trans_eq (by ring)
  have ht2 : ‖(q : ℂ) ^ (-s) * (∑ j : ZMod q, χ j) / (1 - s)‖ ≤ Q * q := by
    rw [norm_div, norm_mul]
    have hsum : ‖∑ j : ZMod q, χ j‖ ≤ (q : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : ZMod q, ‖χ j‖ ≤ ∑ _j : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun j _ => χ.norm_le_one j
        _ = (q : ℝ) := by simp [ZMod.card]
    have hnum : ‖(q : ℂ) ^ (-s)‖ * ‖∑ j : ZMod q, χ j‖ ≤ Q * q :=
      mul_le_mul hq_norm hsum (norm_nonneg _) (by positivity)
    exact (div_le_div₀ (by positivity) hnum (by norm_num) h1s).trans_eq (by ring)
  have htri : ‖ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s - (q : ℂ) ^ (-s) * χ 0 / s -
      (q : ℂ) ^ (-s) * (∑ j : ZMod q, χ j) / (1 - s)‖ ≤
      ‖ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s‖ + ‖(q : ℂ) ^ (-s) * χ 0 / s‖ +
      ‖(q : ℂ) ^ (-s) * (∑ j : ZMod q, χ j) / (1 - s)‖ := by
    have s1 := norm_sub_le (ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s - (q : ℂ) ^ (-s) * χ 0 / s)
      ((q : ℂ) ^ (-s) * (∑ j : ZMod q, χ j) / (1 - s))
    have s2 := norm_sub_le (ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s) ((q : ℂ) ^ (-s) * χ 0 / s)
    linarith
  linarith [htri, hn0, ht1, ht2]

lemma norm_Gammaℝ_inv_strip_le {σ₁ σ₂ : ℝ} (hσ1 : -(1 : ℝ) ≤ σ₁) (hσ2 : σ₂ ≤ 3) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ s)⁻¹‖ ≤ C * Real.exp (A * |s.im|) := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hGbound : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 5 / 2 → ‖Complex.Gamma w‖ ≤
      Real.Gamma (1 / 4) + Real.Gamma (5 / 2) := by
    intro w hw1 hw2
    have hw0 : 0 < w.re := by linarith
    rw [Complex.Gamma_eq_integral hw0]
    have hI1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (1 / 4 - 1 : ℝ)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        (Complex.GammaIntegral_convergent (s := (1 / 4 : ℂ)) (by norm_num)).norm
        (fun x hx => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            Complex.norm_cpow_eq_rpow_re_of_pos hx]
          simp) measurableSet_Ioi
    have hI2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (5 / 2 - 1 : ℝ)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        (Complex.GammaIntegral_convergent (s := (5 / 2 : ℂ)) (by norm_num)).norm
        (fun x hx => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            Complex.norm_cpow_eq_rpow_re_of_pos hx]
          simp) measurableSet_Ioi
    have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) * (x ^ (1 / 4 - 1 : ℝ) + x ^ (5 / 2 - 1 : ℝ)))
        (Set.Ioi 0) :=
      (hI1.add hI2).congr_fun (fun x _ => by simp only [Pi.add_apply, mul_add]) measurableSet_Ioi
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (MeasureTheory.setIntegral_mono_on (Complex.GammaIntegral_convergent hw0).norm hi
      measurableSet_Ioi fun x hx => ?_).trans_eq ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      by_cases hx1 : x ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
    · have hmul : (fun x : ℝ => Real.exp (-x) * (x ^ (1 / 4 - 1 : ℝ) + x ^ (5 / 2 - 1 : ℝ))) =
          (fun x : ℝ => Real.exp (-x) * x ^ (1 / 4 - 1 : ℝ) + Real.exp (-x) * x ^ (5 / 2 - 1 : ℝ)) := by
        ext x; ring
      rw [hmul, MeasureTheory.integral_add hI1 hI2,
        ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 4),
        ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 2)]
  let M_G : ℝ := max 0 (Real.Gamma (1 / 4) + Real.Gamma (5 / 2))
  let P_bd : ℝ := max (Real.pi ^ (σ₂ / 2)) (Real.pi ^ (σ₁ / 2))
  refine ⟨P_bd * (3 * M_G / Real.pi), Real.pi / 2, by positivity, by positivity, ?_⟩
  intro s hs1 hs2 him
  rw [Complex.Gammaℝ_def, mul_inv]
  have hpi_norm : ‖((Real.pi : ℂ) ^ (-s / 2))⁻¹‖ ≤ P_bd := by
    rw [← Complex.cpow_neg, Complex.norm_cpow_eq_rpow_re_of_pos hpi0]
    simp only [Complex.neg_re, Complex.div_ofNat_re]
    exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
      (by linarith))
  have hinv_gamma : ‖(Complex.Gamma (s / 2))⁻¹‖ ≤ 3 * M_G / Real.pi * Real.exp (Real.pi / 2 * |s.im|) := by
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := by
      intro h
      rw [Complex.sin_eq_zero_iff] at h
      rcases h with ⟨k, hk⟩
      have h0 := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im,
        zero_mul, add_zero, Complex.intCast_im, Complex.intCast_re] at h0
      have : s.im = 0 := by nlinarith [Real.pi_pos]
      rw [this, abs_zero] at him; linarith
    have h1s : Complex.Gamma (1 - s / 2) ≠ 0 := by
      intro h0
      have hr := Complex.Gamma_mul_Gamma_one_sub (s / 2)
      rw [h0, mul_zero] at hr
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hsin_ne hr.symm
    have hinv_eq : (Complex.Gamma (s / 2))⁻¹ =
        Complex.Gamma (1 - s / 2) * Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ) := by
      have hr := Complex.Gamma_mul_Gamma_one_sub (s / 2)
      rw [eq_div_of_mul_eq h1s hr]
      field_simp
    have hG_norm : ‖Complex.Gamma (1 - s / 2)‖ ≤ 3 * M_G := by
      by_cases hre : 1 / 4 ≤ (1 - s / 2).re
      · exact (hGbound _ hre (by simp; linarith)).trans
          (le_trans (le_max_right 0 _) (by linarith [le_max_left 0 (Real.Gamma (1/4) + Real.Gamma (5/2))]))
      · have hre_gt : 1 / 4 ≤ (1 - s / 2 + 1).re := by
          simp at hre ⊢; linarith
        have hre_le : (1 - s / 2 + 1).re ≤ 5 / 2 := by simp; linarith
        have hnz : 1 - s / 2 ≠ 0 := fun h0 => by
          have := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, Complex.zero_im, zero_sub,
            neg_eq_zero] at this
          have : s.im = 0 := by linarith
          rw [this, abs_zero] at him; linarith
        have hadd := Complex.Gamma_add_one (1 - s / 2) hnz
        rw [show Complex.Gamma (1 - s / 2) = Complex.Gamma (1 - s / 2 + 1) / (1 - s / 2) from
          (eq_div_iff hnz).mpr (by rw [mul_comm]; exact hadd.symm), norm_div]
        have hden : 1 / 2 ≤ ‖1 - s / 2‖ := by
          have h0 := Complex.abs_im_le_norm (1 - s / 2)
          simp only [Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, zero_sub, abs_neg,
            abs_div, Nat.abs_ofNat] at h0
          linarith
        have hG1 := (hGbound _ hre_gt hre_le).trans (le_max_right 0 _)
        have hM_nonneg : 0 ≤ M_G := le_max_left 0 _
        have hdiv : ‖Complex.Gamma (1 - s / 2 + 1)‖ / ‖1 - s / 2‖ ≤ M_G / (1 / 2) :=
          div_le_div₀ hM_nonneg hG1 (by norm_num) hden
        linarith
    have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * (s / 2))‖ ≤ Real.exp (Real.pi / 2 * |s.im|) := by
      have h1 := norm_sin_le_cosh_im ((Real.pi : ℂ) * (s / 2))
      have him_eq : ((Real.pi : ℂ) * (s / 2)).im = Real.pi * s.im / 2 := by
        simp [Complex.mul_im, Complex.div_ofNat_im]; ring
      rw [him_eq, ← Real.cosh_abs] at h1
      have h2 : Real.cosh |Real.pi * s.im / 2| ≤ Real.exp |Real.pi * s.im / 2| := by
        rw [Real.cosh_eq]
        have hneg : Real.exp (-|Real.pi * s.im / 2|) ≤ Real.exp |Real.pi * s.im / 2| :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg (Real.pi * s.im / 2)])
        linarith
      refine h1.trans (h2.trans_eq ?_)
      congr 1
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hinv_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      ‖Complex.Gamma (1 - s / 2)‖ * ‖Complex.sin ((Real.pi : ℂ) * (s / 2))‖ / Real.pi
        ≤ (3 * M_G) * Real.exp (Real.pi / 2 * |s.im|) / Real.pi := by gcongr
      _ = 3 * M_G / Real.pi * Real.exp (Real.pi / 2 * |s.im|) := by ring
  rw [norm_mul]
  exact (mul_le_mul hpi_norm hinv_gamma (norm_nonneg _) (by positivity)).trans_eq (by ring)


end GammaRatioAllT
end Conjectures.Goldbach.GmDirichletZeroCountAux
