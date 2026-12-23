import Conjectures.CenterManuscripts.FujiiOriginalFailure.ContourBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set MeasureTheory
private abbrev gaussianIntegralRpow := @integral_rpow_mul_exp_neg_mul_rpow
open Complex
open scoped Topology
namespace Fujii

private lemma circle_box {σ t : ℝ} (hσ : σ ∈ Icc (5/16) (11/16)) {z : ℂ}
    (hz : z ∈ Metric.closedBall (vertical σ t) (1/16)) :
    z.re ∈ Icc (1/4) (3/4) ∧ 1 + |t| ≤ 2 * (1 + |z.im|) := by
  have hd := mem_closedBall_iff_norm.mp hz
  have hr := (Complex.abs_re_le_norm (z - vertical σ t)).trans hd
  have hi := (Complex.abs_im_le_norm (z - vertical σ t)).trans hd
  simp only [sub_re, vertical_re, sub_im, vertical_im] at hr hi
  obtain ⟨h₁, h₂⟩ := abs_le.mp hr
  have ht : |t| ≤ |z.im| + |z.im - t| := by
    simpa only [sub_sub_cancel] using abs_sub (z.im) (z.im - t)
  exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by linarith [abs_nonneg z.im]⟩



theorem mellinSymbol_iteratedDeriv_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀)
    (hr₀ : 0 < r₀) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ σ ∈ Icc (5/16 : ℝ) (11/16), ∀ t : ℝ,
      ‖iteratedDeriv n (mellinSymbol a r) (vertical σ t)‖ ≤ C / (1 + |t|)^3 := by
  obtain ⟨B, hB, hb⟩ := mellinSymbol_polyBound_box (a₁ := a₁) (r₁ := r₁)
    (l := 1/4) (b := 3/4) ha₀ hr₀ (by norm_num) 3
  refine ⟨(n.factorial : ℝ) * (8 * B) / (1/16 : ℝ)^n, by positivity, ?_⟩
  intro a ha r hr σ hσ t
  have hdisc := (analyticOnNhd_mellinSymbol (ha₀.trans_le ha.1) r).differentiableOn.diffContOnCl_ball
    (c := vertical σ t) (R := 1/16) (fun z hz ↦ by
      change 0 < z.re
      exact lt_of_lt_of_le (by norm_num) (circle_box hσ hz).1.1)
  have hc (z : ℂ) (hz : z ∈ Metric.sphere (vertical σ t) (1/16)) :
      ‖mellinSymbol a r z‖ ≤ 8 * B / (1 + |t|)^3 := by
    obtain ⟨hre, him⟩ := circle_box hσ (Metric.sphere_subset_closedBall hz)
    have hv : vertical z.re z.im = z := Complex.re_add_im z
    have bound := hb a ha r hr z.re hre z.im
    rw [hv] at bound
    apply bound.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      B * (1 + |t|)^3 ≤ B * (2 * (1 + |z.im|))^3 := by gcongr
      _ = 8 * B * (1 + |z.im|)^3 := by ring
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hdisc hc).trans_eq
    (by ring)

private lemma analyticAt_symbol_iterate {a : ℝ} (ha : 0 < a) (r : ℝ) {z : ℂ}
    (hz : 0 < z.re) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n (mellinSymbol a r)) z := by
  induction n with
  | zero => simpa using analyticOnNhd_mellinSymbol ha r z hz
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma hasDerivAt_vertical_restrict {f : ℂ → ℂ} {d : ℂ} {σ t : ℝ}
    (hf : HasDerivAt f d (vertical σ t)) :
    HasDerivAt (fun x : ℝ ↦ f (vertical x t)) d σ := by
  have ht : HasDerivAt (fun z : ℂ ↦ z + (t : ℂ) * I) 1 (σ : ℂ) :=
    (hasDerivAt_id' (σ : ℂ)).add_const _
  have hc : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * I)) d (σ : ℂ) := by
    simpa only [Function.comp_def, mul_one] using hf.comp (σ : ℂ) ht
  exact hc.comp_ofReal


theorem hasDerivAt_mellinSymbol_horizontal {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (r t : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ iteratedDeriv n (mellinSymbol a r) (vertical x t))
      (iteratedDeriv (n+1) (mellinSymbol a r) (vertical σ t)) σ := by
  apply hasDerivAt_vertical_restrict
  rw [iteratedDeriv_succ]
  exact (analyticAt_symbol_iterate ha r (by simpa only [vertical_re] using hσ) n).differentiableAt.hasDerivAt


theorem hasDerivAt_mellinSymbol_shift {a c u : ℝ} (ha : 0 < a) (hu : u < c)
    (r t : ℝ) (n : ℕ) :
    HasDerivAt (fun v : ℝ ↦ iteratedDeriv n (mellinSymbol a r) (vertical (c-v) t))
      (-iteratedDeriv (n+1) (mellinSymbol a r) (vertical (c-u) t)) u := by
  simpa [Function.comp_def] using
    (hasDerivAt_mellinSymbol_horizontal ha (sub_pos.mpr hu) r t n).scomp u ((hasDerivAt_id' u).const_sub c)


def zeroWaveSigmaTerm (n : ℕ) (a r σ y : ℝ) (ρ : StripZero) : ℂ :=
  (zeroMultiplicity ρ : ℂ) * iteratedDeriv n (mellinSymbol a r) (vertical σ ρ.val.im) *
    Complex.exp (I * (ρ.val.im : ℂ) * (y : ℂ))

private lemma wave_zero (a r σ y : ℝ) :
    (∑' ρ, zeroWaveSigmaTerm 0 a r σ y ρ) = zeroWave a r σ y := by
  simp only [zeroWaveSigmaTerm, zeroWave, iteratedDeriv_zero]



theorem zeroWaveSigmaTerm_norm_le_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
    ∀ σ ∈ Icc (5/16 : ℝ) (11/16), ∀ y : ℝ, ∀ ρ : StripZero,
      ‖zeroWaveSigmaTerm n a r σ y ρ‖ ≤ C * ((zeroMultiplicity ρ : ℝ) / (1 + |ρ.val.im|)^3) := by
  obtain ⟨C, hC, hb⟩ := mellinSymbol_iteratedDeriv_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ n
  refine ⟨C, hC, fun a ha r hr σ hσ y ρ ↦ ?_⟩
  simp only [zeroWaveSigmaTerm, norm_mul, Complex.norm_natCast, norm_zeroPhase, mul_one]
  exact (mul_le_mul_of_nonneg_left (hb a ha r hr σ hσ _) (Nat.cast_nonneg _)).trans_eq (by ring)


theorem zeroWaveSigmaTerm_norm_summable (hRH : RH4) {a r σ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hσ : σ ∈ Icc (5/16) (11/16)) (n : ℕ) (y : ℝ) :
    Summable (fun ρ ↦ ‖zeroWaveSigmaTerm n a r σ y ρ‖) := by
  obtain ⟨C, _, hb⟩ := zeroWaveSigmaTerm_norm_le_box (a₁ := a) (r₁ := r) ha hr n
  exact ((betaZero_weight_summable hRH).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (hb a ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩ σ hσ y)


theorem hasDerivAt_zeroWaveSigmaSeries (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hσ : σ ∈ Ioo (5/16) (11/16)) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' ρ, zeroWaveSigmaTerm n a r x y ρ)
      (∑' ρ, zeroWaveSigmaTerm (n+1) a r σ y ρ) σ := by
  obtain ⟨C, _, hb⟩ := zeroWaveSigmaTerm_norm_le_box (a₁ := a) (r₁ := r) ha hr (n+1)
  apply hasDerivAt_tsum_of_isPreconnected (g := fun ρ x ↦ zeroWaveSigmaTerm n a r x y ρ)
    (g' := fun ρ x ↦ zeroWaveSigmaTerm (n+1) a r x y ρ) ((betaZero_weight_summable hRH).mul_left C)
    isOpen_Ioo isPreconnected_Ioo _ _ hσ _ hσ
  · intro ρ x hx
    exact ((hasDerivAt_mellinSymbol_horizontal ha (lt_trans (by norm_num) hx.1) r ρ.val.im n).const_mul
      (zeroMultiplicity ρ : ℂ)).mul_const _
  · intro ρ x hx
    exact hb a ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩ x ⟨hx.1.le, hx.2.le⟩ y ρ
  · exact (zeroWaveSigmaTerm_norm_summable hRH ha hr ⟨hσ.1.le, hσ.2.le⟩ n y).of_norm


theorem hasDerivAt_zeroWave_sigma (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hσ : σ ∈ Ioo (5/16) (11/16)) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ zeroWave a r x y) (∑' ρ, zeroWaveSigmaTerm 1 a r σ y ρ) σ := by
  simpa only [wave_zero] using hasDerivAt_zeroWaveSigmaSeries hRH ha hr hσ 0 y



theorem iteratedDeriv_zeroWave_sigma_eq_tsum (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hσ : σ ∈ Ioo (5/16) (11/16)) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ zeroWave a r x y) σ = ∑' ρ, zeroWaveSigmaTerm n a r σ y ρ := by
  induction n generalizing σ with
  | zero => simp only [iteratedDeriv_zero, wave_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv n (fun x : ℝ ↦ zeroWave a r x y) =ᶠ[𝓝 σ]
        (fun x ↦ ∑' ρ, zeroWaveSigmaTerm n a r x y ρ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hσ] with x hx using ih hx
    exact h.deriv_eq.trans (hasDerivAt_zeroWaveSigmaSeries hRH ha hr hσ n y).deriv


theorem zeroWaveSigmaSeries_norm_le_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ σ ∈ Icc (5/16 : ℝ) (11/16), ∀ y : ℝ,
      ‖∑' ρ, zeroWaveSigmaTerm n a r σ y ρ‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := zeroWaveSigmaTerm_norm_le_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ n
  let W (ρ : StripZero) := C * ((zeroMultiplicity ρ : ℝ) / (1 + |ρ.val.im|)^3)
  refine ⟨∑' ρ, W ρ, tsum_nonneg (fun ρ ↦ by dsimp [W]; positivity), ?_⟩
  intro a ha r hr σ hσ y
  have h := zeroWaveSigmaTerm_norm_summable hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hσ n y
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (hb a ha r hr σ hσ y)
    ((betaZero_weight_summable hRH).mul_left C))

private lemma horizontal_linear_error {f g h : ℝ → ℂ} {c u K : ℝ} (hu : 0 ≤ u)
    (hf : ∀ v ∈ Icc 0 u, HasDerivAt f (g (c-v)) (c-v))
    (hg : ∀ v ∈ Icc 0 u, HasDerivAt g (h (c-v)) (c-v))
    (hb : ∀ v ∈ Icc 0 u, ‖h (c-v)‖ ≤ K) :
    ‖f (c-u) - (f c - (u : ℂ) * g c)‖ ≤ K * u^2 := by
  let P (v : ℝ) : ℂ := f (c-v) + ((v-u : ℝ) : ℂ) * g (c-v)
  have hP (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivWithinAt P (((u-v : ℝ) : ℂ) * h (c-v)) (Icc 0 u) v := by
    have ht := (hasDerivAt_id' v).const_sub c
    have hf' : HasDerivAt (fun x : ℝ ↦ f (c-x)) (-g (c-v)) v := by
      simpa only [Function.comp_def, neg_smul, one_smul] using (hf v hv).scomp v ht
    have hg' : HasDerivAt (fun x : ℝ ↦ g (c-x)) (-h (c-v)) v := by
      simpa only [Function.comp_def, neg_smul, one_smul] using (hg v hv).scomp v ht
    have hx : HasDerivAt (fun x : ℝ ↦ ((x-u : ℝ) : ℂ)) 1 v := by
      simpa only [ofReal_one] using ((hasDerivAt_id' v).sub_const u).ofReal_comp
    convert (hf'.add (hx.mul hg')).hasDerivWithinAt using 1
    push_cast
    ring
  have bound (v : ℝ) (hv : v ∈ Ico 0 u) : ‖((u-v : ℝ) : ℂ) * h (c-v)‖ ≤ u * K := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.2.le)]
    exact mul_le_mul (sub_le_self _ hv.1) (hb v ⟨hv.1, hv.2.le⟩) (norm_nonneg _) hu
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hP bound u (right_mem_Icc.mpr hu)
  simpa [P, sub_eq_add_neg, pow_two, mul_assoc, mul_comm, mul_left_comm] using hm

private lemma center_strip {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1/8)) :
    1/2-u ∈ Ioo (5/16 : ℝ) (11/16) := ⟨by linarith [hu.2], by linarith [hu.1]⟩


theorem mellinSymbol_zeroTaylor_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
    ∀ u ∈ Icc (0 : ℝ) (1/8), ∀ t : ℝ,
      ‖mellinSymbol a r (vertical (1/2-u) t) - (mellinSymbol a r (vertical (1/2) t) -
        (u : ℂ) * deriv (mellinSymbol a r) (vertical (1/2) t))‖ ≤ (C / (1+|t|)^3) * u^2 := by
  obtain ⟨C, hC, hb⟩ := mellinSymbol_iteratedDeriv_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ 2
  refine ⟨C, hC, fun a ha r hr u hu t ↦ ?_⟩
  have hs (v : ℝ) (hv : v ∈ Icc 0 u) := center_strip (show v ∈ Icc (0 : ℝ) (1/8) from ⟨hv.1, hv.2.trans hu.2⟩)
  apply horizontal_linear_error (c := (1/2 : ℝ)) (u := u) (K := C/(1+|t|)^3)
    (f := fun x : ℝ ↦ mellinSymbol a r (vertical x t))
    (g := fun x : ℝ ↦ deriv (mellinSymbol a r) (vertical x t))
    (h := fun x : ℝ ↦ iteratedDeriv 2 (mellinSymbol a r) (vertical x t)) hu.1
  · intro v hv
    simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_mellinSymbol_horizontal (ha₀.trans_le ha.1) (lt_trans (by norm_num) (hs v hv).1) r t 0
  · intro v hv
    simpa only [iteratedDeriv_one] using
      hasDerivAt_mellinSymbol_horizontal (ha₀.trans_le ha.1) (lt_trans (by norm_num) (hs v hv).1) r t 1
  · intro v hv
    exact hb a ha r hr _ ⟨(hs v hv).1.le, (hs v hv).2.le⟩ t


theorem zeroWave_taylor_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
    ∀ u ∈ Icc (0 : ℝ) (1/8), ∀ y : ℝ,
      ‖zeroWave a r (1/2-u) y - (zeroWave a r (1/2) y -
        (u : ℂ) * deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2))‖ ≤ C * u^2 := by
  obtain ⟨C, hC, hb⟩ := zeroWaveSigmaSeries_norm_le_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀ 2
  refine ⟨C, hC, fun a ha r hr u hu y ↦ ?_⟩
  have ha' := ha₀.trans_le ha.1
  have hr' := hr₀.trans_le hr.1
  have hc : (1/2 : ℝ) ∈ Ioo (5/16) (11/16) := by constructor <;> norm_num
  rw [(hasDerivAt_zeroWave_sigma hRH ha' hr' hc y).deriv]
  have hs (v : ℝ) (hv : v ∈ Icc 0 u) := center_strip (show v ∈ Icc (0 : ℝ) (1/8) from ⟨hv.1, hv.2.trans hu.2⟩)
  apply horizontal_linear_error (c := (1/2 : ℝ)) (u := u) (K := C) (f := fun x ↦ zeroWave a r x y)
    (g := fun x ↦ ∑' ρ, zeroWaveSigmaTerm 1 a r x y ρ)
    (h := fun x ↦ ∑' ρ, zeroWaveSigmaTerm 2 a r x y ρ) hu.1
  · exact fun v hv ↦ hasDerivAt_zeroWave_sigma hRH ha' hr' (hs v hv) y
  · exact fun v hv ↦ hasDerivAt_zeroWaveSigmaSeries hRH ha' hr' (hs v hv) 1 y
  · exact fun v hv ↦ hb a ha r hr _ ⟨(hs v hv).1.le, (hs v hv).2.le⟩ y


private lemma laplace_nat_moment {y : ℝ} (hy : 0 < y) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(u*y)) * u^n) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), Real.exp (-(u*y)) * u^n) = (n.factorial : ℝ) / y^(n+1) := by
  have hn : (-1 : ℝ) < n := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have he : (fun u : ℝ ↦ Real.exp (-(u*y)) * u^n) =
      (fun u : ℝ ↦ u^(n : ℝ) * Real.exp (-y * u^(1 : ℝ))) := by
    funext u
    rw [Real.rpow_natCast, Real.rpow_one, neg_mul, mul_comm y u, mul_comm (Real.exp _) _]
  rw [he]
  refine ⟨integrableOn_rpow_mul_exp_neg_mul_rpow hn zero_lt_one hy, ?_⟩
  rw [gaussianIntegralRpow zero_lt_one hn hy]
  simp only [div_one, mul_one]
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg hy.le, ← Nat.cast_succ, Real.rpow_natCast]
  change (y^(n+1))⁻¹ * (n.factorial : ℝ) = _
  rw [div_eq_mul_inv, mul_comm]



private lemma cutoff_taylor_error {F : ℝ → ℂ} {A B : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ u ∈ Icc (0 : ℝ) (1/8), ‖F u - (A - (u : ℂ) * B)‖ ≤ K * u^2)
    {u : ℝ} (hu : 0 < u) :
    ‖(Ioc (0 : ℝ) (1/8)).indicator F u - (A - (u : ℂ) * B)‖ ≤
      (K + 64 * ‖A‖ + 8 * ‖B‖) * u^2 := by
  by_cases hs : u ∈ Ioc (0 : ℝ) (1/8)
  · rw [indicator_of_mem hs]
    exact (hT u ⟨hu.le, hs.2⟩).trans (mul_le_mul_of_nonneg_right
      (by linarith only [norm_nonneg A, norm_nonneg B]) (sq_nonneg u))
  · have he : 0 ≤ 8*u-1 := by
      have hcut : 1/8 < u := lt_of_not_ge (fun h ↦ hs ⟨hu, h⟩)
      linarith
    have h₀ : 1 ≤ 64*u^2 := by nlinarith only [mul_nonneg he (show 0 ≤ 8*u+1 by linarith)]
    have h₁ : u ≤ 8*u^2 := by nlinarith only [mul_nonneg hu.le he]
    rw [indicator_of_notMem hs, zero_sub, norm_neg]
    calc
      ‖A - (u : ℂ) * B‖ ≤ ‖A‖ + u * ‖B‖ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] using
          norm_sub_le A ((u : ℂ) * B)
      _ ≤ (64*u^2)*‖A‖ + (8*u^2)*‖B‖ := by
        simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right h₀ (norm_nonneg A))
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg B))
      _ ≤ _ := by nlinarith only [mul_nonneg hK (sq_nonneg u)]



private lemma truncated_laplace_taylor {F : ℝ → ℂ} {A B : ℂ} {K y : ℝ} (hy : 0 < y)
    (hK : 0 ≤ K) (hF : ContinuousOn F (Icc (0 : ℝ) (1/8)))
    (hT : ∀ u ∈ Icc (0 : ℝ) (1/8), ‖F u - (A - (u : ℂ) * B)‖ ≤ K * u^2) :
    ‖(y : ℂ) * (∫ u in (0 : ℝ)..(1/8), (Real.exp (-(u*y)) : ℂ) * F u) -
      (A - B / (y : ℂ))‖ ≤ 2 * (K + 64 * ‖A‖ + 8 * ‖B‖) / y^2 := by
  let e (u : ℝ) := Real.exp (-(u*y))
  let S := Ioc (0 : ℝ) (1/8)
  let G := S.indicator (fun u ↦ (e u : ℂ) * F u)
  let P (u : ℝ) := (e u : ℂ) * A
  let Q (u : ℝ) := ((e u * u : ℝ) : ℂ) * B
  let D := K + 64 * ‖A‖ + 8 * ‖B‖
  let V : ℂ := ∫ u in (0 : ℝ)..(1/8), (e u : ℂ) * F u
  have hG : IntegrableOn G (Ioi 0) := by
    have hc : Continuous (fun u ↦ (e u : ℂ)) := by dsimp [e]; fun_prop
    exact (((hc.continuousOn.mul hF).integrableOn_Icc (μ := volume)).mono_set
      Ioc_subset_Icc_self |>.integrable_indicator measurableSet_Ioc).integrableOn
  have hcut : (∫ u in Ioi (0 : ℝ), G u) = V := by
    dsimp only [G, S, V]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le (by norm_num)]
  have h₀ : IntegrableOn e (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), e u) = 1/y := by
    simpa [e] using laplace_nat_moment hy 0
  have h₁ : IntegrableOn (fun u ↦ e u * u) (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), e u * u) = 1/y^2 := by
    simpa [e, Nat.factorial] using laplace_nat_moment hy 1
  have h₂ : IntegrableOn (fun u ↦ e u * u^2) (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), e u * u^2) = 2/y^3 := by
    simpa [e, Nat.factorial] using laplace_nat_moment hy 2
  have hP : IntegrableOn P (Ioi 0) := (h₀.1.ofReal (𝕜 := ℂ)).mul_const A
  have hQ : IntegrableOn Q (Ioi 0) := (h₁.1.ofReal (𝕜 := ℂ)).mul_const B
  have hPi : (∫ u in Ioi (0 : ℝ), P u) = ((1/y : ℝ) : ℂ) * A := by
    dsimp only [P]; rw [integral_mul_const, integral_complex_ofReal (f := e), h₀.2]
  have hQi : (∫ u in Ioi (0 : ℝ), Q u) = ((1/y^2 : ℝ) : ℂ) * B := by
    dsimp only [Q]; rw [integral_mul_const, integral_complex_ofReal (f := fun u ↦ e u * u), h₁.2]
  have hb (u : ℝ) (hu : 0 < u) : ‖G u - (P u - Q u)‖ ≤ D * (e u * u^2) := by
    have heq : G u - (P u - Q u) = (e u : ℂ) * (S.indicator F u - (A - (u : ℂ) * B)) := by
      by_cases hs : u ∈ S <;> simp [G, P, Q, hs] <;> ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (cutoff_taylor_error hK hT hu) (Real.exp_pos _).le).trans_eq
      (by dsimp only [D]; ring)
  have hN := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u ↦ G u - (P u - Q u)) (h₂.1.const_mul D)
    ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono hb)
  have hPQ : IntegrableOn (fun u ↦ P u - Q u) (Ioi 0) := hP.sub hQ
  rw [integral_sub hG hPQ, integral_sub hP hQ, hcut, hPi, hQi,
    integral_const_mul, h₂.2] at hN
  change ‖(y : ℂ) * V - (A - B / (y : ℂ))‖ ≤ 2*D/y^2
  have hscale : (y : ℂ) * V - (A - B/(y : ℂ)) =
      (y : ℂ) * (V - (((1/y : ℝ) : ℂ)*A - ((1/y^2 : ℝ) : ℂ)*B)) := by
    push_cast
    field_simp [hy.ne']
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  exact (mul_le_mul_of_nonneg_left hN hy.le).trans_eq (by field_simp)



theorem mellinSymbol_zeroLaplace_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ t : ℝ, ∀ y : ℝ, 0 < y →
      ‖(y : ℂ) * (∫ u in (0 : ℝ)..(1/8), (Real.exp (-(u*y)) : ℂ) *
        mellinSymbol a r (vertical (1/2-u) t)) - (mellinSymbol a r (vertical (1/2) t) -
        deriv (mellinSymbol a r) (vertical (1/2) t) / (y : ℂ))‖ ≤ (C / (1+|t|)^3) / y^2 := by
  obtain ⟨K, hK, hT⟩ := mellinSymbol_zeroTaylor_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀
  obtain ⟨B₀, hB₀, b₀⟩ := mellinSymbol_iteratedDeriv_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ 0
  obtain ⟨B₁, hB₁, b₁⟩ := mellinSymbol_iteratedDeriv_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ 1
  refine ⟨2*(K + 64*B₀ + 8*B₁), by positivity, ?_⟩
  intro a ha r hr t y hy
  have hc : (1/2 : ℝ) ∈ Icc (5/16) (11/16) := by constructor <;> norm_num
  have h₀ : ‖mellinSymbol a r (vertical (1/2) t)‖ ≤ B₀ / (1+|t|)^3 := by
    simpa only [iteratedDeriv_zero] using b₀ a ha r hr _ hc t
  have h₁ : ‖deriv (mellinSymbol a r) (vertical (1/2) t)‖ ≤ B₁ / (1+|t|)^3 := by
    simpa only [iteratedDeriv_one] using b₁ a ha r hr _ hc t
  have hcont : ContinuousOn (fun u : ℝ ↦ mellinSymbol a r (vertical (1/2-u) t)) (Icc 0 (1/8)) := by
    intro u hu
    simpa only [iteratedDeriv_zero] using (hasDerivAt_mellinSymbol_shift (ha₀.trans_le ha.1)
      (show u < 1/2 by linarith only [hu.2]) r t 0).continuousAt.continuousWithinAt
  apply (truncated_laplace_taylor hy (show 0 ≤ K/(1+|t|)^3 by positivity) hcont
    (fun u hu ↦ hT a ha r hr u hu t)).trans
  calc
    _ ≤ 2 * (K/(1+|t|)^3 + 64*(B₀/(1+|t|)^3) + 8*(B₁/(1+|t|)^3)) / y^2 := by gcongr
    _ = _ := by ring



theorem zeroWave_laplace_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 < y →
      ‖(y : ℂ) * (∫ u in (0 : ℝ)..(1/8), (Real.exp (-(u*y)) : ℂ) * zeroWave a r (1/2-u) y) -
        (zeroWave a r (1/2) y - deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2) / (y : ℂ))‖ ≤
        C / y^2 := by
  obtain ⟨K, hK, hT⟩ := zeroWave_taylor_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀
  obtain ⟨B₀, hB₀, b₀⟩ := zeroWaveSigmaSeries_norm_le_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀ 0
  obtain ⟨B₁, hB₁, b₁⟩ := zeroWaveSigmaSeries_norm_le_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀ 1
  refine ⟨2*(K + 64*B₀ + 8*B₁), by positivity, ?_⟩
  intro a ha r hr y hy
  have hc : (1/2 : ℝ) ∈ Ioo (5/16) (11/16) := by constructor <;> norm_num
  have h₀ : ‖zeroWave a r (1/2) y‖ ≤ B₀ := by
    simpa only [wave_zero] using b₀ a ha r hr _ ⟨hc.1.le, hc.2.le⟩ y
  have h₁ : ‖deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2)‖ ≤ B₁ := by
    rw [(hasDerivAt_zeroWave_sigma hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hc y).deriv]
    exact b₁ a ha r hr _ ⟨hc.1.le, hc.2.le⟩ y
  have hcont : ContinuousOn (fun u : ℝ ↦ zeroWave a r (1/2-u) y) (Icc 0 (1/8)) := by
    intro u hu
    exact ((hasDerivAt_zeroWave_sigma hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1)
      (center_strip hu) y).continuousAt.comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  exact (truncated_laplace_taylor hy hK hcont (fun u hu ↦ hT a ha r hr u hu y)).trans (by gcongr)



theorem shiftedResidues_laplace_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 < y →
      ‖((y * Real.exp (-y/2) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..(1/8), ∑' ρ, shiftedResidue a r u y ρ) -
        (-zeroWave a r (1/2) y + deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2) / (y : ℂ))‖ ≤
        C / y^2 := by
  obtain ⟨C, hC, hb⟩ := zeroWave_laplace_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀
  refine ⟨C, hC, fun a ha r hr y hy ↦ ?_⟩
  have factor (u : ℝ) : (Real.exp (-y/2) : ℂ) * (∑' ρ, shiftedResidue a r u y ρ) =
      -((Real.exp (-(u*y)) : ℂ) * zeroWave a r (1/2-u) y) := by
    have he : (Real.exp (-y/2) : ℂ) * Complex.exp (((1/2-u : ℝ) : ℂ) * y) =
        (Real.exp (-(u*y)) : ℂ) := by
      rw [← Complex.ofReal_mul (1/2-u) y, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        ← Real.exp_add, show -y/2 + (1/2-u)*y = -(u*y) by ring]
    rw [tsum_shiftedResidue_eq_wave hRH, ← mul_assoc, mul_neg, he, neg_mul]
  have hI : ((y * Real.exp (-y/2) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..(1/8), ∑' ρ, shiftedResidue a r u y ρ) =
      -((y : ℂ) * (∫ u in (0 : ℝ)..(1/8), (Real.exp (-(u*y)) : ℂ) * zeroWave a r (1/2-u) y)) := by
    rw [Complex.ofReal_mul, mul_assoc, ← intervalIntegral.integral_const_mul]
    simp_rw [factor]
    rw [intervalIntegral.integral_neg, mul_neg]
  have hsign (z w d : ℂ) : -z - (-w + d) = -(z - (w - d)) := by ring
  rw [hI, hsign, norm_neg]
  exact hb a ha r hr y hy

end Fujii
