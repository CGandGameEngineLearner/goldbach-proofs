import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithThesis3

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.

BSD adaptation of Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
in goldbach-proofs (c61096186c8c4b64b6f80bf57e3dc4ce7067f19b).
Use the arithmetic modules of ShaAvInitP269ErhHeckeStrip to share the BSD
algebraic closure. Retain the parts needed for prime excess.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Symmetry.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Strip zero reflection symmetry (consequence of the functional equation). -/
def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0

/- Continuation and reflection input for the critical-line theorem. -/
def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Trivial.lean -/
section
section

open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]

/- Existence of the entire pole-removed continuation. -/
theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, ite_eq_left (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Reflection.lean -/
section

/- Reflection of strip zeros

We use the Tate zeta-integral functional equation
`OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe`. To go from this to reflection
of L-function zeros we show that a strip zero of the standard zeta integral
is a zero (at the same point) of the zeta integral with *any* test.
Indeed, the latter differs by multiplication by finitely many local
ratios holomorphic in `0 < re s`. This avoids any need to evaluate the
proportionality factor between the zeta integrals for the standard and
(dual-character) Fourier-transformed standard tests, and works for
arbitrary signature.

We adapt the totally real case from `Transcendence.Arith.Thesis.LTheory`
using `HolomorphicIntegral.differentiableAt_integral`. -/

noncomputable section

open Filter MeasureTheory Set
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

/- Every local zeta integral is holomorphic on `0 < re s`. -/
private lemma analytic_localZeta {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (ψ.localZeta v f) s := by
  refine DifferentiableOn.analyticAt ?_
    (Complex.continuous_re.continuousAt (Ioi_mem_nhds hs))
  intro t (ht : 0 < t.re)
  obtain ⟨a, ha, hat⟩ := exists_between ht
  obtain ⟨b, htb⟩ := exists_gt t.re
  let F (s : ℂ) (x : v.Completionˣ) := f x * ψ.localTwist v s x
  have hi (s : ℂ) (hs : 0 < s.re) : Integrable (F s) v.dmul := ψ.localZeta_integrable hf hs
  refine (HolomorphicIntegral.differentiableAt_integral (Complex.continuous_re.continuousAt (Ioo_mem_nhds hat htb))
    (fun z hz => (hi z (ha.trans hz.1)).aestronglyMeasurable)
    ((hi a ha).norm.add (hi b (ht.trans htb)).norm)
    (.of_forall fun x z hz => ⟨?_, ?_⟩)).differentiableWithinAt
  · have mx : (v.moduleCharacter x : ℂ) ≠ 0 := by exact_mod_cast (v.moduleCharacter_pos x).ne'
    simp_rw [F, ψ.localTwist_apply, Complex.cpow_def_of_ne_zero mx]
    fun_prop
  · change ‖F z x‖ ≤ ‖F a x‖ + ‖F b x‖
    rcases le_total (v.moduleCharacter x) 1 with h | h
    · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (v.moduleCharacter_pos x) h hz.1.le)
        (norm_nonneg _)
    · apply le_add_of_nonneg_of_le (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hz.2.le) (norm_nonneg _)

/- Nonvanishing of every standard local zeta integral on `0 < re s`. -/
private lemma standard_ne (v : Place K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (ψ.standard v) s ≠ 0 := by
  cases v with
  | fin w =>
    rw [ψ.localZeta_standard_fin w hs]
    exact inv_ne_zero (ψ.den_ne w hs.ne')
  | inf w =>
    rw [ψ.localZeta_standard_inf w hs]
    exact ψ.gammaFactor_ne w hs

/- A strip zero of the standard zeta integral is a zero of every zeta integral. -/
private lemma zero_of_standard {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : Z ψ.standard ψ s = 0) {f : Tests K} (hf : Test f) : Z f ψ s = 0 := by
  have he : ∀ᶠ v in cofinite, f v = ψ.standard v := by
    filter_upwards [hf.basic, ψ.test_standard.basic] with _ hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S, hS⟩ := outside_finset he
  let R (t : ℂ) (v : Place K) := ψ.localZeta v (f v) t / ψ.localZeta v (ψ.standard v) t
  let F (t : ℂ) := ∏ v ∈ S, R t v
  have ha (t : ℂ) (ht : 0 < t.re) : AnalyticAt ℂ F t :=
    Finset.analyticAt_fun_prod _ (fun v _ =>
      (analytic_localZeta ψ (hf.each v) ht).div
        (analytic_localZeta ψ (ψ.test_standard.each v) ht) (standard_ne ψ v ht))
  -- Z_f = F ⋅ Z_standard. First in the region of Euler product convergence ...
  have eq : Z f ψ =ᶠ[𝓝[≠] 2] F * Z ψ.standard ψ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2 : ℂ).re by norm_num)] with t ht
    have ht' := zero_lt_one.trans ht
    have hp : HasProd (R t) (F t) := by
      apply hasProd_prod_of_ne_finset_one
      intro v hv
      simp only [R, hS v hv, div_self (standard_ne ψ v ht')]
    apply (hf.Z_hasProd ψ ht).unique
    convert! hp.mul (ψ.test_standard.Z_hasProd ψ ht) using 1
    exact funext fun v => (div_mul_cancel₀ _ (standard_ne ψ v ht')).symm
  -- ... then by meromorphic continuation in 0 < re t.
  have hm (g : Tests K) : MeromorphicOn (Z g ψ) {t | 0 < t.re} :=
    fun t _ => (Z_nf g ψ (mem_univ t)).meromorphicAt
  have hmF : MeromorphicOn F {t | 0 < t.re} := fun t ht => (ha t ht).meromorphicAt
  have heq := mero_eq_on (convex_halfSpace_re_gt 0).isPreconnected
    (hm f) (hmF.mul (hm ψ.standard)) (show 0 < (2 : ℂ).re by norm_num) eq (y := s) hs
  have haz := ψ.test_standard.Z_analytic ψ s
    (fun _ => ⟨by rintro rfl; simp at hs, by rintro rfl; simp at hs1⟩)
  rw [mero_eval (Z_nf f ψ (mem_univ s)) ((ha s hs).mul haz).meromorphicNFAt heq,
    Pi.mul_apply, hz, mul_zero]

/- If the primitive Hecke L-function has a zero `s` in the open strip,
then the inverse character has a zero `1 - s`. -/
theorem hecke_reflect {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : ψ.L ∅ s = 0) : ψ⁻¹.L ∅ (1 - s) = 0 := by
  have hpos : 0 < (1 - s).re := by simpa using hs1
  rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne hs)] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (ψ.invArch_ne hs)
  rw [ψ⁻¹.L_eq_arch_mul_Z (ψ⁻¹.invArch_ne hpos), ψ⁻¹.test_standard.Z_fe,
    inv_inv, sub_sub_cancel, zero_of_standard ψ hs hs1 hz' ψ⁻¹.test_standard.hat, mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Continuation.lean -/
section

/- Dedekind zeta continuation and reflection of strip zeros

Assembly of the trivial-character case from Hecke L-function theory. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- For every number field, the entire pole-removed continuation
exists and its strip zeros are symmetric about the point `1/2`. -/
theorem existsContinuation : ExistsContinuation := by
  let := Thesis.assemblyStepLTheory.{0}
  intro K _ _
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  refine ⟨g, hg, ?_⟩
  intro s hs hs' hz
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h1' : 1 - s ≠ 1 := by simpa using h0
  rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
  rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
  simpa only [inv_one] using hecke_reflect (1 : Hecke K) hs hs' hz

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/RiemannReal.lean -/
section

noncomputable section

open Complex Filter Set Asymptotics Topology MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {s : ℂ}

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)

private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t

private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  -- Mellin transform of the fractional part, cut off to t > 1.
  let f := (Ioi (1 : ℝ)).indicator (fun t ↦ (t : ℂ) - ⌊t⌋₊)
  have bound (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have h : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht.le))
      unfold f
      rw [indicator_of_mem ht, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg h]
      linarith [Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hloc : LocallyIntegrableOn f (Ioi 0) volume := by
    have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
    exact ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa using bound t)).locallyIntegrableOn _
  have htop : f =O[atTop] fun t ↦ t ^ (-(0 : ℝ)) :=
    .of_bound 1 (Eventually.of_forall fun t ↦ by simpa using bound t)
  obtain ⟨b, hb⟩ := exists_lt (-s).re
  have hbot : f =O[𝓝[>] 0] fun t ↦ t ^ (-b) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht
    simp [f, ht.not_gt]
  have hi (z : ℂ) : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • f t) =
      (Ioi (1 : ℝ)).indicator (integrand z) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [f, integrand, ht]
  constructor
  · have := mellinConvergent_of_isBigO_rpow hloc htop (by simpa) hbot hb
    rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet] at this
    simpa using this
  · have heq : remainder = fun z ↦ mellin f (-z) := by
      funext z
      rw [mellin, hi, setIntegral_indicator measurableSet_Ioi]
      simp [remainder]
    rw [heq]
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simpa) hbot hb).comp s differentiableAt_id.neg

private theorem formula_right (hs : 1 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have h : (-s).re < -1 := by simpa
  have hsum : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have ht'' : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [ht'', integrand, mul_sub, sub_sub_cancel, neg_add']
      simp [mul_comm]
    · simpa using isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq,
    riemannZeta_eq_inv_sub_mul hs', inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hs')] at hsum
  rw [hsum, remainder]
  field_simp
  ring

private theorem formula (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ z * (1 + (1 - z) * remainder z)) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const continuous_re)
    have := (regularity hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (eventually_one_lt_re.mono fun _ ↦ formula_right) hs

/- Nonvanishing on the real interval (0,1). -/
theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, formula hx, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end
