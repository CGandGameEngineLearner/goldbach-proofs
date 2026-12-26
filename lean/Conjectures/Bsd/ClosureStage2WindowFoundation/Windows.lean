import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_EllipticRank_Statement
import Conjectures.Bsd.LfunctionRational
import Conjectures.Bsd.NonvanishingRational
import Conjectures.Bsd.OrderFiniteRational
import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.ClosureHwCelltestsRadial
import Conjectures.Bsd.ClosureHwSupportNoLoss
import Conjectures.Bsd.ClosureEcExistence
import Conjectures.Bsd.ClosureHwArithmeticOfWindow
import Conjectures.Bsd.PortErFactorRadius
import Conjectures.Bsd.UpperSsBudgetShort.Account

/- SPDX-License-Identifier: Apache-2.0
   Original proofs and credits below. W33 grouped the modules and scoped their imports. -/

-- Bsd/Stage2Direct.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Uses openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, EllipticRank/Statement
   and RankCircuits/Arithmetic. The latter already lives in LfunctionRational.Part20.
   The two definitions below contain the exact platform statements. -/
namespace Conjectures.Bsd.W29

open OAI.NumberTheory

def Core : Prop := (
by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal)
)

def Full : Prop := (
by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)
)

/-- The existential order in Full is uniquely determined by L. -/
theorem core_of_full (h : Full) : Core := by
  intro E hE L hL a ha
  obtain ⟨b, hb, hle⟩ := (h E L hL).2
  have e : a = b := by exact_mod_cast ha.symm.trans hb
  exact e.symm ▸ hle

theorem full_of_core (h : Core) : Full := by
  intro E hE L hL
  have nz := NonvanishingRational E L hL
  obtain ⟨a, ha⟩ := OrderFiniteRational L hL.1 ⟨2, nz 2 (by norm_num)⟩
  exact ⟨nz, a, ha, h E L hL a ha⟩

/-- The complete upstream Upper statement includes existence and uniqueness.
    Those now follow independently in the merged library. -/
theorem full_iff_upper : Full ↔ EllipticRank.Upper := by
  constructor
  · intro h E hE
    exact ⟨@LfunctionRational E hE, fun L hL => @h E hE L hL⟩
  · intro h E hE L hL
    exact (h E hE).2 L hL

theorem core_iff_full : Core ↔ Full := ⟨full_of_core, core_of_full⟩

theorem endpoints_of_upper (h : EllipticRank.Upper) : Core ∧ Full :=
  let hf := full_iff_upper.mpr h
  ⟨core_of_full hf, hf⟩

/-- Only the first projection of the arithmetic theorem is needed. -/
theorem endpoints_of_rankBound
    (bounds : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankCircuits.HW.RankBound E) :
    Core ∧ Full := by
  have h : Full := by
    intro E hE L hL
    exact ⟨NonvanishingRational E L hL, bounds E hE L hL⟩
  exact ⟨core_of_full h, h⟩

theorem endpoints_of_arithmetic (ar : RankCircuits.Arithmetic) : Core ∧ Full :=
  endpoints_of_rankBound fun E hE => (ar E hE).1

/-- Rank zero is independent of the estimates for curves of positive rank. -/
theorem rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hz : RankCircuits.HW.pointRank E = 0) : RankCircuits.HW.RankBound E := by
  intro L hL
  have nz := NonvanishingRational E L hL
  obtain ⟨a, ha⟩ := OrderFiniteRational L hL.1 ⟨2, nz 2 (by norm_num)⟩
  exact ⟨a, ha, hz.trans_le (by simp)⟩

end Conjectures.Bsd.W29

open Conjectures.Bsd.W29 OAI.NumberTheory in
theorem Conjectures.Bsd.Stage2Direct :
    (Core ↔ Full) ∧ (Full ↔ EllipticRank.Upper) ∧
      (RankCircuits.Arithmetic → Core ∧ Full) :=
  ⟨core_iff_full, full_iff_upper, endpoints_of_arithmetic⟩
end

-- Bsd/Stage2RealScores.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from goldbach-proofs 2d64e3328556d68d871e4b17370b919dae6abd12,
   PortErLaplaceEstimateTransfer and ClosureErCoreContinuedScores (lines 288-end).
   Upstream openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, RankCircuits.
   Public Laplace and finite-place results are reused. Local analytic lemmas retain
   their proofs. The score threshold in all three transfers is now a real number,
   so a single strict improvement over the previous integer can be used. -/

open Filter
namespace Conjectures.Bsd.W29.Continuation

private theorem realTransfer : (by
  classical
  exact
    ∀ (L : ℂ → ℂ) (Z A M : ℝ → ℝ) (r : ℝ), ContinuousAt Z 0 → ContinuousAt M 0 → 0 < M 0 →
     (∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re = Z x - A x / M x) →
     (∀ d : ℝ, d < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), d * M 0 < -x * A x) →
     ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) := by
  classical
  intro L Z A M r hZ hM hM0 heq hA c hc
  obtain ⟨d, hcd, hdr⟩ : ∃ d : ℝ, c < d ∧ d < (r : ℝ) :=
    ⟨(c + (r : ℝ)) / 2, by linarith, by linarith⟩
  have hxZ : Tendsto (fun x : ℝ => x * Z x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hx : Tendsto (fun x : ℝ => x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      (tendsto_id (x := nhds (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hZt : Tendsto Z (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Z 0)) :=
      (show Tendsto Z (nhds (0 : ℝ)) (nhds (Z 0)) from hZ).mono_left nhdsWithin_le_nhds
    have h := hx.mul hZt
    simpa using h
  have hT : Tendsto (fun x : ℝ => x * Z x + d * M 0 / M x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
    have hMt : Tendsto M (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (M 0)) :=
      (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun x : ℝ => d * M 0 / M x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d * M 0 / M 0)) :=
      (tendsto_const_nhds (x := d * M 0)).div hMt hM0.ne'
    have h := hxZ.add hdiv
    have hd : d * M 0 / M 0 = d := mul_div_cancel_right₀ d hM0.ne'
    rw [hd] at h
    simpa using h
  have hpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < x * Z x + d * M 0 / M x :=
    hT.eventually (Ioi_mem_nhds hcd)
  have hMpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < M x := by
    have h := (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).eventually (Ioi_mem_nhds hM0)
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hA d hdr, heq, hMpos] with x hx hAd heqhd hMx
  have hstep : x * Z x + d * M 0 / M x < x * Z x + (-x * A x) / M x := by
    have hq := div_lt_div_of_pos_right hAd hMx
    linarith
  have heq2 : x * Z x + (-x * A x) / M x = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := by
    rw [heqhd]
    field_simp [hMx.ne']
    ring
  calc c < x * Z x + d * M 0 / M x := hx
    _ < x * Z x + (-x * A x) / M x := hstep
    _ = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := heq2

open Polynomial Filter Topology MeasureTheory ContinuedScoresLocal
open scoped BigOperators Classical Topology Polynomial
noncomputable section

private def tentAt (w t : ℝ) : ℝ := max (w - |t|) 0

private def momentR (w s : ℝ) : ℝ :=
  if s = 0 then w ^ 2 else
    ((Real.exp (w*s)-1)*(1-Real.exp (-(w*s))))/s^2

private def momentC (w : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp ((w:ℂ)*s)-1)*(1-Complex.exp (-((w:ℂ)*s))))/s^2

private lemma tent_ramps (w t : ℝ) (hw : 0 ≤ w) :
    tentAt w t = max (t+w) 0 - 2*max t 0 + max (t-w) 0 := by
  unfold tentAt
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_left (by linarith : 0 ≤ t+w)]
    by_cases H : t ≤ w
    · rw [max_eq_left (by linarith : 0 ≤ w-t), max_eq_right (by linarith : t-w ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : w-t ≤ 0), max_eq_left (by linarith : 0 ≤ t-w)]
      ring
  · rw [abs_of_neg (lt_of_not_ge ht), max_eq_right (le_of_not_ge ht),
      max_eq_right (by linarith : t-w ≤ 0)]
    simp only [sub_neg_eq_add, add_comm w t]
    ring

private lemma scaled_decay {ι : Type*} (b y : ι → ℝ) {s : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : 1 ≤ s)
    (h : Summable (fun i => |b i| * Real.exp (-y i))) :
    Summable (fun i => b i * Real.exp (-s*y i)) := by
  refine Summable.of_norm_bounded h fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)

private theorem patch_laplace {ι : Type*} [Countable ι] (b y : ι → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hy : ∀ i, w ≤ y i)
    (hbase : Summable (fun i => |b i| * Real.exp (-y i)))
    (patch : ℝ → Finset ι)
    (hpatch : ∀ x i, b i * tentAt w (x-y i) ≠ 0 → i ∈ patch x) :
    let K := fun x : ℝ => ∑ i ∈ patch x, b i * tentAt w (x-y i)
    Continuous K ∧ ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x) * K x)
        = momentR w s * ∑' i, b i * Real.exp (-s * y i) := by
  classical
  intro K
  have hy0 (i : ι) : 0 ≤ y i := hw.trans (hy i)
  let T (d : ℝ) (x : ℝ) := ∑' i, b i * max (x-(y i+d)) 0
  have hshift (d : ℝ) : Summable (fun i => |b i| *Real.exp (-(y i+d))) := by
    convert hbase.mul_right (Real.exp (-d)) using 1
    ext i
    rw [show -(y i+d) = -y i + -d by ring, Real.exp_add]
    ring
  have hsum (d x : ℝ) : Summable (fun i => b i * max (x-(y i+d)) 0) := by
    refine Summable.of_norm_bounded ((hshift d).mul_right (Real.exp x)) fun i => ?_
    rw [Real.norm_eq_abs]
    exact Ramps.bound _ _ _
  have hK (x : ℝ) : K x = T (-w) x - 2*T 0 x + T w x := by
    rw [← (hsum 0 x).tsum_mul_left, ← (hsum (-w) x).tsum_sub ((hsum 0 x).mul_left 2),
      ← ((hsum (-w) x).sub ((hsum 0 x).mul_left 2)).tsum_add (hsum w x)]
    change ∑ i ∈ patch x, b i * tentAt w (x-y i) = _
    have ht : (∑' i : ι, b i * tentAt w (x-y i)) =
        ∑ i ∈ patch x, b i * tentAt w (x-y i) :=
      tsum_eq_sum (fun i hi => not_ne_iff.mp (mt (hpatch x i) hi))
    rw [← ht]
    apply tsum_congr
    intro i
    rw [tent_ramps _ _ hw]
    simp only [sub_eq_add_neg, add_zero]
    rw [show x + -(y i + -w) = x + -y i + w by ring,
      show x + -(y i + w) = x + -y i + -w by ring]
    ring
  have hramp (d s : ℝ) (hd : ∀ i, 0 ≤ y i+d) (hs : 1<s) :=
    Conjectures.Bsd.ClosureRampSeriesLaplace b (fun i => y i+d) hd (hshift d) s hs
  have hdMinus (i : ι) : 0 ≤ y i + -w := by linarith [hy i]
  have hd₀ (i : ι) : 0 ≤ y i + 0 := by simpa using hy0 i
  have hdPlus (i : ι) : 0 ≤ y i + w := add_nonneg (hy0 i) hw
  refine ⟨?_,?_⟩
  · have eq : K = fun x => T (-w) x - 2*T 0 x + T w x := funext hK
    rw [eq]
    exact (((hramp (-w) 2 hdMinus (by norm_num)).1).sub
      ((continuous_const (y := (2:ℝ))).mul (hramp 0 2 hd₀ (by norm_num)).1)).add
      (hramp w 2 hdPlus (by norm_num)).1
  · intro s hs
    let O := Set.Ioi (0:ℝ)
    let V (d : ℝ) (x : ℝ) := T d x * Real.exp (-s*x)
    have vMinus : IntegrableOn (V (-w)) O := (hramp (-w) s hdMinus hs).2.1
    have v₀ : IntegrableOn (V 0) O := (hramp 0 s hd₀ hs).2.1
    have vPlus : IntegrableOn (V w) O := (hramp w s hdPlus hs).2.1
    have vin (d : ℝ) (hd : ∀ i, 0 ≤ y i+d) :
        (∫ x in O, V d x) =
          (Real.exp (-s*d)*(∑' i, b i * Real.exp (-s*y i)))/s^2 := by
      rw [(hramp d s hd hs).2.2]
      congr 1
      rw [← (scaled_decay b y hy0 hs.le hbase).tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [show -s*(y i+d) = -s*d + -s*y i by ring, Real.exp_add]
      ring
    have intEq : (∫ x in O, Real.exp (-s*x)*K x) =
        ∫ x in O, V (-w) x - 2*V 0 x + V w x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-s*x)*K x = V (-w) x - 2*V 0 x + V w x
        rw [hK]
        dsimp [V]
        ring
    change (∫ x in O, Real.exp (-s*x)*K x) = _
    have hIA :
        (∫ x in O, V (-w) x - 2*V 0 x + V w x) =
          (∫ x in O, V (-w) x - 2*V 0 x) + ∫ x in O, V w x :=
      integral_add (vMinus.sub (v₀.const_mul 2)) vPlus
    have hIS :
        (∫ x in O, V (-w) x - 2*V 0 x) =
          (∫ x in O, V (-w) x) - ∫ x in O, 2*V 0 x :=
      integral_sub vMinus (v₀.const_mul 2)
    rw [intEq, hIA,hIS, integral_const_mul, vin _ hdMinus, vin _ hd₀, vin _ hdPlus]
    have hs0 : s ≠ 0 := by linarith
    have he : Real.exp (w*s)*Real.exp (-(w*s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [momentR, if_neg hs0]
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [show -s * -w = w*s by ring, show -s*w = -(w*s) by ring]
    linear_combination he * (∑' i, b i * Real.exp (-s*y i)) / s^2

private lemma continuous_moment (w : ℝ) : ContinuousAt (momentR w) 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  have hd₁ : HasDerivAt (fun s : ℝ => Real.exp (w*s)) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul w).exp)
  have hd₂ : HasDerivAt (fun s : ℝ => Real.exp (-(w*s))) (-w) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).const_mul w).neg).exp)
  have h₁ := hd₁.tendsto_slope_zero
  have h₂ := hd₂.tendsto_slope_zero.neg
  simp only [neg_neg] at h₂
  change Tendsto (momentR w) (𝓝[≠] (0:ℝ)) (𝓝 (momentR w 0))
  have hz : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  rw [show momentR w 0 = w^2 by simp [momentR], pow_two]
  refine (h₁.mul h₂).congr' (hz.mono fun s hs => ?_)
  simp only [momentR, if_neg hs, zero_add, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul]
  ring

private lemma momentC_regular (w : ℝ) (hw : 0 < w) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (momentC w) s ∧ momentC w s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hel : Complex.exp ((w:ℂ)*s) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  have her : Complex.exp (-((w:ℂ)*s)) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  constructor
  · unfold momentC
    exact (show DifferentiableAt ℂ
      (fun t : ℂ => (Complex.exp ((w:ℂ)*t)-1)*(1-Complex.exp (-((w:ℂ)*t)))) s by
      fun_prop).div (by fun_prop) (pow_ne_zero _ hs0)
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hel) (sub_ne_zero.mpr her.symm))
      (pow_ne_zero _ hs0)

private lemma moment_ofReal (w s : ℝ) (hs : s ≠ 0) :
    momentC w (s:ℂ) = (momentR w s : ℂ) := by
  simp only [momentC, momentR, if_neg hs, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow]

private abbrev Idx := Nat.Primes × ℕ+
private abbrev ShortIdx := Nat.Primes × Bool

private def plog (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)
private def timeOf (q : Idx) : ℝ := (q.2.val : ℝ) * plog q.1

private lemma plog_pos (p : Nat.Primes) : 0 < plog p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private lemma plog_lower (p : Nat.Primes) : Real.log 2 ≤ plog p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

private lemma timeOf_ge (q : Idx) : plog q.1 ≤ timeOf q := by
  have hk : (1:ℝ) ≤ q.2.val := by exact_mod_cast q.2.pos
  exact le_mul_of_one_le_left (plog_pos _).le hk

private lemma timeOf_pos (q : Idx) : 0 < timeOf q :=
  (plog_pos _).trans_le (timeOf_ge _)

private theorem summable_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => Real.exp (-u * timeOf q)) := by
  let R : ℝ := Real.exp (-u * Real.log 2)
  let A (p : Nat.Primes) : ℝ := Real.exp (-u * plog p)
  have hA : Summable A := by
    have h := (Real.summable_nat_rpow_inv.mpr hu).comp_injective
      (Subtype.val_injective (p := Nat.Prime))
    refine h.congr fun p => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    change ((p.val:ℝ)^u)⁻¹ = A p
    rw [← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp]
    dsimp only [A,plog]
    congr 1
    ring
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := by
    dsimp only [R]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith)
      (Real.log_pos (by norm_num)))
  have hGeom : Summable (fun k : ℕ+ => R ^ (k.val-1)) := by
    have hNat : Summable (fun n : ℕ => R ^ (n-1)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hR0 hR1
    exact hNat.comp_injective Subtype.val_injective
  have hProd := Summable.mul_of_nonneg hA hGeom
    (fun _ => (Real.exp_pos _).le) (fun _ => pow_nonneg hR0 _)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hProd
  intro q
  have hk : (q.2.val : ℝ) = ((q.2.val-1 : ℕ):ℝ)+1 := by
    rw [Nat.cast_sub q.2.pos]
    norm_num
  have he : Real.exp (-u*timeOf q) = A q.1 * A q.1 ^ (q.2.val-1) := by
    dsimp only [A,timeOf]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hk]
    ring
  rw [he]
  have hAR : A q.1 ≤ R := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (plog_lower _) (by linarith))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hAR _) (Real.exp_pos _).le

private theorem summable_log_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => plog q.1 * Real.exp (-u * timeOf q)) := by
  let δ : ℝ := (u-1)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hu' : 1 < u-δ := by dsimp [δ]; linarith
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (plog_pos _).le (Real.exp_pos _).le) ?_
    ((summable_time (u-δ) hu').mul_left δ⁻¹)
  intro q
  have hl : plog q.1 ≤ Real.exp (δ*timeOf q)/δ := by
    apply (le_div_iff₀ hd).mpr
    have h₀ := mul_le_mul_of_nonneg_left (timeOf_ge q) hd.le
    linarith [Real.add_one_le_exp (δ*timeOf q)]
  calc
    plog q.1 * Real.exp (-u*timeOf q)
        ≤ (Real.exp (δ*timeOf q)/δ)*Real.exp (-u*timeOf q) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (-(u-δ)*timeOf q) := by
      rw [div_eq_mul_inv, mul_comm (Real.exp _) δ⁻¹, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def aCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.1 ∈ S then 2 * Real.cos (q.2.val * θ q.1) else 0

private lemma aCoeff_abs (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) :
    |aCoeff S θ q| ≤ 2 := by
  unfold aCoeff
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.abs_cos_le_one ((q.2.val:ℝ)*θ q.1)]
  · norm_num

private def corrCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.2.val ≤ 2 then 0 else aCoeff S θ q

private def expAt (q : Idx) (z : ℂ) : ℂ :=
  Complex.exp (-(z+1/2) * (timeOf q:ℂ))

private def dPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  (((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)) * expAt q z

private def pPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * aCoeff S θ q : ℝ):ℂ) * expAt q z

private def tPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * corrCoeff S θ q : ℝ):ℂ) * expAt q z

private def Dsum (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, dPiece S θ q z

private def Pfull (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, pPiece S θ q z

private def Ptail (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, tPiece S θ q z

private lemma expAt_norm (q : Idx) (z : ℂ) :
    ‖expAt q z‖ = Real.exp (-(z.re+1/2)*timeOf q) := by
  rw [expAt, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.one_re, mul_zero,sub_zero]

private lemma expAt_bound (q : Idx) (z : ℂ) (a : ℝ) (ha : a ≤ z.re) :
    ‖expAt q z‖ ≤ Real.exp (-(a+1/2)*timeOf q) := by
  rw [expAt_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (timeOf_pos _).le)

private lemma expAt_deriv (q : Idx) (z : ℂ) :
    HasDerivAt (expAt q) (expAt q z * -(timeOf q:ℂ)) z := by
  change HasDerivAt (fun t : ℂ => Complex.exp (-(t+1/2)*(timeOf q:ℂ)))
    (Complex.exp (-(z+1/2)*(timeOf q:ℂ)) * -(timeOf q:ℂ)) z
  simpa only [one_mul,Pi.neg_apply,id_eq,neg_mul] using
    ((((hasDerivAt_id z).add_const (1/2:ℂ)).neg.mul_const (timeOf q:ℂ)).cexp)

private lemma dPiece_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) :
    HasDerivAt (dPiece S θ q) (-pPiece S θ q z) z := by
  have h := (expAt_deriv q z).const_mul ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)
  have he : ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ) *
      (expAt q z * -(timeOf q:ℂ)) = -pPiece S θ q z := by
    simp only [pPiece,timeOf,Complex.ofReal_mul,Complex.ofReal_div,neg_mul,Complex.ofReal_natCast]
    have hk : ((q.2.val:ℕ):ℂ) ≠ 0 := by exact_mod_cast q.2.pos.ne'
    field_simp [hk]
    <;> ring
  rw [he] at h
  exact h

private theorem Dsum_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-Pfull S θ z) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  let u := fun q : Idx => 2 * Real.exp (-(a+1/2)*timeOf q)
  have hu : Summable u := (summable_time _ (by linarith)).mul_left 2
  have hf (q : Idx) : DifferentiableOn ℂ (dPiece S θ q) O :=
    fun s _ => (dPiece_deriv S θ q s).differentiableAt.differentiableWithinAt
  have hle (q : Idx) (s : ℂ) (hs : s ∈ O) : ‖dPiece S θ q s‖ ≤ u q := by
    rw [dPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div]
    have hk : (1:ℝ)≤q.2.val := by exact_mod_cast q.2.pos
    rw [abs_of_nonneg (by positivity : 0≤(q.2.val:ℝ))]
    have hcoef : |aCoeff S θ q|/(q.2.val:ℝ) ≤ 2 := by
      exact (div_le_iff₀ (by positivity)).mpr
        ((aCoeff_abs S θ q).trans (by linarith))
    exact mul_le_mul hcoef (expAt_bound q s a hs.le) (norm_nonneg _) (by norm_num)
  have Hd := Complex.differentiableOn_tsum_of_summable_norm hu hf hOpen hle
  have Hs := Complex.hasSum_deriv_of_summable_norm hu hf hOpen hle hz'
  have h₁ : HasDerivAt (Dsum S θ) (deriv (Dsum S θ) z) z :=
    (Hd.differentiableAt (hOpen.mem_nhds hz')).hasDerivAt
  have h₂ : HasSum (fun q => -pPiece S θ q z) (deriv (Dsum S θ) z) := by
    change HasSum (fun q => -pPiece S θ q z) (deriv (fun w => ∑' q, dPiece S θ q w) z)
    convert Hs using 1
    funext q
    exact (dPiece_deriv S θ q z).deriv.symm
  rw [← h₂.tsum_eq, tsum_neg] at h₁
  exact h₁

private theorem Pfull_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : Summable (fun q : Idx => pPiece S θ q z) := by
  refine Summable.of_norm_bounded ((summable_log_time (z.re+1/2) (by linarith)).mul_left 2)
    fun q => ?_
  rw [pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (plog_pos _),expAt_norm]
  calc
    _ ≤ plog q.1 * 2 * Real.exp (-(z.re+1/2)*timeOf q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ q) (plog_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

private theorem corr_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Summable (fun q : Idx => |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2)) := by
  have hb (q : Idx) : |corrCoeff S θ q| ≤ 2 := by
    unfold corrCoeff
    split
    · norm_num
    · exact aCoeff_abs S θ q
  have H := Conjectures.Bsd.ClosureSummableCorrection S (corrCoeff S θ)
      (fun _ _ => 0) hS hb (Filter.Eventually.of_forall fun p k hk => by
        simp only [corrCoeff, hk, ite_true])
  convert H using 1
  ext q
  simp only [timeOf,plog,mul_zero,ite_self,zero_sub,abs_neg,abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  ring

private lemma tPiece_bound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ)
    (hz : 0 ≤ z.re) :
    ‖tPiece S θ q z‖ ≤ |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2) := by
  rw [tPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,expAt_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [timeOf_pos q])) (abs_nonneg _)

private theorem Ptail_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Ptail S θ) z := by
  let O : Set ℂ := {s | 0 < s.re}
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (corr_summable S θ hS)
    (fun q z _ => by
      have h := (expAt_deriv q z).const_mul ((plog q.1 * corrCoeff S θ q:ℝ):ℂ)
      exact h.differentiableAt.differentiableWithinAt)
    hOpen (fun q z hz => tPiece_bound S θ q z hz.le)
  exact H.differentiableAt (hOpen.mem_nhds hz)

private theorem Ptail_abs_cont (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Continuous (fun x : ℝ => Ptail S θ (|x|:ℝ)) := by
  unfold Ptail
  exact continuous_tsum (fun q => by unfold tPiece expAt; fun_prop)
    (corr_summable S θ hS) (fun q x => tPiece_bound S θ q (|x|:ℝ) (by simp))

private def liftShort (i : ShortIdx) : Idx :=
  (i.1, if i.2 then 2 else 1)

private lemma liftShort_inj : Function.Injective liftShort := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ e
  obtain rfl : p = p' := congrArg Prod.fst e
  cases b <;> cases b' <;> simp_all [liftShort]

private lemma liftShort_val (q : ShortIdx) :
    ((liftShort q).2.val : ℝ) = if q.2 then 2 else 1 := by
  rcases q with ⟨p,b⟩; cases b <;> rfl

private lemma liftShort_range (q : Idx) (hq : q.2.val≤2) :
    q ∈ Set.range liftShort := by
  refine ⟨(q.1, decide (q.2.val=2)), Prod.ext rfl ?_⟩
  apply Subtype.ext
  have h := q.2.pos
  by_cases h2 : q.2.val=2
  · simp only [liftShort,h2,decide_true,ite_true]
    exact h2.symm
  · have h1 : q.2.val=1 := by omega
    simp only [liftShort,h2,decide_false,ite_false]
    exact h1.symm

private def shortTime (q : ShortIdx) : ℝ := timeOf (liftShort q)

private def shortCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) : ℝ :=
  plog q.1 * Real.exp (-shortTime q / 2) * aCoeff S θ (liftShort q)

private def Pshort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : ShortIdx, (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ))

private lemma short_exp (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) (z : ℂ) :
    (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ)) =
      pPiece S θ (liftShort q) z := by
  simp only [shortCoeff,shortTime,pPiece,liftShort,expAt,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_right_comm (plog q.1 : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem pitch_split (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) {z : ℂ}
    (hz : 1/2 < z.re) : Pfull S θ z = Pshort S θ z + Ptail S θ z := by
  let f (q : Idx) := if q.2.val≤2 then pPiece S θ q z else 0
  have ht : Summable (fun q => tPiece S θ q z) :=
    Summable.of_norm_bounded (corr_summable S θ hS)
      (fun q => tPiece_bound S θ q z (by linarith))
  have heq (q : Idx) : pPiece S θ q z = f q + tPiece S θ q z := by
    by_cases h : q.2.val≤2 <;> simp [f,tPiece,corrCoeff,pPiece,h]
  have hf : Summable f := ((Pfull_summable S θ hz).sub ht).congr fun q => by
    rw [heq]
    ring
  have hsmall : ∀ q : ShortIdx, (liftShort q).2.val≤2 := by
    rintro ⟨p,b⟩; cases b
    · change 1 ≤ 2; decide
    · change 2 ≤ 2; decide
  have hfs : Function.support f ⊆ Set.range liftShort := by
    intro q hq
    by_cases h : q.2.val≤2
    · exact liftShort_range q h
    · exact False.elim (hq (if_neg h))
  have eqShort : Pshort S θ z = ∑' q : Idx, f q := by
    rw [Pshort, ← liftShort_inj.tsum_eq hfs]
    exact tsum_congr fun q => by rw [short_exp, show f (liftShort q) = _ from if_pos (hsmall q)]
  unfold Pfull Ptail
  simp_rw [heq]
  rw [hf.tsum_add ht,eqShort]

private theorem short_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Summable (fun q : ShortIdx => |shortCoeff S θ q| * Real.exp (-shortTime q)) := by
  have H := ((summable_log_time (3/2) (by norm_num)).mul_left 2).comp_injective liftShort_inj
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ H
  intro q
  simp only [Function.comp_def,shortCoeff,shortTime,abs_mul,abs_of_pos (plog_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ plog q.1 * Real.exp (-timeOf (liftShort q)/2)*2 * Real.exp (-timeOf (liftShort q)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ (liftShort q))
          (mul_nonneg (plog_pos _).le (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_right_comm (plog q.1) _ 2, mul_assoc (_*2), ← Real.exp_add]
      rw [show -timeOf (liftShort q)/2 + -timeOf (liftShort q) =
        -(3/2:ℝ)*timeOf (liftShort q) by ring]
      rw [mul_comm (plog q.1) 2, mul_assoc]
      rfl

private lemma Pshort_ofReal (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℝ) :
    Pshort S θ (s:ℂ) = ((∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q)):ℝ) := by
  rw [Pshort,Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

private theorem Pshort_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    {z : ℂ} (hz : 1/2 < z.re) : DifferentiableAt ℂ (Pshort S θ) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (((summable_log_time (a+1/2) (by linarith)).mul_left 2).comp_injective liftShort_inj)
    (fun q => show DifferentiableOn ℂ
      (fun s : ℂ => (shortCoeff S θ q:ℂ) * Complex.exp (-s*(shortTime q:ℂ))) O by fun_prop)
    hOpen ?_
  · exact H.differentiableAt (hOpen.mem_nhds hz')
  · intro q s hs
    rw [short_exp,pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (plog_pos _)]
    have hcoef : plog q.1 * |aCoeff S θ (liftShort q)| ≤ 2*plog q.1 :=
      (mul_le_mul_of_nonneg_left (aCoeff_abs S θ _) (plog_pos _).le).trans_eq (mul_comm _ _)
    simpa only [Function.comp_def, liftShort, mul_assoc] using
      mul_le_mul hcoef (expAt_bound (liftShort q) s a hs.le)
        (norm_nonneg _) (mul_nonneg (by norm_num) (plog_pos _).le)

private def badProduct (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ T, factor E s p

private theorem bad_regular (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes)
    (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (badProduct E T) s ∧ badProduct E T s ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [badProduct,Finset.prod_empty]
      exact ⟨analyticAt_const,one_ne_zero⟩
  | @insert p T hp ih =>
      have hlocal := localFactor_reg E p hs
      have he : badProduct E (insert p T) = fun z => factor E z p * badProduct E T z := by
        funext z
        exact Finset.prod_insert hp
      rw [he]
      exact ⟨hlocal.1.mul ih.1,mul_ne_zero hlocal.2 ih.2⟩

private theorem euler_D (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (s : ℂ) (hs : 1/2 < s.re) :
    HasProd (factor E (1+s)) (badProduct E hS.toFinset (1+s) * Complex.exp (Dsum S θ s)) := by
  classical
  have H := Conjectures.Bsd.ClosureErEulerAnglesProd E S θ hN hS s hs
  have eq : Dsum S θ s = ∑' q : Idx,
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
       Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ)) := by
    unfold Dsum
    refine tsum_congr fun q => ?_
    by_cases h : q.1 ∈ S <;> simp only [dPiece,expAt,timeOf,plog,aCoeff,h,ite_true,ite_false,zero_div]
  rw [eq]
  exact H

private theorem closeScores (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (r : ℝ) (K : ℝ → ℝ) (w : ℝ) (hw : 0 < w) (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (hK : Continuous K)
    (hpoly : ∃ (C : ℝ) (n : ℕ), 0<C ∧ ∀ x, 0≤x → |K x|≤C*(1+x)^n)
    (hL : ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K x) =
        momentR w s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q))
    (hScores : ∀ c : ℝ, c < (r:ℝ) →
      ∀ᶠ σ : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        σ*(∫ x in Set.Ioi (0:ℝ), Real.exp (-σ*x)*K x) ≤ -(w^2)*c) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) ∧
      (∀ s : ℂ, 1<s.re → DifferentiableAt ℂ L s) ∧
      (∀ s : ℂ, 1<s.re → L s ≠ 0) ∧
      ∀ c : ℝ, c < (r:ℝ) → ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        c < x*(logDeriv L (1+(x:ℂ))).re := by
  classical
  let A := ContinuedLaplaceAux.CLap K
  let bad := badProduct E hS.toFinset
  let pitch (z : ℂ) : ℂ := A z / momentC w z + Ptail S θ z
  have hA (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ A s :=
    ContinuedLaplaceAux.differentiableAt_cLap K hK hpoly hs
  have hProd (s : ℂ) (hs : 1/2 < s.re) :
      DifferentiableAt ℂ (fun z => momentC w z * Pshort S θ z) s :=
    (momentC_regular w hw s (by linarith)).1.mul (Pshort_diff S θ hs)
  have hRe (x : ℝ) (hx : 1 < x) :
      A (x:ℂ) = momentC w (x:ℂ) * Pshort S θ (x:ℂ) := by
    rw [show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x (by linarith), Pshort_ofReal, ← Complex.ofReal_mul, hL x hx]
  have hEq (s : ℂ) (hs : 1/2 < s.re) :
      A s = momentC w s * Pshort S θ s :=
    ContinuedLaplaceAux.halfplane_eq_of_real
      (fun z hz => hA z (by linarith)) hProd hRe hs
  have hDiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ pitch z :=
    ((hA z hz).div (momentC_regular w hw z hz).1 (momentC_regular w hw z hz).2).add
      (Ptail_diff S θ hS hz)
  have hD (z : ℂ) (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-pitch z) z := by
    have he : pitch z = Pfull S θ z := by
      change A z / momentC w z + Ptail S θ z = Pfull S θ z
      rw [hEq z hz, mul_comm (momentC w z),mul_div_cancel_right₀ _
        (momentC_regular w hw z (by linarith)).2, pitch_split S θ hS hz]
    rw [he]
    exact Dsum_deriv S θ hz
  have hBad (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ bad s ∧ bad s ≠ 0 :=
    bad_regular E _ s hs
  obtain ⟨L,hEuler,hLdiff,hLnonzero,hLog⟩ :=
    Conjectures.Bsd.ClosureErContinuedGlue E S bad (Dsum S θ) pitch hS hBad hDiff hD
      (euler_D E S θ hS hN)
  refine ⟨L,hEuler,hLdiff,hLnonzero,?_⟩
  let AR (x : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), Real.exp (-x*t)*K t
  let Z (x : ℝ) : ℝ := (logDeriv bad (1+(x:ℂ))-Ptail S θ (|x|:ℝ)).re
  have hb1 : AnalyticAt ℂ bad 1 ∧ bad 1 ≠ 0 := hBad 1 (by norm_num)
  have ha1 : ContinuousAt (logDeriv bad) 1 :=
    hb1.1.deriv.continuousAt.div hb1.1.continuousAt hb1.2
  have hCx : ContinuousAt (fun x : ℝ => (1:ℂ)+(x:ℂ)) 0 := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => logDeriv bad (1+(x:ℂ))) 0 := by
    apply ContinuousAt.comp (f := (fun x : ℝ => (1:ℂ)+(x:ℂ))) (g := logDeriv bad) _ hCx
    simpa using ha1
  have hZ : ContinuousAt Z 0 :=
    Complex.continuous_re.continuousAt.comp (h1.sub (Ptail_abs_cont S θ hS).continuousAt)
  have hM0 : 0 < momentR w 0 := by
    simp [momentR]
    positivity
  have hID : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (logDeriv L (1+(x:ℂ))).re = Z x - AR x/momentR w x := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
    have hxp : 0<x := hx
    have hxc : 0 < (x:ℂ).re := by simpa using hxp
    rw [hLog (x:ℂ) hxc]
    dsimp only [pitch,Z,AR]
    rw [abs_of_pos hxp, show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x hxp.ne', ← Complex.ofReal_div]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hStrict (c : ℝ) (hc : c < (r:ℝ)) : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      c * momentR w 0 < -x * AR x := by
    let e := (c+(r:ℝ))/2
    have hce : c<e := by dsimp [e]; linarith
    have her : e<(r:ℝ) := by dsimp [e]; linarith
    filter_upwards [hScores e her] with x hx
    rw [show momentR w 0 = w^2 by simp [momentR]]
    calc
      c*w^2 < e*w^2 := mul_lt_mul_of_pos_right hce (by positivity)
      _ ≤ -x*AR x := by dsimp only [AR]; linarith only [hx]
  exact realTransfer L Z AR (momentR w) r
    hZ (continuous_moment w) hM0 hID hStrict

end
end Conjectures.Bsd.W29.Continuation

open Polynomial Filter Topology MeasureTheory
open scoped BigOperators Classical Topology Polynomial
open Conjectures.Bsd.W29.Continuation in
theorem Conjectures.Bsd.Stage2RealScores : (by
  classical
  exact
    ∀ {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℝ} {E : WeierstrassCurve ℚ},
      Sᶜ.Finite →
      let logp : Nat.Primes → ℝ := fun p => Real.log (p.val : ℝ)
      let width : ℝ := 1 / 10
      let tent : ℝ → ℝ := fun x => max (width - |x|) 0
      let shift : Nat.Primes × Bool → ℝ := fun q => (if q.2 then 2 else 1) * logp q.1
      let weight : Nat.Primes × Bool → ℝ := fun q => logp q.1 * Real.exp (-shift q / 2)
      let patch : ℝ → Finset (Nat.Primes × Bool) := fun d =>
        (show Set.Finite {q : Nat.Primes × Bool | q.1 ∈ S ∧ |d - shift q| ≤ 1} from by
          have hlog : Set.Finite {p : Nat.Primes | logp p ≤ d + 1} := by
            obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (d + 1))
            refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
            intro p hp
            have hple : (p.val : ℝ) ≤ n := by
              calc
                (p.val : ℝ) = Real.exp (logp p) := (Real.exp_log (by exact_mod_cast p.property.pos)).symm
                _ ≤ Real.exp (d + 1) := Real.exp_le_exp.mpr hp
                _ ≤ n := hn.le
            change p.val ≤ n
            exact_mod_cast hple
          refine (hlog.prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset ?_
          rintro q ⟨hq, hd⟩
          have hq' : logp q.1 ≤ d + 1 := by
            have hd' : shift q ≤ d + 1 := by
              have := (abs_le.mp hd).1
              linarith
            have hle : logp q.1 ≤ shift q := by
              rw [show shift q = (if q.2 then 2 else 1) * logp q.1 from rfl]
              have h0 : 0 ≤ logp q.1 := Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt q.1.property).le)
              exact le_mul_of_one_le_left h0 (by split <;> norm_num)
            linarith [hd']
          exact ⟨hq', trivial⟩).toFinset
      let kernel : (Nat.Primes × Bool → ℝ) → ℝ → ℝ := fun f d =>
        Finset.sum (patch d) (fun q => weight q * tent (d - shift q) * f q)
      let angle : (Nat.Primes → ℝ) → Nat.Primes × Bool → ℝ := fun θ q =>
        (if q.2 then 2 else 1) * θ q.1
      let K : ℝ → ℝ := fun d => kernel (fun q => 2 * Real.cos (angle θ q)) d
      let lap : (ℝ → ℝ) → ℝ → ℝ := fun f σ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-σ * x) * f x
      let polyBound : (ℝ → ℝ) → Prop := fun f =>
        ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n
      let RadialScores : Prop :=
        polyBound K ∧ ∀ c : ℝ, c < (r : ℝ) →
          ∀ᶠ σ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ * lap K σ ≤ -(width ^ 2) * c
      let basePow : Nat.Primes → ℂ → ℂ := fun p s => (p.val : ℂ) ^ (-s)
      let lp : Nat.Primes → Polynomial ℤ := fun p =>
        letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
        (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)
      let den : ℂ → Nat.Primes → ℂ := fun s p => (lp p).eval₂ (Int.castRingHom ℂ) (basePow p s)
      let Nice : Nat.Primes → ℝ → Prop := fun p θp =>
        ∀ s : ℂ, den s p = 1 - ((2 * Real.sqrt p.val * Real.cos θp : ℝ) : ℂ) * basePow p s + (p.val : ℂ) * (basePow p s) ^ 2
      let localFactor : ℂ → Nat.Primes → ℂ := fun s p =>
        letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
        let poly := (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)
        (poly.eval₂ (Int.castRingHom ℂ) (((p.val : ℕ) : ℂ) ^ (-s)))⁻¹
      let Euler : (ℂ → ℂ) → Prop := fun L => ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor s) (L s)
      let Continued : (ℂ → ℂ) → Prop := fun L =>
        Euler L ∧ ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L s
      let Estimate : (ℂ → ℂ) → Prop := fun L =>
        ∀ c : ℝ, c < (r : ℝ) → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c < x * (logDeriv L (1 + (x : ℂ))).re
      RadialScores →
      (∀ p ∈ S, Nice p (θ p)) →
      ∃ L : ℂ → ℂ, Continued L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L) := by
  classical
  intro S θ r E hS logp width tent shift weight patch kernel angle K lap polyBound
    RadialScores basePow lp den Nice localFactor Euler Continued Estimate hScore hNice
  have hwidth : 0 < width := by norm_num [width]
  have htime (q : ShortIdx) : shortTime q = shift q := by
    change ((liftShort q).2.val : ℝ)*plog q.1 = _
    rw [liftShort_val]
    rfl
  have hp (d : ℝ) (q : Nat.Primes × Bool) :
      q ∈ patch d ↔ q.1 ∈ S ∧ |d-shift q| ≤ 1 := by
    dsimp only [patch]
    exact Set.Finite.mem_toFinset _
  let K' (d : ℝ) := ∑ q ∈ patch d, shortCoeff S θ q * tentAt width (d-shortTime q)
  have hK : K = K' := by
    funext d
    change (∑ q ∈ patch d, weight q * tent (d-shift q) * (2*Real.cos (angle θ q))) = _
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqS := ((hp d q).mp hq).1
    have ha : aCoeff S θ (liftShort q) = 2*Real.cos (angle θ q) := by
      have hp' : (liftShort q).1 ∈ S := hqS
      unfold aCoeff
      rw [if_pos hp', liftShort_val]
      rfl
    rw [shortCoeff,ha,htime]
    change (logp q.1*Real.exp (-shift q/2))*tentAt width (d-shift q)*
      (2*Real.cos (angle θ q)) = _
    change (logp q.1*Real.exp (-shift q/2))*tentAt width (d-shift q)*
      (2*Real.cos (angle θ q)) =
      (logp q.1*Real.exp (-shift q/2))*(2*Real.cos (angle θ q))*tentAt width (d-shift q)
    ring
  have hK' : Continuous K' ∧ ∀ s : ℝ, 1<s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K' x) =
        momentR width s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q) := by
    refine patch_laplace (shortCoeff S θ) shortTime width hwidth.le ?_
      (short_summable S θ) patch ?_
    · intro q
      have hl := plog_lower q.1
      have hm : plog q.1 ≤ shortTime q := timeOf_ge (liftShort q)
      have hb : width < Real.log 2 := by dsimp [width]; linarith [Real.log_two_gt_d9]
      exact hb.le.trans (hl.trans hm)
    · intro x q hn
      apply (hp x q).mpr
      have hq : q.1 ∈ S := by
        by_contra hq
        have h' : (liftShort q).1 ∉ S := hq
        simp [shortCoeff,aCoeff,h'] at hn
      refine ⟨hq,?_⟩
      by_contra hn'
      have hz : tentAt width (x-shortTime q) = 0 := by
        rw [tentAt,htime,max_eq_right]
        dsimp [width] at *
        linarith
      exact hn (by rw [hz,mul_zero])
  obtain ⟨L,hEuler,hDiff,hNonzero,hEstimate⟩ :=
    closeScores E S θ r K width hwidth hS
      (fun p hp s => hNice p hp s) (hK.symm ▸ hK'.1)
      hScore.1 (fun s hs => by rw [hK]; exact hK'.2 s hs) hScore.2
  exact ⟨L, ⟨hEuler, fun {s} hs => hDiff s hs⟩, hNonzero,hEstimate⟩
end

-- Bsd/Stage2OneWindow.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from goldbach-proofs 2d64e3328556d68d871e4b17370b919dae6abd12,
   ClosureHwCelltestsRadial/Part2.lean lines 2057-2124, 2144-2164,
   2179-2198 and 2211-end. OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   RankCircuits/Window/Lap/End and Window/End/Large.
   Use one real target t and only the Gaussian palette in both large tests. -/
namespace Conjectures.Bsd.W29

open Conjectures.Bsd.SeedTests.Window
open Filter MeasureTheory Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window.Lap

/-- A single long test at a fixed real threshold. -/
def Hot (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (t : ℝ) : Prop :=
  ∃ k : ℕ, 11 ≤ k ∧ ∀ᶠ X : ℝ in atTop, ∀ hx : 0 < X,
    CellBound S θ clear true (Palette.hot hx) X (X^(k+3)) (X^10) 0 1 ∧
    CellBound S θ clear false (Palette.hot hx) X (X^(k+3)) (X^k) t 1

/-- Passing to the subset of good primes does not consume any gap. -/
theorem restrict {S T : Set Nat.Primes} {θ : Nat.Primes → ℝ} {t : ℝ}
    (hTS : T ⊆ S) (hs : CellShort S θ clear) (hl : Hot S θ t) :
    CellShort T θ clear ∧ Hot T θ t := by
  have move := ClosureHwSupportNoLoss.2.2.1 S T θ clear
  constructor
  · filter_upwards [eventually_ge_atTop 1, hs] with X hX h P hp hn ζ hζ
    have ha : |ζ| ≤ 1 := by rcases hζ with rfl|rfl <;> norm_num
    exact move _ _ _ _ _ _ _ hTS hX hp ha (h P hp hn ζ hζ)
  · obtain ⟨k,hk,h⟩ := hl
    refine ⟨k,hk,?_⟩
    filter_upwards [eventually_ge_atTop 1,h] with X hX hb hx
    obtain ⟨h₁,h₂⟩ := hb hx
    exact ⟨move _ (Palette.hot hx) X _ _ _ 1 hTS hX le_rfl (by norm_num) h₁,
           move _ (Palette.hot hx) X _ _ _ 1 hTS hX le_rfl (by norm_num) h₂⟩

variable (S : Set Nat.Primes)

def Scores (θ : Nat.Primes → ℝ) (t : ℝ) : Prop :=
  polyBound (K S θ) ∧ ∀ c : ℝ, c < t →
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ * lap (K S θ) σ ≤ -(width^2) * c

private def LargeReal (θ : Nat.Primes → ℝ) (r : ℝ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∃ z J, HeatAvg S θ X J ∧ |z| ≤ X^11 ∧
      SepBound (X^(k+3)) (X^10) (testProf S X z J) ∧
      SepBound (X^(k+3)) (X^k) (rankProf S X z c' J)

private lemma combine {s t ε P Q R W I J : ℝ}
    (hs : 0 < s) (ht : 4*s ≤ t) (he : 0 < ε)
    (h : P + Q + 2 * (s/(s+t)*R + t/(s+t)*W) ≤ 0)
    (hp : 0 + 1*I ≤ P + 6*ε)
    (hq : 0 + 1*J ≤ Q + 6*ε)
    (hr : 0 + -1*I ≤ R + 6*ε)
    (hw : 0 + -1*J ≤ W + 6*ε) :
    I ≤ J + 48*ε := by
  have hp' : 0 < t := by linarith
  have hd : 0 < t-s := by linarith
  field_simp at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,
    mul_le_mul_of_nonneg_left (add_le_add hp hq) (add_nonneg hs.le hp'.le),
    mul_le_mul_of_nonneg_left hr hs.le, mul_le_mul_of_nonneg_left hw hp'.le,
    mul_le_mul_of_nonneg_right (show 3*s ≤ t by linarith) he.le]

private lemma scaled {θ} {r : ℝ} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeReal S θ r)
    {c ε : ℝ} (hc : c < r) (he : 0 < ε) :
    ∀ᶠ X in atTop, (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ -(width^2)*c + 58*ε := by
  obtain ⟨c',hc',k,hk,h⟩ := hb c hc
  filter_upwards [h, Thin.lift_law (k+3), short_score hf hp he,
    scalar_score hf 11 0 he, scalar_score hf (k+1) 0 he, scalar_score hf (k+1) (width^2*c') he,
    eventually_ge_atTop 4] with X h lift short testS testT rankT hX
  obtain ⟨z,J,hj,hz,htest,hrank⟩ := h
  have hx : 0 < X := by linarith only [hX]
  have hx1 : 1 ≤ X := by linarith only [hX]
  let s := X^12
  let t := X^(k+1+1)
  let U := X^(k+3)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hu : X^13 ≤ U := pow_le_pow_right₀ hx1 (by omega)
  have hpow : X^11 ≤ X^(k+1) := pow_le_pow_right₀ hx1 (by omega)
  have hst : 4*s ≤ t := calc
    _ ≤ X*s := by gcongr
    _ = X^13 := by unfold s; ring
    _ ≤ t := pow_le_pow_right₀ hx1 (by omega)
  have hD (n : ℕ) : |X * X^n| ≤ X^(n+1) := by rw [abs_of_pos (by positivity), ← pow_succ']
  specialize testS hu (hD 10) hz hj.cont
  specialize testT (U := U) le_rfl ((hD 10).trans hpow) (hz.trans hpow) hj.cont
  specialize rankT (U := U) le_rfl (hD k) (hz.trans hpow) hj.cont 1
  have cont c i := cont_profile S hj.cont X z c i
  have hs' : score s U 0 J ≤ score t U 0 J + 48*ε :=
    combine hs hst he
      (law_test (cont 0 1) (cont 0 (-1)) (lift _ (by positivity) _ htest) hs ht)
      (testS 1) (testT 1) (testS (-1)) (testT (-1))
  have ht' := law_rank (cont (width^2*c') 1) (lift _ (by positivity) _ hrank) ht
  linarith only [hs',ht',rankT,short hj hu, mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

private theorem real_of_large {θ} {r : ℝ} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeReal S θ r) :
    Scores S θ r := by
  refine ⟨hp.poly_K, fun c hc => ?_⟩
  obtain ⟨c',hcc,hc'⟩ := exists_between hc
  have he : 0 < width^2*(c'-c)/58 :=
    div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
  have hl : Tendsto (fun σ : ℝ => σ⁻¹ ^ ((12:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [hl.eventually (scaled S hf hp hb hc' he), self_mem_nhdsWithin] with σ h hσ
  rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide), inv_inv] at h
  exact h.trans (by apply le_of_eq; ring)

variable {S} {θ : Nat.Primes → ℝ} {χ : Color}

private lemma tiny_jitter (hp : MixedPoly S θ) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ P : Palette, ∀ d ∈ Set.Icc 0 (X^k),
      |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4 := by
  obtain ⟨C,n,hC,h⟩ := hp
  have hg : PowGrowth (fun X => C * (1+X^k)^n * X) := ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow k)).pow n)).mul PowGrowth.self
  filter_upwards [eventually_gt_atTop 0,
    hg.decay.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with X hx hx' P d hd
  rw [abs_mul, abs_of_nonneg (jitWeight_nonneg _)]
  have hm := P.mixedAvg_bound _ _ (jitter X) (h d hd.1)
  calc
    _ ≤ exp (-X) * (C * (1+X^k)^n) := by
      have := hd.1
      apply mul_le_mul (jitWeight_le hx.le) (hm.trans _) (abs_nonneg _) (exp_pos _).le
      gcongr
      exact hd.2
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hx
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
      linarith only [hx']

private lemma wideCell (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hp : MixedPoly S θ) (hp' : MixedPoly S (colored θ χ))
    {spin P X U D c} (h : CellBound S θ χ spin P X U D c 1) (hx : 0 < X)
    (hj : ∀ d ∈ Set.Icc 0 U, |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (fun a b => Lap.profile S X (P.zCoeff X) (width^2*c)
      (P.angular S θ χ) (mark spin a b)) := by
  have hg (i) : PowGrowth (P.cellAvg X S θ χ i) :=
    (((PowGrowth.const _).mul (growth_of_poly hf.poly_Z)).add
      ((PowGrowth.const _).mul (P.growth hp _))).add ((PowGrowth.const _).mul (P.growth hp' _))
  have he : 0 < X⁻¹ / 4 := by positivity
  obtain ⟨g,hg,hb⟩ := h.gap hS ht (eventually_all.mpr (fun a =>
    eventually_all.mpr (fun b => (hg (mark spin a b)).gap U he)))
  apply (hb.sep ht).weaken
  intro a b d hd
  obtain ⟨hd₀,hd₁⟩ := hd
  have hl := (abs_le.mp (hg a b (g+d) (by linarith) (by linarith))).1
  have hr := (abs_le.mp (hg a b (g-d) (by linarith) (by linarith))).1
  rw [Lap.profile, Palette.echoAvg, one_mul, Palette.cellAvg, Palette.scalar]
  linarith only [hl,hr,(abs_le.mp (hj d ⟨hd₀,hd₁⟩)).1]

theorem scores_of_hot {t : ℝ} (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hs : CellShort S θ clear) (hl : Hot S θ t) :
    Scores S θ t := by
  have hp' := mixed_poly hS ht hf hs
  have ec : colored θ clear = θ := by ext; simp [colored, clear]
  have hp : MixedPoly S θ := ec ▸ hp'
  obtain ⟨k,hk,hl⟩ := hl
  suffices Scores S (colored θ clear) t by rw [ec] at this; exact this
  apply real_of_large S hf hp'
  intro c hc
  refine ⟨t,hc.le,k,hk,?_⟩
  filter_upwards [hl, eventually_gt_atTop 0, z_size, tiny_jitter hp (k+3)]
    with X h hx hz hj
  let P := Palette.hot hx
  obtain ⟨htest,hrank⟩ := h hx
  refine ⟨P.zCoeff X, P.angular S θ clear, Palette.hot_mean S (colored θ clear) hx,
    hz P, ?_, ?_⟩
  · apply (wideCell hS ht hf hp hp' htest hx (hj P)).weaken
    intro a b d _
    by_cases e : a = b <;> simp [testProf, profiles, mark, e, P]
  · apply (wideCell hS ht hf hp hp' hrank hx (hj P)).weaken
    intro a b d _
    simp [rankProf, profiles, mark, P]

end Conjectures.Bsd.W29
end

-- Bsd/Stage2HotEndpoint.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   (RankCircuits/Analytic/HW/Radial) and goldbach-proofs 2d64e3328556d68d871e4b17370b919dae6abd12
   (PortErRadialTransport, ClosureHwArithmeticOfWindow). The cofinite
   restriction follows C14. The real threshold, single index a+1, and
   single hot palette avoid uniformity in c and the twisted branch. -/
namespace Conjectures.Bsd.W29

open OAI.NumberTheory.EllipticRank
open Conjectures.Bsd.SeedTests.Window
open Filter Topology

/-- One support and one debit strictly above the preceding integer.
    The short test is required only for the clear colour. -/
def OneWindow : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∃ (A : Set Nat.Primes) (t : ℝ), Aᶜ.Finite ∧ (e.r : ℝ) - 1 < t ∧
      CellShort A e.θ clear ∧ Hot A e.θ t

/-- A continuation valid on the open right half-plane has the same
    logarithmic derivative there as the entire function in the task. -/
private theorem transfer {E : WeierstrassCurve ℚ} {L L₀ : ℂ → ℂ}
    (hL : IsLFunction E L)
    (product : ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L₀ s))
    (diff : ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L₀ s)
    {c : ℝ}
    (est : ∀ᶠ x : ℝ in 𝓝[>] 0, c < x * (logDeriv L₀ (1 + (x : ℂ))).re) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := by
  have hOpen (d : ℝ) : IsOpen {s : ℂ | d < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have convex : Convex ℝ {s : ℂ | 1 < s.re} :=
    convex_halfSpace_gt Complex.reCLM.isLinear 1
  have ana : AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re} :=
    fun s _ => hL.1.analyticAt s
  have ana₀ : AnalyticOnNhd ℂ L₀ {s : ℂ | 1 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun _ hs => (diff hs).differentiableWithinAt) (hOpen 1)
  have eq₂ : L =ᶠ[𝓝 (2 : ℂ)] L₀ := by
    filter_upwards [(hOpen (3/2)).mem_nhds (show (3/2 : ℝ) < (2 : ℂ).re by norm_num)]
      with z hz using (hL.2 z hz).unique (product z hz)
  have eq := ana.eqOn_of_preconnected_of_eventuallyEq ana₀ convex.isPreconnected
    (show (1 : ℝ) < (2 : ℂ).re by norm_num) eq₂
  filter_upwards [est, self_mem_nhdsWithin] with x hx hpos
  have hr : 1 < (1 + (x : ℂ)).re := by simpa using (show 0 < x from hpos)
  have hv : L =ᶠ[𝓝 (1 + (x : ℂ))] L₀ :=
    ((hOpen 1).eventually_mem hr).mono fun _ hy => eq hy
  rw [hv.deriv_eq, hv.self_of_nhds]
  exact hx

/-- This comparison needs no information about zeros on the critical line. -/
theorem le_order {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} {a : ℕ}
    (hL : IsLFunction E L) (ha : analyticOrderAt L 1 = (a : ℕ∞))
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {t : ℝ}
    (hS : Sᶜ.Finite) (nice : ∀ p ∈ S, SeedTests.HW.Nice E p (θ p))
    (score : Scores S θ t) : t ≤ (a : ℝ) := by
  have cont := Stage2RealScores (θ := θ) (r := t) (E := E) hS
  simp only [AnalyticWindow.coeff] at cont
  obtain ⟨L₀, ⟨hprod,hd⟩, _, est⟩ := cont score nice
  by_contra! hlt
  obtain ⟨c,hac,hct⟩ := exists_between hlt
  have lower := transfer (L₀ := L₀) hL hprod hd (est c hct)
  obtain ⟨C,hC,upper⟩ := PortErFactorRadius L hL.1 a ha
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x < (c - a) / C := by
    have ev : ∀ᶠ x : ℝ in 𝓝 0, x < (c - a) / C :=
      Iio_mem_nhds (div_pos (sub_pos.mpr hac) hC)
    exact ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, h₁, h₂, h₃⟩ := (lower.and (upper.and small)).exists
  have h₄ := (lt_div_iff₀ hC).mp h₃
  linarith only [h₁, (abs_le.mp h₂).2, h₄]

theorem core_of_window (hw : OneWindow) : Core := by
  intro E hE L hL a ha
  by_contra! hlt
  have hRank : ((a + 1 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point := by
    rw [Nat.cast_add, Nat.cast_one, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨e, hh, good⟩ := ClosureHwExistsEnvGeneral ClosureEcExistence E (a+1) hRank
  obtain ⟨he, hu⟩ := hh.resolve_left (Nat.succ_ne_zero a)
  obtain ⟨A, t, hA, hgap, short, hot⟩ := hw e hu
  have hf : e.flip = clear := by
    funext p
    change decide (¬IsSquare (e.rad : ZMod p.val)) = false
    have hr : e.rad = 1 := hu
    simp [hr, IsSquare.one]
  have hθ : e.angle = e.θ := by
    change colored e.θ e.flip = e.θ
    rw [hf]
    rfl
  let T := {p : Nat.Primes | SeedTests.HW.Nice E p (e.θ p) ∧ TraceAngle p (e.θ p)}
  have gt : ∀ᶠ p : Nat.Primes in cofinite, 4 < p.val := by
    change {p : Nat.Primes | 4 < p.val}ᶜ.Finite
    exact ((Set.finite_Iic 4).preimage Subtype.val_injective.injOn).subset
      (fun p h => le_of_not_gt h)
  have hT : T ∈ cofinite := by
    filter_upwards [gt, good] with p hp h
    exact ⟨by rw [← hθ]; exact h.1, AnalyticWindow.angles e p hp h.2⟩
  have hS : (A ∩ T)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact hA.union hT
  obtain ⟨hs,hl⟩ := restrict (show A ∩ T ⊆ A from Set.inter_subset_left) short hot
  have score := scores_of_hot (θ := e.θ) hS (fun _ h => h.2.2) (ClosureHwKernelFactsCofinite _ hS) hs hl
  have ht := le_order (E := E) (L := L) hL ha hS (fun _ h => h.2.1) score
  rw [← he, Nat.cast_add, Nat.cast_one] at hgap
  linarith only [hgap, ht]

end Conjectures.Bsd.W29

open Conjectures.Bsd.W29 in
theorem Conjectures.Bsd.Stage2HotEndpoint (h : OneWindow) : Core ∧ Full :=
  let hc := core_of_window h
  ⟨hc, full_of_core hc⟩
end

-- Bsd/Stage2Pictures.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   Assembly/Account and Assembly/Deliver, via goldbach-proofs
   2d64e3328556d68d871e4b17370b919dae6abd12 UpperSsBudgetShort/Account.lean
   lines 480-506, 540-566 and UpperSsBudgetShort.lean lines 21-147.
   A track is chosen after the scene and return, before the finite picture.
   The required inequality only concerns the plan of a normalized picture. -/
noncomputable section
namespace Conjectures.Bsd.W29

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Filter Real MeasureTheory Classical
open scoped Topology

variable {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {R : Tracks A θ}
variable {r K₀ U D c : ℝ} {G : Gear r} {S : Scene} {d : Recipe} {spin : Bool}
variable {I : Type} [Fintype I]

/-- The only numerical estimate required on a normalized picture. -/
def Margin (P : Picture I A) (R : Tracks A θ) (c : ℝ) : Prop :=
  P.plan.reward R clear - P.plan.cover + width^2 * c * P.M^2 / 2 ≤
    P.S.X/400 * P.reserve

/-- Allow the track to depend on the accurate return, including its echo sign. -/
def CoverAt (A : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (S : Scene) (d : Recipe) (U c : ℝ) : Prop :=
  ∀ e : Return, e.p ∈ A → 100 * (U+1) < logp e.p → e.Accurate d θ S.X U →
    (d.rank = true → e.ζ = 1) →
    ∃ R : Tracks A θ, ∀ {I : Type} [Fintype I] (P : Picture I A),
      P.S = S → P.d = d → P.U = U → P.e = e →
      P.M = P.S.target P.d → Margin P R c

/-- The original layout estimate suffices, with explicit room to spare. -/
theorem margin_of_bound (P : Picture I A) (hr : 0 < r)
    (s : Scenario G K₀ P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K₀) (b : P.plan.Bound G R clear K₀) : Margin P R c := by
  have hr₀ := P.reserve_terms.1
  have zb := P.z_bound
  have ann := P.area_nonneg
  have loss : P.e.error P.d θ * P.plan.cover ≤ 8*10^10 * P.reserve := by
    rw [P.cover]
    have ea := P.area_pay (P.e.error_nonneg P.d θ) ha.2
    have enn := P.e.error_nonneg P.d θ
    linarith [mul_le_mul_of_nonneg_left zb.2 (mul_nonneg enn ann)]
  have hcost : P.plan.cost + P.plan.ret.error P.plan.d θ * P.plan.cover ≤
      (10^15+8*10^10) * P.reserve := by
    rw [show P.plan.ret = P.e by rfl, show P.plan.d = P.d by rfl]
    linarith [P.cost_le s.regime s.length hm]
  have hb : P.plan.reward R clear - P.plan.cover + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve + K₀ * ((10^15 + 8*10^10)*P.reserve) := by
    unfold Layout.Bound at b
    have h := P.core hr s hm
    rw [show P.d = P.plan.d by rfl] at h
    have k := mul_le_mul_of_nonneg_left hcost (by linarith : (0:ℝ) ≤ K₀)
    linarith
  have r1 := mul_le_mul_of_nonneg_right s.large hr₀
  have r2 := mul_le_mul_of_nonneg_right hk hr₀
  have r3 := mul_nonneg (G.charge_nonneg hr) hr₀
  have r4 := mul_nonneg G.hg.le hr₀
  unfold Margin
  linarith only [hb, r1, r2, r3, r4, hr₀]

private theorem use_margin (P : Picture I A) (hr : 0 < r) (hk : 1 ≤ K₀) (s : Scenario G K₀ P.S P.d P.U D c)
    (ha : P.e.Accurate P.d θ P.S.X P.U) (hb : Margin P R c) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R clear i j +
        (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4))
    ≤ D * P.Q := by
  have hr₀ := P.reserve_terms.1
  have zb := P.z_bound
  have snn := P.stake_nonneg
  have ann := P.area_nonneg
  have hs : (2+P.z) * P.stake ≤ 3*10^10 * P.reserve := by
    nlinarith [P.stake_pay, mul_le_mul_of_nonneg_right zb.2 snn]
  have hz : P.z * P.area ≤ 2*10^10 * P.reserve := P.area_pay zb.1 ha.1
  have hX : 10^20 ≤ P.S.X := by
    linarith only [s.large, s.target_nonneg, show 0 < G.g from G.hg, hk, G.charge_nonneg hr]
  have h1 : (∑ i, ∑ j, if i=j then 0 else P.pair R clear i j) + width^2 * c * P.M^2 ≤
      P.S.X/100 * P.reserve := by
    unfold Margin at hb
    linarith only [hs, hz, hb, hr₀, mul_le_mul_of_nonneg_right hX hr₀, P.residual R clear]
  have e (i j : I) :
      (if i=j then 0 else P.pair R clear i j + (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4)) =
        (if i=j then 0 else P.pair R clear i j) + (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) -
          (if i=j then (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) else 0) := by
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring
    · simp only [ite_eq_right h]; ring
  have s1 : ∑ i, ∑ j, (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) =
      P.M^2 * (width^2*c - P.S.X⁻¹/4) := by
    have hM2 : P.M^2 = ∑ i, ∑ j, (P.C i).m*(P.C j).m := by rw [sq, Picture.M, Finset.sum_mul_sum]
    rw [hM2, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have s2 : ∑ i, (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) = P.Q * (width^2*c - P.S.X⁻¹/4) := by
    rw [Picture.Q, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [s1, s2]
  have h2 := P.spend s
  linarith [h1, h2]

theorem normalize {ι : Type} {M D : ℝ} (hM : 0 < M) (s : Finset ι)
    (F : ι → ι → ℝ)
    (h : ∀ m : s → ℝ, (∀ i, 0 < m i) → ∑ i, m i = M →
      (∑ i, ∑ j, if i=j then 0 else m i*m j*F i j) ≤ D*∑ i, (m i)^2)
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    off s m F ≤ D*∑ i ∈ s, (m i)^2 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [off]
  have hsum := Finset.sum_pos (fun i (_ : i ∈ s) => hm i) hs
  set k := M / ∑ i ∈ s, m i with hkdef
  have hk : 0 < k := div_pos hM hsum
  have hn : ∑ i : s, k * m i = M := by
    rw [← Finset.mul_sum]
    rw [show (∑ i : s, m i) = ∑ i ∈ s, m i from s.sum_attach m]
    rw [hkdef]
    field_simp
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else k*m i*(k*m j)*F i j) ≤
      D * ∑ i ∈ s, (k*m i)^2 := by
    have r := h (fun i => k*m i) (fun i => mul_pos hk (hm _)) hn
    simp_rw [← Finset.sum_attach s]
    simpa using r
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, if i=j then 0 else k*m i*(k*m j)*F i j := by
      have he : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by ext; simp [and_assoc]
      rw [off, he, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.1 = i.2
      · simp [h]
      · rw [ite_eq_left h, ite_eq_right h]; ring
    _ ≤ _ := h₁.trans (by rw [mul_left_comm (k^2)]; simp [mul_pow,← Finset.mul_sum])

private theorem layout_aux (hr : 0 < r) (hk : 1 ≤ K₀) (b : CoverAt A θ S d U c)
    (hs : Scenario G K₀ S d U D c) (e : Return)
    (hp : e.p ∈ A) (hl : 100 * (U+1) < logp e.p)
    (ha : e.Accurate d θ S.X U)
    (hrk : d.rank = true → spin = false ∧ e.ζ = 1) :
    LayoutBound A θ clear spin S.P S.X U D c e.ζ e.gap := by
  obtain ⟨R,cover⟩ := b e hp hl ha (fun h => (hrk h).2)
  refine ⟨R, ?_⟩
  intro n s x m σ hx sep hm t a
  refine normalize (lt_of_lt_of_le zero_lt_one (S.target_lb d)) s _ ?_ hm
  intro M hM hn
  let f (i : s) : ℝ := if spin && σ i then -1 else 1
  let cells (i : s) : Cell :=
    ⟨x i,a i,M i,hM i,f i,by unfold f; split; exact .inr rfl; exact .inl rfl⟩
  let P : Picture s A := {
    S := S, t := t, d := d, e := e, U := U, C := cells
    jitter_ok := hs.regime.hj
    inside := fun i => hx i i.property
    apart := fun i j h => sep.spaced i i.property j j.property
      (fun he => h (Subtype.ext he))
    avoid := fun i j k h => sep.avoid i i.property j j.property k k.property
      (fun he => h (Subtype.ext he))
    rank := fun h => ⟨(hrk h).2, fun i => by simp [cells,f,(hrk h).1]⟩
    span := hl
    prime := hp }
  refine le_trans (le_of_eq ?_) (use_margin P hr hk hs ha (cover P rfl rfl rfl rfl hn))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : mark spin (σ i) (σ j) = (P.C i).σ * (P.C j).σ := by
    change _ = f i * f j
    dsimp [mark,f]
    cases σ i <;> cases σ j <;> by_cases h : spin = true <;> simp [h]
  rw [mul_add,he]
  split <;> rfl

private theorem deliver {ζ : ℝ} (hs : Scenario G K₀ S d U D c) (hr : 0 < r)
    (hk : 1 ≤ K₀) (b : CoverAt A θ S d U c)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X))
    (hrk : d.rank = true → spin = false ∧ ζ = 1) :
    CellBound A θ clear spin S.P S.X U D c ζ := by
  have hp : 0 < 1 / exp (U/2+12*S.X) := by positivity
  refine ⟨max (100*(U+1)) (U/2+12*S.X), (1 / exp (U/2+12*S.X))^2, pow_pos hp 2, ?_⟩
  intro p hA hl k hK hc
  let e : Return := ⟨p,k,ζ,hK,hz.imp_right And.left⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  refine layout_aux hr hk b hs e hA h₁ ?_ hrk
  constructor
  · rw [exp_neg]
    have : U/2+12*S.X ≤ e.gap := le_trans (show U/2+12*S.X ≤ 2*logp e.p by
      have := logp_pos p
      change U/2+12*S.X ≤ 2*logp p
      linarith) e.large
    calc (exp e.gap)⁻¹ ≤ (exp (U/2+12*S.X))⁻¹ := inv_anti₀ (exp_pos _) (exp_le_exp.mpr this)
      _ ≤ 2 / exp (U/2+12*S.X) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (exp_pos _)]
        nlinarith [exp_pos (U/2+12*S.X)]
  · change √(1+ζ*cos (2*k*θ p)) + (1-ζ)/2*d.η ≤ _
    have hc' := abs_lt.mp hc
    have hsqrt : √(1+ζ*cos (2*k*θ p)) ≤ 1 / exp (U/2+12*S.X) := by
      have hle : 1+ζ*cos (2*k*θ p) ≤ (1 / exp (U/2+12*S.X))^2 := by
        rcases hz.imp_right And.left with h|h <;> rw [h] at hc' ⊢ <;> linarith [hc'.1, hc'.2]
      calc √(1+ζ*cos (2*k*θ p)) ≤ √((1 / exp (U/2+12*S.X))^2) := Real.sqrt_le_sqrt hle
        _ = 1 / exp (U/2+12*S.X) := Real.sqrt_sq hp.le
    have he : (1-ζ)/2*d.η ≤ 1 / exp (U/2+12*S.X) := by
      rcases hz with h|⟨h,hu⟩
      · rw [h]; linarith
      have he : d.η ≤ 1 / exp (U/2+12*S.X) := by
        rw [hs.regime.hj]
        exact (jitter_high _).trans (one_div_le_one_div_of_le (exp_pos _)
          (exp_le_exp.mpr (by linarith [S.big])))
      rw [h]; linarith
    have e2 : 2 / exp (U/2+12*S.X) = 1 / exp (U/2+12*S.X) + 1 / exp (U/2+12*S.X) := by ring
    rw [e2]
    linarith

def recipe (S : Scene) (rank : Bool) : Recipe where
  rank := rank
  N := if rank then ⌈S.X^12⌉₊ else 1
  η := jitter S.X
  pos := by
    split
    · exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_pow₀ S.big))
    · exact le_rfl
  test := by intro h; simp [h]
  jitter := jitter_pos _
  small := (jitter_high S.X).trans (by
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (100*S.X), S.big])
  integer := ⟨_,rfl⟩

theorem testRegime (S : Scene) : S.Regime (recipe S false) :=
  ⟨rfl, by simpa [recipe] using one_le_pow₀ (n:=13) S.big, by simp [recipe]⟩

/-- Three families of pictures. Long spans use only the specified hot palette. -/
def PictureTests (A : Set Nat.Primes) (θ : Nat.Primes → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
    CoverAt A θ S (recipe S false) S.X 0 ∧
    (∀ hx : 0 < S.X, S.P = Palette.hot hx →
      CoverAt A θ S (recipe S false) (S.X^27) 0 ∧
      CoverAt A θ S (recipe S true) (S.X^27) t)

def PictureSupply : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∃ (A : Set Nat.Primes) (t : ℝ), Aᶜ.Finite ∧ (e.r : ℝ) - 1 < t ∧
      PictureTests A e.θ t

theorem trial_zero (G : Gear r) {K₀ U : ℝ}
    (big : 10^20 * (K₀ + G.charge + G.g) ≤ S.X) (hu : U ≤ S.X^27) :
    Scenario G K₀ S (recipe S false) U (S.X^10) 0 :=
  ⟨testRegime S, hu, by simp [recipe], le_rfl, by simp [recipe], fun _ => rfl, big⟩

theorem trial_rank {t : ℝ} (ht : 0 ≤ t) (hG : G.charge - 4*G.g ≤ -2*t)
    (big : 10^20 * (K₀ + G.charge + G.g) ≤ S.X) (hx : 2 ≤ S.X)
    (hl : ∀ a, 2*S.X^4 ≤ S.P.c a) :
    Scenario G K₀ S (recipe S true) (S.X^27) (S.X^24) t := by
  have hx₁ := S.big
  have hround : ((recipe S true).N : ℝ) ≤ S.X ^ 13 := by
    change (⌈S.X ^ 12⌉₊ : ℝ) ≤ _
    calc
      _ ≤ S.X ^ 12 + 1 := (Nat.ceil_lt_add_one (pow_nonneg (by linarith only [hx₁]) 12)).le
      _ ≤ S.X ^ 12 * 2 := by linarith only [one_le_pow₀ (n := 12) hx₁]
      _ ≤ S.X ^ 12 * S.X := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = S.X ^ 13 := by ring
  refine ⟨⟨rfl, hround, fun _ => ⟨Nat.le_ceil _, hl⟩⟩, le_rfl, ?_, ht,
    fun _ => hG, by simp [recipe], big⟩
  exact (mul_le_mul_of_nonneg_right hround (by positivity)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ hx₁ (by decide))

private theorem short_at (S : Scene) {G : Gear r}
    (hr : 0 < r) (hX : 10^20 * (1 + G.charge + G.g) ≤ S.X)
    (b : CoverAt A θ S (recipe S false) S.X 0)
    (ζ : ℝ) (hz : ζ = 1 ∨ ζ = -1) :
    CellBound A θ clear true S.P S.X S.X (S.X^10) 0 ζ := by
  have hu : S.X ≤ S.X^27 := by simpa using pow_le_pow_right₀ S.big (show 1 ≤ 27 by decide)
  have sc := trial_zero (S := S) (U := S.X) (K₀ := 1) G hX hu
  have hsign : ζ = 1 ∨ (ζ = -1 ∧ S.X ≤ S.X) := hz.imp_right fun z => ⟨z,le_rfl⟩
  exact deliver (G := G) (A := A) (θ := θ) (K₀ := 1) (S := S) (d := recipe S false)
    (U := S.X) (D := S.X^10) (c := 0) (spin := true) (ζ := ζ) sc hr (le_refl (1:ℝ)) b hsign (by simp [recipe])

private theorem long_at (S : Scene) {G : Gear r} {t : ℝ}
    (hr : 0 < r) (hX : 10^20 * (1 + G.charge + G.g) ≤ S.X) (hx : 2 ≤ S.X)
    (ht : 0 ≤ t) (hG : G.charge - 4*G.g ≤ -2*t)
    (hl : ∀ a, 2*S.X^4 ≤ S.P.c a)
    (b₀ : CoverAt A θ S (recipe S false) (S.X^27) 0)
    (b₁ : CoverAt A θ S (recipe S true) (S.X^27) t) :
    CellBound A θ clear true S.P S.X (S.X^27) (S.X^10) 0 1 ∧
      CellBound A θ clear false S.P S.X (S.X^27) (S.X^24) t 1 := by
  have s₀ := trial_zero (U := S.X ^ 27) (S := S) (K₀ := 1) G hX le_rfl
  have s₁ := trial_rank (G := G) (S := S) (K₀ := 1) ht hG hX hx hl
  exact ⟨deliver (G := G) (A := A) (θ := θ) (K₀ := 1) (S := S) (d := recipe S false)
    (U := (S.X^27)) (D := S.X^10) (c := 0) (spin := true) (ζ := 1) s₀ hr le_rfl b₀ (Or.inl rfl) (by simp [recipe]),
    deliver (G := G) (A := A) (θ := θ) (K₀ := 1) (S := S) (d := recipe S true)
    (U := (S.X^27)) (D := S.X^24) (c := t) (spin := false) (ζ := 1) s₁ hr le_rfl b₁ (Or.inl rfl) (fun _ => ⟨rfl,rfl⟩)⟩

private theorem tests_of_pictures {t : ℝ} (ht : 0 < t) (pics : PictureTests A θ t)
    (G : Gear r) (hr : 0 < r) (hg : G.charge - 4*G.g ≤ -2*t) :
    CellShort A θ clear ∧ Hot A θ t := by
  have large := eventually_ge_atTop (10^20 * (1 + G.charge + G.g))
  constructor
  · filter_upwards [pics,large,eventually_ge_atTop 1] with X h hX hx P hp hn ζ hz
    let S : Scene := ⟨X,hx,P,hp,hn⟩
    have fin := short_at (A := A) (θ := θ) S (G := G) hr hX (h S rfl).1 ζ hz
    exact fin
  · refine ⟨24, by decide, ?_⟩
    filter_upwards [pics,large,eventually_ge_atTop 2] with X h hX hx hpos
    let S : Scene := ⟨X,by linarith only [hx],Palette.hot hpos,le_rfl, by
      change ((1 : ℕ) : ℝ) ≤ Real.exp (2 * X)
      rw [Nat.cast_one]
      exact Real.one_le_exp (by positivity)⟩
    obtain ⟨b₀,b₁⟩ := (h S rfl).2 hpos rfl
    rw [show (24:ℕ) + 3 = 27 by decide]
    have fin := long_at (A := A) (θ := θ) S (G := G) hr hX hx ht.le hg
      (fun a => (radius_mem hpos.le a).1) b₀ b₁
    exact fin

theorem window_of_pictures (supply : PictureSupply) : OneWindow := by
  intro e hu
  obtain ⟨A,t,hA,hgap,pics⟩ := supply e hu
  have h₁ : (1 : ℝ) ≤ e.r := by exact_mod_cast e.r_pos
  have ht : 0 < t := by linarith
  have hr : 0 < t + 1 := by linarith
  obtain ⟨G,hG⟩ := Gear.choose hr (show t < t + 1 by linarith)
  exact ⟨A,t,hA,hgap,tests_of_pictures ht pics G hr hG.le⟩

/-- Any bound for the actual picture plans at an accurate return suffices.
    A different R is permitted for each return. -/
theorem cover_of_plans (hr : 0 < r) (hk : 1 ≤ K₀)
    (s : Scenario G K₀ S d U D c)
    (plans : ∀ e : Return, e.p ∈ A → 100 * (U+1) < logp e.p → e.Accurate d θ S.X U →
      (d.rank = true → e.ζ = 1) →
      ∃ R : Tracks A θ, ∀ {I : Type} [Fintype I] (P : Picture I A),
        P.S = S → P.d = d → P.U = U → P.e = e →
        P.M = P.S.target P.d → P.plan.Bound G R clear K₀) : CoverAt A θ S d U c := by
  intro e hp hl ha he
  obtain ⟨R,hR⟩ := plans e hp hl ha he
  refine ⟨R, ?_⟩
  intro I inst P hS hd hU heq hm
  have hb := hR P hS hd hU heq hm
  subst S d U e
  exact margin_of_bound P hr s hm ha hk hb

theorem cover_of_budget (hr : 0 < r) (hk : 1 ≤ K₀) (b : Budget G R clear K₀)
    (s : Scenario G K₀ S d U D c) : CoverAt A θ S d U c := by
  apply cover_of_plans hr hk s
  intro e _ _ _ _
  exact ⟨R, fun P _ _ _ _ _ => b P.plan P.legal (fun _ => rfl)⟩

theorem pictures_of_budget {t : ℝ} (hr : 0 < r) (hk : 1 ≤ K₀)
    (b : Budget G R clear K₀) (ht : 0 ≤ t) (hG : G.charge - 4*G.g ≤ -2*t) :
    PictureTests A θ t := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop (10^20 * (K₀ + G.charge + G.g))] with X hx hX S heq
  subst X
  refine ⟨cover_of_budget hr hk b (trial_zero G hX ?_), ?_⟩
  · simpa using pow_le_pow_right₀ S.big (show 1 ≤ 27 by decide)
  · intro hp hP
    have hl : ∀ a, 2*S.X^4 ≤ S.P.c a := by
      rw [hP]
      exact fun a => (radius_mem hp.le a).1
    exact ⟨cover_of_budget hr hk b (trial_zero G hX le_rfl),
      cover_of_budget hr hk b (trial_rank ht hG hX hx hl)⟩

/-- One gear is enough. Its positive scale may differ from the integer rank. -/
def OneBudget : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∃ (A : Set Nat.Primes) (ρ : ℝ) (G : Gear ρ) (R : Tracks A e.θ) (K₀ : ℝ),
      Aᶜ.Finite ∧ 0 < ρ ∧ 1 ≤ K₀ ∧
      G.charge - 4*G.g < -2 * ((e.r : ℝ) - 1) ∧ Budget G R clear K₀

theorem pictures_of_one_budget (h : OneBudget) : PictureSupply := by
  intro e hu
  obtain ⟨A,ρ,G,R,k,hA,hr,hk,hG,b⟩ := h e hu
  let t := (4*G.g - G.charge)/2
  have ht : (e.r : ℝ) - 1 < t := by unfold t; linarith
  have h₁ : (1 : ℝ) ≤ e.r := by exact_mod_cast e.r_pos
  exact ⟨A,t,hA,ht,pictures_of_budget hr hk b (by linarith) (by unfold t; linarith)⟩

theorem endpoints_of_one_budget (h : OneBudget) : Core ∧ Full :=
  Stage2HotEndpoint (window_of_pictures (pictures_of_one_budget h))

end Conjectures.Bsd.W29

open Conjectures.Bsd.W29 in
theorem Conjectures.Bsd.Stage2Pictures (h : PictureSupply) : Core ∧ Full :=
  Conjectures.Bsd.Stage2HotEndpoint (window_of_pictures h)
end
end
