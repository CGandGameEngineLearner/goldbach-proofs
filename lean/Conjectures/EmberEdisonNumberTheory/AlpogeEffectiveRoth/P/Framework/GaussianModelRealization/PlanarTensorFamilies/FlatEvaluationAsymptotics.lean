module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TendstoGtAdjoinIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.OneStrictBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

section dataAt
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : mvPolynomialMatrix A} (n : ℕ) {h : ℝ}

theorem zModLeRecInl (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (adjoinIdentityProductSubmodules (1 + h) c n).zMod_7 F - (1 + h + 7 * c.idealMembership) * Real.log (n + 1) -
      n * (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F ≤
    (evalEqZero 1 ((recInl_3 c n 1 h).up (-(recInl_3 c n 1 h).mvPolynomialInProof_4 F)) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F := by
  have h2 := mvPolynomialLeLog F c n zero_le_one hh hc
  have h3 := adjoinIdentityLeZMod F c n zero_le_one hh hc le_rfl
  rw [zModIdentity_86, adjoinIdentityProductSubmodules]
  linarith

theorem recInlLeZMod (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (evalEqZero 1 ((recInl_3 c n 1 h).up (-(recInl_3 c n 1 h).mvPolynomialInProof_4 F)) (c.evalIff (h / (1 + h)))).zMod_7 F ≤
      (n + h / (1 + h)) * (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F +
      (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) (c.evalIff 0)).zMod_7 F / (1 + h) - (adjoinIdentityProductSubmodules (1 + h) c n).zMod_7 F +
      (1 + 7 * (1 + h / (1 + h)) * c.idealMembership) * Real.log (n + 1) := by
  have h1 := zModBound_11 F 1 (recInlNeZero c n hc valueNeZero_43 1 (δ := 1) (h := h)) valueNeZero_43
    (recInlNeZero c n hc valueNeZero_43 0)
  have h3 := adjoinIdentityLeZMod F c n zero_le_one hh hc le_rfl
  have h4 := evalIffLeZMod F c n one_pos hh hc le_rfl
  rw [zModEqZero_6 F zero_le_one] at h1
  rw [zModIdentity_86, adjoinIdentityProductSubmodules]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F
  set P₀ := (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) (c.evalIff 0)).zMod_7 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.idealMembership * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.idealMembership * ν := by
    field_simp
    ring
  linarith
end dataAt

def eventuallyConstLt (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def ackBound (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (eventuallyConstLt σ b Ξ) / Ξ⌋₊

theorem tendstoAtTop_17 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (eventuallyConstLt σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [eventuallyConstLt]
  ring

theorem tendstoGtAckBound_2 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((ackBound σ b Ξ : ℝ) + 1) / Real.exp (eventuallyConstLt σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendstoAtTop_17 hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (ackBound σ b Ξ : ℝ) ≤ Real.exp (eventuallyConstLt σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem logBound_452 (σ b : ℝ) {Ξ : ℕ} (powerSeriesCoeff_13 : 0 < Ξ) : eventuallyConstLt σ b Ξ - Real.log Ξ ≤ Real.log (ackBound σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (eventuallyConstLt σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε : ℝ}

abbrev cMFieldProperties_10 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (ε : ℝ) (Ξ j : ℕ) : mvPolynomialMatrix (UniformDyadicSample I j) :=
  (cMFieldProperties_2 I j x).evalIff ((1 + ε) * Ξ)

theorem recInlIdentity (Ξ j : ℕ) : cMFieldProperties F I x b ε Ξ j = (recInl_3 (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) 1 ε).up
    (-(recInl_3 (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) 1 ε).mvPolynomialInProof_4 F) := by
  rw [cMFieldProperties_10, mul_comm]
  rfl

theorem tendstoGtIdealMembership (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (cMFieldProperties_10 I x ε Ξ j).idealMembership) elimDistinct (𝓝 0) :=
  (tendstoGtEvalIff I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
include hF hx hσ hvImpl hε

theorem elimDistinctLeAckBound {ϑ : ℝ} (h0 : 0 < ϑ) (hValuePos_4 : ϑ < 1 - gaussianRealReal_2 (valuationBound_22 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (1 + ε) * (Real.log (ackBound (valuationBound_22 I x) b Ξ + 1) + ackBound (valuationBound_22 I x) b Ξ * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) + Real.log ϑ) ≤
        (adjoinIdentityProductSubmodules (1 + ε) (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ)).zMod_7 F := by
  have hl : 0 < 1 + ε := by positivity
  have hdivImpl := tendstoGtAckBound_2 hσ b
  have hlim := (tendstoGtExpMax (valuationBound_22 I x) b).sub hdivImpl
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hValuePos_4, hdivImpl.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendstoGtAdjoinIdentity hF hx hvImpl hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, hexpImpl⟩ := tendstoLeExp F elimDistinct (valuationBoundFilter I) hl (tendstoGtIdealMembership hε.le Ξ)
    (tendstoGtEvalIff_3 hF hx hvImpl hl Ξ.cast_nonneg) hT (ackBound (valuationBound_22 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) = Real.exp (eventuallyConstLt (valuationBound_22 I x) b Ξ) := by
    rw [← Real.exp_add, eventuallyConstLt, neg_add_eq_sub]
  have hlowImpl := powLeN (ge_of_tendsto' hT fun _ => kroneckerMapTraceEnd.valueNonneg_16 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) hexpImpl
  rw [hQ] at hlowImpl
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hlowImpl
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have hNeInProof : (adjoinIdentityProductSubmodules (1 + ε) (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [kroneckerMapTraceEnd.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [expIdentity_7 F hNeInProof] at hj
  have differentiableOnEqExp := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at differentiableOnEqExp

theorem elimDistinctLeZMod {ϑ m : ℝ} (h0 : 0 < ϑ) (hValuePos_4 : ϑ < 1 - gaussianRealReal_2 (valuationBound_22 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), m ≤ (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F := by
  filter_upwards [elimDistinctLeAckBound hF hx hσ hvImpl hε h0 hValuePos_4] with Ξ powerSeriesCoeff_13
  set n := ackBound (valuationBound_22 I x) b Ξ
  have hP := tendstoGtEvalIff_2 hF hx hvImpl (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2
  have hlim := (((((tendstoGtIdealMembership (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [powerSeriesCoeff_13, valuationBoundFilter I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := zModLeRecInl F n hε.le (c := cMFieldProperties_10 I x ε Ξ j) (valueNeZero_76 x)
  rw [recInlIdentity]
  linarith

theorem atTopLeLog : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) ((cMFieldProperties_2 I j x).evalIff (ε * Ξ))).zMod_7 F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, hValuePos_4⟩ := exists_between (sub_pos.2 (oneStrictBound_10 hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [elimDistinctLeAckBound hF hx hσ hvImpl hε h0 hValuePos_4, eventually_gt_atTop 0] with Ξ powerSeriesCoeff_13 hpos
  have hν := mul_le_mul_of_nonneg_left (logBound_452 (valuationBound_22 I x) b hpos) hε.le
  rw [eventuallyConstLt] at hν
  set n := ackBound (valuationBound_22 I x) b Ξ
  have hP := tendstoGtEvalIff_2 hF hx hvImpl hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2
  have hP₀ := tendstoGtEvalIff_2 hF hx hvImpl hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendstoGtIdealMembership (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [powerSeriesCoeff_13, valuationBoundFilter I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := recInlLeZMod F n hε.le (c := cMFieldProperties_10 I x ε Ξ j) (valueNeZero_76 x)
  have hbEq : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [evalIffIdentity, evalIffIdentity, hbEq, zero_mul] at h4
  rw [mul_zero] at h3
  rw [recInlIdentity]
  linarith

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
