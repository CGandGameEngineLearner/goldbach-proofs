module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.FlatEvaluationAsymptotics

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε δ : ℝ}

private theorem evalIffEqZero_2 (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialInProof_4 F = 0 := by
  rw [evalIffEqMvPolynomial F hF hδ, recInlIdentity, mvPolynomialIdentity_114, add_neg_cancel, mul_zero]

private theorem evalIffNeZero {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] {u : mvPolynomialMatrix (UniformDyadicSample I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) u).T ≠ 0 := by
  have h := recInlNeZero (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) (δ := 1) (h := ε) (valueNeZero_76 x) hu s
  rw [recInlIdentity]
  exact h

private theorem evalIffBound_4 (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] (s a : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldProperties_2 I j x).evalIff a)).zMod_7 F ≤
      (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) ((cMFieldProperties_2 I j x).evalIff a)).zMod_7 F := by
  have h := zModBound_11 F s (τ := (cMFieldProperties F I x b ε Ξ j).evalIff δ) (u := (cMFieldProperties_2 I j x).evalIff a)
    (evalIffNeZero (valueNeZero_76 x) s) (valueNeZero_76 x) (evalIffNeZero valueNeZero_43 0)
  rwa [evalIffEqZero_2 hF hδ, add_zero] at h

theorem evalIffEqZero (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialInProof_4 F = 0 := evalIffEqZero_2 hF hδ Ξ j

theorem idealMembershipLeAdd (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (cMFieldProperties F I x b ε Ξ j).idealMembership ≤ 2 + ε := by
  filter_upwards [(tendstoGtEvalIff I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := UniformDyadicSample.nonempty_of_isPushforward h2
  have h3 := idealMembershipBound_2 (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) zero_le_one hε
  rw [recInlIdentity]
  exact h3.trans (by linarith)

private theorem zModLeEvalIff (hF : F.IsPositivelyHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (UniformDyadicSample I j)] :
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F ≤
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F := by
  have conv := evalIffBound_3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valueNeZero_43 (A := UniformDyadicSample I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := evalIffEqZMod F hF 1 hδ.1.le (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)
  have h0 : (evalEqZero 0 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F = 0 := evalIffEqZero_2 hF hδ.1.le Ξ j
  simp only [evalIffIdentity_6, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem elimDistinctLeEvalIff (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussianRealReal_2 (valuationBound_22 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p ≤ (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (mvPolynomialMatrix.subInProof_9 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (kroneckerMapTraceEnd.valueNonneg_16 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (oneStrictBound_10 hσ b)
  have differentiableOnEqExp : Real.log p / (1 + ε) < Real.log (1 - gaussianRealReal_2 (valuationBound_22 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, ht1Impl, ht2Impl⟩ := exists_between differentiableOnEqExp
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [elimDistinctLeZMod hF hx.1.1 hσ hvImpl hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 ht2Impl) hm] with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, valuationBoundFilter I] with j h1 h2
  rw [expIdentity_7 F (evalIffNeZero valueNeZero_43 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (zModLeEvalIff hF hδ)

private theorem elimDistinctLeM (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero δ ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldProperties_2 I j x).evalIff y)).zMod_7 F ≤ m := by
  obtain ⟨C, hC⟩ := atTopLeLog (b := b) hF hx hσ hvImpl hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have differentiableOnEqExp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have equationInProof := (((differentiableOnEqExp.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have hbig := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, equationInProof, hbig, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have hOneLeExp : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendstoGtEvalIff_2 hF hx hvImpl hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have hvalImpl : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, valuationBoundFilter I, hlim.eventually_lt_const (u := m) (by simpa [hvalImpl] using h2)]
    with j h5 h6Impl h7
  have conv := evalIffBound_3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valueNeZero_76 (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) hOneLeExp
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := evalIffEqZMod F hF 1 hδ.le (cMFieldProperties F I x b ε Ξ j) ((cMFieldProperties_2 I j x).evalIff (ε * Ξ))
  rw [mul_one, evalIffIdentity] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (evalIffBound_4 (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 hOneLeExp.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) hOneLeExp.1
  linarith

theorem elimDistinctLeP (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (cMFieldProperties_2 I j (aevalIffEvalIff x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hm2Impl⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * valuationBound_22 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hMatrixIdentity_14, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using hm2Impl)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have hSBound_5 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hSBound_5
  have hfarImpl := tendstoGtEvalIff_2 hF hx.1.1 hvImpl hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at hfarImpl
  have hlt : S * ((y / S) ^ 2 * valuationBound_22 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * valuationBound_22 I x ^ 2 / 2) = y ^ 2 * valuationBound_22 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * valuationBound_22 I x ^ 2 / 2) (by positivity) hδ.1 hSBound_5
    linarith
  filter_upwards [elimDistinctLeM hF hx.1.1 hσ hvImpl hε hδ.1 hy0 hm1] with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, valuationBoundFilter I, hfarImpl.eventually_lt_const hlt] with j h1 h2 h3
  have conv := evalIffBound_3 F (evalIffNeZero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (valueNeZero_76 (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have isOpenMemTarget := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have signIdentity := mul_le_mul_of_nonneg_left ((evalIffBound_4 (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (mvPolynomialMatrix.ZXCondition.reflImpl _) (eqvEvalIff hx.1.1 hy0).1) one_pos).trans ?_
  rw [expIdentity_7 F (evalIffNeZero (by exact valueNeZero_76 x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end ArithmeticProofFramework.FlatRealization
