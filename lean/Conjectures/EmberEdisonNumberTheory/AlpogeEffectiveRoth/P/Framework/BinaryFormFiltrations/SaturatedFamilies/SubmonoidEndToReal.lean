module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.OnePoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : submonoidEnd_2 Λ M} {ε δ : ℝ}

def submonoidEndToReal (x : submonoidEnd_2 Λ M) : ℝ := ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x - x.ringHomEqSupport.toReal

theorem submonoidEndEqZero (s : OnePoint K) (y : M.F) : submonoidEnd_2.isIntegralToSubring s y (⊥ : submonoidEnd_2 Λ M) = 0 := by
  rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
theorem submonoidEndIdentity_2 (s : OnePoint K) (y : M.F) : submonoidEnd_2.isIntegralToSubring s y (⊤ : submonoidEnd_2 Λ M) = y.firstMoment := by
  rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
theorem botIdentity_7 : submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M) = 0 := by rw [← submonoidEnd_2.subEqBot_7, submonoidEnd_2.valueEqZero_43]
theorem submonoidEndEqZero_2 : submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M) = 0 := by rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.valueEqZero_43]
theorem submonoidEndEqZero_3 : submonoidEndToReal N z (⊥ : submonoidEnd_2 Λ M) = 0 := by simp [submonoidEndToReal, submonoidEndEqZero, botIdentity_7]
theorem submonoidEndEqSum : submonoidEndToReal N z (⊤ : submonoidEnd_2 Λ M) = ∑ v ∈ N, (z v).firstMoment := by simp [submonoidEndToReal, submonoidEndIdentity_2, submonoidEndEqZero_2]

theorem submonoidEndDistinct (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : (submonoidEnd_2.gen Λ f 𝔟 h).ringHomEqSupport ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (submonoidEnd_2.genLeENNReal f 𝔟 h)

theorem eNNRealAddNeTopNe (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) : (x ⊔ y).ringHomEqSupport ≠ ∞ ∧ (x ⊓ y).ringHomEqSupport ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (submonoidEnd_2.addBound_63 x y))

theorem submonoidEndBound_20 (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : onePoint Λ N z f 𝔟 ≤ submonoidEndToReal N z (submonoidEnd_2.gen Λ f 𝔟 h) := by
  simp only [onePoint, submonoidEndToReal, submonoidEnd_2.genIdentity_4]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.valueNonneg_33 (Λ.Q f).coe_nonneg)
    (submonoidEnd_2.genLeENNReal f 𝔟 h)) _

theorem submonoidEndBound_21 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : submonoidEnd_2 Λ M, rankDistance x y ≤ δ → ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x ≤ ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, radius (z v) := Finset.sum_nonneg fun v _ => valueNonneg _
  refine ⟨(ε / (∑ v ∈ N, radius (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (submonoidEnd_2.isIntegralToSubring v (z v) x - submonoidEnd_2.isIntegralToSubring v (z v) y) ≤ ∑ v ∈ N, radius (z v) * √(rankDistance x y) :=
    Finset.sum_le_sum fun v _ => submonoidEnd_2.subLeMatrix v (z v) x y
  have h₂ : √(rankDistance x y) ≤ ε / (∑ v ∈ N, radius (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (rankDistance x y)]

theorem toRealBound_4 (y : submonoidEnd_2 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : submonoidEnd_2 Λ M, x.ringHomEqSupport ≠ ∞ → rankDistance x y ≤ δ → y.ringHomEqSupport.toReal ≤ x.ringHomEqSupport.toReal + ε := by
  by_contra! supportLeLog
  choose x fin isOpenMemTarget lt using fun n : ℕ => supportLeLog (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.ringHomEqSupport ≤ ENNReal.ofReal (y.ringHomEqSupport.toReal - ε) :=
    submonoidEnd_2.cBound_2 x y _ (squeeze_zero (fun _ => valueNonneg_8 _ _) isOpenMemTarget tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).ringHomEqSupport)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).ringHomEqSupport)]) le
  linarith

theorem addBound_366 (y : submonoidEnd_2 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : submonoidEnd_2 Λ M, x.ringHomEqSupport ≠ ∞ → rankDistance x y ≤ δ → submonoidEndToReal N z x ≤ submonoidEndToReal N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := submonoidEndBound_21 (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := toRealBound_4 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [submonoidEndToReal]
  linarith

theorem submonoidEndLeToReal (hx : x.ringHomEqSupport ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance (submonoidEnd_2.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degree / Λ.Q f ≤ x.ringHomEqSupport.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, isOpenMemTarget, torsionPoints⟩ := x.genEqAeval hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, isOpenMemTarget.1, supCommInfCommEq x _ ▸ (submonoidEnd_2.iffSubBoundMonotone _ _ ε).2 isOpenMemTarget.2, torsionPoints⟩ ?_⟩
  rintro f - ⟨𝔠, h, isOpenMemTarget, torsionPoints⟩
  refine ⟨𝔠.pull Λ, (𝔠.pullIdentity_2 Λ).2.1.2 h, by rwa [submonoidEnd_2.subfieldEqAlgebraMap], torsionPoints.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pullIdentity_2 Λ).2.2, addEqMul_6, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem submonoidEndLeAdd (hx : x.ringHomEqSupport ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    rankDistance (submonoidEnd_2.gen Λ f 𝔟 h) x ≤ δ ∧ submonoidEndToReal N z x ≤ onePoint Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := submonoidEndBound_21 (Λ := Λ) N z (half_pos hε)
  filter_upwards [submonoidEndLeToReal hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, isOpenMemTarget, torsionPoints⟩
  refine ⟨𝔟, h, isOpenMemTarget.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (supCommInfCommEq x _ ▸ isOpenMemTarget.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [submonoidEnd_2.genIdentity_4] at this
  simp only [submonoidEndToReal, onePoint]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).LowStepFtopData R)
include hz

theorem addBound_420 (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x + submonoidEndToReal N z y ≤ submonoidEndToReal N z (x ⊔ y) + submonoidEndToReal N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := addBound_366 N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := addBound_366 N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, isOpenMemTarget, low⟩, limInProof_3, h', valuationIff_2, optionEquivLeftNeAeval⟩ :=
    ((submonoidEndLeAdd N z hx hε' hδ).and (submonoidEndLeAdd N z hy hε' hδ)).exists
  have evalBoundInProof := addBound_35 (submonoidEnd_2.gen Λ f 𝔟 h) x (submonoidEnd_2.gen Λ f limInProof_3 h') y
  rw [← submonoidEnd_2.genIdentity_8, ← submonoidEnd_2.genIdentity_2] at evalBoundInProof
  have := sup _ (submonoidEndDistinct f _ (h.algebraicIndependentAlgebraic h'))
    (by linarith [min_le_left δ₁ δ₂, valueNonneg_8 (submonoidEnd_2.gen Λ f _ (h.degreeOfLeN h')) (x ⊓ y)])
  have := inf _ (submonoidEndDistinct f _ (h.degreeOfLeN h'))
    (by linarith [min_le_right δ₁ δ₂, valueNonneg_8 (submonoidEnd_2.gen Λ f _ (h.algebraicIndependentAlgebraic h')) (x ⊔ y)])
  linarith [addBound_137 Λ (N := N) hz f h h', submonoidEndBound_20 (Λ := Λ) N z f (h.algebraicIndependentAlgebraic h'),
    submonoidEndBound_20 (Λ := Λ) N z f (h.degreeOfLeN h')]

theorem submonoidEndBound_13 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hx : x.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x ≤ submonoidEndToReal N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, existsIdealWellFoundedGt⟩ := addBound_366 N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, isOpenMemTarget, low⟩ := (submonoidEndLeAdd N z hx (half_pos hε) hδ).exists
  have evalBoundInProof := subBound_4 (submonoidEnd_2.valueNonnegPolynomialLe (Λ := Λ) d).monotone (submonoidEnd_2.clsIdentitySubmonoidEndEq d) (submonoidEnd_2.gen Λ f 𝔟 h) x
  rw [submonoidEnd_2.genIdentity_15] at evalBoundInProof
  linarith [existsIdealWellFoundedGt _ (submonoidEndDistinct f _ _) (evalBoundInProof.trans isOpenMemTarget), matrixIdentityDivLeDivOfNonnegLe Λ (N := N) d hz f h,
    submonoidEndBound_20 (Λ := Λ) N (fun v => d.mapFiltration (z v)) f (𝔟.tendstoIdentity_2 d h).1]
end Bounded

theorem submonoidEndIdentity (s : OnePoint K) (y : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd.isIntegralToSubring s y (L2Filtration.ofLatticeElement x) = submonoidEnd_2.isIntegralToSubring s y x :=
  L2Filtration.stepIocEq (submonoidEndEqZero s y) x

theorem continuousInProof_8 (s : OnePoint K) (x : submonoidEnd_2 Λ M) : Continuous fun y : M.F => submonoidEnd_2.isIntegralToSubring s y x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2Filtration.ofLatticeElement x)) fun y y' => ?_).continuous
  have := submonoidEnd.subLeDist (L2Filtration.ofLatticeElement x) s y y'
  rw [submonoidEndIdentity, submonoidEndIdentity] at this
  linarith

theorem tendstoGeAtTop_3 (x : submonoidEnd_2 Λ M) :
    Tendsto (fun A : ℝ≥0 => submonoidEndToReal N (fun v => (z v).truncate A) x) atTop (𝓝 (submonoidEndToReal N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuousInProof_8 v x).tendsto _).comp (z v).tendstoGeAtTop).sub_const _

theorem addBound_212 (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x + submonoidEndToReal N z y ≤ submonoidEndToReal N z (x ⊔ y) + submonoidEndToReal N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendstoGeAtTop_3 N z x).add (tendstoGeAtTop_3 N z y))
    ((tendstoGeAtTop_3 N z _).add (tendstoGeAtTop_3 N z _))
    fun A => addBound_420 N (fun v => (z v).lowIteEqLeft A) hx hy

theorem submonoidEndBound_5 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hx : x.ringHomEqSupport ≠ ∞) :
    submonoidEndToReal N z x ≤ submonoidEndToReal N (fun v => d.mapFiltration (z v)) (submonoidEnd_2.valueNonnegPolynomialLe d x) := by
  refine le_of_tendsto_of_tendsto' (tendstoGeAtTop_3 N z x) (tendstoGeAtTop_3 N _ _) fun A => ?_
  simpa only [FiniteMassSubmoduleSystem.LaxHom.mapFiltration, L2Filtration.stepIdentityApplyIteEq_2] using
    submonoidEndBound_13 N (fun v => (z v).lowIteEqLeft A) d hx

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
