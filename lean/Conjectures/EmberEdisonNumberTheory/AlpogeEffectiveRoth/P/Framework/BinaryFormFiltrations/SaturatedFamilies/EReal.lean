module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ToOrderHomToOrderEmbedding
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

def eReal_5 (x : submonoidEnd_2 Λ M) : EReal := -(x.ringHomEqSupport : EReal)

theorem submonoidEndEqZero_2 : submonoidEnd_2.ringHomEqSupport (⊤ : submonoidEnd_2 Λ M) = 0 := submonoidEnd_2.subEqTop_4 (Λ := Λ) (M := M) ▸ submonoidEnd_2.valueEqZero_43 ⊤
theorem botIdentity_7 : submonoidEnd_2.ringHomEqSupport (⊥ : submonoidEnd_2 Λ M) = 0 := submonoidEnd_2.subEqBot_7 (Λ := Λ) (M := M) ▸ submonoidEnd_2.valueEqZero_43 ⊥

omit [Infinite K] in
private theorem eRealIffToENNReal {x : submonoidEnd_2 Λ M} {c : EReal} : c ≤ eReal_5 x ↔ c ≤ 0 ∧ x.ringHomEqSupport ≤ (-c).toENNReal := by
  rw [eReal_5, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem eRealSubmonoidEnd_2 : L2Filtration.DegERealBotData (eReal_5 : submonoidEnd_2 Λ M → EReal) where
  bot := by simp [eReal_5, botIdentity_7]
  top := by simp [eReal_5, submonoidEndEqZero_2]
  ne_top x := by simp [eReal_5]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [eReal_5, eReal_5, eReal_5, eReal_5, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact submonoidEnd_2.addBound_63 x y
  existsIdealWellFoundedGt := by
    let := RealValuedLattice.metricSpaceInProof (L := submonoidEnd_2 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact eRealIffToENNReal.2 ⟨(eRealIffToENNReal.1 (hx 0)).1, submonoidEnd_2.cBound_2 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (eRealIffToENNReal.1 (hx i)).2⟩

theorem eRealSubmonoidEnd : L2Filtration.DegMatrixCondition (eReal_5 : submonoidEnd_2 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [eReal_5, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [L2Filtration.stepEqBot]
  split_ifs <;> simp [eReal_5, submonoidEndEqZero_2, botIdentity_7]

theorem integrableEqStep_3 (ξ : submonoidEnd Λ M) : L2Filtration.polynomialMvPolynomial_2 eReal_5 0 ξ = ξ.matrixInProof_16 := by
  simp [L2Filtration.polynomialMvPolynomial_2, submonoidEnd.matrixInProof_16, eReal_5, sub_eq_add_neg]

theorem lowerSemicontinuousMatrix : LowerSemicontinuous (submonoidEnd.matrixInProof_16 : submonoidEnd Λ M → ℝ≥0∞) :=
  funext (integrableEqStep_3 (Λ := Λ) (M := M)) ▸ eRealSubmonoidEnd.lowerSemicontinuousDeg eRealSubmonoidEnd_2

theorem stepDistinct_3 {ξ : submonoidEnd Λ M} (fin : (range ξ.step).Finite) (h : ξ.MatrixSubmonoidEndCondition) (a : ℝ) : (ξ.step a).ringHomEqSupport ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := L2Filtration.stepIdentity_19 fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem matrixEqENNReal {ξ : submonoidEnd Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).ringHomEqSupport ≠ ∞) :
    ξ.matrixInProof_16 = ENNReal.ofReal (∫ a, (ξ.step a).ringHomEqSupport.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (L2Filtration.integrableGtStep_3 fin (fun S => S.ringHomEqSupport.toReal) (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), submonoidEnd.matrixInProof_16]

theorem rangeStrictBound_3 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε ∧ y.ringHomEqSupport ≤ ξ.ringHomEqSupport := by
  obtain ⟨y, fin, -, isOpenMemTarget, le⟩ := eRealSubmonoidEnd.rangeLtDeg eRealSubmonoidEnd_2 ξ hε
  rw [integrableEqStep_3, integrableEqStep_3] at le
  exact ⟨y, fin, stepDistinct_3 fin (ne_top_of_le_ne_top h le), isOpenMemTarget, ENNReal.toReal_mono h le⟩

theorem existsIsAlgebraicEval (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : submonoidEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).ringHomEqSupport ≠ ∞) ∧ dist ξ y < ε := by
  have dense := L2Filtration.denseMembership (𝒟 := {x : submonoidEnd_2 Λ M | x.ringHomEqSupport ≠ ∞}) (by simp [submonoidEndEqZero_2]) (by simp [botIdentity_7])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (submonoidEnd_2.addBound_63 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, isOpenMemTarget⟩ := x.2 _ (half_pos hδ)
      exact ⟨submonoidEnd_2.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (submonoidEnd_2.genLeENNReal f 𝔟 h),
        ((submonoidEnd_2.iffSubBoundMonotone x (submonoidEnd_2.gen Λ f 𝔟 h) _).2 isOpenMemTarget).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, isOpenMemTarget⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, isOpenMemTarget⟩

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
