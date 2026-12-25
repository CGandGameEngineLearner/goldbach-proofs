module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellBoxCounting.Kernel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellBoxCounting.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem SubringGenEvalCanData.expLeRange (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation (t + a)) := by
  have rank := subIdentity_6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeValuation t)
  have image := powLePowLeftSuccLeSuccLe ((S.mvPolynomialMonomial_2 a).oneLeValuation t)
  have kernel := powLePowLeftSuccLeSuccLe (inf_le_inf_left (S.oneLeValuation t) (S.subBound_14 h))
  linarith

namespace RPosPiUnivIccTheory
variable (S : SubringGenEvalCanData dep)

private theorem subBound_42 {t t' : WittCoordinatePolynomials.elimInr dep → ℕ} (ht : t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellInProof S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation t') := by
  rw [framePreIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellInProof S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submoduleInProof_35 * cellInProof S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submoduleInProof_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem framePreIdentity_11 (a : ℝ) :
    ∑ t ∈ framePre (cellInProof S) a S.P.Δ, rank (S.oneLeValuation t) = rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreIdentity_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem framePreLeCard : ∑ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤
    5 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  simp only [inf_comm _ S.cardEqLinearMap]
  rw [← framePreIdentity_4 S.subInProof_79]
  refine le_trans (powLePowLeftSuccLeSuccLe (inf_le_inf_left _ (S.m.a.G.sBoundSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _]

private theorem finrankLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellInProof S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundInProof_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.factorialBound]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le

private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 ≤
      (framePre (cellInProof S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundInProof_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.factorialBound])) S.valuePos_41.le

private theorem subLeMul_8 {η : ℝ} (hη : η = (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeValuation t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundInProof_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6) ≤ (framePre (cellInProof S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_2 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeFinrank (T₂ := framePre (cellInProof S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeValuation t))
    (k := fun t => rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valueNonneg_5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_42 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [finrankLeNcard S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreIdentity_11, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreIdentity_11, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end RPosPiUnivIccTheory

theorem appIdentity_2 (dep : ι → ℕ) : DepCondition_6 dep fun S C => ∃ t, S.GeneralPositionImpl t C := by
  refine ⟨5 * (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := RPosPiUnivIccTheory.subLeMul_8 S rfl
  rw [RPosPiUnivIccTheory.framePreIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
