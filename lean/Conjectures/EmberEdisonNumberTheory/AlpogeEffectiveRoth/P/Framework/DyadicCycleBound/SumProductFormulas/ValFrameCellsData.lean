module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.GoodEqInr
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.FrameLeCoreCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.InrGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.SubalgebraGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ValuationFilterCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure ValFrameCellsData (𝓛 : MatrixSubmoduleSrcData) (V : Val) (frameInProof : Frame) (p : AddBoxData)
    (y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.epImpl
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : frameInProof.H 0 = h
  H1 : frameInProof.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : frameInProof.H (r - 1) = h
  Hw : ∀ j, frameInProof.H j < 2 ^ w
  ok : V.SubringLamCondition frameInProof.D 0 r
  b1Impl : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b
  b2Impl : 2 * frameInProof.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  powerSeries : 10 ^ 8 ≤ 𝓛.T
  traceEnd : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (actionInProof_13 + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x
  x2Impl : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.subalgebraValuationSubring
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.subalgebraValuationSubring) +
    10 ^ 4 * 2 ^ 𝓛.l * ((actionInProof_13 + 𝓛.l + 𝓛.H + 2) * card 𝓛.matrixSubmodule + (𝓛.l + 2) * card 𝓛.matrixSubmodule_4) ≤ modularFormEta
  w1Impl : (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + frameInProof.D < 2 ^ w
  inlGt : 10 ^ 7 * (10 ^ 5 * (modularFormEta + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.valuationSubringInProof + 𝓛.T) ≤ y
  hPowLeMatrix : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixInProof_10
  c1 : h / frameInProof.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.matrixSubmodule_4 * 2 ^ (𝓛.l + 1) + card 𝓛.matrixSubmodule * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  hCardBound_3 : card 𝓛.TwoNegCondition * (card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) + toSubmoduleInProof_3) * 2 ^ 𝓛.T + m₃ ≤ m₁
  hAddLeC : (𝓛.H + 3) * (g + m₁) ≤ c
  hFrameBound_2 : (m + p.cm) * 2 ^ 𝓛.T + h / frameInProof.D + 1 ≤ m₃
  hFrameLeH : (𝓛.H + 4) * (g + m₃) + frameInProof.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.matrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ frameInProof.s
  mvPolynomialInProof_4 : 4 * r * (2 * (frameInProof.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.matrixSubmodule_4 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.matrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ frameInProof.Δ

section
open PrimeCharPCondition_11
variable {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData} {y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ}
  (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta)
include n

private lemma ValFrameCellsData.valEqSubmodule (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 actionInProof_13)
    {submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3}
    (hB : ∀ j, ArgCondition (p.s + card 𝓛.subalgebraValuationSubring) p.α (submoduleInProof_39 j)) :
    ∃ U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y U ∧ ∀ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∃ δ : matrixInProof_398 𝓛, ∀ xl ofRealMulVec,
      comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentity_5 h * U (valuationSubringInProof_27 δ xl ofRealMulVec)) = adjoinEqTop (xl = ofRealMulVec) / 2 +
        comapBoundZeroLeOneLe frameInProof.H r (rangeIdentity_5 h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun j z a b => submoduleInProof_39 j (algebraicIndependentAlgebraic z a b)) xl ofRealMulVec) := by
  have hCellsIdentity := (inrGt_6 hψ hn n.cells n.powerSeries n.traceEnd n.x1 n.x2Impl submoduleInProof_39 hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, hvalImpl⟩ := valEqFinsupp (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w1Impl
    (by have := n.b2Impl; omega) (valSubalgebraGt n.ok n.b1Impl n.b2Impl hCellsIdentity)
  obtain ⟨U, hU, hδ⟩ := integralBound_3 (h₀ := h₀) (y := y) hΨ n.hPowLeMatrix (by
    have h1 := n.inlGt
    have h2 := n.powerSeries
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun PrImpl => (hδ PrImpl).imp fun δ H xl ofRealMulVec => ?_⟩
  have h0 := finsuppEqPow_4 (H := frameInProof.H) (by rw [n.H0, n.hh]; omega)
  have h1 := hvalImpl PrImpl (valuationSubringInProof_27 δ xl ofRealMulVec)
  simp only [submoduleIdentity_57, valuationSubringIdentity_9, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, rangeIdentity_5, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = ofRealMulVec
  · simp [q]; field_simp
  · simp [q]

private lemma ValFrameCellsData.split {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} (hψ : 𝓛.InjectiveInlCondition) {U : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3} {PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x}
    (H : ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ z, CoeffSupportCondition 0 1 (L z)) → ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
      CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * U z))
        (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 z))))
    (δ : matrixInProof_398 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) :
    CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (rangeIdentity_5 h * U (valuationSubringInProof_27 δ xl ofRealMulVec))) (comapBoundZeroLeOneLe frameInProof.H (1 + k₀)
      (rangeIdentity_5 h * PrImpl.natDegreeIdentity (uniformMordellCountSharpEqRoot δ) (fun _ z a b => 𝓛.oneLeValuation (submoduleInProof_98 E) z * adjoinEqTop (a = b)) xl ofRealMulVec)) := by
  have h1 := H (fun z => adjoinEqTop (z = valuationSubringInProof_27 δ xl ofRealMulVec) * rangeIdentity_5 h) (fun z => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (rangeIdentity_29 h)) (by
    rw [Fintype.sum_eq_single (valuationSubringInProof_27 δ xl ofRealMulVec) fun z hz => by simp [hz]]
    simpa using powBoundInProof_145 (rangeIdentityLePow frameInProof.valuePos_26 h) n.c1)
  simp only [mul_assoc, sumIdentity_4] at h1
  have hl := valuationSubringIdentity_9 δ xl ofRealMulVec 0
  have hr := valuationSubringIdentity_9 δ xl ofRealMulVec 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [goodEqInr PrImpl hψ n.cells, submoduleIdentity_57] at h1
  change CoreCondition _ _ (comapBoundZeroLeOneLe _ _ (_ * PrImpl.natDegreeIdentity _ _ (𝓛.mulMemOfReal 0 _) (𝓛.mulMemOfReal 1 _))) at h1
  rwa [hl, hr] at h1
end

open PrimeCharPCondition_11 in
theorem midCells {𝓛 : MatrixSubmoduleSrcData} {V : Val} {frameInProof : Frame} {p : AddBoxData} {y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta : ℕ}
    (n : ValFrameCellsData 𝓛 V frameInProof p y k₀ k₁ r h h₀ x actionInProof_13 c₁ c m toSubmoduleInProof_3 g m₁ m₃ b w modularFormEta) {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} (hψ : 𝓛.InjectiveInlCondition)
    (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 actionInProof_13) (hE : ∀ z, idealEqLog frameInProof.D (E z) ≤ 2 ^ toSubmoduleInProof_3 ∧ CoeffSupportCondition 0 (1 + k₀) (E z))
    (dualNumber_2 : ∀ f : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, @subalgebraInProof_7 Val.aevalEqZero_2 _ _ y f →
      ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ z, CoeffSupportCondition 0 1 (L z)) → ∑ z, idealEqLog frameInProof.D (L z) ≤ 2 ^ c₁ →
        CoreCondition (2 * k₀ / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H 1 (∑ z, L z * f z))
          (comapBoundZeroLeOneLe frameInProof.H (1 + k₀) (∑ z, L z * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      MidSubmonoidEndCondition frameInProof 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid hIsWeightedHomogeneousGtOne hmid shiftInProof_6 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose submoduleInProof_39 hB hNatDegreeLeN_3 submoduleInProof_706 using fun j : Fin (𝓛.H + 1) =>
    (shiftInProof_6 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.epImpl) (by omega) (by have := hj j p.epImpl; omega)).mvPolynomialIdentity_6 𝓛.subalgebraValuationSubring n.faces
  obtain ⟨U, hU, hδ⟩ := n.valEqSubmodule hψ hn hB
  obtain ⟨PrImpl, primeInProof_32⟩ := dualNumber_2 U hU
  obtain ⟨δ, hδ⟩ := hδ PrImpl
  have g1 := n.g1
  have hCardBound_3 := n.hCardBound_3
  have hFrameBound_2 := n.hFrameBound_2
  have hFrameLeH := n.hFrameLeH
  rw [add_mul] at g1 hFrameBound_2
  have hPowEqLeOfAddLeLeft : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left hFrameBound_2)
  have hΓ : card 𝓛.subalgebraInProof_8 ≤ 2 ^ g := cardIdentity_55.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.subringMvPolynomial ≤ 2 ^ g := cardIdentity_56.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + frameInProof.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at hFrameLeH; omega
  have hFrameIdentity_18 : ∀ j z (a b : zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F), idealEqLog frameInProof.D (mid j z * adjoinEqTop (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    mulLePow_22 (powBoundInProof_145 (hmid j z).1 (by omega)) (SignTypeExactsCondition.adjoinEqTop _)
  have hMidIdentity_2 : ∀ j z (a b : zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F), CoeffSupportCondition 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * adjoinEqTop (a = b)) :=
    fun j z a b => (hmid j z).2.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl
  have hFrameGtIdentity := frameGt_3 PrImpl (uniformMordellCountSharpEqRoot δ) h (r := r) (fun j => frameGtMul (hIsWeightedHomogeneousGtOne j)) (by omega) (by omega)
    (fun j z a b => (submoduleInProof_273 (fun z => (hE z).2) z).mul (SignTypeExactsCondition.adjoinEqTop _).epImpl) hMidIdentity_2
    (fun j z a b => mulLePow_22 (powBoundInProof_145 (submoduleLeCard_2 (fun z => (hE z).1) z) (by omega)) (SignTypeExactsCondition.adjoinEqTop _))
    (fun j z a b => powBoundInProof_145 (hFrameIdentity_18 j z a b) (by omega)) (by omega) hΓ hS n.hAddLeC
  have pure := coreConditionFrame PrImpl (uniformMordellCountSharpEqRoot δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (hMidIdentity_2 j z a b).mono le_rfl (by have := hj j k₁; omega)) hFrameIdentity_18 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have hFrameGtIdentity_2 := frameGt_3 PrImpl (uniformMordellCountSharpEqRoot δ) h (r := r) (fun j => submoduleInProof_706 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (hMidIdentity_2 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (hNatDegreeLeN_3 j _).2) hFrameIdentity_18
    (fun j z a b => powBoundInProof_145 (hNatDegreeLeN_3 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at hFrameGtIdentity_2
  obtain ⟨A, hA, ha, hc⟩ := rankLeCoreCondition (r := r) (fun xl ofRealMulVec => hδ xl ofRealMulVec ▸ n.split hψ primeInProof_32 δ xl ofRealMulVec) hFrameGtIdentity pure hFrameGtIdentity_2
    (by omega)
  refine accAcc (R := 4 * r * (2 * (frameInProof.D * h) + 1) ^ r * card 𝓛.subalgebraInProof_8) cardIdentity_56 A (hA.trans ?_) ha hc n.acc
    (cardIdentity_55 (𝓛 := 𝓛) ▸ n.mvPolynomialInProof_4)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.epImpl : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end ArithmeticProofFramework.DyadicCycleBound
