module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeComapMapLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} (B : SpectralRepresentation X)

def setoidInProof_18 : Set (M.F × M.F) :=
  {g | ∃ δ : BoundedWeight (p := p), (∃ s t, s ≠ t ∧ g = ((B.ofWeight δ).pointFiltration s, (B.ofWeight δ).pointFiltration t)) ∨
    (∃ s, g = ((B.ofWeight δ).F (evalEqZero_13 s), (B.ofWeight δ).H (pointCovector s))) ∨ g = ((B.ofWeight δ).V, (B.ofWeight δ).V')}
theorem setoidMembership_4 (δ) {s t} (h : s ≠ t) : ((B.ofWeight δ).pointFiltration s, (B.ofWeight δ).pointFiltration t) ∈ setoidInProof_18 B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem setoidMembership_5 (δ s) : ((B.ofWeight δ).F (evalEqZero_13 s), (B.ofWeight δ).H (pointCovector s)) ∈ setoidInProof_18 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem topExactsInlMem (δ) : ((B.ofWeight δ).V, (B.ofWeight δ).V') ∈ setoidInProof_18 B := ⟨δ, .inr (.inr rfl)⟩
theorem setoidInProof_15 : ∀ g ∈ setoidInProof_18 B, L2Filtration.IsOpposite g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [setoidInProof_4 _ h, valueEqZero_32 _ (linearMapZeroApply s) (valueNeZero_113 s), zeroNeOneSub _]
theorem inlSetoid (δ ψ s) :
    L2Filtration.PairingsCancelOnSteps ((B.ofWeight δ).F (evalEqZero_13 s)) ((B.ofWeight δ).H (pointCovector s)) ((B.ofWeight ψ).F (pointVector s)) :=
  (B.topBoxCondition ψ δ).impTopSmulEq (linearMapZeroApply s) (valueNeZero_113 s) (valueNeZero_5 s) (.inl (valueEqZero_139 s))
theorem setoidInProof_16 (ψ) : ∀ g ∈ setoidInProof_18 B, L2Filtration.PairingsCancelOnSteps g.1 g.2 (B.ofWeight ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (matrixNonposMatrixIdentity (setoidInProof_4 _ h) (zeroNeOneSub _) ((B.topBoxCondition δ ψ).setoidInProof_5 s).1 ((B.topBoxCondition δ ψ).setoidInProof_5 t).1).1
  · rw [submoduleIdentityEqvEq _ s]
    exact stepInProof (valueEqZero_32 _ (linearMapZeroApply s) (valueNeZero_113 s)) (inlSetoid B δ ψ s)
      ((B.topBoxCondition ψ δ).impTopSmulEq (linearMapZeroApply s) (valueNeZero_113 s) (valueNeZero_135 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.topBoxCondition ψ δ).setoidInProof_5 ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [zModIdentity_16] at h₀
    exact stepInProof (zeroNeOneSub _) h₀ ((B.topBoxCondition ψ δ).setoidInProof_5 OnePoint.infty).2.1

def OnePointZModCondition (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, conePairing (z s) ((B.ofWeight δ).F (evalEqZero_13 s)) = 0 ∧ conePairing (z s) ((B.ofWeight δ).H (pointCovector s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem OnePointZModCondition.comapBound (hz : OnePointZModCondition B z) (δ s) :
    L2Filtration.PairingsCancelOnSteps ((B.ofWeight δ).F (evalEqZero_13 s)) ((B.ofWeight δ).H (pointCovector s)) (z s) :=
  ((setoidInProof_15 B _ (setoidMembership_5 B δ s)).sEqStep _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem OnePointZModCondition.topSetoidMembershipEq (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ s) :
    conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) = conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight ψ).F (pointVector s))) := by
  have topInProof := σ.topInProof _ (setoidMembership_5 B ψ s)
  have h₁ := matrixIdentity_36 σ.d topInProof (hz.comapBound ψ s)
  have h₂ := matrixIdentity_36 σ.d topInProof (inlSetoid B ψ ψ s)
  rw [submoduleIdentityEqvEq _ s, (σ.continuousContinuousEq (setoidMembership_5 B ψ s) (inlSetoid B ψ ψ s)).1,
    IdealIndRenameBindData.matrixBound topInProof ((topInProof.sEqStep _).1 h₂.1) ((topInProof.sEqStep _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem OnePointZModCondition.setoidBound_6 (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ s) :
    conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) / 2 ≤ conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight ψ).pointFiltration s)) := by
  have h₁ := matrixBound (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight ψ).F (pointVector s))) (σ.d.mapFiltration ((B.ofWeight ψ).H (pointCovector s)))
  have h₂ := matrixBound_10 σ.d (z s) ((B.ofWeight ψ).H (pointCovector s))
  rw [hz.topSetoidMembershipEq, pointFiltration, matrixEq, (σ.continuousContinuousEq (setoidMembership_5 B ψ s) (inlSetoid B ψ ψ s)).2, matrixIdentity_2]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def cardOnePoint (z : OnePoint (ZMod p) → M.F) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ : BoundedWeight (p := p)) : ℝ :=
  ∑ s, conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V)
theorem onePointIdentity : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem setoidEqZero_2 [IsAlgClosed K] (hM : M.mass = 1) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) {u} (hu : (B.ofWeight u).IsStarExtremal) :
    matrixInProof_54 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s)) = 0 := by
  have hn : ∀ s, radius ((B.ofWeight u).pointFiltration s) = radius ((B.ofWeight u).pointFiltration OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (valueNonneg _) (valueNonneg _), setoidEqPow, setoidEqPow]
  have h₁ : (p - 1) * radius ((B.ofWeight u).pointFiltration OnePoint.infty) = matrixInProof_54 (B.ofWeight u).pointFiltration := by
    rw [← show radius _ = _ from hu, PointHyperplaneModel.star, matrixInProof_54]
    simp only [_root_.one_smul]
  exact matrixEqZero_60 ((subAppEq_2 σ.d).trans hM) (fun s => σ.d.mapFiltration ((B.ofWeight u).pointFiltration s))
    (fun s t h => σ.topInProof ((B.ofWeight u).pointFiltration s, (B.ofWeight u).pointFiltration t) (setoidMembership_4 B u h))
    (fun s => (matrixIdentityLipschitzWithEq σ.d _).trans (hn s)) (h₁.trans_le (matrixBound_16 hM σ.d (B.ofWeight u).pointFiltration))

theorem OnePointZModCondition.powLeSum [IsAlgClosed K] (hM : M.mass = 1) (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) {u}
    (hu : (B.ofWeight u).IsStarExtremal) :
    matrixInProof_54 z ^ 2 ≤ (p + 1) * ∑ s, radius (z s) ^ 2 - 2 * cardOnePoint z σ u + 2 * radius ((B.ofWeight u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s) with hL
  have h₁ : matrixInProof_54 z ≤ ∑ s, dist (σ.d.mapFiltration (z s)) (L s) := by
    have h := matrixBound_82 ((subAppEq_2 σ.d).trans hM) (fun s => σ.d.mapFiltration (z s)) L
    rw [hL, setoidEqZero_2 hM σ hu, zero_add] at h
    exact (matrixBound_16 hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.mapFiltration (z s)) (L s) ^ 2 ≤ (p + 1) * radius (z s) ^ 2 -
      2 * conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight u).V) + 2 * radius ((B.ofWeight u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.setoidBound_6 σ u s
    rw [integrableOnEqIoi, hL, valuationIdentity_3, matrixIdentity_2, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, mul_pow, setoidEqPow]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.mapFiltration (z s)) (L s))
  rw [Finset.card_univ, onePointIdentity, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onePointIdentity, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => radius (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (valueNonneg _) h₁ 2).trans h₃).trans h₄

def setoidSmul (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ : BoundedWeight (p := p)) : ℝ :=
  cardOnePoint z σ ψ - (p + 1) * pairing (B.ofWeight ψ) (B.ofWeight c)
variable {c : BoundedWeight (p := p)}
theorem setoidSmulIdentity (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (t : ℝ≥0) (ψ) : setoidSmul z c σ (ψ.smul t) = t * setoidSmul z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [setoidSmul, cardOnePoint, pairing, boxIdentityBoxConditionEq h, flatMemEq, matrixEq, matrixIdentity_2, h.1]
  rw [← Finset.mul_sum, f, nullConditionEq, matrixIdentity_4]
  ring
def evalBoundInProof (B : SpectralRepresentation X) (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) : ℝ :=
  2 * ∑ s, radius (z s) + (p + 1) * radius ((B.ofWeight c).f 0)
theorem evalBoundNonneg : 0 ≤ evalBoundInProof B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => valueNonneg _))
    (mul_nonneg (by positivity) (valueNonneg _))
theorem setoidSmulBound (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ ψ') :
    setoidSmul z c σ ψ ≤ setoidSmul z c σ ψ' + evalBoundInProof B z c * dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) := by
  set ρ := dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) with hρ
  have h₁ : ∀ s, conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) ≤
      conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ').V) + radius (z s) * (2 * ρ) := fun s => by
    have h := matrixLeDist (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) (σ.d.mapFiltration (B.ofWeight ψ').V)
    have h' := (lipschitzWithInProof_3 σ.d).dist_le_mul (B.ofWeight ψ).V (B.ofWeight ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [matrixIdentityLipschitzWithEq] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (distLeReal_2 (B.topBoxCondition ψ ψ'))) (valueNonneg (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := matrixLeDist ((B.ofWeight c).f 0) ((B.ofWeight ψ').f 0) ((B.ofWeight ψ).f 0)
  rw [dist_comm, ← hρ, matrixIdentity, matrixIdentity ((B.ofWeight c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [setoidSmul, cardOnePoint, evalBoundInProof, pairing]
  linarith

def NumberFieldFinrankCondition_5 (B : SpectralRepresentation X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedWeight (p := p)) (C : ℝ) : Prop :=
  ∀ σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B), setoidSmul z c σ ψ ≤ C
theorem NumberFieldFinrankCondition_5.eNNRealBound {matrixInProof_953 ψ₁ ψ C} (h : NumberFieldFinrankCondition_5 B z c matrixInProof_953 C) (hs : IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ))
    (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) : setoidSmul z c σ ψ ≤ C + setoidSmul z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, haddImpl⟩ := σ.matrixIdentity_320 (setoidInProof_16 B ψ₁)
  have h₁ : cardOnePoint z σ ψ ≤ cardOnePoint z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.ofWeight ψ).V
  have h₂ : cardOnePoint z τ ψ₁ = cardOnePoint z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : cardOnePoint z τ ψ = cardOnePoint z τ matrixInProof_953 + cardOnePoint z τ ψ₁ := by
    have hk := setoidInProof_16 B matrixInProof_953 _ (topExactsInlMem B ψ₁)
    dsimp only at hk
    rw [cardOnePoint, cardOnePoint, cardOnePoint, ← Finset.sum_add_distrib, topParEq hs, (τ.continuousContinuousEq (topExactsInlMem B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => haddImpl (z s) (B.ofWeight matrixInProof_953).V
  have h₄ := h τ
  rw [setoidSmul] at h₄
  rw [setoidSmul, setoidSmul, hs.tendstoGtAtTop_4 (B.topBoxCondition matrixInProof_953 c) (B.topBoxCondition ψ₁ c)]
  linarith
theorem NumberFieldFinrankCondition_5.add {matrixInProof_953 ψ₁ ψ C₀ C₁} (h₀ : NumberFieldFinrankCondition_5 B z c matrixInProof_953 C₀) (h₁ : NumberFieldFinrankCondition_5 B z c ψ₁ C₁)
    (hs : IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ)) : NumberFieldFinrankCondition_5 B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.eNNRealBound hs σ).trans (by linarith [h₁ σ])
theorem NumberFieldFinrankCondition_5.evalBoundInProof_4 {ψ ψ' C ρ} (h : NumberFieldFinrankCondition_5 B z c ψ' C) (hρ : dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) ≤ ρ) :
    NumberFieldFinrankCondition_5 B z c ψ (C + evalBoundInProof B z c * ρ) :=
  fun σ => (setoidSmulBound σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ evalBoundNonneg))

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
