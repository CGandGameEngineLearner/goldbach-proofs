module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DistLeLam

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open RadialMetricAction ENNRealIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem distLeAdd_16 [Fintype Γ] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • entropyFiltration W E) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {y : W.M.F} (hy : IsFixedByStabilizer E y) {β γ Q : ℝ}
    (low : IndepDistCondition β x E id y) (high : DistSubmoduleCondition β (locInProof_3 E y) x) (hγ : radius (polynomialIff y) + β ≤ γ) (hQ : radius (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := eqvEqY hE hy
  have powBoundInProof : radius (x E) ^ 2 - β * radius (x E) ≤ conePairing (x E) y := powLeMatrix hx h hE.1 (f := id) hE hy low
  have oneBound := polynomialIffBound eqv hx high hE
  rw [base] at oneBound
  obtain ⟨E', hEImpl, i'⟩ := isRatLeSqrt Γ hE.1
  have hValuePos_27 : 0 ≤ β := dist_nonneg.trans (low E' hEImpl i')
  have p0 := valueNonneg (polynomialIff y)
  have x0 := valueNonneg (x E)
  have sq : radius y ^ 2 ≤ (radius (x E) + γ) ^ 2 := pow_le_pow_left₀ (valueNonneg y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [integrableOnEqIoi, matrixIdentity]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section OnePointZModCondition
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstantsImpl W n lam η} (ok : SubringLamCondition (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
  {spanUniv_3 : W.M.F} (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 η lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : radius (polynomialIff spanUniv_3) ≤ π)
include mid hE
omit [W.IsDense] in
theorem submoduleMatrix_92 (v : ℤ) : IsFixedByStabilizer (pairVariables E₁ E₂) (yh (isHomogeneousMemAlgebraMap E₁ E₂ v)) :=
  (mid.eqv.aevalEqU (indepIff.1 (shiftZMod hE v)).1).mono (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) v)
include ok hp hj hysImpl hπ
theorem lamSpanUniv_2 (hτ : 0 ≤ τ) :
    IndepDistCondition (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (isHomogeneousMemAlgebraMap E₁ E₂ 6) id (projFixedByStabilizer (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3) :=
  lamSpanUniv ok hp hj (.inr rfl) hE.1 (indepIff.1 hE).2.1 (submoduleInjective_2 _ _) (submoduleInjective _ _)
    (fun v => submoduleMatrix_92 mid hE (toNNRealSubmodule v)) (fun _ _ hL iL => mid.low _ _ (finTwoArrowEquivLinearIndependent hL (indepIff.1 (shiftZMod hE _)).1
      (indepInProof_2 iL (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) _)))) hysImpl hπ
    (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) 6) ((valueEqZero_28 fun _ h => h rfl).trans_le hτ)
theorem lamLoc :
    DistSubmoduleCondition (3 * δ + 2 * √(20 * lam * ℓ * π)) (locInProof_3 (isHomogeneousMemAlgebraMap E₁ E₂ 6) (projFixedByStabilizer (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3)) (T.q j) := by
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hq := T.hLtInProof_2 j hj
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  replace hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := addIdentity_70 hE hi.symm (submoduleInjective A₁ A₂) (submoduleInjective_2 A₁ A₂)
  have hIndepIffIdentity_3 := (indepIff.1 hA).2.1
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have fL : ∀ s, IsDeterminedBy (isHomogeneousMemAlgebraMap A₁ A₂ s) (pairVariables A₁ A₂) := shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _)
  have fL' : ∀ s, IsDeterminedBy (isHomogeneousMemAlgebraMap E₁ E₂ s) (pairVariables E₁ E₂) := shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _)
  have affineInProof : ∀ s, IsUniformLocal (isHomogeneousMemAlgebraMap A₁ A₂ s) := fun s => (indepIff.1 (shiftZMod hA s)).1
  have hIndepIffIdentity_5 : ∀ s, IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ s) := fun s => (indepIff.1 (shiftZMod hE s)).1
  have hMonoIdentity_10 : ∀ s, IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) (isHomogeneousMemAlgebraMap A₁ A₂ s)) := fun s =>
    finTwoArrowEquivLinearIndependent (hIndepIffIdentity_5 s) (affineInProof s) (hi.symm.mono (fL' s) (fL s))
  have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = isHomogeneousMemAlgebraMap A₁ A₂ s := fun s => vIdentity σA (fL s)
  have hLocEqVIdentity_2 : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap E₁ E₂ s) = fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + isHomogeneousMemAlgebraMap A₁ A₂ s ω := fun s => by
    rw [locIdentity_7, σ₁, σ₂, addIdentity_87]
  have hSpanUnivEqSubmoduleLoc : IsFixedByStabilizer (pairVariables E₁ E₂) spanUniv_3 := hysImpl ▸ submoduleLoc hp hE.1
    (fun v => submoduleMatrixGt (submoduleMatrix_92 mid hE _) (submoduleMatrix_7 ((hG.eqv.aevalEqU hIndepIffIdentity_4).mono (submoduleInjective_2 _ _)) _)) _
  have main := distLeLam_6 ok hp hj (.inl rfl) hA hi hIndepIffIdentity_4 (submoduleInjective_2 _ _) (fun v => submoduleMatrix_92 mid hE (toNNRealSubmodule v)) σ (δ := δ)
    ?_ (fun v => ?_) hysImpl hπ
  rotate_left
  · rw [isometrySmulLipschitzWithEq, hG.eqv σ _ hIndepIffIdentity_3, hG.eqv σ _ hIndepIffIdentity_4, σ₂, vIdentity σA (submoduleInjective_2 _ _), boxMidIdentityEq, boxMidIdentityEq (T.G j A₂)]
    exact T.hLe_15 j hj.le _ _ (finTwoArrowEquivLinearIndependent hIndepIffIdentity_4 hIndepIffIdentity_3 (hi.symm.mono (submoduleInjective_2 _ _) (submoduleInjective_2 _ _)))
  · rw [isometrySmulLipschitzWithEq, smul_comm σ, (T.eqvReflInd j hj).eqv σ _ (affineInProof _), trivSqZeroExtToRingHom, mid.eqv σ _ (hIndepIffIdentity_5 _), hLocEqVIdentity_2, boxMidIdentityEq,
      boxMidIdentityEq (_ • T.f j _)]
    exact mid.high _ _ (hMonoIdentity_10 _)
  have part : moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) = pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) fun ω => isHomogeneousMemAlgebraMap E₁ E₂ 6 ω + isHomogeneousMemAlgebraMap A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqVIdentity_2 6) ω)
  have proj := (distBound_57 (g := σ) (Z := pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) (part ▸ by traceDivisibilityY) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [indepGtMonoEq (indepIff.1 (shiftZMod hA 6)).2.2 (indepInProof_11 hi 6) (fL' 6) (hq.isCentered _ (affineInProof 6)) (hq.eqv.aevalEqU (affineInProof 6))
    ((hG.isCentered _ hIndepIffIdentity_3).smul _) (submoduleMatrix_7 (hG.eqv.aevalEqU hIndepIffIdentity_3) _) hSpanUnivEqSubmoduleLoc, isometrySmulLipschitzWithEq, hq.eqv σ _ (affineInProof 6), trivSqZeroExtToRingHom] at proj
  obtain ⟨eqv, base⟩ := eqvEqY (hIndepIffIdentity_5 6) (submoduleMatrix_11 (isHomogeneousMemAlgebraMap E₁ E₂ 6) spanUniv_3)
  refine sumInProof_3 eqv hq.eqv (hMonoIdentity_10 6) ?_
  rwa [← hLocEqVIdentity_2, locIdentity_6 (submoduleMatrix_11 _ spanUniv_3), base, boxMidIdentityEq, boxMidIdentityEq _ (T.q j _)]
end OnePointZModCondition

variable {s : Sc} {T : TowerConstantsImpl W n s.lam s.subringMembership} {κ ℓ δ : ℝ} (ok : SubringLamCondition (p ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairFilterLogUpdateCommData s (p ^ n) q q')
  {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : SubmoduleSubmoduleConditionCondition T j δ yh)
include ok hj mid
omit hp in
theorem distLeLam_8 {E₁ E₂ E₁' E₂' : MixedSampleSpace → ZMod (p ^ n)} {V₁ V₂ : MixedSampleSpace → ℤ} (h₁ : FilterPrimesPrimesCondition s E₁ V₁) (h₂ : FilterPrimesPrimesCondition s E₂ V₂)
    (h₁' : FilterPrimesPrimesCondition s E₁' V₁) (h₂' : FilterPrimesPrimesCondition s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.binEntropyBound.isOpenMemTarget mid.eqv mid.up h₁.1 h₁'.1 (powBoundInProof_59 h₁ h₁')
  rw [ok.lamIdentity_12] at this
  linarith [distBound (yh E₁) (s.lamIdentity • T.G j E₂) (yh E₁') (s.lamIdentity • T.G j E₂'), distLeLam_3 (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem distLeLam_5 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h₁ : FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X)) (h₂ : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y)) :
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧ ∀ E₁' E₂', FilterPrimesPrimesCondition s E₁' (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂' (lieLeNorm B.Y) →
      dist z (yh E₁' ⊞₂ s.lamIdentity • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hValuationIdentityIdentity_6 := (B.valuationIdentity_2 sz.two sz.vIdentity_2).1
  refine ⟨projFixedByStabilizer (pairVariables B.X B.Y) (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂), submoduleMatrix_11 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have isOpenMemTarget := distBound_30 (pairVariables B.X B.Y) (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [isometrySmulLipschitzWithEq, mid.eqv g _ h₁.1, smul_comm g, (T.eqvReflSubmoduleMatrix j hj.le).eqv g _ h₂.1]
    exact distLeLam_8 ok hj mid (locInProof_7 h₁ hValuationIdentityIdentity_6 (by traceDivisibilityY) hg) (locInProof_7 h₂ hValuationIdentityIdentity_6 (by traceDivisibilityY) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add isOpenMemTarget (distLeLam_8 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem lamLeSubmoduleZMod : ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
    (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
      dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ π →
      radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) →
        dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.valuationIdentity_2 sz.two sz.vIdentity_2
  obtain ⟨hSubmoduleZModIdentity_3, setoidInProof_20, powDivisibility⟩ := indepIff.1 (sz.submoduleZMod_18 B 6)
  have sh := sz.share
  have dimSep := sz.powNonneg
  obtain ⟨hMid_10, hMid_6, hMid_11⟩ := sz.mulEqCard _ hSubmoduleZModIdentity_3
  obtain ⟨EsImpl, us, is, psImpl⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm (submoduleZMod_4 B 6))) powDivisibility (fun _ _ e => by rw [submoduleInProof_2, submoduleInProof_2, lieLeNorm, lieLeNorm, e]) hMid_6
  obtain ⟨E₀, u₀, p₀⟩ := sz.subMemQ _ setoidInProof_20
  obtain ⟨E₂, lamSubmodule, i₂, p₂⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm B.Y)) is.symm (by traceDivisibilityY) u₀
  replace psImpl := psImpl.trans hMid_11
  replace p₂ := p₂.trans p₀
  have hIndepIdentity_5 : Indep E₂ (pairVariables EsImpl (submoduleZMod_4 B 6)) := indepInProof_3 i₂ (submoduleInjective _ _)
  set E₁ := isHomogeneousMemAlgebraMap EsImpl E₂ (-6)
  have hE : IsUniformLocal (pairVariables E₁ E₂) := shiftZMod (finTwoArrowEquivLinearIndependent us lamSubmodule (indepInProof_2 hIndepIdentity_5 (submoduleInjective _ _)).symm) _
  have powEqDet : isHomogeneousMemAlgebraMap E₁ E₂ 6 = EsImpl := funext fun ω => by simp [E₁, isHomogeneousMemAlgebraMap]
  have p₁ := sz.submoduleLePow B psImpl p₂
  have hLamSubmoduleIdentity : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) := ⟨lamSubmodule, by linarith⟩
  have hSubmoduleZModIdentity_16 : ∀ v : Fin 3, FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) (lieLeNorm (submoduleZMod_4 B (toNNRealSubmodule v))) := fun v =>
    ⟨(indepIff.1 (shiftZMod hE _)).1, by linarith [sz.submoduleLePow_3 B p₁ p₂ (revertNeZeroLe v)]⟩
  obtain ⟨z, subringInProof_8, isOpenMemTarget⟩ := distLeLam_5 ok hj B sz mid ⟨(indepIff.1 hE).1, by linarith⟩ hLamSubmoduleIdentity
  refine ⟨z, subringInProof_8, isOpenMemTarget, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z
  have primeInProof : IsFixedByStabilizer (pairVariables B.X B.Y) u := submoduleLoc hp uXY.1 (fun v => smulMono B subringInProof_8 _) _
  set spanUniv_3 := isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂ with hysImpl
  have xEqZero : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables E₁ E₂) (yh (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E₂) := fun v =>
    submoduleMatrixGt (submoduleMatrix_92 mid hE _) (submoduleMatrix_7 (((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU lamSubmodule).mono (submoduleInjective_2 _ _)) _)
  have close : dist spanUniv_3 u ≤ 3 * e := by
    refine (distBound_42 hp hE.1 uXY.1 xEqZero (fun v => smulMono B subringInProof_8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (isOpenMemTarget _ _ (sz.submoduleZModLoc B (hSubmoduleZModIdentity_16 v)) (sz.locBox B hLamSubmoduleIdentity (toNNRealSubmodule v))).trans he
    rwa [← _root_.dist_smul (B.g (toNNRealSubmodule v)), isometrySmulLipschitzWithEq, smul_comm (B.g _), mid.eqv _ _ ((hSubmoduleZModIdentity_16 v).1.locInProof _),
      (T.eqvReflSubmoduleMatrix j hj.le).eqv _ _ (lamSubmodule.locInProof _), zIdentity_7, zIdentity_7, dist_comm] at this
  have close' : dist (projFixedByStabilizer EsImpl spanUniv_3) (projFixedByStabilizer (submoduleZMod_4 B 6) u) ≤ 3 * e := by
    rw [← eqvEq hIndepIdentity_5 (submoduleInjective _ _) ((submoduleLoc hp hE.1 xEqZero _).mono
        (zInProof (shiftZMod_2 (submoduleInjective_2 _ _) (submoduleInjective _ _) _) (submoduleInjective _ _))),
      ← eqvEq is.symm (submoduleInjective_2 _ _) (primeInProof.mono (submoduleZMod_47 B 6))]
    exact (distBound_12 _ _ _).trans close
  have hSurjectiveEqIdeal := (distBound_16 _ _).trans (add_le_add hπ close)
  have low := lamSpanUniv_2 ok hp hj mid hE hysImpl hSurjectiveEqIdeal (by positivity)
  have high := lamLoc ok hp hj mid hE hysImpl hSurjectiveEqIdeal
  rw [powEqDet] at low high
  have dimInProof : 0 ≤ 2 * s.lam * κ := by have := ok.valueNonneg_39; have := ok.valueNonneg_49; positivity
  have main := distLeAdd_16 (T.hLtInProof_2 j hj) (T.diagonalLePow j hj) us (submoduleMatrix_11 EsImpl spanUniv_3) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right dimInProof))
    ((add_le_add_left ((distBound_16 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.hLamBound j hj _ us).trans hQ)
  have last := (ok.binEntropyBound.distLeMul_2 (T.hLtInProof_2 j hj).eqv (T.diagonalLePow j hj) us hat.1
    (powBoundInProof_59 ⟨us, psImpl.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.lamBound_5 ok.valueNonneg_49)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (projFixedByStabilizer EsImpl spanUniv_3) _ ▸ close') main last)

end ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
