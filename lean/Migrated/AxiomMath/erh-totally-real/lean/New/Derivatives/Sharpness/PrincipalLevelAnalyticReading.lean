import New.Derivatives.Vacuum.GeneralLevelSurj

/-! # Entire functions of the integral CM level sections -/

noncomputable section

namespace New.LevelPrimeJetImage

open NumberField Space ThetaTori ERH.VacuumDescent GeneralLevelSurj Module
open CategoryTheory AlgebraicGeometry Variety
open scoped Pointwise

variable {E : Type} [Field E] [CMType E] [WeilData E]

local notation "Places₂" => InfinitePlace E × (Unit × Unit)
local notation "V" => Places₂ → ℂ
local notation "FockForm" => fockForm Places₂
local notation "χ" => canonicalMultiplier FockForm (cmActionFock E (Unit × Unit) (traceOneStarInt E))

/-- The signed entire function of an original level vector on the CM pullback. -/
def levelEntire (𝔪 : Modulus E) (β : 𝓞 E) (a : ℂ) :
    levelIndicatorSpan 𝔪 →ₗ[ℂ] V → ℂ where
  toFun v z := a * entireTheta v.val (cmActionFock E (Unit × Unit) β z)
  map_add' v w := by
    funext z
    change a * rankOneModel.entireThetaHom (v.val + w.val) _ = _
    rw [map_add]
    exact mul_add _ _ _
  map_smul' c v := by
    funext z
    change a * rankOneModel.entireThetaHom (c • v.val) _ = _
    rw [map_smul]
    exact mul_left_comm _ _ _

theorem levelEntire_injective (𝔪 : Modulus E) {β : 𝓞 E} (hβ : β ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (levelEntire 𝔪 β a) := by
  have hn : (β : E) ≠ 0 := by exact_mod_cast hβ
  intro v w he
  apply Subtype.ext
  apply rankOneModel.injective_entireThetaHom
  ext z
  let y : V := fun j ↦ z j / Φ j.1 (β : E)
  have hy : cmActionFock E (Unit × Unit) β y = z := by
    funext j
    change Φ j.1 (β : E) * (z j / Φ j.1 (β : E)) = z j
    rw [mul_comm, div_mul_cancel₀ _ ((map_ne_zero (Φ j.1)).2 hn)]
  have h := congrFun he y
  change a * entireTheta v.val (cmActionFock E (Unit × Unit) β y) =
    a * entireTheta w.val (cmActionFock E (Unit × Unit) β y) at h
  rw [hy] at h
  exact mul_left_cancel₀ ha h

/-- Every vector in the level space has finite Weil part and therefore a holomorphic jet. -/
theorem levelIndicatorSpan_le_finitePart (𝔪 : Modulus E) :
    levelIndicatorSpan 𝔪 ≤ rankOneModel.finitePart := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  rw [levelIndicator, modDatum_vacVector]
  exact schrodingerOp_mem_finitePart 𝔪.places _ vacElem_mem_finitePart

private theorem signedIndicator_mem (𝔪 : Modulus E) {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    (t : Matrix Unit Unit 𝔪.ResidueRing) :
    IsThetaFunction ((β : E) • idealLattice E (Unit × Unit)) (entireTheta (levelIndicator 𝔪 t)) := by
  have hv := levelIndicatorSpan_le_finitePart 𝔪 (Submodule.subset_span (Set.mem_range_self t))
  refine ⟨differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hv), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  change signedShift ((β : E) • γ) (entireTheta (levelIndicator 𝔪 t)) = _
  simpa only [smul_neg, neg_neg, ← RingOfIntegers.coe_eq_algebraMap, levelIndicator] using
    signedShift_entireTheta_modDatum_eq_self (stdSpace E Unit) (stdSpace E Unit) h𝔪
      ((idealLattice E (Unit × Unit)).neg_mem hγ) (Pi.single t 1)

private theorem indicator_mem_powerSpace (𝔪 : Modulus E) {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 E)) (t : Matrix Unit Unit 𝔪.ResidueRing) :
    (fun z ↦ entireTheta (levelIndicator 𝔪 t) (cmActionFock E (Unit × Unit) β z)) ∈
      RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm) := by
  obtain ⟨hd, hp⟩ := isThetaFunction_iff_ahMultiplier.mp (signedIndicator_mem 𝔪 h𝔪 t)
  refine ⟨hd.comp (cmActionFock E (Unit × Unit) β).differentiable, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩ z
  have hn : (β : E) * star (β : E) = (N : E) := by exact_mod_cast hN
  change entireTheta (levelIndicator 𝔪 t) (cmActionFock E (Unit × Unit) β (z + realImage γ)) =
    (χ ^ N) (realImage γ) * Complex.exp ((N • FockForm) (realImage γ) z + (N • FockForm) (realImage γ) (realImage γ) / 2) * _
  have hper := hp ((β : E) • γ) ⟨γ, hγ, rfl⟩ (cmActionFock E (Unit × Unit) β z)
  rw [map_add, cmActionFock_realImage, hper]
  have hfac := ahMultiplier_smul_cmDiag_eq_pow hn γ z
  rw [show cmActionFock E (Unit × Unit) β z = cmDiag (β : E) z from rfl, hfac,
    Pi.pow_apply, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E (Unit × Unit)) γ]
  congr 1
  rw [ahMultiplier, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  change _ = N • (FockForm (realImage γ) z) + (N • (FockForm (realImage γ) (realImage γ))) / 2
  simp only [nsmul_eq_mul]
  ring

theorem levelEntire_range_le (𝔪 : Modulus E) {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 E)) (a : ℂ) :
    (levelEntire 𝔪 β a).range ≤
      RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm) := by
  rintro _ ⟨v, rfl⟩
  let b := levelIndicatorBasis 𝔪
  rw [← b.sum_repr v, map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul]
  apply Submodule.smul_mem
  have h := indicator_mem_powerSpace 𝔪 h𝔪 hN t
  have he : (b t).val = levelIndicator 𝔪 t := levelIndicatorBasis_apply 𝔪 t
  change (a • fun z ↦ entireTheta (b t).val (cmActionFock E (Unit × Unit) β z)) ∈ _
  rw [he]
  exact (RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm)).smul_mem a h


omit [WeilData E] in
/-- The norm identity counts the complete residue label set of the CM level. -/
theorem card_levelResidue (𝔪 : Modulus E) {β : 𝓞 E}
    (h𝔪 : 𝔪.ideal = Ideal.span {β}) {N : ℕ} (hN : β * star β = (N : 𝓞 E)) :
    Fintype.card 𝔪.ResidueRing = N ^ Fintype.card (InfinitePlace E) := by
  classical
  have hc : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
    change Fintype.card (𝓞 E ⧸ 𝔪.ideal) = Ideal.absNorm 𝔪.ideal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let σ : 𝓞 E ≃ₐ[ℤ] 𝓞 E :=
    { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star
      map_mul' := by intro x y; rw [star_mul, mul_comm]
      map_add' := star_add
      commutes' := fun z ↦ by simp }
  have hstar : Ideal.absNorm (Ideal.span ({star β} : Set (𝓞 E))) =
      Ideal.absNorm (Ideal.span ({β} : Set (𝓞 E))) := by
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
    exact congrArg Int.natAbs (Algebra.norm_eq_of_algEquiv σ β)
  rw [hc, h𝔪]
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  change (Ideal.absNorm (Ideal.span {β})) ^ 2 = (N ^ Fintype.card (InfinitePlace E)) ^ 2
  rw [sq]
  conv_lhs => rhs; rw [← hstar]
  rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hN, Ideal.absNorm_span_singleton,
    show (N : 𝓞 E) = algebraMap ℤ (𝓞 E) (N : ℤ) by simp, Algebra.norm_algebraMap,
    Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace E, mul_comm 2]

private theorem finrank_powerSpace {N : ℕ} (hn : N ≠ 0) :
    Module.finrank ℂ (RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm)) =
      N ^ Fintype.card (InfinitePlace E) := by
  let L := realLattice E (Unit × Unit)
  let Bn : RealComplexForm V := N • FockForm
  have hAH := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E (Unit × Unit))
  have hAN := hAH.nsmul N
  have : IsPosRiemann Bn := (isPosRiemann_fockForm (X := Places₂)).nsmul hn
  have hself : RealComplexForm.dualLattice (L := L) FockForm = L :=
    le_antisymm (dualLattice_fockForm_le_realLattice hAH) hAH.le_dualLattice
  let Λ := Bn.dualLattice (L := L)
  have hindex : L.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup =
      (nsmulAddMonoidHom N : Λ →+ Λ).range := by
    ext x
    change (x.val ∈ L) ↔ _
    constructor
    · intro hx
      let y := (N : ℂ)⁻¹ • x.val
      have he : N • y = x.val := by simp [y, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hn]
      exact ⟨⟨y, mem_dualLattice_nsmul.mpr (by rw [he, hself]; exact hx)⟩, Subtype.ext he⟩
    · rintro ⟨y, rfl⟩
      exact hself ▸ mem_dualLattice_nsmul.mp y.property
  let : IsFullRankLattice Λ := IsAppellHumbert.isFullRankLattice_dualLattice (L := L) (B := Bn)
  have hs := hAN.finrank_thetaSpace_sq
  change _ = (L.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index at hs
  rw [hindex] at hs
  change _ = (nsmulAddMonoidHom (α := Λ) N).range.index at hs
  rw [AddSubgroup.index_range_nsmul, ZLattice.rank ℝ] at hs
  have hrk : Module.finrank ℝ (Places₂ → ℂ) = 2 * Fintype.card (InfinitePlace E) := by
    simp [Module.finrank_pi_fintype, mul_comm]
  rw [hrk, mul_comm 2, pow_mul] at hs
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs

/-- The complex theta functions of the full CM power are exactly the signed
entire functions of the original level vectors, including at mixed split levels. -/
theorem levelEntire_range (𝔪 : Modulus E) {β : 𝓞 E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 E)) (hn : N ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    (levelEntire 𝔪 β a).range =
      RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm) := by
  have hβ : β ≠ 0 := fun h ↦ hn (Nat.cast_eq_zero.mp (by simpa [h] using hN.symm : (N : 𝓞 E) = 0))
  have hAH := (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E (Unit × Unit))).nsmul N
  have : IsPosRiemann (N • FockForm) := (isPosRiemann_fockForm (X := Places₂)).nsmul hn
  have : Module.Finite ℂ (RealComplexForm.thetaSpace (L := realLattice E (Unit × Unit)) (χ ^ N) (N • FockForm)) :=
    hAH.finite_thetaSpace
  apply Submodule.eq_of_le_of_finrank_eq (levelEntire_range_le 𝔪 h𝔪 hN a)
  rw [LinearMap.finrank_range_of_inj (levelEntire_injective 𝔪 hβ ha),
    Module.finrank_eq_card_basis (levelIndicatorBasis 𝔪), finrank_powerSpace hn, ← card_levelResidue 𝔪 h𝔪 hN]
  exact Fintype.card_congr
    { toFun := fun t ↦ t () (), invFun := fun x _ _ ↦ x
      left_inv := fun t ↦ by ext ⟨⟩ ⟨⟩; rfl
      right_inv := fun _ ↦ rfl }

end New.LevelPrimeJetImage
