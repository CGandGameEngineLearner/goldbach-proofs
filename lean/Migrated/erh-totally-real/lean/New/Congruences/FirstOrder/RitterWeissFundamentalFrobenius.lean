import New.Congruences.FirstOrder.RitterWeissFundamentalCocycles
import New.Congruences.FirstOrder.RitterWeissUnramifiedClass

/-! # Local invariant of the Frobenius–uniformizer cocycle

The local reciprocity convention sends a uniformizer to inverse arithmetic
Frobenius. Its minus sign in the cyclic-class formula gives the positive
fundamental class used in the auxiliary terms. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped DiscreteCoefficients Classical Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra F New.Ω] [Algebra K New.Ω] [IsScalarTower F K New.Ω]
  (w : FinPlace K)

local notation "D" => MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K)
local instance : Fintype (D) := Fintype.ofFinite _
local instance : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
attribute [local instance] Ideal.Quotient.field

private def stabilizerEquiv :
    New.finDecompGal F w ≃* D :=
  MulEquiv.subgroupCongr (formationStabilizer_eq (F := F) (.inl w))

private theorem exists_restriction {A : New.ClosurePlace} (hw : New.IsPlaceOver A w) :
    ∃ r : New.decompGroup Gal(New.Ω/F) A →ₜ* New.finDecompGal F w,
      ∀ (g : New.decompGroup Gal(New.Ω/F) A) (x : K),
        algebraMap K New.Ω ((r g).val x) = g.val • algebraMap K New.Ω x := by
  obtain ⟨r, hr⟩ : ∃ r : Gal(New.Ω/F) →ₜ* Gal(K/F),
      ∀ (g : Gal(New.Ω/F)) (x : K), algebraMap K New.Ω (r g • x) = g • algebraMap K New.Ω x :=
    New.exists_galois_restrict _ _ (algebraMap K New.Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hm (g : New.decompGroup Gal(New.Ω/F) A) : r g.val ∈ New.finDecompGal F w := by
    change w.comap (r g.val).toRingHom = w
    apply (hw.unique ?_).symm
    intro y
    have h := hw (RingOfIntegers.mapRingHom (r g.val).toRingHom y)
    change A.valuation (algebraMap K New.Ω (r g.val • (y : K))) < 1 ↔ _ at h
    rw [hr] at h
    have hg := New.smul_apply_smul_lt_one_iff (A := A) g.val (x := algebraMap K New.Ω (y : K))
    rw [show g.val • A = A from g.property] at hg
    exact hg.symm.trans h
  exact ⟨⟨{ toFun := fun g ↦ ⟨r g.val, hm g⟩
            map_one' := Subtype.ext (map_one r)
            map_mul' := fun g i ↦ Subtype.ext (map_mul r g.val i.val) },
          (r.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun g x ↦ hr g.val x⟩

omit [IsScalarTower F K New.Ω] in
private theorem restriction_frobenius (hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    {A : New.ClosurePlace} (hw : New.IsPlaceOver A w)
    (r : New.decompGroup Gal(New.Ω/F) A →ₜ* New.finDecompGal F w)
    (hr : ∀ (g : New.decompGroup Gal(New.Ω/F) A) (x : K),
      algebraMap K New.Ω ((r g).val x) = g.val • algebraMap K New.Ω x)
    (g : New.decompGroup Gal(New.Ω/F) A) (hg : New.IsFrob A (w.below F).q g.val) :
    stabilizerEquiv (F := F) w (r g) = auxiliaryFrobenius w hu := by
  let v := w.below F
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  apply (finitePlaceResidueAction_bijective w hu).1
  rw [auxiliaryFrobenius_reduction]
  apply AlgEquiv.ext
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  let b := RingOfIntegers.mapRingHom (r g).val.toRingHom a
  have h : b - a ^ (w.below F).q ∈ w.asIdeal := by
    apply (hw _).mp
    change A.valuation (algebraMap K New.Ω ((r g).val (a : K) - (a : K) ^ (w.below F).q)) < 1
    rw [map_sub, map_pow, hr]
    exact hg.2 _ (A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A a⟩)
  have ee := Ideal.Quotient.eq.mpr h
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  change Ideal.Quotient.mk w.asIdeal b = (Ideal.Quotient.mk w.asIdeal a) ^ _
  rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, ← map_pow]
  exact ee

private def completionUniformizer :
    (LocField (w.below F))ˣ :=
  let v := w.below F
  Units.map (algebraMap F (LocField v)).toMonoidHom
    (Units.mk0 (v.valuation_exists_uniformizer F).choose (v.valuation_uniformizer_ne_zero F))

omit [NumberField K] [IsGalois F K] [Algebra F New.Ω] [Algebra K New.Ω] [IsScalarTower F K New.Ω] in
private theorem completionUniformizer_v :
    Valued.v (completionUniformizer (F := F) w).val = WithZero.exp (-1 : ℤ) :=
  (New.v_algebraMap_eq_valuation _).trans ((w.below F).valuation_exists_uniformizer F).choose_spec

/-- Class formation evaluated on the very carry cocycle used at the auxiliary place. -/
theorem formation_frobenius_invariant (hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    let χ := generatorCharacter (auxiliaryFrobenius w hu) (mem_zpowers_auxiliaryFrobenius w hu)
    let j : New.finDecompGal F w →ₜ* D := ⟨(stabilizerEquiv (F := F) w).toMonoidHom, continuous_of_discreteTopology⟩
    let π := completionUniformizer (F := F) w
    let u : (New.finCompletionUnitsModule F w).H0 :=
      ⟨Additive.ofMul (Units.map (New.locMap (algebraMap F K) rfl).toMonoidHom π), fun s ↦
        Additive.toMul.injective (Units.ext (New.finCompletionHom_locMap F s π.val))⟩
    New.localFinInv F w (New.cyclicClass _ (New.QZChar.comap j χ) u) =
      New.QZ.ofZMod (Nat.card (New.finDecompGal F w)) 1 := by
  intro χ j π u
  let A := New.placeOver w
  have hw : New.IsPlaceOver A w := New.FinPlace.isPlaceOver_placeOver w
  obtain ⟨r, hr⟩ := exists_restriction (F := F) w hw
  rw [New.localFinInv_cyclicClass w hw r hr]
  obtain ⟨g, hg, hgπ⟩ := (hw.isPlaceOver_below (K := F)).exists_isFrob_localArtin_eq_inv
    (Γ := Gal(New.Ω/F)) (completionUniformizer_v (F := F) w)
  rw [hgπ, New.QZChar.abelianLift_mk]
  change -χ.val (j (r g⁻¹)) = _
  have hinv (a : D) : χ.val a⁻¹ = -χ.val a :=
    congrArg Multiplicative.toAdd (map_inv (New.QZChar.toHom χ) a)
  rw [map_inv, map_inv, hinv, neg_neg, show j (r g) = _ from restriction_frobenius w hu hw r hr g hg]
  have hc : Nat.card (New.finDecompGal F w) = Fintype.card (D) :=
    (Nat.card_congr (stabilizerEquiv (F := F) w).toEquiv).trans Nat.card_eq_fintype_card
  rw [hc]
  simp [χ, generatorCharacter]

/-- Carbon-12's normalized local fundamental class and the explicit arithmetic
Frobenius cocycle give the same cohomology class on the auxiliary stabilizer. -/
theorem unramifiedLocalCocycle_eq_formation (hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    (Submodule.Quotient.mk (unramifiedLocalCocycle w hu) : New.H2 (localRep (F := F) (.inl w))) =
      Submodule.Quotient.mk (formationLocalCocycle (F := F) (.inl w)) := by
  let χ := generatorCharacter (auxiliaryFrobenius w hu) (mem_zpowers_auxiliaryFrobenius w hu)
  let j : New.finDecompGal F w →ₜ* D :=
    ⟨(stabilizerEquiv (F := F) w).toMonoidHom, continuous_of_discreteTopology⟩
  let π := completionUniformizer (F := F) w
  let u : (New.finCompletionUnitsModule F w).H0 :=
    ⟨Additive.ofMul (Units.map (New.locMap (algebraMap F K) rfl).toMonoidHom π), fun s ↦
      Additive.toMul.injective (Units.ext (New.finCompletionHom_locMap F s π.val))⟩
  have hc : New.localFinFundamentalClass F w = New.cyclicClass _ (New.QZChar.comap j χ) u := by
    apply New.localFinInv_injective
    exact (New.localFinInv_localFinFundamentalClass F w).trans (formation_frobenius_invariant w hu).symm
  rw [formationLocalCocycle_class]
  change _ = formationLocalH2 (F := F) (.inl w) (New.localFinFundamentalClass F w)
  rw [hc]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext a
  let n : ℤ := (χ.val a.1).carry (χ.val a.2)
  change n • (baseUniformizerInvariant (F := F) w).val = n • (u.val : Additive (LocField w)ˣ)
  apply congrArg (n • ·)
  apply Additive.toMul.injective
  apply Units.ext
  change algebraMap K (LocField w) (algebraMap F K _) = New.locMap (algebraMap F K) _ (algebraMap F (LocField (w.below F)) _)
  rw [New.locMap_algebraMap]

/-- The canonical local-global comparison supplies exactly the compatibility
of the explicit unramified cocycle required on the selected auxiliary roster. -/
theorem unramifiedLocalCocycle_compatible (hu : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (α : (New.ideleClassModule F K).H2) (hc : FormationCompatibleAt α (.inl w)) :
    CompatibleClasses (unramifiedLocalCocycle w hu) (formationGlobalCocycle α)
      (subgroupIncl _) (placeIntertwiner (F := F) (.inl w)) := by
  have he := formationLocalCocycle_compatible α (.inl w) hc
  unfold CompatibleClasses at he ⊢
  rw [unramifiedLocalCocycle_eq_formation w hu]
  exact he

end New.OddPart.RitterWeiss.Tate
