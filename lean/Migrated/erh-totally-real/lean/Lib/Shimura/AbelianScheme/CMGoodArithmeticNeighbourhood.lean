import Lib.Shimura.AbelianScheme.CMArithmeticOpenModel
import Lib.Shimura.AbelianScheme.AbelianModelCoefficients
import Lib.Shimura.AbelianScheme.GenericOverlap

/-! # A good neighbourhood from a completed CM group

Apply finite-coefficient descent of the full order action to the unmarked
spread of the completed group. The resulting open lives in the spectrum of
the ring of integers. Its generic fibre is the prescribed scalar extension
of the number-field group and its prime is the centre of the valuation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
namespace New.ModelDescent

/-- Precomposing the distinguished fibre with a linear isomorphism
preserves its Cartesian square and its order action. -/
theorem change_source_by_iso {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {A : Over T} [AddObj A] [ModuleObj O A] {v : (Over.map b).obj Y ⟶ A}
    (h : IsGroupBaseChange (R := O) b v) (e : X ≅ Y) [IsLinear (R := O) e.hom] :
    IsGroupBaseChange (R := O) b ((Over.map b).map e.hom ≫ v) := by
  have sq : IsPullback e.hom.left X.hom Y.hom (𝟙 S) :=
    .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  refine ⟨?_, fun {Z} ↦ ?_⟩
  · change IsPullback (e.hom.left ≫ v.left) X.hom A.hom b
    simpa only [Category.id_comp] using sq.paste_horiz h.isPullback
  · have comp (z : Z ⟶ X) :
        (Over.map b).map z ≫ (Over.map b).map e.hom ≫ v = h.pointEquiv (z ≫ e.hom) := by
      simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc]
    constructor
    · intro x y
      simp only [comp, add_comp, map_add]
    · intro c x
      simp only [comp, IsLinear.smul_comp, map_smul]

/-- The given number-field group and its entire order action extend over
a nonempty principal open of the integers. The generic comparison is linear
on the specified group. -/
theorem exists_good_principal_open {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X] :
    ∃ (r : 𝓞 K) (W : (Spec (.of (𝓞 K))).Opens) (_ : W = PrimeSpectrum.basicOpen r)
      (hU : (W : Set (Spec (.of (𝓞 K)))).Nonempty) (A : Over (W : Scheme.{0}))
      (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (p : (Over.map (genericInclOfNonempty (K := K) W hU)).obj X ⟶ A),
      IsGroupBaseChange (R := 𝓞 E) _ p := by
  obtain ⟨D, _, G, _, _, p, hp⟩ := exists_order_abelian_model_coefficients (RingOfIntegers.basis E) X
  obtain ⟨r, hr, U, loc, _, hDU⟩ := ERH.CMReduction.exists_principal_localization_containing (𝓞 K) K D
  let i : D →+* U := Subring.inclusion hDU
  obtain ⟨v, hv, _⟩ := factor_linear_base_change (specMap U.val.toRingHom) (specMap i)
    (spMap_comp_eq rfl) hp
  let b := specMap (algebraMap (𝓞 K) U)
  have : IsOpenImmersion b := IsOpenImmersion.of_isLocalization r
  have range : b.opensRange = PrimeSpectrum.basicOpen r :=
    SetLike.ext' (PrimeSpectrum.localization_away_comap_range U r)
  let W := b.opensRange
  have ne : (W : Set (Spec (.of (𝓞 K)))).Nonempty := ⟨_, specMap U.val.toRingHom (IsLocalRing.closedPoint K), rfl⟩
  let η := genericInclOfNonempty (K := K) W ne
  have eqn : η ≫ b.isoOpensRange.inv = specMap U.val.toRingHom := by
    apply (cancel_mono b).mp
    rw [Category.assoc, b.isoOpensRange_inv_comp]
    exact (genericInclOfNonempty_comp W ne).trans (spMap_comp_eq U.val.comp_algebraMap).symm
  obtain ⟨q, hq, _⟩ := factor_linear_base_change η b.isoOpensRange.inv eqn hv
  exact ⟨r, W, range, ne, _, inferInstance, inferInstance, q, hq⟩

/-- A completed model and its generic comparisons give
an arithmetic open model above the centre. Both the order action on the
spread and the linear identification on the canonical generic fibre are
constructed. -/
theorem exists_good_arithmetic_neighbourhood {F E Ω V : Type}
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Field Ω] [Algebra F Ω] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] [Finite (ResidueField V)]
    [Algebra V Ω] [IsFractionRing V Ω]
    (G : Over (Spec (.of V))) [IsAbelianScheme G] [ModuleObj (𝓞 E) G]
    (B : Over (Spec (.of F))) [IsAbelianScheme B] [ModuleObj (𝓞 E) B]
    {X : Over (Spec (.of Ω))} [AddObj X] [ModuleObj (𝓞 E) X]
    {u : (Over.map (specMap (algebraMap V Ω))).obj X ⟶ G}
    {v : (Over.map (specMap (algebraMap F Ω))).obj X ⟶ B}
    (hu : IsGroupBaseChange (R := 𝓞 E) _ u) (hv : IsGroupBaseChange (R := 𝓞 E) _ v) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (_ : NumberField L) (w : HeightOneSpectrum (𝓞 L))
      (W : (Spec (.of (𝓞 L))).Opens) (hw : (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 L)) ∈ W)
      (M : Over (W : Scheme.{0})) (_ : IsAbelianScheme M) (_ : ModuleObj (𝓞 E) M),
      let Z := (Over.pullback (specMap (algebraMap F L))).obj B
      ∃ q : (Over.map (genericInclOfNonempty (K := L) W ⟨_, hw⟩)).obj Z ⟶ M,
        IsGroupBaseChange (R := 𝓞 E) _ q ∧
          ∀ z : 𝓞 L, z ∈ w.asIdeal ↔ ∃ y ∈ maximalIdeal V, algebraMap V Ω y = (z : L) := by
  classical
  obtain ⟨R, _, A, _, _, g, hg⟩ := exists_order_abelian_model_coefficients (RingOfIntegers.basis E) G
  obtain ⟨f, hf, _⟩ := compose_linear_base_changes (spMap_comp_eq rfl) hu hg
  obtain ⟨L, fin, w, r, hr, U, away, t, Y, ab, actY, j, k, hj, hk, centre⟩ :=
    exists_arithmetic_open_model R.subtype A B hf hv
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  let _ : NumberField L := ⟨⟩
  obtain ⟨e, lin, _⟩ := exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := B) (specMap (algebraMap F L))) hj
  have eqY := change_source_by_iso hk e
  let b := specMap (algebraMap (𝓞 L) U)
  have : IsOpenImmersion b := IsOpenImmersion.of_isLocalization r
  let W := b.opensRange
  have range : W = PrimeSpectrum.basicOpen r := SetLike.ext' (PrimeSpectrum.localization_away_comap_range U r)
  have mem : (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 L)) ∈ W := by rw [range]; exact hr
  let η := genericInclOfNonempty (K := L) W ⟨_,mem⟩
  have eqn : η ≫ b.isoOpensRange.inv = specMap U.val.toRingHom := by
    apply (cancel_mono b).mp
    rw [Category.assoc, b.isoOpensRange_inv_comp]
    exact (genericInclOfNonempty_comp W ⟨_, mem⟩).trans (spMap_comp_eq U.val.comp_algebraMap).symm
  obtain ⟨q, hq, _⟩ := factor_linear_base_change η b.isoOpensRange.inv eqn eqY
  exact ⟨L, fin, inferInstance, w, W, mem, _, inferInstance, inferInstance, q, hq, centre⟩

end New.ModelDescent
