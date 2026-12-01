import Lib.Shimura.AbelianScheme.CMGoodArithmeticNeighbourhood
import Lib.Shimura.AbelianScheme.CMSimultaneousArithmeticPlaces
import Lib.Shimura.AbelianScheme.GlobalGoodLineBundle

/-! # A common good model from arithmetic neighbourhoods at individual places -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
namespace New.ModelDescent
open IsLocalRing

/-- Transport an open model and its generic comparison along a number-field
embedding, retaining the prescribed generic group on the larger field. -/
private theorem pull_arithmetic_open {K L O : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Ring O]
    (j : K →+* L) {U : (Spec (.of (𝓞 K))).Opens} (hU : (U : Set (Spec (.of (𝓞 K)))).Nonempty)
    {V : (Spec (.of (𝓞 L))).Opens} (hV : (V : Set (Spec (.of (𝓞 L)))).Nonempty)
    (τ : (V : Scheme.{0}) ⟶ (U : Scheme.{0}))
    (hτ : τ ≫ U.ι = V.ι ≫ specMap (RingOfIntegers.mapRingHom j))
    {A : Over (U : Scheme.{0})} [IsAbelianScheme A] [ModuleObj O A]
    {X : Over (Spec (.of K))} [AddObj X] [ModuleObj O X]
    {Y : Over (Spec (.of L))} [AddObj Y] [ModuleObj O Y]
    {p : (Over.map (genericInclOfNonempty (K := K) U hU)).obj X ⟶ A}
    {q : (Over.map (specMap j)).obj Y ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q) :
    ∃ t : (Over.map (genericInclOfNonempty (K := L) V hV)).obj Y ⟶ (Over.pullback τ).obj A,
      IsGroupBaseChange (R := O) _ t := by
  let η := genericInclOfNonempty (K := K) U hU
  let ξ := genericInclOfNonempty (K := L) V hV
  have eqn : ξ ≫ τ = specMap j ≫ η := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, hτ, ← Category.assoc, genericInclOfNonempty_comp, Category.assoc,
      genericInclOfNonempty_comp]
    exact (spMap_comp_eq (f := RingOfIntegers.mapRingHom j) (g := algebraMap (𝓞 L) L) (h := j.comp (algebraMap (𝓞 K) K)) rfl).trans (spMap_comp_eq rfl).symm
  obtain ⟨_, h, _⟩ := compose_linear_base_changes rfl hq hp
  obtain ⟨t, ht, _⟩ := factor_linear_base_change ξ τ eqn h
  exact ⟨t, ht⟩

/-- If every finite prime has a good arithmetic neighbourhood after some
finite extension, one Galois extension admits an abelian model everywhere.
Its full order action is identified on the specified generic fibre. -/
theorem exists_global_arithmetic_model {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (localGood : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (u : HeightOneSpectrum (𝓞 F))
        (_ : u.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = v.asIdeal)
        (U : (Spec (.of (𝓞 F))).Opens) (hu : (⟨u.asIdeal, u.isPrime⟩ : PrimeSpectrum (𝓞 F)) ∈ U)
        (A : Over (U : Scheme.{0})) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
        (p : (Over.map (genericInclOfNonempty (K := F) U ⟨_, hu⟩)).obj
          ((Over.pullback (specMap (algebraMap K F))).obj X) ⟶ A), IsGroupBaseChange (R := 𝓞 E) _ p) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (G : Over (Spec (.of (𝓞 L)))) (_ : IsAbelianScheme G) (_ : ModuleObj (𝓞 E) G)
      (e : (Over.pullback (specMap (algebraMap (𝓞 L) L))).obj G ≅
        (Over.pullback (specMap (algebraMap K L))).obj X), IsLinear (R := 𝓞 E) e.hom := by
  classical
  obtain ⟨_, U₀, _, ne, A₀, _, _, p₀, hp₀⟩ := exists_good_principal_open X
  let I := {x : Spec (.of (𝓞 K)) // x ∉ U₀}
  obtain ⟨fin, closed⟩ := DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty U₀ ne
  have : Finite I := fin.to_subtype
  let v (i : I) : HeightOneSpectrum (𝓞 K) := ⟨i.1.asIdeal, i.1.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal i.1).mp (closed i.1 i.2)) (RingOfIntegers.not_isField K)⟩
  choose F fieldF nfF algF u lies U mem A ab act p hp using fun i : I ↦ localGood (v i)
  obtain ⟨L, _, _, _, _, common⟩ := ERH.CMReduction.exists_common_galois_field_for_places (F := K) F u
  let b := specMap (algebraMap K L)
  let B := (Over.pullback b).obj X
  have hB := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := X) b
  let π := specMap (algebraMap (𝓞 K) (𝓞 L))
  let V₀ := π ⁻¹ᵁ U₀
  let τ₀ : (V₀ : Scheme.{0}) ⟶ (U₀ : Scheme.{0}) := IsOpenImmersion.lift U₀.ι (V₀.ι ≫ π)
    (by rintro _ ⟨y, rfl⟩; exact ⟨⟨_, y.2⟩, rfl⟩)
  have hτ₀ : τ₀ ≫ U₀.ι = V₀.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  let ξ := specMap (algebraMap (𝓞 L) L)
  let η := genericInclOfNonempty (K := K) U₀ ne
  have ξπ : ξ ≫ π = b ≫ η ≫ U₀.ι := by
    rw [genericInclOfNonempty_comp]
    exact (spMap_comp_eq (IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) L).symm).trans
      (spMap_comp_eq (IsScalarTower.algebraMap_eq (𝓞 K) K L).symm).symm
  have ne₀ : (V₀ : Set (Spec (.of (𝓞 L)))).Nonempty := by
    let z := IsLocalRing.closedPoint L
    refine ⟨ξ z, ?_⟩
    change (ξ ≫ π) z ∈ U₀
    rw [ξπ]
    exact (η (b z)).2
  obtain ⟨c₀, hc₀⟩ := pull_arithmetic_open (algebraMap K L) ne ne₀ τ₀ hτ₀ hp₀ hB
  obtain ⟨G, abG, actG, e, linear⟩ :=
    exists_global_abelianScheme_of_galois_local_models_genericFibre
      (K := K) (L := L) (O := 𝓞 E) U₀ ne A₀ (fun i ↦ by
        obtain ⟨j, w, hw⟩ := common i
        let w' : PrimeSpectrum (𝓞 L) := ⟨w.asIdeal, w.isPrime⟩
        let t := specMap (RingOfIntegers.mapRingHom j.toRingHom)
        have hw' : t w' = (⟨(u i).asIdeal, (u i).isPrime⟩ : PrimeSpectrum (𝓞 (F i))) := PrimeSpectrum.ext hw
        have hπ : π w' = i.1 := by
          apply PrimeSpectrum.ext
          calc
            _ = (w.asIdeal.comap (RingOfIntegers.mapRingHom j.toRingHom)).comap (algebraMap (𝓞 K) (𝓞 (F i))) := by
              apply Ideal.ext
              intro x
              change (algebraMap (𝓞 K) (𝓞 L) x ∈ w.asIdeal) ↔ _
              have e : RingOfIntegers.mapRingHom j.toRingHom (algebraMap (𝓞 K) (𝓞 (F i)) x) = algebraMap (𝓞 K) (𝓞 L) x :=
                Subtype.ext (j.commutes (x : K))
              exact e ▸ Iff.rfl
            _ = _ := hw ▸ lies i
        let V := t ⁻¹ᵁ U i
        have hwV : w' ∈ V := (show t w' ∈ U i by rw [hw']; exact mem i)
        let τ := t ∣_ U i
        have hτ : τ ≫ (U i).ι = V.ι ≫ t := morphismRestrict_ι _ _
        let f := specMap (algebraMap K (F i))
        obtain ⟨q, hq, _⟩ := factor_linear_base_change (specMap j.toRingHom) f (spMap_comp_eq j.comp_algebraMap) hB
        obtain ⟨c, hc⟩ := pull_arithmetic_open j.toRingHom ⟨_, mem i⟩ ⟨_, hwV⟩ τ hτ (hp i) hq
        obtain ⟨W, hn, h₁, h₂, iso, l⟩ := exists_linear_overlap_of_generic_fibre _ _
          (genericInclOfNonempty_comp _ _) (genericInclOfNonempty_comp _ _) hc hc₀
        exact ⟨w', hπ, V, hwV, _, inferInstance, inferInstance, W, hn, h₁, h₂, iso, l⟩)
  have a := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := A₀) η
  obtain ⟨_, h₁, _⟩ := compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := (Over.pullback η).obj A₀) b) a
  obtain ⟨_, h₂, _⟩ := compose_linear_base_changes rfl hB hp₀
  obtain ⟨j, lin, _⟩ := exists_linearIso_over_model h₁ h₂
  have add : IsAddMonHom (e.hom ≫ j.hom) := inferInstance
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, G, abG, actG, e ≪≫ j,
    { toIsAddMonHom := add, smul_id_comp := fun a ↦ ?_ }⟩
  change (a • 𝟙 _) ≫ e.hom ≫ j.hom = a • e.hom ≫ j.hom
  rw [← Category.assoc, linear.smul_id_comp, IsLinear.smul_comp]

/-- A good order-linear model over a complete mixed-characteristic DVR with
finite residue field and centre the specified arithmetic prime. -/
def HasCompleteGoodModelAt {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ (Ω V : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : CommRing V) (_ : IsDomain V)
    (_ : IsDiscreteValuationRing V) (_ : IsAdicComplete (maximalIdeal V) V) (_ : CharZero V)
    (_ : Finite (ResidueField V)) (_ : Algebra V Ω) (_ : IsFractionRing V Ω)
    (G : Over (Spec (.of V))) (_ : IsAbelianScheme G) (_ : ModuleObj (𝓞 E) G)
    (p : (Over.map (specMap (algebraMap V Ω))).obj ((Over.pullback (specMap (algebraMap K Ω))).obj X) ⟶ G),
    IsGroupBaseChange (R := 𝓞 E) _ p ∧
      ∀ z : 𝓞 K, z ∈ v.asIdeal ↔ ∃ y ∈ maximalIdeal V, algebraMap V Ω y = algebraMap K Ω z

/-- Algebraize the completed model at every bad prime and pass the actual
opens and their order-linear overlaps to the Galois gluing theorem. -/
theorem exists_global_model_of_completed_models {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (good : ∀ v : HeightOneSpectrum (𝓞 K), HasCompleteGoodModelAt X v) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (G : Over (Spec (.of (𝓞 L)))) (_ : IsAbelianScheme G) (_ : ModuleObj (𝓞 E) G)
      (e : (Over.pullback (specMap (algebraMap (𝓞 L) L))).obj G ≅
        (Over.pullback (specMap (algebraMap K L))).obj X), IsLinear (R := 𝓞 E) e.hom := by
  apply exists_global_arithmetic_model X
  intro v
  obtain ⟨Ω,V,_,_,_,_,_,_,_,_,_,_,G,_,_,p,hp,centre⟩ := good v
  obtain ⟨F, _, _, u, U, hu, A, ab, act, q, hq, huV⟩ :=
    exists_good_arithmetic_neighbourhood G X hp
      (Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := X) (specMap (algebraMap K Ω)))
  refine ⟨F, inferInstance, inferInstance, inferInstance, u, ?_, U, hu, A, ab, act, q, hq⟩
  apply Ideal.ext
  intro z
  change algebraMap (𝓞 K) (𝓞 F) z ∈ u.asIdeal ↔ z ∈ v.asIdeal
  rw [huV, centre]
  rfl

end New.ModelDescent
