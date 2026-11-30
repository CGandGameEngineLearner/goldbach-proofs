import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.BaseChangePeriodDatum
import Lib.CM.Colmez.DegreeBaseChange
import Lib.CM.Colmez.DiagonalIndex
import Lib.CM.Colmez.EigenlineBaseChange
import Lib.CM.Colmez.FaltingsHeightFunction
import Lib.CM.Colmez.HodgeDualPair
import Lib.CM.Colmez.LieChartInt
import Lib.CM.Colmez.PrimitiveChart
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-!
# Section Pullback & Fibre Base-Change Identifications on Concrete Abelian Schemes

Establishes exact fibre, chart, Lie-lattice, saturated-subspace, and period-datum/metric
identifications for concrete abelian schemes under:

1. **Arbitrary base section `z : Spec (of (𝓞 L)) ⟶ S`** with fibre identification
   `p : (Over.map z).obj T ⟶ 𝒜` (keeping the core lemmas ring-free, i.e. `R := ℤ` / additive
   morphisms to avoid conflicting `ModuleObj` instances on one scheme, with `D`-linear wrappers
   for any shared commutative ring `D` such as `𝓞 k`):
   - `IsGroupBaseChange.forgetAction`: forgets any `ModuleObj O` action to `IsGroupBaseChange (R := ℤ)`;
   - `section_pullback_addIso`, `isGroupBaseChange_of_pullback_addIso` (and `D`-linear versions
     `section_pullback_linearIso`, `isGroupBaseChange_of_pullback_linearIso`): exact equivalence
     between `IsGroupBaseChange z p` and an isomorphism `T ≅ (Over.pullback z).obj 𝒜` without
     reselecting the given abelian scheme `T`;
   - `section_complexFibre_baseChange_add`, `section_complexFibre_addIso` (and `D`-linear versions):
     canonical identification `D₁ ≅ D₂` of complex fibres at any embedding `σ : L →+* ℂ` commuting
     with `p`;
   - `isPeriodDatumOn_pullChart_section_iff`: exact two-way equivalence between complex-fibre
     period data `(e_T, Λ, P, κ)` of `T` in `pullChart p w` at `σ` and complex-fibre period data
     of `𝒜` in `w` at `complexBase σ ≫ z` (for ANY, not necessarily affine, base scheme `S`,
     preserving `Λ`, `P`, `κ`, and `HermFam.ofPeriods`);
   - `mem_lieLattice_pullChart_of_section_etaleChart_iff`,
     `lieLattice_pullChart_of_section_etaleChart`, &
     `saturatedLattice_pullChart_of_section_etaleChart`: when `(V, w)` is an étale chart of `𝒜`
     over `S` containing the zero section along `z`, `lieLattice T (pullChart p w)` is the exact
     integral lattice `stdLattice = (𝓞 L)^ι`, and for any `L`-subspace `W` (e.g. a marked block)
     `saturatedLattice (lieLattice T (pullChart p w)) W = stdLattice ⊓ W`.
2. **Additive isomorphism `e : T₁ ≅ T₂` over `Spec (of (𝓞 L))`** (ring-free, so `T₁` and `T₂`
   may carry different `ModuleObj` rings such as `𝓞 P.F` vs a quaternion order):
   - `lieLattice_pullChart_addIso`, `saturatedLattice_lieLattice_addIso`,
     `IsPeriodDatumOn.of_addIso`, `IsPeriodDatum.of_addIso`, `IsFaltingsHeight.of_addIso`:
     strict preservation of `lieLattice`, every saturated subspace lattice `𝓛 ⊓ W`, period data,
     period metric, and Faltings height.
3. **Arbitrary-subspace saturation & number-field `RingHom` base change (`φ : K →+* K'`):**
   - `mem_span_of_mem_subspace_span`, `saturatedLattice_extLattice`: generalizes
     `EigenlineBaseChange.mem_span_of_single_mem_span` from 1D coordinate lines to ANY
     `K`-linear subspace `W ≤ (ι → K)` (e.g. a 2D ramified `ρ₀`-block);
   - `saturatedLattice_lieLattice_baseChange`, `deg_saturatedLattice_baseChange`,
     `lieLattice_baseChange_ringHom`, `saturatedLattice_lieLattice_baseChange_ringHom`, &
     `deg_saturatedLattice_baseChange_ringHom`: exact base-change invariance of `lieLattice`,
     any saturated `K`-subspace lattice `𝓛 ⊓ W`, and its normalized Arakelov degree for plain
     period data along any `φ : K →+* K'`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField MeasureTheory
  TrivSqZeroExt

/-! ## Section 1: Section Pullback & Complex-Fibre Identification (`z^* 𝒜 ≅ T`) -/

section SectionFibre

/-- The ring homomorphism `𝓞 K →+* 𝓞 K'` induced by an arbitrary ring homomorphism `φ : K →+* K'`
between number fields (definitionally equal to `New.Arakelov.ringOfIntegersMap`). -/
def ringHomInt {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K →+* K') : 𝓞 K →+* 𝓞 K' where
  toFun x := ⟨φ x.1, x.2.map φ.toIntAlgHom⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' _ _ := Subtype.ext (map_add φ _ _)

/-- The morphism `Spec (𝓞 K') ⟶ Spec (𝓞 K)` induced by an arbitrary ring homomorphism
`φ : K →+* K'` between number fields (definitionally equal to `New.Arakelov.intBaseOfRingHom`). -/
abbrev intBaseHom {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K →+* K') : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (ringHomInt φ))

lemma complexBase_comp_intBaseHom {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K →+* K') (σ' : K' →+* ℂ) :
    complexBase σ' ≫ intBaseHom φ = complexBase (σ'.comp φ) := by
  rw [complexBase, intBaseHom, complexBase, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  rfl

/-- Forget any `O`-action on `IsGroupBaseChange (R := O) b p` to the additive base-change predicate
`IsGroupBaseChange (R := ℤ) b p`. Keeps downstream fibre/Lie-lattice/period lemmas free of
conflicting `ModuleObj` instances on one scheme (`O` is an `outParam` of `ModuleObj`). -/
theorem IsGroupBaseChange.forgetAction {S S' : Scheme.{0}} {b : S' ⟶ S} {O : Type} [Ring O]
    {𝒜 : Over S} [AddObj 𝒜] (hO𝒜 : ModuleObj O 𝒜) {T : Over S'} [AddObj T] (hOT : ModuleObj O T)
    {p : (Over.map b).obj T ⟶ 𝒜}
    (hp : @IsGroupBaseChange S S' b 𝒜 _ O _ hO𝒜 T _ hOT p) :
    @IsGroupBaseChange S S' b 𝒜 _ ℤ _ New.instModuleObjInt T _ New.instModuleObjInt p := by
  have hpb : IsPullback p.left T.hom 𝒜.hom b :=
    @IsGroupBaseChange.isPullback S S' b 𝒜 _ O _ hO𝒜 T _ hOT p hp
  have hadd : ∀ {U : Over S'} (x y : U ⟶ T), (Over.map b).map (x + y) ≫ p =
      ((Over.map b).map x ≫ p) + ((Over.map b).map y ≫ p) := fun {U} ↦
    (@IsGroupBaseChange.linear S S' b 𝒜 _ O _ hO𝒜 T _ hOT p hp U).map_add
  let _ : ModuleObj ℤ 𝒜 := New.instModuleObjInt
  let _ : ModuleObj ℤ T := New.instModuleObjInt
  refine @IsGroupBaseChange.mk S S' b 𝒜 _ ℤ _ New.instModuleObjInt T _ New.instModuleObjInt p
    hpb fun {U} ↦ ?_
  exact
    { map_add := hadd
      map_smul := fun n x ↦
        (AddMonoidHom.mk' (fun u : U ⟶ T ↦ (Over.map b).map u ≫ p) hadd).map_zsmul n x }

private lemma isLinear_id_over {S : Scheme.{0}} {D : Type} [Ring D] (A : Over S)
    [AddObj A] [ModuleObj D A] : IsLinear (R := D) (𝟙 A) where
  toIsAddMonHom := inferInstance
  smul_id_comp c := by simp

private lemma isAdditive_iso_inv {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    (e : A ≅ B) [IsAdditive e.hom] : IsAdditive e.inv :=
  isAdditive_of_universal (by
    apply (cancel_mono e.hom).mp
    simp [add_comp, Category.assoc])

private lemma isLinear_iso_inv {S : Scheme.{0}} {D : Type} [Ring D] {A B : Over S}
    [AddObj A] [AddObj B] [ModuleObj D A] [ModuleObj D B]
    (e : A ≅ B) [IsLinear (R := D) e.hom] : IsLinear (R := D) e.inv := by
  have hadd : IsAdditive e.inv := isAdditive_iso_inv e
  refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsLinear.smul_comp, e.inv_hom_id]

/-- **Section pullback equivalence (additive, forward):** an `IsGroupBaseChange (R := ℤ) z p`
identifying a given `T` over `S'` as `z^* 𝒜` induces a canonical additive isomorphism
`T ≅ (Over.pullback z).obj 𝒜` commuting with `p` and `pullback.fst 𝒜.hom z`. -/
theorem section_pullback_addIso {S S' : Scheme.{0}} (z : S' ⟶ S)
    {𝒜 : Over S} [AddObj 𝒜] {T : Over S'} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p) :
    ∃ j : T ≅ (Over.pullback z).obj 𝒜,
      IsAdditive j.hom ∧ IsAdditive j.inv ∧
      j.hom.left ≫ pullback.fst 𝒜.hom z = p.left := by
  have : IsLinear (R := ℤ) (𝟙 𝒜) := isLinear_id_over 𝒜
  have hc := Variety.isGroupBaseChange_counit (O := ℤ) (A := 𝒜) z
  obtain ⟨u, comm, hu, -⟩ := hp.exists_hom_baseChange hc (𝟙 _) (𝟙 𝒜)
  have hnat : ∀ {U : Over S'} (x : U ⟶ T), hc.pointEquiv (x ≫ u) = hp.pointEquiv x := by
    intro U x; simpa using comm x
  let inv : (Over.pullback z).obj 𝒜 ⟶ T := hp.pointEquiv.symm (hc.pointEquiv (𝟙 _))
  have hright : inv ≫ u = 𝟙 ((Over.pullback z).obj 𝒜) :=
    hc.pointEquiv.injective (by rw [hnat inv, hp.pointEquiv.apply_symm_apply])
  have hleft : u ≫ inv = 𝟙 T :=
    hp.pointEquiv.injective (by
      rw [← hnat, Category.assoc, hright, Category.comp_id, ← hnat, Category.id_comp])
  let j : T ≅ (Over.pullback z).obj 𝒜 := ⟨u, inv, hleft, hright⟩
  have : IsAdditive j.hom := hu.toIsAddMonHom
  refine ⟨j, hu.toIsAddMonHom, isAdditive_iso_inv j, ?_⟩
  have h1 := congrArg CommaMorphism.left (hnat (𝟙 T))
  simpa [j, IsGroupBaseChange.pointEquiv, Variety.isGroupBaseChange_counit] using h1

/-- **Section pullback equivalence (`D`-linear, forward):** an `IsGroupBaseChange (R := D) z p`
identifying a given `T` over `S'` as `z^* 𝒜` induces a canonical `D`-linear isomorphism
`T ≅ (Over.pullback z).obj 𝒜` commuting with `p` and `pullback.fst 𝒜.hom z`. -/
theorem section_pullback_linearIso {S S' : Scheme.{0}} {D : Type} [Ring D] (z : S' ⟶ S)
    {𝒜 : Over S} [AddObj 𝒜] [ModuleObj D 𝒜] {T : Over S'} [AddObj T] [ModuleObj D T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := D) z p) :
    ∃ j : T ≅ (Over.pullback z).obj 𝒜,
      IsLinear (R := D) j.hom ∧ IsLinear (R := D) j.inv ∧
      j.hom.left ≫ pullback.fst 𝒜.hom z = p.left := by
  have : IsLinear (R := D) (𝟙 𝒜) := isLinear_id_over 𝒜
  have hc := Variety.isGroupBaseChange_counit (O := D) (A := 𝒜) z
  obtain ⟨u, comm, hu, -⟩ := hp.exists_hom_baseChange hc (𝟙 _) (𝟙 𝒜)
  have hnat : ∀ {U : Over S'} (x : U ⟶ T), hc.pointEquiv (x ≫ u) = hp.pointEquiv x := by
    intro U x; simpa using comm x
  let inv : (Over.pullback z).obj 𝒜 ⟶ T := hp.pointEquiv.symm (hc.pointEquiv (𝟙 _))
  have hright : inv ≫ u = 𝟙 ((Over.pullback z).obj 𝒜) :=
    hc.pointEquiv.injective (by rw [hnat inv, hp.pointEquiv.apply_symm_apply])
  have hleft : u ≫ inv = 𝟙 T :=
    hp.pointEquiv.injective (by
      rw [← hnat, Category.assoc, hright, Category.comp_id, ← hnat, Category.id_comp])
  let j : T ≅ (Over.pullback z).obj 𝒜 := ⟨u, inv, hleft, hright⟩
  have : IsLinear (R := D) j.hom := hu
  refine ⟨j, hu, isLinear_iso_inv j, ?_⟩
  have h1 := congrArg CommaMorphism.left (hnat (𝟙 T))
  simpa [j, IsGroupBaseChange.pointEquiv, Variety.isGroupBaseChange_counit] using h1

/-- **Section pullback equivalence (additive, converse):** an additive isomorphism
`e : T ≅ (Over.pullback z).obj 𝒜` yields an `IsGroupBaseChange (R := ℤ) z p` with
`p.left = e.hom.left ≫ pullback.fst 𝒜.hom z`. -/
theorem isGroupBaseChange_of_pullback_addIso {S S' : Scheme.{0}} (z : S' ⟶ S)
    {𝒜 : Over S} [AddObj 𝒜] {T : Over S'} [AddObj T]
    (e : T ≅ (Over.pullback z).obj 𝒜) [IsAdditive e.hom] :
    ∃ p : (Over.map z).obj T ⟶ 𝒜,
      IsGroupBaseChange (R := ℤ) z p ∧
      p.left = e.hom.left ≫ pullback.fst 𝒜.hom z := by
  have hc := Variety.isGroupBaseChange_counit (O := ℤ) (A := 𝒜) z
  let p : (Over.map z).obj T ⟶ 𝒜 := (Over.map z).map e.hom ≫ (Over.mapPullbackAdj z).counit.app 𝒜
  have : IsIso e.hom.left := (Over.forget S').map_isIso e.hom
  have hsq : IsPullback e.hom.left T.hom ((Over.pullback z).obj 𝒜).hom (𝟙 S') :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
  refine ⟨p, ⟨?_, ?_⟩, rfl⟩
  · have hcomp := hsq.paste_horiz hc.isPullback
    simpa [p, Category.id_comp] using hcomp
  · intro U
    have hcomp (x : U ⟶ T) : (Over.map z).map x ≫ p = hc.pointEquiv (x ≫ e.hom) := by
      ext1
      change x.left ≫ e.hom.left ≫ pullback.fst 𝒜.hom z =
        (x.left ≫ e.hom.left) ≫ pullback.fst 𝒜.hom z
      rw [Category.assoc]
    have hadd : ∀ x y : U ⟶ T, (Over.map z).map (x + y) ≫ p =
        ((Over.map z).map x ≫ p) + ((Over.map z).map y ≫ p) := fun x y ↦ by
      simp only [hcomp, add_comp, map_add]
    exact
      { map_add := hadd
        map_smul := fun n x ↦
          (AddMonoidHom.mk' (fun u : U ⟶ T ↦ (Over.map z).map u ≫ p) hadd).map_zsmul n x }

/-- **Section pullback equivalence (`D`-linear, converse):** a `D`-linear isomorphism
`e : T ≅ (Over.pullback z).obj 𝒜` yields an `IsGroupBaseChange (R := D) z p` with
`p.left = e.hom.left ≫ pullback.fst 𝒜.hom z`. -/
theorem isGroupBaseChange_of_pullback_linearIso {S S' : Scheme.{0}} {D : Type} [Ring D] (z : S' ⟶ S)
    {𝒜 : Over S} [AddObj 𝒜] [ModuleObj D 𝒜] {T : Over S'} [AddObj T] [ModuleObj D T]
    (e : T ≅ (Over.pullback z).obj 𝒜) [IsLinear (R := D) e.hom] :
    ∃ p : (Over.map z).obj T ⟶ 𝒜,
      IsGroupBaseChange (R := D) z p ∧
      p.left = e.hom.left ≫ pullback.fst 𝒜.hom z := by
  have hc := Variety.isGroupBaseChange_counit (O := D) (A := 𝒜) z
  let p : (Over.map z).obj T ⟶ 𝒜 := (Over.map z).map e.hom ≫ (Over.mapPullbackAdj z).counit.app 𝒜
  have : IsIso e.hom.left := (Over.forget S').map_isIso e.hom
  have hsq : IsPullback e.hom.left T.hom ((Over.pullback z).obj 𝒜).hom (𝟙 S') :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
  refine ⟨p, ⟨?_, ?_⟩, rfl⟩
  · have hcomp := hsq.paste_horiz hc.isPullback
    simpa [p, Category.id_comp] using hcomp
  · intro U
    have hcomp (x : U ⟶ T) : (Over.map z).map x ≫ p = hc.pointEquiv (x ≫ e.hom) := by
      ext1
      change x.left ≫ e.hom.left ≫ pullback.fst 𝒜.hom z =
        (x.left ≫ e.hom.left) ≫ pullback.fst 𝒜.hom z
      rw [Category.assoc]
    constructor
    · intro x y; simp only [hcomp, add_comp, map_add]
    · intro a x; simp only [hcomp, IsLinear.smul_comp, map_smul]

/-- **Complex fibre of `T` via `z^* 𝒜 ≅ T` (additive):** composing `y : D ⟶ T` over `complexBase σ`
with `p : T ⟶ 𝒜` over `z` presents `D` as the complex fibre of `𝒜` over `complexBase σ ≫ z`. -/
theorem section_complexFibre_baseChange_add {S : Scheme.{0}} {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {𝒜 : Over S} [AddObj 𝒜]
    {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    (σ : L →+* ℂ) {F : Over (Spec (of ℂ))} [AddObj F]
    {y : (Over.map (complexBase σ)).obj F ⟶ T} (hy : IsGroupBaseChange (R := ℤ) (complexBase σ) y) :
    ∃ q : (Over.map (complexBase σ ≫ z)).obj F ⟶ 𝒜,
      IsGroupBaseChange (R := ℤ) (complexBase σ ≫ z) q ∧ q.left = y.left ≫ p.left :=
  ModelDescent.compose_linear_base_changes rfl hy hp

/-- **Complex fibre of `T` via `z^* 𝒜 ≅ T` (`D`-linear).** -/
theorem section_complexFibre_baseChange {S : Scheme.{0}} {D : Type} [Ring D]
    {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {𝒜 : Over S} [AddObj 𝒜] [ModuleObj D 𝒜]
    {T : Over (Spec (of (𝓞 L)))} [AddObj T] [ModuleObj D T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := D) z p)
    (σ : L →+* ℂ) {F : Over (Spec (of ℂ))} [AddObj F] [ModuleObj D F]
    {y : (Over.map (complexBase σ)).obj F ⟶ T} (hy : IsGroupBaseChange (R := D) (complexBase σ) y) :
    ∃ q : (Over.map (complexBase σ ≫ z)).obj F ⟶ 𝒜,
      IsGroupBaseChange (R := D) (complexBase σ ≫ z) q ∧ q.left = y.left ≫ p.left :=
  ModelDescent.compose_linear_base_changes rfl hy hp

/-- **Canonical additive complex-fibre identification from `z^* 𝒜 ≅ T` (ZERO reselection):**
if `T` is identified with `z^* 𝒜` via `p`, `F₁` is the complex fibre of `T` at `σ`, and `F₂` is the
complex fibre of `𝒜` at `complexBase σ ≫ z`, then there is a canonical additive isomorphism
`j : F₁ ≅ F₂` over `Spec (of ℂ)` with `j.hom.left ≫ q.left = y.left ≫ p.left`. -/
theorem section_complexFibre_addIso {S : Scheme.{0}} {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {𝒜 : Over S} [AddObj 𝒜]
    {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    (σ : L →+* ℂ)
    {F₁ F₂ : Over (Spec (of ℂ))} [AddObj F₁] [AddObj F₂]
    {y : (Over.map (complexBase σ)).obj F₁ ⟶ T} (hy : IsGroupBaseChange (R := ℤ) (complexBase σ) y)
    {q : (Over.map (complexBase σ ≫ z)).obj F₂ ⟶ 𝒜}
    (hq : IsGroupBaseChange (R := ℤ) (complexBase σ ≫ z) q) :
    ∃ j : F₁ ≅ F₂,
      IsAdditive j.hom ∧ IsAdditive j.inv ∧
      j.hom.left ≫ q.left = y.left ≫ p.left := by
  have : IsLinear (R := ℤ) (𝟙 𝒜) := isLinear_id_over 𝒜
  obtain ⟨r, hr, hr_left⟩ := section_complexFibre_baseChange_add z hp σ hy
  obtain ⟨u, comm, hu, -⟩ := hr.exists_hom_baseChange hq (𝟙 _) (𝟙 𝒜)
  have hnat : ∀ {U : Over (Spec (of ℂ))} (x : U ⟶ F₁), hq.pointEquiv (x ≫ u) = hr.pointEquiv x := by
    intro U x; simpa using comm x
  let inv : F₂ ⟶ F₁ := hr.pointEquiv.symm (hq.pointEquiv (𝟙 F₂))
  have hright : inv ≫ u = 𝟙 F₂ := hq.pointEquiv.injective (by simp [hnat, inv])
  have hleft : u ≫ inv = 𝟙 F₁ :=
    hr.pointEquiv.injective (by
      rw [← hnat, Category.assoc, hright, Category.comp_id, ← hnat, Category.id_comp])
  let j : F₁ ≅ F₂ := ⟨u, inv, hleft, hright⟩
  have : IsAdditive j.hom := hu.toIsAddMonHom
  refine ⟨j, hu.toIsAddMonHom, isAdditive_iso_inv j, ?_⟩
  have h1 := congrArg CommaMorphism.left (hnat (𝟙 F₁))
  simpa [j, IsGroupBaseChange.pointEquiv, hr_left] using h1

/-- **Canonical `D`-linear complex-fibre identification from `z^* 𝒜 ≅ T` (ZERO reselection).** -/
theorem section_complexFibre_linearIso {S : Scheme.{0}} {D : Type} [Ring D]
    {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {𝒜 : Over S} [AddObj 𝒜] [ModuleObj D 𝒜]
    {T : Over (Spec (of (𝓞 L)))} [AddObj T] [ModuleObj D T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := D) z p)
    (σ : L →+* ℂ)
    {F₁ F₂ : Over (Spec (of ℂ))} [AddObj F₁] [ModuleObj D F₁] [AddObj F₂] [ModuleObj D F₂]
    {y : (Over.map (complexBase σ)).obj F₁ ⟶ T} (hy : IsGroupBaseChange (R := D) (complexBase σ) y)
    {q : (Over.map (complexBase σ ≫ z)).obj F₂ ⟶ 𝒜}
    (hq : IsGroupBaseChange (R := D) (complexBase σ ≫ z) q) :
    ∃ j : F₁ ≅ F₂,
      IsLinear (R := D) j.hom ∧ IsLinear (R := D) j.inv ∧
      j.hom.left ≫ q.left = y.left ≫ p.left := by
  have : IsLinear (R := D) (𝟙 𝒜) := isLinear_id_over 𝒜
  obtain ⟨r, hr, hr_left⟩ := section_complexFibre_baseChange z hp σ hy
  obtain ⟨u, comm, hu, -⟩ := hr.exists_hom_baseChange hq (𝟙 _) (𝟙 𝒜)
  have hnat : ∀ {U : Over (Spec (of ℂ))} (x : U ⟶ F₁), hq.pointEquiv (x ≫ u) = hr.pointEquiv x := by
    intro U x; simpa using comm x
  let inv : F₂ ⟶ F₁ := hr.pointEquiv.symm (hq.pointEquiv (𝟙 F₂))
  have hright : inv ≫ u = 𝟙 F₂ := hq.pointEquiv.injective (by simp [hnat, inv])
  have hleft : u ≫ inv = 𝟙 F₁ :=
    hr.pointEquiv.injective (by
      rw [← hnat, Category.assoc, hright, Category.comp_id, ← hnat, Category.id_comp])
  let j : F₁ ≅ F₂ := ⟨u, inv, hleft, hright⟩
  have : IsLinear (R := D) j.hom := hu
  refine ⟨j, hu, isLinear_iso_inv j, ?_⟩
  have h1 := congrArg CommaMorphism.left (hnat (𝟙 F₁))
  simpa [j, IsGroupBaseChange.pointEquiv, hr_left] using h1

/-- **Composing a section with a number-field base change `φ : L →+* L'`:** preserves
`IsGroupBaseChange (R := D)` for the base-changed integral fibre over `intBaseHom φ ≫ z`. -/
theorem section_comp_intBaseHom_isGroupBaseChange {S : Scheme.{0}} {D : Type} [Ring D]
    {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] (φ : L →+* L')
    (z : Spec (of (𝓞 L)) ⟶ S) {𝒜 : Over S} [AddObj 𝒜] [ModuleObj D 𝒜]
    {T : Over (Spec (of (𝓞 L)))} [AddObj T] [ModuleObj D T]
    {T' : Over (Spec (of (𝓞 L')))} [AddObj T'] [ModuleObj D T']
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := D) z p)
    {r : (Over.map (intBaseHom φ)).obj T' ⟶ T} (hr : IsGroupBaseChange (R := D) (intBaseHom φ) r) :
    ∃ p' : (Over.map (intBaseHom φ ≫ z)).obj T' ⟶ 𝒜,
      IsGroupBaseChange (R := D) (intBaseHom φ ≫ z) p' ∧ p'.left = r.left ≫ p.left :=
  ModelDescent.compose_linear_base_changes rfl hr hp

end SectionFibre

/-! ## Section 2: Additive Isomorphism Invariance of `lieLattice`, Saturated Subspaces & Period Data -/

section AddIsoInvariance

variable {K : Type} [Field K] [NumberField K]

/-- **Saturated subspace lattice:** the intersection `𝓛 ⊓ W` of an `𝓞 K`-lattice `𝓛 ≤ (ι → K)`
with any `K`-linear subspace `W ≤ (ι → K)`. For `W = markedLieSpace m incl ρ`, this is
definitionally `markedLieLattice A w m incl ρ`. -/
def saturatedLattice {ι : Type*} (𝓛 : Submodule (𝓞 K) (ι → K)) (W : Submodule K (ι → K)) :
    Submodule (𝓞 K) (ι → K) :=
  𝓛 ⊓ W.restrictScalars (𝓞 K)

/-- Any additive isomorphism `e : T₁ ≅ T₂` over `S` is an `IsGroupBaseChange (R := ℤ) (𝟙 S)`
along `e.hom`. -/
theorem isGroupBaseChange_of_addIso {S : Scheme.{0}}
    {T₁ T₂ : Over S} [AddObj T₁] [AddObj T₂]
    (e : T₁ ≅ T₂) [IsAdditive e.hom] :
    IsGroupBaseChange (R := ℤ) (𝟙 S)
      (Over.homMk e.hom.left (by simp [Over.w]) : (Over.map (𝟙 S)).obj T₁ ⟶ T₂) := by
  let p : (Over.map (𝟙 S)).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
  have : IsIso p.left := (Over.forget S).map_isIso e.hom
  have sq : IsPullback p.left T₁.hom T₂.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by change e.hom.left ≫ T₂.hom = T₁.hom ≫ 𝟙 S; rw [Category.comp_id, Over.w]⟩
  refine ⟨sq, ?_⟩
  intro U
  let j : (Over.map (𝟙 S)).obj U ⟶ U := Over.homMk (𝟙 U.left) (by simp [Over.map])
  have hcomp (u : U ⟶ T₁) : (Over.map (𝟙 S)).map u ≫ p = j ≫ u ≫ e.hom := by
    ext1
    change u.left ≫ e.hom.left = 𝟙 U.left ≫ u.left ≫ e.hom.left
    exact (Category.id_comp _).symm
  have hadd : ∀ x y : U ⟶ T₁, (Over.map (𝟙 S)).map (x + y) ≫ p =
      ((Over.map (𝟙 S)).map x ≫ p) + ((Over.map (𝟙 S)).map y ≫ p) := fun x y ↦ by
    rw [hcomp (x + y), hcomp x, hcomp y, add_comp, comp_add]
  exact
    { map_add := hadd
      map_smul := fun n x ↦
        (AddMonoidHom.mk' (fun u : U ⟶ T₁ ↦ (Over.map (𝟙 S)).map u ≫ p) hadd).map_zsmul n x }

/-- Any `D`-linear isomorphism `e : T₁ ≅ T₂` over `S` is an `IsGroupBaseChange (R := D) (𝟙 S)`. -/
theorem isGroupBaseChange_of_linearIso {S : Scheme.{0}} {D : Type} [Ring D]
    {T₁ T₂ : Over S} [AddObj T₁] [AddObj T₂] [ModuleObj D T₁] [ModuleObj D T₂]
    (e : T₁ ≅ T₂) [IsLinear (R := D) e.hom] :
    IsGroupBaseChange (R := D) (𝟙 S)
      (Over.homMk e.hom.left (by simp [Over.w]) : (Over.map (𝟙 S)).obj T₁ ⟶ T₂) := by
  let p : (Over.map (𝟙 S)).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
  have : IsIso p.left := (Over.forget S).map_isIso e.hom
  have sq : IsPullback p.left T₁.hom T₂.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by change e.hom.left ≫ T₂.hom = T₁.hom ≫ 𝟙 S; rw [Category.comp_id, Over.w]⟩
  refine ⟨sq, ?_⟩
  intro U
  let j : (Over.map (𝟙 S)).obj U ⟶ U := Over.homMk (𝟙 U.left) (by simp [Over.map])
  have hcomp (u : U ⟶ T₁) : (Over.map (𝟙 S)).map u ≫ p = j ≫ u ≫ e.hom := by
    ext1
    change u.left ≫ e.hom.left = 𝟙 U.left ≫ u.left ≫ e.hom.left
    exact (Category.id_comp _).symm
  constructor
  · intro x y
    change (Over.map (𝟙 S)).map (x + y) ≫ p =
      ((Over.map (𝟙 S)).map x ≫ p) + ((Over.map (𝟙 S)).map y ≫ p)
    rw [hcomp (x + y), hcomp x, hcomp y, add_comp, comp_add]
  · intro a x
    change (Over.map (𝟙 S)).map (a • x) ≫ p = a • ((Over.map (𝟙 S)).map x ≫ p)
    rw [hcomp (a • x), hcomp x, IsLinear.smul_comp, ModuleObj.comp_smul]

variable {T₁ T₂ : Over (Spec (of (𝓞 K)))} [AddObj T₁] [AddObj T₂]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : T₂.left.Opens} {w : ι → Γ(T₂.left, V)}

/-- Pullback of an `O`-Lie chart along an `O`-linear isomorphism `e : T₁ ≅ T₂` over `Spec (𝓞 K)`. -/
theorem isLieChart_pullChart_linearIso {O : Type} [Ring O] [ModuleObj O T₁] [ModuleObj O T₂]
    (e : T₁ ≅ T₂) [IsLinear (R := O) e.hom]
    {m : O → Matrix ι ι (of K)} (hw : IsLieChart T₂ (genericBase K) V w m) :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    IsLieChart T₁ (genericBase K) (p.left ⁻¹ᵁ V) (pullChart p w) m := by
  intro p
  have hp := isGroupBaseChange_of_linearIso (D := O) e
  have hw' : IsLieChart T₂ (genericBase K ≫ 𝟙 (Spec (of (𝓞 K)))) V w m := by
    simpa [Category.comp_id] using hw
  exact IsLieChart.baseChange hp hw'

omit [Fintype ι] [DecidableEq ι] in
/-- **Exact preservation of `lieLattice` under ANY additive isomorphism `e : T₁ ≅ T₂`** (ring-free
and smoothness-free; works even when `T₁` and `T₂` carry different endomorphism rings). -/
theorem lieLattice_pullChart_addIso (e : T₁ ≅ T₂) [IsAdditive e.hom] :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    lieLattice T₁ (pullChart p w) = lieLattice T₂ w := by
  intro p
  have hp := isGroupBaseChange_of_addIso e
  have hpush_gen (y₁ : Over.mk (intDualBase K) ⟶ T₁) :
      genericTangent T₂ (pushPoint p (Category.comp_id _) y₁) =
        pushPoint p (Category.comp_id _) (genericTangent T₁ y₁) := by
    ext1; simp [genericTangent, pushPoint, Category.assoc]
  have hcoords (y₁ : Over.mk (intDualBase K) ⟶ T₁) :
      lieCoords T₁ (pullChart p w) y₁ = lieCoords T₂ w (pushPoint p (Category.comp_id _) y₁) := by
    funext i
    simp only [lieCoords, hpush_gen]
    rw [hp.tangentCoords_pull w (Category.comp_id _) (genericTangent T₁ y₁)]
  have hset :
      {c | ∃ y : Over.mk (intDualBase K) ⟶ T₁, IsIntegralTangent T₁ y ∧
          lieCoords T₁ (pullChart p w) y = c} =
      {c | ∃ y : Over.mk (intDualBase K) ⟶ T₂, IsIntegralTangent T₂ y ∧ lieCoords T₂ w y = c} := by
    ext c
    constructor
    · rintro ⟨y₁, hy₁, rfl⟩
      exact ⟨pushPoint p (Category.comp_id _) y₁,
        (hp.isInfinitesimal_push_iff _ (Category.comp_id _) y₁).mpr hy₁, (hcoords y₁).symm⟩
    · rintro ⟨y₂, hy₂, rfl⟩
      obtain ⟨y₁, hy₁_eq, -⟩ := hp.existsUnique_push_eq (Category.comp_id _) y₂
      refine ⟨y₁, (hp.isInfinitesimal_push_iff _ (Category.comp_id _) y₁).mp (hy₁_eq ▸ hy₂), ?_⟩
      rw [hcoords y₁, hy₁_eq]
  unfold lieLattice
  rw [hset]

omit [Fintype ι] [DecidableEq ι] in
/-- **Exact preservation of every saturated subspace lattice under ANY additive isomorphism
`e : T₁ ≅ T₂`.** -/
theorem saturatedLattice_lieLattice_addIso (e : T₁ ≅ T₂) [IsAdditive e.hom]
    (W : Submodule K (ι → K)) :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    saturatedLattice (lieLattice T₁ (pullChart p w)) W = saturatedLattice (lieLattice T₂ w) W := by
  intro p
  unfold saturatedLattice
  rw [lieLattice_pullChart_addIso e]

omit [NumberField K] [DecidableEq ι] in
/-- **Exact preservation of `IsPeriodDatumOn` under ANY additive isomorphism `e : T₁ ≅ T₂`:**
same lattice `Λ`, same period matrix `P`, same scalar `κ`, same uniformising family up to `e`. -/
theorem IsPeriodDatumOn.of_addIso (e : T₁ ≅ T₂) [IsAdditive e.hom]
    {σ : K →+* ℂ} {u₂ : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ T₂)}
    {Λ : Submodule ℤ (ι → ℂ)} {P : Matrix ι ι ℂ} {κ : ℝ}
    (hP : IsPeriodDatumOn T₂ w σ u₂ Λ P κ) :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    let hp := isGroupBaseChange_of_addIso e
    let u₁ : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ T₁) :=
      (hp.pushAddEquiv (Category.comp_id _)).symm.toAddMonoidHom.comp u₂
    IsPeriodDatumOn T₁ (pullChart p w) σ u₁ Λ P κ := by
  intro p hp u₁
  obtain ⟨D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := hP
  let E := hp.pushAddEquiv (Category.comp_id (complexBase σ))
  have hu₁_push (v : ι → ℂ) : pushPoint p (Category.comp_id _) (u₁ v) = u₂ v :=
    hp.pushPoint_pushAddEquiv_symm (Category.comp_id _) (u₂ v)
  have hu₁_left (v : ι → ℂ) : (u₁ v).left = (u₂ v).left ≫ e.inv.left := by
    have h1 : (u₁ v).left ≫ e.hom.left = (u₂ v).left := congrArg CommaMorphism.left (hu₁_push v)
    calc (u₁ v).left = (u₁ v).left ≫ (e.hom.left ≫ e.inv.left) := by
            rw [← Over.comp_left, e.hom_inv_id, Over.id_left, Category.comp_id]
      _ = ((u₁ v).left ≫ e.hom.left) ≫ e.inv.left := by rw [Category.assoc]
      _ = (u₂ v).left ≫ e.inv.left := by rw [h1]
  refine ⟨D, fun x ↦ ?_, E.symm.surjective.comp h_surj, fun x ↦ ?_, h_fund, h_κ, fun x i ↦ ?_,
    h_disc, ?_⟩
  · rw [← h_ker x]
    exact E.symm.map_eq_zero_iff
  · have hfn : (fun v ↦ (u₁ v).left) = fun v ↦ (u₂ v).left ≫ e.inv.left := funext hu₁_left
    rw [hfn]
    exact (h_hol x).comp_hom e.inv.left
  · have hfn : (fun v ↦ PointFn.ofSection (pullChart p w i) (of ℂ) (u₁ v).left) =
        fun v ↦ PointFn.ofSection (w i) (of ℂ) (u₂ v).left := by
      funext v
      rw [ofSection_pull (p := p) (w i)]
      exact congrArg (PointFn.ofSection (w i) (of ℂ)) (congrArg CommaMorphism.left (hu₁_push v))
    rw [hfn]
    exact h_der x i
  · intro W _ γ hγ
    obtain ⟨F, hF⟩ := h_univ (E.toAddMonoidHom.comp γ) (hγ.comp_hom p.left)
    exact ⟨F, fun v ↦ E.injective ((E.apply_symm_apply (u₂ (F v))).trans (hF v))⟩

omit [NumberField K] [DecidableEq ι] in
/-- **Exact preservation of `IsPeriodDatum` under ANY additive isomorphism `e : T₁ ≅ T₂`.** -/
theorem IsPeriodDatum.of_addIso (e : T₁ ≅ T₂) [IsAdditive e.hom]
    {σ : K →+* ℂ} {P : Matrix ι ι ℂ} {κ : ℝ} (hP : IsPeriodDatum T₂ w σ P κ) :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    IsPeriodDatum T₁ (pullChart p w) σ P κ := by
  intro p
  obtain ⟨u₂, Λ, hOn⟩ := (isPeriodDatum_iff_exists_on T₂ w).1 hP
  exact (isPeriodDatum_iff_exists_on T₁ (pullChart p w)).2 ⟨_, Λ, hOn.of_addIso e⟩

/-- **Exact preservation of `IsFaltingsHeight` under ANY additive isomorphism `e : T₁ ≅ T₂`**
(same period matrices `P`, same scalars `κ`, same `HermFam.ofPeriods`, same `lieLattice`). -/
theorem IsFaltingsHeight.of_addIso (e : T₁ ≅ T₂) [IsAdditive e.hom] {x : ℝ}
    (hx : IsFaltingsHeight T₂ w x) :
    let p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj T₁ ⟶ T₂ := Over.homMk e.hom.left (by simp [Over.w])
    IsFaltingsHeight T₁ (pullChart p w) x := by
  intro p
  obtain ⟨P, hP, κ, hκ, hPD, rfl⟩ := hx
  refine ⟨P, hP, κ, hκ, fun σ ↦ (hPD σ).of_addIso e, ?_⟩
  unfold faltingsHeightInChart
  rw [lieLattice_pullChart_addIso e]

end AddIsoInvariance

/-! ## Section 3: Section Pullback of Charts, Integral `lieLattice` & Fibre Period Data -/

section SectionChartsAndPeriods

variable {S : Scheme.{0}} {𝒜 : Over S} [AddObj 𝒜]

/-- **Complex-fibre period datum of a group scheme `𝒜 / S` at a complex point `s_ℂ : Spec ℂ ⟶ S`:**
generalizes `IsPeriodDatumOn` from `S = Spec (𝓞 K)` to an arbitrary base scheme `S` (such as an
integral Shimura curve `X_U`). -/
def IsFibrePeriodDatumOn {ι : Type} [Fintype ι] [DecidableEq ι]
    (𝒜 : Over S) [AddObj 𝒜] {V : 𝒜.left.Opens} (w : ι → Γ(𝒜.left, V))
    (s_ℂ : Spec (of ℂ) ⟶ S) (e : (ι → ℂ) →+ (Over.mk s_ℂ ⟶ 𝒜))
    (Λ : Submodule ℤ (ι → ℂ)) (P : Matrix ι ι ℂ) (κ : ℝ) : Prop :=
  ∃ D : Set (ι → ℂ),
    (∀ x, e x = 0 ↔ x ∈ Λ) ∧ Function.Surjective e ∧
    (∀ x, HolomorphicAt (fun v ↦ (e v).left) x) ∧
    IsAddFundamentalDomain Λ.toAddSubgroup D volume ∧
    κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / (volume D).toReal ∧
    (∀ (x : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ) (e v).left) 0 (P.mulVec x) = x i) ∧
    DiscreteTopology Λ ∧
    ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk s_ℂ ⟶ 𝒜)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v

omit [AddObj 𝒜] in
/-- **Holomorphy of points along an open immersion `U.ι`:** a family of complex points of an open
subscheme `U ⊆ X` is holomorphic at `w₀` as soon as its composition with `U.ι` is. -/
private lemma hasGermAt_of_opens_ι {X : Scheme.{0}} (U : X.Opens) {T : Type*} [TopologicalSpace T]
    {Q : (T → ℂ) → Prop} {w₀ : T} [GermClass Q w₀]
    {φ : T → (Spec (of ℂ) ⟶ (U : Scheme.{0}))}
    (hφ : HasGermAt Q (fun v ↦ φ v ≫ U.ι) w₀) : HasGermAt Q φ w₀ := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := φ w₀ (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  let W' : X.Opens := U.ι ''ᵁ W
  have hpre : U.ι ⁻¹ᵁ W' = W := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact U.ι.isOpenEmbedding.injective hyx ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hlands_iff (v : T) : LandsIn (φ v) W ↔ LandsIn (φ v ≫ U.ι) W' := by
    rw [← landsIn_preimage, hpre]
  have hxW' : LandsIn (φ w₀ ≫ U.ι) W' := (hlands_iff w₀).1 (landsIn_iff_mem.2 hxW)
  have h_near : ∀ᶠ v in nhds w₀, LandsIn (φ v) W :=
    ((hφ (PointFn.isRegularOn_ofSection (s := (0 : Γ(X, W')))) hxW').1).mono
      fun v hv ↦ (hlands_iff v).2 hv
  refine HasGermAt.of_affine hW h_near fun s ↦ ?_
  let s₀ : Γ(X, W') := (U.ι.appIso W).inv s
  have hs_eq : U.ι.appLE W' W (le_of_eq hpre.symm) s₀ = s := by
    have hhom : U.ι.appLE W' W (le_of_eq hpre.symm) = (U.ι.appIso W).hom := by
      rw [Scheme.Hom.appIso_hom']
    rw [hhom]
    exact congrArg (fun f : Γ(U, W) ⟶ Γ(U, W) ↦ f s) (U.ι.appIso W).inv_hom_id
  have hfn : (fun v ↦ PointFn.ofSection s (of ℂ) (φ v)) =ᶠ[nhds w₀]
      fun v ↦ PointFn.ofSection s₀ (of ℂ) (φ v ≫ U.ι) := by
    filter_upwards [h_near] with v hv
    rw [← hs_eq]
    exact PointFn.ofSection_appLE U.ι (le_of_eq hpre.symm) s₀ hv
  have hQ₀ : Q fun v ↦ PointFn.ofSection s₀ (of ℂ) (φ v ≫ U.ι) :=
    (hφ (PointFn.isRegularOn_ofSection (s := s₀)) hxW').2
  have h1 := GermClass.comp (Q := Q) (w₀ := w₀) (p := fun v (_ : Unit) ↦
    PointFn.ofSection s₀ (of ℂ) (φ v ≫ U.ι)) (fun _ ↦ hQ₀)
  exact h1.2 (g := fun x : Unit → ℂ ↦ x ())
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt _)
    (hfn.symm)

omit [AddObj 𝒜] in
/-- **Holomorphy of points along an arbitrary section pullback `p : (Over.map z).obj T ⟶ 𝒜`:**
works for **ANY (not necessarily affine!) base scheme `S`** (such as a projective Shimura curve
`X_U`), by localizing `S` at an affine open neighborhood of `(s_ℂ ≫ z) (closedPoint ℂ)`. -/
lemma holomorphicAt_of_section_comp_left {S' : Scheme.{0}} {z : S' ⟶ S} {T : Over S'}
    {p : (Over.map z).obj T ⟶ 𝒜} (hpb : IsPullback p.left T.hom 𝒜.hom z)
    (s_ℂ : Spec (of ℂ) ⟶ S') {W : Type} [FinComplexSpace W]
    (φ : W → (Over.mk s_ℂ ⟶ T)) (w₀ : W) :
    HolomorphicAt (fun v ↦ (φ v).left) w₀ ↔ HolomorphicAt (fun v ↦ (φ v).left ≫ p.left) w₀ := by
  constructor
  · intro hφ; exact hφ.comp_hom p.left
  · intro hφ
    have h1 : IsPullback (pullback.fst T.hom s_ℂ) (pullback.snd T.hom s_ℂ) T.hom s_ℂ :=
      IsPullback.of_hasPullback _ _
    have h2 := h1.paste_horiz hpb
    obtain ⟨U_S, hU_S, hxU_S, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := (s_ℂ ≫ z) (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
    have h_cU : LandsIn (s_ℂ ≫ z) U_S := landsIn_iff_mem.2 hxU_S
    have h_range_c : Set.range (s_ℂ ≫ z).base ⊆ Set.range U_S.ι.base := by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact h_cU trivial
    let c_U : Spec (of ℂ) ⟶ (U_S : Scheme.{0}) :=
      IsOpenImmersion.lift U_S.ι (s_ℂ ≫ z) h_range_c
    have hc_U : c_U ≫ U_S.ι = s_ℂ ≫ z := IsOpenImmersion.lift_fac U_S.ι (s_ℂ ≫ z) h_range_c
    let U_𝒜 : 𝒜.left.Opens := 𝒜.hom ⁻¹ᵁ U_S
    have h_pbU : IsPullback U_𝒜.ι (𝒜.hom ∣_ U_S) 𝒜.hom U_S.ι :=
      (isPullback_morphismRestrict 𝒜.hom U_S).flip
    let p_U : pullback T.hom s_ℂ ⟶ (U_𝒜 : Scheme.{0}) :=
      h_pbU.lift (pullback.fst T.hom s_ℂ ≫ p.left) (pullback.snd T.hom s_ℂ ≫ c_U) (by
        rw [Category.assoc, ← Category.assoc (pullback.fst T.hom s_ℂ), h2.w, ← hc_U, Category.assoc])
    have hp_U_fst : p_U ≫ U_𝒜.ι = pullback.fst T.hom s_ℂ ≫ p.left := h_pbU.lift_fst _ _ _
    have hp_U_snd : p_U ≫ (𝒜.hom ∣_ U_S) = pullback.snd T.hom s_ℂ ≫ c_U := h_pbU.lift_snd _ _ _
    have h2_U : IsPullback p_U (pullback.snd T.hom s_ℂ) (𝒜.hom ∣_ U_S) c_U :=
      IsPullback.of_right (by simpa only [hp_U_fst, hc_U] using h2) hp_U_snd h_pbU
    have : IsAffine (U_S : Scheme.{0}) := hU_S
    let ψ : W → (Spec (of ℂ) ⟶ pullback T.hom s_ℂ) := fun v ↦
      pullback.lift (φ v).left (𝟙 _) ((Over.w (φ v)).trans (Category.id_comp _).symm)
    have hψ₁ (v : W) : ψ v ≫ pullback.fst T.hom s_ℂ = (φ v).left := pullback.lift_fst _ _ _
    have hψ₂ (v : W) : ψ v ≫ pullback.snd T.hom s_ℂ = 𝟙 _ := pullback.lift_snd _ _ _
    have hψ_U : HolomorphicAt (fun v ↦ ψ v ≫ p_U) w₀ := by
      refine hasGermAt_of_opens_ι U_𝒜 ?_
      have h_eq : (fun v ↦ (ψ v ≫ p_U) ≫ U_𝒜.ι) = fun v ↦ (φ v).left ≫ p.left :=
        funext fun v ↦ by rw [Category.assoc, hp_U_fst, ← Category.assoc, hψ₁]
      rw [h_eq]; exact hφ
    have hψ : HolomorphicAt ψ w₀ := HasGermAt.of_complexFibre h2_U hψ₂ hψ_U
    have h_eq : (fun v ↦ (φ v).left) = fun v ↦ ψ v ≫ pullback.fst T.hom s_ℂ :=
      funext fun v ↦ (hψ₁ v).symm
    rw [h_eq]
    exact hψ.comp_hom _

/-- **Exact two-way equivalence of period data along an arbitrary section `z : Spec (𝓞 L) ⟶ S`
(ring-free):** if `p : (Over.map z).obj T ⟶ 𝒜` identifies `T` as `z^* 𝒜`
(`IsGroupBaseChange (R := ℤ) z p`), then for EVERY embedding `σ : L →+* ℂ` and EVERY chart `(V, w)`
on `𝒜`, a uniformising family `e_T` on `T` gives an `IsPeriodDatumOn T (pullChart p w) σ e_T Λ P κ`
IF AND ONLY IF its image in `𝒜` gives an `IsFibrePeriodDatumOn 𝒜 w (complexBase σ ≫ z) _ Λ P κ`
(preserving `Λ`, `P`, `κ`, and `HermFam.ofPeriods`). -/
theorem isPeriodDatumOn_pullChart_section_iff {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : 𝒜.left.Opens} (w : ι → Γ(𝒜.left, V))
    (σ : L →+* ℂ) (e_T : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ T))
    (Λ : Submodule ℤ (ι → ℂ)) (P : Matrix ι ι ℂ) (κ : ℝ) :
    IsPeriodDatumOn T (pullChart p w) σ e_T Λ P κ ↔
      IsFibrePeriodDatumOn 𝒜 w (complexBase σ ≫ z)
        ((hp.pushAddEquiv (rfl : complexBase σ ≫ z = _)).toAddMonoidHom.comp e_T) Λ P κ := by
  let E := hp.pushAddEquiv (rfl : complexBase σ ≫ z = _)
  have hfn_eval (i : ι) :
      (fun v ↦ PointFn.ofSection (pullChart p w i) (of ℂ) (e_T v).left) =
        fun v ↦ PointFn.ofSection (w i) (of ℂ)
          (((hp.pushAddEquiv (rfl : complexBase σ ≫ z = _)).toAddMonoidHom.comp e_T) v).left := by
    funext v
    exact ofSection_pull (p := p) (w i) (of ℂ) (e_T v).left
  constructor
  · rintro ⟨D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩
    refine ⟨D, fun x ↦ ?_, E.surjective.comp h_surj, fun x ↦ ?_, h_fund, h_κ, fun x i ↦ ?_,
      h_disc, ?_⟩
    · change E (e_T x) = 0 ↔ x ∈ Λ
      rw [E.map_eq_zero_iff, h_ker]
    · exact (holomorphicAt_of_section_comp_left hp.isPullback (complexBase σ) (fun v ↦ e_T v) x).1
        (h_hol x)
    · rw [← hfn_eval i]; exact h_der x i
    · intro W _ γ hγ
      let γ_T : W →+ (Over.mk (complexBase σ) ⟶ T) := E.symm.toAddMonoidHom.comp γ
      have hγ_T_left (v : W) : (γ_T v).left ≫ p.left = (γ v).left :=
        congrArg CommaMorphism.left (hp.pushPoint_pushAddEquiv_symm rfl (γ v))
      have hγ_T : HolomorphicAt (fun v ↦ (γ_T v).left) 0 :=
        (holomorphicAt_of_section_comp_left hp.isPullback (complexBase σ) (fun v ↦ γ_T v) 0).2
          (by simpa only [hγ_T_left] using hγ)
      obtain ⟨F, hF⟩ := h_univ γ_T hγ_T
      refine ⟨F, fun v ↦ ?_⟩
      change E (e_T (F v)) = γ v
      rw [hF v]
      exact E.apply_symm_apply (γ v)
  · rintro ⟨D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩
    refine ⟨D, fun x ↦ ?_, ?_, fun x ↦ ?_, h_fund, h_κ, fun x i ↦ ?_, h_disc, ?_⟩
    · rw [← h_ker x]
      exact E.map_eq_zero_iff.symm
    · intro y
      obtain ⟨v, hv⟩ := h_surj (E y)
      exact ⟨v, E.injective hv⟩
    · exact (holomorphicAt_of_section_comp_left hp.isPullback (complexBase σ) (fun v ↦ e_T v) x).2
        (h_hol x)
    · rw [hfn_eval i]; exact h_der x i
    · intro W _ γ hγ
      obtain ⟨F, hF⟩ := h_univ (E.toAddMonoidHom.comp γ) (hγ.comp_hom p.left)
      exact ⟨F, fun v ↦ E.injective (hF v)⟩

/-- **Exact integral `lieLattice` from an étale chart of `𝒜 / S` containing the zero section
along `z : Spec (𝓞 L) ⟶ S` (ring-free):** if `(V, w)` is an étale chart of `𝒜` over `S` whose
open `V` contains `(0 : Over.mk z ⟶ 𝒜)` (and `pullChart p w` is a `ℤ`-Lie chart on the generic
fibre of `T`), then `lieLattice T (pullChart p w)` is LITERALLY the integral lattice `(𝓞 L)^ι`! -/
theorem mem_lieLattice_pullChart_of_section_etaleChart_iff {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : 𝒜.left.Opens} {w : ι → Γ(𝒜.left, V)}
    (hw_et : IsEtaleChart 𝒜.hom V w)
    (h0_V : LandsIn (0 : Over.mk z ⟶ 𝒜).left V)
    {m : ℤ → Matrix ι ι (of L)}
    (hw_lie : IsLieChart T (genericBase L) (p.left ⁻¹ᵁ V) (pullChart p w) m)
    (c : ι → L) :
    c ∈ lieLattice T (pullChart p w) ↔ ∀ i : ι, c i ∈ (algebraMap (𝓞 L) L).range := by
  have h0_T : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ T).left (p.left ⁻¹ᵁ V) := by
    refine landsIn_preimage.2 ?_
    have h0_eq : (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ T).left ≫ p.left =
        (0 : Over.mk z ⟶ 𝒜).left :=
      congrArg CommaMorphism.left (hp.push_zero (Category.id_comp z))
    rw [h0_eq]; exact h0_V
  have h0_intDual : LandsIn (0 : Over.mk (intDualBase L) ⟶ T).left (p.left ⁻¹ᵁ V) := by
    rw [← comp_zeroSection]; exact h0_T.comp _
  have hwT_et : IsEtaleChart T.hom (p.left ⁻¹ᵁ V) (pullChart p w) := hw_et.baseChange hp
  have hdual_eq : Spec.map (ofHom (dualMap (algebraMap (𝓞 L) L))) ≫ intDualBase L = genDualBase L := by
    have hdm : dualMap (algebraMap (𝓞 L) L) = dualIncl L := by
      ext x <;> simp [dualMap, dualIncl]
    rw [hdm]
  rw [mem_lieLattice_iff T (pullChart p w) hw_lie]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hcoords := congrFun (tangentCoords_dualRestrict (z := pullChart p w)
      (algebraMap (𝓞 L) L) hdual_eq h0_intDual hy) i
    refine ⟨(tangentCoords (pullChart p w) y i).snd, ?_⟩
    have hgt : genericTangent T y = dualRestrict (algebraMap (𝓞 L) L) hdual_eq y := by
      ext1
      change Spec.map (ofHom (dualIncl L)) ≫ y.left =
        Spec.map (ofHom (dualMap (algebraMap (𝓞 L) L))) ≫ y.left
      have hdm : dualIncl L = dualMap (algebraMap (𝓞 L) L) := by
        ext x <;> simp [dualMap, dualIncl]
      rw [hdm]
    rw [lieCoords, hgt, hcoords, Function.comp_apply, snd_dualMap]
  · intro hc
    choose a ha using hc
    let ψ : of (TrivSqZeroExt (𝓞 L) (𝓞 L)) ⟶ of (𝓞 L) :=
      ofHom (fstHom (𝓞 L) (𝓞 L) (𝓞 L)).toRingHom
    have : IsSqZeroExt ψ := inferInstance
    let l : ι → TrivSqZeroExt (𝓞 L) (𝓞 L) := fun i ↦
      PointFn.ofSection (pullChart p w i) (of (TrivSqZeroExt (𝓞 L) (𝓞 L)))
        (0 : Over.mk (intDualBase L) ⟶ T).left + inr (a i)
    have h0_fst : Spec.map ψ ≫ intDualBase L = 𝟙 (Spec (of (𝓞 L))) := by
      rw [intDualBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomp : (fstHom (𝓞 L) (𝓞 L) (𝓞 L)).toRingHom.comp (inlHom (𝓞 L) (𝓞 L)) =
          RingHom.id (𝓞 L) := RingHom.ext fun _ ↦ rfl
      rw [hcomp]; exact Spec.map_id _
    have h0_left : (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ T).left =
        Spec.map ψ ≫ (0 : Over.mk (intDualBase L) ⟶ T).left := by
      rw [← comp_zeroSection (intDualBase L), ← Category.assoc, h0_fst, Category.id_comp]
    have hl : ψ ∘ l = (fun s ↦ PointFn.ofSection s (of (𝓞 L))
        (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ T).left) ∘ pullChart p w := by
      funext i
      change (fstHom (𝓞 L) (𝓞 L) (𝓞 L)) (l i) = _
      simp only [l, map_add, fstHom_apply, fst_inr, add_zero]
      rw [h0_left]
      exact (PointFn.isRegularOn_ofSection (s := pullChart p w i) ψ _ h0_intDual).symm
    obtain ⟨y, ⟨hy_zero, hy_coords⟩, -⟩ :=
      hwT_et (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ T).left l h0_T
        (by rw [h0_fst]; exact Over.w (0 : Over.mk (𝟙 _) ⟶ T)) hl
    have hy_inf : IsIntegralTangent T y := by
      unfold IsIntegralTangent IsInfinitesimal
      apply Over.OverMorphism.ext
      change Spec.map ψ ≫ y.left = (0 : Over.mk (Spec.map ψ ≫ intDualBase L) ⟶ T).left
      rw [hy_zero, ← comp_zeroSection, h0_fst, Category.id_comp]
    refine ⟨y, hy_inf, funext fun i ↦ ?_⟩
    have htc : tangentCoords (pullChart p w) y i = inr (a i) := by
      have hy_i : PointFn.ofSection (pullChart p w i) (of (TrivSqZeroExt (𝓞 L) (𝓞 L))) y.1 = l i :=
        congrFun hy_coords i
      rw [tangentCoords, hy_i]
      simp only [l, add_sub_cancel_left]
    have hrestr := congrFun (tangentCoords_dualRestrict (z := pullChart p w)
      (algebraMap (𝓞 L) L) hdual_eq h0_intDual hy_inf) i
    have hgt : genericTangent T y = dualRestrict (algebraMap (𝓞 L) L) hdual_eq y := by
      ext1
      change Spec.map (ofHom (dualIncl L)) ≫ y.left =
        Spec.map (ofHom (dualMap (algebraMap (𝓞 L) L))) ≫ y.left
      have hdm : dualIncl L = dualMap (algebraMap (𝓞 L) L) := by
        ext x <;> simp [dualMap, dualIncl]
      rw [hdm]
    rw [lieCoords, hgt, hrestr, Function.comp_apply, htc, snd_dualMap, snd_inr]
    exact ha i

/-- **Exact equality `lieLattice T (pullChart p w) = stdLattice`** when `(V, w)` is an étale chart
of `𝒜 / S` containing the zero section along `z`. -/
theorem lieLattice_pullChart_of_section_etaleChart {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : 𝒜.left.Opens} {w : ι → Γ(𝒜.left, V)}
    (hw_et : IsEtaleChart 𝒜.hom V w)
    (h0_V : LandsIn (0 : Over.mk z ⟶ 𝒜).left V)
    {m : ℤ → Matrix ι ι (of L)}
    (hw_lie : IsLieChart T (genericBase L) (p.left ⁻¹ᵁ V) (pullChart p w) m) :
    lieLattice T (pullChart p w) = stdLattice L ι := by
  ext c
  rw [mem_lieLattice_pullChart_of_section_etaleChart_iff z hp hw_et h0_V hw_lie]
  constructor
  · intro hc
    choose a ha using hc
    have hceq : c = ∑ i : ι, a i • (Pi.single i (1 : L) : ι → L) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, ha]
    rw [hceq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hc
    refine Submodule.span_induction ?_ (fun _ ↦ ⟨0, map_zero _⟩)
      (fun u v _ _ hu hv i ↦ by
        obtain ⟨a, ha⟩ := hu i
        obtain ⟨b, hb⟩ := hv i
        exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩)
      (fun r u _ hu i ↦ by
        obtain ⟨a, ha⟩ := hu i
        exact ⟨r * a, by rw [map_mul, ha]; rfl⟩) hc
    rintro _ ⟨j, rfl⟩ i
    by_cases hij : i = j
    · subst hij; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hij]⟩

/-- **Saturated subspace lattice in a section-pulled étale chart:** for ANY `L`-subspace
`W ≤ (ι → L)` (in particular any marked block `markedLieSpace m incl ρ`),
`saturatedLattice (lieLattice T (pullChart p w)) W = stdLattice ⊓ W`. When `W` is a coordinate
block `{v | ∀ i ∉ b, v i = 0}`, this is the exact free integral lattice `(𝓞 L)^b` with zero
index defect. -/
theorem saturatedLattice_pullChart_of_section_etaleChart {L : Type} [Field L] [NumberField L]
    (z : Spec (of (𝓞 L)) ⟶ S) {T : Over (Spec (of (𝓞 L)))} [AddObj T]
    {p : (Over.map z).obj T ⟶ 𝒜} (hp : IsGroupBaseChange (R := ℤ) z p)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : 𝒜.left.Opens} {w : ι → Γ(𝒜.left, V)}
    (hw_et : IsEtaleChart 𝒜.hom V w)
    (h0_V : LandsIn (0 : Over.mk z ⟶ 𝒜).left V)
    {m : ℤ → Matrix ι ι (of L)}
    (hw_lie : IsLieChart T (genericBase L) (p.left ⁻¹ᵁ V) (pullChart p w) m)
    (W : Submodule L (ι → L)) :
    saturatedLattice (lieLattice T (pullChart p w)) W =
      stdLattice L ι ⊓ W.restrictScalars (𝓞 L) := by
  unfold saturatedLattice
  rw [lieLattice_pullChart_of_section_etaleChart z hp hw_et h0_V hw_lie]

end SectionChartsAndPeriods

/-! ## Section 4: Saturated Subspace Base Change & Arbitrary-`RingHom` Invariance -/

section SaturatedSubspaceBaseChange

variable {R R' K K' : Type*} [CommRing R] [CommRing R'] [Field K] [Field K']
  [Algebra R K] [Algebra R R'] [Algebra R' K'] [Algebra K K'] [Algebra R K']
  [IsScalarTower R K K'] [IsScalarTower R R' K'] {ι : Type*} [Fintype ι]

/-- **Scalar extension of a `K`-subspace `W ≤ (ι → K)` to `K'`.** -/
def baseChangeSubspace (W : Submodule K (ι → K)) : Submodule K' (ι → K') :=
  Submodule.span K' ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (W : Set (ι → K)))

/-- **Generalizing `EigenlineBaseChange.mem_span_of_single_mem_span` to ANY `K`-subspace
`W ≤ (ι → K)`:** for a projective ring extension `R → R'` (e.g. `𝓞 K → 𝓞 K'`), a lattice
`𝓛 ≤ (ι → K)` with common denominator `d`, and ANY `K`-linear subspace `W ≤ (ι → K)`, every
element of `(R' · 𝓛) ∩ (K' · W)` lies in `R' · (𝓛 ∩ W)`. -/
theorem mem_span_of_mem_subspace_span [DecidableEq ι] [Module.Projective R R']
    [IsDomain R] [IsFractionRing R K]
    (hR' : Function.Injective (algebraMap R' K'))
    (𝓛 : Submodule R (ι → K)) {d : R} (hd0 : algebraMap R K d ≠ 0)
    (hd : ∀ l ∈ 𝓛, ∀ k, ∃ r : R, algebraMap R K r = algebraMap R K d * l k)
    (W : Submodule K (ι → K)) {x : ι → K'}
    (hx𝓛 : x ∈ Submodule.span R' ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (𝓛 : Set (ι → K))))
    (hxW : x ∈ baseChangeSubspace (K' := K') W) :
    x ∈ Submodule.span R'
      ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' ((𝓛 ⊓ W.restrictScalars R : Submodule R (ι → K)) :
        Set (ι → K))) := by
  classical
  let bQ := Module.finBasis K ((ι → K) ⧸ W)
  let ψ : Fin (Module.finrank K ((ι → K) ⧸ W)) → ((ι → K) →ₗ[K] K) :=
    fun r ↦ (bQ.coord r).comp W.mkQ
  have hmemW (v : ι → K) : v ∈ W ↔ ∀ r : Fin (Module.finrank K ((ι → K) ⧸ W)), ψ r v = 0 := by
    rw [← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hv r; simp [ψ, hv]
    · intro hv
      apply bQ.repr.injective
      ext r
      simpa [ψ] using hv r
  obtain ⟨⟨dW, hdW_mem⟩, hdW_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      (fun q : Fin (Module.finrank K ((ι → K) ⧸ W)) × ι ↦ ψ q.1 (Pi.single q.2 1))
  have hdW0 : algebraMap R K dW ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hdW_mem
      (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  choose cW hcW using fun (r : Fin (Module.finrank K ((ι → K) ⧸ W))) (k : ι) ↦ hdW_int (r, k)
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := R')).1 inferInstance
  have hs' (u : R') : ((s u).sum fun p a ↦ a • p) = u := by
    simpa [Finsupp.linearCombination_apply] using LinearMap.congr_fun hs u
  obtain ⟨n, b, g, hg⟩ := Submodule.mem_span_set'.1 hx𝓛
  choose l hl𝓛 hl using fun j ↦ (g j).2
  choose rL hrL using fun j k ↦ hd (l j) (hl𝓛 j) k
  have hvan (r : Fin (Module.finrank K ((ι → K) ⧸ W))) :
      ∑ k : ι, algebraMap R K' (cW r k) * x k = 0 := by
    have hlin : ∀ y ∈ baseChangeSubspace (K' := K') W,
        ∑ k : ι, algebraMap R K' (cW r k) * y k = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨w, hw, rfl⟩
        have h0 : ψ r w = 0 := (hmemW w).1 hw r
        have hw_sum : w = ∑ k : ι, w k • Pi.single k (1 : K) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hdot : ∑ k : ι, ψ r (Pi.single k 1) * w k = 0 := by
          rw [← h0]
          conv_rhs => rw [hw_sum]
          simp [map_sum, map_smul, mul_comm]
        have hdot' : ∑ k : ι, algebraMap R K (cW r k) * w k = 0 := by
          have h1 : ∑ k : ι, algebraMap R K (cW r k) * w k =
              algebraMap R K dW * ∑ k : ι, ψ r (Pi.single k 1) * w k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hck : algebraMap R K (cW r k) = algebraMap R K dW * ψ r (Pi.single k 1) := by
              simpa [Algebra.smul_def] using hcW r k
            rw [hck, mul_assoc]
          rw [h1, hdot, mul_zero]
        have hmap := congrArg (algebraMap K K') hdot'
        simpa [map_sum, map_mul, IsScalarTower.algebraMap_apply R K K'] using hmap
      · simp
      · intro u v _ _ hu hv
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
      · intro a u _ hu
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ k : ι, algebraMap R K' (cW r k) * (a * u k)
            = a * ∑ k : ι, algebraMap R K' (cW r k) * u k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm]
          _ = 0 := by rw [hu, mul_zero]
    exact hlin x hxW
  let A (r : Fin (Module.finrank K ((ι → K) ⧸ W))) : R' :=
    ∑ j : Fin n, (∑ k : ι, cW r k * rL j k) • b j
  have hA_zero (r : Fin (Module.finrank K ((ι → K) ⧸ W))) : A r = 0 := by
    apply hR'
    rw [map_zero]
    have hstep : algebraMap R' K' (A r) =
        algebraMap R K' d * ∑ k : ι, algebraMap R K' (cW r k) * x k := by
      have hx_eq (k : ι) : x k = ∑ j : Fin n, algebraMap R' K' (b j) * algebraMap K K' (l j k) := by
        have h1 := congrFun hg k
        rw [← h1, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : (g j : ι → K') k = algebraMap K K' (l j k) := (congrFun (hl j) k).symm
        rw [Pi.smul_apply, h2, Algebra.smul_def]
      calc algebraMap R' K' (A r)
          = ∑ j : Fin n, algebraMap R' K' (algebraMap R R' (∑ k : ι, cW r k * rL j k)) *
              algebraMap R' K' (b j) := by
            dsimp only [A]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, map_mul]
        _ = ∑ j : Fin n, ∑ k : ι, algebraMap R K' (cW r k) *
              (algebraMap R K' (rL j k) * algebraMap R' K' (b j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← IsScalarTower.algebraMap_apply R R' K', map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, mul_assoc]
        _ = algebraMap R K' d * ∑ k : ι, algebraMap R K' (cW r k) * x k := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hx_eq k, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hrk : algebraMap R K' (rL j k) = algebraMap R K' d * algebraMap K K' (l j k) := by
              rw [IsScalarTower.algebraMap_apply R K K', hrL j k, map_mul,
                ← IsScalarTower.algebraMap_apply R K K']
            rw [hrk]; ring
    rw [hstep, hvan r, mul_zero]
  let v : R' → ι → K := fun p ↦ ∑ j : Fin n, s (b j) p • l j
  have hv𝓛 (p : R') : v p ∈ 𝓛 := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hl𝓛 j)
  have hvW (p : R') : v p ∈ W := by
    rw [hmemW]
    intro r
    have hv_sum : v p = ∑ k : ι, v p k • Pi.single k (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hmul : algebraMap R K d * (algebraMap R K dW * ψ r (v p)) = 0 := by
      have h1 : algebraMap R K dW * ψ r (v p) = ∑ k : ι, algebraMap R K (cW r k) * v p k := by
        conv_lhs => rw [hv_sum]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hck : algebraMap R K (cW r k) = algebraMap R K dW * ψ r (Pi.single k 1) := by
          simpa [Algebra.smul_def] using hcW r k
        rw [hck, mul_assoc, mul_comm (ψ r _)]
      rw [h1, Finset.mul_sum]
      have h2 : ∑ k : ι, algebraMap R K d * (algebraMap R K (cW r k) * v p k) =
          algebraMap R K (s (A r) p) := by
        have hsA : s (A r) p = ∑ j : Fin n, (∑ k : ι, cW r k * rL j k) * s (b j) p := by
          simp only [A, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
        rw [hsA, map_sum]
        simp only [v, Finset.sum_apply, Algebra.smul_def, Finset.mul_sum, map_sum, map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.mul_apply, Pi.algebraMap_apply]
        rw [hrL j k]; ring
      rw [h2, hA_zero r, map_zero, Finsupp.zero_apply, map_zero]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hd0)).resolve_left hdW0
  let P_fin : Finset R' := Finset.univ.biUnion fun j : Fin n ↦ (s (b j)).support
  have hx_eq : x = ∑ p ∈ P_fin, p • (algebraMap K K' ∘ v p) := by
    ext k
    have h1 := congrFun hg k
    rw [← h1, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, Function.comp_apply, v, Finset.sum_apply, map_sum, Algebra.smul_def,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : (g j : ι → K') k = algebraMap K K' (l j k) := (congrFun (hl j) k).symm
    rw [hgj]
    have hsub : (s (b j)).support ⊆ P_fin :=
      Finset.subset_biUnion_of_mem (fun j : Fin n ↦ (s (b j)).support) (Finset.mem_univ j)
    have hsum_p : ∑ p ∈ P_fin, algebraMap R' K' p *
        (algebraMap K K' (algebraMap R K (s (b j) p)) * algebraMap K K' (l j k)) =
        (∑ p ∈ (s (b j)).support, algebraMap R' K' (s (b j) p • p)) * algebraMap K K' (l j k) := by
      rw [Finset.sum_mul, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R R' K',
          IsScalarTower.algebraMap_apply R K K']; ring
      · intro p _ hp
        rw [Finsupp.notMem_support_iff.1 hp, map_zero, map_zero, zero_mul, mul_zero]
    simp only [Pi.mul_apply, Pi.algebraMap_apply, map_mul]
    rw [hsum_p, ← map_sum,
      show (∑ p ∈ (s (b j)).support, s (b j) p • p) = b j from hs' (b j)]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ p (Submodule.subset_span ⟨v p, ⟨hv𝓛 p, hvW p⟩, rfl⟩)

/-- **Exact commutation of saturated subspace lattices with projective scalar extension:**
`(R' · 𝓛) ∩ (K' · W) = R' · (𝓛 ∩ W)` for ANY finitely generated `R`-lattice `𝓛 ≤ (ι → K)` and
ANY `K`-linear subspace `W ≤ (ι → K)`. -/
theorem saturatedLattice_extLattice [DecidableEq ι] [Module.Projective R R']
    [IsDomain R] [IsFractionRing R K]
    (hR' : Function.Injective (algebraMap R' K'))
    (𝓛 : Submodule R (ι → K)) (h𝓛 : 𝓛.FG) (W : Submodule K (ι → K)) :
    Submodule.span R' ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (𝓛 : Set (ι → K))) ⊓
        (baseChangeSubspace (K' := K') W).restrictScalars R' =
      Submodule.span R' ((fun c : ι → K ↦ algebraMap K K' ∘ c) ''
        ((𝓛 ⊓ W.restrictScalars R : Submodule R (ι → K)) : Set (ι → K))) := by
  apply le_antisymm
  · intro x ⟨hx𝓛, hxW⟩
    obtain ⟨d, hd0, hd⟩ := exists_denominator_of_fg 𝓛 h𝓛
    exact mem_span_of_mem_subspace_span hR' 𝓛 hd0 hd W hx𝓛 hxW
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, ⟨hv𝓛, hvW⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨v, hv𝓛, rfl⟩, Submodule.subset_span ⟨v, hvW, rfl⟩⟩

end SaturatedSubspaceBaseChange

section RingHomBaseChange

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
  {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {w : ι → Γ(A.left, V)}
  {m : ℤ → Matrix ι ι (of K)}

/-- Scalar extension of a `K`-subspace `W ≤ (ι → K)` along an arbitrary `φ : K →+* K'`. -/
def baseChangeSubspaceHom (φ : K →+* K') (W : Submodule K (ι → K)) : Submodule K' (ι → K') :=
  Submodule.span K' ((fun c : ι → K ↦ φ ∘ c) '' (W : Set (ι → K)))

private lemma isGroupBaseChange_of_base_eq {S S' : Scheme.{0}} {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂)
    {X : Over S} [AddObj X] {Y : Over S'} [AddObj Y]
    {p : (Over.map b₁).obj Y ⟶ X} (hp : IsGroupBaseChange (R := ℤ) b₁ p) :
    IsGroupBaseChange (R := ℤ) b₂
      (Over.homMk p.left (by rw [← hb]; exact p.w) : (Over.map b₂).obj Y ⟶ X) := by
  subst hb
  exact hp

/-- **Exact base-change commutation of ANY saturated `K`-subspace of `lieLattice` (`[Algebra K K']`):**
for any smooth `A / Spec (𝓞 K)` and ANY `K`-subspace `W ≤ (ι → K)` (e.g. a 1D eigenline or 2D
ramified `ρ₀`-block),
`saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspace W) = 𝓞 K' · (saturatedLattice (lieLattice A w) W)`. -/
theorem saturatedLattice_lieLattice_baseChange [Algebra K K']
    {p : (Over.map (intBase K K')).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (R := ℤ) (intBase K K') p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) V w m) (W : Submodule K (ι → K)) :
    saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspace (K' := K') W) =
      Submodule.span (𝓞 K') ((fun c : ι → K ↦ algebraMap K K' ∘ c) ''
        (saturatedLattice (lieLattice A w) W : Set (ι → K))) := by
  have : Module.Projective (𝓞 K) (𝓞 K') := projective_ringOfIntegers K K'
  rw [saturatedLattice, lieLattice_baseChange hbc hsm hw]
  exact saturatedLattice_extLattice (R := 𝓞 K) (R' := 𝓞 K') (K := K) (K' := K')
    RingOfIntegers.coe_injective (lieLattice A w) (lieLattice_fg hsm hw) W

/-- **Exact Arakelov-degree invariance of ANY saturated subspace lattice (`[Algebra K K']`).**
Applies to plain period data (`P' σ' = P (σ' ∘ ι)`); dual pairs relative to a base embedding
require an automorphism `s` of `ℂ` extending on the larger field (`IsDualPeriodPairAtInt.baseChange_ringHom`). -/
theorem deg_saturatedLattice_baseChange [Algebra K K']
    {p : (Over.map (intBase K K')).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (R := ℤ) (intBase K K') p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) V w m) (W : Submodule K (ι → K))
    (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) :
    deg (HermFam.ofPeriods (fun σ' : K' →+* ℂ ↦ P (σ'.comp (algebraMap K K'))) (fun _ ↦ hP _)
          (fun σ' ↦ κ (σ'.comp (algebraMap K K'))) (fun _ ↦ hκ _))
        (saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspace (K' := K') W)) =
      deg (HermFam.ofPeriods P hP κ hκ) (saturatedLattice (lieLattice A w) W) := by
  have hfg : (saturatedLattice (lieLattice A w) W).FG :=
    (isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (lieLattice_fg hsm hw))) _
      inf_le_left
  rw [saturatedLattice_lieLattice_baseChange hbc hsm hw W]
  exact deg_ofPeriods_extLattice (K := K) (K' := K') P hP κ hκ hfg

/-- **Base change of `lieLattice` along an arbitrary number-field ring homomorphism `φ : K →+* K'`:**
generalizes `BaseChangeLieLattice.lieLattice_baseChange` from `[Algebra K K']` to any `φ : K →+* K'`
(ring-free, `R := ℤ`). -/
theorem lieLattice_baseChange_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (R := ℤ) (intBaseHom φ) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) V w m) :
    lieLattice A' (pullChart p w) =
      Submodule.span (𝓞 K') ((fun c : ι → K ↦ φ ∘ c) '' (lieLattice A w : Set (ι → K))) := by
  let _ : Algebra K K' := φ.toAlgebra
  have hmap : ringHomInt φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseHom φ = intBase K K' := by simp only [intBaseHom, intBase, hmap]
  exact lieLattice_baseChange (isGroupBaseChange_of_base_eq hbase hbc) hsm hw

/-- **Exact base-change commutation of ANY saturated `K`-subspace of `lieLattice` along any
`φ : K →+* K'`:** for any smooth `A / Spec (𝓞 K)` and ANY `K`-subspace `W ≤ (ι → K)` (e.g. a 1D
eigenline or 2D ramified `ρ₀`-block),
`saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspaceHom φ W) =
  𝓞 K' · φ (saturatedLattice (lieLattice A w) W)`. -/
theorem saturatedLattice_lieLattice_baseChange_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (R := ℤ) (intBaseHom φ) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) V w m) (W : Submodule K (ι → K)) :
    saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspaceHom φ W) =
      Submodule.span (𝓞 K') ((fun c : ι → K ↦ φ ∘ c) ''
        (saturatedLattice (lieLattice A w) W : Set (ι → K))) := by
  let _ : Algebra K K' := φ.toAlgebra
  have hmap : ringHomInt φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseHom φ = intBase K K' := by simp only [intBaseHom, intBase, hmap]
  exact saturatedLattice_lieLattice_baseChange (isGroupBaseChange_of_base_eq hbase hbc) hsm hw W

/-- **Exact Arakelov-degree invariance of ANY saturated subspace lattice under `φ : K →+* K'`:**
with the pulled-back period metric `HermFam.ofPeriods`, the normalized Arakelov degree of
`saturatedLattice (lieLattice A w) W` is strictly unchanged by base change along any `φ : K →+* K'`.
Applies to plain period data (NOT dual-pair tables relative to a base embedding, which require
one automorphism `s` of `ℂ` on the larger field). -/
theorem deg_saturatedLattice_baseChange_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (R := ℤ) (intBaseHom φ) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) V w m) (W : Submodule K (ι → K))
    (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) :
    deg (HermFam.ofPeriods (fun σ' : K' →+* ℂ ↦ P (σ'.comp φ)) (fun _ ↦ hP _)
          (fun σ' ↦ κ (σ'.comp φ)) (fun _ ↦ hκ _))
        (saturatedLattice (lieLattice A' (pullChart p w)) (baseChangeSubspaceHom φ W)) =
      deg (HermFam.ofPeriods P hP κ hκ) (saturatedLattice (lieLattice A w) W) := by
  let _ : Algebra K K' := φ.toAlgebra
  have hmap : ringHomInt φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseHom φ = intBase K K' := by simp only [intBaseHom, intBase, hmap]
  exact deg_saturatedLattice_baseChange (isGroupBaseChange_of_base_eq hbase hbc) hsm hw W P hP κ hκ

end RingHomBaseChange

end New.Arakelov
