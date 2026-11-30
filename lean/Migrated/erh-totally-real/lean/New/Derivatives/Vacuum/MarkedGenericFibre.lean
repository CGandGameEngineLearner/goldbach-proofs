import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-! # Reading the marked theta presentation over the valuative arc -/

noncomputable section
namespace New

open CategoryTheory AlgebraicGeometry PointFn
open scoped Topology

/-- A complex-point family into a preimmersion is holomorphic when its
composite is. Locally every regular function lifts across the surjection of
stalks, and the topology of the source is induced from the target. -/
theorem HolomorphicAt.of_preimmersion {X Y : Scheme.{0}} (f : Y ⟶ X) [IsPreimmersion f]
    {V : Type} [FinComplexSpace V] {φ : V → (Spec (CommRingCat.of ℂ) ⟶ Y)} {z : V}
    (h : HolomorphicAt (fun w ↦ φ w ≫ f) z) : HolomorphicAt φ z := by
  have near {U : Y.Opens} (hu : LandsIn (φ z) U) : ∀ᶠ w in nhds z, LandsIn (φ w) U := by
    obtain ⟨W, hw, eq⟩ := f.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
    let T : X.Opens := ⟨W, hw⟩
    have ht : f ⁻¹ᵁ T = U := SetLike.ext' eq
    have hh := (h (f := (0 : PointFn X)) (U := T) (by simp [PointFn.IsRegularOn])
      (landsIn_preimage.mp (ht ▸ hu))).1
    exact hh.mono fun w hw ↦ ht ▸ landsIn_preimage.mpr hw
  intro U g hreg hu
  refine ⟨near hu, ?_⟩
  let y := φ z (IsLocalRing.closedPoint ℂ)
  have hy : y ∈ U := landsIn_iff_mem.mp hu
  obtain ⟨s, hs⟩ := hreg.exists_ofSection
  obtain ⟨v, hv⟩ := f.stalkMap_surjective y (Y.presheaf.germ U y hy s)
  obtain ⟨T, ht, t, rfl⟩ := X.presheaf.exists_germ_eq v
  rw [f.germ_stalkMap_apply] at hv
  obtain ⟨W, hw, i₁, i₂, agree⟩ := Y.presheaf.germ_eq y ht hy (f.app T t) s hv
  have hel : LandsIn (φ z ≫ f) T := landsIn_iff_mem.mpr ht
  apply (h (PointFn.isRegularOn_ofSection t) hel).2.congr
  filter_upwards [near (landsIn_iff_mem.mpr hw : LandsIn (φ z) W)] with w hW
  have hpre := hW.mono (leOfHom i₁)
  calc
    _ = ofSection (f.app T t) _ (φ w) := by
      rw [Scheme.Hom.app_eq_appLE, ofSection_appLE _ _ _ hpre]
    _ = ofSection (Y.presheaf.map i₁.op (f.app T t)) _ (φ w) := (ofSection_map _ i₁.op hW).symm
    _ = ofSection s _ (φ w) := by rw [agree, ofSection_map _ i₂.op hW]
    _ = _ := hs _ _ (hW.mono (leOfHom i₂))

end New

namespace New.Variety

open CategoryTheory AlgebraicGeometry ValuativeArc
open scoped MonoidalCategory Topology

variable {O R V ι : Type} [CommRing O] [ValuativeArc O] [Ring R] [FinComplexSpace V]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A] [ModuleObj R A]
    {A' : Over (Spec (CommRingCat.of ℂ))} [AddObj A'] [ModuleObj R A']
    {π : (Over.map (genericPt (O := O))).obj A' ⟶ A}
    (h : IsGroupBaseChange (R := R) (genericPt (O := O)) π)

private def genericSectionEquiv : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) ≃ₗ[R] ComplexPoint A' :=
  LinearEquiv.ofBijective h.pullSection
    (h.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)

private theorem genericSectionEquiv_comp (x : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) :
    (genericSectionEquiv h x).left ≫ π.left = genericPt ≫ x.left := h.pullSection_comp x

/-- A complex uniformisation of the generic fibre supplies the integral
uniformisation on an abelian scheme over a valuative arc. Its
exponential is the unique proper extension of each complex point. -/
def uniformisationOfComplexFibre (u : Uniformisation A' V) : Uniformisation A V := by
  let j := genericSectionEquiv h
  let e := j.symm.toAddMonoidHom.comp u.expMap
  have he : atGeneric e = fun z ↦ atGeneric u.expMap z ≫ π.left := by
    funext z
    have hz := genericSectionEquiv_comp h (e z)
    change (j (j.symm (u.expMap z))).left ≫ π.left = _ at hz
    exact (j.apply_symm_apply _ ▸ hz).symm
  refine { u with
    expMap := e
    surjective := j.symm.surjective.comp u.surjective
    eq_zero_iff := ?_
    immersive := ?_
    universal := ?_ }
  · simp [e, Uniformisation.eq_zero_iff]
  · intro z
    rw [he]
    exact u.isHolomorphicImmersionAt_of_isPullback h.isPullback z
  · intro W _ γ hγ
    have hgen : IsPreimmersion (genericPt (O := O)) := by
      rw [ValuativeArc.genericPt_eq]
      exact IsPreimmersion.of_isLocalization (nonZeroDivisors O)
    have : IsPreimmersion π.left := MorphismProperty.IsStableUnderBaseChange.of_isPullback h.isPullback.flip hgen
    have hhol : HolomorphicAt (atGeneric (A := A') (j.toAddMonoidHom.comp γ)) 0 := by
      apply HolomorphicAt.of_preimmersion π.left
      convert hγ using 1
      funext w
      exact genericSectionEquiv_comp h (γ w)
    obtain ⟨F,hF⟩ := u.universal (j.toAddMonoidHom.comp γ) hhol
    exact ⟨F,fun z ↦ by simp [e,hF]⟩

/-- Proper extension of the complex exponential has exactly the original
generic point on the valuative model. -/
theorem uniformisationOfComplexFibre_generic (u : Uniformisation A' V) (z : V) :
    atGeneric (uniformisationOfComplexFibre h u).expMap z = (u.expMap z).left ≫ π.left := by
  let j := genericSectionEquiv h
  have eq := genericSectionEquiv_comp h (j.symm (u.expMap z))
  change (j (j.symm (u.expMap z))).left ≫ π.left = _ at eq
  exact (j.apply_symm_apply _ ▸ eq).symm

/-- The proper extension commutes with the action on every complex point. -/
theorem uniformisationOfComplexFibre_smul (u : Uniformisation A' V)
    (c : R → V → V) (hc : ∀ r z, u.expMap (c r z) = r • u.expMap z) (r : R) (z : V) :
    (uniformisationOfComplexFibre h u).expMap (c r z) = r • (uniformisationOfComplexFibre h u).expMap z := by
  change (genericSectionEquiv h).symm (u.expMap (c r z)) = r • (genericSectionEquiv h).symm (u.expMap z)
  rw [hc, map_smul]

/-- The same complex theta coordinates present the integral projective line,
and the complex CM action lifts equivariantly. The integral sections are
constructed later on this very presentation. -/
theorem genericThetaPresentation [Finite ι] {N : LineBundle A.left ι}
    (hN : N.IsProjEmbedding A.hom) (u : Uniformisation A' V) {B : ThetaTori.LatticeForm u.lattice}
    {χ : V → ℂ} {θ : V → ι → ℂ} (H : HasThetaCoords u.lattice (atGeneric u.expMap) (N.pull π.left) B χ θ)
    (c : R → V → V) (hc : ∀ r z, u.expMap (c r z) = r • u.expMap z) :
    let U := uniformisationOfComplexFibre h u
    HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ ∧ ∀ r z, U.expMap (c r z) = r • U.expMap z := by
  refine ⟨⟨hN.isLinearSystem, H.isAppellHumbert, H.mem_thetaSpace, ?_⟩, ?_⟩
  · intro z
    have hz := (LineBundle.IsHomogeneousCoords.pull_iff).mp (H.hasFieldCoords z)
    change N.IsHomogeneousCoords (atGeneric (uniformisationOfComplexFibre h u).expMap z) _
    rwa [uniformisationOfComplexFibre_generic h u z]
  · exact uniformisationOfComplexFibre_smul h u c hc

end New.Variety

namespace New.IsGroupBaseChange

open CategoryTheory AlgebraicGeometry Over

variable {S S₁ S₂ : Scheme} {f : S₁ ⟶ S} {g : S₂ ⟶ S₁} {R : Type} [Ring R]
    {A : Over S} {A₁ : Over S₁} {A₂ : Over S₂}
    [AddObj A] [AddObj A₁] [AddObj A₂] [ModuleObj R A] [ModuleObj R A₁] [ModuleObj R A₂]
    {π : (Over.map f).obj A₁ ⟶ A} (h₁ : IsGroupBaseChange (R := R) f π)
    {π' : (Over.map (g ≫ f)).obj A₂ ⟶ A} (h₂ : IsGroupBaseChange (R := R) (g ≫ f) π')

include h₁ in
/-- Compose two Cartesian group projections, retaining linearity on all test schemes. -/
theorem exists_composite {ρ : (Over.map g).obj A₂ ⟶ A₁} (hρ : IsGroupBaseChange (R := R) g ρ)
    {b : S₂ ⟶ S} (hb : g ≫ f = b) :
    ∃ σ : (Over.map b).obj A₂ ⟶ A,
      IsGroupBaseChange (R := R) b σ ∧ σ.left = ρ.left ≫ π.left := by
  subst b
  let σ : (Over.map (g ≫ f)).obj A₂ ⟶ A := Over.homMk (ρ.left ≫ π.left) (by simp)
  refine ⟨σ, ⟨hρ.isPullback.paste_horiz h₁.isPullback, fun {T} ↦ ?_⟩, rfl⟩
  let j : (Over.map (g ≫ f)).obj T ⟶ (Over.map f).obj ((Over.map g).obj T) :=
    Over.homMk (𝟙 T.left) (by simp)
  have comp (x : T ⟶ A₂) :
      (Over.map (g ≫ f)).map x ≫ σ = j ≫ h₁.pointEquiv (hρ.pointEquiv x) := by
    ext1
    simp [σ, j, pointEquiv_apply]
  exact ⟨fun x y ↦ by simp only [comp, map_add, comp_add],
    fun c x ↦ by simp only [comp, map_smul, ModuleObj.comp_smul]⟩

/-- The generic fibre over the coefficient integers also presents the generic
fibre of the integral reading. The group and CM action are transported on
points by the two cartesian squares. -/
def factorThrough : (Over.map g).obj A₂ ⟶ A₁ :=
  h₁.pointEquiv.symm (Over.homMk π'.left (by simp))

omit [AddObj A₂] [ModuleObj R A₂] in
theorem factorThrough_comp : (factorThrough h₁ (π' := π')).left ≫ π.left = π'.left :=
  h₁.isPullback.lift_fst _ _ _

include h₂ in
theorem factorThrough_isGroupBaseChange : IsGroupBaseChange (R := R) g (factorThrough h₁ (π' := π')) := by
  have hs : IsPullback ((factorThrough h₁ (π' := π')).left ≫ π.left) A₂.hom A.hom (g ≫ f) := by
    rw [factorThrough_comp]
    exact h₂.isPullback
  refine ⟨.of_right hs (factorThrough h₁ (π' := π')).w h₁.isPullback, fun {T} ↦ ?_⟩
  convert (h₂.pointEquiv ≪≫ₗ (h₁.pointEquiv (T := (Over.map g).obj T)).symm).isLinear
  exact h₁.pointEquiv.eq_symm_apply.mpr (by ext1; exact _ ≫= factorThrough_comp h₁ (π' := π'))

end New.IsGroupBaseChange

namespace New.IsGroupBaseChange

open CategoryTheory AlgebraicGeometry

/-- Comparing the two pullbacks over a factorization of the base morphism. -/
theorem exists_factorThrough {S S₁ S₂ : Scheme} {R : Type} [Ring R]
    {f : S₁ ⟶ S} {g : S₂ ⟶ S₁} {b : S₂ ⟶ S}
    {A : Over S} [AddObj A] [ModuleObj R A] {A₁ : Over S₁} [AddObj A₁] [ModuleObj R A₁]
    {A₂ : Over S₂} [AddObj A₂] [ModuleObj R A₂]
    {π₁ : (Over.map f).obj A₁ ⟶ A} (h₁ : IsGroupBaseChange (R := R) f π₁)
    {π₂ : (Over.map b).obj A₂ ⟶ A} (h₂ : IsGroupBaseChange (R := R) b π₂) (hb : g ≫ f = b) :
    ∃ π : (Over.map g).obj A₂ ⟶ A₁, IsGroupBaseChange (R := R) g π ∧ π.left ≫ π₁.left = π₂.left := by
  subst b
  exact ⟨factorThrough h₁, factorThrough_isGroupBaseChange h₁ h₂, factorThrough_comp h₁⟩

end New.IsGroupBaseChange

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory AlgebraicGeometry New New.Variety NumberField

variable {K R : Type} [Field K] [Ring R] (σ : K →+* ℂ) (B : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj R B.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]

/-- The projection from the fixed complex cubical model to its integral reading
respects the CM action and induces the generic-fibre pullback square. -/
theorem exists_integralReadingProjection :
    ∃ π : (Over.map (ValuativeArc.genericPt (O := embValRing (p := p)))).obj
        ((Over.pullback (complexBase σ)).obj B.group) ⟶ (Over.pullback (integralBase σ p)).obj B.group,
      IsGroupBaseChange (R := R) _ π ∧
        π.left ≫ ((Over.mapPullbackAdj (integralBase σ p)).counit B.group).left =
          ((Over.mapPullbackAdj (complexBase σ)).counit B.group).left :=
  IsGroupBaseChange.exists_factorThrough (isGroupBaseChange_counit _) (isGroupBaseChange_counit _)
    ((Spec.map_comp _ _).symm : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ)

/-- A marked complex uniformisation gives its actual integral exponential
above every finite place on the base change of the selected group. -/
theorem exists_integralReadingUniformisation {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj B.group) V)
    (c : R → V → V) (cm : ∀ a z, u.expMap (c a z) = a • u.expMap z) :
    ∃ U : Uniformisation ((Over.pullback (integralBase σ p)).obj B.group) V, U.lattice = u.lattice ∧
      (∀ z, atGeneric U.expMap z ≫ ((Over.mapPullbackAdj (integralBase σ p)).counit B.group).left =
        (markedExpMap (M := B) u z).left) ∧ ∀ a z, U.expMap (c a z) = a • U.expMap z := by
  obtain ⟨π, h, proj⟩ := exists_integralReadingProjection (R := R) σ B p
  refine ⟨uniformisationOfComplexFibre h u, rfl, ?_, uniformisationOfComplexFibre_smul h u c cm⟩
  intro z
  rw [uniformisationOfComplexFibre_generic, Category.assoc, proj]
  simp [markedExpMapOfBaseChange, complexPointEquiv, complexBaseIso, IsGroupBaseChange.pointEquiv_apply]

end ERH.VacuumDescent.CubicalFibreModel

namespace New.IsGroupBaseChange

open CategoryTheory AlgebraicGeometry

variable {S S' : Scheme} {f : S' ⟶ S} {R : Type} [Ring R] {A : Over S} [AddObj A] [ModuleObj R A]
    {A' : Over S'} [AddObj A'] [ModuleObj R A'] {π : (Over.map f).obj A' ⟶ A}
    (h : IsGroupBaseChange (R := R) f π) (l : Pic A.left) {T : Over S'}

/-- Evaluate a pulled polarization on the original scheme at the same point. -/
theorem atPoint_pull (x : T ⟶ A') :
    (l.pull π.left).atPoint (A := A') x = l.atPoint (h.pointEquiv x) := by
  exact (Pic.pull_comp _ _ l).symm

theorem pairing_pull (x y : T ⟶ A') :
    (l.pull π.left).pairing (A := A') x y = l.pairing (h.pointEquiv x) (h.pointEquiv y) := by
  simp only [Pic.pairing, h.atPoint_pull, map_add, map_zero]

include h in
/-- The cube identity on a specified Picard class holds for the same class
after base change of the group. -/
theorem cubeLaw_pull (hc : l.CubeLaw) : (l.pull π.left).CubeLaw (A := A') := by
  intro T x y z
  simpa only [h.atPoint_pull, map_add, map_zero] using hc (h.pointEquiv x) (h.pointEquiv y) (h.pointEquiv z)

include h in
/-- The global parallelogram identity holds on every base change of the CM group. -/
theorem parallelogram_pull (hl : l.ParallelogramLaw) : (l.pull π.left).ParallelogramLaw (A := A') := by
  intro T x y
  simpa only [h.atPoint_pull, map_add, map_sub, map_zero] using hl (h.pointEquiv x) (h.pointEquiv y)

end New.IsGroupBaseChange
