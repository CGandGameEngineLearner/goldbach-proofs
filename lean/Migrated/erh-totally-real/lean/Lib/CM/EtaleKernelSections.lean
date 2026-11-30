import Lib.CM.EtaleIdealIsogeny
import Lib.Shimura.WeakNeron.Group.LocalPoints

/-! # Unique lifting of sections of an étale isogeny over a local ring -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety IsLocalRing
open scoped Polynomial

namespace New.CMGoodReduction

/-- A valuation ring in an algebraically closed field lifts any residue root of a monic polynomial. -/
theorem henselianLocalRing_valuationSubring {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) :
    HenselianLocalRing V := by
  constructor
  intro f hf x root _
  have splits : f.Splits := (IsAlgClosed.splits (f.map (algebraMap V K))).of_splits_map_of_injective
    Subtype.val_injective fun a ha ↦ IsIntegrallyClosed.algebraMap_eq_of_integral
      ⟨f, hf, (Polynomial.eval₂_eq_eval_map _).trans (Polynomial.isRoot_of_mem_roots ha)⟩
  have nonzero := (hf.map (residue V)).ne_zero
  have mem : residue V x ∈ (f.map (residue V)).roots := (Polynomial.mem_roots nonzero).mpr (by
    rwa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, residue_eq_zero_iff])
  rw [splits.roots_map_of_ne_zero nonzero] at mem
  obtain ⟨y, hy, eq⟩ := Multiset.mem_map.mp mem
  exact ⟨y, Polynomial.isRoot_of_mem_roots hy, (residue_eq_zero_iff _).mp (by rw [map_sub, eq, sub_self])⟩

/-- Two lifts through an unramified morphism over a local ring agree as soon as their closed fibres do. -/
theorem hom_ext_of_unramified_residue {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [FormallyUnramified f] {x y : Spec (.of R) ⟶ X}
    (comm : x ≫ f = y ≫ f) (same : specMap (residue R) ≫ x = specMap (residue R) ≫ y) : x = y := by
  let pair := pullback.lift x y comm
  let d := pullback.diagonal f
  let b := specMap (residue R)
  have diag : b ≫ pair = (b ≫ x) ≫ d := by
    apply pullback.hom_ext <;> simp [pair, d, Category.assoc, same, b]
  have : IsLocalHom (CommRingCat.ofHom (residue R)).hom := inferInstanceAs (IsLocalHom (residue R))
  have h : Set.range pair ⊆ Set.range d := WeakNeron.LocalPoints.range_subset_opens_of_isLocalRing pair
    (U := d.opensRange) (by
      rw [← Spec_closedPoint (f := CommRingCat.ofHom (residue R))]
      exact ⟨(b ≫ x) (closedPoint (ResidueField R)), (congr($diag (closedPoint (ResidueField R)))).symm⟩)
  have fac := IsOpenImmersion.lift_fac d pair h
  have hx := congrArg (· ≫ pullback.fst f f) fac
  have hy := congrArg (· ≫ pullback.snd f f) fac
  simp only [d, pair, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at hx hy
  exact hx.symm.trans hy

open scoped MonoidalCategory in
open CartesianMonoidalCategory Over New.Variety in
/-- The labelled kernel of an étale homomorphism acts simply transitively on
each nonempty fibre over a local test ring, including nonreduced test rings.
The residue point determines the label. -/
theorem existsUnique_local_deck_translation
    {κ H : Type} [Field κ] [AddCommGroup H] {A Q : Over (Spec (.of κ))}
    [AddObj A] [AddObj Q] (q : A ⟶ Q) [IsAdditive q] [Etale q.left]
    (z : H →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A)) (inj : Function.Injective z)
    (killed : ∀ h, z h ≫ q = 0)
    (points : ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
      (x : Over.mk b ⟶ A), x ≫ q = 0 → ∃ h, x = toUnit _ ≫ z h)
    {R : Type} [CommRing R] [IsLocalRing R] (x y : Spec (.of R) ⟶ A.left)
    (same : x ≫ q.left = y ≫ q.left) : ∃! h, x ≫ (translation (z h)).left = y := by
  let red := specMap (residue R)
  let b := red ≫ x ≫ A.hom
  let X : Over.mk b ⟶ A := Over.homMk (red ≫ x) (Category.assoc ..)
  let Y : Over.mk b ⟶ A := Over.homMk (red ≫ y) (by
    dsimp [b]
    rw [Category.assoc, ← q.w, ← Category.assoc y, ← same, Category.assoc x])
  have equal : X ≫ q = Y ≫ q := Over.OverMorphism.ext (by
    change (red ≫ x) ≫ q.left = (red ≫ y) ≫ q.left
    rw [Category.assoc, same, Category.assoc])
  obtain ⟨a, ha⟩ := points _ b (Y - X) (by rw [AddGrpObj.sub_comp, equal, sub_self])
  have residual : X ≫ translation (z a) = Y := by simp [translation, comp_add, ← ha]
  have acts (h : H) : translation (z h) ≫ q = q := by
    simp [translation, add_comp, Category.assoc, killed]
  refine ⟨a, hom_ext_of_unramified_residue q.left ?_ ?_, fun h he ↦ ?_⟩
  · rw [Category.assoc, ← Over.comp_left, acts, same]
  · exact (Category.assoc ..).symm.trans (congrArg CommaMorphism.left residual)
  · have other : X ≫ translation (z h) = Y := Over.OverMorphism.ext (by
      change (red ≫ x) ≫ (translation (z h)).left = red ≫ y
      rw [Category.assoc, he])
    have sameShift : toUnit (Over.mk b) ≫ z h = toUnit (Over.mk b) ≫ z a := by
      simpa [translation, comp_add] using other.trans residual.symm
    have : Epi (toUnit (Over.mk b)).left := inferInstanceAs (Epi b)
    have : Epi (toUnit (Over.mk b)) := Over.epi_of_epi_left _
    exact inj ((cancel_epi _).1 sameShift)

/-- The residue lifting map on the fibre of an étale morphism is bijective over a Henselian local ring. -/
theorem existsUnique_lift_of_etale {R : Type} [CommRing R] [HenselianLocalRing R] {X Y : Scheme}
    (f : X ⟶ Y) [Etale f] (s : Spec (.of R) ⟶ Y) (x₀ : Spec (.of (ResidueField R)) ⟶ X)
    (comm : x₀ ≫ f = specMap (residue R) ≫ s) :
    ∃! x : Spec (.of R) ⟶ X, specMap (residue R) ≫ x = x₀ ∧ x ≫ f = s := by
  obtain ⟨x, hx⟩ := WeakNeron.LocalPoints.reducePoint_residue_surjective f R s ⟨x₀,comm⟩
  have red := congrArg Subtype.val hx
  exact ⟨x.val, ⟨red, x.property⟩, fun y hy ↦ hom_ext_of_unramified_residue f
    (hy.2.trans x.property.symm) (hy.1.trans red.symm)⟩

open CartesianMonoidalCategory AddMonObj
open scoped MonoidalCategory

/-- On an étale integral ideal quotient the actual reduction map induces unique
lifts of the entire residue-field ideal torsion, preserving its order action. -/
theorem existsUnique_idealTorsionSection {R O : Type} [CommRing R] [HenselianLocalRing R] [CommRing O]
    {A Q : Over (Spec (.of R))} [AddObj A] [AddObj Q] [ModuleObj O A]
    {A₀ : Over (Spec (.of (ResidueField R)))} [AddObj A₀] [ModuleObj O A₀]
    {π : (Over.map (specMap (residue R))).obj A₀ ⟶ A}
    (H : IsGroupBaseChange (R := O) (specMap (residue R)) π)
    {I : Ideal O} (q : A ⟶ Q) [Etale q.left]
    (ker : ∀ {T : Over (Spec (.of R))} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (y : 𝟙_ (Over (Spec (.of (ResidueField R)))) ⟶ A₀) (hy : y ∈ Submodule.torsionBySet O _ I) :
    ∃! x : Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) I, H.pullSection x.val = y := by
  let z := H.pointEquiv y
  have mem : z ∈ Submodule.torsionBySet O _ I := (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
    rw [show a.val • z = H.pointEquiv (a.val • y) from (map_smul H.pointEquiv _ _).symm,
      (Submodule.mem_torsionBySet_iff _ _).mp hy a, map_zero]
  have eqn : z.left ≫ q.left = specMap (residue R) ≫ ζ[Q].left := by
    simpa [Hom.zero_def] using congrArg CommaMorphism.left ((ker z).mpr mem)
  obtain ⟨l, ⟨red, kill⟩, unique⟩ := existsUnique_lift_of_etale q.left ζ[Q].left z.left eqn
  let u : 𝟙_ (Over (Spec (.of R))) ⟶ A := Over.homMk l (by
    simpa only [Category.assoc, Over.w] using congrArg (· ≫ Q.hom) kill)
  have killed : u ≫ q = 0 := Over.OverMorphism.ext (by simpa [u, Hom.zero_def] using kill)
  refine ⟨⟨u, (ker u).mp killed⟩, H.pointEquiv.injective (Over.OverMorphism.ext ?_), ?_⟩
  · change (H.pullSection u).left ≫ π.left = z.left
    rw [H.pullSection_comp]
    exact red
  · intro x hx
    have rx : specMap (residue R) ≫ x.val.left = z.left := by rw [← H.pullSection_comp, hx]; rfl
    have qx : x.val.left ≫ q.left = ζ[Q].left := by
      simpa [Hom.zero_def] using congrArg CommaMorphism.left ((ker x.val).mpr x.property)
    exact Subtype.ext (Over.OverMorphism.ext (unique x.val.left ⟨rx,qx⟩))

/-- Reduction on a finite étale ideal kernel identifies the integral and residue
sections as modules over the order. The isomorphism is the actual restriction map. -/
theorem exists_idealTorsionReductionEquiv {R O : Type} [CommRing R] [HenselianLocalRing R] [CommRing O]
    {A Q : Over (Spec (.of R))} [AddObj A] [AddObj Q] [ModuleObj O A]
    {A₀ : Over (Spec (.of (ResidueField R)))} [AddObj A₀] [ModuleObj O A₀]
    {π : (Over.map (specMap (residue R))).obj A₀ ⟶ A}
    (H : IsGroupBaseChange (R := O) (specMap (residue R)) π)
    {I : Ideal O} (q : A ⟶ Q) [Etale q.left]
    (ker : ∀ {T : Over (Spec (.of R))} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O _ I) :
    let U := Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) I
    let V := Submodule.torsionBySet O (𝟙_ (Over (Spec (.of (ResidueField R)))) ⟶ A₀) I
    ∃ e : U ≃ₗ[O] V, ∀ x : U, (e x).val = H.pullSection x.val := by
  let U := Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) I
  let V := Submodule.torsionBySet O (𝟙_ (Over (Spec (.of (ResidueField R)))) ⟶ A₀) I
  let f : U →ₗ[O] V := (H.pullSection.comp U.subtype).codRestrict V fun x ↦
    (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
      change a.val • H.pullSection x.val = 0
      rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property a, map_zero]
  have lift (y : V) := existsUnique_idealTorsionSection H q ker y.val y.property
  have bij : Function.Bijective f := by
    refine ⟨fun x y h ↦ (lift (f y)).unique (congrArg Subtype.val h) rfl, fun y ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := lift y
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective f bij, fun _ ↦ rfl⟩

end New.CMGoodReduction
