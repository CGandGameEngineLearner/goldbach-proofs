import Lib.Shimura.AbelianScheme.AbelianModelCoefficients

/-! # A common arithmetic spread for the two maps of a CM isogeny

The number-field source stays fixed. The second variety, the maps in both
directions, the order action and the two multiplication identities are defined
over the same finite-type algebra in the complex numbers.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace New.ModelDescent

private theorem map_coefficients {D T C O : Type} [CommRing D] [CommRing T] [CommRing C] [Ring O]
    {a : D →+* C} {b : T →+* C}
    {A : Over (Spec (.of D))} [IsAbelianScheme A] [ModuleObj O A]
    {B : Over (Spec (.of T))} [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over (Spec (.of C))} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map (specMap a)).obj X ⟶ A} {q : (Over.map (specMap b)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (f : X ⟶ Y) [IsLinear (R := O) f] :
    ∃ s : Finset C, ∀ (R : Type) [CommRing R] (i : R →+* C) (α : D →+* R) (β : T →+* R),
      Function.Injective i → i.comp α = a → i.comp β = b → (∀ x ∈ s, x ∈ i.range) →
      let H := (Over.pullback (specMap α)).obj A
      let J := (Over.pullback (specMap β)).obj B
      ∀ (u : (Over.map (specMap i)).obj X ⟶ H) (v : (Over.map (specMap i)).obj Y ⟶ J),
        IsGroupBaseChange (R := O) _ u → IsGroupBaseChange (R := O) _ v →
        u.left ≫ pullback.fst A.hom (specMap α) = p.left →
        v.left ≫ pullback.fst B.hom (specMap β) = q.left →
        ∃ g : H ⟶ J, IsLinear (R := O) g ∧ u ≫ g = (Over.map (specMap i)).map f ≫ v := by
  obtain ⟨s, hs⟩ := comparison_map A B X p.left (f.left ≫ q.left) hp.isPullback
    (by rw [Category.assoc, q.w]; exact Over.w_assoc f _)
  refine ⟨s, fun R _ i α β inj ha hb hmem u v hu hv up vp ↦ ?_⟩
  obtain ⟨g, eqn⟩ := hs R i α β inj ha hb hmem _ _ _ _ u.left (f.left ≫ v.left)
    (.of_hasPullback _ _) (.of_hasPullback _ _) up (by rw [Category.assoc, vp]) u.w
    (by rw [Category.assoc, v.w]; exact Over.w_assoc f _)
  have : IsSchemeTheoreticallyDominant (specMap i) := isSchemeTheoreticallyDominant_specMap _ inj
  have eqw : u ≫ g = (Over.map (specMap i)).map f ≫ v := Over.OverMorphism.ext eqn
  exact ⟨g, isLinear_of_fibre_map hu hv f g eqw, eqw⟩

/-- If the original pair composes to integer multiplication, its arithmetic
spread has that same equality scheme-theoretically. -/
private theorem composite_multiple {S T : Scheme.{0}} {b : T ⟶ S} [IsSchemeTheoreticallyDominant b] [QuasiCompact b]
    {O : Type} [Ring O] {A B : Over S} [IsAbelianScheme A] [ModuleObj O A] [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over T} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj X ⟶ A} {v : (Over.map b).obj Y ⟶ B}
    (hu : IsGroupBaseChange (R := O) b u) {f : X ⟶ Y} {g : Y ⟶ X} {a : A ⟶ B} {d : B ⟶ A}
    (ef : u ≫ a = (Over.map b).map f ≫ v) (eg : v ≫ d = (Over.map b).map g ≫ u)
    {m : ℕ} (eqn : f ≫ g = m • 𝟙 X) : a ≫ d = m • 𝟙 A := by
  have : IsSchemeTheoreticallyDominant u.left := .of_isPullback hu.isPullback.flip
  have eq : u ≫ a ≫ d = u ≫ (m • 𝟙 A) := by
    rw [← Category.assoc, ef, Category.assoc, eg, ← Category.assoc, ← Functor.map_comp, eqn]
    exact Over.OverMorphism.ext (hu.nsmul_id_comp m)
  exact Over.OverMorphism.ext (hom_ext_of_dominant A.hom ((a ≫ d).w.trans (m • 𝟙 A).w.symm)
    u.left (congrArg CommaMorphism.left eq))

/-- With the first group fixed over a number field, spread the target and
both linear maps of the complex isogeny to a common finite-type algebra.
The original linear complex fibre and quotient map are part of the conclusion. -/
theorem exists_isogeny_pair_spread {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T] (incl : K ≤ T)
    {O I : Type} [CommRing O] [Fintype I] (basis : Module.Basis I ℤ O)
    (B : Over (Spec (.of K))) [IsAbelianScheme B] [ModuleObj O B]
    (X : Over (Spec (.of ℂ))) [IsAbelianScheme X] [ModuleObj O X]
    (f : (Over.pullback (specMap K.val.toRingHom)).obj B ⟶ X) [IsLinear (R := O) f]
    (g : X ⟶ (Over.pullback (specMap K.val.toRingHom)).obj B) [IsLinear (R := O) g]
    {m : ℕ} (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _) :
    ∃ (R : Subalgebra T ℂ) (_ : R.FG) (A : Over (Spec (.of R))) (_ : IsAbelianScheme A) (_ : ModuleObj O A),
      let α := (algebraMap T R).comp (IntermediateField.inclusion incl).toRingHom
      let H := (Over.pullback (specMap α)).obj B
      let j := specMap R.val.toRingHom
      ∃ (a : H ⟶ A) (d : A ⟶ H), IsLinear (R := O) a ∧ IsLinear (R := O) d ∧
        a ≫ d = m • 𝟙 H ∧ d ≫ a = m • 𝟙 A ∧
        ∃ (u : (Over.map j).obj ((Over.pullback (specMap K.val.toRingHom)).obj B) ⟶ H)
          (v : (Over.map j).obj X ⟶ A), IsGroupBaseChange (R := O) j u ∧ IsGroupBaseChange (R := O) j v ∧
          u.left ≫ pullback.fst B.hom (specMap α) = pullback.fst B.hom (specMap K.val.toRingHom) ∧
          u ≫ a = (Over.map j).map f ≫ v := by
  classical
  obtain ⟨D, _, Z, _, _, p, hp⟩ := exists_order_abelian_model_coefficients basis X
  let t : (Over.map (specMap K.val.toRingHom)).obj ((Over.pullback (specMap K.val.toRingHom)).obj B) ⟶ B := (Over.mapPullbackAdj (specMap K.val.toRingHom)).counit.app B
  have ht : IsGroupBaseChange (R := O) _ t := Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap K.val.toRingHom)
  obtain ⟨s, hs⟩ := map_coefficients (A := B) (q := p) ht f
  obtain ⟨w, hw⟩ := map_coefficients (B := B) (q := t) hp g
  obtain ⟨v, hv⟩ := Algebra.FiniteType.out (R := ℤ) (A := D)
  let gen := s ∪ w ∪ v.image D.subtype
  let R := Algebra.adjoin T (gen : Set ℂ)
  have inc (z : D) : (z : ℂ) ∈ R := by
    have hz : z ∈ Algebra.adjoin ℤ (v : Set D) := hv ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem z h => exact Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
    | algebraMap z => simp
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | mul x y _ _ hx hy => exact R.mul_mem hx hy
  let β := D.subtype.codRestrict R inc
  let i := R.val.toRingHom
  let α := (algebraMap T R).comp (IntermediateField.inclusion incl).toRingHom
  have hi : i.comp α = K.val.toRingHom := rfl
  let H := (Over.pullback (specMap α)).obj B
  let A := (Over.pullback (specMap β)).obj Z
  obtain ⟨u, hu, ut⟩ := factor_linear_base_change (specMap i) (specMap α) (spMap_comp_eq hi) ht
  obtain ⟨v, hv, vp⟩ := factor_linear_base_change (specMap i) (specMap β) (spMap_comp_eq rfl) hp
  have mem {z : ℂ} (hz : z ∈ s ∪ w) : z ∈ i.range :=
    ⟨⟨z, Algebra.subset_adjoin (Finset.mem_union_left _ hz)⟩,rfl⟩
  obtain ⟨a, la, ea⟩ := hs R i α β Subtype.val_injective hi rfl
    (fun z hz ↦ mem (Finset.mem_union_left _ hz)) u v hu hv ut vp
  obtain ⟨d, ld, ed⟩ := hw R i β α Subtype.val_injective rfl hi
    (fun z hz ↦ mem (Finset.mem_union_right _ hz)) v u hv hu vp ut
  have : IsSchemeTheoreticallyDominant (specMap i) := isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  exact ⟨R, Subalgebra.fg_adjoin_finset _, A, inferInstance, inferInstance, a, d, la, ld,
    composite_multiple hu ea ed fg, composite_multiple hv ed ea gf, u, v, hu, hv, ut, ea⟩

end New.ModelDescent
