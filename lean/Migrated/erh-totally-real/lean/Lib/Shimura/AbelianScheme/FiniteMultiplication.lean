import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.AbelianScheme.IsogenyFlatness

/-! # Finiteness of multiplication on an abelian scheme

On an algebraically closed fibre a surjective endomorphism is quasi-finite
at the generic point. Translation takes this property to every closed point.
Passing to geometric fibres then gives finiteness over an arbitrary base.
-/

noncomputable section

namespace New.Variety

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Set TopologicalSpace

/-- A continuous self-map of a Noetherian space cannot take a proper
closed subset of a closed set onto that set. Pulling back the smaller
set would repeat the strict inclusion indefinitely. -/
private theorem image_closed_ne_of_lt {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {f : X → X} (hf : Continuous f) (V : Closeds X) :
    ∀ W : Closeds X, W < V → f '' (W : Set X) ≠ V := by
  induction V using WellFoundedLT.induction with
  | ind V ih =>
    intro W lt eq
    let Z : Closeds X := ⟨(W : Set X) ∩ f ⁻¹' W,W.isClosed.inter (W.isClosed.preimage hf)⟩
    have im : f '' (Z : Set X) = W := by
      change f '' ((W : Set X) ∩ f ⁻¹' W) = W
      rw [image_inter_preimage,eq,inter_eq_right.mpr lt.le]
    apply ih W lt Z _ im
    refine lt_of_le_of_ne (show Z ≤ W from inter_subset_left) ?_
    intro e
    rw [e,eq] at im
    exact lt.ne (SetLike.coe_injective im.symm)

/-- The generic fibre of a surjective closed endomorphism of an
irreducible Noetherian scheme has only its generic point. -/
private theorem quasiFiniteAt_generic_endo {X : Scheme} [IrreducibleSpace X] [NoetherianSpace X]
    (f : X ⟶ X) [Surjective f] [LocallyOfFiniteType f] (closed : IsClosedMap f) :
    f.QuasiFiniteAt (genericPoint X) := by
  let η := genericPoint X
  have only (x : X) (hx : f x = η) : x = η := by
    let W : Closeds X := ⟨closure {x},isClosed_closure⟩
    have im : f '' (W : Set X) = (⊤ : Closeds X) := by
      apply eq_univ_of_univ_subset
      rw [← (genericPoint_spec X : closure {η} = univ)]
      apply (closed _ W.isClosed).closure_subset_iff.mpr
      exact singleton_subset_iff.mpr ⟨x,subset_closure (mem_singleton _),hx⟩
    have top : W = ⊤ := by
      by_contra h
      exact image_closed_ne_of_lt f.continuous ⊤ W (lt_top_iff_ne_top.mpr h) im
    exact (show IsGenericPoint x univ from congrArg SetLike.coe top).eq (genericPoint_spec X)
  obtain ⟨x,hx⟩ := f.surjective η
  obtain rfl := only x hx
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have : Subsingleton (f.fiber (f (genericPoint X))) :=
    (f.fiberHomeo _).toEquiv.subsingleton_congr.2 ⟨fun a b ↦
      Subtype.ext ((only a.val (a.property.trans hx)).trans (only b.val (b.property.trans hx)).symm)⟩
  exact isOpen_discrete _


/-- A surjective endomorphism of an abelian variety over an algebraically
closed field is finite. Its generic quasi-finite locus is invariant under
translations by geometric points. -/
theorem isFinite_surjective_abelianEndo {k : Type} [Field k] [IsAlgClosed k]
    {A : Over (Spec (CommRingCat.of k))} [IsAbelianScheme A] (f : A ⟶ A)
    [IsAdditive f] [Surjective f.left] : IsFinite f.left := by
  have : IsNoetherian A.left :=
    { LocallyOfFiniteType.isLocallyNoetherian A.hom, compactSpace_of_universallyClosed A.hom with }
  have : LocallyOfFiniteType (f.left ≫ A.hom) := by rw [f.w]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left A.hom
  have q := quasiFiniteAt_generic_endo f.left f.left.isClosedMap
  have finiteFibres : LocallyQuasiFinite f.left := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    by_contra ne
    obtain ⟨a,ha⟩ := exists_point_mem A f.left.quasiFiniteLocus.isOpen.isLocallyClosed ⟨_,q⟩
    obtain ⟨b,hb⟩ := exists_point_mem A f.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
      (Set.nonempty_compl.mpr fun eq ↦ ne (SetLike.coe_injective eq))
    let t := translation (b - a)
    let u := translation ((b - a) ≫ f)
    have comm : t.left ≫ f.left = f.left ≫ u.left := by
      simp [t,u,← Over.comp_left,comp_add,add_comp]
    have move : a ≫ t = b := by simp [t,comp_add]
    have at_a : (f.left ≫ u.left).QuasiFiniteAt (a.left (default : Spec (CommRingCat.of k))) :=
      Scheme.Hom.quasiFiniteAt_comp_iff.mpr ha
    rw [← comm,Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion,← Scheme.Hom.comp_apply,
      ← Over.comp_left,move] at at_a
    exact hb at_a
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

/-- Multiplication by a nonzero natural number on an abelian scheme is
finite over any base. On each geometric fibre it is a surjective
endomorphism of the same abelian variety. -/
theorem isFinite_nsmul_id {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A] {n : ℕ}
    (hn : n ≠ 0) : IsFinite (n • 𝟙 A).left := by
  let f := n • 𝟙 A
  have : LocallyOfFiniteType (f.left ≫ A.hom) := by rw [f.w]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left A.hom
  have q : LocallyQuasiFinite f.left := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    let k := AlgebraicClosure (A.left.residueField y)
    let ext : Spec (CommRingCat.of k) ⟶ Spec (A.left.residueField y) :=
      Spec.map (CommRingCat.ofHom (algebraMap (A.left.residueField y) k))
    let pt := ext ≫ A.left.fromSpecResidueField y
    let o : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    let b := pt ≫ A.hom
    let B := (Over.pullback b).obj A
    let proj : B.left ⟶ A.left := ((Over.mapPullbackAdj b).counit.app A).left
    let bc := isGroupBaseChange_counit (A := A) (O := ℤ) b
    have sq : IsPullback proj (n • 𝟙 B).left f.left proj :=
      IsPullback.of_bot (by
        rw [(n • 𝟙 B).w,f.w]
        exact bc.isPullback) (bc.nsmul_id_comp n).symm bc.isPullback
    let v : Spec (CommRingCat.of k) ⟶ B.left := pullback.lift pt (𝟙 _) (by simp [b])
    let z := v o
    have hz : proj z = y := by
      have hv : v ≫ proj = pt := pullback.lift_fst ..
      exact (congrArg (fun g : Spec (CommRingCat.of k) ⟶ A.left ↦ g o) hv).trans
        (A.left.fromSpecResidueField_apply y (ext o))
    have : Surjective (n • 𝟙 B).left := IsAbelianScheme.nsmul_surjective n hn
    have : IsAdditive (n • 𝟙 B) := isAdditive_of_universal (by simp [comp_nsmul,smul_add])
    have := isFinite_surjective_abelianEndo (n • 𝟙 B)
    have fin := ((n • 𝟙 B).left.finite_preimage_singleton z).image proj
    have eq := Scheme.image_preimage_eq_of_isPullback sq.flip ({z} : Set B.left)
    rw [image_singleton,hz] at eq
    exact eq ▸ fin
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

end New.Variety
