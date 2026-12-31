import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Glue

open CategoryTheory Limits Opposite AlgebraicGeometry
namespace WRT

variable {Y : Scheme.{0}} (P : Ps Y) (hP : Presheaf.IsSheaf (J Y) P)

include hP in
theorem sigmaSec {ι : Type} (X : ι → Scheme.{0}) (g : (∐ X) ⟶ Y)
    (h : ∀ i, Nonempty (P.obj (op (Over.mk (Sigma.ι X i ≫ g))))) :
    Nonempty (P.obj (op (Over.mk g))) := by
  classical
  let V := fun i => Over.mk (Sigma.ι X i ≫ g)
  let f : ∀ i, V i ⟶ Over.mk g := fun i => Over.homMk (Sigma.ι X i)
  have hm : Sieve.ofArrows V f ∈ J Y (Over.mk g) := by
    rw [J,GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    exact Scheme.zariskiTopology_le_fpqcTopology _ (sigmaOpenCover X).mem_grothendieckTopology
  have hs := (isSheaf_iff_isSheaf_of_type (J Y) P).mp hP
  have hf := hs.isSheafFor _ hm
  let x : ∀ i, P.obj (op (V i)) := fun i => (h i).some
  have hc : Presieve.Arrows.Compatible P f x := by
    intro i j Z a b e
    have he : a.left ≫ Sigma.ι X i = b.left ≫ Sigma.ι X j :=
      congrArg (fun v => v.left) e
    by_cases hij : i = j
    · subst j
      have hab : a = b := by
        ext
        exact (cancel_mono (Sigma.ι X i)).mp he
      rw [hab]
    · haveI : IsEmpty Z.left :=
        isEmpty_of_commSq_sigmaι_of_ne (g := X) (a := a.left) (b := b.left) ⟨he⟩ hij
      have hz : (⊥ : Sieve Z) ∈ J Y Z := by
        rw [J,GrothendieckTopology.mem_over_iff,map_bot]
        exact Scheme.bot_mem_propQCTopology Z.left
      apply (hs.isSeparated _ hz).ext
      intro W v hv
      cases hv
  exact ⟨((Presieve.isSheafFor_arrows_iff _ _).mp hf x hc).choose⟩

include hP in
set_option maxHeartbeats 400000 in
theorem affSec (h : Local (J Y) P) (R : Type) [CommRing R] (g : Spec (.of R) ⟶ Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Module.FaithfullyFlat R B),
      Nonempty (P.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ g)))) := by
  classical
  obtain ⟨S,hS,hlocal⟩ := h (Over.mk g)
  let D := Sieve.overEquiv (Over.mk g) S
  have hD : D ∈ Scheme.fpqcPrecoverage.toGrothendieck (Spec (.of R)) := hS
  obtain ⟨A,hA,hAS⟩ :=
    (Scheme.fpqcPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hD
  obtain ⟨E,hE,rfl⟩ := (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover
    (P := @Flat)).mp hA
  obtain ⟨n,f,V,hV,hh⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact E.1
    (show IsCompact (⊤ : TopologicalSpace.Opens (Spec (.of R))).carrier from isCompact_univ)
  let X : Fin n → Scheme.{0} := fun i => Spec (Γ(_, V i))
  let a : ∀ i, X i ⟶ Spec (.of R) := fun i => (hV i).fromSpec ≫ E.f (f i)
  have hU (i : Fin n) : D (a i) :=
    D.downward_closed (hAS _ _ (Presieve.ofArrows.mk (f i))) _
  haveI hfa (i : Fin n) : Flat (a i) := by
    have hflat : Flat (E.f (f i)) := E.map_prop _
    exact Flat.comp (hV i).fromSpec (E.f (f i))
  let d := Sigma.desc a
  have hP' : Nonempty (P.obj (op (Over.mk (d ≫ g)))) := by
    apply sigmaSec P hP X
    intro i
    rw [← Category.assoc,show Sigma.ι X i ≫ d = a i by simp [d]]
    exact hlocal _ _ ((Sieve.overEquiv_iff S _).mp (hU i))
  haveI : IsAffine (∐ X) := by dsimp [X]; infer_instance
  haveI : Flat d := inferInstanceAs (Flat (Sigma.desc a))
  haveI : Surjective d := by
    rw [surjective_iff]
    simp only [TopologicalSpace.Opens.coe_top, ← Set.univ_subset_iff, Set.subset_def,
      Set.mem_univ, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, forall_const] at hh
    intro x
    obtain ⟨i,y,hy,he⟩ := hh x
    obtain ⟨z,hz⟩ : y ∈ Set.range (hV i).fromSpec := by
      rw [(hV i).range_fromSpec]
      exact hy
    refine ⟨Sigma.ι X i z, ?_⟩
    rw [← Scheme.Hom.comp_apply, show Sigma.ι X i ≫ d = a i by simp [d]]
    exact (congrArg (fun w => E.f (f i) w) hz).trans he
  let w := (∐ X).isoSpec.inv
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (w ≫ d)
  have hff : φ.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff φ).mp (by rw [hφ]; constructor <;> infer_instance)
  refine ⟨_,_,φ.hom.toAlgebra,hff,?_⟩
  change Nonempty (P.obj (op (Over.mk (Spec.map φ ≫ g))))
  rw [hφ,Category.assoc]
  exact ⟨P.map (Over.homMk w : Over.mk (w ≫ d ≫ g) ⟶ Over.mk (d ≫ g)).op hP'.some⟩

end WRT
