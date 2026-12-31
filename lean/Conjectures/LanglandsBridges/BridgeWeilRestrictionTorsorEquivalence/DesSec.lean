import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Points
open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WRT

variable {Y : Scheme.{0}} {R : Type} [CommRing R] (g : Spec (.of R) ⟶ Y)
    (P : Ps Y) (hP : Presheaf.IsSheaf (J Y) P)
    {C D : Type} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    (i : D →ₐ[R] C) (hi : i.toRingHom.FaithfullyFlat)

include hi in
lemma fpqcSingle : Sieve.generate (Presieve.singleton (sm g i)) ∈ J Y (sp g D) := by
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom i.toRingHom)).mpr hi
  let f := Spec.map (CommRingCat.ofHom i.toRingHom)
  have hq : QuasiCompact f := by unfold f; infer_instance
  rw [J, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
  refine Scheme.fpqcTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck f.singleton_mem_fpqcPrecoverage)
  apply Sieve.generate_mono
  rintro _ _ ⟨⟩
  exact ⟨sp g C, sm g i, 𝟙 _, Presieve.singleton.mk, (Category.id_comp f).symm⟩

set_option maxHeartbeats 400000 in
include hi hP in
theorem desSec (x : P.obj (op (sp g C)))
    (hx : ∀ (E : Type) [CommRing E] [Algebra R E] (v w : C →ₐ[R] E),
      v.comp i = w.comp i → P.map (sm g v).op x = P.map (sm g w).op x) :
    Nonempty (P.obj (op (sp g D))) := by
  have h := ((isSheaf_iff_isSheaf_of_type (J Y) P).mp hP).isSheafFor _
    (fpqcSingle g i hi)
  rw [Presieve.isSheafFor_singleton] at h
  suffices hcomp : ∀ {Z : Over Y} (p q : Z ⟶ sp g C), p ≫ sm g i = q ≫ sm g i →
      P.map p.op x = P.map q.op x by
    obtain ⟨y, _, _⟩ := h x hcomp
    exact ⟨y⟩
  letI : Algebra D C := i.toRingHom.toAlgebra
  haveI : IsScalarTower R D C := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  let E := C ⊗[D] C
  let v : C →ₐ[R] E := (Algebra.TensorProduct.includeLeft (R := D) (S := D)).restrictScalars R
  let w : C →ₐ[R] E := (Algebra.TensorProduct.includeRight (R := D)).restrictScalars R
  have hvw : v.comp i = w.comp i := AlgHom.ext fun d =>
    (Algebra.TensorProduct.includeLeft (R := D) (S := D) (A := C) (B := C)).commutes d |>.trans
      (Algebra.TensorProduct.includeRight (R := D) (A := C) (B := C) |>.commutes d).symm
  have hp : IsPullback (sm g v).left (sm g w).left (sm g i).left (sm g i).left :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D C C)
  intro Z p q he
  have he' : p.left ≫ (sm g i).left = q.left ≫ (sm g i).left :=
    congrArg (fun a => a.left) he
  let l := hp.lift p.left q.left he'
  have hl : l ≫ (sm g v).left = p.left := hp.lift_fst _ _ _
  have hr : l ≫ (sm g w).left = q.left := hp.lift_snd _ _ _
  let a : Z ⟶ sp g E := Over.homMk l (by rw [← Over.w (sm g v), ← Category.assoc, hl, Over.w])
  have ha : a ≫ sm g v = p := by ext1; exact hl
  have hb : a ≫ sm g w = q := by ext1; exact hr
  rw [← ha, ← hb, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx E v w hvw]

end WRT
