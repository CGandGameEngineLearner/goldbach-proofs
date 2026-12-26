import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.EtaleLimitDescent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpecStalkLimitAffineNeighbourhoods
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeProOpen
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraClean
noncomputable section

variable {X Y S : Scheme.{0}}
set_option maxHeartbeats 700000 in
def ProOpen (p : Y ⟶ X) : Prop :=
  ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I)
      (D : I ⥤ Scheme.{0}) (π : D ⟶ (Functor.const I).obj X) (c : Cone D) (e : Y ≅ c.pt),
    Nonempty (IsLimit c) ∧ (∀ i, e.hom ≫ c.π.app i ≫ π.app i = p) ∧
    (∀ i, IsOpenImmersion (π.app i)) ∧ (∀ i, QuasiCompact (π.app i)) ∧
    (∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f))
set_option maxHeartbeats 700000 in
theorem stalkOpen [QuasiSeparatedSpace S] (x : S) :
    ProOpen (S.fromSpecStalk x) := by
  obtain ⟨_, hn, hd, _, _, hk, ha, _, _, hl⟩ :=
    Scheme.fromSpecStalk_limit_affine_neighbourhoods S x
  let N := {W : S.Opens // IsAffineOpen W ∧ x ∈ W}
  have : Nonempty N := hn
  have : IsDirected N (· ≥ ·) := by
    constructor
    intro i j
    obtain ⟨k,hk⟩ := hd i j
    exact ⟨k,show k.1 ≤ i.1 from le_trans hk inf_le_left,show k.1 ≤ j.1 from le_trans hk inf_le_right⟩
  have : IsCofiltered N := isCofiltered_of_directed_ge_nonempty N
  let D : N ⥤ Scheme.{0} := {
    obj i := i.1.toScheme
    map f := S.homOfLE f.le
    map_id i := S.homOfLE_rfl i.1
    map_comp f g := (S.homOfLE_homOfLE f.le g.le).symm }
  let π : D ⟶ (Functor.const N).obj S := {
    app i := i.1.ι
    naturality i j f := by simp [D] }
  let c : Cone D := { pt := Spec (S.presheaf.stalk x)
                      π := {app := fun i => i.1.fromSpecStalkOfMem x i.2.2
                            naturality := by
                              intro i j f
                              apply (cancel_mono j.1.ι).mp
                              simp [D]} }
  refine ⟨N, inferInstance, inferInstance,D,π,c,Iso.refl _,⟨IsLimit.ofExistsUnique ?_⟩,?_,?_,?_,?_⟩
  · intro s
    exact hl s.pt (fun i => s.π.app i) (fun W V hVW => s.w (homOfLE hVW : (V:N) ⟶ W))
  · intro i
    simp [c,π]
  · intro i
    exact inferInstanceAs (IsOpenImmersion i.1.ι)
  · intro i
    have : CompactSpace i.1.toScheme := (hk i).1
    exact quasiCompact_of_compactSpace i.1.ι
  · intro i j f
    exact (ha j i f.le).2
set_option maxHeartbeats 700000 in
theorem pullOpen {p : X ⟶ S} (h : ProOpen p)
    {T : Scheme.{0}} {a : T ⟶ S} {b : Y ⟶ T} {d : Y ⟶ X} (sq : IsPullback b d a p) :
    ProOpen b := by
  obtain ⟨I,cat,hc,D,π,c,e,⟨hl⟩,hp,ho,hq,hf⟩ := h
  let z := c.extend e.hom
  let Z := baseChangeOverDiagram D π a
  let K := baseChangeOverCone D π z p (fun i => (by simpa [z] using (hp i).symm)) a
  have hZ : IsLimit K :=
    isLimitBaseChangeOverCone D π z p _ a (hl.ofIsoLimit (Cone.extendIso c e.symm))
  let P : Z ⟶ (Functor.const I).obj T := {
    app i := pullback.fst a (π.app i)
    naturality i j f := by
      simp [Z,pullback.map]
      have hπ : D.map f ≫ π.app j = π.app i := by simpa using π.naturality f
      have hw : pullback.fst a (π.app i) ≫ a =
          (pullback.snd a (π.app i) ≫ D.map f) ≫ π.app j :=
        (pullback.condition (f := a) (g := π.app i)).trans
          ((congrArg (fun q => pullback.snd a (π.app i) ≫ q) hπ.symm).trans
            (Category.assoc _ _ _).symm)
      exact (pullback.lift_fst (pullback.fst a (π.app i))
        (pullback.snd a (π.app i) ≫ D.map f) hw).trans (Category.comp_id _).symm }
  refine ⟨I,cat,hc,Z,P,K,sq.isoPullback,⟨hZ⟩,?_,?_,?_,?_⟩
  · intro i
    simp [K,P,pullback.map]
    have hzπ : z.π.app i ≫ π.app i = p := by simpa [z] using hp i
    have hw : pullback.fst a p ≫ a = (pullback.snd a p ≫ z.π.app i) ≫ π.app i :=
      (pullback.condition (f := a) (g := p)).trans
        ((congrArg (fun q => pullback.snd a p ≫ q) hzπ.symm).trans
          (Category.assoc _ _ _).symm)
    exact (congrArg (fun q : pullback a p ⟶ T => sq.isoPullback.hom ≫ q)
      (pullback.lift_fst (pullback.fst a p) (pullback.snd a p ≫ z.π.app i) hw)).trans
      sq.isoPullback_hom_fst
  · intro i
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback a (π.app i)).flip (ho i)
  · intro i
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback a (π.app i)).flip (hq i)
  · intro i j f
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (isPullback_baseChangeOverDiagram_map D π a f).flip (hf f)


end
end AstraClean


end
end
