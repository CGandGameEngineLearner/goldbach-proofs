import Mathlib.AlgebraicGeometry.AffineSpace

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagGeom
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace AstraOrient
noncomputable section
variable {X W S : Scheme.{0}} {n : Type} {d : W ⟶ 𝔸(n; S)} {q : W ⟶ X}
    {f : X ⟶ S} (a : X ⟶ 𝔸(n; S))
theorem translation (z : S ⟶ 𝔸(n; S)) (zo : z ≫ 𝔸(n; S) ↘ S = 𝟙 _) (zc : ∀ i, z.appTop (coord S i) = 0)
    (h : IsPullback d q (𝔸(n; S) ↘ S) f)
    (s : X ⟶ W) (hs : s ≫ d = a) (hq : s ≫ q = 𝟙 _) :
    ∃ e : W ⟶ 𝔸(n; S), IsPullback e q (𝔸(n; S) ↘ S) f ∧
      IsPullback f s z e := by
  let u := fun i : n => a.appTop (coord S i)
  let v := fun i : n => d.appTop (coord S i)
  let e := homOfVector (q ≫ f) (fun i : n => v i - q.appTop (u i))
  let r {Z : Scheme.{0}} (x : Z ⟶ 𝔸(n; S)) (y : Z ⟶ X) :=
      homOfVector (y ≫ f) (fun i : n => x.appTop (coord S i) + y.appTop (u i))
  have hr {Z : Scheme.{0}} (x : Z ⟶ 𝔸(n; S)) (y : Z ⟶ X)
      (w : x ≫ 𝔸(n; S) ↘ S = y ≫ f) (m : Z ⟶ W) (hy : m ≫ q = y) :
      m ≫ e = x ↔ m ≫ d = r x y := by
    subst y
    have hh (i : n) : (m ≫ e).appTop (coord S i) = x.appTop (coord S i) ↔
        (m ≫ d).appTop (coord S i) = (r x (m ≫ q)).appTop (coord S i) := by
      simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,e,r,homOfVector_appTop_coord,
        map_sub,sub_eq_iff_eq_add,v]
    constructor
    · intro g
      exact AffineSpace.hom_ext (by simp only [Category.assoc,h.w,r,homOfVector_over])
        fun i => (hh i).mp (by rw [g])
    · intro g
      exact AffineSpace.hom_ext (by rw [Category.assoc,homOfVector_over,w,Category.assoc])
        fun i => (hh i).mpr (by rw [g])
  have he : IsPullback e q (𝔸(n; S) ↘ S) f := by
    have hw : e ≫ 𝔸(n; S) ↘ S = q ≫ f := homOfVector_over _ _
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun t => h.lift (r t.fst t.snd) t.snd (homOfVector_over _ _)) ?_ ?_ ?_⟩⟩
    · intro t
      exact (hr t.fst t.snd t.condition _ (h.lift_snd _ _ _)).2 (h.lift_fst _ _ _)
    · intro t; exact h.lift_snd _ _ _
    · intro t m hm hn
      exact h.hom_ext (((hr _ _ t.condition m hn).1 hm).trans (h.lift_fst _ _ _).symm)
        (hn.trans (h.lift_snd _ _ _).symm)
  refine ⟨e,he,IsPullback.of_bot ?_ ?_ he⟩
  · rw [hq,zo]
    exact IsPullback.id_vert _
  · symm
    apply (hr _ _ (by rw [Category.assoc,zo,Category.comp_id,Category.id_comp]) s hq).2
    rw [hs]
    apply AffineSpace.hom_ext
    · rw [homOfVector_over,Category.id_comp,← hs,Category.assoc,h.w,← Category.assoc,hq,Category.id_comp]
    · intro i
      simp only [r,u,homOfVector_appTop_coord,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,zc,map_zero,zero_add]; simp

end
end AstraOrient

end
end
