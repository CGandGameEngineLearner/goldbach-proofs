import Conjectures.Liuxiv.V1DicksonIntersectionParity.Triple

namespace DickInt

open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V)

def quad : QuadraticForm K (V × V) :=
  Q.comp (LinearMap.fst K V V) - Q.comp (LinearMap.snd K V V)

lemma nd (h : ∀ x, (∀ y, Q (x + y) - Q x - Q y = 0) → x = 0) :
    (pol (quad Q)).Nondegenerate := by
  have hl : ∀ x, (∀ y, pol (quad Q) x y = 0) → x = 0 := by
    rintro ⟨x,y⟩ hx
    apply Prod.ext
    · apply h x
      intro z
      have he := hx (z,0)
      change Q (x+z) - Q (y+0) - (Q x - Q y) - (Q z - Q 0) = 0 at he
      rw [add_zero, Q.map_zero] at he
      linear_combination he
    · apply h y
      intro z
      have he := hx (0,z)
      change Q (x+0) - Q (y+z) - (Q x - Q y) - (Q 0 - Q z) = 0 at he
      rw [add_zero, Q.map_zero] at he
      linear_combination -he
  exact ⟨hl, fun x hx => hl x fun y => (QuadraticMap.polar_comm (quad Q) x y).trans (hx y)⟩

abbrev gr (g : V ≃ₗ[K] V) := g.toLinearMap.graph

lemma graphLag (g : V ≃ₗ[K] V) (hg : ∀ x, Q (g x) = Q x) :
    Lag (quad Q) (finrank K V) (gr g) := by
  constructor
  · unfold gr
    rw [LinearMap.graph_eq_range_prod]
    exact (LinearEquiv.ofInjective _ (fun _ _ h => congrArg Prod.fst h)).finrank_eq.symm
  · rintro ⟨x,y⟩ hy
    change y = g x at hy
    change Q x - Q y = 0
    rw [hy,hg,sub_self]

lemma prodLag (L : Submodule K V) (hl : ∀ x ∈ L, Q x = 0)
    (hd : 2 * finrank K L = finrank K V) :
    Lag (quad Q) (finrank K V) (L.prod L) := by
  constructor
  · let e : (L × L) ≃ₗ[K] (L.prod L) :=
      { toFun := fun x => ⟨(x.1,x.2),x.1.property,x.2.property⟩
        invFun := fun x => (⟨x.val.1,x.property.1⟩, ⟨x.val.2,x.property.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← e.finrank_eq, Module.finrank_prod, ← two_mul, hd]
  · intro x hx
    change Q x.1 - Q x.2 = 0
    rw [hl _ hx.1, hl _ hx.2, sub_zero]

lemma graphInf (g h : V ≃ₗ[K] V) :
    finrank K (gr g ⊓ gr (g*h) : Submodule K (V × V)) +
    finrank K (LinearMap.range (h.toLinearMap - LinearMap.id)) = finrank K V := by
  let f : V →ₗ[K] V × V := LinearMap.id.prod g.toLinearMap
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : gr g ⊓ gr (g*h) = (LinearMap.ker (h.toLinearMap - LinearMap.id)).map f := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy⟩
      change y = g x at hx
      change y = g (h x) at hy
      refine ⟨x,LinearMap.mem_ker.mpr ?_,?_⟩
      · exact sub_eq_zero.mpr (g.injective (hy.symm.trans hx))
      · exact Prod.ext rfl hx.symm
    · rintro ⟨z,hz,he⟩
      have he' : h z = z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
      rw [← he]
      exact ⟨rfl,show g z = g (h z) from congrArg g he'.symm⟩
  rw [he, ← (Submodule.equivMapOfInjective f hi _).finrank_eq, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

lemma graphProd (g : V ≃ₗ[K] V) (L : Submodule K V) :
    finrank K (gr g ⊓ L.prod L : Submodule K (V × V)) =
    finrank K (L ⊓ L.map g.toLinearMap : Submodule K V) := by
  let f : V →ₗ[K] V × V := g.symm.toLinearMap.prod LinearMap.id
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have he : gr g ⊓ L.prod L = (L ⊓ L.map g.toLinearMap : Submodule K V).map f := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,hz⟩
      change y = g x at hx
      refine ⟨y,⟨hz,⟨x,hy,hx.symm⟩⟩,?_⟩
      exact Prod.ext (show g.symm y = x by rw [hx, g.symm_apply_apply]) rfl
    · rintro ⟨z,⟨hz,w,hw,he⟩,hee⟩
      rw [← hee]
      refine ⟨(g.apply_symm_apply z).symm,?_,hz⟩
      change g.symm z ∈ L
      change g w = z at he
      rwa [← he,g.symm_apply_apply]
  rw [he, ← (Submodule.equivMapOfInjective f hi _).finrank_eq]

end DickInt
