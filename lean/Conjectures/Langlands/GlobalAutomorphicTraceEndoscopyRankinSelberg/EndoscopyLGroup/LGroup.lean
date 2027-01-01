
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.Basic.Complex.Basic

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open SemidirectProduct RootPairing

variable {Γ G H J : Type} [Group Γ] [Group G] [Group H] [Group J]

/-- No finiteness condition on Γ. Topology on a Weil group is additional data. -/
abbrev LGroup (a : Γ →* MulAut G) := SemidirectProduct G Γ a

theorem extension_exact (a : Γ →* MulAut G) :
    (inl : G →* LGroup a).range = (rightHom : LGroup a →* Γ).ker :=
  range_inl_eq_ker_rightHom

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Character lattice X of the complex dual torus. -/
abbrev Points (X : Type) [AddCommGroup X] := Multiplicative X →* ℂˣ

def prechar (f : X ≃ₗ[ℤ] X) (t : Points X) : Points X :=
  t.comp f.toAddEquiv.toAddMonoidHom.toMultiplicative

def onPoints (a : Γ →* (X ≃ₗ[ℤ] X)) : Γ →* MulAut (Points X) where
  toFun g :=
    { toFun := prechar (a g⁻¹)
      invFun := prechar (a g)
      left_inv := by
        intro t
        ext x
        simp [prechar]
      right_inv := by
        intro t
        ext x
        simp [prechar]
      map_mul' := by intros; rfl }
  map_one' := by
    ext t x
    simp [prechar]
  map_mul' := by
    intros g h
    ext t x
    simp [prechar]

structure BasedAction (Γ : Type) [Group Γ] (P : RootDatum I X Y) (B : P.Base) where
  act : Γ →* P.Aut
  simple : ∀ g i, (act g).toHom.indexEquiv i ∈ B.support ↔ i ∈ B.support

variable {P : RootDatum I X Y} {B : P.Base}

def BasedAction.torus (a : BasedAction Γ P B) : Γ →* MulAut (Points X) :=
  onPoints ((RootPairing.Equiv.weightHom P).comp a.act)

/-- A realization of the based action with prescribed simple root parametrizations. -/
structure Pinned (a : BasedAction Γ P B) (G : Type) [Group G] where
  torus : Points X →* G
  faithful : Function.Injective torus
  rootMap : I → (Multiplicative ℂ →* G)
  rootInj : ∀ i ∈ B.support, Function.Injective (rootMap i)
  action : Γ →* MulAut G
  onT : ∀ g t, action g (torus t) = torus (a.torus g t)
  onRoot : ∀ g i, i ∈ B.support → ∀ z, action g (rootMap i z) =
    rootMap ((a.act g).toHom.indexEquiv i) z
  weight : ∀ i ∈ B.support, ∀ t z, torus t * rootMap i z * (torus t)⁻¹ =
    rootMap i (Multiplicative.ofAdd ((t (.ofAdd (P.root i)) : ℂ) * z.toAdd))

/-- An L-map may have a nontrivial cocycle on Γ. -/
structure LHom (a : Γ →* MulAut H) (b : Γ →* MulAut G) where
  hom : LGroup a →* LGroup b
  over : ∀ x, (hom x).right = x.right
  dual : H →* G
  fiber : ∀ h, hom (inl h) = inl (dual h)

namespace LHom
variable {a : Γ →* MulAut H} {b : Γ →* MulAut G} {c : Γ →* MulAut J}

def ident (a : Γ →* MulAut H) : LHom a a :=
  ⟨MonoidHom.id _, fun _ => rfl, MonoidHom.id _, fun _ => rfl⟩

def comp (v : LHom b c) (u : LHom a b) : LHom a c where
  hom := v.hom.comp u.hom
  over x := (v.over _).trans (u.over x)
  dual := v.dual.comp u.dual
  fiber h := by simp only [MonoidHom.comp_apply, u.fiber, v.fiber]

def equivariant (f : H →* G) (he : ∀ g h, f (a g h) = b g (f h)) : LHom a b where
  hom := SemidirectProduct.map f (MonoidHom.id _) (fun g => MonoidHom.ext (he g))
  over _ := rfl
  dual := f
  fiber _ := rfl

def split (Γ : Type) [Group Γ] (f : H →* G) :
    LHom (1 : Γ →* MulAut H) (1 : Γ →* MulAut G) :=
  equivariant f (fun _ _ => rfl)

theorem injective (u : LHom a b) (h : Function.Injective u.dual) :
    Function.Injective u.hom := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨x,g⟩ hx
  have hg := u.over ⟨x,g⟩
  rw [hx] at hg
  change 1 = g at hg
  subst g
  change u.hom (inl x) = 1 at hx
  rw [u.fiber] at hx
  have : x = 1 := h (inl_injective (φ := b) (by rw [hx, map_one, map_one]))
  subst x
  rfl

def cocycle (u : LHom a b) (g : Γ) := (u.hom (inr g)).left

theorem cocycle_mul (u : LHom a b) (g h : Γ) :
    u.cocycle (g*h) = u.cocycle g * b g (u.cocycle h) := by
  simp only [cocycle, map_mul, mul_left, u.over, right_inr]

theorem conjugacy (u : LHom a b) (h : H) (x : LGroup a) :
    u.hom (inl h * x * (inl h)⁻¹) =
      inl (u.dual h) * u.hom x * (inl (u.dual h))⁻¹ := by
  simp only [map_mul, map_inv, u.fiber]

end LHom

end LanglandsGroups.EndoscopyLGroup
