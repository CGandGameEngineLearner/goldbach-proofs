
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.EndoscopicData

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open RootPairing
variable {Γ G : Type} [Group Γ] [Group G] {I X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum I X Y} {B : P.Base}

def BasedAction.perm (a : BasedAction Γ P B) : Γ →* Equiv.Perm I :=
  (RootPairing.Equiv.indexHom P).comp a.act

theorem BasedAction.based (a : BasedAction Γ P B) (g : Γ) (i : I) (h : i ∈ B.support) :
    a.perm g i ∈ B.support ∧
    (a.act g).toHom.weightMap (P.root i) = P.root (a.perm g i) ∧
    (a.act g).toHom.coweightMap (P.coroot (a.perm g i)) = P.coroot i := by
  refine ⟨(a.simple g i).mpr h, Hom.root_weightMap_apply P P i _,?_⟩
  rw [Hom.coroot_coweightMap_apply]
  exact congrArg P.coroot ((a.act g).toHom.indexEquiv.symm_apply_apply i)

variable (R : Realization P G) (a : BasedAction Γ P B)

/-- Only individual lifts are required. Compatibility with multiplication
will follow by generation from the torus and the signed simple root groups. -/
structure Generators (R : Realization P G) (a : BasedAction Γ P B) where
  negative : I → (Multiplicative ℂ →* G)
  generates : Subgroup.closure (Set.range R.torus ∪
    {x | ∃ i ∈ B.support, x ∈ Set.range (R.root i) ∨ x ∈ Set.range (negative i)}) = ⊤
  lift : ∀ g : Γ, ∃ f : MulAut G, (∀ t, f (R.torus t) = R.torus (a.torus g t)) ∧
    ∀ i ∈ B.support, (∀ z, f (R.root i z) = R.root (a.perm g i) z) ∧
      (∀ z, f (negative i z) = negative (a.perm g i) z)

namespace Generators
variable {R a} (L : Generators R a)

theorem unique (f h : MulAut G) (t : ∀ x, f (R.torus x) = h (R.torus x))
    (r : ∀ i ∈ B.support, ∀ z, f (R.root i z) = h (R.root i z))
    (n : ∀ i ∈ B.support, ∀ z, f (L.negative i z) = h (L.negative i z)) : f = h := by
  apply MulEquiv.ext
  intro x
  have hx : x ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
  rw [← L.generates] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨z,rfl⟩ | ⟨i,hi,⟨z,rfl⟩|⟨z,rfl⟩⟩
    · exact t z
    · exact r i hi z
    · exact n i hi z
  | one => rw [map_one,map_one]
  | mul _ _ _ _ h k => rw [map_mul,map_mul,h,k]
  | inv _ _ h => rw [map_inv,map_inv,h]

def action : Γ →* MulAut G where
  toFun g := (L.lift g).choose
  map_one' := by
    apply L.unique
    · intro t
      rw [(L.lift 1).choose_spec.1, map_one]; rfl
    · intro i hi z
      rw [((L.lift 1).choose_spec.2 i hi).1, map_one]; rfl
    · intro i hi z
      rw [((L.lift 1).choose_spec.2 i hi).2, map_one]; rfl
  map_mul' g h := by
    apply L.unique
    · intro t
      rw [MulAut.mul_apply,(L.lift h).choose_spec.1,(L.lift g).choose_spec.1,
        (L.lift (g*h)).choose_spec.1,map_mul]; rfl
    · intro i hi z
      rw [MulAut.mul_apply,((L.lift h).choose_spec.2 i hi).1,
        ((L.lift g).choose_spec.2 _ (a.based h i hi).1).1,
        ((L.lift (g*h)).choose_spec.2 i hi).1,map_mul]; rfl
    · intro i hi z
      rw [MulAut.mul_apply,((L.lift h).choose_spec.2 i hi).2,
        ((L.lift g).choose_spec.2 _ (a.based h i hi).1).2,
        ((L.lift (g*h)).choose_spec.2 i hi).2,map_mul]; rfl

def pinned : Pinned a G where
  torus := R.torus
  faithful := R.torus_inj
  rootMap := R.root
  rootInj i _ := R.root_inj i
  action := L.action
  onT g := (L.lift g).choose_spec.1
  onRoot g i hi := ((L.lift g).choose_spec.2 i hi).1
  weight i _ := R.weight i

end Generators

namespace LHom
variable {H J M : Type} [Group H] [Group J] [Group M]
  {b : Γ →* MulAut H} {c : Γ →* MulAut G} {d : Γ →* MulAut J} {e : Γ →* MulAut M}

theorem id_comp (u : LHom b c) : (ident c).comp u = u := rfl
theorem comp_id (u : LHom b c) : u.comp (ident b) = u := rfl
theorem assoc (w : LHom d e) (v : LHom c d) (u : LHom b c) :
    (w.comp v).comp u = w.comp (v.comp u) := rfl

end LHom

end LanglandsGroups.EndoscopyLGroup
