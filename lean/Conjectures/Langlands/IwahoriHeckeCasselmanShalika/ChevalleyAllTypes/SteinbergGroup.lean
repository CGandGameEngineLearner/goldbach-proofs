import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace LanglandsGroups.ChevalleyAllTypes

/-- An ordered Chevalley product. The target root and the two positive
exponents are stored separately from the coefficient. -/
structure Factor (I : Type*) where
  root : I
  i : ℕ
  j : ℕ
  coeff : ℤ
  hi : 0 < i
  hj : 0 < j

structure Table (I : Type*) where
  opp : I → I
  terms : I → I → List (Factor I)

namespace Table
variable {I R G : Type*} [CommRing R] [Group G]

def rhs (X : I → R → G) (s t : R) (l : List (Factor I)) : G :=
  (l.map fun f => X f.root ((f.coeff : R) * s^f.i * t^f.j)).prod

def comm (a b : G) := a * b * a⁻¹ * b⁻¹

theorem map_rhs {H : Type*} [Group H] (f : G →* H) (X : I → R → G) (s t : R)
    (l : List (Factor I)) : f (rhs X s t l) = rhs (fun i r => f (X i r)) s t l := by
  induction l with
  | nil => simp [rhs]
  | cons a l ih => simpa [rhs] using congrArg (f (X a.root ((a.coeff : R) * s^a.i * t^a.j)) * ·) ih

variable (D : Table I)

structure Model (X : I → R → G) : Prop where
  add : ∀ a s t, X a (s+t) = X a s * X a t
  chevall : ∀ a b, a ≠ b → D.opp a ≠ b → ∀ s t,
    comm (X a s) (X b t) = rhs X s t (D.terms a b)

def gen (a : I) (s : R) := FreeGroup.of (a,s)

variable (R) in
inductive Rel : FreeGroup (I × R) → Prop where
  | add (a : I) (s t : R) : Rel (gen a (s+t) * (gen a s * gen a t)⁻¹)
  | chevall (a b : I) (h : a ≠ b) (h' : D.opp a ≠ b) (s t : R) :
    Rel (comm (gen a s) (gen b t) * (rhs gen s t (D.terms a b))⁻¹)

variable (R) in
abbrev St := PresentedGroup {r | D.Rel R r}

def x (a : I) (s : R) : D.St R := PresentedGroup.of (a,s)

theorem relations : D.Model (D.x (R := R)) where
  add a s t := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | D.Rel R r})
      (x := gen a (s+t)) (y := gen a s * gen a t) (Rel.add _ _ _)
    rw [map_mul] at h
    exact h
  chevall a b e e' s t := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | D.Rel R r})
      (x := comm (gen a s) (gen b t)) (y := rhs gen s t (D.terms a b))
      (Rel.chevall _ _ e e' _ _)
    simp only [comm, map_mul, map_inv, map_rhs] at h
    exact h

theorem x_zero (a : I) : D.x a (0:R) = 1 := by
  have h := D.relations.add a (0:R) 0
  rw [zero_add] at h
  exact (mul_left_cancel (by rw [mul_one]; exact h : D.x a (0:R) * 1 = _ * D.x a 0)).symm

theorem x_neg (a : I) (s : R) : D.x a (-s) = (D.x a s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.relations.add, neg_add_cancel, x_zero]

def rootGroup (a : I) : Multiplicative R →* D.St R where
  toFun r := D.x a r.toAdd
  map_one' := D.x_zero _
  map_mul' _ _ := D.relations.add _ _ _

variable {D}

def lift {X : I → R → G} (h : D.Model X) : D.St R →* G :=
  PresentedGroup.toGroup (f := fun p => X p.1 p.2) (by
    intro r hr
    change D.Rel R r at hr
    cases hr with
    | add a s t => simp [gen, h.add]
    | chevall a b e e' s t =>
      rw [map_mul, map_inv, map_rhs]
      apply mul_inv_eq_one.mpr
      simpa only [comm, gen, map_mul, map_inv, FreeGroup.lift_apply_of] using
        h.chevall a b e e' s t)

theorem lift_x {X : I → R → G} (h : D.Model X) (a : I) (s : R) :
    lift h (D.x a s) = X a s := PresentedGroup.toGroup.of _

theorem unique {f g : D.St R →* G} (h : ∀ a t, f (D.x a t) = g (D.x a t)) : f = g :=
  PresentedGroup.ext (fun p => h p.1 p.2)

variable (D)

def w (a : I) (u : Rˣ) : D.St R :=
  D.x a (u : R) * D.x (D.opp a) (-(↑(u⁻¹) : R)) * D.x a (u : R)

def torus (a : I) (u : Rˣ) := D.w a u * (D.w a 1)⁻¹

def symbol (a : I) (u v : Rˣ) := D.torus a u * D.torus a v * (D.torus a (u*v))⁻¹

end Table
end LanglandsGroups.ChevalleyAllTypes
