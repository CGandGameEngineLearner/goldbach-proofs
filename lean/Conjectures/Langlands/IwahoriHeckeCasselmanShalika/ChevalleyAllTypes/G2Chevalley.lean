import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.SteinbergGroup
import Mathlib.Tactic.Ring

namespace LanglandsGroups.ChevalleyAllTypes.G2

/-- a short, b long, c=a+b, d=2a+b, e=3a+b, f=3a+2b. -/
inductive PosRoot where
  | a | b | c | d | e | f

open PosRoot
abbrev V (R : Type*) := R × R × R × R × R × R × R

variable {R : Type*} [CommRing R]

/-- Integral divided powers in the seven-weight representation. -/
def act (p : PosRoot) (t : R) (v : V R) : V R :=
  let (i,j,k,l,m,n,o) := v
  match p with
  | a => (i+t*j, j, k+2*t*l+t^2*m, l+t*m, m, n+t*o, o)
  | b => (i, j+t*k, k, l, m+t*n, n, o)
  | c => (i-t*k, j+2*t*l-t^2*n, k, l-t*n, m+t*o, n, o)
  | d => (i-2*t*l+t^2*o, j+t*m, k+t*n, l-t*o, m, n, o)
  | e => (i+t*m, j, k-t*o, l, m, n, o)
  | f => (i-t*n, j-t*o, k, l, m, n, o)

theorem add (p : PosRoot) (s t : R) (v : V R) :
    act p s (act p t v) = act p (s+t) v := by
  rcases v with ⟨i,j,k,l,m,n,o⟩
  cases p <;> simp [act] <;> (repeat' apply And.intro) <;> ring

theorem zero (p : PosRoot) (v : V R) : act p 0 v = v := by
  cases p <;> simp [act]

def X (p : PosRoot) (t : R) : Equiv.Perm (V R) where
  toFun := act p t
  invFun := act p (-t)
  left_inv v := by rw [add,neg_add_cancel,zero]
  right_inv v := by rw [add,add_neg_cancel,zero]

theorem root_add (p : PosRoot) (s t : R) : X p (s+t) = X p s * X p t :=
  Equiv.ext fun v => (add p s t v).symm

theorem root_zero (p : PosRoot) : X p (0:R) = 1 := Equiv.ext (zero p)

/-- Allcock (5.6), in the order d,c,e,f. In this order every coefficient
is a unit already over the integers. -/
theorem simple (t u : R) : Table.comm (X a t) (X b u) =
    X d (t^2*u) * X c (-(t*u)) * X e (t^3*u) * X f (-(t^3*u^2)) := by
  apply Equiv.ext
  rintro ⟨i,j,k,l,m,n,o⟩
  simp [Table.comm,X,Equiv.Perm.mul_apply, act]
  (repeat' apply And.intro) <;> ring

theorem short_short (t u : R) : Table.comm (X a t) (X c u) =
    X d (-2*t*u) * X e (-3*t^2*u) * X f (-3*t*u^2) := by
  apply Equiv.ext
  rintro ⟨i,j,k,l,m,n,o⟩
  simp [Table.comm,X,Equiv.Perm.mul_apply,act]
  (repeat' apply And.intro) <;> ring

theorem pair_ad (t u : R) : Table.comm (X a t) (X d u) = X e (3*t*u) := by
  apply Equiv.ext
  rintro ⟨i,j,k,l,m,n,o⟩
  simp [Table.comm,X,Equiv.Perm.mul_apply,act]
  (repeat' apply And.intro) <;> ring

theorem pair_cd (t u : R) : Table.comm (X c t) (X d u) = X f (3*t*u) := by
  apply Equiv.ext
  rintro ⟨i,j,k,l,m,n,o⟩
  simp [Table.comm,X,Equiv.Perm.mul_apply,act]
  (repeat' apply And.intro) <;> ring

theorem pair_be (t u : R) : Table.comm (X b t) (X e u) = X f (t*u) := by
  apply Equiv.ext
  rintro ⟨i,j,k,l,m,n,o⟩
  simp [Table.comm,X,Equiv.Perm.mul_apply,act]
  (repeat' apply And.intro) <;> ring

end LanglandsGroups.ChevalleyAllTypes.G2
