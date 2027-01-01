import Mathlib

namespace TSModel
open Polynomial

variable {R : Type} [Field R]
abbrev Z := Bool × Fin 2 × Fin 2
abbrev PM (R : Type) := Matrix (Fin 2) (Fin 2) R

def point (g : (PM R)ˣ) (z : Z) :=
  if z.1 then g.val z.2.1 z.2.2 else g.inv z.2.1 z.2.2

theorem clearDen (D : R[X]) (A : Z → R[X]) (f : MvPolynomial Z R) :
    ∃ (n : ℕ) (p : R[X]), ∀ (x : R) (y : Z → R),
      (∀ i, (A i).eval x = D.eval x * y i) →
      p.eval x = D.eval x ^ n * MvPolynomial.eval y f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,fun _ _ _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨n,p,hp⟩ := ha
    obtain ⟨m,q,hq⟩ := hb
    refine ⟨n+m,p*D^m+q*D^n,?_⟩
    intro x y hy
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,hp _ y hy,hq _ y hy,map_add,pow_add]
    ring
  | mul_X a i ha =>
    obtain ⟨n,p,hp⟩ := ha
    refine ⟨n+1,p*A i,?_⟩
    intro x y hy
    rw [eval_mul,hp _ y hy,hy,map_mul,MvPolynomial.eval_X,pow_succ]
    ring

theorem scaled (A : PM R[X]) (x : R) (g : (PM R)ˣ) (h : (evalRingHom x).mapMatrix A = g.val) :
    ∀ i : Z, (if i.1 then A.det * A i.2.1 i.2.2 else A.adjugate i.2.1 i.2.2).eval x =
      A.det.eval x * point g i := by
  have hd : A.det.eval x = g.val.det := ((evalRingHom x).map_det A).trans (congrArg Matrix.det h)
  have hi : g.val.adjugate = g.val.det • g.inv := by
    calc
      _ = g.inv * (g.val * g.val.adjugate) := by rw [← mul_assoc,g.inv_val,one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul, mul_one]
  rintro ⟨(_|_),i,j⟩
  · change (evalRingHom x).mapMatrix A.adjugate i j = A.det.eval x * g.inv i j
    rw [RingHom.map_adjugate,h,hi,hd]
    rfl
  · change (A.det * A i j).eval x = A.det.eval x * g.val i j
    rw [eval_mul,← h]
    rfl

set_option maxHeartbeats 400000 in
theorem primeGL [Infinite R] (f h : MvPolynomial Z R)
    (hv : ∀ g : (PM R)ˣ, MvPolynomial.eval (point g) (f*h) = 0) :
    (∀ g : (PM R)ˣ, MvPolynomial.eval (point g) f = 0) ∨
    (∀ g : (PM R)ˣ, MvPolynomial.eval (point g) h = 0) := by
  by_contra! hh
  obtain ⟨⟨g,hg⟩,⟨u,hu⟩⟩ := hh
  let A : PM R[X] := Matrix.of fun i j => (1-X)*C (g.val i j) + X*C (u.val i j)
  let L : Z → R[X] := fun i =>
    if i.1 then A.det * A i.2.1 i.2.2 else A.adjugate i.2.1 i.2.2
  have h0 : (evalRingHom (0:R)).mapMatrix A = g.val := by ext i j; simp [A]
  have h1 : (evalRingHom (1:R)).mapMatrix A = u.val := by ext i j; simp [A]
  have hd (x : R) (z : (PM R)ˣ) (hz : (evalRingHom x).mapMatrix A = z.val) :
      A.det.eval x ≠ 0 := by
    have he : A.det.eval x = z.val.det := ((evalRingHom x).map_det A).trans (congrArg Matrix.det hz)
    rw [he]
    exact (z.isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨n,p,hp⟩ := clearDen A.det L f
  obtain ⟨m,q,hq⟩ := clearDen A.det L h
  have hp' : p ≠ 0 := by
    intro he
    have hh := hp 0 (point g) (scaled A 0 g h0)
    rw [he, eval_zero] at hh
    exact mul_ne_zero (pow_ne_zero n (hd 0 g h0)) hg hh.symm
  have hq' : q ≠ 0 := by
    intro he
    have hh := hq 1 (point u) (scaled A 1 u h1)
    rw [he,eval_zero] at hh
    exact mul_ne_zero (pow_ne_zero m (hd 1 u h1)) hu hh.symm
  have hd' : A.det ≠ 0 := fun he => hd 0 g h0 (by rw [he,eval_zero])
  apply mul_ne_zero hd' (mul_ne_zero hp' hq')
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul,eval_zero]
  by_cases hx : A.det.eval x = 0
  · rw [hx,zero_mul]
  have hn : IsUnit ((evalRingHom x).mapMatrix A).det :=
    isUnit_iff_ne_zero.mpr (by rw [← RingHom.map_det]; exact hx)
  let z := Matrix.nonsingInvUnit _ hn
  have hsc := scaled A x z rfl
  rw [hp _ _ hsc,hq _ _ hsc]
  have hz := hv z
  rw [map_mul,mul_eq_zero] at hz
  rcases hz with hf|hh <;> simp [*]

end TSModel
