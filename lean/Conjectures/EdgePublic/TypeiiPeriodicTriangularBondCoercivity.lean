import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiPeriodicTriangularBondCoercivity : (by
  classical
  exact (∀ (G : Type) [AddCommGroup G] [Fintype G] (a b : G) (u v : G → ℝ),
  let d := fun (f : G → ℝ) (r i : G) => f (i + r) - f i
  let e := fun (r i : G) => (d u r i)^2 + (d v r i)^2
  let E := ∑ i : G, (e a i + e b i + e (b - a) i)
  let P := ∑ i : G, ((d u a i)^2 +
    ((d u b i + Real.sqrt 3 * d v b i) / 2)^2 +
    ((-d u (b - a) i + Real.sqrt 3 * d v (b - a) i) / 2)^2)
  E / 4 ≤ P ∧ P ≤ 3 * E / 4)) := by

  intro G _ _ a b u v d e E P
  let r := Real.sqrt 3
  have r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  let A i := (d u a i)^2
  let B i := ((d u b i + r * d v b i) / 2)^2
  let C i := ((-d u (b-a) i + r * d v (b-a) i) / 2)^2
  let D i k := u i * v (i+k) - v i * u (i+k)
  let F i := e a i + e b i + 2*e (b-a) (i+a) + e a (i+b) + e b (i+a)
  let W i := A i + B i + 2*C (i+a) + A (i+b) + B (i+a)
  let L i := D i a - D i b - D (i+b) a + D (i+a) b
  have sh (f : G → ℝ) (k : G) : (∑ i, f (i+k)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight k) f
  have hs : (∑ i,F i) = 2*E := by
    unfold F E
    simp only [sum_add_distrib,← mul_sum,sh]
    ring
  have hw : (∑ i,W i) = 2*P := by
    change _ = 2*∑ i, (A i + B i + C i)
    unfold W
    simp only [sum_add_distrib,← mul_sum,sh]
    ring
  have hl : (∑ i,L i) = 0 := by
    have a' := sh (fun i => D i a) b
    have b' := sh (fun i => D i b) a
    unfold L
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,a',b']
    ring
  have tri (x y p q : ℝ) :
      let h := x^2+y^2+p^2+q^2+(p-x)^2+(q-y)^2
      let z := 4*x^2+(p+r*q)^2+(x-p+r*(q-y))^2
      let l := 2*r*(x*q-y*p)
      h ≤ z+l ∧ z ≤ 3*h+l := by
    intro h z l
    have hi (s : ℝ) := congrArg (fun k : ℝ => k*s) r2
    dsimp only [h,z,l]
    constructor
    · linarith only [sq_nonneg (r*x+2*q-y),hi (x^2),hi (y^2),hi (q^2),hi (q*y)]
    · linarith only [sq_nonneg (r*y-2*p+x),hi (y^2),hi (q^2),hi (q*y)]
  have both (i : G) : F i ≤ 4*W i + 2*r*L i ∧ 4*W i ≤ 3*F i + 2*r*L i := by
    have h := tri (d u a i) (d v a i) (d u b i) (d v b i)
    have k := tri (d u a (i+b)) (d v a (i+b)) (d u b (i+a)) (d v b (i+a))
    have hi : i+a+(b-a) = i+b := by rw [add_assoc,add_comm a,sub_add_cancel]
    dsimp only [A,B,C,F,W,L,e,D,d] at h k ⊢
    simp only [hi,add_right_comm i b a] at k ⊢
    constructor
    · linarith only [h.1,k.1]
    · linarith only [h.2,k.2]
  have h := sum_le_sum (s:=univ) (fun i _ => (both i).1)
  have k := sum_le_sum (s:=univ) (fun i _ => (both i).2)
  simp only [sum_add_distrib,← mul_sum,hs,hw,hl] at h k
  constructor <;> linarith
