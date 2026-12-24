import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloBase

namespace M25.Cyclo
noncomputable section

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Quad.val (q : Quad) : O := lin q.a q.b q.c q.d

def rot (q : Quad) : Quad := ⟨-q.d,q.a-q.d,q.b-q.d,q.c-q.d⟩
def more (q : Quad) : Quad :=
  ⟨q.a-q.d, q.b+q.a-q.d, q.c+q.b-q.d, q.c⟩
def less (q : Quad) : Quad :=
  ⟨q.a+q.d, q.b-q.a+q.d, q.c-q.b+q.d, 2*q.d-q.c⟩

theorem rot_val (q : Quad) : (rot q).val = ξ*q.val := by
  simp only [rot, Quad.val, lin]
  push_cast
  linear_combination -(q.d : O)*geom
theorem more_val (q : Quad) : (more q).val = (1+ξ)*q.val := by
  simp only [more, Quad.val, lin]
  push_cast
  linear_combination -(q.d : O)*geom
theorem less_val (q : Quad) : (less q).val = (1-ξ)*q.val := by
  simp only [less, Quad.val, lin]
  push_cast
  linear_combination (q.d : O)*geom

def rep (e j k : ℕ) : Quad :=
  (less^[e]) ((rot^[j]) ((more^[k]) ⟨1,0,0,0⟩))

private theorem iter_val (f : Quad → Quad) (r : O) (hf : ∀ q, (f q).val = r*q.val)
    (n : ℕ) (q : Quad) : ((f^[n]) q).val = r^n*q.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ',mul_assoc]

theorem rep_val (e j k : ℕ) : (rep e j k).val = (1-ξ)^e * ξ^j * (1+ξ)^k := by
  unfold rep
  rw [iter_val _ _ less_val, iter_val _ _ rot_val, iter_val _ _ more_val]
  simp [Quad.val, lin, mul_assoc]

def good (e j k : ℕ) : Prop :=
    (e = 0 ∧ j = 0 ∧ k = 0) ∨ (e = 0 ∧ j = 1 ∧ k = 0) ∨
    (e = 0 ∧ j = 0 ∧ k = 1) ∨ (e = 1 ∧ j = 0 ∧ k = 0)

instance (e j k : ℕ) : Decidable (good e j k) := by unfold good; infer_instance

set_option maxHeartbeats 1600000 in
theorem rep_test : ∀ (e : Fin 2) (j k : Fin 5),
    (5 ∣ (rep e j k).c ∧ 5 ∣ (rep e j k).d) → good e j k := by decide +kernel

private theorem add_fifth (a b : O) : (5:O) ∣ (a+b)^5 - (a^5+b^5) := by
  exact ⟨a^4*b + 2*a^3*b^2 + 2*a^2*b^3 + a*b^4, by ring⟩

private theorem has_residue_add {a b : O} {r s : ℤ}
    (ha : (5:O) ∣ a^5 - r) (hb : (5:O) ∣ b^5 - s) :
    (5:O) ∣ (a+b)^5 - ((r+s:ℤ):O) := by
  rw [Int.cast_add, show (a+b)^5-((r:O)+s) =
    ((a+b)^5-(a^5+b^5))+(a^5-r)+(b^5-s) by ring]
  exact dvd_add (dvd_add (add_fifth _ _) ha) hb

private theorem res_term (k : ℕ) (a : ℤ) : (5:O) ∣ ((a:O)*ξ^k)^5 - ((a^5:ℤ):O) := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, fifth, one_pow, mul_one, Int.cast_pow, sub_self]
  exact dvd_zero _

theorem fifth_res (w : O) : ∃ r : ℤ, (5:O) ∣ w^5 - r := by
  obtain ⟨a,b,c,d,rfl⟩ := gen w
  refine ⟨a^5+b^5+c^5+d^5,?_⟩
  simpa only [lin, pow_zero, pow_one, mul_one] using
    has_residue_add (has_residue_add (has_residue_add (res_term 0 a)
      (res_term 1 b)) (res_term 2 c)) (res_term 3 d)

theorem rep_dvd {x y : ℤ} {w : O} {e : Fin 2} {j k : Fin 5}
    (h : (x : O) + ξ*y = (1-ξ)^e.val * ξ^j.val * (1+ξ)^k.val * w^5) :
    ∃ r : ℤ, let q := rep e j k;
              (5 ∣ x - r*q.a) ∧ (5 ∣ y - r*q.b) ∧ (5 ∣ r*q.c) ∧ (5 ∣ r*q.d) := by
  obtain ⟨r,hr⟩ := fifth_res w
  let q := rep e j k
  have hdiv : (5:O) ∣ lin (x-r*q.a) (y-r*q.b) (-(r*q.c)) (-(r*q.d)) := by
    have hv : (x:O)+ξ*y = q.val*w^5 := by rw [h];unfold q;rw [rep_val]
    have he : lin (x-r*q.a) (y-r*q.b) (-(r*q.c)) (-(r*q.d)) =
        q.val * (w^5-r) := by
      unfold Quad.val lin at *
      push_cast
      linear_combination hv
    rw [he]
    exact dvd_mul_of_dvd_right hr _
  obtain ⟨ha,hb,hc,hd⟩ := lin_dvd hdiv
  exact ⟨r,ha,hb,dvd_neg.mp hc,dvd_neg.mp hd⟩

end
end M25.Cyclo
