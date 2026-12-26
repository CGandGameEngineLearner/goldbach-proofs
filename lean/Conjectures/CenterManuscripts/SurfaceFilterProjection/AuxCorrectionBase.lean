import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxWindow

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {S : Type*} [CommRing S] {F : S} {m j : ℕ} {N M A B : Mat S}

def DivM (F : S) (m : ℕ) (N : Mat S) : Prop := ∀ i j, F^m ∣ N i j

lemma DivM.add (ha : DivM F m A) (hb : DivM F m B) : DivM F m (A+B) :=
  fun i k => dvd_add (ha i k) (hb i k)
lemma DivM.right (ha : DivM F m A) (B : Mat S) : DivM F m (A*B) := by
  intro i k;rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun r _ => (ha i r).mul_right _
lemma DivM.left (hb : DivM F m B) (A : Mat S) : DivM F m (A*B) := by
  intro i k;rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun r _ => (hb r k).mul_left _
lemma DivM.mul (ha : DivM F m A) (hb : DivM F j B) : DivM F (m+j) (A*B) := by
  intro i k;rw [Matrix.mul_apply,pow_add]
  exact Finset.dvd_sum fun r _ => mul_dvd_mul (ha i r) (hb r k)
lemma DivM.smul {c : S} (ha : DivM F m A) (hc : F^j ∣ c) : DivM F (j+m) (c • A) := by
  intro i k;rw [pow_add];exact mul_dvd_mul hc (ha i k)
lemma DivM.vec (ha : DivM F m A) (b : I → S) (i : I) : F^m ∣ (A *ᵥ b) i :=
  by unfold Matrix.mulVec dotProduct; exact Finset.dvd_sum fun r _ => (ha i r).mul_right (b r)

lemma DivM.product {A' B' X Y : Mat S} (ha : DivM F (j+2) (A'-A-X))
    (hb : DivM F (j+2) (B'-B-Y)) (hA : DivM F 1 (A-1)) (hB : DivM F 1 (B'-1))
    (hX : DivM F (j+1) X) (hY : DivM F (j+1) Y) :
    DivM F (j+2) (A'*B'-A*B-X-Y) := by
  have he : A'*B'-A*B-X-Y =
      (A'-A-X)*B' + A*(B'-B-Y) + X*(B'-1) + (A-1)*Y := by noncomm_ring
  rw [he]
  refine (((ha.right _).add (hb.left _)).add (hX.mul hB)).add ?_
  rw [show j+2=1+(j+1) by omega]
  exact hA.mul hY

lemma eval_dvd {x y : S} (p : S[X]) : x-y ∣ p.eval x - p.eval y := by
  have hd : X-C y ∣ p-C (p.eval y) := by rw [dvd_iff_isRoot,IsRoot.def];simp
  simpa using Polynomial.eval_dvd (x:=x) hd

variable [Algebra ℚ S]
def op (m : ℕ) (N : Mat S) (a : S) : Mat S := (windowR ℚ m 1 N 1).map (eval a)

lemma op_zero (hm : 1 ≤ m) (N : Mat S) : op m N 0 = 1 := by
  ext i k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  simp only [op,windowR,Matrix.map_apply,Matrix.of_apply,Finset.sum_range_succ',
    binom_zero,mul_one,pow_zero,one_mul,eval_add,eval_C,eval_finsetSum]
  have hz (r : ℕ) : (binom ℚ S (r+1)).eval 0 = 0 := by
    simpa using binom_eval (K:=ℚ) (R:=S) 0 (r+1)
  simp [hz]

lemma op_one (hm : 1 ≤ m) (hN : ∀ i k, F ∣ N i k) (a : S) : DivM F 1 (op m N a - 1) := by
  intro i k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_one]
  simp only [Matrix.sub_apply,op,windowR,Matrix.map_apply,Matrix.of_apply,Finset.sum_range_succ',
    binom_zero,mul_one,pow_zero,one_mul,eval_add,eval_C,eval_finsetSum,add_sub_cancel_right,eval_mul]
  refine Finset.dvd_sum (fun d _ => ?_)
  exact ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans (pow_div hN (d+1) i k)).mul_right _

lemma op_change (hm : 2 ≤ m) (hN : ∀ i k, F ∣ N i k) (a u : S) (j : ℕ) :
    DivM F (j+2) (op m N (a+F^j*u) - op m N a - (F^j*u) • N) := by
  intro i k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 2]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,op,windowR,Matrix.map_apply,Matrix.of_apply,
    Finset.sum_range_succ',binom_zero,binom_one,pow_one,mul_one,pow_zero,one_mul,zero_add,eval_add,
    eval_C,eval_X,eval_finsetSum,add_sub_add_right_eq_sub,eval_mul]
  have hsum : F^(j+2) ∣ ∑ d ∈ range n, (N^(d+2)) i k *
      ((binom ℚ S (d+2)).eval (a+F^j*u) - (binom ℚ S (d+2)).eval a) := by
    refine Finset.dvd_sum (fun d _ => ?_)
    rw [pow_add,mul_comm (F^j)]
    refine mul_dvd_mul ((pow_dvd_pow _ (Nat.le_add_left _ _)).trans (pow_div hN (d+2) i k)) ?_
    exact (show F^j ∣ a+F^j*u-a by simp).trans (eval_dvd _)
  simp only [mul_sub,Finset.sum_sub_distrib] at hsum
  convert hsum using 1;ring

end
end SFD.Alt
