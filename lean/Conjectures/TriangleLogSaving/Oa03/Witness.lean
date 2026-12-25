import Conjectures.TriangleLogSaving.Oa03.Core

open Finset WOa01
namespace WOa03

def wL : List ℤ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 6, 14, 14, 10, 10, 50, 10, 10, 10, 12, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 10, 11, 11, 10, 9, 9, 13, 10, 9, 10, 11, 12, 9, 51, 9, 11, 8, 1633, 9, 11, 11, 10, 10, 11, 10, 9, 9, 11, 9, 13, 11, 7, 13, 7, 9, 11, 11, 9, 11, 9, 9, 5, 11, 11, 11, 11, 13, 15, 6, 11, 11, 11, 7, 9, 20, 13, 7, 11, 3, 15, 11, 10, 7, 9, 5, 8, 13, 9, 21, 13, 11, 8, 9, 9, 13, 9, 13, 13, 13, 11, 9, 11, 9, 9, 10, 9, 9, 6, 23, 5, 11, 13, 15, 7, 11, 9]
def vL : List ℤ := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 14, 6, 6, 10, 10, 50, 10, 10, 10, 8, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 10, 9, 9, 10, 11, 11, 7, 10, 11, 10, 9, 8, 11, 49, 11, 9, 12, 1627, 11, 9, 9, 10, 10, 9, 10, 11, 11, 9, 11, 7, 9, 13, 7, 13, 11, 9, 29, 11, 9, 11, 11, 15, 9, 9, 9, 9, 7, 5, 14, 9, 9, 9, 13, 11, 20, 7, 13, 9, 17, 5, 9, 10, 13, 11, 15, 12, 7, 11, 19, 7, 9, 12, 11, 11, 7, 11, 7, 7, 7, 9, 11, 9, 11, 11, 10, 11, 11, 14, 17, 15, 9, 7, 5, 13, 9, 11]

def out (u : List ℤ) (i : ℕ) := u.sum - 2 * ∑ x ∈ tab y0 i, vecGet u x

def liftV (u : List ℤ) : W := fun x => (vecGet u x : ℝ)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma wit : (∑ x ∈ D, vecGet wL x) = wL.sum ∧ (∑ x ∈ D, vecGet vL x) = vL.sum ∧
    (∀ x ∈ D, 0 < vecGet wL x ∧ 0 < vecGet vL x) ∧ (∃ x ∈ D, vecGet wL x ≠ vecGet vL x) ∧
    (∀ i ∈ I, tab y0 i ⊆ D ∧ (out wL i)^2 = (out vL i)^2) := by decide +kernel

lemma lin_out (u : List ℤ) (h : (∑ x ∈ D, vecGet u x) = u.sum) (i : ℕ) (hi : i ∈ I) :
    lin (tab y0 i) (liftV u) = (out u i : ℝ) := by
  have hf : D.filter (fun x => x ∈ tab y0 i) = tab y0 i := by
    ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨(wit.2.2.2.2 i hi).1 hx,hx⟩⟩
  have h1 : (∑ x ∈ D, atU (tab y0 i) x * vecGet u x) = out u i := by
    unfold out; rw [← h]
    conv_rhs => rhs; rhs; rw [← hf, sum_filter]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_; unfold atU; split <;> ring
  rw [lin_eval, ← h1, Int.cast_sum]; simp only [liftV, Int.cast_mul]

lemma exists_witness : ∃ w v, collide y0 w v := by
  obtain ⟨hw,hv,hp,⟨x,hx,he⟩,hs⟩ := wit
  refine ⟨liftV wL,liftV vL,fun y hy => ?_,fun y hy => ?_,fun h => ?_,fun i hi => ?_⟩
  · unfold liftV; exact_mod_cast (hp y hy).1
  · unfold liftV; exact_mod_cast (hp y hy).2
  · have hh := h x hx; unfold liftV at hh; exact he (by exact_mod_cast hh)
  · rw [lin_out wL hw i hi,lin_out vL hv i hi]; exact_mod_cast (hs i hi).2

end WOa03
