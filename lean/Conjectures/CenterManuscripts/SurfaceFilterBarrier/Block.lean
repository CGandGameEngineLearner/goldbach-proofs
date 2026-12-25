import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.States

namespace SFB
noncomputable section

open SurfaceCore Matrix Finset
variable {m n : ℕ} {A : M3}
lemma alt_low {i j : I} (hij : i ≠ j) : mlow 1 (wmat (alt i j 2) - 1) := by
  have hf (k : I) : mlow 1 (wmat (gen k) - 1) := (lead_gen k).sub_one
  have hr (k : I) : mlow 1 (wmat (gen k).reverse - 1) := by
    have h := mlow_neg (mlow_mul (mlow_zero_left (wmat (gen k).reverse)) (hf k))
    simpa [mul_sub,wmat_reverse_mul] using h
  fin_cases i <;> fin_cases j
  · contradiction
  · exact hf 2
  · exact hr 1
  · exact hr 2
  · contradiction
  · exact hf 0
  · exact hf 1
  · exact hr 0
  · contradiction

lemma mlow_pow (h : mlow 1 A) (n : ℕ) : mlow n (A^n) := by
  induction n with
  | zero => exact mlow_zero_left _
  | succ n ih => rw [pow_succ]; exact mlow_mul ih h

def DivLow (m n : ℕ) (A : M3) := ∃ V : M3, mlow m (A - n • V)
lemma DivLow.add {B : M3} (h : DivLow m n A) (h' : DivLow m n B) : DivLow m n (A+B) := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := h'
  exact ⟨U+V,by rw [smul_add,add_sub_add_comm];exact mlow_add hU hV⟩
lemma DivLow.sum {ι : Type} (s : Finset ι) (f : ι → M3) (h : ∀ i ∈ s, DivLow m n (f i)) :
    DivLow m n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨0,by simp only [smul_zero,sub_zero];exact mlow_zero _⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma bin_low (h : mlow 1 (A-1)) (m n : ℕ) : DivLow m n (m.factorial • (A^n-1)) := by
  let B := A-1
  have he : A^n-1 = ∑ j ∈ range n, (n.choose (j+1)) • B^(j+1) := by
    have h0 := (Commute.one_right B).add_pow n
    rw [show B+1=A by unfold B; abel,sum_range_succ'] at h0
    rw [h0]
    simp only [one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one,pow_zero,add_sub_cancel_right]
    apply sum_congr rfl
    intro i _
    rw [nsmul_eq_mul,Nat.cast_comm]
  rw [he,Finset.smul_sum]
  apply DivLow.sum
  intro j hj
  rw [smul_smul]
  by_cases hl : m ≤ j+1
  · exact ⟨0,by rw [smul_zero,sub_zero];exact mlow_nsmul _ (mlow_mono hl (mlow_pow h _))⟩
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (Nat.succ_pos j) (show j+1 ≤ m by omega)
  cases n with
  | zero => simp at hj
  | succ n =>
    have hc : m.factorial * (n+1).choose (j+1) = (n+1)*(n.choose j*d) := by
      rw [hd,Nat.succ_eq_add_one,← mul_assoc (n+1),Nat.add_one_mul_choose_eq];ring
    rw [hc,mul_smul]
    exact ⟨_,by rw [sub_self];exact mlow_zero _⟩

lemma alt_pow (i j : I) (n : ℕ) : wmat (alt i j (2*n)) = wmat (alt i j 2)^n := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [Nat.mul_succ,alt_add,wmat_append,ih,pow_succ]

lemma block_low (a b : Word) {i j : I} (hij : i ≠ j) (m n : ℕ) :
    DivLow m n (m.factorial • (wmat (a++alt i j (2*n)++b) - wmat (a++b))) := by
  obtain ⟨V,hV⟩ := bin_low (alt_low hij) m n
  refine ⟨wmat a * V * wmat b,?_⟩
  have hu := mlow_mul (mlow_mul (mlow_zero_left (wmat a)) hV) (mlow_zero_left (wmat b))
  simp only [zero_add,add_zero,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one] at hu
  rw [wmat_append,wmat_append,wmat_append,alt_pow,smul_sub]
  simpa only [smul_sub] using hu
end
end SFB
