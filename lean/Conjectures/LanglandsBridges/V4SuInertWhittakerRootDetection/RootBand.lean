import Mathlib
namespace SU
open Matrix
variable {E : Type} [Field E] {n : ℕ}

theorem getNext (a : Fin n → ℤ) (ha : ¬Antitone a) :
    ∃ i j : Fin n, i.val+1=j.val ∧ a i < a j := by
  cases n with
  | zero => exact (ha fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at ha
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    exact ⟨i.castSucc,i.succ,rfl,hi⟩

theorem band (i j : Fin n) (hij : i.val+1=j.val) (x y c : E)
    (A M : Matrix (Fin n) (Fin n) E)
    (hA : A = single i j x + single j.rev i.rev y) (hM : M = 1+A+c•(A*A)) :
    (∀ a b, b < a → M a b = 0) ∧ (∀ a, M a a = 1) ∧
    (∑ a : Fin n, ∑ b : Fin n, if a.val+1=b.val then M a b else 0) = x + y := by
  have hji : j.rev.val+1=i.rev.val := by simp only [Fin.val_rev]; omega
  have ht (a b : Fin n) (h : a.val+1 ≠ b.val) : A a b = 0 := by
    have h1 : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; contradiction
    have h2 : ¬(j.rev = a ∧ i.rev = b) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [hA,Matrix.add_apply,Matrix.single_apply_of_ne _ _ _ _ _ h1,Matrix.single_apply_of_ne _ _ _ _ _ h2,add_zero]
  have hs (a b : Fin n) (h : b.val ≤ a.val+1) : M a b = (1 : Matrix (Fin n) (Fin n) E) a b + A a b := by
    have hsq : (A*A) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hh : a.val+1=l.val
      · rw [ht l b (by omega),mul_zero]
      · rw [ht a l hh,zero_mul]
    rw [hM,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,hsq,smul_zero,add_zero]
  refine ⟨fun a b h => ?_,fun a => ?_,?_⟩
  · rw [hs a b (by omega),ht a b (by omega),Matrix.one_apply_ne (ne_of_gt h),add_zero]
  · rw [hs a a (by omega),ht a a (by omega),Matrix.one_apply_eq,add_zero]
  have he (a b : Fin n) : (if a.val+1=b.val then M a b else 0) = A a b := by
    split_ifs with h
    · rw [hs a b (by omega),Matrix.one_apply_ne (by omega),zero_add]
    · exact (ht a b h).symm
  simp_rw [he]
  simp [hA,Matrix.add_apply,Matrix.single_apply,ite_and,Finset.sum_add_distrib]
end SU
