import Mathlib
namespace CH
variable {k : Type} [Field k] {n d : ℕ}

theorem path (F : Fin d → Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) :
    ((List.ofFn F).prod * B) i j =
      ∑ v : Fin d → Fin n, (∏ t : Fin d, F t ((Fin.cons i v : Fin (d+1) → Fin n) t.castSucc) (v t)) *
        B ((Fin.cons i v : Fin (d+1) → Fin n) (Fin.last d)) j := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.prod_cons,mul_assoc,Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,
      ← Fin.succ_castSucc,← Fin.succ_last,mul_assoc]

theorem cycle (F : Fin (d+1) → Matrix (Fin n) (Fin n) k) :
    (List.ofFn F).prod.trace = ∑ v : Fin (d+1) → Fin n,
      ∏ t, F t (v t) (v (finRotate (d+1) t)) := by
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
    Matrix.trace,← (Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,path]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fin.prod_univ_castSucc]
  have hr (t : Fin d) : finRotate (d+1) t.castSucc = t.succ := finRotate_of_lt t.isLt
  simp only [Fin.consEquiv_apply,hr,Fin.cons_succ,finRotate_last,Fin.cons_zero]
end CH
