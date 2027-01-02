import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspNilpotent
namespace LiuGlobalTransfer.Parabolic
variable {A : Type} [Group A]
theorem torsionOfAverage {U : A → Prop} (h : CommonAverage U)
    (x : A) (hx : U x) : ∃ n : ℕ, 0 < n ∧ x^n=1 := by
  classical
  obtain ⟨T,⟨b,hb⟩,_,ht⟩ := h.2 {x} (by simpa)
  have mem (n : ℕ) : x^n*b ∈ T := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact ht x (by simp) _ ih
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_,mem n⟩ : ↥T))
  have e : x^i=x^j := mul_right_cancel (congrArg Subtype.val eq)
  have aux (k l : ℕ) (lt : k < l) (p : x^k=x^l) : ∃ n : ℕ, 0<n ∧ x^n=1 := by
    refine ⟨l-k,by omega,?_⟩
    apply mul_left_cancel (a:=x^k)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one,p]
  rcases ne.lt_or_gt with h|h
  · exact aux i j h e
  · exact aux j i h e.symm

def averageGroup {U : A → Prop} (h : CommonAverage U) (one : U 1) : Subgroup A where
  carrier := {x | U x}
  one_mem' := one
  mul_mem' := fun ha hb => h.1 _ _ ha hb
  inv_mem' := by
    intro x hx
    obtain ⟨n,hn,eq⟩ := torsionOfAverage h x hx
    have all (m : ℕ) : U (x^m) := by
      induction m with
      | zero => simpa
      | succ m ih => rw [pow_succ]; exact h.1 _ _ ih hx
    have e : x^(n-1) = x⁻¹ := by
      apply mul_right_cancel (b:=x)
      rw [← pow_succ,Nat.sub_add_cancel hn,eq,inv_mul_cancel]
    exact e ▸ all (n-1)
#print axioms torsionOfAverage
#print axioms averageGroup
end LiuGlobalTransfer.Parabolic
