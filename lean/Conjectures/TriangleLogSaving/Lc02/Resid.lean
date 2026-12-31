import Conjectures.TriangleLogSaving.Lc02.Signal

open Finset

namespace LC02

def Residual (j : ℕ) : Prop :=
  |R weight j| ≤ if j ∈ excepts.toFinset then 1 else 0

lemma rthree (j : ℕ) : R weight j = W weight (cell j 0) + W weight (cell j 1) +
    W weight (cell j 2) := by
  have hinj : Function.Injective (cell j) := by
    intro a b h
    unfold cell k at h
    omega
  rw [R,col,sum_image hinj.injOn]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]

private lemma residual_ok {j a b c : ℕ} (hj : j ∈ A)
    (hc : columnOK j a b c = true) : Residual j := by
  simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,hy⟩ := hc
  rw [Residual,rthree,dOK_exact (goodCell hj (by decide : 0<3)) h₀,
    dOK_exact (goodCell hj (by decide : 1<3)) h₁,dOK_exact (goodCell hj (by decide : 2<3)) h₂]
  simp only [List.contains_iff_mem,List.mem_toFinset] at hy ⊢
  rw [← Int.natCast_natAbs]
  by_cases he : j ∈ excepts <;> simp only [he, ite_true, ite_false] at hy ⊢ <;> exact_mod_cast hy

lemma fromRecord {r c : ℕ} (hj : r+15015*(c % 262144) ∈ A)
    (hc : recordR r c = true) : Residual (r+15015*(c % 262144)) := by
  simp only [recordR] at hc
  split at hc
  · exact ((Nat.not_le_of_gt (goodCell hj (by decide : 2 < 3)).2.1)
      (of_decide_eq_true hc)).elim
  split at hc
  · obtain ⟨ha,hb,hd⟩ := of_decide_eq_true hc
    have hpr := (goodCell hj (Nat.mod_lt (c/262144) (by decide : 0 < 3))).2.2.1
    exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) ha hb hpr).elim
  exact residual_ok hj hc

end LC02
