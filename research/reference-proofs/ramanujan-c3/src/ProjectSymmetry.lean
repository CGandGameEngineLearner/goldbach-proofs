import SymmetricParameter
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem project_symmetry (T : End ℂ V) (ht : T*T = T) :
    ∃ u : (End ℂ V)ˣ, u*u = 1 ∧ ∀ A, Commute u.val A ↔ Commute T A := by
  let S := (2 : ℂ) • T - 1
  have hs : S*S = 1 := by
    unfold S
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,ht,mul_one,one_mul,smul_smul]
    module
  refine ⟨⟨S,S,hs,hs⟩,Units.ext hs,?_⟩
  intro A
  change S*A = A*S ↔ T*A = A*T
  unfold S
  rw [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,sub_left_inj]
  exact (smul_right_injective (End ℂ V) (by norm_num : (2 : ℂ) ≠ 0)).eq_iff

theorem trunc_length {k n : ℕ} (X : End ℂ V) (hk : X^k = 0) (hn : X^n = 0)
    (t : ℂ) : truncated k X t = truncated n X t := by
  suffices ∀ j l : ℕ, j ≤ l → X^j = 0 → truncated j X t = truncated l X t by
    rcases le_total k n with h|h
    · exact this k n h hk
    · exact (this n k h hn).symm
  intro j l h hj
  unfold truncated
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  rw [pow_eq_zero_of_le (le_of_not_gt (fun e => hi (Finset.mem_range.mpr e))) hj,smul_zero]
