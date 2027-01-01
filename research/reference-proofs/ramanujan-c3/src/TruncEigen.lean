import RadiusPurity
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem trunc_eigen (X : End ℂ V) (z : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (x : V) (hx : x ≠ 0) (a : ℂ) (he : truncated n X z x = a • x)
    (j : ℕ) (hj : (X^j) x = 0) : a = 1 := by
  induction j generalizing x with
  | zero => exact (hx (by simpa using hj)).elim
  | succ j ih =>
    by_cases h : X x = 0
    · have e : truncated n X z x = x := by
        unfold truncated
        rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
        · simp
        · intro i _ hi
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          simp [pow_succ,mul_apply_eq_comp,h]
      exact smul_left_injective ℂ hx (he.symm.trans (e.trans (one_smul ℂ x).symm))
    apply ih (X x) h
    · have hc : truncated n X z * X = X * truncated n X z := by
        simp only [truncated,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
          ← pow_succ,← pow_succ']
      rw [← mul_apply_eq_comp,hc,mul_apply_eq_comp,he,map_smul]
    · simpa only [pow_succ,mul_apply_eq_comp] using hj

theorem trunc_det [FiniteDimensional ℂ V] (X : End ℂ V) (z : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hz : X^n = 0) (L : Submodule ℂ V) (A : End ℂ L)
    (h : ∀ x : L, (A x).val = truncated n X z x.val) : LinearMap.det A = 1 := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly)]
  suffices ∀ s : Multiset ℂ, s ≤ A.charpoly.roots → s.prod = 1 from this _ le_rfl
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ A.charpoly.roots := Multiset.mem_of_le hs (Multiset.mem_cons_self a s)
    have ea := (End.hasEigenvalue_iff_isRoot_charpoly A a).mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp ha)
    obtain ⟨x,he,hx⟩ := ea.exists_hasEigenvector
    have e := trunc_eigen X z n hn x.val (fun e => hx (Subtype.ext e)) a
      ((h x).symm.trans (congrArg Subtype.val (End.mem_eigenspace_iff.mp he))) n (by simp [hz])
    rw [Multiset.prod_cons,e,one_mul,ih ((Multiset.le_cons_self s a).trans hs)]
