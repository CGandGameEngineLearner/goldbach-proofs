import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open UniqueFactorizationMonoid in
theorem Conjectures.Goldbach.AllqRoughSupport : ∀ (K : Type) [Field K] [Fintype K] , ∀ (F : Polynomial K) (y : ℕ), F ≠ 0 → 0 < y → Set.ncard {B : Polynomial K | B.Monic ∧ Squarefree B ∧ B ∣ F ∧ ∀ P : Polynomial K, Irreducible P → P ∣ B → y ≤ P.natDegree} ≤ 2 ^ (F.natDegree / y) := by
  classical
  intro K _ _ F y hF hy
  let T := (normalizedFactors F).toFinset.filter (fun P => y ≤ P.natDegree)
  have hTm : ∀ P, P ∈ T ↔ P ∈ normalizedFactors F ∧ y ≤ P.natDegree := by
    intro P; simp only [T, Finset.mem_filter, Multiset.mem_toFinset]
  have hv : T.val ≤ normalizedFactors F := by
    simp only [T, Finset.filter_val, Multiset.toFinset_val]
    exact (Multiset.filter_le _ _).trans (Multiset.dedup_le _)
  have h2 : (∏ P ∈ T, P) ∣ F := by
    have h7 := (Multiset.prod_dvd_prod_of_le hv).trans (prod_normalizedFactors hF).dvd
    have e : (∏ P ∈ T, P) = T.val.prod := by rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [e]; exact h7
  have h4 := Polynomial.natDegree_le_of_dvd h2 hF
  rw [Polynomial.natDegree_prod _ _ (fun P hP => (irreducible_of_normalized_factor P ((hTm P).1 hP).1).ne_zero)] at h4
  have h5 := Finset.card_nsmul_le_sum T Polynomial.natDegree y (fun P hP => ((hTm P).1 hP).2)
  rw [smul_eq_mul] at h5
  have hc : T.card ≤ F.natDegree / y := (Nat.le_div_iff_mul_le hy).2 (h5.trans h4)
  calc _ ≤ ((T.powerset : Finset (Finset (Polynomial K))) : Set (Finset (Polynomial K))).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun B => (normalizedFactors B).toFinset) ?_ ?_ (Finset.finite_toSet _)
        · rintro B ⟨hm, hs, hd, hl⟩
          rw [Finset.mem_coe, Finset.mem_powerset]
          intro P hP
          rw [Multiset.mem_toFinset] at hP
          have hi := irreducible_of_normalized_factor P hP
          have hPB := dvd_of_mem_normalizedFactors hP
          obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hF hi (hPB.trans hd)
          have e : P = Q := by
            rw [← normalize_normalized_factor P hP, ← normalize_normalized_factor Q hQ]
            exact normalize_eq_normalize hPQ.dvd hPQ.symm.dvd
          refine (hTm P).2 ⟨?_, hl P hi hPB⟩
          rw [e]; exact hQ
        · rintro B1 ⟨hm1, hs1, -, -⟩ B2 ⟨hm2, hs2, -, -⟩ he
          have n1 := (squarefree_iff_nodup_normalizedFactors hm1.ne_zero).1 hs1
          have n2 := (squarefree_iff_nodup_normalizedFactors hm2.ne_zero).1 hs2
          have he2 : normalizedFactors B1 = normalizedFactors B2 := by
            have h6 := congrArg Finset.val he
            simp only [Multiset.toFinset_val] at h6
            rwa [Multiset.dedup_eq_self.2 n1, Multiset.dedup_eq_self.2 n2] at h6
          apply Polynomial.eq_of_monic_of_associated hm1 hm2
          exact (prod_normalizedFactors hm1.ne_zero).symm.trans (he2 ▸ prod_normalizedFactors hm2.ne_zero)
    _ = 2 ^ T.card := by rw [Set.ncard_coe_finset, Finset.card_powerset]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hc
