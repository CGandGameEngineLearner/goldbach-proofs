import Mathlib

theorem Conjectures.MolsTen.ReedSolomonAgreementBound : ∀ (F : Type) [Field F] (p q : Polynomial F) (S : Finset F) (k : ℕ), p.natDegree < k → q.natDegree < k → k ≤ S.card → (∀ x ∈ S, p.eval x = q.eval x) → p = q := by
  intro F _ p q S k hp hq hkS hagree
  by_contra hne
  have hsub : S.val ⊆ (p - q).roots := by
    intro x hx
    have hxS : x ∈ S := hx
    have hroot : (p - q).IsRoot x := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hagree x hxS, sub_self]
    exact (Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr hroot
  have hcard : S.card ≤ (p - q).natDegree :=
    Polynomial.card_le_degree_of_subset_roots hsub
  have hdeg : (p - q).natDegree ≤ max p.natDegree q.natDegree :=
    Polynomial.natDegree_sub_le p q
  have hmax : max p.natDegree q.natDegree < k := max_lt hp hq
  omega
