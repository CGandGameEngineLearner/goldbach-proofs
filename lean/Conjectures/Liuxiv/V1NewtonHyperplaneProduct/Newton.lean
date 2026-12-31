import Mathlib

namespace LiuNwt

open MvPolynomial Finset

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] {m : ℕ}

theorem elem_mem (z : Fin m → R) (S : Subalgebra K R)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ m → (∑ i, z i ^ k) ∈ S) (k : ℕ) (hk : k ≤ m) :
    aeval z (esymm (Fin m) K k) ∈ S := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k = 0
    · simp [h]
    have hx : (k : R) * aeval z (esymm (Fin m) K k) ∈ S := by
      rw [← map_natCast (aeval z : MvPolynomial (Fin m) K →ₐ[K] R), ← map_mul,
        mul_esymm_eq_sum, map_mul, map_sum, map_pow, map_neg, map_one]
      apply S.mul_mem (S.pow_mem (S.neg_mem (S.one_mem)) _)
      apply S.sum_mem
      intro b hb
      obtain ⟨hb,hlt⟩ := mem_filter.mp hb
      have he := mem_antidiagonal.mp hb
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
      apply S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (ih _ hlt (by omega)))
      simpa only [psum, map_sum, map_pow, aeval_X] using hs b.2 (by omega) (by omega)
    have hn : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr h
    have hy := S.mul_mem (S.algebraMap_mem (k : K)⁻¹) hx
    rwa [← mul_assoc, ← map_natCast (algebraMap K R), ← map_mul, inv_mul_cancel₀ hn,
      map_one, one_mul] at hy

open Polynomial in
theorem root_integral [IsDomain R] (z : Fin m → R) (S : Subalgebra K R)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ m → (∑ i, z i ^ k) ∈ S) (i : Fin m) :
    IsIntegral S (z i) := by
  classical
  let a := (univ : Finset (Fin m)).val.map z
  let P := (a.map fun t => Polynomial.X - Polynomial.C t).prod
  have ha : a.card = m := by simp [a]
  have hm : P.Monic := monic_multisetProd_X_sub_C _
  have hl : P ∈ lifts (algebraMap S R) := by
    refine (lifts_iff_coeff_lifts _).mpr fun n => ?_
    have hn : P.coeff n ∈ S := by
      by_cases h : n ≤ a.card
      · rw [show P.coeff n = _ from a.prod_X_sub_C_coeff h]
        apply S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
        exact (aeval_esymm_eq_multiset_esymm (Fin m) K _ z) ▸
          elem_mem z S hs (a.card - n) (by omega)
      · have hp : P.natDegree = a.card := natDegree_multiset_prod_X_sub_C_eq_card _
        rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
        exact S.zero_mem
    exact ⟨⟨_,hn⟩,rfl⟩
  obtain ⟨q,hq,_,mon⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨q,mon,?_⟩
  rw [Polynomial.eval₂_eq_eval_map,hq]
  have hP : P = ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
    unfold P a
    rw [Multiset.map_map]
    rfl
  rw [hP,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

theorem indep {J : Type} (K : Type) [Field K] [CharZero K]
    (z : Fin m → MvPolynomial J K)
    (hz : ∀ j : J, ∃ c : Fin m → K, ∑ i, C (c i) * z i = X j) :
    ∃ r : J → ℕ, Function.Injective r ∧ (∀ j, 1 ≤ r j ∧ r j ≤ m) ∧
      AlgebraicIndependent K (fun j => ∑ i, z i ^ r j) := by
  classical
  let B : Set (MvPolynomial J K) := {x | ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∑ i, z i ^ k = x}
  let S := Algebra.adjoin K B
  have hs (k : ℕ) (h : 1 ≤ k) (h' : k ≤ m) : (∑ i, z i ^ k) ∈ S :=
    Algebra.subset_adjoin (s := B) ⟨k,h,h',rfl⟩
  have hc (x : K) : IsIntegral S (C x : MvPolynomial J K) :=
    isIntegral_algebraMap (R := S) (A := MvPolynomial J K)
      (x := ⟨algebraMap K _ x,S.algebraMap_mem x⟩)
  have hx (j : J) : IsIntegral S (X j : MvPolynomial J K) := by
    obtain ⟨c,hc'⟩ := hz j
    rw [← hc']
    exact IsIntegral.sum _ fun i _ => (hc _).mul (root_integral z S hs i)
  haveI : Algebra.IsIntegral (Algebra.adjoin K B) (MvPolynomial J K) := by
    constructor
    intro y
    induction y using MvPolynomial.induction_on with
    | C x => exact hc x
    | add p q h₁ h₂ => exact h₁.add h₂
    | mul_X p j hp => exact hp.mul (hx j)
  obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_subset (R := K) B
  obtain ⟨e⟩ := Cardinal.eq.mp ((IsTranscendenceBasis.mvPolynomial J K).cardinalMk_eq hb)
  have hsel (j : J) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∑ i, z i ^ k = (e j).val :=
    hT (e j).property
  choose r hr hr' he using hsel
  have hin : Function.Injective r := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← he, ← he, h]
  refine ⟨r,hin,fun j => ⟨hr j,hr' j⟩,?_⟩
  simp_rw [he]
  exact hb.1.comp e e.injective

end LiuNwt
