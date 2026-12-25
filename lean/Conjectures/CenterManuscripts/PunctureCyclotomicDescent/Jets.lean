import Mathlib
import Conjectures.CenterManuscripts.PunctureJetTest
import Conjectures.CenterManuscripts.PunctureUnitRigidity

open Polynomial
open scoped BigOperators

namespace Punc

noncomputable section

def genSet (K : Type) [Field K] (A : Set ℕ) : Set (RatFunc K) :=
  ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) ∪
    (fun p : ℕ => (1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) '' A

def Lring (K : Type) [Field K] (A : Set ℕ) : Subalgebra ℤ (RatFunc K) :=
  Algebra.adjoin ℤ (genSet K A)

def Dring (K : Type) [Field K] (A : Set ℕ) : Subalgebra K (RatFunc K) :=
  Algebra.adjoin K (genSet K A)

lemma Lring_le_Dring (K : Type) [Field K] (A : Set ℕ) :
    (Lring K A : Set (RatFunc K)) ⊆ (Dring K A : Set (RatFunc K)) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap z => simp
  | add a b _ _ ha hb => exact (Dring K A).add_mem ha hb
  | mul a b _ _ ha hb => exact (Dring K A).mul_mem ha hb

lemma Lring_mono {K : Type} [Field K] {A B : Set ℕ} (h : A ⊆ B) :
    Lring K A ≤ Lring K B :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono h))

lemma Dring_mono {K : Type} [Field K] {A B : Set ℕ} (h : A ⊆ B) :
    Dring K A ≤ Dring K B :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono h))

lemma Dring_exists_finset {K : Type} [Field K] {A : Set ℕ} {x : RatFunc K}
    (hx : x ∈ Dring K A) :
    ∃ B0 : Finset ℕ, (B0 : Set ℕ) ⊆ A ∧ x ∈ Dring K (B0 : Set ℕ) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · exact ⟨∅, by simp, Algebra.subset_adjoin (Or.inl rfl)⟩
    · exact ⟨{p}, by simpa using hp, Algebra.subset_adjoin (Or.inr ⟨p, by simp, rfl⟩)⟩
  | algebraMap c =>
    exact ⟨∅, by simp, (Dring K _).algebraMap_mem c⟩
  | add a b _ _ ha hb =>
    obtain ⟨B1, hB1, ha1⟩ := ha
    obtain ⟨B2, hB2, hb2⟩ := hb
    refine ⟨B1 ∪ B2, by simp [Set.union_subset_iff, hB1, hB2], ?_⟩
    exact (Dring K _).add_mem
      (Dring_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha1)
      (Dring_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb2)
  | mul a b _ _ ha hb =>
    obtain ⟨B1, hB1, ha1⟩ := ha
    obtain ⟨B2, hB2, hb2⟩ := hb
    refine ⟨B1 ∪ B2, by simp [Set.union_subset_iff, hB1, hB2], ?_⟩
    exact (Dring K _).mul_mem
      (Dring_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha1)
      (Dring_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb2)

lemma one_sub_X_pow_ne_zero (K : Type) [Field K] {m : ℕ} (hm : 0 < m) :
    (1 - (Polynomial.X : K[X]) ^ m) ≠ 0 := by
  intro h
  have hc := congrArg (fun q : K[X] => q.coeff 0) h
  simp [coeff_X_pow, hm.ne] at hc

lemma one_sub_T_pow_ne_zero (K : Type) [Field K] {m : ℕ} (hm : 0 < m) :
    (1 - (RatFunc.X : RatFunc K) ^ m) ≠ 0 := by
  intro h
  have h1 : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ m) = 0 := by
    rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]; exact h
  exact one_sub_X_pow_ne_zero K hm (RatFunc.algebraMap_injective K (h1.trans (map_zero _).symm))

lemma Dring_denominators {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p)
    {x : RatFunc K} (hx : x ∈ Dring K A) :
    ∃ (B0 : Finset ℕ) (e : ℕ → ℕ) (P : K[X]), (B0 : Set ℕ) ⊆ A ∧
      x * (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        algebraMap K[X] (RatFunc K) P := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · refine ⟨∅, fun _ => 0, Polynomial.X, by simp, ?_⟩
      simp [RatFunc.algebraMap_X]
    · refine ⟨{p}, fun _ => 1, 1, by simpa using hp, ?_⟩
      simp only [Finset.prod_singleton, pow_one, map_one]
      exact inv_mul_cancel₀ (one_sub_T_pow_ne_zero K (by have := hA p hp; omega))
  | algebraMap c =>
    refine ⟨∅, fun _ => 0, Polynomial.C c, by simp, ?_⟩
    simp [RatFunc.algebraMap_C]
  | add a b _ _ ha hb =>
    obtain ⟨B1, e1, P1, hB1, ha1⟩ := ha
    obtain ⟨B2, e2, P2, hB2, hb2⟩ := hb
    let B := B1 ∪ B2
    let e : ℕ → ℕ := fun p => (if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0)
    let Q1 : K[X] := ∏ p ∈ B, (1 - Polynomial.X ^ (2 * p)) ^
      ((if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0) - if p ∈ B1 then e1 p else 0)
    let Q2 : K[X] := ∏ p ∈ B, (1 - Polynomial.X ^ (2 * p)) ^
      ((if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0) - if p ∈ B2 then e2 p else 0)
    have hsplit1 : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) *
          algebraMap K[X] (RatFunc K) Q1 := by
      have hB1sub : B1 ⊆ B := Finset.subset_union_left
      have h1 : (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B1 then e1 p else 0) := by
        symm
        rw [← Finset.prod_subset hB1sub (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h1, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X, ← pow_add]
      congr 1; dsimp [e]; omega
    have hsplit2 : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) *
          algebraMap K[X] (RatFunc K) Q2 := by
      have hB2sub : B2 ⊆ B := Finset.subset_union_right
      have h2 : (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B2 then e2 p else 0) := by
        symm
        rw [← Finset.prod_subset hB2sub (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h2, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X, ← pow_add]
      congr 1; dsimp [e]; omega
    refine ⟨B, e, P1 * Q1 + P2 * Q2, by simp [B, Set.union_subset_iff, hB1, hB2], ?_⟩
    rw [add_mul, map_add, map_mul, map_mul]
    conv_lhs => arg 1; rw [hsplit1, ← mul_assoc, ha1]
    conv_lhs => arg 2; rw [hsplit2, ← mul_assoc, hb2]
  | mul a b _ _ ha hb =>
    obtain ⟨B1, e1, P1, hB1, ha1⟩ := ha
    obtain ⟨B2, e2, P2, hB2, hb2⟩ := hb
    let B := B1 ∪ B2
    let e : ℕ → ℕ := fun p => (if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0)
    have hprod : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) *
        (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) := by
      have h1 : (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B1 then e1 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_left (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      have h2 : (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B2 then e2 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_right (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by dsimp [e]; rw [pow_add]
    refine ⟨B, e, P1 * P2, by simp [B, Set.union_subset_iff, hB1, hB2], ?_⟩
    rw [hprod, map_mul, ← ha1, ← hb2]; ring

lemma Lring_denominators {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p)
    {x : RatFunc K} (hx : x ∈ Lring K A) :
    ∃ (B0 : Finset ℕ) (e : ℕ → ℕ) (P : ℤ[X]), (B0 : Set ℕ) ⊆ A ∧
      x * (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        Polynomial.aeval (RatFunc.X : RatFunc K) P := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · refine ⟨∅, fun _ => 0, Polynomial.X, by simp, by simp⟩
    · refine ⟨{p}, fun _ => 1, 1, by simpa using hp, ?_⟩
      simp only [Finset.prod_singleton, pow_one, map_one]
      exact inv_mul_cancel₀ (one_sub_T_pow_ne_zero K (by have := hA p hp; omega))
  | algebraMap z =>
    refine ⟨∅, fun _ => 0, Polynomial.C z, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨B1, e1, P1, hB1, ha1⟩ := ha
    obtain ⟨B2, e2, P2, hB2, hb2⟩ := hb
    let B := B1 ∪ B2
    let e : ℕ → ℕ := fun p => (if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0)
    let Q1 : ℤ[X] := ∏ p ∈ B, (1 - Polynomial.X ^ (2 * p)) ^
      ((if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0) - if p ∈ B1 then e1 p else 0)
    let Q2 : ℤ[X] := ∏ p ∈ B, (1 - Polynomial.X ^ (2 * p)) ^
      ((if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0) - if p ∈ B2 then e2 p else 0)
    have hsplit1 : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) *
          Polynomial.aeval (RatFunc.X : RatFunc K) Q1 := by
      have h1 : (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B1 then e1 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_left (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h1, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_pow, map_sub, map_one, map_pow, aeval_X, ← pow_add]
      congr 1; dsimp [e]; omega
    have hsplit2 : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) *
          Polynomial.aeval (RatFunc.X : RatFunc K) Q2 := by
      have h2 : (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B2 then e2 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_right (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h2, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_pow, map_sub, map_one, map_pow, aeval_X, ← pow_add]
      congr 1; dsimp [e]; omega
    refine ⟨B, e, P1 * Q1 + P2 * Q2, by simp [B, Set.union_subset_iff, hB1, hB2], ?_⟩
    rw [add_mul, map_add, map_mul, map_mul]
    conv_lhs => arg 1; rw [hsplit1, ← mul_assoc, ha1]
    conv_lhs => arg 2; rw [hsplit2, ← mul_assoc, hb2]
  | mul a b _ _ ha hb =>
    obtain ⟨B1, e1, P1, hB1, ha1⟩ := ha
    obtain ⟨B2, e2, P2, hB2, hb2⟩ := hb
    let B := B1 ∪ B2
    let e : ℕ → ℕ := fun p => (if p ∈ B1 then e1 p else 0) + (if p ∈ B2 then e2 p else 0)
    have hprod : (∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) =
        (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) *
        (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) := by
      have h1 : (∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B1 then e1 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_left (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      have h2 : (∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p)) =
          ∏ p ∈ B, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (if p ∈ B2 then e2 p else 0) := by
        symm
        rw [← Finset.prod_subset Finset.subset_union_right (fun p _ hp => by simp [hp])]
        refine Finset.prod_congr rfl fun p hp => by simp [hp]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by dsimp [e]; rw [pow_add]
    refine ⟨B, e, P1 * P2, by simp [B, Set.union_subset_iff, hB1, hB2], ?_⟩
    rw [hprod, map_mul, ← ha1, ← hb2]; ring

/-! ### Truncated polynomial quotient QJet K N := K[X] / (X^N) and jetMap -/

abbrev QJet (K : Type) [Field K] (N : ℕ) :=
  K[X] ⧸ Ideal.span ({(Polynomial.X : K[X]) ^ N} : Set K[X])

def mkJ (K : Type) [Field K] (N : ℕ) : K[X] →+* QJet K N :=
  Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : K[X]) ^ N} : Set K[X]))

lemma mkJ_eq_zero_iff (K : Type) [Field K] (N : ℕ) (p : K[X]) :
    mkJ K N p = 0 ↔ ∀ d < N, p.coeff d = 0 := by
  rw [mkJ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

lemma mkJ_eq_iff (K : Type) [Field K] (N : ℕ) (p q : K[X]) :
    mkJ K N p = mkJ K N q ↔ ∀ d < N, p.coeff d = q.coeff d := by
  rw [← sub_eq_zero, ← map_sub, mkJ_eq_zero_iff]
  simp only [coeff_sub, sub_eq_zero]

lemma mkJ_X_pow_eq_zero (K : Type) [Field K] (N : ℕ) {d : ℕ} (hd : N ≤ d) :
    mkJ K N ((Polynomial.X : K[X]) ^ d) = 0 := by
  rw [mkJ_eq_zero_iff]
  intro i hi
  rw [coeff_X_pow]
  simp [show i ≠ d by omega]

lemma mkJ_one_sub_X_pow_isUnit (K : Type) [Field K] (N : ℕ) {m : ℕ} (hm : 0 < m) :
    IsUnit (mkJ K N (1 - (Polynomial.X : K[X]) ^ m)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨mkJ K N (∑ j ∈ Finset.range N, (Polynomial.X : K[X]) ^ (m * j)), ?_⟩
  rw [← map_mul, ← map_one (mkJ K N)]
  have hgeom : (1 - (Polynomial.X : K[X]) ^ m) *
      (∑ j ∈ Finset.range N, (Polynomial.X : K[X]) ^ (m * j)) =
      1 - (Polynomial.X : K[X]) ^ (m * N) := by
    have h1 : (∑ j ∈ Finset.range N, (Polynomial.X : K[X]) ^ (m * j)) =
        ∑ j ∈ Finset.range N, ((Polynomial.X : K[X]) ^ m) ^ j := by
      refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]
    rw [h1, mul_comm, ← neg_sub ((Polynomial.X : K[X]) ^ m) 1, mul_neg, geom_sum_mul, neg_sub,
      ← pow_mul]
  rw [hgeom, map_sub, map_one, mkJ_X_pow_eq_zero K N (by nlinarith), sub_zero]

lemma mkJ_prod_den_isUnit (K : Type) [Field K] (N : ℕ) (B0 : Finset ℕ) (e : ℕ → ℕ)
    (hB0 : ∀ p ∈ B0, 0 < p) :
    IsUnit (mkJ K N (∏ p ∈ B0, (1 - (Polynomial.X : K[X]) ^ (2 * p)) ^ (e p))) := by
  classical
  induction B0 using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, map_pow]
    exact ((mkJ_one_sub_X_pow_isUnit K N (by have := hB0 a (Finset.mem_insert_self _ _); omega)).pow _).mul
      (ih fun p hp => hB0 p (Finset.mem_insert_of_mem hp))

lemma Dring_jet_exists (K : Type) [Field K] (A : Set ℕ) (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    (x : Dring K A) :
    ∃ y : QJet K N, ∀ (P Q : K[X]), IsUnit (mkJ K N Q) →
      x.val * algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P →
      y * mkJ K N Q = mkJ K N P := by
  obtain ⟨B0, e, P0, hB0, h0⟩ := Dring_denominators hA x.property
  let Q0 : K[X] := ∏ p ∈ B0, (1 - Polynomial.X ^ (2 * p)) ^ (e p)
  have hQ0_map : algebraMap K[X] (RatFunc K) Q0 =
      ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p) := by
    dsimp [Q0]; rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => by
      rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  have hQ0_unit : IsUnit (mkJ K N Q0) :=
    mkJ_prod_den_isUnit K N B0 e (fun p hp => hA p (hB0 hp))
  obtain ⟨u0, hu0⟩ := hQ0_unit
  refine ⟨mkJ K N P0 * (u0⁻¹ : (QJet K N)ˣ), fun P Q _ hPQ => ?_⟩
  have hpoly : P0 * Q = P * Q0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← h0, ← hQ0_map, ← hPQ]
    ring
  have hq : mkJ K N P0 * mkJ K N Q = mkJ K N P * mkJ K N Q0 := by
    rw [← map_mul, ← map_mul, hpoly]
  calc mkJ K N P0 * (u0⁻¹ : (QJet K N)ˣ) * mkJ K N Q
      = (mkJ K N P0 * mkJ K N Q) * (u0⁻¹ : (QJet K N)ˣ) := by ring
    _ = (mkJ K N P * mkJ K N Q0) * (u0⁻¹ : (QJet K N)ˣ) := by rw [hq]
    _ = mkJ K N P * ((u0 : QJet K N) * (u0⁻¹ : (QJet K N)ˣ)) := by rw [← hu0]; ring
    _ = mkJ K N P := by rw [Units.mul_inv, mul_one]

def jetMap (K : Type) [Field K] (A : Set ℕ) (hA : ∀ p ∈ A, 0 < p) (N : ℕ) :
    Dring K A →+* QJet K N where
  toFun x := Classical.choose (Dring_jet_exists K A hA N x)
  map_one' := by
    have h := Classical.choose_spec (Dring_jet_exists K A hA N 1) 1 1 (by simp) (by simp)
    simpa using h
  map_zero' := by
    have h := Classical.choose_spec (Dring_jet_exists K A hA N 0) 0 1 (by simp) (by simp)
    simpa using h
  map_add' x y := by
    obtain ⟨B1, e1, P1, hB1, hx1⟩ := Dring_denominators hA x.property
    obtain ⟨B2, e2, P2, hB2, hy2⟩ := Dring_denominators hA y.property
    let Q1 : K[X] := ∏ p ∈ B1, (1 - Polynomial.X ^ (2 * p)) ^ (e1 p)
    let Q2 : K[X] := ∏ p ∈ B2, (1 - Polynomial.X ^ (2 * p)) ^ (e2 p)
    have hQ1 : algebraMap K[X] (RatFunc K) Q1 =
        ∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p) := by
      dsimp [Q1]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
        rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hQ2 : algebraMap K[X] (RatFunc K) Q2 =
        ∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p) := by
      dsimp [Q2]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
        rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hu1 : IsUnit (mkJ K N Q1) := mkJ_prod_den_isUnit K N B1 e1 (fun p hp => hA p (hB1 hp))
    have hu2 : IsUnit (mkJ K N Q2) := mkJ_prod_den_isUnit K N B2 e2 (fun p hp => hA p (hB2 hp))
    have h1 := Classical.choose_spec (Dring_jet_exists K A hA N x) P1 Q1 hu1 (hQ1.symm ▸ hx1)
    have h2 := Classical.choose_spec (Dring_jet_exists K A hA N y) P2 Q2 hu2 (hQ2.symm ▸ hy2)
    have hsum_eq : (x + y).val * algebraMap K[X] (RatFunc K) (Q1 * Q2) =
        algebraMap K[X] (RatFunc K) (P1 * Q2 + P2 * Q1) := by
      rw [Subalgebra.coe_add, map_mul, map_add, map_mul, map_mul, hQ1, hQ2]
      calc (x.val + y.val) * ((∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) *
              (∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p))
          = (x.val * ∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) *
              (∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p) +
            (y.val * ∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p) *
              (∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) := by ring
        _ = algebraMap K[X] (RatFunc K) P1 * (∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p) +
            algebraMap K[X] (RatFunc K) P2 * (∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) := by
            rw [hx1, hy2]
    have hu12 : IsUnit (mkJ K N (Q1 * Q2)) := by rw [map_mul]; exact hu1.mul hu2
    have h12 := Classical.choose_spec (Dring_jet_exists K A hA N (x + y)) _ _ hu12 hsum_eq
    apply hu12.mul_right_cancel
    rw [h12, add_mul, map_mul, map_add, map_mul, map_mul]
    symm
    calc Classical.choose (Dring_jet_exists K A hA N x) * (mkJ K N Q1 * mkJ K N Q2) +
          Classical.choose (Dring_jet_exists K A hA N y) * (mkJ K N Q1 * mkJ K N Q2)
        = (Classical.choose (Dring_jet_exists K A hA N x) * mkJ K N Q1) * mkJ K N Q2 +
          (Classical.choose (Dring_jet_exists K A hA N y) * mkJ K N Q2) * mkJ K N Q1 := by ring
      _ = mkJ K N P1 * mkJ K N Q2 + mkJ K N P2 * mkJ K N Q1 := by rw [h1, h2]
  map_mul' x y := by
    obtain ⟨B1, e1, P1, hB1, hx1⟩ := Dring_denominators hA x.property
    obtain ⟨B2, e2, P2, hB2, hy2⟩ := Dring_denominators hA y.property
    let Q1 : K[X] := ∏ p ∈ B1, (1 - Polynomial.X ^ (2 * p)) ^ (e1 p)
    let Q2 : K[X] := ∏ p ∈ B2, (1 - Polynomial.X ^ (2 * p)) ^ (e2 p)
    have hQ1 : algebraMap K[X] (RatFunc K) Q1 =
        ∏ p ∈ B1, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e1 p) := by
      dsimp [Q1]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
        rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hQ2 : algebraMap K[X] (RatFunc K) Q2 =
        ∏ p ∈ B2, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e2 p) := by
      dsimp [Q2]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
        rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hu1 : IsUnit (mkJ K N Q1) := mkJ_prod_den_isUnit K N B1 e1 (fun p hp => hA p (hB1 hp))
    have hu2 : IsUnit (mkJ K N Q2) := mkJ_prod_den_isUnit K N B2 e2 (fun p hp => hA p (hB2 hp))
    have h1 := Classical.choose_spec (Dring_jet_exists K A hA N x) P1 Q1 hu1 (hQ1.symm ▸ hx1)
    have h2 := Classical.choose_spec (Dring_jet_exists K A hA N y) P2 Q2 hu2 (hQ2.symm ▸ hy2)
    have hmul_eq : (x * y).val * algebraMap K[X] (RatFunc K) (Q1 * Q2) =
        algebraMap K[X] (RatFunc K) (P1 * P2) := by
      rw [Subalgebra.coe_mul, map_mul, map_mul, hQ1, hQ2]
      calc (x.val * y.val) * ((∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) *
              (∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p))
          = (x.val * ∏ p ∈ B1, (1 - RatFunc.X ^ (2 * p)) ^ e1 p) *
            (y.val * ∏ p ∈ B2, (1 - RatFunc.X ^ (2 * p)) ^ e2 p) := by ring
        _ = algebraMap K[X] (RatFunc K) P1 * algebraMap K[X] (RatFunc K) P2 := by rw [hx1, hy2]
    have hu12 : IsUnit (mkJ K N (Q1 * Q2)) := by rw [map_mul]; exact hu1.mul hu2
    have h12 := Classical.choose_spec (Dring_jet_exists K A hA N (x * y)) _ _ hu12 hmul_eq
    apply hu12.mul_right_cancel
    rw [h12, map_mul, map_mul]
    symm
    calc Classical.choose (Dring_jet_exists K A hA N x) *
          Classical.choose (Dring_jet_exists K A hA N y) * (mkJ K N Q1 * mkJ K N Q2)
        = (Classical.choose (Dring_jet_exists K A hA N x) * mkJ K N Q1) *
          (Classical.choose (Dring_jet_exists K A hA N y) * mkJ K N Q2) := by ring
      _ = mkJ K N P1 * mkJ K N P2 := by rw [h1, h2]

lemma jetMap_poly {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    (P : K[X]) (hP : algebraMap K[X] (RatFunc K) P ∈ Dring K A) :
    jetMap K A hA N ⟨algebraMap K[X] (RatFunc K) P, hP⟩ = mkJ K N P := by
  have h := Classical.choose_spec (Dring_jet_exists K A hA N ⟨_, hP⟩) P 1 (by simp) (by simp)
  simpa [jetMap] using h

lemma jetMap_T {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    (hT : (RatFunc.X : RatFunc K) ∈ Dring K A) :
    jetMap K A hA N ⟨RatFunc.X, hT⟩ = mkJ K N Polynomial.X := by
  have h := Classical.choose_spec (Dring_jet_exists K A hA N ⟨RatFunc.X, hT⟩) Polynomial.X 1
    (by simp) (by simp [RatFunc.algebraMap_X])
  simpa [jetMap] using h

lemma jetMap_aeval_int {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    (P : ℤ[X]) (hP : Polynomial.aeval (RatFunc.X : RatFunc K) P ∈ Dring K A) :
    jetMap K A hA N ⟨Polynomial.aeval (RatFunc.X : RatFunc K) P, hP⟩ =
      mkJ K N (P.map (Int.castRingHom K)) := by
  have heq_all : ∀ Q : ℤ[X], Polynomial.aeval (RatFunc.X : RatFunc K) Q =
      algebraMap K[X] (RatFunc K) (Q.map (Int.castRingHom K)) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [map_add, Polynomial.map_add, map_add, h1, h2]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      simp
  have h := Classical.choose_spec (Dring_jet_exists K A hA N ⟨_, hP⟩) (P.map (Int.castRingHom K)) 1
    (by simp) (by simp [heq_all P])
  simpa [jetMap] using h

lemma jetMap_eq_zero_iff_dvd {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    (x : Dring K A) :
    jetMap K A hA N x = 0 ↔ ∃ z ∈ Dring K A, x.val = (RatFunc.X : RatFunc K) ^ N * z := by
  constructor
  · intro h0
    obtain ⟨B0, e, P, hB0, hxP⟩ := Dring_denominators hA x.property
    let Q : K[X] := ∏ p ∈ B0, (1 - Polynomial.X ^ (2 * p)) ^ (e p)
    have hQ : algebraMap K[X] (RatFunc K) Q =
        ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p) := by
      dsimp [Q]; rw [map_prod]; refine Finset.prod_congr rfl fun p _ => by
        rw [map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have huQ : IsUnit (mkJ K N Q) := mkJ_prod_den_isUnit K N B0 e (fun p hp => hA p (hB0 hp))
    have hspec := Classical.choose_spec (Dring_jet_exists K A hA N x) P Q huQ (hQ.symm ▸ hxP)
    change jetMap K A hA N x * mkJ K N Q = mkJ K N P at hspec
    rw [h0, zero_mul] at hspec
    have hdvd : (Polynomial.X : K[X]) ^ N ∣ P := by
      rw [Polynomial.X_pow_dvd_iff]
      exact (mkJ_eq_zero_iff K N P).mp hspec.symm
    obtain ⟨P', hP'⟩ := hdvd
    have hpoly_mem : ∀ q : K[X], algebraMap K[X] (RatFunc K) q ∈ Dring K A := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 h1 h2 => rw [map_add]; exact (Dring K A).add_mem h1 h2
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        exact (Dring K A).mul_mem ((Dring K A).algebraMap_mem c)
          ((Dring K A).pow_mem (Algebra.subset_adjoin (Or.inl rfl)) n)
    have hP'_mem : algebraMap K[X] (RatFunc K) P' ∈ Dring K A := hpoly_mem P'
    have hQinv_mem : (∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p)) ∈ Dring K A :=
      (Dring K A).prod_mem fun p hp => (Dring K A).pow_mem
        (Algebra.subset_adjoin (Or.inr ⟨p, hB0 hp, rfl⟩)) (e p)
    refine ⟨algebraMap K[X] (RatFunc K) P' *
        ∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p),
        (Dring K A).mul_mem hP'_mem hQinv_mem, ?_⟩
    have hQne : (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (one_sub_T_pow_ne_zero K (by have := hA p (hB0 hp); omega))
    apply mul_right_cancel₀ hQne
    rw [hxP, hP', map_mul, map_pow, RatFunc.algebraMap_X]
    have hcancel : (∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p)) *
        (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      rw [← mul_pow, inv_mul_cancel₀ (one_sub_T_pow_ne_zero K (by have := hA p (hB0 hp); omega)),
        one_pow]
    calc (RatFunc.X : RatFunc K) ^ N * algebraMap K[X] (RatFunc K) P'
        = (RatFunc.X : RatFunc K) ^ N * algebraMap K[X] (RatFunc K) P' * 1 := (mul_one _).symm
      _ = (RatFunc.X : RatFunc K) ^ N * algebraMap K[X] (RatFunc K) P' *
          ((∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p)) *
            (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p))) := by rw [hcancel]
      _ = _ := by ring
  · rintro ⟨z, hz, hxz⟩
    have hT : (RatFunc.X : RatFunc K) ∈ Dring K A := Algebra.subset_adjoin (Or.inl rfl)
    have heq : x = ⟨RatFunc.X, hT⟩ ^ N * ⟨z, hz⟩ := Subtype.ext (by simpa using hxz)
    rw [heq, (jetMap K A hA N).map_mul, map_pow (jetMap K A hA N), jetMap_T, ← map_pow,
      mkJ_X_pow_eq_zero K N le_rfl, zero_mul]

lemma Lring_div_T_pow {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    {u z : RatFunc K} (hu : u ∈ Lring K A) (hzD : z ∈ Dring K A)
    (huz : u = (RatFunc.X : RatFunc K) ^ N * z) : z ∈ Lring K A := by
  obtain ⟨B0, e, g, hB0, hg⟩ := Lring_denominators hA hu
  have hB0_pos : ∀ p ∈ B0, 0 < p := fun p hp => hA p (hB0 hp)
  have huD : u ∈ Dring K A := Lring_le_Dring K A hu
  have hjet0 : jetMap K A hA N ⟨u, huD⟩ = 0 :=
    (jetMap_eq_zero_iff_dvd hA N ⟨u, huD⟩).mpr ⟨z, hzD, huz⟩
  have hprod_mem : (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) ∈ Dring K A :=
    (Dring K A).prod_mem fun p hp => (Dring K A).pow_mem
      ((Dring K A).sub_mem (Dring K A).one_mem
        ((Dring K A).pow_mem (Algebra.subset_adjoin (Or.inl rfl)) (2 * p))) (e p)
  have hgD : Polynomial.aeval (RatFunc.X : RatFunc K) g ∈ Dring K A :=
    hg ▸ (Dring K A).mul_mem huD hprod_mem
  have hjet_g : mkJ K N (g.map (Int.castRingHom K)) = 0 := by
    rw [← jetMap_aeval_int hA N g hgD]
    have heq : (⟨Polynomial.aeval (RatFunc.X : RatFunc K) g, hgD⟩ : Dring K A) =
        ⟨u, huD⟩ * ⟨_, hprod_mem⟩ := Subtype.ext hg.symm
    rw [heq, (jetMap K A hA N).map_mul, hjet0, zero_mul]
  have hcoeff : ∀ i < N, (g.coeff i : K) = 0 := by
    intro i hi
    have h1 := (mkJ_eq_zero_iff K N _).mp hjet_g i hi
    rwa [coeff_map, Int.coe_castRingHom] at h1
  obtain ⟨z', hz'L, hz'eq⟩ :=
    (Conjectures.CenterManuscripts.PunctureJetTest K B0 hB0_pos g N).mpr hcoeff
  have hz'A : z' ∈ Lring K A := Lring_mono hB0 hz'L
  have hTne : (RatFunc.X : RatFunc K) ^ N ≠ 0 := pow_ne_zero N (RatFunc.X_ne_zero (K := K))
  have hprod_eq : z * (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p)) = z' := by
    apply mul_left_cancel₀ hTne
    calc (RatFunc.X : RatFunc K) ^ N * (z * ∏ p ∈ B0, (1 - RatFunc.X ^ (2 * p)) ^ e p)
        = u * ∏ p ∈ B0, (1 - RatFunc.X ^ (2 * p)) ^ e p := by rw [huz]; ring
      _ = Polynomial.aeval (RatFunc.X : RatFunc K) g := hg
      _ = (RatFunc.X : RatFunc K) ^ N * z' := hz'eq
  have hinv_mem : (∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p)) ∈ Lring K A :=
    (Lring K A).prod_mem fun p hp => (Lring K A).pow_mem
      (Algebra.subset_adjoin (Or.inr ⟨p, hB0 hp, rfl⟩)) (e p)
  have hz_eq : z = z' * ∏ p ∈ B0, ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p) := by
    rw [← hprod_eq, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ (2 * p)) ^ (e p) *
        ((1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹) ^ (e p)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [← mul_pow, mul_inv_cancel₀ (one_sub_T_pow_ne_zero K (by have := hB0_pos p hp; omega)),
        one_pow]
    rw [h1, mul_one]
  rw [hz_eq]
  exact (Lring K A).mul_mem hz'A hinv_mem

/-! ### Finite-support unit rigidity and Lring membership -/

lemma factor_mem_Lring {K : Type} [Field K] {A : Set ℕ} {p : ℕ} (hpA : p ∈ A) (hp : 0 < p) :
    (1 - (RatFunc.X : RatFunc K) ^ p) ∈ Lring K A ∧
    (1 - (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Lring K A ∧
    (1 + (RatFunc.X : RatFunc K) ^ p) ∈ Lring K A ∧
    (1 + (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Lring K A := by
  have hT : (RatFunc.X : RatFunc K) ∈ Lring K A := Algebra.subset_adjoin (Or.inl rfl)
  have hinv2 : (1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹ ∈ Lring K A :=
    Algebra.subset_adjoin (Or.inr ⟨p, hpA, rfl⟩)
  have hm : (1 - (RatFunc.X : RatFunc K) ^ p) ∈ Lring K A :=
    (Lring K A).sub_mem (Lring K A).one_mem ((Lring K A).pow_mem hT p)
  have hp1 : (1 + (RatFunc.X : RatFunc K) ^ p) ∈ Lring K A :=
    (Lring K A).add_mem (Lring K A).one_mem ((Lring K A).pow_mem hT p)
  have hfac : (1 - (RatFunc.X : RatFunc K) ^ p) * (1 + (RatFunc.X : RatFunc K) ^ p) =
      1 - (RatFunc.X : RatFunc K) ^ (2 * p) := by rw [mul_comm 2 p, pow_mul]; ring
  have hne : 1 - (RatFunc.X : RatFunc K) ^ (2 * p) ≠ 0 := one_sub_T_pow_ne_zero K (by omega)
  have hne_m : 1 - (RatFunc.X : RatFunc K) ^ p ≠ 0 :=
    left_ne_zero_of_mul (hfac.symm ▸ hne)
  have hne_p : 1 + (RatFunc.X : RatFunc K) ^ p ≠ 0 :=
    right_ne_zero_of_mul (hfac.symm ▸ hne)
  have hmi : (1 - (RatFunc.X : RatFunc K) ^ p)⁻¹ =
      (1 + (RatFunc.X : RatFunc K) ^ p) * (1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹ := by
    apply mul_left_cancel₀ hne_m
    rw [mul_inv_cancel₀ hne_m, ← mul_assoc, hfac, mul_inv_cancel₀ hne]
  have hpi : (1 + (RatFunc.X : RatFunc K) ^ p)⁻¹ =
      (1 - (RatFunc.X : RatFunc K) ^ p) * (1 - (RatFunc.X : RatFunc K) ^ (2 * p))⁻¹ := by
    apply mul_left_cancel₀ hne_p
    rw [mul_inv_cancel₀ hne_p, ← mul_assoc, mul_comm (1 + _), hfac, mul_inv_cancel₀ hne]
  exact ⟨hm, hmi ▸ (Lring K A).mul_mem hp1 hinv2, hp1, hpi ▸ (Lring K A).mul_mem hm hinv2⟩

lemma prod_unit_mem_Lring {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p)
    (B0 : Finset ℕ) (hB0 : (B0 : Set ℕ) ⊆ A) (a b : ℕ → ℤ) :
    (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
        (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p)) ∈ Lring K A ∧
    (∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
        (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p))⁻¹ ∈ Lring K A := by
  have hzpow_mem : ∀ {x : RatFunc K} (hx : x ∈ Lring K A) (hxi : x⁻¹ ∈ Lring K A) (n : ℤ),
      x ^ n ∈ Lring K A := by
    intro x hx hxi n
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact (Lring K A).pow_mem hx m
    | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact (Lring K A).pow_mem hxi (m + 1)
  constructor
  · refine (Lring K A).prod_mem fun p hp => ?_
    obtain ⟨hm, hmi, hp1, hpi⟩ := factor_mem_Lring (K := K) (hB0 hp) (hA p (hB0 hp))
    exact (Lring K A).mul_mem (hzpow_mem hm hmi (a p)) (hzpow_mem hp1 hpi (b p))
  · rw [← Finset.prod_inv_distrib]
    refine (Lring K A).prod_mem fun p hp => ?_
    obtain ⟨hm, hmi, hp1, hpi⟩ := factor_mem_Lring (K := K) (hB0 hp) (hA p (hB0 hp))
    rw [mul_inv, ← zpow_neg, ← zpow_neg]
    exact (Lring K A).mul_mem (hzpow_mem hm hmi (-(a p))) (hzpow_mem hp1 hpi (-(b p)))

lemma unit_rigidity_set {K : Type} [Field K] [CharZero K] {A : Set ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p ∧ Odd p) {u : RatFunc K}
    (hu : u ∈ Dring K A) (hui : u⁻¹ ∈ Dring K A) (hu0 : u ≠ 0)
    (hcong : ∃ h ∈ Dring K A, u - 1 = (RatFunc.X : RatFunc K) ^ 3 * h) :
    ∃ (B0 : Finset ℕ) (a b : ℕ → ℤ), (B0 : Set ℕ) ⊆ A ∧
      u = ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
        (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p) := by
  classical
  obtain ⟨h, hhD, hheq⟩ := hcong
  obtain ⟨B1, hB1, hu1⟩ := Dring_exists_finset hu
  obtain ⟨B2, hB2, hui2⟩ := Dring_exists_finset hui
  obtain ⟨B3, hB3, hh3⟩ := Dring_exists_finset hhD
  let B0 := B1 ∪ B2 ∪ B3
  have hB0 : (B0 : Set ℕ) ⊆ A := by
    simp only [B0, Finset.coe_union, Set.union_subset_iff]
    exact ⟨⟨hB1, hB2⟩, hB3⟩
  have hu0' : u ∈ Dring K (B0 : Set ℕ) :=
    Dring_mono (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)) hu1
  have hui0' : u⁻¹ ∈ Dring K (B0 : Set ℕ) :=
    Dring_mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)) hui2
  have hh0' : h ∈ Dring K (B0 : Set ℕ) :=
    Dring_mono (Finset.coe_subset.mpr Finset.subset_union_right) hh3
  obtain ⟨a, b, hab⟩ :=
    (Conjectures.CenterManuscripts.PunctureUnitRigidity K B0 (fun p hp => hA p (hB0 hp)) u).mp
      ⟨hu0', hui0', hu0, h, hh0', hheq⟩
  exact ⟨B0, a, b, hB0, hab⟩

/-! ### Power series expansion of (1 - T^p)^a * (1 + T^p)^b mod T^(2*r) -/

def zOfAB (a b : ℤ) : ℤ := b - a

def wOfAB (a b : ℤ) : ℤ := ((b - a) ^ 2 - a - b) / 2

lemma two_dvd_zsq_sub (a b : ℤ) : (2 : ℤ) ∣ (b - a) ^ 2 - a - b := by
  have : (b - a) ^ 2 - a - b = b * (b - 1) + a * (a - 1) - 2 * a * b := by ring
  rw [this]
  have h1 : (2 : ℤ) ∣ b * (b - 1) := by
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h2 : (2 : ℤ) ∣ a * (a - 1) := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  exact dvd_sub (dvd_add h1 h2) ⟨a * b, by ring⟩

def aOfZW (z w : ℤ) : ℤ := (z ^ 2 - z) / 2 - w

def bOfZW (z w : ℤ) : ℤ := (z ^ 2 + z) / 2 - w

lemma zw_of_ab_inv (z w : ℤ) :
    zOfAB (aOfZW z w) (bOfZW z w) = z ∧ wOfAB (aOfZW z w) (bOfZW z w) = w := by
  have h1 : (2 : ℤ) ∣ z ^ 2 - z := by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h2 : (2 : ℤ) ∣ z ^ 2 + z := by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  have ha : aOfZW z w = q1 - w := by dsimp [aOfZW]; rw [hq1]; omega
  have hb : bOfZW z w = q2 - w := by dsimp [bOfZW]; rw [hq2]; omega
  have hq_sub : q2 - q1 = z := by omega
  have hq_add : q1 + q2 = z ^ 2 := by omega
  constructor
  · dsimp [zOfAB]; rw [ha, hb]; omega
  · dsimp [wOfAB]; rw [ha, hb]
    have hnum : (q2 - w - (q1 - w)) ^ 2 - (q1 - w) - (q2 - w) = 2 * w := by
      rw [show q2 - w - (q1 - w) = z by omega]; linarith
    rw [hnum]; omega

lemma jet_one_add_nilp3 {R : Type} [CommRing R] [Algebra ℚ R] {u : R} (hu3 : u ^ 3 = 0)
    (n : ℤ) :
    (∃ v : Rˣ, (v : R) = 1 + u ∧
      ((v ^ n : Rˣ) : R) = 1 + (n : R) * u + algebraMap ℚ R ((n * (n - 1) : ℤ) / 2) * u ^ 2) := by
  let v : Rˣ := {
    val := 1 + u
    inv := 1 - u + u ^ 2
    val_inv := by
      calc (1 + u) * (1 - u + u ^ 2) = 1 + u ^ 3 := by ring
        _ = 1 := by rw [hu3, add_zero]
    inv_val := by
      calc (1 - u + u ^ 2) * (1 + u) = 1 + u ^ 3 := by ring
        _ = 1 := by rw [hu3, add_zero]
  }
  refine ⟨v, rfl, ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change (1 + ((m : ℤ) : R) * u + algebraMap ℚ R (((m : ℤ) * ((m : ℤ) - 1) : ℤ) / 2) * u ^ 2) *
        (1 + u) = _
    have hq : algebraMap ℚ R ((((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) : ℤ) / 2) =
        algebraMap ℚ R (((m : ℤ) * ((m : ℤ) - 1) : ℤ) / 2) + ((m : ℤ) : R) := by
      rw [show ((m : ℤ) : R) = algebraMap ℚ R (m : ℚ) by simp, ← map_add]
      congr 1; push_cast; ring
    rw [Int.cast_add, Int.cast_one, hq]
    calc (1 + ((m : ℤ) : R) * u + algebraMap ℚ R (((m : ℤ) * ((m : ℤ) - 1) : ℤ) / 2) * u ^ 2) *
          (1 + u)
        = 1 + (((m : ℤ) : R) + 1) * u +
          (algebraMap ℚ R (((m : ℤ) * ((m : ℤ) - 1) : ℤ) / 2) + ((m : ℤ) : R)) * u ^ 2 +
          algebraMap ℚ R (((m : ℤ) * ((m : ℤ) - 1) : ℤ) / 2) * u ^ 3 := by ring
      _ = _ := by rw [hu3, mul_zero, add_zero]
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change (1 + ((-m : ℤ) : R) * u + algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2) * u ^ 2) *
        (1 - u + u ^ 2) = _
    have hq : algebraMap ℚ R ((((-m : ℤ) - 1) * (((-m : ℤ) - 1) - 1) : ℤ) / 2) =
        algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2) - ((-m : ℤ) : R) + 1 := by
      rw [show ((-m : ℤ) : R) = algebraMap ℚ R ((-m : ℤ) : ℚ) by simp,
        show (1 : R) = algebraMap ℚ R 1 by simp, ← map_sub, ← map_add]
      congr 1; push_cast; ring
    rw [Int.cast_sub, Int.cast_one, hq]
    have hu4 : u ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hu3, zero_mul]
    calc (1 + ((-m : ℤ) : R) * u +
            algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2) * u ^ 2) * (1 - u + u ^ 2)
        = 1 + (((-m : ℤ) : R) - 1) * u +
          (algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2) - ((-m : ℤ) : R) + 1) * u ^ 2 +
          ((-m : ℤ) - algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2)) * u ^ 3 +
          algebraMap ℚ R (((-m : ℤ) * ((-m : ℤ) - 1) : ℤ) / 2) * u ^ 4 := by ring
      _ = _ := by rw [hu3, hu4, mul_zero, mul_zero, add_zero, add_zero]

lemma jetMap_zpow {K : Type} [Field K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    {x : RatFunc K} (hx : x ∈ Dring K A) (hxi : x⁻¹ ∈ Dring K A) (hx0 : x ≠ 0) (n : ℤ)
    (v : (QJet K N)ˣ) (hv : (v : QJet K N) = jetMap K A hA N ⟨x, hx⟩) :
    ∃ hxn : x ^ n ∈ Dring K A, jetMap K A hA N ⟨x ^ n, hxn⟩ = ((v ^ n : (QJet K N)ˣ) : QJet K N) := by
  have hmem : ∀ m : ℤ, x ^ m ∈ Dring K A := fun m => by
    cases m with
    | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact (Dring K A).pow_mem hx k
    | negSucc k => rw [zpow_negSucc, ← inv_pow]; exact (Dring K A).pow_mem hxi (k + 1)
  refine ⟨hmem n, ?_⟩
  have hinv : jetMap K A hA N ⟨x⁻¹, hxi⟩ = ((v⁻¹ : (QJet K N)ˣ) : QJet K N) := by
    apply v.isUnit.mul_left_cancel
    rw [Units.mul_inv, hv, ← (jetMap K A hA N).map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hxi⟩ : Dring K A) = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    rw [h1, (jetMap K A hA N).map_one]
  induction n using Int.induction_on with
  | zero =>
    have h1 : (⟨x ^ (0 : ℤ), hmem 0⟩ : Dring K A) = 1 := Subtype.ext (zpow_zero x)
    rw [h1, (jetMap K A hA N).map_one, zpow_zero, Units.val_one]
  | succ m ih =>
    have h1 : (⟨x ^ ((m : ℤ) + 1), hmem ((m : ℤ) + 1)⟩ : Dring K A) =
        ⟨x ^ (m : ℤ), hmem (m : ℤ)⟩ * ⟨x, hx⟩ := Subtype.ext (zpow_add_one₀ hx0 (m : ℤ))
    rw [h1, (jetMap K A hA N).map_mul, ih, ← hv, zpow_add_one, Units.val_mul]
  | pred m ih =>
    have h1 : (⟨x ^ ((-m : ℤ) - 1), hmem ((-m : ℤ) - 1)⟩ : Dring K A) =
        ⟨x ^ (-m : ℤ), hmem (-m : ℤ)⟩ * ⟨x⁻¹, hxi⟩ := Subtype.ext (zpow_sub_one₀ hx0 (-m : ℤ))
    rw [h1, (jetMap K A hA N).map_mul, ih, hinv, zpow_sub_one, Units.val_mul]

lemma jetMap_factor_gt {K : Type} [Field K] [CharZero K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    {p : ℕ} (hpA : p ∈ A) (hpN : N ≤ p) (a b : ℤ) :
    ∃ hmem : (1 - (RatFunc.X : RatFunc K) ^ p) ^ a * (1 + (RatFunc.X : RatFunc K) ^ p) ^ b ∈ Dring K A,
      jetMap K A hA N ⟨_, hmem⟩ = 1 := by
  have hp0 : 0 < p := hA p hpA
  obtain ⟨hm, hmi, hp1, hpi⟩ := factor_mem_Lring (K := K) hpA hp0
  have hmD : (1 - (RatFunc.X : RatFunc K) ^ p) ∈ Dring K A := Lring_le_Dring K A hm
  have hmiD : (1 - (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Dring K A := Lring_le_Dring K A hmi
  have hpD : (1 + (RatFunc.X : RatFunc K) ^ p) ∈ Dring K A := Lring_le_Dring K A hp1
  have hpiD : (1 + (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Dring K A := Lring_le_Dring K A hpi
  have hfac : (1 - (RatFunc.X : RatFunc K) ^ p) * (1 + (RatFunc.X : RatFunc K) ^ p) =
      1 - (RatFunc.X : RatFunc K) ^ (2 * p) := by rw [mul_comm 2 p, pow_mul]; ring
  have hne : 1 - (RatFunc.X : RatFunc K) ^ (2 * p) ≠ 0 := one_sub_T_pow_ne_zero K (by omega)
  have hjm : jetMap K A hA N ⟨1 - RatFunc.X ^ p, hmD⟩ = 1 := by
    have hpoly : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ p) = 1 - (RatFunc.X : RatFunc K) ^ p := by
      rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have h1 := jetMap_poly hA N (1 - Polynomial.X ^ p) (hpoly.symm ▸ hmD)
    have h2 : (⟨1 - RatFunc.X ^ p, hmD⟩ : Dring K A) = ⟨algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ p), hpoly.symm ▸ hmD⟩ :=
      Subtype.ext hpoly.symm
    rw [h2, h1, map_sub, map_one, mkJ_X_pow_eq_zero K N hpN, sub_zero]
  have hjp : jetMap K A hA N ⟨1 + RatFunc.X ^ p, hpD⟩ = 1 := by
    have hpoly : algebraMap K[X] (RatFunc K) (1 + Polynomial.X ^ p) = 1 + (RatFunc.X : RatFunc K) ^ p := by
      rw [map_add, map_one, map_pow, RatFunc.algebraMap_X]
    have h1 := jetMap_poly hA N (1 + Polynomial.X ^ p) (hpoly.symm ▸ hpD)
    have h2 : (⟨1 + RatFunc.X ^ p, hpD⟩ : Dring K A) = ⟨algebraMap K[X] (RatFunc K) (1 + Polynomial.X ^ p), hpoly.symm ▸ hpD⟩ :=
      Subtype.ext hpoly.symm
    rw [h2, h1, map_add, map_one, mkJ_X_pow_eq_zero K N hpN, add_zero]
  obtain ⟨hma, hjma⟩ := jetMap_zpow hA N hmD hmiD (left_ne_zero_of_mul (hfac.symm ▸ hne)) a 1 (by simp [hjm])
  obtain ⟨hpb, hjpb⟩ := jetMap_zpow hA N hpD hpiD (right_ne_zero_of_mul (hfac.symm ▸ hne)) b 1 (by simp [hjp])
  refine ⟨(Dring K A).mul_mem hma hpb, ?_⟩
  have heq : (⟨_, (Dring K A).mul_mem hma hpb⟩ : Dring K A) = ⟨_, hma⟩ * ⟨_, hpb⟩ := rfl
  rw [heq, (jetMap K A hA N).map_mul, hjma, hjpb, one_zpow, one_zpow, Units.val_one, mul_one]

lemma jetMap_factor_mid {K : Type} [Field K] [CharZero K] {A : Set ℕ} (hA : ∀ p ∈ A, 0 < p) (N : ℕ)
    {p : ℕ} (hpA : p ∈ A) (hp3 : N ≤ 3 * p) (a b : ℤ) :
    ∃ hmem : (1 - (RatFunc.X : RatFunc K) ^ p) ^ a * (1 + (RatFunc.X : RatFunc K) ^ p) ^ b ∈ Dring K A,
      jetMap K A hA N ⟨_, hmem⟩ =
        mkJ K N (1 + Polynomial.C (zOfAB a b : K) * Polynomial.X ^ p +
          Polynomial.C (wOfAB a b : K) * Polynomial.X ^ (2 * p)) := by
  have hp0 : 0 < p := hA p hpA
  obtain ⟨hm, hmi, hp1, hpi⟩ := factor_mem_Lring (K := K) hpA hp0
  have hmD : (1 - (RatFunc.X : RatFunc K) ^ p) ∈ Dring K A := Lring_le_Dring K A hm
  have hmiD : (1 - (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Dring K A := Lring_le_Dring K A hmi
  have hpD : (1 + (RatFunc.X : RatFunc K) ^ p) ∈ Dring K A := Lring_le_Dring K A hp1
  have hpiD : (1 + (RatFunc.X : RatFunc K) ^ p)⁻¹ ∈ Dring K A := Lring_le_Dring K A hpi
  have hfac : (1 - (RatFunc.X : RatFunc K) ^ p) * (1 + (RatFunc.X : RatFunc K) ^ p) =
      1 - (RatFunc.X : RatFunc K) ^ (2 * p) := by rw [mul_comm 2 p, pow_mul]; ring
  have hne : 1 - (RatFunc.X : RatFunc K) ^ (2 * p) ≠ 0 := one_sub_T_pow_ne_zero K (by omega)
  let _ : Algebra ℚ (QJet K N) := ((mkJ K N).comp (Polynomial.C.comp (algebraMap ℚ K))).toAlgebra
  set u : QJet K N := mkJ K N (Polynomial.X ^ p)
  have hu3 : u ^ 3 = 0 := by
    dsimp [u]; rw [← map_pow, ← pow_mul, mul_comm p 3]; exact mkJ_X_pow_eq_zero K N hp3
  have hnu3 : (-u) ^ 3 = 0 := by
    calc (-u) ^ 3 = -(u ^ 3) := by ring
      _ = 0 := by rw [hu3, neg_zero]
  obtain ⟨vm, hvm_val, hvm_pow⟩ := jet_one_add_nilp3 hnu3 a
  obtain ⟨vp, hvp_val, hvp_pow⟩ := jet_one_add_nilp3 hu3 b
  have hjm : (vm : QJet K N) = jetMap K A hA N ⟨1 - RatFunc.X ^ p, hmD⟩ := by
    have hpoly : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ p) = 1 - (RatFunc.X : RatFunc K) ^ p := by
      rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have h1 := jetMap_poly hA N (1 - Polynomial.X ^ p) (hpoly.symm ▸ hmD)
    have h2 : (⟨1 - RatFunc.X ^ p, hmD⟩ : Dring K A) = ⟨algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ p), hpoly.symm ▸ hmD⟩ :=
      Subtype.ext hpoly.symm
    rw [h2, h1, map_sub, map_one, hvm_val]; dsimp [u]; ring
  have hjp : (vp : QJet K N) = jetMap K A hA N ⟨1 + RatFunc.X ^ p, hpD⟩ := by
    have hpoly : algebraMap K[X] (RatFunc K) (1 + Polynomial.X ^ p) = 1 + (RatFunc.X : RatFunc K) ^ p := by
      rw [map_add, map_one, map_pow, RatFunc.algebraMap_X]
    have h1 := jetMap_poly hA N (1 + Polynomial.X ^ p) (hpoly.symm ▸ hpD)
    have h2 : (⟨1 + RatFunc.X ^ p, hpD⟩ : Dring K A) = ⟨algebraMap K[X] (RatFunc K) (1 + Polynomial.X ^ p), hpoly.symm ▸ hpD⟩ :=
      Subtype.ext hpoly.symm
    rw [h2, h1, map_add, map_one, hvp_val]
  obtain ⟨hma, hjma⟩ := jetMap_zpow hA N hmD hmiD (left_ne_zero_of_mul (hfac.symm ▸ hne)) a vm hjm
  obtain ⟨hpb, hjpb⟩ := jetMap_zpow hA N hpD hpiD (right_ne_zero_of_mul (hfac.symm ▸ hne)) b vp hjp
  refine ⟨(Dring K A).mul_mem hma hpb, ?_⟩
  have heq : (⟨_, (Dring K A).mul_mem hma hpb⟩ : Dring K A) = ⟨_, hma⟩ * ⟨_, hpb⟩ := rfl
  rw [heq, (jetMap K A hA N).map_mul, hjma, hjpb, hvm_pow, hvp_pow]
  have hu4 : u ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hu3, zero_mul]
  have hneg_sq : (-u) ^ 2 = u ^ 2 := by ring
  have hw_rat : algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) +
      algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ)) - (a : QJet K N) * (b : QJet K N) =
      mkJ K N (Polynomial.C (wOfAB a b : K)) := by
    obtain ⟨qw, hqw⟩ := two_dvd_zsq_sub a b
    have hw_eq : wOfAB a b = qw := by dsimp [wOfAB]; rw [hqw]; omega
    rw [hw_eq]
    have hcast : ∀ z : ℤ, (z : QJet K N) = algebraMap ℚ (QJet K N) (z : ℚ) := fun z => by
      change (z : QJet K N) = mkJ K N (Polynomial.C (algebraMap ℚ K (z : ℚ)))
      rw [map_intCast, map_intCast, map_intCast]
    rw [hcast a, hcast b, ← map_mul, ← map_add, ← map_sub]
    change mkJ K N (Polynomial.C (algebraMap ℚ K _)) = mkJ K N (Polynomial.C (qw : K))
    congr 2
    have hq_eq : (((a * (a - 1) : ℤ) : ℚ) / 2) + (((b * (b - 1) : ℤ) : ℚ) / 2) - (a : ℚ) * (b : ℚ) =
        (qw : ℚ) := by
      have hqwQ : ((b : ℚ) - (a : ℚ)) ^ 2 - (a : ℚ) - (b : ℚ) = 2 * (qw : ℚ) := by exact_mod_cast hqw
      push_cast; linarith
    rw [hq_eq, map_intCast]
  have hz_eq : ((b : QJet K N) - (a : QJet K N)) = mkJ K N (Polynomial.C (zOfAB a b : K)) := by
    dsimp [zOfAB]; rw [Int.cast_sub, map_sub, map_intCast, map_intCast, map_sub, map_intCast, map_intCast]
  rw [hneg_sq]
  have hmul_id : (1 + (a : QJet K N) * (-u) +
        algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) * u ^ 2) *
      (1 + (b : QJet K N) * u +
        algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ)) * u ^ 2) =
      1 + ((b : QJet K N) - (a : QJet K N)) * u +
        (algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) +
         algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ)) -
         (a : QJet K N) * (b : QJet K N)) * u ^ 2 := by
    have hcalc : (1 + (a : QJet K N) * (-u) +
          algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) * u ^ 2) *
        (1 + (b : QJet K N) * u +
          algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ)) * u ^ 2) =
        1 + ((b : QJet K N) - (a : QJet K N)) * u +
          (algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) +
           algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ)) -
           (a : QJet K N) * (b : QJet K N)) * u ^ 2 +
          ((b : QJet K N) * algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) -
           (a : QJet K N) * algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ))) * u ^ 3 +
          (algebraMap ℚ (QJet K N) (((a * (a - 1) : ℤ) / 2 : ℚ)) *
           algebraMap ℚ (QJet K N) (((b * (b - 1) : ℤ) / 2 : ℚ))) * u ^ 4 := by ring
    rw [hcalc, hu3, hu4, mul_zero, mul_zero, add_zero, add_zero]
  rw [hmul_id, hz_eq, hw_rat]
  have hu2 : u ^ 2 = mkJ K N (Polynomial.X ^ (2 * p)) := by
    dsimp [u]; rw [← map_pow, ← pow_mul, mul_comm p 2]
  rw [hu2]
  simp only [map_add, map_one, map_mul, u]

lemma prod_jet_expand {K : Type} [Field K] [CharZero K] {N : ℕ} (S : Finset ℕ)
    (hS3 : ∀ p1 ∈ S, ∀ p2 ∈ S, ∀ p3 ∈ S, N ≤ p1 + p2 + p3) (z w : ℕ → ℤ) :
    (∏ p ∈ S, mkJ K N (1 + Polynomial.C (z p : K) * Polynomial.X ^ p +
        Polynomial.C (w p : K) * Polynomial.X ^ (2 * p))) =
      mkJ K N (1 + (∑ p ∈ S, Polynomial.C (z p : K) * Polynomial.X ^ p) +
        (∑ p ∈ S, Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) +
        Polynomial.C (2 : K)⁻¹ *
          ∑ xy ∈ S.offDiag, Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p0 S hp0 ih =>
    have hS3' : ∀ p1 ∈ S, ∀ p2 ∈ S, ∀ p3 ∈ S, N ≤ p1 + p2 + p3 :=
      fun p1 h1 p2 h2 p3 h3 => hS3 p1 (Finset.mem_insert_of_mem h1)
        p2 (Finset.mem_insert_of_mem h2) p3 (Finset.mem_insert_of_mem h3)
    have hkill : ∀ {d : ℕ} (c : K), N ≤ d → mkJ K N (Polynomial.C c * Polynomial.X ^ d) = 0 := by
      intro d c hd; rw [map_mul, mkJ_X_pow_eq_zero K N hd, mul_zero]
    rw [Finset.prod_insert hp0, ih hS3', ← map_mul]
    set L1 : K[X] := ∑ p ∈ S, Polynomial.C (z p : K) * Polynomial.X ^ p
    set W1 : K[X] := ∑ p ∈ S, Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)
    set Q1 : K[X] := ∑ xy ∈ S.offDiag, Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)
    have hzero1 : mkJ K N ((Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * W1) = 0 := by
      dsimp [W1]; rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [show (Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * (Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) =
          Polynomial.C ((z p0 : K) * (w p : K)) * Polynomial.X ^ (p0 + 2 * p) by
            rw [C_mul, pow_add]; ring]
      exact hkill _ (by have := hS3 p0 (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) p (Finset.mem_insert_of_mem hp); omega)
    have hzero2 : mkJ K N ((Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * (Polynomial.C (2 : K)⁻¹ * Q1)) = 0 := by
      dsimp [Q1]; rw [Finset.mul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      rw [Finset.mem_offDiag] at hxy
      rw [show (Polynomial.C (z p0 : K) * Polynomial.X ^ p0) *
          (Polynomial.C (2 : K)⁻¹ * (Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2))) =
          Polynomial.C ((z p0 : K) * (2 : K)⁻¹ * ((z xy.1 : K) * (z xy.2 : K))) * Polynomial.X ^ (p0 + (xy.1 + xy.2)) by
            simp only [C_mul, pow_add]; ring]
      exact hkill _ (by have := hS3 p0 (Finset.mem_insert_self _ _) xy.1 (Finset.mem_insert_of_mem hxy.1) xy.2 (Finset.mem_insert_of_mem hxy.2.1); omega)
    have hzero3 : mkJ K N ((Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * L1) = 0 := by
      dsimp [L1]; rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [show (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * (Polynomial.C (z p : K) * Polynomial.X ^ p) =
          Polynomial.C ((w p0 : K) * (z p : K)) * Polynomial.X ^ (2 * p0 + p) by
            rw [C_mul, pow_add]; ring]
      exact hkill _ (by have := hS3 p0 (Finset.mem_insert_self _ _) p0 (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp); omega)
    have hzero4 : mkJ K N ((Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * W1) = 0 := by
      dsimp [W1]; rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [show (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * (Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) =
          Polynomial.C ((w p0 : K) * (w p : K)) * Polynomial.X ^ (2 * p0 + 2 * p) by
            rw [C_mul, pow_add]; ring]
      exact hkill _ (by have := hS3 p0 (Finset.mem_insert_self _ _) p0 (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp); omega)
    have hzero5 : mkJ K N ((Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * (Polynomial.C (2 : K)⁻¹ * Q1)) = 0 := by
      dsimp [Q1]; rw [Finset.mul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      rw [Finset.mem_offDiag] at hxy
      rw [show (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) *
          (Polynomial.C (2 : K)⁻¹ * (Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2))) =
          Polynomial.C ((w p0 : K) * (2 : K)⁻¹ * ((z xy.1 : K) * (z xy.2 : K))) * Polynomial.X ^ (2 * p0 + (xy.1 + xy.2)) by
            simp only [C_mul, pow_add]; ring]
      exact hkill _ (by have := hS3 p0 (Finset.mem_insert_self _ _) xy.1 (Finset.mem_insert_of_mem hxy.1) xy.2 (Finset.mem_insert_of_mem hxy.2.1); omega)
    have hexpand : (1 + Polynomial.C (z p0 : K) * Polynomial.X ^ p0 +
          Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) *
        (1 + L1 + W1 + Polynomial.C (2 : K)⁻¹ * Q1) =
        (1 + (Polynomial.C (z p0 : K) * Polynomial.X ^ p0 + L1) +
          (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0) + W1) +
          (Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1 + Polynomial.C (2 : K)⁻¹ * Q1)) +
        ((Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * W1 +
         (Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * (Polynomial.C (2 : K)⁻¹ * Q1) +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * L1 +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * W1 +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * (Polynomial.C (2 : K)⁻¹ * Q1)) := by
      ring
    have hzero_all : mkJ K N
        ((Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * W1 +
         (Polynomial.C (z p0 : K) * Polynomial.X ^ p0) * (Polynomial.C (2 : K)⁻¹ * Q1) +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * L1 +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * W1 +
         (Polynomial.C (w p0 : K) * Polynomial.X ^ (2 * p0)) * (Polynomial.C (2 : K)⁻¹ * Q1)) = 0 := by
      simp only [map_add, hzero1, hzero2, hzero3, hzero4, hzero5, add_zero]
    rw [hexpand, map_add, hzero_all, add_zero]
    congr 1
    rw [Finset.sum_insert hp0, Finset.sum_insert hp0]
    have hoff : (∑ xy ∈ (insert p0 S).offDiag,
          Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) =
        Q1 + 2 * (Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1) := by
      have hset : (insert p0 S).offDiag =
          S.offDiag ∪ (S.image (fun p => (p0, p)) ∪ S.image (fun p => (p, p0))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨rfl | ha, rfl | hb, hne⟩
          · exact (hne rfl).elim
          · exact Or.inr (Or.inl ⟨b, hb, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩)
          · exact Or.inl ⟨ha, hb, hne⟩
        · rintro (⟨ha, hb, hne⟩ | ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
          · exact ⟨Or.inr ha, Or.inr hb, hne⟩
          · exact ⟨Or.inl rfl, Or.inr hp, fun h => hp0 (h ▸ hp)⟩
          · exact ⟨Or.inr hp, Or.inl rfl, fun h => hp0 (h.symm ▸ hp)⟩
      have hd1 : Disjoint S.offDiag (S.image (fun p => (p0, p)) ∪ S.image (fun p => (p, p0))) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        rw [Finset.mem_offDiag] at h1
        simp only [Finset.mem_union, Finset.mem_image] at h2
        rcases h2 with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
        · exact hp0 h1.1
        · exact hp0 h1.2.1
      have hd2 : Disjoint (S.image (fun p => (p0, p))) (S.image (fun p => (p, p0))) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨p1, hp1, rfl⟩ := h1; obtain ⟨p2, hp2, h2⟩ := h2
        have hf : p2 = p0 := congrArg Prod.fst h2
        exact hp0 (hf ▸ hp2)
      rw [hset, Finset.sum_union hd1, Finset.sum_union hd2,
        Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h),
        Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hL : (∑ p ∈ S, Polynomial.C ((z p0 : K) * (z p : K)) * Polynomial.X ^ (p0 + p)) =
          Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1 := by
        dsimp [L1]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [C_mul, pow_add]; ring
      have hR : (∑ p ∈ S, Polynomial.C ((z p : K) * (z p0 : K)) * Polynomial.X ^ (p + p0)) =
          Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1 := by
        dsimp [L1]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [C_mul, pow_add]; ring
      rw [hL, hR]; dsimp [Q1]; ring
    rw [hoff, mul_add]
    have h2inv : Polynomial.C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
      rw [← map_ofNat (Polynomial.C : K →+* K[X]) 2, ← C_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hterm : Polynomial.C (2 : K)⁻¹ * (2 * (Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1)) =
        Polynomial.C (z p0 : K) * Polynomial.X ^ p0 * L1 := by
      rw [← mul_assoc, h2inv, one_mul]
    rw [hterm]; ring

lemma jetMap_unit_prod_expand {K : Type} [Field K] [CharZero K] {A : Set ℕ}
    (hA : ∀ p ∈ A, 0 < p) {r : ℕ} {Bsmall B0 : Finset ℕ}
    (hB0A : (B0 : Set ℕ) ⊆ A) (_hBsA : (Bsmall : Set ℕ) ⊆ A)
    (hBs_lo : ∀ p ∈ Bsmall, 4 * r < 5 * p)
    (hB0_split : ∀ p ∈ B0, p ∉ Bsmall → 2 * r < p)
    (a b : ℕ → ℤ) :
    let u : RatFunc K := ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
      (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p)
    ∃ huD : u ∈ Dring K A,
      let z : ℕ → ℤ := fun p => if p ∈ B0 then zOfAB (a p) (b p) else 0
      let w : ℕ → ℤ := fun p => if p ∈ B0 then wOfAB (a p) (b p) else 0
      jetMap K A hA (2 * r) ⟨u, huD⟩ =
        mkJ K (2 * r) (1 + (∑ p ∈ Bsmall, Polynomial.C (z p : K) * Polynomial.X ^ p) +
          (∑ p ∈ Bsmall, Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) +
          Polynomial.C (2 : K)⁻¹ *
            ∑ xy ∈ Bsmall.offDiag, Polynomial.C ((z xy.1 : K) * (z xy.2 : K)) * Polynomial.X ^ (xy.1 + xy.2)) := by
  classical
  intro u
  have huL := (prod_unit_mem_Lring (K := K) hA B0 hB0A a b).1
  have huD : u ∈ Dring K A := Lring_le_Dring K A huL
  refine ⟨huD, ?_⟩
  intro z w
  have hfac_mem : ∀ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
      (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p) ∈ Dring K A := by
    intro p hp
    have hL := (prod_unit_mem_Lring (K := K) hA {p} (by simpa using hB0A hp) a b).1
    simpa using Lring_le_Dring K A hL
  have hprod_eval : jetMap K A hA (2 * r) ⟨u, huD⟩ =
      ∏ p ∈ Bsmall, mkJ K (2 * r) (1 + Polynomial.C (z p : K) * Polynomial.X ^ p +
        Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) := by
    let F : ℕ → QJet K (2 * r) := fun p =>
      if hp : p ∈ B0 then jetMap K A hA (2 * r) ⟨_, hfac_mem p hp⟩ else 1
    have hstep1 : jetMap K A hA (2 * r) ⟨u, huD⟩ = ∏ p ∈ B0, F p := by
      have heq : (⟨u, huD⟩ : Dring K A) = ∏ p ∈ B0.attach, ⟨_, hfac_mem p.val p.property⟩ := by
        apply Subtype.ext
        change u = (Dring K A).val (∏ p ∈ B0.attach, ⟨_, hfac_mem p.val p.property⟩)
        rw [map_prod]; dsimp [u]; exact (Finset.prod_attach B0 _).symm
      rw [heq, map_prod]
      have h1 : (∏ p ∈ B0.attach, jetMap K A hA (2 * r) ⟨_, hfac_mem p.val p.property⟩) =
          ∏ p ∈ B0.attach, F p.val :=
        Finset.prod_congr rfl fun p _ => by simp only [F, p.property, ↓reduceDIte]
      rw [h1, Finset.prod_attach]
    rw [hstep1]
    have hstep2 : (∏ p ∈ B0, F p) = ∏ p ∈ B0 ∩ Bsmall, F p := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hpB0 hpNot
      have hpNotS : p ∉ Bsmall := fun hs => hpNot (Finset.mem_inter.mpr ⟨hpB0, hs⟩)
      have hgt : 2 * r < p := hB0_split p hpB0 hpNotS
      simp only [F, hpB0, ↓reduceDIte]
      obtain ⟨hmem, h1⟩ := jetMap_factor_gt (K := K) hA (2 * r) (hB0A hpB0) hgt.le (a p) (b p)
      exact h1
    rw [hstep2]
    have hstep3 : (∏ p ∈ B0 ∩ Bsmall, F p) =
        ∏ p ∈ B0 ∩ Bsmall, mkJ K (2 * r) (1 + Polynomial.C (z p : K) * Polynomial.X ^ p +
          Polynomial.C (w p : K) * Polynomial.X ^ (2 * p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpB0 := (Finset.mem_inter.mp hp).1
      have hpS := (Finset.mem_inter.mp hp).2
      simp only [F, z, w, hpB0, ↓reduceDIte, ↓reduceIte]
      have h3p : 2 * r ≤ 3 * p := by have := hBs_lo p hpS; omega
      obtain ⟨hmem, h1⟩ := jetMap_factor_mid (K := K) hA (2 * r) (hB0A hpB0) h3p (a p) (b p)
      exact h1
    rw [hstep3]
    apply Finset.prod_subset Finset.inter_subset_right
    intro p hpS hpNot
    have hpNotB0 : p ∉ B0 := fun h => hpNot (Finset.mem_inter.mpr ⟨h, hpS⟩)
    simp only [z, w, hpNotB0, ↓reduceIte]; simp
  rw [hprod_eval]
  exact prod_jet_expand Bsmall (fun p1 h1 p2 h2 p3 h3 => by
    have := hBs_lo p1 h1; have := hBs_lo p2 h2; have := hBs_lo p3 h3; omega) z w

end

end Punc
