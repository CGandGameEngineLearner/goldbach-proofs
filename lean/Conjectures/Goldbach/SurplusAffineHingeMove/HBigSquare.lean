import Conjectures.Goldbach.SurplusAffineHingeMove.HPDefs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals

namespace NianAffineMove
open Finset Filter
open scoped Classical
noncomputable section

private lemma tail_invSq {J M : ℕ} (hj : 1 ≤ J) :
    (∑ k ∈ Ioc J M, 1/(k:ℝ)^2) ≤ 1/(J:ℝ) := by
  by_cases h : M ≤ J
  · rw [Ioc_eq_empty_of_le h, sum_empty]; positivity
  have h0 : J ≤ M := by omega
  suffices main : (∑ k ∈ Ioc J M, 1/(k:ℝ)^2) ≤ 1/(J:ℝ) - 1/(M:ℝ) by
    exact main.trans (sub_le_self _ (by positivity))
  clear h
  induction M, h0 using Nat.le_induction with
  | base => simp
  | succ M hm ih =>
    have he : Ioc J (M+1) = insert (M+1) (Ioc J M) := by
      ext x
      simp only [mem_insert,mem_Ioc]
      omega
    rw [he,sum_insert (by simp)]
    have hp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have hsub : 1/((M:ℝ)+1)^2 ≤ 1/(M:ℝ) - 1/((M:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith only [hsub,ih]

private lemma card_dvd (M a : ℕ) (ha : 0 < a) :
    (((Icc 1 M).filter (fun m => a ∣ m)).card:ℝ) ≤ (M:ℝ)/a := by
  let A := (Icc 1 M).filter (fun m => a ∣ m)
  have hq : A.card ≤ (Icc 1 (M/a)).card := by
    refine card_le_card_of_injOn (fun m => m/a) ?_ ?_
    · intro m hm
      obtain ⟨h,hd⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h).1 hd) ha,
        Nat.div_le_div_right (mem_Icc.mp h).2⟩
    · intro m hm n hn h
      calc
        m = m/a*a := (Nat.div_mul_cancel (mem_filter.mp hm).2).symm
        _ = n/a*a := congrArg (· * a) h
        _ = n := Nat.div_mul_cancel (mem_filter.mp hn).2
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hq
  rw [le_div_iff₀ (by exact_mod_cast ha : (0:ℝ)<a)]
  exact_mod_cast (Nat.le_div_iff_mul_le ha).mp hq

lemma rep_sq {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, k^2 ∣ m ∧ rep m ≤ k^2 := by
  obtain ⟨a,k,ha,hk,hk',hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hdiv : a ∣ m := ⟨k^2,by rw [mul_comm];exact hk'.symm⟩
  have har : a ≤ rad m := by
    have hs' : a.primeFactors ⊆ m.primeFactors :=
      Nat.primeFactors_mono hdiv (by omega)
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ rad m := Nat.le_of_dvd (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
        (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hs')
  refine ⟨k,⟨a,hk'.symm⟩,?_⟩
  have hrad : 0 < rad m := lt_of_lt_of_le ha har
  unfold rep
  refine Nat.le_of_mul_le_mul_right ?_ hrad
  exact (Nat.div_mul_le_self m (rad m)).trans (hk'.symm.le.trans (Nat.mul_le_mul_left (k^2) har))

private lemma sq_cover (J M : ℕ) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ M ∧ J^2 < rep m) :
    A ⊆ (Ioc J M).biUnion (fun k => (Icc 1 M).filter (fun m => k^2 ∣ m)) := by
  intro m hm
  obtain ⟨h1,h2,h3⟩ := hA m hm
  obtain ⟨k,hk,hk'⟩ := rep_sq h1
  have hjk : J < k := lt_of_not_ge fun h => h3.not_ge (hk'.trans (Nat.pow_le_pow_left h 2))
  have hk1 : k ∣ k^2 := dvd_pow_self k (by decide : 2 ≠ 0)
  have hkm : k ≤ M := (Nat.le_of_dvd h1 (hk1.trans hk)).trans h2
  refine mem_biUnion.mpr ⟨k,mem_Ioc.mpr ⟨hjk,hkm⟩,?_⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hk⟩

private lemma sq_cover_card (J M : ℕ) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ M ∧ J^2 < rep m) :
    A.card ≤ ∑ k ∈ Ioc J M, ((Icc 1 M).filter (fun m => k^2 ∣ m)).card := by
  refine le_trans (card_le_card (sq_cover J M A hA)) ?_
  exact card_biUnion_le

private lemma sq_card_est (J M : ℕ) (hj : 1 ≤ J) :
    (∑ k ∈ Ioc J M, (((Icc 1 M).filter (fun m => k^2 ∣ m)).card:ℝ)) ≤ (M:ℝ) / (J:ℝ) := by
  calc
    _ ≤ ∑ k ∈ Ioc J M, (M:ℝ) * (1/(k:ℝ)^2) := by
      refine sum_le_sum fun k h => ?_
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le J) (mem_Ioc.mp h).1
      rw [mul_one_div,← Nat.cast_pow]
      exact card_dvd M (k^2) (pow_pos hk _)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (M:ℝ) (J:ℝ)]
      exact mul_le_mul_of_nonneg_left (tail_invSq (M:=M) hj) (Nat.cast_nonneg _)

lemma large_square_count (J M : ℕ) (hj : 1 ≤ J) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ M ∧ J^2 < rep m) :
    (A.card : ℝ) ≤ (M:ℝ) / (J:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (sq_cover_card J M A hA)
  rw [Nat.cast_sum] at h
  exact h.trans (sq_card_est J M hj)
end
end NianAffineMove
