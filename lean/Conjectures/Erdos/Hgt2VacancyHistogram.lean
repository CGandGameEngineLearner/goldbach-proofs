import Mathlib

/- Source: goldbach.tech Erdős desk, L-erdos-hgt2-vacancy-histogram.
   We sum over samples first and apply binomial inversion to their missed
   label sets. The alternating identity and choose_mul are from Mathlib. -/

open Finset

private lemma vacancy_kernel (n a : ℕ) :
    (∑ k ∈ range (n+1), n.choose k • ((-1 : ℤ)^(k-a) * k.choose a)) =
      if n = a then 1 else 0 := by
  by_cases h : n < a
  · rw [if_neg h.ne]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [Nat.choose_eq_zero_of_lt (show k < a by omega), Nat.cast_zero, mul_zero, smul_zero]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.add_assoc, sum_range_add]
  have h0 : (∑ k ∈ range a, (a+r).choose k • ((-1 : ℤ)^(k-a) * k.choose a)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk), Nat.cast_zero, mul_zero, smul_zero]
  rw [h0, zero_add]
  calc
    _ = ((a+r).choose a : ℤ) * ∑ k ∈ range (r+1), (-1:ℤ)^k * r.choose k := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have c := Nat.choose_mul (n := a+r) (Nat.le_add_right a k)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at c
      rw [nsmul_eq_mul, Nat.add_sub_cancel_left]
      have ce : (((a+r).choose (a+k) : ℤ) * (a+k).choose a) =
          ((a+r).choose a : ℤ) * r.choose k := by exact_mod_cast c
      linear_combination (-1:ℤ)^k * ce
    _ = _ := by
      rw [Int.alternating_sum_range_choose]
      by_cases hr : r = 0
      · subst r; simp
      · simp [hr]

theorem Conjectures.Erdos.Hgt2VacancyHistogram : (∀ (V I : Type) [DecidableEq V] (W B : Finset V) (J : Finset I)
  (F : I → Finset V) (m a : ℕ),
  let missed := fun X : Finset V => (J.filter (fun i => Disjoint (F i) X)).card
  ((((W.powersetCard m).filter (fun X => Disjoint B X ∧ missed X = a)).card : ℤ)) =
    ∑ T ∈ J.powerset, (-1:ℤ)^(T.card-a) * T.card.choose a *
      (W \ (B ∪ T.biUnion F)).card.choose m) := by
  classical
  intro V I inst W B J F m a missed
  let wt := fun T : Finset I => (-1:ℤ)^(T.card-a) * T.card.choose a
  have count (X : Finset V) :
      (if Disjoint B X ∧ missed X = a then 1 else 0 : ℤ) =
      ∑ T ∈ J.powerset, wt T * (if Disjoint (B ∪ T.biUnion F) X then 1 else 0) := by
    by_cases hb : Disjoint B X
    · let S := J.filter fun i => Disjoint (F i) X
      have eq : J.powerset.filter (fun T => Disjoint (B ∪ T.biUnion F) X) = S.powerset := by
        ext T
        simp only [mem_filter, mem_powerset, disjoint_union_left, hb, true_and,
          disjoint_biUnion_left]
        constructor
        · rintro ⟨ht,hf⟩ i hi
          exact mem_filter.mpr ⟨ht hi, hf i hi⟩
        · intro h
          exact ⟨fun i hi => (mem_filter.mp (h hi)).1, fun i hi => (mem_filter.mp (h hi)).2⟩
      simp only [hb, true_and, mul_ite, mul_one, mul_zero, ← sum_filter, eq]
      change (if S.card = a then 1 else 0 : ℤ) = ∑ T ∈ S.powerset, wt T
      rw [sum_powerset_apply_card (fun k => (-1:ℤ)^(k-a) * k.choose a)]
      exact (vacancy_kernel _ _).symm
    · simp [disjoint_union_left, hb]
  rw [← sum_boole]
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have eq : (W.powersetCard m).filter (fun X => Disjoint (B ∪ T.biUnion F) X) =
      (W \ (B ∪ T.biUnion F)).powersetCard m := by
    ext X
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    rw [disjoint_comm]
    tauto
  rw [← Finset.mul_sum, sum_boole, eq, card_powersetCard]
