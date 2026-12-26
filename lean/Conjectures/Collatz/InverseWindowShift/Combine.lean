import Conjectures.Collatz.InverseWindowShift.Median

namespace IWIN
open Finset

variable {m p : ℕ} {C S : Finset ℕ}

private theorem average (hp : 0 < p) (C : Finset ℕ)
    {a : Fin p → ℕ} (ha : sep m a) :
    ∃ i, ((win m (a i) C).card:ℝ) ≤ (C.card:ℝ)/p := by
  have hp' : (0:ℝ) < p := by positivity
  have hsum : ∑ i, ((win m (a i) C).card:ℝ) ≤ ∑ _i : Fin p, (C.card:ℝ)/p := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp'.ne']
    exact_mod_cast total_windows C ha
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le ⟨⟨0,hp⟩,mem_univ _⟩ hsum
  exact ⟨i,hi⟩

theorem aggregate (hp : 0 < p) (hs : C ⊆ S) (hm : ∀ x ∈ C, 2^m ≤ x)
    (ht : tight m C) {B : ℝ} (hB : 0 ≤ B) {k l : ℕ}
    (hC : |(C.card:ℝ) - B| ≤ 120 * (k:ℝ) * B / l)
    (out : ∀ a, ((win m a S).card:ℝ) ≤ ((win m a C).card:ℝ) + 400 * (k:ℝ) * B / l) :
    (∀ a : Fin p → ℕ, sep m a → ∃ i, ((win m (a i) S).card:ℝ) ≤
        B / p + 600 * (k:ℝ) * B / l) ∧
    (p ≤ 2 → ∃ a : Fin p → ℕ, sep m a ∧ ∀ i, B / p ≤
        ((win m (a i) S).card:ℝ) + 1 + 120 * k * B / ((p:ℝ) * l)) ∧
    (3 ≤ p → ∀ a : Fin p → ℕ, sep m a → ∃ i, ((win m (a i) S).card:ℝ) ≤
        400 * k * B / l) := by
  have hp' : (0:ℝ) < p := by positivity
  obtain ⟨hlo,hhi⟩ := abs_le.mp hC
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := average hp C ha
    refine ⟨i,?_⟩
    have hu := div_le_div_of_nonneg_right hhi hp'.le
    rw [sub_div] at hu
    have he : 120 * (k:ℝ) * B / l / p ≤ 120 * (k:ℝ) * B / l :=
      div_le_self (by positivity) (by exact_mod_cast hp)
    have hn : 0 ≤ (k:ℝ) * B / l := by positivity
    have ho := out (a i)
    simp only [div_eq_mul_inv] at hi hu he hn ho ⊢
    linarith only [hi,ho,hu,he,hn]
  · intro hp₂
    obtain ⟨a,ha,hu⟩ := attain hs hm ht hp hp₂
    refine ⟨a,ha,?_⟩
    intro i
    have hnat := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le (hu i))
    have hr : (C.card:ℝ) ≤ (((win m (a i) S).card:ℝ)+1)*p := by exact_mod_cast hnat.le
    rw [div_mul_eq_div_div_swap,div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne']
    linarith only [hlo,hr]
  · intro hp₃ a ha
    obtain ⟨i,hi⟩ := empty_window ht hp₃ ha
    have h := out (a i)
    rw [hi,card_empty,Nat.cast_zero,zero_add] at h
    exact ⟨i,h⟩

end IWIN
