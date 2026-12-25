import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Conjectures.Collatz.ArcForwardControlAux

private lemma step_props (d i : ℕ) (hi : i < d) :
    let Q : ℕ → ℕ := fun k => 9 ^ k * 2 ^ (3 * (d - k) + 2) - 5
    let P : ℕ → ℕ := fun k => (3 * Q k + 1) / 2
    Q i % 4 = 3 ∧ P i % 8 = 1 ∧ 1 < P i ∧ Q (i + 1) % 4 = 3 ∧
      2 ^ 1 * (P i + 1) = 3 ^ 1 * (Q i + 1) ∧
      4 ^ 1 * (Q (i + 1) - 1) = 3 ^ 1 * (P i - 1) ∧
      Q i < Q (i + 1) := by
  intro Q P
  set M : ℕ := 9 ^ i * 2 ^ (3 * (d - (i + 1)))
  have hM : 1 ≤ M := by
    have h1 : 1 ≤ 9 ^ i := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (3 * (d - (i + 1))) := Nat.one_le_pow _ _ (by decide)
    exact Nat.mul_pos h1 h2
  have hWi : 9 ^ i * 2 ^ (3 * (d - i) + 2) = 32 * M := by
    have hexp : 3 * (d - i) + 2 = 3 * (d - (i + 1)) + 5 := by omega
    rw [hexp, Nat.pow_add]
    have h25 : (2 : ℕ) ^ 5 = 32 := by decide
    rw [h25]
    dsimp only [M]
    rw [← Nat.mul_assoc, Nat.mul_comm]
  have hWi1 : 9 ^ (i + 1) * 2 ^ (3 * (d - (i + 1)) + 2) = 36 * M := by
    rw [Nat.pow_succ, Nat.pow_add]
    have h22 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [h22]
    dsimp only [M]
    rw [Nat.mul_comm (9 ^ i) 9, Nat.mul_assoc,
      Nat.mul_comm (2 ^ (3 * (d - (i + 1)))) 4,
      Nat.mul_left_comm (9 ^ i) 4, ← Nat.mul_assoc]
  have hQi : Q i = 32 * M - 5 := by
    dsimp only [Q]
    rw [hWi]
  have hQi1 : Q (i + 1) = 36 * M - 5 := by
    dsimp only [Q]
    rw [hWi1]
  have hPi : P i = 48 * M - 7 := by
    dsimp only [P]
    rw [hQi]
    omega
  rw [hQi, hQi1, hPi]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma Q_strictMono_le (d : ℕ) :
    let Q : ℕ → ℕ := fun k => 9 ^ k * 2 ^ (3 * (d - k) + 2) - 5
    ∀ i j : ℕ, i < j → j ≤ d → Q i < Q j := by
  intro Q i j hij hjd
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (step_props d j (by omega)).2.2.2.2.2.2
    by_cases h : i = j
    · subst h
      exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

private lemma sum_Ico_const (c j : ℕ) :
    ∑ _i ∈ Finset.Ico 0 j, c = j * c := by
  simp [Finset.sum_const]

end Conjectures.Collatz.ArcForwardControlAux

theorem Conjectures.Collatz.ArcForwardControl : (by
  classical
  exact (let run : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q p z u v =>
      0 < u ∧ 0 < v ∧ q % 4 = 3 ∧ p % 8 = 1 ∧ 1 < p ∧ z % 4 = 3 ∧
      2 ^ u * (p + 1) = 3 ^ u * (q + 1) ∧
      4 ^ v * (z - 1) = 3 ^ v * (p - 1);
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop :=
      fun r Q P u v => ∀ i : ℕ, i < r → run (Q i) (P i) (Q (i + 1)) (u i) (v i);
    let R : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ :=
      fun u v s t => ∑ i ∈ Finset.Ico s t, (u i + v i);
    let S : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ :=
      fun u v s t => ∑ i ∈ Finset.Ico s t, (u i + 2 * v i);
    let eligible : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop :=
      fun d Q P u v => 0 < d ∧ path d Q P u v ∧ 2 ^ 74 ≤ Q 0 ∧
        Set.InjOn Q (Set.Iic d) ∧ (∀ j : ℕ, 0 < j → j ≤ d →
          Q 0 < Q j ∧ (2 : ℕ) ^ S u v 0 j < 3 ^ R u v 0 j);
    ∀ d : ℕ, 25 ≤ d →
      let Q : ℕ → ℕ := fun i => 9 ^ i * 2 ^ (3 * (d - i) + 2) - 5;
      let P : ℕ → ℕ := fun i => (3 * Q i + 1) / 2;
      eligible d Q P (fun _ => 1) (fun _ => 1) ∧
      (d = 25 → 4 ^ (d - 1) * Q 0 < 37 ^ (d - 1)))) := by
  dsimp only
  intro d hd
  constructor
  · refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨hq, hp8, hp1, hz, heq1, heq2, _⟩ :=
        Conjectures.Collatz.ArcForwardControlAux.step_props d i hi
      exact ⟨by decide, by decide, hq, hp8, hp1, hz, heq1, heq2⟩
    · have hpow : 2 ^ 77 ≤ 2 ^ (3 * (d - 0) + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h90 : 9 ^ 0 * 2 ^ (3 * (d - 0) + 2) = 2 ^ (3 * (d - 0) + 2) := by simp
      rw [h90]
      have h74 : 2 ^ 74 + 5 ≤ 2 ^ 77 := by norm_num
      omega
    · intro i hi j hj hij
      have hi' : i ≤ d := hi
      have hj' : j ≤ d := hj
      by_cases h1 : i < j
      · exact absurd hij (Nat.ne_of_lt
          (Conjectures.Collatz.ArcForwardControlAux.Q_strictMono_le d i j h1 hj'))
      · by_cases h2 : j < i
        · exact absurd hij.symm (Nat.ne_of_lt
            (Conjectures.Collatz.ArcForwardControlAux.Q_strictMono_le d j i h2 hi'))
        · omega
    · intro j hj0 hjd
      constructor
      · exact Conjectures.Collatz.ArcForwardControlAux.Q_strictMono_le d 0 j hj0 hjd
      · have hS : (∑ _i ∈ Finset.Ico 0 j, (1 + 2 * 1)) = 3 * j := by
          rw [Conjectures.Collatz.ArcForwardControlAux.sum_Ico_const]
          omega
        have hR : (∑ _i ∈ Finset.Ico 0 j, (1 + 1)) = 2 * j := by
          rw [Conjectures.Collatz.ArcForwardControlAux.sum_Ico_const]
          omega
        rw [hS, hR]
        have h2 : (2 : ℕ) ^ (3 * j) = 8 ^ j := by
          rw [Nat.pow_mul]
        have h3 : (3 : ℕ) ^ (2 * j) = 9 ^ j := by
          rw [Nat.pow_mul]
        rw [h2, h3]
        exact Nat.pow_lt_pow_left (by decide) (by omega)
  · intro hd25
    subst hd25
    norm_num
