import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Room

/-
The binary argument follows Section 2.6 and the binary_unique and
slack_sum steps of Astra963/Binary.lean, by Chris Ozols and GPT-6.3 Astra.
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
Apache License 2.0. This version treats a coherent modulus, uses nine
positions per doubling instead of twelve and telescopes a different
reserve. The base code accounts for an extra factor in the modulus.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE
-/

open Finset
noncomputable section
namespace Gap963

/-- Coherence visible through a prescribed first modulus P.
    The extra factor A can be used to encode a separate family of labels. -/
def Coherent {I : Type} [Fintype I] (P A : ℕ) (L : I → ℕ) (c : I → ℤ) : Prop :=
  ∀ (e a : I → ℤ), (∀ i, |e i| ≤ 1) →
    let v := ∑ i, e i * (c i + (L i : ℤ) * a i)
    (P : ℤ) ∣ v → (∑ i, e i) = 0 ∧ ((P : ℤ) * A) ∣ v ∧ (v = 0 → e = 0)

/-- The individual precisions include the cost of sampling near a common center. -/
def HasCode (h A : ℕ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ Room h P ∧
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = h ∧
    ∃ (s L : I → ℕ) (c : I → ℤ), (∀ i, 0 < s i) ∧ (∀ i, 0 < L i) ∧
      (∑ i, 1 / (s i : ℝ)) + reserve h ≤ 1 / 16 ∧
      (∀ i, ((L i * (s i)^9 : ℕ) : ℝ) ≤ (A : ℝ) * (Budget h * 2^h)) ∧
      Coherent P A L c

/-- The least participating binary digit cannot cancel against the higher digits. -/
private theorem base_binary (h : ℕ) (e a : Fin h → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : (∑ i, (2 : ℤ)^i.val * (e i * (1 + 2*a i))) = 0) : e = 0 := by
  induction h with
  | zero => exact funext fun i => Fin.elim0 i
  | succ h ih =>
    let T := ∑ i : Fin h, (2 : ℤ)^i.val * (e i.succ * (1 + 2*a i.succ))
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
      mul_assoc, ← Finset.mul_sum] at hz
    change e 0 * (1 + 2*a 0) + 2*T = 0 at hz
    have h0 : e 0 = 0 := by
      have hb := abs_le.mp (he 0)
      have ht : e 0 + 2 * (e 0 * a 0 + T) = 0 := by linarith only [hz]
      omega
    rw [h0, zero_mul, zero_add] at hz
    have htail := ih (fun i => e i.succ) (fun i => a i.succ)
      (fun i => he i.succ) (show T = 0 by omega)
    funext i
    exact Fin.cases (motive := fun i => e i = 0) h0 (fun j => congrFun htail j) i

/-- Reduction modulo h+1 forces the coefficient sum to vanish, leaving an odd lift
    of each binary digit after division by the common factor (h+1)A. -/
private theorem base_coherent (h A : ℕ) (ha : 0 < A) :
    Coherent (h+1) A (fun i : Fin h => (h+1)*A*2^(i.val+1))
      (fun i => 1 + ((↑(h+1 : ℕ) : ℤ) * A) * 2^i.val) := by
  intro e a he v hv
  let q := ∑ i, e i
  let T := ∑ i, (2 : ℤ)^i.val * (e i * (1 + 2*a i))
  let P := (↑(h+1 : ℕ) : ℤ)
  have hvq : v = q + P * A * T := by
    dsimp only [v, q, P, T]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [pow_succ]
    ring
  have hd : P ∣ q := by
    obtain ⟨z, hz⟩ := hv
    change v = P*z at hz
    refine ⟨z - A*T, ?_⟩
    linarith only [hz, hvq]
  have hq : q = 0 := by
    have hb : |q| ≤ (h : ℤ) := calc
      _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, (1 : ℤ) := Finset.sum_le_sum fun i _ => he i
      _ = _ := by simp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [← Int.natCast_natAbs] at hb
    unfold P
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_of_le (by exact_mod_cast hb)
  rw [hq, zero_add] at hvq
  refine ⟨hq, ⟨T, hvq⟩, ?_⟩
  intro hz
  have hn : P * (A : ℤ) ≠ 0 := by unfold P; positivity
  exact base_binary h e a he ((mul_eq_zero.mp (hvq.symm.trans hz)).resolve_left hn)

private def base_precision (j : ℕ) : ℕ := 2^(10+j/9)

/-- Consecutive differences give the reciprocal precision, including the step
    where the denominator doubles after a block of nine digits. -/
private def base_remaining (j : ℕ) : ℝ :=
  (18 - ((j % 9 : ℕ) : ℝ)) / 2^(10+j/9)

private theorem base_step (j : ℕ) :
    1 / (base_precision j : ℝ) = base_remaining j - base_remaining (j+1) := by
  unfold base_precision base_remaining
  by_cases hj : j % 9 = 8
  · rw [hj, show (j+1) % 9 = 0 by omega, show 10+(j+1)/9 = 10+j/9+1 by omega,
      pow_succ]
    push_cast
    field_simp
    ring
  · rw [show (j+1) % 9 = j % 9+1 by omega, show (j+1)/9 = j/9 by omega]
    push_cast
    ring

private theorem base_precision_sum (h : ℕ) :
    (∑ i : Fin h, 1 / (base_precision (h-1-i.val) : ℝ)) + reserve h ≤ 1/16 := by
  have hb : 0 ≤ base_remaining h := by
    unfold base_remaining
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show h % 9 ≤ 18 by omega)))
      (by positivity)
  have h0 : base_remaining 0 = 18/1024 := by norm_num [base_remaining]
  have hs : (∑ i : Fin h, 1 / (base_precision (h-1-i.val) : ℝ)) =
      base_remaining 0 - base_remaining h := by
    calc
      _ = ∑ j ∈ range h, 1 / (base_precision (h-1-j) : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun j => 1 / (base_precision (h-1-j) : ℝ)) h
      _ = ∑ j ∈ range h, 1 / (base_precision j : ℝ) :=
        Finset.sum_range_reflect (fun j => 1 / (base_precision j : ℝ)) h
      _ = _ := by simp_rw [base_step]; exact Finset.sum_range_sub' _ _
  rw [hs, h0]
  linarith only [hb, (reserve_bounds h).2]

private theorem base_cost (h A : ℕ) (ht : h < 2^132) (i : Fin h) :
    (((h+1)*A*2^(i.val+1) * (base_precision (h-1-i.val))^9 : ℕ) : ℝ)
      ≤ (A : ℝ) * (Budget h * 2^h) := by
  -- The modulus uses at most 132 extra bits and the precision uses 90 more.
  have hc : (h+1)*A*2^(i.val+1) * (base_precision (h-1-i.val))^9 ≤
      A*(2^222 * 2^h) := by
    unfold base_precision
    rw [← pow_mul, mul_assoc ((h+1)*A), ← pow_add]
    calc
      _ ≤ (2^132*A) * 2^(90+h) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ ht)
          (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by
        rw [show 222 = 132+90 from rfl, pow_add, pow_add]
        ac_rfl
  have hb : (2 : ℝ)^222 ≤ Budget h := by
    unfold Budget
    rw [pow_succ (2 : ℝ) 222, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [(reserve_bounds h).2])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ (2 : ℝ)^h by positivity))
    (show 0 ≤ (A : ℝ) by positivity))
  exact_mod_cast hc

theorem code_small (h A : ℕ) (ha : 0 < A) (ht : h < 2^132) : HasCode h A := by
  refine ⟨h+1, Nat.succ_pos h, room_small, Fin h, inferInstance, Fintype.card_fin h,
    fun i => base_precision (h-1-i.val), fun i => (h+1)*A*2^(i.val+1),
    fun i => 1 + ((↑(h+1 : ℕ) : ℤ) * A) * 2^i.val, ?_, ?_,
    base_precision_sum h, base_cost h A ht, base_coherent h A ha⟩
  · intro i
    unfold base_precision
    positivity
  · intro i
    positivity

end Gap963
end
