import Mathlib
import Conjectures.Collatz.BoostDilation

namespace BoostEntropyAux

theorem amgm_real {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
    (s.card : ℝ) ^ s.card * ∏ i ∈ s, z i ≤ (∑ i ∈ s, z i) ^ s.card := by
  rcases Nat.eq_zero_or_pos s.card with hc | hc
  · rw [Finset.card_eq_zero] at hc
    subst hc
    simp
  · have hc' : (s.card : ℝ) ≠ 0 := by positivity
    have hw : ∀ i ∈ s, (0 : ℝ) ≤ (fun _ => ((s.card : ℕ) : ℝ)⁻¹) i := fun i _ => by positivity
    have hw' : ∑ i ∈ s, (fun _ => ((s.card : ℕ) : ℝ)⁻¹) i = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hc']
    have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => ((s.card : ℕ) : ℝ)⁻¹) z hw hw' hz
    have h0 : 0 ≤ ∏ i ∈ s, z i ^ ((s.card : ℕ) : ℝ)⁻¹ :=
      Finset.prod_nonneg (fun i hi => Real.rpow_nonneg (hz i hi) _)
    have h2 := pow_le_pow_left₀ h0 h s.card
    rw [← Finset.prod_pow] at h2
    rw [Finset.prod_congr rfl (fun i hi => Real.rpow_inv_natCast_pow (hz i hi) (by omega))] at h2
    rw [← Finset.mul_sum, mul_pow] at h2
    calc (s.card : ℝ) ^ s.card * ∏ i ∈ s, z i
        ≤ (s.card : ℝ) ^ s.card * (((s.card : ℕ) : ℝ)⁻¹ ^ s.card * (∑ i ∈ s, z i) ^ s.card) := by
          gcongr
      _ = (∑ i ∈ s, z i) ^ s.card := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc', one_pow, one_mul]

theorem amgm_pow2 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (b : ℕ)
    (h : ∑ i ∈ s, 2 ^ (d i) ≤ b) :
    s.card ^ s.card * 2 ^ (∑ i ∈ s, d i) ≤ b ^ s.card := by
  have key := amgm_real s (fun i => (2 : ℝ) ^ (d i)) (fun i _ => by positivity)
  rw [Finset.prod_pow_eq_pow_sum] at key
  have hb : (∑ i ∈ s, (2 : ℝ) ^ (d i)) ≤ (b : ℝ) := by exact_mod_cast h
  have h0 : 0 ≤ ∑ i ∈ s, (2 : ℝ) ^ (d i) := by positivity
  have key2 := key.trans (pow_le_pow_left₀ h0 hb s.card)
  exact_mod_cast key2

theorem sumK {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    ∑ i ∈ s, k i ≤ 8 * ∑ i ∈ s, (k i + 4) / 8 + 3 * s.card := by
  calc ∑ i ∈ s, k i ≤ ∑ i ∈ s, (8 * ((k i + 4) / 8) + 3) :=
        Finset.sum_le_sum (fun i _ => by omega)
    _ = 8 * ∑ i ∈ s, (k i + 4) / 8 + 3 * s.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
          mul_comm s.card 3]

theorem finish (H D a b : ℕ) (hH : H ≤ 8 * D + 3 * a) (hab : a ^ a * 2 ^ D ≤ b ^ a) :
    2 ^ H * a ^ (8 * a) ≤ 2 ^ (3 * a) * b ^ (8 * a) := by
  calc 2 ^ H * a ^ (8 * a) ≤ 2 ^ (8 * D + 3 * a) * a ^ (8 * a) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hH)
    _ = 2 ^ (3 * a) * (a ^ a * 2 ^ D) ^ 8 := by ring
    _ ≤ 2 ^ (3 * a) * (b ^ a) ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 8)
    _ = 2 ^ (3 * a) * b ^ (8 * a) := by ring

end BoostEntropyAux

theorem Conjectures.Collatz.BoostEntropy : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card; ∀ n r : ℕ, let a := A n r; let b := A (2 * n) r; let H := ∑ x ∈ S n r, K n x; 2 ^ H * a ^ (8 * a) ≤ 2 ^ (3 * a) * b ^ (8 * a))) := by
  intro T Tn I P Y S A K n r a b H
  have h1 : ∑ x ∈ S n r, 2 ^ ((K n x + 4) / 8) ≤ b := by
    have hdil : (∑ x ∈ I n, 2 ^ (((2 - 1) * K n x + 2 + 2 * 1) / (3 * 2 + 2 * 1)) *
        1 ^ (n - ((2 - 1) * K n x + 2 + 2 * 1) / (3 * 2 + 2 * 1)) *
        (if Y r (Tn n x) = true then 1 else 0)) ≤
        1 ^ n * (∑ x ∈ I (2 * n), (if Y r (Tn (2 * n) x) = true then 1 else 0)) :=
      Conjectures.Collatz.BoostDilation n (2 * n) 2 1 (by norm_num) (by norm_num) (by omega)
        (fun y => if Y r y = true then 1 else 0)
    have hL : ∑ x ∈ S n r, 2 ^ ((K n x + 4) / 8) =
        ∑ x ∈ I n, 2 ^ (((2 - 1) * K n x + 2 + 2 * 1) / (3 * 2 + 2 * 1)) *
          1 ^ (n - ((2 - 1) * K n x + 2 + 2 * 1) / (3 * 2 + 2 * 1)) *
          (if Y r (Tn n x) = true then 1 else 0) := by
      rw [show S n r = (I n).filter (fun x => Y r (Tn n x) = true) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have e1 : ((2 - 1) * K n x + 2 + 2 * 1) / (3 * 2 + 2 * 1) = (K n x + 4) / 8 := by omega
      rw [e1, one_pow, mul_one]
      split_ifs <;> simp
    have hR : b = 1 ^ n * ∑ x ∈ I (2 * n), (if Y r (Tn (2 * n) x) = true then 1 else 0) := by
      rw [one_pow, one_mul, ← Finset.card_filter]
    rw [hL, hR]
    exact hdil
  exact BoostEntropyAux.finish H _ a b (BoostEntropyAux.sumK (S n r) (fun x => K n x))
    (BoostEntropyAux.amgm_pow2 (S n r) (fun x => (K n x + 4) / 8) b h1)
