import Conjectures.TriangleLogSaving.Gi03.FloorSieve
import Conjectures.TriangleLogSaving.Fb13.RamEnergy

noncomputable section
open Finset Filter MeasureTheory FB11
open scoped Classical
namespace GIB

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach Proofs, TriangleLogSaving.Am99 (226fa8408d)
-- and kyndexx's TriangleLogSaving.Mv01.T3 (9e3efddadb).
private lemma prime_bound (p : ℕ) (hp : p.Prime) :
    p ^ 3 ≤ (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p-1)^4 := by
  by_cases hp2 : p = 2
  · subst p; decide
  by_cases hp3 : p = 3
  · subst p; decide
  rw [ite_eq_right hp2, ite_eq_right hp3, one_mul, one_mul]
  have h5 : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h5
  rw [show 5 + n - 1 = n + 4 by omega]
  ring_nf
  omega

private lemma phi_bound (q : ℕ) (hq : 0 < q) : q^3 ≤ 16 * q.totient^4 := by
  let b := ∏ p ∈ q.primeFactors, p
  let c := ∏ p ∈ q.primeFactors, (p - 1)
  have hpos : 0 < b := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle : b ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprod : b^3 ≤ 16 * c^4 := by
    have h' := Finset.prod_le_prod (s := q.primeFactors) (f := fun p => p ^ 3)
      (g := fun p => (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p-1)^4)
      (fun _ hp => prime_bound _ (Nat.prime_of_mem_primeFactors hp))
    rw [prod_pow, prod_mul_distrib, prod_mul_distrib, prod_pow,
      prod_ite_eq' _ 2 (fun _ => 8), prod_ite_eq' _ 3 (fun _ => 2)] at h'
    exact h'.trans (Nat.mul_le_mul_right _ (by split_ifs <;> decide))
  have he : q.totient * b = q * c := Nat.totient_mul_prod_primeFactors q
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 4)
  calc
    q^3 * b^4 = q^3 * (b^3*b) := by ring
    _ ≤ q^3 * (16*c^4*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod hle)
    _ = 16 * (q*c)^4 := by ring
    _ = 16 * q.totient^4 * b^4 := by rw [← he, mul_pow, mul_assoc]
theorem inv_totient_sum_bound (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k.totient : ℝ) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  have hphi (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (k.totient : ℝ) := by
    have hp : (k:ℝ)^3 ≤ 16 * (k.totient:ℝ)^4 := by exact_mod_cast phi_bound k hk
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), show (3:ℝ) / 4 * (4:ℕ) = (3:ℕ) by norm_num,
      Real.rpow_natCast, mul_pow]
    norm_num
    exact hp
  calc ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k.totient : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 M, 2 * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        rw [Real.rpow_neg hk0.le, show (2 : ℝ) * ((k : ℝ) ^ (3 / 4 : ℝ))⁻¹ = 2 / (k : ℝ) ^ (3 / 4 : ℝ) by ring,
          div_le_div_iff₀ hpos (Real.rpow_pos_of_pos hk0 _)]
        linarith [hphi k hk1]
    _ = 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (4 * (M : ℝ) ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        induction M with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            have hinc : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
                4 * (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - (m : ℝ) ^ (1 / 4 : ℝ)) := by
              have hder (t : ℝ) (ht : t ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
                  HasDerivAt (fun x : ℝ => 4 * x ^ (1 / 4 : ℝ)) (t ^ (-(3 / 4 : ℝ))) t := by
                have ht0 : 0 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith
                have hd := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (1 / 4 : ℝ))).const_mul 4
                convert hd using 1
                norm_num; ring
              have hcont : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4 : ℝ)))
                  volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
                (continuousOn_id.rpow_const (fun t ht => Or.inl (by
                  change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith))).intervalIntegrable
              have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont
              have hle : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
                  ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(3 / 4 : ℝ)) := by
                calc ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
                    = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
                      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
                  _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(3 / 4 : ℝ)) := by
                      refine intervalIntegral.integral_mono_on (by push_cast; linarith)
                        intervalIntegrable_const hcont fun t ht => ?_
                      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
              linarith
            linarith [ih (by omega)]
    _ = 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by ring

theorem wt_energy (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ FB.packet k, ‖FB.wt p.1‖^2) ≤ 8 * (k:ℝ)^(1/4:ℝ) := by
  rw [FB.packet, sum_sigma]
  refine le_trans ?_ (inv_totient_sum_bound k hk)
  refine sum_le_sum fun q hq => ?_
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
  have hun : (FB.units q).card = q.totient := by
    simp only [FB.units, Nat.totient, Nat.coprime_comm]
  change (∑ _a ∈ FB.units q, ‖FB.wt q‖^2) ≤ _
  rw [sum_const, nsmul_eq_mul, hun]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (FB.weight_small (mem_Icc.mp hq).1).1 2) ht.le).trans ?_
  exact le_of_eq (by field_simp)
end GIB
end
