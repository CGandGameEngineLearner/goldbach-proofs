import Conjectures.Goldbach.SurplusAffineZeroMode.Basics

open Finset Filter
open scoped Classical
noncomputable section
namespace AffineZero

def inner (N : ℕ) (V : ℝ) (e : ℕ) :=
  ∑ d ∈ (F N V).filter (fun d => d.Coprime e), q N V U d / d

def joint (N : ℕ) (V δ : ℝ) :=
  ∑ e ∈ F N V, q N V (C N δ) e / e * inner N V e

theorem term {N : ℕ} {V δ : ℝ} (hN : 2 ≤ N) (hV : V ≤ N)
    (hd : 0 < δ) (hL : 0 < L N) {e : ℕ} (he : e ∈ F N V)
    (hu : |inner N V e - ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ)| ≤ 1/(L N)^3) :
    |(N.totient:ℝ)/N * (q N V (C N δ) e / e * inner N V e) -
      q N V (C N δ) e / (e.totient:ℝ)| ≤ (5 * L N * (1/(L N)^3)) * (e:ℝ)⁻¹ := by
  have hp : 0 < N := by omega
  have hep : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
  have hcp := (mem_filter.mp he).2.2
  have hn : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have hn' : (0:ℝ) < N := by exact_mod_cast hp
  have he' : (0:ℝ) < e := by exact_mod_cast hep
  have hratio : (N.totient:ℝ)/N ≤ 1 :=
    (div_le_one hn').mpr (by exact_mod_cast Nat.totient_le N)
  let z := q N V (C N δ) e
  have eq : (N.totient:ℝ)/N * (z / e * inner N V e) - z / (e.totient:ℝ) =
      (N.totient:ℝ)/N * (z / e * (inner N V e - ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ))) := by
    rw [Nat.totient_mul hcp, Nat.cast_mul, Nat.cast_mul]
    have ht : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr hep
    field_simp
  have hz : |z| ≤ 5 * L N := q_bound hN hV hd (Or.inr rfl) he
  rw [eq,abs_mul,abs_of_pos (div_pos hn hn'),abs_mul,abs_div,abs_of_pos he']
  apply (mul_le_of_le_one_left (by positivity) hratio).trans
  exact (mul_le_mul (div_le_div_of_nonneg_right hz he'.le) hu (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem joint_bound {N : ℕ} {V δ : ℝ} (hN : 2 ≤ N) (hV : V ≤ N)
    (hd : 0 < δ) (hL : 1 ≤ L N)
    (hu : ∀ e ∈ F N V,
      |inner N V e - ((e*N:ℕ):ℝ) / (Nat.totient (e*N):ℝ)| ≤ 1/(L N)^3) :
    |(N.totient:ℝ)/N * joint N V δ - E N V (C N δ)| ≤ 10 / L N := by
  have hL' := zero_lt_one.trans_le hL
  have hsum : (∑ e ∈ F N V, (e:ℝ)⁻¹) ≤ 2 * L N := by
    have hh := harmonic_le_one_add_log N
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    apply (sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ => (e:ℝ)⁻¹) (show F N V ⊆ Icc 1 N from filter_subset _ _)
      (fun e _ _ => inv_nonneg.mpr (Nat.cast_nonneg e : (0:ℝ) ≤ e))).trans
    exact hh.trans (show 1 + L N ≤ 2 * L N by linarith)
  rw [joint, E, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun e he => term hN hV hd hL' he (hu e he)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 5 * L N * (1/(L N)^3))).trans_eq
    (by field_simp; ring)

end AffineZero
