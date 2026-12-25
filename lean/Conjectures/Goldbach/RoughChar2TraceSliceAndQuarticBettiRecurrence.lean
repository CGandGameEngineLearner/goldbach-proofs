import Mathlib

/-!
# Trace slices and the quartic Betti recurrence

Independent formalization of the supplied identities from Chapter 17
of OurGoldbachProofs/anon-manuscript, revision 72e7a75ef9008aa757c7e4e369fee6a5dff1bbd5
(Apache-2.0). The coefficient calculation reduces to a weighted
binomial convolution. The recurrence is bounded by a truncated
binomial sum, then by evaluation at a positive parameter.
-/

namespace Quartic

private lemma hockey (k n : ℕ) :
    ∑ i ∈ Finset.range n, Nat.choose (i + k) (2 * k + 1) =
      Nat.choose (n + k) (2 * k + 2) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_add, Nat.choose_succ_succ, add_comm]

private lemma weighted (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose (i + k) (2 * k + 1) * (n - i) =
      Nat.choose (n + (k + 1)) (2 * (k + 1) + 1) := by
  induction n with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (n := 0 + (k + 1)) (by omega)]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero]
    calc
      _ = ∑ i ∈ Finset.range (n + 1),
            (Nat.choose (i + k) (2 * k + 1) * (n - i) + Nat.choose (i + k) (2 * k + 1)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi' := Finset.mem_range.mp hi
            rw [show n.succ - i = n - i + 1 by omega, Nat.mul_add, Nat.mul_one]
      _ = _ := by
            rw [Finset.sum_add_distrib, ih, hockey, Nat.succ_add n (k + 1),
              Nat.choose_succ_succ (n + (k + 1)) (2 * (k + 1)), add_comm]
            rw [show n + 1 + k = n + (k + 1) by omega,
              show 2 * k + 2 = 2 * (k + 1) by omega]

theorem coeff : (∀ r l : ℕ, 2 ≤ r →
      ((∑ j ∈ Finset.Icc 1 l, (Polynomial.C j : Polynomial ℕ) * Polynomial.X ^ j) ^ (r - 1)).coeff l =
        Nat.choose (l + r - 2) (2 * r - 3)) := by
  intro r l hr
  let S : Polynomial ℕ := ∑ j ∈ Finset.Icc 1 l, (Polynomial.C j : Polynomial ℕ) * Polynomial.X ^ j
  have hS (n : ℕ) (hn : n ≤ l) : S.coeff n = n := by
    dsimp [S]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_Icc]
    split <;> omega
  have hp (k n : ℕ) (hn : n ≤ l) :
      (S ^ (k + 1)).coeff n = Nat.choose (n + k) (2 * k + 1) := by
    induction k generalizing n with
    | zero => simp [hS n hn]
    | succ k ih =>
      rw [pow_succ S k.succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (S ^ k.succ).coeff i * S.coeff j), ← weighted]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih i (by omega), hS (n - i) (by omega)]
  rw [show r - 1 = r - 2 + 1 by omega, show l + r - 2 = l + (r - 2) by omega,
    show 2 * r - 3 = 2 * (r - 2) + 1 by omega]
  exact hp (r - 2) l le_rfl

end Quartic

namespace Quartic
open Finset

theorem traceSlice : (∀ {α : Type} [DecidableEq α] {K : Type} [Field K]
      (I : Finset α) (j0 : α) (v : α → K) (b e y0 P : K),
      j0 ∈ I → (∀ j ∈ I, v j ≠ 0) → 1 - b * v j0 ≠ 0 → e ≠ 0 →
      let vNew : α → K := fun j => if j = j0 then v j0 / (1 - b * v j0) else v j
      let yNew : K := y0 / (e * (1 - b * v j0))
      ((∑ j ∈ I, (v j)⁻¹) = b → (∑ j ∈ I, (vNew j)⁻¹) = 0) ∧
      (∏ j ∈ I, v j) = (1 - b * v j0) * (∏ j ∈ I, vNew j) ∧
      (y0 * P = e * (∏ j ∈ I, v j) ↔ yNew * P = ∏ j ∈ I, vNew j)) := by
  intro α _ K _ I j₀ v b e y₀ P hj hv hb he v' y'
  have h₀ : v j₀ ≠ 0 := hv _ hj
  have hp : (∏ j ∈ I, v j) = (1 - b * v j₀) * ∏ j ∈ I, v' j := by
    rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ v' hj]
    have hr : (∏ j ∈ I.erase j₀, v' j) = ∏ j ∈ I.erase j₀, v j := by
      exact prod_congr rfl (fun j h => ite_eq_right (mem_erase.mp h).1)
    rw [hr,show v' j₀ = v j₀ / (1 - b * v j₀) by simp [v'],← mul_assoc,
      mul_div_cancel₀ _ hb]
  refine ⟨?_,hp,?_⟩
  · intro h
    have hr : (∑ j ∈ I.erase j₀, (v' j)⁻¹) = ∑ j ∈ I.erase j₀, (v j)⁻¹ := by
      exact sum_congr rfl (fun j h => congrArg Inv.inv (ite_eq_right (mem_erase.mp h).1))
    rw [← add_sum_erase _ _ hj,hr,show v' j₀ = v j₀ / (1 - b * v j₀) by simp [v'],
      inv_div, sub_div, one_div, mul_div_cancel_right₀ _ h₀]
    rw [← add_sum_erase _ _ hj] at h
    linear_combination h
  · dsimp only [y']
    rw [hp,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero he hb)]
    rw [← mul_assoc e, mul_comm (e * _)]

end Quartic

namespace Quartic

private lemma recStep (d K : ℕ) :
    (∑ j ∈ Finset.range (d + 2), (2 : ℝ) ^ j * (Nat.choose (K + 1) j : ℝ)) =
      (∑ j ∈ Finset.range (d + 2), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) +
      2 * ∑ j ∈ Finset.range (d + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) := by
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul]
  rw [add_right_comm _ 1, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pow_succ]
  ring

theorem recurrence : (∀ B : ℕ → ℕ → ℝ,
      (∀ K, B 0 K ≤ 1) → (∀ d, B d 0 ≤ 1) →
      (∀ d K, B (d + 1) (K + 1) ≤ B (d + 1) K + 2 * B d K) →
      ∀ d K, B d K ≤ ∑ j ∈ Finset.range (d + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) := by
  intro B h0 h1 hrec d K
  induction K generalizing d with
  | zero =>
    rw [Finset.sum_range_succ']
    simpa using h1 d
  | succ K ih =>
    cases d with
    | zero => simpa using h0 (K + 1)
    | succ d =>
      rw [recStep d K]
      exact (hrec d K).trans
        (add_le_add (ih (d + 1)) (mul_le_mul_of_nonneg_left (ih d) (by norm_num)))

end Quartic

namespace Quartic

theorem entropy : ∀ (d K : ℕ) (ρ : ℝ), 1 ≤ d → 2 ≤ ρ → (K : ℝ) ≤ ρ * (d : ℝ) →
    ∑ j ∈ Finset.range (d + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) ≤
      ((d : ℝ) + 1) * (2 * ρ ^ ρ / (ρ - 1) ^ (ρ - 1)) ^ d := by
  intro d K ρ _ hρ hK
  have ha : 0 < ρ - 1 := by linarith
  have hp : 0 < ρ := by linarith
  have hb : 1 ≤ ρ / (ρ - 1) := (le_div_iff₀ ha).mpr (by linarith)
  have he : 1 / (ρ - 1) + 1 = ρ / (ρ - 1) := by field_simp; ring
  have hpow : (1 / (ρ - 1) + 1)^K ≤ ((ρ / (ρ - 1))^ρ)^d := by
    rw [he, ← Real.rpow_mul_natCast (zero_le_one.trans hb), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb hK
  have hd : 2 * (ρ - 1) * (ρ / (ρ - 1))^ρ = 2 * ρ ^ ρ / (ρ - 1) ^ (ρ - 1) := by
    rw [Real.div_rpow hp.le ha.le, Real.rpow_sub_one ha.ne']
    field_simp
  have ht (j : ℕ) : (1 / (ρ - 1))^j * (Nat.choose K j : ℝ) ≤ (1 / (ρ - 1) + 1)^K := by
    by_cases hj : j ≤ K
    · rw [add_pow]
      simp only [one_pow, mul_one]
      exact Finset.single_le_sum (f:=fun n => (1 / (ρ - 1))^n * (Nat.choose K n : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero, mul_zero]
    positivity
  refine le_trans (b:=∑ _j ∈ Finset.range (d + 1),
      (2 * ρ ^ ρ / (ρ - 1) ^ (ρ - 1)) ^ d) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    calc
      _ = (2 * (ρ - 1))^j * ((1 / (ρ - 1))^j * (Nat.choose K j : ℝ)) := by
        rw [← mul_assoc, ← mul_pow, show 2 * (ρ - 1) * (1 / (ρ - 1)) = 2 by field_simp]
      _ ≤ (2 * (ρ - 1))^d * ((ρ / (ρ - 1))^ρ)^d :=
        mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ 2 * (ρ - 1)) hj')
          ((ht j).trans hpow) (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow,hd]
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Quartic

namespace Quartic

open Finset ArithmeticFunction
open scoped Classical

theorem mobius : (∀ C D : ℕ, 1 ≤ C → 1 ≤ D →
      ∑ E ∈ C.divisors.filter (fun E => ∀ p, Nat.Prime p → p ∣ E → p ∣ D),
        (ArithmeticFunction.moebius (C / E) : ℤ) =
          if Nat.Coprime C D then (ArithmeticFunction.moebius C : ℤ) else 0) := by
  classical
  intro C D hC _
  let good (E : ℕ) := ∀ p, Nat.Prime p → p ∣ E → p ∣ D
  let S := C.divisors.filter good
  have hc : C ≠ 0 := by omega
  have h1 : 1 ∈ S := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hc,
    fun _ hp h => (hp.not_dvd_one h).elim⟩
  obtain ⟨M, hm, hmax⟩ := S.exists_max_image id ⟨1, h1⟩
  obtain ⟨hM, hgood⟩ := mem_filter.mp hm
  have hpos := Nat.pos_of_mem_divisors hM
  obtain ⟨R, he⟩ := Nat.dvd_of_mem_divisors hM
  have hRD : Nat.Coprime R D := by
    apply Nat.coprime_of_dvd
    intro p hp hR hD
    have hmp : M * p ∈ S := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hc⟩, ?_⟩
      · rw [he]
        exact mul_dvd_mul_left M hR
      · intro q hq hqm
        rcases hq.dvd_mul.mp hqm with h | h
        · exact hgood q hq h
        · exact h.trans hD
    have hle : M * p ≤ M := hmax _ hmp
    exact (lt_mul_of_one_lt_right hpos hp.one_lt).not_ge hle
  have hcop (E : ℕ) (hg : good E) : Nat.Coprime E R := by
    refine Nat.coprime_of_dvd fun p hp hpE hpR => ?_
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpR (hg p hp hpE) hRD
  have hset : S = M.divisors := by
    ext E
    constructor
    · intro hE
      obtain ⟨hdiv, hg⟩ := mem_filter.mp hE
      refine Nat.mem_divisors.mpr ⟨(hcop E hg).dvd_of_dvd_mul_right ?_, hpos.ne'⟩
      exact he ▸ Nat.dvd_of_mem_divisors hdiv
    · intro hE
      have hd := Nat.dvd_of_mem_divisors hE
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (Nat.dvd_of_mem_divisors hM), hc⟩,
        fun p hp h => hgood p hp (h.trans hd)⟩
  change (∑ E ∈ S, moebius (C / E)) = _
  rw [hset]
  have hsum : (∑ E ∈ M.divisors, moebius (C / E)) =
      moebius R * ∑ E ∈ M.divisors, moebius (M / E) := by
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    have hd := Nat.dvd_of_mem_divisors hE
    have hg : good (M / E) := fun p hp h => hgood p hp (h.trans (Nat.div_dvd_of_dvd hd))
    rw [he, mul_comm M R, Nat.mul_div_assoc R hd,
      isMultiplicative_moebius.map_mul_of_coprime (hcop _ hg).symm]
  rw [hsum, Nat.sum_div_divisors M moebius, ← coe_zeta_mul_apply,
    coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  by_cases h : M = 1
  · have her : C = R := by simpa [h] using he
    rw [ite_eq_left h, her, ite_eq_left hRD, mul_one]
  · have hn : ¬ Nat.Coprime C D := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        (hpd.trans (Nat.dvd_of_mem_divisors hM)) (hgood p hp hpd)
    rw [ite_eq_right h, ite_eq_right hn, mul_zero]

end Quartic

theorem Conjectures.Goldbach.RoughChar2TraceSliceAndQuarticBettiRecurrence : (by
  classical
  exact
    (∀ r l : ℕ, 2 ≤ r →
      ((∑ j ∈ Finset.Icc 1 l, (Polynomial.C j : Polynomial ℕ) * Polynomial.X ^ j) ^ (r - 1)).coeff l =
        Nat.choose (l + r - 2) (2 * r - 3)) ∧
    (∀ {α : Type} [DecidableEq α] {K : Type} [Field K]
      (I : Finset α) (j0 : α) (v : α → K) (b e y0 P : K),
      j0 ∈ I → (∀ j ∈ I, v j ≠ 0) → 1 - b * v j0 ≠ 0 → e ≠ 0 →
      let vNew : α → K := fun j => if j = j0 then v j0 / (1 - b * v j0) else v j
      let yNew : K := y0 / (e * (1 - b * v j0))
      ((∑ j ∈ I, (v j)⁻¹) = b → (∑ j ∈ I, (vNew j)⁻¹) = 0) ∧
      (∏ j ∈ I, v j) = (1 - b * v j0) * (∏ j ∈ I, vNew j) ∧
      (y0 * P = e * (∏ j ∈ I, v j) ↔ yNew * P = ∏ j ∈ I, vNew j)) ∧
    ((∀ B : ℕ → ℕ → ℝ,
      (∀ K, B 0 K ≤ 1) → (∀ d, B d 0 ≤ 1) →
      (∀ d K, B (d + 1) (K + 1) ≤ B (d + 1) K + 2 * B d K) →
      ∀ d K, B d K ≤ ∑ j ∈ Finset.range (d + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) ∧
      (∀ (d K : ℕ) (ρ : ℝ), 1 ≤ d → 2 ≤ ρ → (K : ℝ) ≤ ρ * (d : ℝ) →
        ∑ j ∈ Finset.range (d + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) ≤
          ((d : ℝ) + 1) * (2 * ρ ^ ρ / (ρ - 1) ^ (ρ - 1)) ^ d)) ∧
    (∀ C D : ℕ, 1 ≤ C → 1 ≤ D →
      ∑ E ∈ C.divisors.filter (fun E => ∀ p, Nat.Prime p → p ∣ E → p ∣ D),
        (ArithmeticFunction.moebius (C / E) : ℤ) =
          if Nat.Coprime C D then (ArithmeticFunction.moebius C : ℤ) else 0)) := by
  exact ⟨Quartic.coeff, Quartic.traceSlice, ⟨Quartic.recurrence, Quartic.entropy⟩,
    Quartic.mobius⟩
