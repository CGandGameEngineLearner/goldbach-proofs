import Mathlib
import Main
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Bsd.ClosureHwKernelPatchMass
import Conjectures.Bsd.ClosureHwKernelLapZ

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes: assembles KernelFacts for cofinite prime sets from ClosureHwKernelPatchMass,
ClosureHwKernelLapZ, and the GRH-backed polynomial bound for Z.
-/

noncomputable section

namespace ClosureHwKernelFactsCofiniteAux

open Conjectures.Bsd.SeedTests.Window MeasureTheory Set Real

private lemma psi_est :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsum : Finset.sum (Finset.range (X + 1)) (fun k => ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (X : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have h₁ := h 1 1 X (by decide) (by decide) hX
  simpa [Nat.mod_one, Nat.totient_one, hsum] using h₁

private lemma theta_exp_est :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |Chebyshev.theta (Real.exp x) - Real.exp x| ≤ C * Real.exp (x / 2) * (1 + x) ^ 2 := by
  obtain ⟨C, hC, hpsi⟩ := psi_est
  refine ⟨C + 3, by linarith, fun x hx => ?_⟩
  rw [Chebyshev.theta_eq_theta_coe_floor]
  let X : ℕ := Nat.floor (Real.exp x)
  change |Chebyshev.theta (X : ℝ) - Real.exp x| ≤ (C + 3) * Real.exp (x / 2) * (1 + x) ^ 2
  have hXle : (X : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hXlt : Real.exp x < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hE : (1 : ℝ) ≤ Real.exp (x / 2) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
  have hP : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have hUnit : (1 : ℝ) ≤ Real.exp (x / 2) * (1 + x) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hE hP
  by_cases hX : 2 ≤ X
  · have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hXpos : (0 : ℝ) < X := by linarith
    have hsq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hsqrt : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hsqrtX : Real.sqrt (X : ℝ) ≤ Real.exp (x / 2) := by
      rw [← hsqrt]
      exact Real.sqrt_le_sqrt hXle
    have hlogX : Real.log (X : ℝ) ≤ x := (Real.log_le_iff_le_exp hXpos).mpr hXle
    have hlogXnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXone
    have hlogXpoly : Real.log (X : ℝ) ≤ (1 + x) ^ 2 :=
      hlogX.trans (by nlinarith [sq_nonneg x])
    have hlog : Real.log (2 * (X : ℝ)) ≤ 1 + x := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlognn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2 * (X : ℝ)) ^ 2 ≤ (1 + x) ^ 2 :=
      pow_le_pow_left₀ hlognn hlog 2
    have ha : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤ C * Real.exp (x / 2) * (1 + x) ^ 2 :=
      (hpsi X hX).trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX hC.le) hlog2
        (by positivity) (by positivity))
    have hb : |Chebyshev.theta (X : ℝ) - Chebyshev.psi (X : ℝ)| ≤
        2 * Real.exp (x / 2) * (1 + x) ^ 2 := by
      rw [abs_sub_comm]
      exact (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hXone).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX (by norm_num)) hlogXpoly
          hlogXnn (by positivity))
    have hc : |(X : ℝ) - Real.exp x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXle)]
      linarith
    calc
      _ = |(Chebyshev.theta (X : ℝ) - Chebyshev.psi (X : ℝ)) +
        (Chebyshev.psi (X : ℝ) - (X : ℝ)) + ((X : ℝ) - Real.exp x)| := by congr 1; ring
      _ ≤ |Chebyshev.theta (X : ℝ) - Chebyshev.psi (X : ℝ)| +
        |Chebyshev.psi (X : ℝ) - (X : ℝ)| + |(X : ℝ) - Real.exp x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * Real.exp (x / 2) * (1 + x) ^ 2 + C * Real.exp (x / 2) * (1 + x) ^ 2 +
        Real.exp (x / 2) * (1 + x) ^ 2 := add_le_add (add_le_add hb ha) (hc.trans hUnit)
      _ = _ := by ring
  · have hX₂ : (X : ℝ) < 2 := by exact_mod_cast (show X < 2 by omega)
    have hX₂' : (X : ℝ) + 1 ≤ 2 := by exact_mod_cast (show X + 1 ≤ 2 by omega)
    rw [Chebyshev.theta_eq_zero_of_lt_two hX₂, zero_sub, abs_neg,
      abs_of_pos (Real.exp_pos x)]
    calc
      Real.exp x ≤ 2 := hXlt.le.trans hX₂'
      _ ≤ C + 3 := by linarith
      _ = (C + 3) * 1 := by ring
      _ ≤ (C + 3) * (Real.exp (x / 2) * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left hUnit (by linarith)
      _ = _ := by ring

private lemma mem_patch (S : Set Nat.Primes) {d : ℝ} {q : PPIdx} :
    q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

private lemma tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 := by
  simp [tent, sub_nonpos.mpr h]

private lemma patch_mem_of_small (S : Set Nat.Primes) {d : ℝ} {q : PPIdx}
    (hp : q.1 ∈ S) (h : |d - shift q| < width) : q ∈ patch S d :=
  (mem_patch S).mpr ⟨hp, by linarith [width_lt_half]⟩

private lemma kernel_eq_sum (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) (s : Finset PPIdx)
    (hs : ∀ q ∈ s, q.1 ∈ S)
    (hs' : ∀ q : PPIdx, q.1 ∈ S → |d - shift q| < width → q ∈ s) :
    kernel S f d = ∑ q ∈ s, weight q * tent (d - shift q) * f q := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (hs' q ((mem_patch S).mp hm).1) hn))]
    simp
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (patch_mem_of_small S (hs q hm)) hn))]
    simp

private def primesLE (x : ℝ) : Finset Nat.Primes :=
  (finite_logp_le x).toFinset

private lemma mem_primesLE {x : ℝ} {p : Nat.Primes} :
    p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

private lemma sum_primesLE_eq_theta (x : ℝ) :
    ∑ p ∈ primesLE x, logp p = Chebyshev.theta (Real.exp x) := by
  classical
  rw [Chebyshev.theta_eq_sum_primesLE]
  have hlog (p : Nat.Primes) :
      logp p ≤ x ↔ p.val ≤ Nat.floor (Real.exp x) := by
    change Real.log (p.val : ℝ) ≤ x ↔ p.val ≤ Nat.floor (Real.exp x)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (Real.exp_pos x).le]
  refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(hlog p).mp (mem_primesLE.mp hp), p.property⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨p, hpr⟩, mem_primesLE.mpr ((hlog ⟨p, hpr⟩).mpr hle), rfl⟩
  · intro p _
    rfl

private def cut (S : Set Nat.Primes) (x : ℝ) : Finset PPIdx :=
  ((finite_shift_le x).subset
    (show {i : PPIdx | i.1 ∈ S ∧ shift i ≤ x} ⊆ _ from
      fun _ hi => hi.2)).toFinset

private lemma mem_cut (S : Set Nat.Primes) {x : ℝ} {i : PPIdx} :
    i ∈ cut S x ↔ i.1 ∈ S ∧ shift i ≤ x :=
  Set.Finite.mem_toFinset _

private lemma cut_sum (S : Set Nat.Primes) {x y : ℝ} (h : x ≤ y) (a : PPIdx → ℝ) :
    ∑ i ∈ cut S x, a i =
      ∑ i ∈ cut S y, if shift i ≤ x then a i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_cut]
  exact ⟨fun ⟨hi, hl⟩ => ⟨⟨hi, hl.trans h⟩, hl⟩,
    fun ⟨⟨hi, _⟩, hl⟩ => ⟨hi, hl⟩⟩

private def mass (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑ i ∈ cut S x, weight i

private def raw (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑ i ∈ cut S x, logp i.1

private lemma cut_mono (S : Set Nat.Primes) {x y : ℝ} (h : x ≤ y) :
    cut S x ⊆ cut S y := by
  intro i hi
  rw [mem_cut] at *
  exact ⟨hi.1, hi.2.trans h⟩

private lemma mass_mono (S : Set Nat.Primes) : Monotone (mass S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (cut_mono S h) (fun i _ _ => (weight_pos i).le)

private lemma raw_mono (S : Set Nat.Primes) : Monotone (raw S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (cut_mono S h) (fun i _ _ => (logp_pos i.1).le)

private lemma raw_all (x : ℝ) :
    raw univ x = Chebyshev.theta (Real.exp x) + Chebyshev.theta (Real.exp (x / 2)) := by
  classical
  let u := (primesLE x) ×ˢ ({false} : Finset Bool)
  let v := (primesLE (x / 2)) ×ˢ ({true} : Finset Bool)
  have e : cut univ x = u ∪ v := by
    ext ⟨p, b⟩
    cases b <;> simp [mem_cut, mem_primesLE, ppow, shift, u, v]
    exact (le_div_iff₀' (by norm_num)).symm
  have hd : Disjoint u v := Finset.disjoint_left.mpr fun i hi hj => by
    simp [u, v] at hi hj
    grind
  rw [raw, e, Finset.sum_union hd, ← sum_primesLE_eq_theta x, ← sum_primesLE_eq_theta (x / 2)]
  simp [u, v]

private lemma raw_gap (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ B, 0 ≤ B ∧ ∀ x, |raw univ x - raw S x| ≤ B := by
  classical
  refine ⟨∑ i ∈ hS.toFinset ×ˢ Finset.univ, logp (i : PPIdx).1,
    Finset.sum_nonneg (fun i _ => (logp_pos _).le), fun x => ?_⟩
  have hsub : cut S x ⊆ cut univ x := fun i hi => by
    rw [mem_cut] at *
    exact ⟨trivial, hi.2⟩
  unfold raw
  rw [← Finset.sum_sdiff_eq_sub hsub,
    abs_of_nonneg (Finset.sum_nonneg (fun i _ => (logp_pos _).le))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => (logp_pos _).le)
  intro i hi
  simp [mem_cut] at hi ⊢
  exact fun h => (hi.2 h).not_ge hi.1

private lemma raw_est (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ x →
      |raw S x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2 := by
  obtain ⟨A, hA, h⟩ := theta_exp_est
  obtain ⟨B, hB, h'⟩ := raw_gap S hS
  refine ⟨2 * A + 1 + B, by linarith, fun x hx => ?_⟩
  have h1 := h' x
  rw [raw_all] at h1
  have h1' := abs_le.mp h1
  have hx' := abs_le.mp (h x hx)
  have hh' := abs_le.mp (h (x / 2) (by linarith))
  have he : |raw S x - exp x| ≤
      B + A * exp (x / 2) * (1 + x) ^ 2 +
        (exp (x / 2) + A * exp (x / 2 / 2) * (1 + x / 2) ^ 2) := by
    apply abs_le.mpr
    constructor <;> linarith [h1'.1, h1'.2, hx'.1, hx'.2, hh'.1, hh'.2, (exp_pos (x / 2)).le]
  have he' : exp (x / 2 / 2) ≤ exp (x / 2) :=
    exp_le_exp.mpr (by linarith)
  have hs' : (1 + x / 2) ^ 2 ≤ (1 + x) ^ 2 := by
    nlinarith [sq_nonneg x]
  have h2 : A * exp (x / 2 / 2) * (1 + x / 2) ^ 2 ≤ A * exp (x / 2) * (1 + x) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left he' hA.le) hs'
      (sq_nonneg _) (mul_nonneg hA.le (exp_pos _).le)
  have hex : 1 ≤ exp (x / 2) := one_le_exp (by linarith)
  have hsq : 1 ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have hB' := le_mul_of_one_le_right hB
    (one_le_mul_of_one_le_of_one_le hex hsq)
  have hE' := le_mul_of_one_le_right (exp_pos (x / 2)).le hsq
  exact he.trans (by nlinarith only [h2, hB', hE'])

private lemma int_weight (i : PPIdx) (x : ℝ)
    (hi : shift i ≤ x) :
    (∫ t in Ioc 0 x,
      (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2)) =
      weight i - logp i.1 * exp (-x / 2) := by
  have he (t : ℝ) :
      (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2) =
      (Ici (shift i)).indicator
        (fun t => logp i.1 * (exp (-t / 2) / 2)) t := by
    simp [indicator, ite_mul]
  have hlo := width_pos.trans (width_lt_shift i)
  have hi' : Ioc 0 x ∩ Ici (shift i) = Icc (shift i) x := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨hlo.trans_le h.1, h.2⟩, h.1⟩⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ici, hi',
    integral_Icc_eq_integral_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hi]
  have hd (t : ℝ) :
      HasDerivAt (fun y => -exp (-y / 2)) (exp (-t / 2) / 2) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold weight
  ring

private lemma mass_int (S : Set Nat.Primes) (x : ℝ) :
    (∫ t in Ioc 0 x, raw S t * (exp (-t / 2) / 2)) =
      mass S x - raw S x * exp (-x / 2) := by
  unfold raw mass
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have he : ∀ t ∈ Ioc 0 x,
      (∑ i ∈ cut S t, logp i.1) * (exp (-t / 2) / 2) =
      ∑ i ∈ cut S x,
        (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2) := by
    intro t ht
    rw [cut_sum S ht.2, Finset.sum_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum]
  · exact Finset.sum_congr rfl
      (fun i hi => int_weight i x ((mem_cut S).mp hi).2)
  · intro i _
    have hmono :
        Monotone (fun t => if shift i ≤ t then logp i.1 else 0) := by
      intro t u h
      dsimp
      split_ifs <;> linarith [logp_pos i.1]
    exact (hmono.intervalIntegrable.mul_continuousOn
      (g := fun t => exp (-t / 2) / 2) (by fun_prop)).1

private lemma mass_est (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ C, 0 < C ∧ ∀ x,
      |mass S x - 2 * exp (x / 2)| ≤ C * (1 + max x 0) ^ 3 := by
  obtain ⟨A, hA, h⟩ := raw_est S hS
  refine ⟨A + 2, by linarith, fun x => ?_⟩
  rcases le_total x 0 with hx | hx
  · have hc : cut S x = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => (width_pos.trans (width_lt_shift i)).not_ge
        (((mem_cut S).mp hi).2.trans hx))
    rw [mass, hc, Finset.sum_empty, max_eq_right hx]
    simp only [add_zero, one_pow, mul_one, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * exp (x / 2))]
    linarith [exp_le_one_iff.mpr (show x / 2 ≤ 0 by linarith)]
  rw [max_eq_left hx]
  have hrt (t : ℝ) (ht : 0 ≤ t) :
      |raw S t * exp (-t / 2) - exp (t / 2)| ≤ A * (1 + t) ^ 2 := by
    have hmul : exp t * exp (-t / 2) = exp (t / 2) := by
      rw [← exp_add]
      congr 1
      ring
    have hcan : exp (t / 2) * exp (-t / 2) = 1 := by
      rw [← exp_add, show t / 2 + -t / 2 = 0 by ring, exp_zero]
    calc
      _ = |raw S t - exp t| * exp (-t / 2) := by
        rw [← hmul, ← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
      _ ≤ A * exp (t / 2) * (1 + t) ^ 2 * exp (-t / 2) :=
        mul_le_mul_of_nonneg_right (h t ht) (exp_pos _).le
      _ = _ := by
        rw [show A * exp (t / 2) * (1 + t) ^ 2 * exp (-t / 2) =
          A * (1 + t) ^ 2 * (exp (t / 2) * exp (-t / 2)) by ring, hcan, mul_one]
  have hd (t : ℝ) :
      HasDerivAt (fun t => exp (t / 2)) (exp (t / 2) / 2) t :=
    ((hasDerivAt_id' t).div_const 2).exp.congr_deriv (by ring)
  have hc : Continuous (fun t => exp (t / 2) / 2) := by fun_prop
  have hn (t : ℝ) (ht : t ∈ Ioc 0 x) :
      ‖raw S t * (exp (-t / 2) / 2) - exp (t / 2) / 2‖ ≤ A * (1 + x) ^ 2 := by
    have hle : A * (1 + t) ^ 2 ≤ A * (1 + x) ^ 2 := by
      have := ht.1
      gcongr
      exact ht.2
    rw [Real.norm_eq_abs,
      show raw S t * (exp (-t / 2) / 2) - exp (t / 2) / 2 =
        (raw S t * exp (-t / 2) - exp (t / 2)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hp' : 0 ≤ A * (1 + t) ^ 2 := by positivity
    linarith [hrt t ht.1.le, hle]
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := volume) measure_Ioc_lt_top hn
  rw [integral_sub
      (((raw_mono S).intervalIntegrable.mul_continuousOn
        (by fun_prop)).1)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    mass_int, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 x),
    zero_div, exp_zero, Real.norm_eq_abs,
    volume_real_Ioc_of_le hx, sub_zero] at hi
  have hi' := abs_le.mp hi
  have hx' := abs_le.mp (hrt x hx)
  have h3 : 1 ≤ (1 + x) ^ 3 :=
    one_le_pow₀ (show 1 ≤ 1 + x by linarith)
  have hfin :
      A * (1 + x) ^ 2 * x + A * (1 + x) ^ 2 + 1 ≤ (A + 2) * (1 + x) ^ 3 := by
    calc
      _ = A * (1 + x) ^ 3 + 1 := by ring
      _ ≤ _ := by nlinarith only [h3]
  exact abs_le.mpr
    ⟨by linarith [hi'.1, hi'.2, hx'.1, hx'.2, hfin],
      by linarith [hi'.1, hi'.2, hx'.1, hx'.2, hfin]⟩

private def massSlice (x y c u : ℝ) : ℝ :=
  if x + u - width < y ∧ y ≤ x + u then c else 0

private lemma massSlice_eq (x y c : ℝ) :
    massSlice x y c = (Ico (y - x) (y - x + width)).indicator (fun _ => c) := by
  funext u
  have he : (x + u - width < y ∧ y ≤ x + u) ↔ u ∈ Ico (y - x) (y - x + width) := by
    change (x + u - width < y ∧ y ≤ x + u) ↔ (y - x ≤ u ∧ u < y - x + width)
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
  simp only [massSlice, indicator, he]

private lemma massSlice_integrable (x y c : ℝ) :
    IntegrableOn (massSlice x y c) (Ico 0 width) := by
  rw [massSlice_eq]
  exact (integrable_const (μ := volume.restrict (Ico (0 : ℝ) width)) c).indicator
    measurableSet_Ico

private lemma massSlice_integral (x y c : ℝ) :
    (∫ u in Ico 0 width, massSlice x y c u) = tent (x - y) • c := by
  rw [massSlice_eq, setIntegral_indicator measurableSet_Ico, Ico_inter_Ico,
    setIntegral_const, Real.volume_real_Ico]
  congr 1
  change max (min width (y - x + width) - max 0 (y - x)) 0 = max (width - |x - y|) 0
  rcases le_total x y with h | h
  · rw [min_eq_left (show width ≤ y - x + width by linarith),
      max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1; ring
  · rw [min_eq_right (show y - x + width ≤ width by linarith),
      max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1; ring

private lemma ker_mass (S : Set Nat.Primes) (x : ℝ) :
    Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) x =
      ∫ u in Set.Ico 0 Conjectures.Bsd.SeedTests.Window.width,
        mass S (x + u) - mass S (x + u - Conjectures.Bsd.SeedTests.Window.width) := by
  rw [kernel_eq_sum S (fun _ => 1) x (cut S (x + width))
    (fun i hi => ((mem_cut S).mp hi).1)
    (fun i hi he => (mem_cut S).mpr ⟨hi, by linarith [(abs_lt.mp he).1]⟩)]
  have h (u : ℝ) (hu : u ∈ Ico 0 width) : mass S (x + u) - mass S (x + u - width) =
      ∑ i ∈ cut S (x + width), massSlice x (shift i) (weight i) u := by
    unfold mass
    rw [cut_sum S (show x + u ≤ x + width by linarith [hu.2]),
      cut_sum S (show x + u - width ≤ x + width by linarith [hu.2, width_pos]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : shift i ≤ x + u
    · by_cases hb : shift i ≤ x + u - width
      · simp [massSlice, ha, hb, not_lt_of_ge hb]
      · have hc : x + u - width < shift i := lt_of_not_ge hb
        simp [massSlice, ha, hb, hc]
    · have hb : ¬ shift i ≤ x + u - width :=
        fun hj => ha (hj.trans (by linarith [width_pos]))
      simp [massSlice, ha, hb]
  rw [setIntegral_congr_fun measurableSet_Ico h,
    integral_finsetSum _ (fun i _ => massSlice_integrable _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [massSlice_integral, smul_eq_mul]
  ring

private def massBox (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..width, Real.exp (a * x)

private def massMomentR (a : ℝ) : ℝ := massBox a * massBox (-a)

private lemma massTentMoment_eq : tentMoment = massMomentR (1 / 2) := by
  simp [tentMoment, massMomentR, massBox, intervalIntegral.integral_of_le width_pos.le,
    div_eq_mul_inv, mul_comm]

private lemma pole_int (x : ℝ) :
    (∫ u in Ico 0 width, 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) =
      tentMoment * exp (x / 2) := by
  have hd (u : ℝ) : HasDerivAt (fun t => -2 * exp (-(1 / 2) * t))
      (exp (-(1 / 2) * u)) u :=
    (((hasDerivAt_id' u).const_mul (-(1 / 2) : ℝ)).exp.const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hb : massBox (-(1 / 2)) = 2 - 2 * exp (-(1 / 2) * width) := by
    rw [massBox, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, exp_zero]
    ring
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    massTentMoment_eq, massMomentR, hb, massBox, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show (x + u - width) / 2 = (x + u) / 2 + -(1 / 2) * width by ring,
    show (x + u) / 2 = x / 2 + (1 / 2) * u by ring, exp_add, exp_add, exp_add]
  ring

theorem z_poly (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) := by
  obtain ⟨A, hA, h⟩ := mass_est S hS
  refine ⟨16 * A + |tentMoment|, 3, by positivity, fun x hx => ?_⟩
  have ht (t : ℝ) (hle : t ≤ x + width) : |mass S t - 2 * exp (t / 2)| ≤ 8 * A * (1 + x) ^ 3 := by
    have hmax : max t 0 ≤ x + width := max_le hle (by linarith [width_pos])
    have hbase : 1 + max t 0 ≤ 2 * (1 + x) := by linarith [width_lt_half]
    have hb0 : 0 ≤ 1 + max t 0 := by linarith [le_max_right t 0]
    calc
      _ ≤ A * (1 + max t 0) ^ 3 := h t
      _ ≤ A * (2 * (1 + x)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbase 3) hA.le
      _ = _ := by ring
  have hb (u : ℝ) (hu : u ∈ Ico 0 width) :
      ‖mass S (x + u) - mass S (x + u - width) -
        (2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2))‖ ≤ 16 * A * (1 + x) ^ 3 := by
    rw [Real.norm_eq_abs,
      show mass S (x + u) - mass S (x + u - width) -
          (2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) =
        (mass S (x + u) - 2 * exp ((x + u) / 2)) -
          (mass S (x + u - width) - 2 * exp ((x + u - width) / 2)) by ring]
    refine (abs_sub _ _).trans ?_
    calc
      _ ≤ 8 * A * (1 + x) ^ 3 + 8 * A * (1 + x) ^ 3 := add_le_add
        (ht (x + u) (by linarith [hu.2]))
        (ht (x + u - width) (by linarith [hu.2, width_pos]))
      _ = _ := by ring
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ico_lt_top hb
  have hm : Monotone (fun u => mass S (x + u)) := fun a b h => mass_mono S (by linarith)
  have hm' : Monotone (fun u => mass S (x + u - width)) := fun a b h => mass_mono S (by linarith)
  have hi₁ : IntegrableOn (fun u => mass S (x + u) - mass S (x + u - width)) (Ico 0 width) :=
    ((hm.intervalIntegrable (a := -1) (b := width)).sub hm'.intervalIntegrable).1.mono_set
      (fun u hu => ⟨by linarith [hu.1], hu.2.le⟩)
  have hi₂ : IntegrableOn (fun u => 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) (Ico 0 width) :=
    (by fun_prop : Continuous (fun u => 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2))).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  rw [integral_sub hi₁ hi₂, ← ker_mass, pole_int, Real.norm_eq_abs,
    volume_real_Ico_of_le width_pos.le, sub_zero] at hi
  have hmain : |kernel S (fun _ => 1) x - tentMoment * exp (x / 2)| ≤ 16 * A * (1 + x) ^ 3 :=
    hi.trans (mul_le_of_le_one_right (by positivity) (by linarith [width_lt_half]))
  rw [Z, mul_add, ← sub_sub, add_mul]
  refine (abs_sub _ _).trans (add_le_add hmain ?_)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith)).trans
    (one_le_pow₀ (by linarith))) (abs_nonneg _)

end ClosureHwKernelFactsCofiniteAux

theorem Conjectures.Bsd.ClosureHwKernelFactsCofinite :
    ∀ S : Set Nat.Primes, Set.Finite {p : Nat.Primes | p ∉ S} → Conjectures.Bsd.SeedTests.Window.KernelFacts S := by
  intro S hS
  have hZ := ClosureHwKernelFactsCofiniteAux.z_poly S hS
  exact ⟨Conjectures.Bsd.ClosureHwKernelPatchMass S hS, hZ, Conjectures.Bsd.ClosureHwKernelLapZ S hS hZ⟩
