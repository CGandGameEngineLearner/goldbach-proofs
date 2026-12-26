import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.EndpointBasic
section FileEndpointBasic
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

def MangoldtLaw : Prop :=
  ∀ C : ℝ, 2 ≤ C → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ ξ : ℝ,
    (k:ℝ) ^ ((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C →
    ‖∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ / n)‖
        ≤ ε * k

def IntegerLaw : Prop :=
  ∀ C : ℝ, 4 ≤ C → ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℕ), U ^ ((3:ℝ)/2) ≤ |Z| → |Z| ≤ U ^ C →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Icc L R, phase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ)

end Consecutive.Endpoint

end
end
end FileEndpointBasic

-- Runs.EndpointRange
section FileEndpointRange
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

def OnDyad (A δ T C : ℝ) : Prop :=
  ∀ U : ℝ, T ≤ U → ∀ (Z : ℝ) (L R : ℕ), U ^ ((3:ℝ)/2) ≤ |Z| → |Z| ≤ U ^ C →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Icc L R, phase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ)

def ShellBound (k t : ℕ) (H Z : ℝ) : Prop :=
  ∀ L R : ℕ, 4*k/t ≤ L → R ≤ 16*k/t →
    ‖∑ d ∈ Ioc L R, phase (Z / (d : ℝ))‖ ≤ 12 * ((k:ℝ)/t) / H^12

theorem dyad_estimate {k t m L R : ℕ} {A δ T C H Z : ℝ}
    (hd : OnDyad A δ T C) (hc : 4 ≤ C) (hδ : 0 < δ)
    (hk : 0 < k) (ht : 0 < t) (hm : 4 ≤ m) (hm' : m ≤ 8)
    (hh : 0 < H) (hT : T ≤ (k:ℝ)/t) (hA : A * H^12 ≤ ((k:ℝ)/t)^δ)
    (hlo : (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z|)
    (hhi : |Z| ≤ ((k:ℝ)/t)^C)
    (hL : m*k/t ≤ L) (hR : R ≤ 2*m*k/t) :
    ‖∑ n ∈ Ioc L R, phase (Z / (n : ℝ))‖ ≤ m * ((k:ℝ)/t) / H^12 := by
  let U := (m:ℝ) * ((k:ℝ)/t)
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h₁ : (k:ℝ)/t ≤ U := le_mul_of_one_le_left (by positivity) hm₀
  have h₂ : U ≤ 8 * ((k:ℝ)/t) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (by positivity)
  have h₃ : 0 < U := lt_of_lt_of_le (by positivity) h₁
  have h₄ : U ≤ ((L+1:ℕ):ℝ) := by
    have hl := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_of_le hL)
    dsimp [U]
    rw [← mul_div_assoc]
    exact le_of_lt ((div_lt_iff₀ (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hl))
  have h₅ : (R:ℝ) ≤ 2*U := by
    have hr := (Nat.le_div_iff_mul_le ht).mp hR
    dsimp [U]
    rw [← mul_assoc, ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hr)
  rw [show Ioc L R = Icc (L+1) R by ext i; simp only [mem_Ioc, mem_Icc]; omega]
  refine (hd U (hT.trans h₁) Z (L+1) R
    ((Real.rpow_le_rpow h₃.le h₂ (by norm_num)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow (by positivity) h₁ (by linarith))) h₄ h₅).trans ?_
  have he := hA.trans (Real.rpow_le_rpow (by positivity) h₁ hδ.le)
  change A * U ^ (1-δ) ≤ U/H^12
  rw [Real.rpow_sub h₃, Real.rpow_one]
  field_simp
  exact he

theorem shell_estimate {k t : ℕ} {A δ T C H Z : ℝ}
    (hd : OnDyad A δ T C) (hc : 4 ≤ C) (hδ : 0 < δ)
    (hk : 0 < k) (ht : 0 < t) (hh : 0 < H)
    (hT : T ≤ (k:ℝ)/t) (hA : A * H^12 ≤ ((k:ℝ)/t)^δ)
    (hlo : (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z|)
    (hhi : |Z| ≤ ((k:ℝ)/t)^C) : ShellBound k t H Z := by
  intro L R hL hR
  let s := 8*k/t
  have he : Ioc L R = Ioc L (min R s) ∪ Ioc (max L s) R := by
    ext i
    simp only [mem_Ioc, mem_union]
    omega
  have hs : Disjoint (Ioc L (min R s)) (Ioc (max L s) R) := by
    simp only [disjoint_left, mem_Ioc]; intros; omega
  rw [he, sum_union hs]
  refine (norm_add_le _ _).trans ((add_le_add
    (dyad_estimate (m:=4) hd hc hδ hk ht (by decide) (by decide) hh hT hA hlo hhi hL
      (min_le_right R s))
    (dyad_estimate (m:=8) hd hc hδ hk ht (by decide) (by decide) hh hT hA hlo hhi
      (le_max_right L s) hR)).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end Consecutive.Endpoint

end
end
end FileEndpointRange

-- Runs.EndpointDivisors
section FileEndpointDivisors
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

theorem small_prime_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p e : ℕ, 2 ≤ p →
      (e : ℝ) + 1 ≤ B * (((p:ℝ)^e)^ε) := by
  let t := (2:ℝ)^ε - 1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  refine ⟨1 + 1 / t, by linarith [show 0 < 1/t by positivity], ?_⟩
  intro p e hp
  have he : 1 + (e:ℝ) * t ≤ ((p:ℝ)^e)^ε := by
    refine (one_add_mul_le_pow (by linarith : -2 ≤ t) e).trans ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm, Real.rpow_mul_natCast
      (Nat.cast_nonneg p)]
    apply pow_le_pow_left₀ (by linarith)
    rw [show 1 + t = (2:ℝ)^ε by dsimp [t]; ring]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + 1/t))
  field_simp
  nlinarith [show 0 ≤ (e:ℝ) * t^2 by positivity]

theorem divisor_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^ε := by
  obtain ⟨B,hB,h⟩ := small_prime_cost ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2))
  refine ⟨B^T, one_le_pow₀ hB, ?_⟩
  intro n hn
  have hf : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hprod : ∏ p ∈ n.primeFactors, ((p:ℝ) ^ n.factorization p)^ε = (n:ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
    congr 1
    exact_mod_cast hf
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← hprod]
  let small := n.primeFactors.filter (· < T)
  have hs : small.card ≤ T := by
    rw [← card_range T]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < T then B else 1) * ((p:ℝ) ^ n.factorization p)^ε := by
      apply prod_le_prod₀ (by intro; intros; positivity)
      intro p hp
      have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [Nat.cast_add, Nat.cast_one]
      split_ifs with ht
      · exact h p (n.factorization p) hp'
      · rw [one_mul, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm,
          Real.rpow_mul_natCast (Nat.cast_nonneg p)]
        have h₁ : (n.factorization p:ℝ)+1 ≤ (2:ℝ)^(n.factorization p) := by
          exact_mod_cast (Nat.lt_two_pow_self (n:=n.factorization p))
        exact h₁.trans (pow_le_pow_left₀ (by norm_num) (hT p (le_of_not_gt ht)) _)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hs) (by positivity)

end Consecutive.Endpoint

end
end
end FileEndpointDivisors

-- Runs.EndpointScale
section FileEndpointScale
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

structure Good (k U : ℕ) (H ξ : ℝ) : Prop where
  hk : 0 < k
  hH : 1 ≤ H
  hcut : H^12 ≤ (U:ℝ)
  hshort : (U:ℝ)*H^2 ≤ k
  hlog : 1 + Real.log ((16*k:ℕ):ℝ) ≤ H
  htau : ∀ d ∈ Ioc 0 (16*k), (d.divisors.card:ℝ) ≤ H
  hI : ∀ t : ℕ, 0 < t → t ≤ U*U → ShellBound k t H (ξ / t)
  hII : ∀ i j : ℕ, U < i → U < j → i ≠ j → (U+1) * max i j ≤ 16*k →
    ShellBound k (max i j) H (ξ / i - ξ / j)

variable {k U t i j : ℕ} {C A T δ H ξ Z : ℝ}

theorem lower_frequency (hk : 1 ≤ (k:ℝ)) (ht : 0 < t)
    (hξ : (k:ℝ)^((99:ℝ)/50) ≤ |ξ|)
    (hZ : |ξ|/((t:ℝ)^2) ≤ |Z|)
    (hW : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t)
    (hpow : (8:ℝ)^((3:ℝ)/2) ≤ (k:ℝ)^((1:ℝ)/16-1/50)) :
    (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z| := by
  have hk₁ : 0 < (k:ℝ) := by linarith
  have hk₂ : 0 < (k:ℝ) / t := by positivity
  have h := Real.rpow_le_rpow (by positivity) hW (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Real.rpow_mul hk₁.le, show (1:ℝ)/8*(1/2) = 1/16 by norm_num] at h
  rw [Real.rpow_sub hk₁] at hpow
  have hc := (le_div_iff₀ (by positivity : 0 < (k:ℝ)^((1:ℝ)/50))).mp hpow
  have hc' := (mul_le_mul_of_nonneg_right (hc.trans h)
    (Real.rpow_nonneg hk₂.le ((3:ℝ)/2)))
  rw [← Real.rpow_add hk₂, show (1:ℝ)/2 + 3/2 = 2 by norm_num,
    Real.rpow_two] at hc'
  rw [Real.mul_rpow (by norm_num) hk₂.le]
  refine le_trans ?_ ((div_le_div_of_nonneg_right hξ (by positivity : 0 ≤ (t:ℝ)^2)).trans hZ)
  rw [show (99:ℝ)/50 = 2 - 1/50 by norm_num, Real.rpow_sub hk₁, Real.rpow_two]
  rw [div_pow] at hc'
  field_simp at hc' ⊢
  exact hc'

theorem pair_frequency (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) (ξ : ℝ) :
    |ξ|/((max i j:ℕ):ℝ)^2 ≤ |ξ/i - ξ/j| ∧ |ξ/i - ξ/j| ≤ |ξ| := by
  have h₁ : 1 ≤ |(j:ℝ)-i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact (by linarith : 1 ≤ (j:ℝ)-i).trans (le_abs_self _)
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact (by linarith : 1 ≤ -((j:ℝ)-i)).trans (neg_le_abs _)
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : |(j:ℝ)-i| ≤ (i:ℝ)*j := by
    rw [abs_le]
    constructor <;> nlinarith
  have h₃ : (i:ℝ) * j ≤ ((max i j:ℕ):ℝ)^2 := by
    rw [sq]
    gcongr <;> omega
  rw [show ξ/i - ξ/j = ξ*((j:ℝ)-i)/(i*j) by field_simp, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < (i:ℝ)*j)]
  exact ⟨(div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h₃).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) h₁) (by positivity)),
    (div_le_iff₀ (by positivity : 0 < (i:ℝ)*j)).mpr
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))⟩

theorem fit_shell (hd : OnDyad A δ T (8*C)) (hc : 2 ≤ C) (hδ : 0 < δ)
    (hk : 1 ≤ (k:ℝ)) (ht : 0 < t) (hh : 0 < H)
    (hT : T ≤ (k:ℝ)^((1:ℝ)/8)) (hA : A * H^12 ≤ ((k:ℝ)^((1:ℝ)/8))^δ)
    (hW : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t)
    (hpow : (8:ℝ)^((3:ℝ)/2) ≤ (k:ℝ)^((1:ℝ)/16-1/50))
    (hξ : (k:ℝ)^((99:ℝ)/50) ≤ |ξ|) (hξ' : |ξ| ≤ (k:ℝ)^C)
    (hZ : |ξ|/((t:ℝ)^2) ≤ |Z|) (hZ' : |Z| ≤ |ξ|) : ShellBound k t H Z := by
  have hk₀ : 0 < k := by exact_mod_cast (by linarith : 0 < (k:ℝ))
  refine shell_estimate hd (by linarith) hδ hk₀ ht hh (hT.trans hW)
    (hA.trans (Real.rpow_le_rpow (by positivity) hW hδ.le))
    (lower_frequency hk ht hξ hZ hW hpow) ?_
  refine (hZ'.trans hξ').trans ?_
  have h := Real.rpow_le_rpow (by positivity) hW (by linarith : 0 ≤ 8*C)
  rw [← Real.rpow_mul (Nat.cast_nonneg k), show (1:ℝ)/8*(8*C) = C by ring] at h
  exact h

theorem lower_typeI (hk : 1 ≤ (k:ℝ)) (hu : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4))
    (ht : 0 < t) (ht' : t ≤ U*U) : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t := by
  rw [le_div_iff₀ (by positivity : 0 < (t:ℝ))]
  have h₁ : (t:ℝ) ≤ (U:ℝ)*U := by exact_mod_cast ht'
  have h₂ := mul_le_mul hu hu (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)).trans ?_
  have hk' : 0 < (k:ℝ) := by linarith
  rw [← Real.rpow_add hk', ← Real.rpow_add hk']
  exact Real.rpow_le_self_of_one_le hk (by norm_num)

theorem lower_typeII (hk : 1 ≤ (k:ℝ)) (hu : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1)
    (hb : 16 ≤ (k:ℝ)^((1:ℝ)/8)) (ht : 0 < t) (ht' : (U+1)*t ≤ 16*k) :
    (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t := by
  rw [le_div_iff₀ (by positivity : 0 < (t:ℝ))]
  have hk' : 0 < (k:ℝ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (k:ℝ)^((1:ℝ)/8))
  rw [← Real.rpow_add hk', show (1:ℝ)/8+1/8 = 1/4 by norm_num] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hu) (Nat.cast_nonneg t)
  have h₃ : ((U:ℝ)+1)*t ≤ 16*k := by exact_mod_cast ht'
  linarith [h₂.trans h₃]

end Consecutive.Endpoint

end
end
end FileEndpointScale

-- Runs.EndpointWeights
section FileEndpointWeights
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

open scoped ComplexConjugate

def window (k : ℕ) (ξ : ℝ) (m : ℕ) : ℂ :=
  if 4*k < m ∧ m ≤ 16*k then phase (ξ / m) else 0

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem window_le (k : ℕ) (ξ : ℝ) (m : ℕ) : ‖window k ξ m‖ ≤ 1 := by
  unfold window
  split_ifs <;> simp [phase_norm]

theorem phase_exp (ξ : ℝ) (n : ℕ) :
    phase (ξ / n) = Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_sub (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem window_mangoldt (k : ℕ) (ξ : ℝ) :
    ∑ n ∈ Ioc 0 (16*k), (Λ n:ℂ)*window k ξ n =
      ∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ)*Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  rw [show Ioc (4*k) (16*k) = (Ioc 0 (16*k)).filter (fun n => 4*k < n ∧ n ≤ 16*k) by
      ext i; simp only [mem_filter, mem_Ioc]; omega, sum_filter]
  apply sum_congr rfl
  intro n _
  unfold window
  split_ifs <;> simp [phase_exp]

variable {k U i j t : ℕ} {H ξ Z : ℝ}

set_option maxHeartbeats 1600000 in
theorem window_cut (k U : ℕ) (ξ : ℝ) (hi : 0 < i) (hj : 0 < j) :
    (∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))) =
    ∑ d ∈ Ioc (max U (max (4*k/i) (4*k/j))) (min (16*k/i) (16*k/j)),
      (d:ℂ)*phase ((ξ/i - ξ/j)/d) := by
  have hr : Ioc (max U (max (4*k/i) (4*k/j))) (min (16*k/i) (16*k/j)) =
      (Ioc U (16*k)).filter (fun d =>
        (4*k < d*i ∧ d*i ≤ 16*k) ∧ (4*k < d*j ∧ d*j ≤ 16*k)) := by
    ext d
    simp only [mem_Ioc, mem_filter, max_lt_iff, le_min_iff, Nat.div_lt_iff_lt_mul hi,
      Nat.div_lt_iff_lt_mul hj, Nat.le_div_iff_mul_le hi, Nat.le_div_iff_mul_le hj]
    have : d ≤ d*i := Nat.le_mul_of_pos_right d hi
    omega
  rw [hr, sum_filter]
  apply sum_congr rfl
  intro d _
  unfold window
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals try simp
  all_goals try tauto
  rw [mul_assoc, phase_sub, div_mul_eq_div_div_swap,
    div_mul_eq_div_div_swap, div_sub_div_same]

theorem weight_identity (L R : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ Ioc L R, (d:ℂ)*f d) =
      ∑ a ∈ range R, ∑ d ∈ Ioc (max L a) R, f d := by
  have he (a : ℕ) : Ioc (max L a) R = (Ioc L R).filter (a < ·) := by
    ext d; simp only [mem_Ioc, mem_filter]; omega
  simp_rw [he, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have he' : (range R).filter (· < d) = range d := by
    have h := (mem_Ioc.mp hd).2
    ext a; simp only [mem_range, mem_filter]; omega
  rw [← sum_filter, he', sum_const, card_range, nsmul_eq_mul]

theorem weighted_majorant (L R : ℕ) (f : ℕ → ℂ) (B : ℝ)
    (hw : ∀ a : ℕ, ‖∑ d ∈ Ioc (max L a) R, f d‖ ≤ B) :
    ‖∑ d ∈ Ioc L R, (d:ℂ)*f d‖ ≤ R * B := by
  rw [weight_identity]
  refine (norm_sum_le_of_le (n:=fun _ => B) (range R) (fun a _ => hw a)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

theorem window_typeI (g : Good k U H ξ) (ht : 0 < t) (ht' : t ≤ U*U)
    (R : ℕ) (hR : R ≤ 16*k/t) :
    ‖∑ d ∈ Ioc 0 R, window k ξ (t*d)‖ ≤ 12 * ((k:ℝ)/t) / H^12 := by
  have he : ∑ d ∈ Ioc 0 R, window k ξ (t*d) =
      ∑ d ∈ Ioc (4*k/t) R, phase ((ξ/t)/d) := by
    have hu : Ioc (4*k/t) R = (Ioc 0 R).filter (fun d => 4*k < t*d ∧ t*d ≤ 16*k) := by
      ext d
      have hm : d ≤ R → d*t ≤ 16*k := fun e => (Nat.le_div_iff_mul_le ht).mp (e.trans hR)
      rw [mem_Ioc, mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul ht, mul_comm t d]
      have hm' : 4*k < d*t → 0 < d := fun e => Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt e)
      omega
    rw [hu, sum_filter]
    apply sum_congr rfl
    intro d _
    rw [window, Nat.cast_mul, div_div]
  rw [he]
  exact g.hI t ht ht' _ _ le_rfl hR

end Consecutive.Endpoint

end
end
end FileEndpointWeights

-- Runs.EndpointPair
section FileEndpointPair
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

open scoped ComplexConjugate

variable {k U i j L R : ℕ} {H ξ Z : ℝ}

theorem trivial_weight (L R : ℕ) (Z : ℝ) :
    ‖∑ d ∈ Ioc L R, (d:ℂ)*phase (Z / d)‖ ≤ (R:ℝ)^2 := by
  refine (weighted_majorant L R _ R ?_).trans (by rw [sq])
  intro a
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

theorem cast_upper (k i : ℕ) :
    ((16*k/i:ℕ):ℝ) ≤ 16*((k:ℝ)/i) := by
  rw [← mul_div_assoc]
  exact_mod_cast (Nat.cast_div_le (m:=16*k) (n:=i) (α:=ℝ))

theorem wdiagonal (g : Good k U H ξ) (hi : U < i) :
    ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*i))‖ ≤
      256*(k:ℝ)^2/H^12/i := by
  have hi' : 0 < i := by omega
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have he : H^12 ≤ (i:ℝ) := g.hcut.trans (Nat.cast_le.mpr hi.le)
  rw [window_cut k U ξ hi' hi', min_self]
  refine (trivial_weight _ _ _).trans ((pow_le_pow_left₀ (by positivity)
    (cast_upper k i) 2).trans ?_)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))]

theorem woffdiag (g : Good k U H ξ) (hi : U < i) (hj : U < j) (hne : i ≠ j) :
    ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))‖ ≤
      256*(k:ℝ)^2/H^12/((i:ℝ)*j) := by
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  let t := max i j
  have ht : 0 < t := by unfold t; omega
  let L := max U (max (4*k/i) (4*k/j))
  let R := min (16*k/i) (16*k/j)
  have hL : 4*k/t ≤ L :=
    (Nat.div_le_div_left (le_max_left _ _) hi').trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR : R ≤ 16*k/t := by
    dsimp [R,t]
    rcases le_total i j with h|h
    · rw [max_eq_right h]; exact min_le_right _ _
    · rw [max_eq_left h]; exact min_le_left _ _
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  rw [window_cut k U ξ hi' hj']
  by_cases h : L < R
  · have ht' : (U+1)*t ≤ 16*k := by
      apply (Nat.le_div_iff_mul_le ht).mp
      exact ((le_max_left U _).trans_lt h).trans_le hR
    have hw := g.hII i j hi hj hne ht'
    have hr : (R:ℝ) ≤ 16*((k:ℝ)/t) :=
      (Nat.cast_le.mpr hR).trans (cast_upper _ _)
    refine (weighted_majorant L R _ _ (fun a => hw (max L a) R
      (hL.trans (le_max_left _ _)) hR)).trans ?_
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    have hp : (i:ℝ) * j ≤ (t:ℝ)^2 := by
      rw [sq]
      dsimp [t]
      gcongr <;> omega
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity :
      0 ≤ 256*(k:ℝ)^2/H^12) (by positivity) hp)
    field_simp
    nlinarith [sq_nonneg (k:ℝ)]
  · rw [show Ioc L R = ∅ from Ioc_eq_empty_of_le (le_of_not_gt h), sum_empty, norm_zero]
    positivity

theorem weight_kernel (g : Good k U H ξ) :
    ∀ i ∈ Ioc U (16*k), ∀ j ∈ Ioc U (16*k),
      ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))‖ ≤
        256*(k:ℝ)^2/H^12/((i:ℝ)*j) + if i = j then 256*(k:ℝ)^2/H^12/i else 0 := by
  intro i hi j hj
  split_ifs with h
  · subst j
    exact (wdiagonal g (mem_Ioc.mp hi).1).trans (le_add_of_nonneg_left (by positivity))
  · rw [add_zero]
    exact woffdiag g (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1 h

end Consecutive.Endpoint

end
end
end FileEndpointPair

-- Runs.EndpointReady
section FileEndpointReady
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U t i j : ℕ} {C A T δ H ξ Z β : ℝ}

theorem cost_calibration (hk : 1 ≤ (k:ℝ)) (hβ : 0 < β)
    (hlo : 1 + Real.log 16 + 2/β ≤ (k:ℝ)^(β/2)) :
    1 + Real.log ((16*k:ℕ):ℝ) ≤ (k:ℝ)^β := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  have ht : 1 ≤ (k:ℝ)^(β/2) := Real.one_le_rpow hk (by positivity)
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk₀ (β/2))
  rw [Real.log_rpow hk₀] at h
  have hh : Real.log k ≤ (2/β)*(k:ℝ)^(β/2) := by
    field_simp
    linarith
  have hr : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have h' := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ (k:ℝ)^(β/2))
  rw [← Real.rpow_add hk₀, show β/2+β/2 = β by ring] at h'
  push_cast
  rw [Real.log_mul (by norm_num) hk₀.ne']
  nlinarith only [hh, h', mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 + Real.log 16)]

theorem tau_calibration (hk : 1 ≤ (k:ℝ)) (hβ : 0 < β) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^(β/2))
    (hlo : D * (16:ℝ)^(β/2) ≤ (k:ℝ)^(β/2)) :
    ∀ d ∈ Ioc 0 (16*k), (d.divisors.card:ℝ) ≤ (k:ℝ)^β := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  intro d hd'
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd'
  have h : (d:ℝ) ≤ 16*k := by exact_mod_cast hd₁
  refine (hd d hd₀).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h
    (by positivity : 0 ≤ β/2)) (by linarith : 0 ≤ D)).trans ?_
  rw [Real.mul_rpow (by norm_num) hk₀.le, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hlo (by positivity)).trans ?_
  rw [← Real.rpow_add hk₀, show β/2+β/2 = β by ring]

theorem cut_calibration (hk : 1 ≤ (k:ℝ)) (hβ : β ≤ 1/128)
    (hl : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4)) (hu : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1)
    (hb : 16 ≤ (k:ℝ)^((1:ℝ)/8)) :
    ((k:ℝ)^β)^12 ≤ U ∧ (U:ℝ) * ((k:ℝ)^β)^2 ≤ k := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  constructor
  · rw [← Real.rpow_mul_natCast hk₀.le]
    have h : ((k:ℝ)^((1:ℝ)/8))^2 = (k:ℝ)^((1:ℝ)/4) := by
      rw [← Real.rpow_mul_natCast hk₀.le]
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le hk (by norm_num; linarith :
      β * ((12:ℕ):ℝ) ≤ 1/8)).trans ?_
    nlinarith only [h, hu, hb]
  · refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ((k:ℝ)^β)^2)).trans ?_
    rw [← Real.rpow_mul_natCast hk₀.le, ← Real.rpow_add hk₀]
    exact Real.rpow_le_self_of_one_le hk (by norm_num; linarith)

theorem absorb_calibration (hδ : 0 < δ) (hk : 1 ≤ (k:ℝ)) (hβ : β ≤ δ/128) (ha : A ≤ (k:ℝ)^β) :
    A * ((k:ℝ)^β)^12 ≤ ((k:ℝ)^((1:ℝ)/8))^δ := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hk₀.le, ← Real.rpow_add hk₀, ← Real.rpow_mul hk₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num; linarith)

theorem eventually_pow (r : ℝ) (hr : 0 < r) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, A ≤ (k:ℝ)^r :=
  ((tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop A)

theorem ready (hin : IntegerLaw) (hc : 2 ≤ C) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ U : ℕ, ∃ H : ℝ, M ≤ H ∧
      ∀ ξ : ℝ, (k:ℝ)^((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C → Good k U H ξ := by
  obtain ⟨A, δ, _, hδ, h⟩ := hin (8*C) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  let β := min ((1:ℝ)/128) (δ/128)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨D,hD,hd⟩ := divisor_cost (β/2) (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    eventually_pow β hb M, eventually_pow β hb A,
    eventually_pow (β/2) (by positivity) (1 + Real.log 16 + 2/β),
    eventually_pow (β/2) (by positivity) (D * (16:ℝ)^(β/2)),
    eventually_pow (1/8) (by norm_num) T, eventually_pow (1/8) (by norm_num) 16,
    eventually_pow (1/16-1/50) (by norm_num) ((8:ℝ)^((3:ℝ)/2))] with
      k hk hM hA hlog htau hT' hm hpow
  let U := Nat.floor ((k:ℝ)^((1:ℝ)/4))
  have hU₁ : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4) := Nat.floor_le (by positivity)
  have hU₂ : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh : 1 ≤ (k:ℝ)^β := Real.one_le_rpow hk' hb.le
  have hcut := cut_calibration hk' (show β ≤ 1/128 from min_le_left _ _) hU₁ hU₂ hm
  have hA' := absorb_calibration hδ hk' (min_le_right _ _) hA
  refine ⟨U, (k:ℝ)^β, hM, ?_⟩
  intro ξ hξ hξ'
  refine ⟨hk, hh, hcut.1, hcut.2, cost_calibration hk' hb hlog,
    tau_calibration hk' hb hD hd htau, ?_, ?_⟩
  · intro t ht ht'
    have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    refine fit_shell hT hc hδ hk' ht (by linarith) hT' hA'
      (lower_typeI hk' hU₁ ht ht') hpow hξ hξ' ?_ ?_
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      exact div_le_self (abs_nonneg _) ht₁
  · intro i j hi hj hn ht
    have hff := pair_frequency (by omega : 0 < i) (by omega : 0 < j) hn ξ
    have ht' : 0 < max i j := by omega
    exact fit_shell hT hc hδ hk' ht' (by linarith) hT' hA'
      (lower_typeII hk' hU₂ hm ht' ht) hpow hξ hξ' hff.1 hff.2

end Consecutive.Endpoint

end
end
end FileEndpointReady

-- Runs.EndpointBudget
section FileEndpointBudget
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U : ℕ} {H ξ : ℝ}

theorem log_envelope (g : Good k U H ξ) {d : ℕ} (hd : d ≤ 16*k) :
    Real.log d ≤ H := by
  rcases eq_or_ne d 0 with h | h
  · subst d
    simp
    exact zero_le_one.trans g.hH
  · have h₁ := Real.log_le_log (by positivity : (0:ℝ) < d) (Nat.cast_le.mpr hd)
    linarith [g.hlog]

theorem short_budget (g : Good k U H ξ) :
    U * Real.log U ≤ (k:ℝ)/H := by
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have h₁ : (U:ℝ) ≤ k := (le_mul_of_one_le_right (Nat.cast_nonneg U)
    (one_le_pow₀ g.hH (n:=2))).trans g.hshort
  have h₂ : U ≤ 16*k := (Nat.cast_le.mp h₁).trans (by omega)
  rw [le_div_iff₀ hh]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_envelope g h₂)
    (Nat.cast_nonneg _)) hh.le).trans ?_
  simpa [mul_assoc,sq] using g.hshort

def cost (k : ℕ) (H : ℝ) (d : ℕ) : ℝ := 12 * ((k:ℝ)/d) / H^12

theorem first_budget (g : Good k U H ξ) (V : ℕ) :
    Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min V (16*k)), cost k H d) ≤ 12*k/H := by
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have hh' : ∑ d ∈ Ioc 0 (min V (16*k)), (d:ℝ)⁻¹ ≤ H := by
    have h := (harmonic_le_one_add_log _).trans g.hlog
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast] at h
    refine le_trans ?_ h
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => by positivity)
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
    exact mem_Icc.mpr ⟨by omega,(le_min_iff.mp h₂).2⟩
  have he : (∑ d ∈ Ioc 0 (min V (16*k)), cost k H d) =
      (12*(k:ℝ)/H^12) * ∑ d ∈ Ioc 0 (min V (16*k)), (d:ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl (fun d _ => by unfold cost; rw [div_eq_mul_inv]; ring)
  rw [he]
  have hlog := log_envelope g (le_refl (16*k))
  refine (mul_le_mul hlog (mul_le_mul_of_nonneg_left hh' (by positivity))
    (by positivity) hh.le).trans ?_
  field_simp
  exact le_mul_of_one_le_left (Nat.cast_nonneg k) (one_le_pow₀ g.hH)

theorem final_budget (g : Good k U H ξ) {s t : ℝ}
    (hs : s ≤ 32*k/H)
    (ht : t ≤ U * Real.log U +
      2 * Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min U (16*k)), cost k H d) +
      Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min (U*U) (16*k)), cost k H d) + s) :
    t ≤ 69*k/H := by
  have h₁ := short_budget g
  have h₂ := first_budget g U
  have h₃ := first_budget g (U*U)
  rw [div_eq_mul_inv] at hs h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,hs,ht]

end Consecutive.Endpoint

end
end
end FileEndpointBudget
