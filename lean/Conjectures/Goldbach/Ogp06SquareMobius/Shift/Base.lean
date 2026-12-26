import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Cover
import Conjectures.Goldbach.Ogp03IntervalOne.Windows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Base.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
The two tests used below are stable under taking an exact p-adic slice.
Keep an arbitrary logarithmic saving in the second term so that summing
over finitely many exceptional primes will still give the required rate.
The divisor interpolation and its fourth moment are from Anon06Mobius.Transfer.
-/
noncomputable section
open Finset Filter
open DeltaTransfer (Cancellation d transfer moment)
open scoped Classical

namespace OGP.Shift

def Tests (η : ℝ) (H k B : ℕ) (s : Finset ℕ) (g : ℕ → ℂ) : Prop :=
  Cancellation s g (2*((H:ℝ)/(Real.log H)^B)) ∨
  ∀ n ∈ s, ¬ ASingle.Typical η H k n

def budget (ε : ℝ) (A H X : ℕ) : ℝ :=
  (X:ℝ)*(Real.log H)^(-1/2+ε) + (H:ℝ)/(Real.log H)^A

def Uniform (W : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ A : ℕ, ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ X : ℕ, X ≤ H → ∀ s : Finset ℕ, s ⊆ Icc 1 X →
        ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Tests η H k B s g →
          ‖∑ n ∈ s, (W n:ℂ)*g n‖ ≤ C * budget ε A H X

lemma log_lim : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma short (A : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ X : ℕ, Real.log X < Real.log H / 2 → (X:ℝ) ≤ (H:ℝ)/(Real.log H)^A := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (show (0:ℝ) < 1/2 by norm_num)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, log_lim.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with H h hlog h1
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr h1
  have hl : 0 < Real.log H := by linarith
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hl.le A),
    abs_of_nonneg (Real.rpow_nonneg hH.le _)] at h
  intro X hx
  rcases X.eq_zero_or_pos with rfl | hp
  · simp only [Nat.cast_zero]; positivity
  have hX : (X:ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
    rw [← Real.log_le_log_iff (Nat.cast_pos.mpr hp) (by positivity), Real.log_rpow hH]
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hX h (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hH]
  norm_num

variable {W : ℕ → ℝ} {H X : ℕ} {s : Finset ℕ} {g : ℕ → ℂ}

lemma by_weight (hW : Weight W) (s : Finset ℕ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖∑ n ∈ s, (W n:ℂ)*g n‖ ≤ ∑ n ∈ s, W n := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW.pos n)]
  exact mul_le_of_le_one_right (hW.pos n) (hg n)

lemma linear (hW : Weight W) : ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, ∀ s : Finset ℕ,
    s ⊆ Icc 1 X → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
      ‖∑ n ∈ s, (W n:ℂ)*g n‖ ≤ D * X := by
  obtain ⟨D,hD,hd⟩ := hW.upper
  refine ⟨D,hD,fun X s hs g hg => (by_weight hW s hg).trans ?_⟩
  rw [show Icc 1 X = Ioc 0 X by ext; simp; omega] at hs
  exact (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hW.pos n)).trans (hd X)

lemma envelope (hW : Weight W) (hd : Power W) (n : ℕ) :
    ‖(W n:ℂ)‖ ≤ (d n:ℝ)^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW.pos _),d]
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [hW.zero]
  | prime_pow p k hp =>
    rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    push_cast
    exact hd _ hp k
  | coprime m n hm hn hc ih jh =>
    rw [hW.mul _ _ hc,hc.card_divisors_mul,Nat.cast_mul,mul_pow]
    exact mul_le_mul ih jh (hW.pos n) (sq_nonneg _)

lemma power_budget {L Y : ℝ} (hl : 1 ≤ L) (hy : 0 ≤ Y) (A : ℕ) :
    (L^(A+8))^3 * (2 * (Y/L^(A+(A+8)*3))) + Y*(1+L)^15/(L^(A+8))^2 ≤
      (2+2^15) * (Y/L^A) := by
  have hl0 : 0 < L := by linarith
  rw [pow_add L A ((A+8)*3),pow_mul L (A+8),add_mul]
  refine add_le_add (le_of_eq (by field_simp)) ?_
  rw [← pow_mul,div_le_iff₀ (by positivity)]
  calc
    _ ≤ Y * (2*L)^15 := by gcongr; linarith
    _ = 2^15 * (Y/L^A) * L^(A+15) := by rw [mul_pow,pow_add]; field_simp
    _ ≤ _ := by gcongr; omega

lemma strong (hW : Weight W) (hd : Power W) (hl : 1 ≤ Real.log H)
    (hs : s ⊆ Icc 1 H) (hg : ∀ n, ‖g n‖ ≤ 1) (A : ℕ)
    (hc : Cancellation s g (2*((H:ℝ)/(Real.log H)^(A+(A+8)*3)))) :
    ‖∑ n ∈ s, (W n:ℂ)*g n‖ ≤ (2+2^15) * (H/(Real.log H)^A) := by
  have hx : 1 ≤ H := by
    by_contra! h
    norm_num [show H = 0 by omega] at hl
  have hl0 : 0 < Real.log H := by linarith
  have hm : (∑ n ∈ s, (d n:ℝ)^4) ≤ (H:ℝ) * (1+Real.log H)^15 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (moment hx)
  refine (transfer (fun n hn => (mem_Icc.mp (hs hn)).1) hg (by positivity)
    (K := (Real.log H)^(A+8)) (by positivity) hc _ (envelope hW hd)
    (by simp [hW.one]) (fun a b h => by rw [hW.mul _ _ h,Complex.ofReal_mul])).trans ?_
  exact (add_le_add_right (div_le_div_of_nonneg_right hm (sq_nonneg _)) _).trans
    (power_budget hl (Nat.cast_nonneg H) A)

theorem base (hW : Weight W) (hd : Power W) : Uniform W := by
  intro ε he he'
  obtain ⟨η,hη,hη',hpool⟩ := Sieve.from_lower hW hd he he'
  refine ⟨η,hη,hη',fun A => ⟨A+(A+8)*3,by omega,?_⟩⟩
  intro k
  obtain ⟨C,hC,ha⟩ := hpool k
  obtain ⟨D,hD,hb⟩ := linear hW
  refine ⟨C+D+(2+2^15),by positivity,?_⟩
  filter_upwards [ha,short A,log_lim.eventually_ge_atTop 1] with H ha ht hl
  intro X hx s hs g hg hc
  have hl0 : 0 < Real.log H := by linarith
  unfold budget
  rcases hc with hc|hc
  · refine (strong hW hd hl (hs.trans (Icc_subset_Icc_right hx)) hg A hc).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left
      (by positivity)) (by positivity) (by positivity)
  by_cases hx' : Real.log H / 2 ≤ Real.log X
  · have hh : s ⊆ (Icc 1 X).filter (fun n => ¬ ASingle.Typical η H k n) :=
      fun n hn => mem_filter.mpr ⟨hs hn,hc n hn⟩
    refine (by_weight hW s hg).trans ((sum_le_sum_of_subset_of_nonneg hh
      (fun n _ _ => hW.pos n)).trans ((ha X hx hx').trans ?_))
    rw [mul_assoc]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity)
  · exact (hb X s hs g hg).trans (mul_le_mul (by linarith) ((ht X (lt_of_not_ge hx')).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity))

end OGP.Shift
