import Mathlib
import Conjectures.Goldbach.AtgDyadicDiagonal
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.RoughMaximalConvolutionLevelForVaryingPrimeRows
import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples
import Conjectures.Goldbach.RoughAlignedDensitiesForTwoDivisorWeights
import Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare
import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail
-- SPDX-License-Identifier: Apache-2.0

-- Adapted from Conjectures.Goldbach.PortHarmonicDivisorMoment.
open Finset Real

namespace ShortSigned.DivisorPower

noncomputable def tau (k : ℕ) : ℝ := (k.divisors.card : ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

theorem harmonic_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hN1 : 1 ≤ N + 1 := by omega
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
      have hN2pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hset : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 2 ∉ Icc 1 (N + 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hmax1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hN1)
      have hmax2 : max (1 : ℝ) ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hlog_step : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hN2pos.ne' hNpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN2pos hNpos)
        have h2 : 1 - (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

theorem sum_dvd_Icc_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  have h1 : ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f n else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := by simp only [mem_Icc] at hn; omega
    have hNle : n ≤ N := (mem_Icc.1 hn).2
    have hsub : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hnpos.ne', and_true, ne_eq,
        not_false_eq_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hNle⟩, hd⟩,
        fun h => h.2⟩
    rw [← Finset.sum_filter, ← hsub, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hdpos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).1 hk.2
  · intro n hn
    simp only [mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) * ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
          have hτ : tau (d * k) ^ r ≤ tau d ^ r * tau k ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
          rw [Nat.cast_mul, show tau d ^ r / (d : ℝ) * (tau k ^ r / (k : ℝ)) =
            (tau d ^ r * tau k ^ r) / ((d : ℝ) * (k : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hτ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

end ShortSigned.DivisorPower

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open Conjectures.Goldbach

def L (n : ℕ) := 1 + Real.log n
def s (n : ℕ) := (L n) ^ (1/1200:ℝ)
def X (n : ℕ) := (n:ℝ) ^ (1/1000:ℝ)
def τ (n : ℕ) := (n.divisors.card:ℝ)
def U₀ (n : ℕ) := (n:ℝ) / (3*l n)
def V (B n : ℕ) := ⌊(cut n:ℝ)/L n^B⌋₊
def Z (n : ℕ) := ⌊X n^50⌋₊
def P (n : ℕ) := L n^40

variable {n m k : ℕ}

theorem L_one (n : ℕ) : 1 ≤ L n := le_add_of_nonneg_right (log_natCast_nonneg _)
theorem L_pos (n : ℕ) : 0 < L n := zero_lt_one.trans_le (L_one _)
theorem s_one (n : ℕ) : 1 ≤ s n := one_le_rpow (L_one _) (by norm_num)
theorem s_pos (n : ℕ) : 0 < s n := zero_lt_one.trans_le (s_one _)
theorem X_pos (hn : 0 < n) : 0 < X n := by unfold X; positivity
theorem s_pow (n : ℕ) : s n^1200 = L n := by
  rw [s,← Real.rpow_mul_natCast (L_pos _).le]
  norm_num
theorem X_pow (n : ℕ) : X n^1000 = n := by
  rw [X,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
theorem nat_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem L_top : Tendsto L atTop atTop := tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp nat_top)
theorem s_top : Tendsto s atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1200)).comp L_top
theorem X_top : Tendsto X atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp nat_top

theorem log_absorb (C : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, C*(Real.log y)^k ≤ y^r := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).const_mul_left C).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_ge_atTop 0] with y hy hy0
  simp only [Real.rpow_natCast,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hy0 r)] at hy
  exact (le_abs_self _).trans hy

theorem s_absorb (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log (L n))^k ≤ s n :=
  L_top.eventually (log_absorb C k (by norm_num : (0:ℝ) < 1/1200))

theorem X_absorb (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, L n^k ≤ X n := by
  filter_upwards [L_top.eventually_ge_atTop 2,
    nat_top.eventually (log_absorb (2^k) k (by norm_num : (0:ℝ) < 1/1000))] with n h hh
  rw [← mul_pow] at hh
  exact (pow_le_pow_left₀ (L_pos n).le (show L n ≤ 2*Real.log n by unfold L at *; linarith) k).trans hh

theorem X_tau (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ n → τ m ^ r ≤ X n := by
  obtain ⟨C,hC,hτ⟩ := DivisorCountSubpower (1/(2000*(r+1))) (by positivity)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2000)).comp nat_top
  filter_upwards [ht.eventually_ge_atTop (C^r),eventually_ge_atTop 1] with n hc hn m hm hmn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  change C^r ≤ (n:ℝ)^(1/2000:ℝ) at hc
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ m hm) r).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  calc
    _ ≤ (n:ℝ)^(1/2000:ℝ)*(n:ℝ)^(1/2000:ℝ) := by
      refine mul_le_mul hc ?_ (by positivity) (by positivity)
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn) (by positivity)).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le hn1
      field_simp
      linarith
    _ = X n := by rw [← Real.rpow_add (by positivity),X]; norm_num

theorem τ_one (hn : 1 ≤ n) : 1 ≤ τ n := by
  have hh : 1 ≤ n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
  unfold τ; exact_mod_cast hh

theorem τ_harmonic (k : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n) :
    ∑ d ∈ Icc 1 m, τ d^k / (d:ℝ) ≤ L n^(2^k:ℕ) := by
  have hh := DivisorPower.sum_tau_pow_div_le k n
  rw [max_eq_right (by exact_mod_cast hn : (1:ℝ) ≤ n)] at hh
  exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hmn)
    (fun i _ _ => by unfold τ; positivity)) hh

theorem cut_up (n : ℕ) : (cut n:ℝ) ≤ X n^250 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold X; positivity) (by decide : 4 ≠ 0)).mp
  rw [← pow_mul,show 250*4=1000 by decide,X_pow]
  exact_mod_cast (show (cut n)^4 ≤ n by
    rw [cut,show 4=2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _))

theorem cut_lo (n : ℕ) : X n^250 < (cut n:ℝ)+1 := by
  by_contra! hh
  have hu := pow_le_pow_left₀ (by positivity) hh 4
  rw [← pow_mul,show 250*4=1000 by decide,X_pow] at hu
  apply (not_lt.mpr hu)
  exact_mod_cast (show n < (cut n+1)^4 by
    rw [cut,show 4=2*2 by decide,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']; omega)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

structure Size (n : ℕ) : Prop where
  big : 10000 ≤ n
  more : 100000 ≤ s n
  logs : Real.log (L n) ≤ s n
  power : L n^1000 ≤ X n
  divisor : ∀ m : ℕ, 1 ≤ m → m ≤ n → τ m^100 ≤ X n

variable {n d k : ℕ}

theorem sizes : ∀ᶠ n : ℕ in atTop, Size n := by
  filter_upwards [eventually_ge_atTop 10000,s_top.eventually_ge_atTop 100000,
    s_absorb 1 1,X_absorb 1000,X_tau 100] with n h1 h2 h3 h4 h5
  exact ⟨h1,h2,by simpa using h3,h4,h5⟩

theorem s_le (n : ℕ) : s n ≤ L n := (le_self_pow₀ (s_one n)
  (show 1200 ≠ 0 by decide)).trans_eq (s_pow n)

theorem Size.pos (h : Size n) : 0 < n := (by decide : 0 < 10000).trans_le h.big
theorem Size.nr (h : Size n) : 0 < (n:ℝ) := by exact_mod_cast h.pos
theorem Size.large (h : Size n) : 100000 ≤ L n := h.more.trans (s_le n)
theorem Size.lp (h : Size n) : 100 ≤ l n := by
  unfold l; have := h.large; unfold L at this; linarith
theorem Size.xL (h : Size n) : L n ≤ X n :=
  (le_self_pow₀ (L_one n) (by decide : 1000 ≠ 0)).trans h.power
theorem Size.xbig (h : Size n) : 100000 ≤ X n := h.large.trans h.xL
theorem Size.x1 (h : Size n) : 1 ≤ X n := (L_one n).trans h.xL
theorem Size.xp (h : Size n) : 0 < X n := X_pos h.pos
theorem Size.xpow (h : Size n) (hk : k ≤ 1000) : X n ^ k ≤ n :=
  (pow_le_pow_right₀ h.x1 hk).trans_eq (X_pow n)
theorem Size.lpow (h : Size n) (hk : k ≤ 1000) : L n ^ k ≤ X n :=
  (pow_le_pow_right₀ (L_one _) hk).trans h.power

theorem Size.xstep (h : Size n) {u : ℝ} (hu : u ≤ X n) (k : ℕ) :
    u * X n^k ≤ X n^(k+1) := by
  rw [pow_succ,mul_comm u]; exact mul_le_mul_of_nonneg_left hu (pow_nonneg h.xp.le _)

set_option maxRecDepth 4096 in
theorem Size.cut_low (h : Size n) : X n^249 ≤ (cut n:ℝ) := by
  have hh := h.xstep (by linarith only [h.xbig] : 2 ≤ X n) 249
  have h1 := one_le_pow₀ h.x1 (n := 249)
  norm_num only [Nat.reduceAdd] at hh
  have aux {u v w : ℝ} (ha : 1 ≤ u) (hb : 2*u ≤ v) (hc : v < w+1) : u ≤ w := by linarith
  exact aux h1 hh (cut_lo n)

theorem Size.cut_one (h : Size n) : 1 ≤ cut n := by
  exact_mod_cast (one_le_pow₀ h.x1).trans h.cut_low

theorem Size.cut_n (h : Size n) : cut n ≤ n := by
  exact_mod_cast (cut_up n).trans (h.xpow (by decide))

theorem Size.Z_low (h : Size n) : X n^49 ≤ (Z n:ℝ) := by
  have hh := h.xstep (by linarith only [h.xbig] : 2 ≤ X n) 49
  have h1 := one_le_pow₀ h.x1 (n := 49)
  have ht : X n^50 < (Z n:ℝ)+1 := Nat.lt_floor_add_one _
  norm_num only [Nat.reduceAdd] at hh
  linarith only [hh,h1,ht]

theorem Size.Z_up (h : Size n) : (Z n:ℝ) ≤ X n^50 :=
  Nat.floor_le (pow_nonneg h.xp.le _)

theorem Size.Z_one (h : Size n) : 1 ≤ Z n := by
  exact_mod_cast (one_le_pow₀ h.x1).trans h.Z_low

theorem Size.Z_n (h : Size n) : Z n ≤ n := by
  exact_mod_cast h.Z_up.trans (h.xpow (by decide))

theorem Size.Z_limit (h : Size n) : Z n^5 ≤ n := by
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) h.Z_up 5
  rw [← pow_mul] at ht
  exact_mod_cast ht.trans (h.xpow (by decide))

theorem Size.Z_log (h : Size n) : L n ≤ 30 * Real.log (Z n) := by
  have hh := Real.log_le_log (pow_pos h.xp 49) h.Z_low
  have he := congrArg Real.log (X_pow n)
  rw [Real.log_pow] at hh he
  push_cast at hh he
  have hl := h.large
  unfold L at hl ⊢
  linarith only [he,hh,hl]

structure Ready (B n : ℕ) : Prop extends Size n where
  powers : L n^B ≤ X n
  shrink : (2*(B:ℝ)+2000)*Real.log (L n) ≤ s n

variable {B : ℕ}

theorem ready_ev (B : ℕ) : ∀ᶠ n : ℕ in atTop, Ready B n := by
  filter_upwards [sizes,X_absorb B,s_absorb (2*B+2000) 1] with n h hh h1
  exact ⟨h,hh,by simpa only [pow_one] using h1⟩

theorem V_up (B n : ℕ) : (V B n:ℝ) * L n^B ≤ cut n := by
  have hl := L_pos n
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem V_le (B n : ℕ) : V B n ≤ cut n := by
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (V B n)) (one_le_pow₀ (L_one n))).trans
    (V_up B n)

theorem Ready.V_low (h : Ready B n) : X n^247 ≤ (V B n:ℝ) := by
  have hl := L_pos n
  have h1 : X n^248 ≤ (cut n:ℝ)/L n^B := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (h.xstep h.powers 248).trans h.cut_low
  have hh := h.xstep (by linarith only [h.xbig] : 2 ≤ X n) 247
  have hu := one_le_pow₀ h.x1 (n := 247)
  have ht : (cut n:ℝ)/L n^B < (V B n:ℝ)+1 := Nat.lt_floor_add_one _
  norm_num only [Nat.reduceAdd] at hh
  linarith only [hh,h1,ht,hu]

theorem Ready.V_one (h : Ready B n) : 1 ≤ V B n := by
  exact_mod_cast (one_le_pow₀ h.x1).trans h.V_low

theorem Ready.ratio (h : Ready B n) : (cut n:ℝ) ≤ 2*(V B n:ℝ)*L n^B := by
  have hl := L_pos n
  have ht : (cut n:ℝ)/L n^B < (V B n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← div_le_iff₀ (by positivity)]
  have hh : 1 ≤ (V B n:ℝ) := by exact_mod_cast h.V_one
  linarith

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open AnalyticNumberTheory.PrimeDistribution

def ω (d : ℕ) := d.primeFactors.card
def coeff (r : ℝ) (d : ℕ) := r ^ ω d / (d:ℝ)
def smallWeight (d : ℕ) := (4/5:ℝ)^ω d
def bigWeight (d : ℕ) := (5/4:ℝ)^ω d
def light (d : ℕ) := (1/4:ℝ)^ω d

variable {p n : ℕ} {r : ℝ}

theorem coeff_zero (r : ℝ) : coeff r 0 = 0 := by simp [coeff]
theorem coeff_one (r : ℝ) : coeff r 1 = 1 := by simp [coeff,ω]
theorem coeff_nn (hr : 0 ≤ r) (d : ℕ) : 0 ≤ coeff r d := by unfold coeff; positivity

theorem coeff_mul (r : ℝ) {u v : ℕ} (h : u.Coprime v) :
    coeff r (u*v) = coeff r u * coeff r v := by
  by_cases hu : u = 0
  · simp [hu,coeff_zero]
  by_cases hv : v = 0
  · simp [hv,coeff_zero]
  simp only [coeff,ω,Nat.primeFactors_mul hu hv,card_union_of_disjoint h.disjoint_primeFactors,
    pow_add,Nat.cast_mul,div_mul_div_comm]

theorem local_coeff (r : ℝ) (hp : p.Prime) :
    HasSum (fun j : ℕ => coeff r (p^j)) (1+r/((p:ℝ)-1)) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hh := (hasSum_geometric_of_lt_one (by positivity) hi).mul_left (r/p)
  have he (j : ℕ) : coeff r (p^(j+1)) = r/p * ((p:ℝ)⁻¹)^j := by
    rw [coeff,ω,Nat.primeFactors_pow p (by omega : j+1 ≠ 0),hp.primeFactors,card_singleton,
      pow_one,Nat.cast_pow,pow_succ,inv_pow]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simp only [he,sum_range_one,pow_zero,coeff_one]
  convert hh using 1
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp
  ring

theorem harmonic_prod (hr : 0 ≤ r) (n : ℕ) :
    (∑ d ∈ Icc 1 n, coeff r d) ≤ ∏ p ∈ n.primesLE, (1+r/((p:ℝ)-1)) := by
  have hs : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖coeff r (p^j)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (coeff_nn hr _)] using
      (local_coeff r hp).summable
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (coeff_one r) (fun h => coeff_mul r h) hs (n+1)).2
  have hp : (n+1).primesBelow = n.primesLE := by
    ext p; rw [Nat.mem_primesBelow,Nat.mem_primesLE,Nat.lt_succ_iff]
  have hu := hh.tsum_eq
  rw [hp] at hu
  have hi : Summable ((n+1).smoothNumbers.indicator (coeff r)) :=
    summable_subtype_iff_indicator.mp hh.summable
  calc
    _ = ∑ d ∈ Icc 1 n, (n+1).smoothNumbers.indicator (coeff r) d := by
      refine sum_congr rfl fun d hd => ?_
      exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hd).1
        (Nat.lt_succ_of_le (mem_Icc.mp hd).2)) _).symm
    _ ≤ ∑' d, (n+1).smoothNumbers.indicator (coeff r) d :=
      hi.sum_le_tsum _ (fun _ _ => Set.indicator_nonneg (fun d _ => coeff_nn hr d) _)
    _ = _ := by
      rw [← tsum_subtype (n+1).smoothNumbers (coeff r),hu]
      exact prod_congr rfl fun p h => (local_coeff r (Nat.mem_primesLE.mp h).2).tsum_eq

def Mert := meisselMertensConstant + 2*mertensOneBound / Real.log 2
def Eul := Mert + 2*(π^2/6)

theorem mertens_hi {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p:ℝ)⁻¹) ≤ Real.log (Real.log x) + Mert := by
  have hl := Real.log_le_log zero_lt_two hx
  have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh := (abs_le.mp (abs_mertens_two_sub_le hx)).2
  unfold Mert
  linarith only [hh,div_le_div_of_nonneg_left (mul_nonneg zero_le_two mertensOneBound_pos.le) h1 hl]

theorem prime_reciprocal_bound (hn : 2 ≤ n) :
    ∑ p ∈ n.primesLE, 1/((p:ℝ)-1) ≤ Real.log (L n) + Eul := by
  have hm := mertens_hi (by exact_mod_cast hn : 2 ≤ (n:ℝ))
  rw [Nat.floor_natCast] at hm
  have hz := hasSum_zeta_two.summable.sum_le_tsum n.primesLE (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at hz
  have hl : Real.log (Real.log n) ≤ Real.log (L n) :=
    Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (by unfold L; linarith)
  refine (sum_le_sum (g := fun p : ℕ => (p:ℝ)⁻¹+2*(1/(p:ℝ)^2)) (fun p hp => ?_)).trans ?_
  · have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have ht : 0 < (p:ℝ)-1 := by linarith
    field_simp
    linarith
  · rw [sum_add_distrib,← mul_sum,Eul]
    linarith only [hm,hz,hl]

theorem harmonic_weight (hr : 0 ≤ r) (hn : 2 ≤ n) :
    (∑ d ∈ Icc 1 n, coeff r d) ≤ Real.exp (r*Eul) * L n^r := by
  refine (harmonic_prod hr _).trans ?_
  refine (prod_le_prod₀ (g := fun p : ℕ => Real.exp (r/((p:ℝ)-1))) (fun p hp => by
    have : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    positivity) (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)).trans ?_
  rw [← Real.exp_sum,Real.rpow_def_of_pos (L_pos n),← Real.exp_add,Real.exp_le_exp]
  have he : ∀ p : ℕ, r/((p:ℝ)-1) = r*(1/((p:ℝ)-1)) := by intro p; ring
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (prime_reciprocal_bound hn) hr).trans_eq (by ring)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

def harm (D : Finset ℕ) := ∑ d ∈ D, 1/(d:ℝ)
def down (D : Finset ℕ) := ∀ d ∈ D, 1 ≤ d ∧ ∀ e : ℕ, e ∣ d → e ∈ D
def safe (B : Finset ℕ) (z : ℕ) :=
  (Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ B, ¬p ∣ d)
def survive (B : Finset ℕ) := ∏ p ∈ B, (1-(p:ℝ)⁻¹)

variable {p z : ℕ} {B D : Finset ℕ}

theorem harm_nn (D : Finset ℕ) : 0 ≤ harm D := sum_nonneg fun _ _ => by positivity
theorem harm_eq (z : ℕ) : harm (Icc 1 z) = (harmonic z:ℝ) := by
  rw [harm,harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem harm_mul (h : down D) (p : ℕ) :
    harm (D.filter (p ∣ ·)) ≤ (p:ℝ)⁻¹ * harm D := by
  have he (d : ℕ) (hd : d ∈ D.filter (p ∣ ·)) : p*(d/p) = d :=
    Nat.mul_div_cancel' (mem_filter.mp hd).2
  rw [harm,harm,mul_sum]
  refine sum_le_sum_of_injOn (fun d => d/p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb h'
    exact (he a ha).symm.trans ((congrArg (p*·) h').trans (he b hb))
  · intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact (h d (mem_filter.mp hd).1).2 _ (Nat.div_dvd_of_dvd (mem_filter.mp hd).2)
  · intro d hd
    have hh : (p:ℝ)*↑(d/p:ℕ)=d := by exact_mod_cast he d hd
    simp only [one_div,← mul_inv,hh,le_refl]

theorem down_icc (z : ℕ) : down (Icc 1 z) := by
  intro d hd
  obtain ⟨hd0,hdz⟩ := mem_Icc.mp hd
  exact ⟨hd0,fun e he => mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hd0,(Nat.le_of_dvd hd0 he).trans hdz⟩⟩

theorem down_safe (B : Finset ℕ) (z : ℕ) : down (safe B z) := by
  intro d hd
  obtain ⟨hd1,hs,hp⟩ := mem_filter.mp hd
  obtain ⟨hd0,hh⟩ := down_icc z d hd1
  refine ⟨hd0,fun e he => mem_filter.mpr ⟨hh e he,?_,fun p hb hpe => hp p hb (hpe.trans he)⟩⟩
  exact fun x hx => hs x (hx.trans he)

theorem prime_sq_le (z : ℕ) :
    (∑ p ∈ z.primesLE, 1/(p:ℝ)^2) ≤ 4/5 := by
  have h1 : 1 ∉ z.primesLE := fun h => (by decide : ¬Nat.Prime 1) (Nat.mem_primesLE.mp h).2
  have hh := hasSum_zeta_two.summable.sum_le_tsum (insert 1 z.primesLE) (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq,sum_insert h1,Nat.cast_one] at hh
  nlinarith only [hh,Real.pi_pos,Real.pi_lt_d2]

theorem safe_empty (z : ℕ) : harm (Icc 1 z) / 5 ≤ harm (safe ∅ z) := by
  let D := Icc 1 z
  have hbad : harm (D.filter (fun d => ¬Squarefree d)) ≤
      ∑ p ∈ z.primesLE, harm (D.filter (p*p ∣ ·)) := by
    simp only [harm,sum_filter]
    rw [sum_comm (s := z.primesLE)]
    refine sum_le_sum fun d hd => ?_
    by_cases hs : Squarefree d
    · rw [ite_eq_right (not_not.mpr hs)]
      exact sum_nonneg fun _ _ => by split <;> positivity
    · rw [ite_eq_left hs]
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,hpd⟩ := hs
      have hq : p ∈ z.primesLE := (Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (mem_Icc.mp hd).1 ((dvd_mul_right p p).trans hpd)).trans (mem_Icc.mp hd).2,hp⟩)
      refine le_trans ?_ (single_le_sum (f := fun p => if p*p ∣ d then 1/(d:ℝ) else 0)
        (fun _ _ => by split <;> positivity) hq)
      rw [ite_eq_left hpd]
  have he : (∑ p ∈ z.primesLE, harm (D.filter (p*p ∣ ·))) ≤ 4/5 * harm D := by
    refine (sum_le_sum (fun p _ => harm_mul (down_icc z) (p*p))).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (harm_nn _)
    simpa only [← sq,Nat.cast_pow,one_div] using prime_sq_le z
  have hs : safe ∅ z = D.filter Squarefree := by ext; simp [D,safe]
  have hh : harm (D.filter Squarefree) + harm (D.filter (fun d => ¬Squarefree d)) = harm D :=
    sum_filter_add_sum_filter_not D Squarefree _
  rw [hs]
  change harm D / 5 ≤ _
  linarith only [hh,hbad,he]

theorem safe_bound (z : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    survive B * (harm (Icc 1 z)/5) ≤ harm (safe B z) := by
  induction B using Finset.induction with
  | empty => simpa [survive] using safe_empty z
  | insert p B hp ih =>
    have hpp := hB p (mem_insert_self _ _)
    have h1 : 1 < (p:ℝ) := by exact_mod_cast hpp.one_lt
    have he : safe (insert p B) z = (safe B z).filter (fun d => ¬p ∣ d) := by
      ext d; simp only [safe,mem_filter,forall_mem_insert]; tauto
    have hh : harm ((safe B z).filter (p ∣ ·)) + harm ((safe B z).filter (fun d => ¬p ∣ d)) =
        harm (safe B z) := sum_filter_add_sum_filter_not (safe B z) (p ∣ ·) _
    have hu : survive (insert p B) = (1-(p:ℝ)⁻¹)*survive B := by rw [survive,survive,prod_insert hp]
    rw [he,hu,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (fun _ h => hB _ (mem_insert_of_mem h)))
      (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h1).le)).trans ?_
    linarith only [hh,harm_mul (down_safe B z) p]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

def banned (n b : ℕ) := (Nat.primesLE ⌊P n⌋₊) ∪ b.primeFactors
variable {n b p : ℕ} {B : Finset ℕ}

theorem banned_prime (n b p : ℕ) (hp : p ∈ banned n b) : p.Prime := by
  rcases mem_union.mp hp with h|h
  · exact (Nat.mem_primesLE.mp h).2
  · exact Nat.prime_of_mem_primeFactors h

theorem omega_le (hb : 0 < b) : (ω b:ℝ) ≤ 2*Real.log b := by
  have hu : 2^ω b ≤ b := by
    refine le_trans ?_ (Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b))
    rw [ω,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by decide) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^ω b)
    (by exact_mod_cast hu : (2:ℝ)^ω b ≤ b)
  rw [Real.log_pow] at hh
  nlinarith only [hh,Real.log_two_gt_d9,show 0 ≤ (ω b:ℝ) by positivity]

theorem factors_hi (h : Size n) (hb : 1 ≤ b) (hbn : b ≤ n^3) :
    ∑ p ∈ b.primeFactors \ Nat.primesLE ⌊P n⌋₊, (p:ℝ)⁻¹ ≤ 1 := by
  have hl := L_pos n
  have hp : 0 < P n := by unfold P; positivity
  have hh : (b.primeFactors.card:ℝ) ≤ 6 * L n := by
    have hu := Real.log_le_log (by exact_mod_cast hb : (0:ℝ)<b)
      (by exact_mod_cast hbn : (b:ℝ) ≤ (n:ℝ)^3)
    rw [Real.log_pow,Nat.cast_ofNat] at hu
    unfold L
    exact (omega_le hb).trans (by linarith only [hu])
  have he : 6 * L n ≤ P n := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 6 ≤ L n) hl.le).trans ?_
    rw [← sq]; exact pow_le_pow_right₀ (L_one n) (by decide : 2 ≤ 40)
  refine (sum_le_sum (g := fun _ => (P n)⁻¹) (fun p h' => ?_)).trans ?_
  · obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h'
    exact inv_anti₀ hp (Nat.lt_of_floor_lt (lt_of_not_ge fun hx =>
      h2 (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_of_mem_primeFactors h1⟩))).le
  · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hp]
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (hh.trans he)

theorem survive_pos (hB : ∀ p ∈ B, p.Prime) : 0 < survive B := by
  refine prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast (hB p hp).one_lt

theorem survive_inv (hB : ∀ p ∈ B, p.Prime) :
    (survive B)⁻¹ ≤ Real.exp (2 * (∑ p ∈ B, (p:ℝ)⁻¹)) := by
  rw [survive,← prod_inv_distrib,mul_sum,Real.exp_sum]
  have h1 (p : ℕ) (hp : p ∈ B) : 1 < (p:ℝ) := by exact_mod_cast (hB p hp).one_lt
  refine prod_le_prod₀ (fun p hp =>
    inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (h1 _ hp)).le)) fun p hp => ?_
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast (hB p hp).two_le
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have ht : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (h1 _ hp))
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ ht]
  field_simp
  linarith

theorem P_min (h : Size n) : 2 ≤ P n :=
  (show 2 ≤ L n by linarith only [h.large]).trans (le_self_pow₀ (L_one n) (by decide : 40 ≠ 0))

theorem banned_bound (h : Size n) (hb : 1 ≤ b) (hbn : b ≤ n^3) :
    (survive (banned n b))⁻¹ ≤ (1600*Real.exp (2*(Mert+1))) * (Real.log (L n))^2 := by
  let T := Nat.primesLE ⌊P n⌋₊
  have ha : banned n b = T ∪ (b.primeFactors \ T) := by
    ext; simp only [banned,T,mem_union,Finset.mem_sdiff]; tauto
  have hd : Disjoint T (b.primeFactors \ T) := disjoint_left.mpr fun _ hm hh => (mem_sdiff.mp hh).2 hm
  have hs : (∑ p ∈ banned n b, (p:ℝ)⁻¹) ≤ Real.log (Real.log (P n)) + (Mert+1) := by
    rw [ha,sum_union hd,← add_assoc]
    exact add_le_add (mertens_hi (P_min h)) (factors_hi h hb hbn)
  refine (survive_inv (banned_prime n b)).trans
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs zero_le_two)).trans_eq ?_)
  rw [mul_add,Real.exp_add,show 2*Real.log (Real.log (P n)) =
      (↑(2:ℕ):ℝ)*Real.log (Real.log (P n)) by norm_num,Real.exp_nat_mul,
    Real.exp_log (Real.log_pos (by linarith only [P_min h])),P,Real.log_pow,Nat.cast_ofNat]
  ring

def Denom (n : ℕ) := ∀ b : ℕ, 1 ≤ b → b ≤ n^3 → L n / s n ≤ harm (safe (banned n b) (Z n))

theorem denom_ev : ∀ᶠ n : ℕ in atTop, Denom n := by
  filter_upwards [sizes,s_absorb (150*(1600*Real.exp (2*(Mert+1)))) 2] with n h hs b hb hbn
  have hu : 150 * (survive (banned n b))⁻¹ ≤ s n := by
    refine (mul_le_mul_of_nonneg_left (banned_bound h hb hbn) (by norm_num : (0:ℝ)≤150)).trans ?_
    rwa [← mul_assoc]
  have hl : L n ≤ 30 * harm (Icc 1 (Z n)) := by
    rw [harm_eq]
    exact h.Z_log.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by exact_mod_cast h.Z_one : (0:ℝ) < Z n)
        (Nat.cast_le.mpr (Nat.le_succ _))).trans (log_add_one_le_harmonic _)) (by norm_num))
  have hv := survive_pos (banned_prime n b)
  have hw : 150 ≤ s n * survive (banned n b) := by
    rwa [← div_eq_mul_inv,div_le_iff₀ hv] at hu
  refine le_trans ?_ (safe_bound _ _ (banned_prime n b))
  rw [div_le_iff₀ (s_pos n)]
  linarith only [hl,mul_le_mul_of_nonneg_right hw (harm_nn (Icc 1 (Z n)))]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

def value (A : Finset ℕ) := ∏ p ∈ A, p
def pool (B : Finset ℕ) (z : ℕ) := z.primesLE \ B
def family (B : Finset ℕ) (z : ℕ) :=
  (pool B z).powerset.filter (fun A => value A ≤ z)
def energy (D : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ D, ∑ e ∈ D, a d*a e/(d.lcm e:ℝ)
variable {A B T : Finset ℕ} {p z : ℕ}

theorem value_dvd (hp : p ∈ A) : p ∣ value A := dvd_prod_of_mem _ hp
theorem value_fac (h : ∀ p ∈ A, p.Prime) : (value A).primeFactors = A := Nat.primeFactors_prod h
theorem value_pos (h : ∀ p ∈ A, p.Prime) : 0 < value A := prod_pos (fun p hp => (h p hp).pos)
theorem value_sf (h : ∀ p ∈ A, p.Prime) : Squarefree (value A) := by
  have hh := Nat.squarefree_prod_primeFactors (value A)
  rw [value_fac h] at hh
  exact hh
theorem value_lcm (hA : ∀ p ∈ A, p.Prime) (hT : ∀ p ∈ T, p.Prime) :
    (value A).lcm (value T) = value (A ∪ T) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (prod_dvd_prod_of_subset _ _ _ subset_union_left)
      (prod_dvd_prod_of_subset _ _ _ subset_union_right)
  · refine prod_primes_dvd _ ?_ ?_
    · intro p hp
      apply Nat.prime_iff.mp
      exact (mem_union.mp hp).elim (hA p) (hT p)
    · intro p hp
      exact (mem_union.mp hp).elim
        (fun hh => (value_dvd hh).trans (Nat.dvd_lcm_left _ _))
        (fun hh => (value_dvd hh).trans (Nat.dvd_lcm_right _ _))

theorem pool_prime (h : p ∈ pool B z) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
theorem family_prime (h : A ∈ family B z) : ∀ p ∈ A, p.Prime :=
  fun _ hp => pool_prime (mem_powerset.mp (mem_filter.mp h).1 hp)
theorem family_empty (hz : 1 ≤ z) (B : Finset ℕ) : ∅ ∈ family B z := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [value] using hz⟩
theorem family_sub (h : A ∈ family B z) (ht : T ⊆ A) : T ∈ family B z := by
  obtain ⟨ha,hz⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp ha)),
    (Nat.le_of_dvd (value_pos (family_prime h)) (prod_dvd_prod_of_subset T A id ht)).trans hz⟩

theorem fac_mem {d : ℕ} (h : d ∈ safe B z) : d.primeFactors ∈ family B z := by
  obtain ⟨hd,hs,hp⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(Nat.prod_primeFactors_of_squarefree hs).le.trans h2⟩
  intro p hh
  have hpd := Nat.dvd_of_mem_primeFactors hh
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 hpd).trans h2,
    Nat.prime_of_mem_primeFactors hh⟩,fun hpb => hp p hpb hpd⟩

theorem value_mem (hB : ∀ p ∈ B, p.Prime) (h : A ∈ family B z) : value A ∈ safe B z := by
  have hs := family_prime h
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨value_pos hs,(mem_filter.mp h).2⟩,
    value_sf hs,?_⟩
  intro p hp hd
  have hu : p.Prime := hB _ hp
  have hpa : p ∈ A := (value_fac hs) ▸ Nat.mem_primeFactors.mpr ⟨hu,hd,(value_pos hs).ne'⟩
  exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp h).1 hpa)).2 hp

theorem family_sum (hB : ∀ p ∈ B, p.Prime) (z : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ safe B z, f d) = ∑ A ∈ family B z, f (value A) := by
  refine sum_bij' (fun d _ => d.primeFactors) (fun A _ => value A) (fun _ hd => fac_mem hd)
    (fun _ h => value_mem hB h) ?_ (fun _ h => value_fac (family_prime h)) ?_
  · exact fun d h => Nat.prod_primeFactors_of_squarefree (mem_filter.mp h).2.1
  · intro d h
    exact congrArg f (Nat.prod_primeFactors_of_squarefree (mem_filter.mp h).2.1).symm

theorem reciprocal_prod (A : Finset ℕ) : (∏ p ∈ A, (p:ℝ)⁻¹) = 1/(value A:ℝ) := by
  rw [prod_inv_distrib,value,Nat.cast_prod,one_div]

theorem energy_change (hB : ∀ p ∈ B, p.Prime) (z : ℕ) (a : Finset ℕ → ℝ) :
    energy (safe B z) (fun d => a d.primeFactors) =
      ∑ A ∈ family B z, ∑ T ∈ family B z, a A*a T*(∏ p ∈ A ∪ T, (p:ℝ)⁻¹) := by
  rw [energy,family_sum hB]
  refine sum_congr rfl fun A hA => ?_
  rw [family_sum hB]
  refine sum_congr rfl fun T hT => ?_
  rw [value_fac (family_prime hA),value_fac (family_prime hT),value_lcm (family_prime hA) (family_prime hT),
    reciprocal_prod,one_div,div_eq_mul_inv]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag

def good (n b : ℕ) := safe (banned n b) (Z n)
variable {n b u v p r : ℕ}

theorem good_sub (n b : ℕ) : good n b ⊆ Icc 1 (Z n) := filter_subset _ _
theorem good_pos (h : u ∈ good n b) : 0 < u := (mem_Icc.mp (good_sub _ _ h)).1
theorem good_one (h : Size n) (b : ℕ) : 1 ∈ good n b :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h.Z_one⟩,squarefree_one,fun _ hp hd =>
    (banned_prime _ _ _ hp).ne_one (Nat.eq_one_of_dvd_one hd)⟩

theorem good_info (hb : 1 ≤ b) (h : u ∈ good n b) (hp : p.Prime) (hd : p ∣ u) :
    P n < p ∧ ¬ p ∣ b := by
  have hn : p ∉ banned n b := fun h1 => (mem_filter.mp h).2.2 p h1 hd
  constructor
  · exact lt_of_not_ge fun hl => hn (mem_union.mpr (.inl (Nat.mem_primesLE.mpr
      ⟨Nat.le_floor hl,hp⟩)))
  · exact fun hh => hn (mem_union.mpr (.inr (Nat.mem_primeFactors.mpr ⟨hp,hh,Nat.ne_of_gt hb⟩)))

theorem good_lcm (hb : 1 ≤ b) (hu : u ∈ good n b) (hv : v ∈ good n b)
    (hp : p.Prime) (hd : p ∣ u.lcm v) : P n < p ∧ ¬ p ∣ b :=
  (hp.dvd_or_dvd (hd.trans (Nat.lcm_dvd_mul _ _))).elim
    (good_info hb hu hp) (good_info hb hv hp)

theorem good_cop (hb : 1 ≤ b) (hu : u ∈ good n b) (hv : v ∈ good n b) :
    (u.lcm v).Coprime b :=
  Nat.coprime_of_dvd fun _ hp hd => (good_lcm hb hu hv hp hd).2

theorem optimal (h : Size n) (hd : Denom n) (hb : 1 ≤ b) (hbn : b ≤ n^3) :
    ∃ a : ℕ → ℝ, a 1 = 1 ∧ (∀ u ∈ good n b, |a u| ≤ 1) ∧ energy (good n b) a ≤ s n / L n := by
  let B := banned n b
  let g := fun p : ℕ => (p:ℝ)⁻¹ / (1 - (p:ℝ)⁻¹)
  let M := ∑ A ∈ family B (Z n), ∏ p ∈ A, g p
  have hp : ∀ p ∈ pool B (Z n), 0 < (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ < 1 := by
    intro p h1
    have h2 : 1 < (p:ℝ) := by exact_mod_cast (pool_prime h1).one_lt
    exact ⟨by positivity,inv_lt_one_of_one_lt₀ h2⟩
  have ht : L n / s n ≤ M := by
    refine (hd b hb hbn).trans ?_
    rw [harm,family_sum (banned_prime n b)]
    refine sum_le_sum fun A ha => ?_
    rw [← reciprocal_prod]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p h1
    obtain ⟨hx,hy⟩ := hp p (mem_powerset.mp (mem_filter.mp ha).1 h1)
    exact le_div_self hx.le (sub_pos.mpr hy) (sub_le_self _ hx.le)
  have hl := L_pos n
  have hw := s_pos n
  have hm := (div_pos hl hw).trans_le ht
  have hM : 1 / M ≤ s n / L n := by
    rw [div_le_div_iff₀ hm hl,one_mul,mul_comm]
    exact (div_le_iff₀ hw).mp ht
  obtain ⟨a,ha,hae,ha1⟩ : ∃ a : Finset ℕ → ℝ, a ∅ = 1 ∧
      (∑ A ∈ family B (Z n), ∑ T ∈ family B (Z n), a A*a T*(∏ p ∈ A ∪ T,(p:ℝ)⁻¹)) = 1 / M ∧
      ∀ A ∈ family B (Z n), |a A| ≤ 1 := by
    have hs := Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare
      (pool B (Z n)) (family B (Z n)) (fun p => (p:ℝ)⁻¹) (family_empty h.Z_one B)
      (filter_subset _ _) (fun _ hA _ hT => family_sub hA hT) hp
    exact ⟨_,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩
  refine ⟨fun d => a d.primeFactors,by simpa using ha, fun u hu => ha1 _ (fac_mem hu),?_⟩
  rw [good,energy_change (banned_prime n b),hae]
  exact hM

end ShortSigned
end
