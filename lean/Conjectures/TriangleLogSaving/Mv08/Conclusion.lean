import Mathlib
import Conjectures.TriangleLogSaving.Mv08.Middle
import Conjectures.TriangleLogSaving.Mv08.Distribution
import Conjectures.TriangleLogSaving.Mv08.Moments
import Conjectures.TriangleLogSaving.Mv08.Arithmetic

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/

/-! ## route08.Scales -/
section
/-! Integer scale comparisons for the common endpoint estimate. -/

noncomputable section
namespace MvPairEight.Mid
open Filter Finset
open scoped Classical

def param (k : ℕ) := ⌊(k:ℝ) ^ (1/1000:ℝ)⌋₊

set_option maxRecDepth 8000 in
theorem param_tendsto : Tendsto param atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop)

set_option maxRecDepth 8000 in
private lemma param_floor (k : ℕ) :
    param k ^ 1000 ≤ k ∧ k < (param k + 1) ^ 1000 := by
  have general (m : ℕ) (hm : m ≠ 0) (t : ℝ) (ht : 0 ≤ t) (he : t^m = (k:ℝ)) :
      ⌊t⌋₊ ^ m ≤ k ∧ k < (⌊t⌋₊ + 1) ^ m := by
    have hlo : (⌊t⌋₊:ℝ) ≤ t := Nat.floor_le ht
    have hhi : t < (⌊t⌋₊:ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hlo m
      rw [he] at hp
      exact_mod_cast hp
    · have hp := pow_lt_pow_left₀ hhi ht hm
      rw [he] at hp
      exact_mod_cast hp
  apply general 1000 (by decide) ((k:ℝ)^(1/1000:ℝ)) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (1/1000:ℝ) * ((1000:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]

set_option maxRecDepth 8000 in
private lemma upper_param {n k : ℕ} (hn : 1 ≤ n) (hn' : (2:ℕ)^1000 ≤ n)
    (hk : k < (n+1)^1000) : k ≤ n^1001 := by
  calc
    _ ≤ (n+1)^1000 := hk.le
    _ ≤ (2*n)^1000 := Nat.pow_le_pow_left (by rw [two_mul]; exact Nat.add_le_add_left hn n) _
    _ = 2^1000 * n^1000 := mul_pow _ _ _
    _ ≤ n * n^1000 := Nat.mul_le_mul_right _ hn'
    _ = _ := (pow_succ' n 1000).symm

/- The unused space in the base exponent absorbs every small shift. -/
set_option maxRecDepth 8000 in
private lemma spare {n k : ℕ} (hn : 100000000 ≤ n) (hk : n^1000 ≤ k) :
    (n^560)*50 + 1 + n^560*n + n + 10000 ≤ k/10000 := by
  have hn0 : 0 < n := by omega
  have hpow : n^560*n = n^561 := (pow_succ n 560).symm
  have h1 : n ≤ n^561 := le_self_pow₀ hn0 (by decide)
  have h2 : n^560 ≤ n^561 := Nat.pow_le_pow_right hn0 (by decide)
  have hl : 100000000 * n^561 ≤ k := calc
    _ ≤ n * n^561 := Nat.mul_le_mul_right _ hn
    _ = n^562 := (pow_succ' n 561).symm
    _ ≤ n^1000 := Nat.pow_le_pow_right hn0 (by decide)
    _ ≤ _ := hk
  omega

set_option maxRecDepth 8000 in
private lemma log_room (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * ((n:ℝ)^a)^b ≤ (2:ℝ)^n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (a*b) (by norm_num : (1:ℝ)<2)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
  have hp : (n:ℝ)^(a*b) / (2:ℝ)^n < 1/2 := hn
  rw [div_lt_iff₀ (by positivity),pow_mul] at hp
  linarith only [hp]

set_option maxRecDepth 8000 in
private lemma level_room {k n : ℕ} (hk : k ≤ n^1001)
    (hroom : 2 * ((n:ℝ)^1001)^16 ≤ (2:ℝ)^n)
    (hlevel : cut (2^k) 4 ≤ level (2^k))
    (hl : 0 < Real.log ((2^k:ℕ):ℝ)) :
    cut (2^k) 4 ^ 2 ≤ level (2^k) * 2^n := by
  let X := (2:ℕ)^k
  let Y := level X
  let L := Real.log (X:ℝ)
  have hL : 0 < L := hl
  have hpow : L ≤ (n:ℝ)^1001 := by
    have he : L = (k:ℝ) * Real.log 2 := by
      dsimp [L,X]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [he]
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_).trans (by exact_mod_cast hk)
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlg : 2 * L^16 ≤ (2:ℝ)^n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hpow 16) (by norm_num : (0:ℝ)≤2)).trans hroom
  have hx : 1 ≤ X := one_le_pow₀ (by decide)
  have hcut := cut_bounds (j:=4) hx
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y from hcut.1.trans hlevel)
  have hround : (X:ℝ)^(1/2:ℝ) * L^(-16:ℝ) < (Y:ℝ)+1 := Nat.lt_floor_add_one _
  rw [Real.rpow_neg hL.le, show L^(16:ℝ) = L^(16:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 16, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity)] at hround
  have hh : ((cut X 4:ℝ)^2) ≤ (X:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (Nat.cast_nonneg X), ← pow_mul]
    exact_mod_cast hcut.2
  have hres : (cut X 4:ℝ)^2 ≤ (Y:ℝ) * (2:ℝ)^n := calc
    _ ≤ _ := hh
    _ ≤ _ := hround.le
    _ ≤ 2*(Y:ℝ) * L^16 :=
      mul_le_mul_of_nonneg_right (by linarith only [hy]) (pow_nonneg hL.le _)
    _ = Y * (2 * L^16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg Y)
  change cut X 4 ^ 2 ≤ Y * 2^n
  exact_mod_cast hres

set_option maxRecDepth 8000 in
private lemma base_cut (k : ℕ) : RouteB.base k ^ 2500 ≤ cut (2^k) 4 := by
  let a := RouteB.base k ^ 2500
  have ha : a^4 ≤ 2^k := by
    unfold a RouteB.base
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : Icc 1 a ⊆ (Icc 1 (2^k)).filter (fun d => d^4 ≤ 2^k) := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hle := (Nat.pow_le_pow_left hd2 4).trans ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,(le_self_pow₀ hd1 (by decide : 4≠0)).trans hle⟩,hle⟩
  have hc := card_le_card hsub
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc

set_option maxRecDepth 8000 in
private lemma scale_core {k n : ℕ}
    (hlevel : cut (2^k) 4 ^ 2 ≤ level (2^k) * 2^n)
    (hspare : (n^560)*50 + 1 + n^560*n + n + 10000 ≤ k/10000) :
    let z := (2:ℕ)^(n^560)
    let W := z^n
    let X := (2:ℕ)^k
    let x := RouteB.base k
    let Y := level X
    let h := cut X 4
    z^50 * (2*h*W) ≤ Y ∧ x^4999 * 2 * W ≤ Y ∧ h^2 * W ≤ x^5001 := by
  intro z W X x Y h
  have hw : z^50 * 2 * W * 2^n ≤ x := by
    unfold W z x RouteB.base
    rw [← pow_mul,← pow_mul,← pow_succ,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw' : 2 * W * 2^n ≤ x := by
    have hz1 : 1 ≤ z^50 := one_le_pow₀ (by unfold z; exact one_le_pow₀ (by decide))
    calc
      _ ≤ z^50 * (2 * W * 2^n) := Nat.le_mul_of_pos_left _ hz1
      _ = z^50 * 2 * W * 2^n := by ring
      _ ≤ _ := hw
  have hx1 : 1 ≤ x := RouteB.base_pos k
  have hbase : x^2500 ≤ h := base_cut k
  have hbase' : x ≤ h := (le_self_pow₀ hx1 (by decide : (2500:ℕ) ≠ 0)).trans hbase
  have hn : 0 < (2:ℕ)^n := by positivity
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = (z^50 * 2 * W * 2^n) * h := by ring
      _ ≤ h*h := Nat.mul_le_mul_right h (hw.trans hbase')
      _ ≤ Y * 2^n := by rw [← sq]; exact hlevel
  · apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = x^4999 * (2 * W * 2^n) := by ring
      _ ≤ x^4999 * x := Nat.mul_le_mul_left _ hw'
      _ = (x^2500)^2 := by rw [← pow_succ,← pow_mul]
      _ ≤ h^2 := Nat.pow_le_pow_left hbase 2
      _ ≤ Y * 2^n := hlevel
  · apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hc : h^4 ≤ X := (cut_bounds (j:=4) (by unfold X; exact one_le_pow₀ (by decide) : 1 ≤ X)).2
    calc
      _ = h^4 * W^2 := by rw [mul_pow,← pow_mul]
      _ ≤ X * W^2 := Nat.mul_le_mul_right _ hc
      _ ≤ (x^5001)^2 := by
        unfold X W z x RouteB.base
        rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_mul,← Nat.mul_assoc (n^560) n 2]
        exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 8000 in
theorem parameter_bounds :
    ∀ᶠ k : ℕ in atTop, let n := param k; let z := (2:ℕ)^(n^560); let W := z^n;
      let X := (2:ℕ)^k; let x := RouteB.base k; let Y := level X; let h := cut X 4;
      h^2 ≤ Y*2^n ∧ z^50 * (2*h*W) ≤ Y ∧ x^4999 * 2 * W ≤ Y ∧
        h^2 * W ≤ x^5001 ∧ n^1000 ≤ k ∧ k ≤ n^1001 ∧ n ≤ k/10000 := by
  have htop : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [param_tendsto.eventually_ge_atTop 100000000,
    param_tendsto.eventually_ge_atTop (2^1000),param_tendsto.eventually (log_room 1001 16),
    htop.eventually level_lower,htop.eventually (eventually_gt_atTop 1)]
    with k hn hn' hroom hlevel hX
  have hfloor := param_floor k
  have hup := upper_param (show 1 ≤ param k by omega) hn' hfloor.2
  have hsp := spare hn hfloor.1
  have hlo := level_room hup hroom hlevel.1 (Real.log_pos (by exact_mod_cast hX))
  obtain ⟨h1,h2,h3⟩ := scale_core hlo hsp
  exact ⟨hlo,h1,h2,h3,hfloor.1,hup,by omega⟩

end MvPairEight.Mid
end
end

/-! ## Chosen -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid MvPairEight.Distribution MvPairEight.ModelTransfer
open scoped Classical

def radius (k : ℕ) := (2:ℕ)^((param k)^560)
def primes (k : ℕ) := oddPrimes (radius k)
def weightTotal (k j : ℕ) :=
  modelTotal (sampleSet (primes k)) (sampleDivs (primes k)) (weight (primes k)) (primes k)
    (cut (2^k) 4) (level (2^k)) j ((radius k)^(param k))

theorem radius_two {k : ℕ} (hn : 1 ≤ param k) : 2 ≤ radius k :=
  le_self_pow₀ (by decide) (pow_ne_zero _ (Nat.ne_of_gt hn))

theorem main_model (dav : MvPairEight.Input02.Estimate) : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Icc 1 2,
    weightTotal k j ≤ 1 / (param k : ℝ)^11 := by
  filter_upwards [param_tendsto.eventually (prime_model dav),parameter_bounds,
    param_tendsto.eventually_ge_atTop 1] with k hm hb hn
  intro j hj
  let z := radius k
  let W := z ^ (param k)
  let h := cut (2^k) 4
  let Y := level (2^k)
  have hz := radius_two hn
  refine hm (uniform_law (oddPrimes_prime z)) rfl rfl (oddPrimes_sub z)
    (oddPrimes_all hz) (mem_Icc.mp hj).1 hb.1 (estrip h Y) ?_
    (fun e => ((Icc 1 h).filter ((2 * base (oddPrimes z)).Coprime ·)).filter
      (fun b => Y/j < e*b*W)) ?_
  · intro e he
    exact ⟨(mem_filter.mp he).2.2,(mem_Icc.mp (mem_filter.mp he).1).2⟩
  · intro e he b hbt
    obtain ⟨hb', hsize⟩ := mem_filter.mp hbt
    have hcop := (mem_filter.mp hb').2
    rw [oddPrimes_mul hz] at hcop
    refine ⟨?_,hcop⟩
    have hj1 := (mem_Icc.mp hj).1
    have hj2 := (mem_Icc.mp hj).2
    have hh := (mem_Icc.mp (mem_filter.mp he).1).2
    rw [Nat.div_lt_iff_lt_mul hj1] at hsize
    by_contra! hle
    exact (not_lt.mpr (show e*b*W*j ≤ Y from calc
      _ ≤ h*z^50*W*2 := Nat.mul_le_mul (Nat.mul_le_mul_right W (Nat.mul_le_mul hh hle)) hj2
      _ = z^50 * (2*h*W) := by ring
      _ ≤ Y := hb.2.1)) hsize

theorem model_small (dav : MvPairEight.Input02.Estimate) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ j ∈ Icc 1 2, weightTotal k j ≤ ε := by
  have ht : Tendsto (fun k => (param k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp param_tendsto
  have ht' : Tendsto (fun k => 1 / (param k : ℝ)^11) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (11:ℕ) ≠ 0)).comp ht)
  filter_upwards [main_model dav,ht'.eventually (gt_mem_nhds he)] with k hm hk
  exact fun j hj => (hm j hj).trans (le_of_lt hk)

end MvPairEight
end
end

/-! ## SplitK -/
section
noncomputable section
namespace MvPairEight
open Finset MvPairEight.Distribution ModelTransfer
open scoped Classical

private def piece (U h Y e y b j : ℕ) :=
  ∑ a ∈ U.divisors, if b*(j*a) ≤ h then mu (j*a) *
    (if Y < b*(j*a)*e ∧ b*(j*a)*e ∣ y then 1 else 0) else 0

private lemma piece_le (S : Finset ℕ) (h Y y : ℕ) {b e j : ℕ} (hu : 0 < base S)
    (hb : 0 < b) (he : 0 < e) (hj : 0 < j) (hc : j.Coprime (base S)) :
    |piece (base S) h Y e y b j| ≤
    if j ∣ y then dataTerm S (e*b) (Y/(j*e*b)) (h/(j*b)) (y/j) else 0 := by
  by_cases hy : j ∣ y
  · rw [ite_eq_left hy, dataTerm]
    have heq : piece (base S) h Y e y b j =
        mu j * ∑ a ∈ (Ioc (Y/(j*e*b)) (h/(j*b))).filter
          (fun a => a ∣ base S ∧ e*b*a ∣ y/j), mu a := by
      let t := (Ioc (Y/(j*e*b)) (h/(j*b))).filter
          (fun a => a ∣ base S ∧ e*b*a ∣ y/j)
      have hsub : t ⊆ (base S).divisors :=
        fun a ha => Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2.1,hu.ne'⟩
      have ht (a : ℕ) (ha : a ∈ (base S).divisors) : a ∈ t ↔
          b*(j*a) ≤ h ∧ Y < b*(j*a)*e ∧ b*(j*a)*e ∣ y := by
        simp only [t,mem_filter,mem_Ioc, Nat.dvd_of_mem_divisors ha,true_and,
          Nat.div_lt_iff_lt_mul (by positivity : 0 < j*e*b),
          Nat.le_div_iff_mul_le (by positivity : 0 < j*b), Nat.dvd_div_iff_mul_dvd hy]
        rw [show a*(j*e*b) = b*(j*a)*e by ring, show a*(j*b) = b*(j*a) by ring,
          show j*(e*b*a) = b*(j*a)*e by ring]
        tauto
      have hset : t = (base S).divisors.filter (· ∈ t) := by ext a; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h,h⟩,And.right⟩
      change _ = mu j * ∑ a ∈ t, mu a
      rw [piece, mul_sum, hset, sum_filter]
      refine sum_congr rfl fun a ha => ?_
      simp only [ht a ha, mu_mul (hc.of_dvd_right (Nat.dvd_of_mem_divisors ha))]
      by_cases hle : b*(j*a) ≤ h <;> simp [hle, mul_ite]
    rw [heq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mu_abs j)
  · rw [ite_eq_right hy]
    have hz : piece (base S) h Y e y b j = 0 := by
      apply sum_eq_zero
      intro a _
      have hn : ¬ b*(j*a)*e ∣ y := fun hd =>
        hy ((show j ∣ b*(j*a)*e by exact ⟨b*a*e, by ring⟩).trans hd)
      simp [hn]
    rw [hz,abs_zero]

theorem inner_le (S : Finset ℕ) (h Y y : ℕ) {e : ℕ} (hu : 0 < base S)
    (he : 0 < e) (hc : Nat.Coprime 2 (base S)) :
    |inner h Y e y| ≤
      ∑ j ∈ Icc 1 2, if j ∣ y then ∑ b ∈ (Icc 1 h).filter ((2*base S).Coprime ·),
        dataTerm S (e*b) (Y/(j*e*b)) (h/(j*b)) (y/j) else 0 := by
  have heq : inner h Y e y =
      ∑ b ∈ (Icc 1 h).filter ((2*base S).Coprime ·), mu b *
      (piece (base S) h Y e y b 1 + piece (base S) h Y e y b 2) := by
    let f := fun k : ℕ => if Y < k*e ∧ k*e ∣ y then (1:ℝ) else 0
    have hin : inner h Y e y = ∑ k ∈ Icc 1 h, mu k * f k := by
      simp [inner,f,sum_filter]
    rw [hin,mu_partition _ _ (Nat.mul_pos (by decide : 0 < 2) hu)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_filter, double_split hu hc]
    simp only [piece, f, one_mul]
  have dist (j : ℕ) (g : ℕ → ℝ) (t : Finset ℕ) :
      (if j ∣ y then ∑ b ∈ t, g b else 0) =
      ∑ b ∈ t, if j ∣ y then g b else 0 := by by_cases h' : j ∣ y <;> simp [h']
  rw [heq, show Icc (1:ℕ) 2 = {1,2} by decide, sum_pair (by decide : (1:ℕ) ≠ 2),
      dist 1, dist 2, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  have hbp := (mem_Icc.mp (mem_filter.mp hb).1).1
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_abs b)).trans ((abs_add_le _ _).trans ?_)
  exact add_le_add (piece_le S h Y y hu hbp he (by decide) (Nat.coprime_one_left _))
    (piece_le S h Y y hu hbp he (by decide) hc)
end MvPairEight
end
end

/-! ## Reduction -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

def cross (X : ℕ) (g : ℕ → ℝ) :=
  total X fun p q r => let d := p*q*r; (d:ℝ) * B X d * g d

def fixedR (X d : ℕ) := R X d (cut X 4)
def movingR (X d : ℕ) := R X d (cut (X/d) 5)
def fixedT (X d : ℕ) := T X d (cut X 4)
def movingT (X d : ℕ) := T X d (cut (X/d) 5)
def main (X : ℕ) := cross X (fixedT X)
def fixed (X : ℕ) := cross X (fixedR X)
def shift (X : ℕ) := cross X fun d => movingR X d - fixedR X d

def Near (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let X : ℕ := 2^k
    0 < H X ∧ |f X| ≤ ε * (X:ℝ)^2 * H X
def Upper (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let X : ℕ := 2^k
    0 < H X ∧ f X ≤ ε * (X:ℝ)^2 * H X

theorem eb_bound (eb : EB01) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let X : ℕ := 2^k
      0 < H X ∧ total X (fun p q r => |B X (p*q*r)|) ≤ ε * (((X:ℝ)/4) * H X) := by
  obtain ⟨K, _, hb⟩ := eb ε he
  filter_upwards [eventually_ge_atTop K] with k hk
  dsimp only [H, h, total, B, J, w, P, a, L]
  convert hb k hk using 1 <;> congr!

theorem upper08 : MV08 ↔ Upper fixed := by
  constructor
  · intro h ε he
    obtain ⟨K, _, hh⟩ := h ε he
    filter_upwards [eventually_ge_atTop K] with k hk
    dsimp only [fixed, fixedR, cross, H, MvPairEight.h, total, B, J, w, P, a, L, R, V, mu, vm, cut]
    convert hh k hk using 1 <;> congr!
  · intro h ε he
    obtain ⟨K, hh⟩ := eventually_atTop.mp (h ε he)
    refine ⟨max 34 K, le_max_left _ _, fun k hk => ?_⟩
    have hs := hh k ((le_max_right _ _).trans hk)
    dsimp only [fixed, fixedR, cross, H, MvPairEight.h, total, B, J, w, P, a, L, R, V, mu, vm, cut] at hs
    convert hs using 1 <;> congr!

theorem upper09 : MV09 ↔ Upper shift := by
  constructor
  · intro h ε he
    obtain ⟨K, _, hh⟩ := h ε he
    filter_upwards [eventually_ge_atTop K] with k hk
    dsimp only [shift, fixedR, movingR, cross, H, MvPairEight.h, total, B, J, w, P, a, L, R, V, mu, vm, cut]
    convert hh k hk using 1 <;> congr!
  · intro h ε he
    obtain ⟨K, hh⟩ := eventually_atTop.mp (h ε he)
    refine ⟨max 34 K, le_max_left _ _, fun k hk => ?_⟩
    have hs := hh k ((le_max_right _ _).trans hk)
    dsimp only [shift, fixedR, movingR, cross, H, MvPairEight.h, total, B, J, w, P, a, L, R, V, mu, vm, cut] at hs
    convert hs using 1 <;> congr!

theorem signed_fixed {X : ℕ} (hx : 8 ≤ X) :
    fixed X = cross X (fun d => B X d + E X d) - main X := by
  unfold fixed fixedR main fixedT cross total
  simp only [R_eq hx (small_fixed X hx), mul_sub, sum_sub_distrib]

theorem signed_shift {X : ℕ} (hx : 8 ≤ X) :
    shift X = main X - cross X (movingT X) := by
  unfold shift fixedR movingR main fixedT movingT cross total
  have h (d : ℕ) : R X d (cut (X/d) 5) - R X d (cut X 4) =
      T X d (cut X 4) - T X d (cut (X/d) 5) := by
    rw [R_eq hx (small_move X d hx), R_eq hx (small_fixed X hx)]
    ring
  simp only [h, mul_sub, sum_sub_distrib]

def absCross (X : ℕ) (g : ℕ → ℝ) :=
  total X fun p q r => let d := p*q*r; |(d:ℝ) * B X d * g d|

lemma abs_cross_le (X : ℕ) (g : ℕ → ℝ) : |cross X g| ≤ absCross X g := by
  unfold cross absCross total
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => abs_sum_le_sum_abs _ _)

theorem cross_small (eb : EB01) {g : ℕ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (bound : ∀ᶠ k : ℕ in atTop,
      AllD (2^k) (fun d => (d : ℝ) * |g (2^k) d| ≤ C * ((2^k : ℕ) : ℝ))) :
    Near (fun X => absCross X (g X)) ∧ Near (fun X => cross X (g X)) := by
  have h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      0 < H X ∧ absCross X (g X) ≤ ε * (X:ℝ)^2 * H X := by
    intro ε he
    filter_upwards [bound, eb_bound eb (4 * ε / C) (by positivity)] with k hbd hb
    let X : ℕ := 2^k
    refine ⟨hb.1, ?_⟩
    calc
      _ ≤ C * (X:ℝ) * total X (fun p q r => |B X (p*q*r)|) := by
        unfold absCross total
        simp only [mul_sum]
        refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (hbd p hp q hq r hr) (abs_nonneg _)
      _ ≤ C * (X:ℝ) * (4 * ε / C * ((X:ℝ)/4 * H X)) :=
        mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = ε * (X:ℝ)^2 * H X := by field_simp
  constructor
  · intro ε he
    filter_upwards [h ε he] with k hk
    refine ⟨hk.1, ?_⟩
    rw [abs_of_nonneg ((abs_nonneg _).trans (abs_cross_le _ _))]
    exact hk.2
  · intro ε he
    filter_upwards [h ε he] with k hk
    exact ⟨hk.1, (abs_cross_le _ _).trans hk.2⟩

theorem fixed_error_small (eb : EB01) :
    Near (fun X => cross X (fun d => B X d + E X d)) := by
  obtain ⟨C, hc, hb⟩ := uniform_B
  apply (cross_small eb (g := fun X d => B X d + E X d) (C := C+1) (by positivity) ?_).2
  filter_upwards [hb, uniform_E] with k h1 h2
  intro p hp q hq r hr
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, add_mul, one_mul]
  exact add_le_add (h1 p hp q hq r hr) (h2 p hp q hq r hr)

theorem moving_error_small (eb : EB01) (mv : MV05) :
    Near (fun X => cross X (movingT X)) := by
  apply (cross_small eb (g := movingT) (C := 1) zero_lt_one ?_).2
  simp only [one_mul]
  exact T_bound mv

/-- At the moving cutoff even absolute values around each product are allowed. -/
theorem moving_abs (eb : EB01) (mv : MV05) :
    Near (fun X => absCross X (movingR X)) := by
  obtain ⟨C, hc, hb⟩ := uniform_B
  apply (cross_small eb (g := movingR) (C := C+1+1) (by positivity) ?_).1
  filter_upwards [hb, uniform_E, T_bound mv, eventually_ge_atTop 3] with k h1 h2 h3 hk
  intro p hp q hq r hr
  have hx : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ k from hk)
  rw [movingR, R_eq hx (small_move _ _ hx)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, add_mul, one_mul]
  refine add_le_add ?_ (h3 p hp q hq r hr)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, add_mul, one_mul]
  exact add_le_add (h1 p hp q hq r hr) (h2 p hp q hq r hr)

private theorem eight : ∀ᶠ k : ℕ in atTop, 8 ≤ (2:ℕ)^k := by
  filter_upwards [eventually_ge_atTop 3] with k hk
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ k from hk)

lemma upper_transfer {f g : ℕ → ℝ} (h : Upper f) (h' : Near g) {l : ℕ → ℝ}
    (e : ∀ X : ℕ, 8 ≤ X → l X = f X + g X ∨ l X = f X - g X) : Upper l := by
  intro ε he
  filter_upwards [eight, h (ε/2) (by positivity), h' (ε/2) (by positivity)] with k hk h1 h2
  refine ⟨h1.1, ?_⟩
  have ha := h1.2
  have hb := abs_le.mp h2.2
  rcases e _ hk with h3|h3 <;> rw [h3] <;> linarith only [ha,hb.1,hb.2]

/-- The first question is equivalent to the lower side of the same correlation. -/
theorem mv08_iff (eb : EB01) : MV08 ↔ Upper (fun X => -main X) := by
  rw [upper08]
  constructor
  · intro h
    apply upper_transfer h (fixed_error_small eb)
    exact fun X hx => Or.inr (by rw [signed_fixed hx]; ring)
  · intro h
    apply upper_transfer h (fixed_error_small eb)
    exact fun X hx => Or.inl (by rw [signed_fixed hx]; ring)

/-- The second question is equivalent to the upper side. -/
theorem mv09_iff (eb : EB01) (mv : MV05) : MV09 ↔ Upper main := by
  rw [upper09]
  constructor
  · intro h
    apply upper_transfer h (moving_error_small eb mv)
    exact fun X hx => Or.inl (by rw [signed_shift hx]; ring)
  · intro h
    apply upper_transfer h (moving_error_small eb mv)
    exact fun X hx => Or.inr (signed_shift hx)

/-- Sharp joint reduction. No loss to absolute values inside the triple sum. -/
theorem both_iff (eb : EB01) (mv : MV05) : MV08 ∧ MV09 ↔ Near main := by
  rw [mv08_iff eb, mv09_iff eb mv]
  constructor
  · rintro ⟨h1, h2⟩ ε he
    filter_upwards [h1 ε he, h2 ε he] with k hk hk'
    exact ⟨hk.1, abs_le.mpr ⟨neg_le.mp hk.2, hk'.2⟩⟩
  · intro h
    constructor
    · intro ε he
      filter_upwards [h ε he] with k hk
      exact ⟨hk.1, neg_le.mp (abs_le.mp hk.2).1⟩
    · intro ε he
      filter_upwards [h ε he] with k hk
      exact ⟨hk.1, (abs_le.mp hk.2).2⟩

end MvPairEight
end
end

/-! ## Border -/
section
noncomputable section
namespace MvPairEight
open Finset Filter
open scoped Classical

/-- Relative L1 estimate, preserving multiplicities of the triples. -/
def smallRows (g : ℕ → ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let X : ℕ := 2^k
    total X (fun p q r => |g X (p*q*r)|) ≤ ε * (X:ℝ) * H X

lemma smallRows_near (eb : EB01) {g : ℕ → ℕ → ℝ} (h : smallRows g) :
    Near (fun X => cross X (g X)) := by
  obtain ⟨C, hC, hB⟩ := uniform_B
  intro ε he
  filter_upwards [eb_bound eb 1 zero_lt_one, hB, h (ε/C) (by positivity)] with k hp hb hm
  let X : ℕ := 2^k
  refine ⟨hp.1, (abs_cross_le X _).trans ?_⟩
  calc
    _ ≤ C * (X:ℝ) * total X (fun p q r => |g X (p*q*r)|) := by
      unfold absCross total
      simp only [mul_sum]
      refine sum_le_sum fun p h1 => sum_le_sum fun q h2 => sum_le_sum fun r h3 => ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (hb p h1 q h2 r h3) (abs_nonneg _)
    _ ≤ C * (X:ℝ) * (ε/C * X * H X) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε * (X:ℝ)^2 * H X := by field_simp

lemma Near.sub_of_eventually {f g u : ℕ → ℝ} (hf : Near f) (hg : Near g)
    (hu : ∀ᶠ k : ℕ in atTop, u (2^k) = f (2^k) - g (2^k)) : Near u := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity), hu] with k h1 h2 h3
  refine ⟨h1.1, ?_⟩
  rw [h3]
  apply (abs_sub _ _).trans
  refine (add_le_add h1.2 h2.2).trans_eq ?_
  ring

def border (X d Q : ℕ) := divBlock X d (cut X 4) Q ((cut X 4)^2)

theorem remaining_iff (eb : EB01) (mv : MV05) (Q : ℕ → ℕ)
    (hq : ∀ᶠ k : ℕ in atTop, let X : ℕ := 2^k
       cut X 4 ≤ Q X ∧ Q X ≤ (cut X 4)^2)
    (hm : smallRows (fun X d => bulk X d (Q X))) :
    MV08 ∧ MV09 ↔ Near (fun X => cross X (fun d => border X d (Q X))) := by
  have h := smallRows_near eb hm
  have hsplit : ∀ᶠ k : ℕ in atTop, let X : ℕ := 2^k
      main X = cross X (fun d => bulk X d (Q X)) - cross X (fun d => border X d (Q X)) := by
    filter_upwards [hq] with k hq'
    have hx : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by decide)
    unfold main fixedT cross total border
    simp only [T_bulk hx hq'.1 hq'.2, mul_sub, sum_sub_distrib]
  rw [both_iff eb mv]
  constructor
  · intro hf
    apply h.sub_of_eventually hf
    filter_upwards [hsplit] with k hk
    rw [hk, sub_sub_cancel]
  · exact fun he => h.sub_of_eventually he hsplit

theorem finish_of_border (eb : EB01) (mv : MV05) (Q : ℕ → ℕ)
    (hq : ∀ᶠ k : ℕ in atTop, let X : ℕ := 2^k
       cut X 4 ≤ Q X ∧ Q X ≤ (cut X 4)^2)
    (hm : smallRows (fun X d => bulk X d (Q X)))
    (hb : smallRows (fun X d => border X d (Q X))) : MV08 ∧ MV09 :=
  (remaining_iff eb mv Q hq hm).mpr (smallRows_near eb hb)

end MvPairEight
end
end

/-! ## Joint -/
section
noncomputable section
namespace MvPairEight
open Filter Finset Mid

def edge (X d : ℕ) := border X d (level X)
def edgeCross (X : ℕ) := cross X (edge X)

theorem middle_contribution (grh : CriticalLine) :
    smallRows (fun X d => bulk X d (level X)) := by
  intro ε he
  filter_upwards [bulk_small_of_grh grh ε he] with k h
  exact h.2

theorem joint_iff (eb : EB01) (mv : MV05) (grh : CriticalLine) :
    MV08 ∧ MV09 ↔ Near edgeCross :=
  remaining_iff eb mv level
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually level_lower)
    (middle_contribution grh)

theorem joint_of_edge (eb : EB01) (mv : MV05) (grh : CriticalLine)
    (he : smallRows edge) : MV08 ∧ MV09 :=
  (joint_iff eb mv grh).mpr (smallRows_near eb he)

end MvPairEight
end
end

/-! ## Odd -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid MvPairEight.ModelTransfer
open scoped Classical

def oddRow (X d : ℕ) := ∑ t ∈ J X d, L t *
  ∑ e ∈ estrip (cut X 4) (level X), vm e * inner (cut X 4) (level X) e (X-d*t)

lemma edge_split (X d : ℕ) : edge X d = RouteB.evenRow X d + oddRow X d :=
  split_parity X d (cut X 4) (level X)

lemma in_bandD {X p q r : ℕ} (hp : p ∈ P X 17) (hq : q ∈ P X 20) (hr : r ∈ P X 23) :
    p*q*r ∈ bandD X :=
  mem_image.mpr ⟨(p,q,r),mem_product.mpr ⟨hp, mem_product.mpr ⟨hq,hr⟩⟩,rfl⟩

theorem even_small (eb : EB01) : Near (fun X => cross X (RouteB.evenRow X)) := by
  refine (cross_small eb (g := RouteB.evenRow) (C:=1) zero_lt_one ?_).2
  filter_upwards [RouteB.evenRow_bound, eventually_ge_atTop 100] with k he hk
  intro p hp q hq r hr
  have hod := (bandD_box hk (in_bandD hp hq hr) (le_refl _)).1
  rw [one_mul]
  exact he _ hod.pos hod

theorem joint_of_odd (eb : EB01) (mv : MV05) (grh : CriticalLine) (ho : smallRows oddRow) :
    MV08 ∧ MV09 := by
  apply (joint_iff eb mv grh).mpr
  have h1 := even_small eb
  have h2 := smallRows_near eb ho
  intro ε hε
  filter_upwards [h1 (ε/2) (by positivity), h2 (ε/2) (by positivity)] with k hh1 hh2
  let X := (2:ℕ)^k
  have h : edgeCross X = cross X (RouteB.evenRow X) + cross X (oddRow X) := by
    unfold edgeCross cross total
    simp only [edge_split,mul_add,sum_add_distrib]
  refine ⟨hh1.1, ?_⟩
  change |edgeCross X| ≤ _
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add hh1.2 hh2.2).trans_eq ?_)
  ring

lemma datum_nonneg (S : Finset ℕ) (h Y j y : ℕ) : 0 ≤ datum S h Y j y :=
  sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _)

lemma per_t {S : Finset ℕ} (h Y y : ℕ) (hu : 0 < MvPairEight.Distribution.base S)
    (hc : Nat.Coprime 2 (MvPairEight.Distribution.base S)) :
    |∑ e ∈ estrip h Y, vm e * inner h Y e y| ≤
      ∑ j ∈ Icc 1 2, if j ∣ y then datum S h Y j (y/j) else 0 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ estrip h Y, vm e *
        ∑ j ∈ Icc 1 2, if j ∣ y then ∑ b ∈ (Icc 1 h).filter ((2*MvPairEight.Distribution.base S).Coprime ·),
          dataTerm S (e*b) (Y/(j*e*b)) (h/(j*b)) (y/j) else 0 := by
      refine sum_le_sum fun e he => ?_
      have hev : 0 ≤ vm e := ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_mul, abs_of_nonneg hev]
      exact mul_le_mul_of_nonneg_left
        (inner_le S h Y y hu (mem_Icc.mp (mem_filter.mp he).1).1 hc) hev
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases h' : j ∣ y <;> simp [h', datum, mul_sum]

def raw (k j d u : ℕ) := ((2^(k-j):ℤ)-(d:ℤ)*u).natAbs

lemma per_j {k d j : ℕ} (hk : 100 ≤ k) (hd : d ∈ bandD (2^k)) (hj : j ∈ Icc 1 2)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ t ∈ J (2^k) d, if j ∣ 2^k-d*t then f ((2^k-d*t)/j) else 0) ≤
    ∑ u ∈ Icc 1 (RouteB.len k), f (raw k (j-1) d u) := by
  obtain ⟨hodd,_,ht⟩ := bandD_box hk hd (show 2^k ≤ (2:ℕ)^k from le_rfl)
  have hj' := mem_Icc.mp hj
  have hj2 := hj'.2
  have hjp : 0 < j := hj'.1
  have he : (2:ℕ)^k = j * 2^(k-(j-1)) := by
    have hp : j = 2^(j-1) := by interval_cases j <;> decide
    conv_rhs => lhs; rw [hp]
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hc : j.Coprime d := by
    interval_cases j
    · exact Nat.coprime_one_left _
    · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd)
  let A := (J (2^k) d).filter fun t => j ∣ 2^k-d*t
  have hm (t : ℕ) (hm : t ∈ A) : j ∣ t ∧ d*t ≤ 2^k := by
    obtain ⟨ht,hdv⟩ := mem_filter.mp hm
    have hdt : d*t ≤ 2^k := by have := (mem_filter.mp ht).2.2; omega
    have ha : j ∣ (2^k-d*t) + d*t := by rw [Nat.sub_add_cancel hdt,he]; exact dvd_mul_right _ _
    exact ⟨hc.dvd_of_dvd_mul_left ((Nat.dvd_add_right hdv).mp ha),hdt⟩
  have hs : A.image (· / j) ⊆ Icc 1 (RouteB.len k) := by
    intro u hu
    obtain ⟨t,hat,rfl⟩ := mem_image.mp hu
    obtain ⟨hdv,hle⟩ := hm t hat
    have hp := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hat).1).1).1
    have hle' : t ≤ 2^k/d := (Nat.le_div_iff_mul_le hodd.pos).mpr (by rwa [Nat.mul_comm])
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdv) hjp,
      (Nat.div_le_self _ _).trans (hle'.trans ht.le)⟩
  have hi : Set.InjOn (· / j) (↑A : Set ℕ) := by
    intro t h1 u h2 h
    exact (Nat.mul_div_cancel' (hm t h1).1).symm.trans
      ((congrArg (j*·) h).trans (Nat.mul_div_cancel' (hm u h2).1))
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _))
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl fun t hat => ?_
  obtain ⟨hdv,hle⟩ := hm t hat
  have hd' : d*t = j*(d*(t/j)) := by rw [mul_left_comm j, Nat.mul_div_cancel' hdv]
  have hb : d*(t/j) ≤ 2^(k-(j-1)) := Nat.le_of_mul_le_mul_left (by rw [← hd', ← he]; exact hle) hjp
  have he' : (2^k-d*t)/j = 2^(k-(j-1)) - d*(t/j) := by
    rw [he, hd', ← Nat.mul_sub, Nat.mul_div_cancel_left _ hjp]
  have hz := Int.natAbs_natCast ((2:ℕ)^(k-(j-1)) - d*(t/j))
  rw [Int.natCast_sub hb] at hz
  simp only [Int.natCast_pow,Int.natCast_mul,show ((2:ℕ):ℤ) = 2 by rfl] at hz
  rw [he', raw, hz]
end MvPairEight
end
end

/-! ## Data -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid MvPairEight.ModelTransfer MvPairEight.Distribution
open scoped Classical

def valueSample (S : Finset ℕ) (k j : ℕ) :=
  ∑ x ∈ RouteB.samples k, RouteB.sampleW k x *
    datum S (cut (2^k) 4) (level (2^k)) j (RouteB.sampleY k (j-1) x)

private theorem per_row {k d z : ℕ} (hk : 100 ≤ k) (hd : d ∈ bandD (2^k)) :
    |oddRow (2^k) d| ≤ ∑ j ∈ Icc 1 2,
      ∑ u ∈ Icc 1 (RouteB.len k),
        datum (oddPrimes z) (cut (2^k) 4) (level (2^k)) j (raw k (j-1) d u) := by
  let X := (2:ℕ)^k
  let f := datum (oddPrimes z) (cut X 4) (level X)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ J X d, ∑ j ∈ Icc 1 2, if j ∣ X - d*t then f j ((X-d*t)/j) else 0 := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul, L, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact per_t _ _ _ (base_pos (oddPrimes_prime z)) (oddPrimes_coprime z)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => per_j hk hd hj (f j) (MvPairEight.datum_nonneg _ _ _ _)

lemma odd_rows_le {k : ℕ} (hk : 100 ≤ k) (z : ℕ) :
    total (2^k) (fun p q r => |oddRow (2^k) (p*q*r)|) ≤
      ∑ j ∈ Icc 1 2, valueSample (oddPrimes z) k j := by
  let X := (2:ℕ)^k
  let f := datum (oddPrimes z) (cut X 4) (level X)
  calc
    _ ≤ total X (fun p q r => ∑ j ∈ Icc 1 2, ∑ u ∈ Icc 1 (RouteB.len k),
          f j (raw k (j-1) (p*q*r) u)) := by
      exact sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr =>
        per_row hk (in_bandD hp hq hr)
    _ ≤ _ := by
      unfold total
      simp_rw [sum_comm (s := P X 23) (t := Icc 1 2),
        sum_comm (s := P X 20) (t := Icc 1 2),sum_comm (s := P X 17) (t := Icc 1 2)]
      exact sum_le_sum fun j _ => RouteB.sample_majorant k (j-1) (f j)
        (MvPairEight.datum_nonneg _ _ _ _)

theorem small_odd_of_sample (z : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j ∈ Icc 1 2,
      valueSample (oddPrimes (z k)) k j ≤ ε * ((2^k:ℕ):ℝ) * H (2^k)) :
    smallRows oddRow := by
  intro ε he
  filter_upwards [eventually_ge_atTop 100,h (ε/2) (by positivity)] with k hk hs
  refine (odd_rows_le hk (z k)).trans ((sum_le_sum hs).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  push_cast
  ring

end MvPairEight
end
end

/-! ## route08.TailCost -/
section
/-! Exponential decay for the exceptional part of the divisibility model. -/

noncomputable section
namespace MvPairEight
open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical

set_option maxRecDepth 8000 in
private lemma log_two_pow_le (t : ℕ) : Real.log ((2^t:ℕ):ℝ) ≤ (t:ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

set_option maxRecDepth 8000 in
private lemma exceptional_exp {C : ℝ} {P : Finset ℕ} {z t : ℕ} (hz : z = 2^t)
    (hz2 : 2 ≤ z) (hp : ∑ p ∈ P, 1/(p:ℝ) ≤ Real.log (Real.log z) + C) :
    Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) ≤ (t:ℝ)^8 * Real.exp (8*C) := by
  have hl : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8))).trans ?_
  rw [mul_add,Real.exp_add,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log hl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le
    (hz ▸ log_two_pow_le t : Real.log z ≤ (t:ℝ)) 8) (Real.exp_pos _).le

set_option maxRecDepth 8000 in
private lemma exceptional_harmonic {k n a : ℕ} (hn : 1 ≤ n) (hk : k ≤ n^a) :
    (∑ b ∈ Icc 1 (cut (2^k) 4), 1/(b:ℝ)) ≤ 2 * (n:ℝ)^a := by
  let h := cut (2^k) 4
  have hc := cut_bounds (j:=4) (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^k)
  have hh : h ≤ 2^k := (le_self_pow₀ hc.1 (by decide : (4:ℕ) ≠ 0)).trans hc.2
  have h1 : 0 < (h:ℝ) := Nat.cast_pos.mpr hc.1
  have h2 : 1 ≤ (n:ℝ)^a := one_le_pow₀ (by exact_mod_cast hn)
  have hl : Real.log h ≤ (n:ℝ)^a := (Real.log_le_log h1 (Nat.cast_le.mpr hh)).trans
    ((log_two_pow_le k).trans (by exact_mod_cast hk))
  have hm := harmonic_le_one_add_log h
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hm
  simp only [one_div]
  exact hm.trans (by linarith only [hl,h2])

set_option maxRecDepth 8000 in
private lemma exceptional_limit (a b : ℕ) (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 8 * (((n:ℝ)^a)^8 * Real.exp (8*C) / 2^n) *
      (14*(n:ℝ)) * (2*(n:ℝ)^b) ≤ ε := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (a*8 + 1 + b) (by norm_num : (1:ℝ) < 2)
  have hlim : Tendsto (fun n : ℕ => (224*Real.exp (8*C)) *
      ((n:ℝ)^(a*8 + 1 + b) / 2^n)) atTop (nhds 0) := by
    simpa using ht.const_mul (224*Real.exp (8*C))
  filter_upwards [hlim.eventually_lt_const he] with n h
  refine le_trans (le_of_eq ?_) h.le
  rw [pow_add, pow_succ (n:ℝ) (a*8), pow_mul]
  ring

set_option maxRecDepth 8000 in
theorem tail_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let n := Mid.param k; let z := (2:ℕ)^(n^560);
      let h := cut (2^k) 4; ∀ P ⊆ primesUpTo z,
      ModelTransfer.modelTail P h (Mid.level (2^k)) n ≤ ε := by
  obtain ⟨C,_,hp⟩ := prime_budget
  filter_upwards [Mid.parameter_bounds, Mid.param_tendsto.eventually_ge_atTop 1,
      Mid.param_tendsto.eventually (exceptional_limit 560 1001 C ε he)] with k hb hn hl
  let n := Mid.param k
  let Y := Mid.level (2^k)
  intro n' z h P hP
  have hz : 2 ≤ z := le_self_pow₀ (by decide) (pow_ne_zero _ (Nat.ne_of_gt hn))
  have h1 := exceptional_exp (t:=n^560) rfl hz (hp z hz P hP)
  rw [Nat.cast_pow] at h1
  have h2 := Distribution.vm_near hb.1 (estrip h Y) (by
    intro e he
    exact ⟨(mem_filter.mp he).2.2, (mem_Icc.mp (mem_filter.mp he).1).2⟩)
  have h3 := exceptional_harmonic hn hb.2.2.2.2.2.1
  have hv : 0 ≤ ∑ e ∈ estrip h Y, vm e / e := sum_nonneg fun _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  unfold ModelTransfer.modelTail
  refine le_trans ?_ hl
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity))
    h2 hv (by positivity)) h3 (by positivity) (by positivity)

end MvPairEight
end
end

/-! ## route09.Dyadic -/
section
noncomputable section
namespace MvPairEight.ModelTransfer
open Finset Filter MvPairEight.Distribution
open scoped Classical

def distCost (k R h : ℕ) :=
  6168 * (4:ℝ)^R * Real.log h * (RouteB.base k : ℝ)^5962 * RouteB.len k

theorem dyadic_sample :
    ∀ᶠ k : ℕ in atTop, ∀ {κ : Type} {t : Finset κ} {T : κ → Finset ℕ} {v : κ → ℝ}
      {P : Finset ℕ} {h Y j R W : ℕ}, Law P t T v → (∀ p ∈ P, Odd p) →
      (∀ A ∈ pieces R P, base A ≤ W) → 1 ≤ W →
      (RouteB.base k)^4999 * W ≤ Y / j → h^2 * W ≤ (RouteB.base k)^5001 →
      (∑ x ∈ RouteB.samples k, RouteB.sampleW k x *
        datum P h Y j (RouteB.sampleY k (j-1) x)) ≤
      RouteB.mainMass k * modelTotal t T v P h Y j W +
        RouteB.mainMass k * modelTail P h Y R + distCost k R h := by
  filter_upwards [RouteB.sample_error, RouteB.base_tendsto.eventually (RouteB.tau_small 5001)]
    with k hm htau
  intro κ t T v P h Y j R W law ho hW hW1 hlo hhi
  let x := RouteB.base k
  let K := (Icc (x^4999) (x^5001)).filter Odd
  have hK : ∀ m : ℕ, Odd m → Y/j < m*W → m ≤ h^2*W → m ∈ K := by
    intro m hodd hm1 hm2
    have h : x^4999 * W < m * W := hlo.trans_lt hm1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_of_mul_le_mul_right h.le hW1,hm2.trans hhi⟩,hodd⟩
  have hd : ∀ m ∈ K, m.divisors.card ≤ x := fun m hh =>
    htau m (mem_Icc.mp (mem_filter.mp hh).1).2
  have hE := hm (j-1) K fun m hh => ⟨(mem_filter.mp hh).2,mem_Icc.mp (mem_filter.mp hh).1⟩
  apply (datum_transfer law (RouteB.sample_nonneg k) (RouteB.sampleY k (j-1))
    (RouteB.main_nonneg k) ho hW hW1 hK hd).trans
  refine add_le_add le_rfl ?_
  have hl := Real.log_natCast_nonneg h
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
    (show 0 ≤ Real.log h * (x:ℝ)^2 by positivity)) (show (0:ℝ) ≤ 3*4^R by positivity)).trans
  unfold distCost x
  exact le_of_eq (by ring)

theorem dyadic_datum :
    ∀ᶠ k : ℕ in atTop, ∀ {κ : Type} {t : Finset κ} {T : κ → Finset ℕ} {v : κ → ℝ}
      {P : Finset ℕ} {h Y j R W : ℕ}, Law P t T v → (∀ p ∈ P, Odd p) →
      (∀ A ∈ pieces R P, base A ≤ W) → 1 ≤ W →
      (RouteB.base k)^4999 * W ≤ Y / j → h^2 * W ≤ (RouteB.base k)^5001 →
      total (2^k) (fun p q r => ∑ u ∈ Icc 1 (RouteB.len k),
        datum P h Y j (RouteB.rawValue k (j-1) (p*q*r) u)) ≤
      RouteB.mainMass k * modelTotal t T v P h Y j W +
        RouteB.mainMass k * modelTail P h Y R + distCost k R h := by
  filter_upwards [dyadic_sample] with k hk
  intro κ t T v P h Y j R W law ho hW hW1 hlo hhi
  exact (RouteB.sample_majorant k (j-1) (datum P h Y j) (datum_nonneg P h Y j)).trans
    (hk law ho hW hW1 hlo hhi)

theorem distCost_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ k/10000 →
      distCost k n (cut (2^k) 4) ≤ ε * ((2^k:ℕ):ℝ) * H (2^k) := by
  filter_upwards [RouteB.error_small ε he] with k hk
  intro n hn
  apply le_trans _ (hk n hn)
  unfold distCost
  exact le_of_eq (by ring)

end MvPairEight.ModelTransfer
end
end

/-! ## Solve -/
section
noncomputable section
namespace MvPairEight
open Finset Filter Mid MvPairEight.Distribution MvPairEight.ModelTransfer
open scoped Classical

theorem sample_estimate : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Icc 1 2,
    valueSample (primes k) k j ≤
      RouteB.mainMass k * weightTotal k j +
      RouteB.mainMass k * modelTail (primes k) (cut (2^k) 4) (level (2^k)) (param k) +
      distCost k (param k) (cut (2^k) 4) := by
  filter_upwards [dyadic_sample,parameter_bounds,param_tendsto.eventually_ge_atTop 1] with k hs hb hn
  intro j hj
  have hz := radius_two hn
  have ho : ∀ p ∈ primes k, Odd p := fun p hp =>
    (oddPrimes_prime (radius k) p hp).odd_of_ne_two (mem_erase.mp hp).1
  have hx : ∀ p ∈ primes k, p ≤ radius k :=
    fun p hp => (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp
      (oddPrimes_sub (radius k) hp)).2
  have hz1 : 1 ≤ radius k := by omega
  refine hs (uniform_law (oddPrimes_prime (radius k))) ho
    (pieces_le hz1 hx (param k)) (Nat.one_le_pow _ _ hz1) ?_ hb.2.2.2.1
  apply (Nat.le_div_iff_mul_le (mem_Icc.mp hj).1).mpr
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem_Icc.mp hj).2)).trans hb.2.2.1

private theorem combine_costs {M X H a b c ε : ℝ} (he : 0 < ε)
    (hm : 0 ≤ M) (hu : M ≤ 5000 * X * H)
    (ha : a ≤ ε/20000) (hb : b ≤ ε/20000) (hc : c ≤ ε/2 * X * H) :
    M * a + M * b + c ≤ ε * X * H := by
  calc
    _ ≤ M * (ε/20000) + M * (ε/20000) + ε/2 * X * H := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hm)
        (mul_le_mul_of_nonneg_left hb hm)) hc
    _ ≤ 5000*X*H * (ε/20000) + 5000*X*H * (ε/20000) + ε/2 * X * H :=
      by gcongr
    _ = _ := by ring

theorem sample_small (dav : MvPairEight.Input02.Estimate) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ j ∈ Icc 1 2, valueSample (primes k) k j ≤
      ε * ((2^k:ℕ):ℝ) * H (2^k) := by
  filter_upwards [sample_estimate,parameter_bounds,model_small dav (ε/20000) (by positivity),
    tail_small (ε/20000) (by positivity),distCost_small (ε/2) (by positivity)]
    with k hs hparam hm ht hd
  intro j hj
  exact (hs j hj).trans (combine_costs he (RouteB.main_nonneg _) (RouteB.main_bound k)
    (hm j hj) (ht (primes k) (oddPrimes_sub (radius k)))
    (hd _ hparam.2.2.2.2.2.2))

theorem solve (eb : EB01) (mv : MV05) (grh : CriticalLine) (dav : MvPairEight.Input02.Estimate) :
    MV08 ∧ MV09 :=
  joint_of_odd eb mv grh (small_odd_of_sample radius (sample_small dav))
end MvPairEight
end
end

/- Short-term estimate adapted from liusongtang98, verified MV05
   (Apache-2.0, entry 3a15a25d6706e817d09a0dcb347a2ba6fcfc2bee53f081b59a2dcf0dff7badd7).
   The elementary lemmas are in Arithmetic. This specialization uses the
   critical line theorem from Main directly and omits the trivial-zero
   definitions of the original proof. -/
namespace MvPairEight.Basic05
open Finset Real
open scoped Classical
noncomputable section
/-- The von Mangoldt function as a real number. -/
def vmR (e : ℕ) : ℝ := ArithmeticFunction.vonMangoldt e

/-- The short divisor sum appearing in the frozen statement. -/
def Sfun (c q : ℕ) : ℝ :=
  ∑ k ∈ q.divisors.filter (· ≤ c),
    muR k * (Real.log ((q / k : ℕ) : ℝ) -
      ∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e)

/-- The Liouville function as a real number. -/
def liR (t : ℕ) : ℝ := (-1 : ℝ) ^ t.primeFactorsList.length

/-- The moving-window set `J`. -/
def Jset (n d a b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun t =>
    a ≤ t ∧ t ≤ b ∧ n ≤ 4 * (d * t) ∧ 4 * (d * t) ≤ 3 * n

lemma liR_eq {t : ℕ} (ht : 1 ≤ t) : liR t = (ArithmeticFunction.liouville t : ℝ) := by
  rw [liR, ArithmeticFunction.liouville_apply (by omega),
    ArithmeticFunction.cardFactors_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma abs_liR_le_one (t : ℕ) : |liR t| ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ t.primeFactorsList.length with h | h <;> rw [liR, h] <;> norm_num

lemma abs_liR_eq_one (t : ℕ) : |liR t| = 1 := by
  rcases neg_one_pow_eq_or ℝ t.primeFactorsList.length with h | h <;> rw [liR, h] <;> norm_num

lemma liR_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    liR (a * b) = liR a * liR b := by
  rw [liR_eq (by nlinarith), liR_eq ha, liR_eq hb, ArithmeticFunction.liouville_apply_mul]
  push_cast
  ring

lemma sum_divisors_filter (q c : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    (∑ k ∈ q.divisors.filter (· ≤ c), f k)
      = ∑ k ∈ Finset.Icc 1 c, if k ∣ q then f k else 0 := by
  rw [divisors_filter_eq q c hq, Finset.sum_filter]

lemma Sfun_expand (c q : ℕ) (hq : 1 ≤ q) :
    Sfun c q
      = (∑ k ∈ Finset.Icc 1 c,
            if k ∣ q then muR k * Real.log ((q / k : ℕ) : ℝ) else 0)
        - (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ q then muR k * vmR e else 0) := by
  unfold Sfun
  have h1 : ∀ k ∈ q.divisors.filter (· ≤ c),
      muR k * (Real.log ((q / k : ℕ) : ℝ)
          - ∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e)
        = muR k * Real.log ((q / k : ℕ) : ℝ)
          - muR k * (∑ e ∈ (q / k).divisors.filter (· ≤ c), vmR e) := by
    intro k _; rw [mul_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_divisors_filter q c hq]
  · rw [sum_divisors_filter q c hq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
    by_cases hkq : k ∣ q
    · rw [ite_eq_left hkq]
      have hqk : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkq) (by omega)
      rw [sum_divisors_filter (q / k) c hqk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∣ q / k
      · have hke : k * e ∣ q := (Nat.dvd_div_iff_mul_dvd hkq).mp he
        rw [ite_eq_left he, ite_eq_left hke]
      · have hke : ¬ (k * e ∣ q) := fun h => he ((Nat.dvd_div_iff_mul_dvd hkq).mpr h)
        rw [ite_eq_right he, ite_eq_right hke, mul_zero]
    · rw [ite_eq_right hkq]
      have hzero : ∀ e ∈ Finset.Icc 1 c, ¬ k * e ∣ q := by
        intro e _ h
        exact hkq (dvd_trans (dvd_mul_right k e) h)
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      rw [ite_eq_right (hzero e he)]


section APBound

/-- The analytic input obtained from `ApAllModuliGrhClosure` under GRH. -/
def APHyp (C K x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
        (ArithmeticFunction.liouville n : ℝ)|
      ≤ K * (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)))

lemma sum_liR_eq_liouville (X q a : ℕ) :
    (∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = a % q), liR s)
      = ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = a % q),
          (ArithmeticFunction.liouville s : ℝ) := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
  exact liR_eq hs1

lemma sqrt_exp_le {C X Xmax : ℝ} (hC : 0 < C) (hX0 : 0 < X) (hX : X ≤ Xmax)
    (hXge : Real.exp 2 ≤ X) :
    Real.sqrt X * Real.exp (C * Real.sqrt (Real.log X) / Real.log (Real.log X))
      ≤ Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := by
  have hXmax0 : 0 < Xmax := lt_of_lt_of_le hX0 hX
  have hlog2 : (2 : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hXge
    rwa [Real.log_exp] at h1
  have hlogXpos : 0 < Real.log X := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogle2 : Real.log 2 ≤ Real.log (Real.log X) := Real.log_le_log (by norm_num) hlog2
  have hloglepos : 0 < Real.log (Real.log X) := lt_of_lt_of_le hlog2pos hlogle2
  have hlogXle : Real.log X ≤ Real.log Xmax := Real.log_le_log hX0 hX
  have hsqrtlog : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log Xmax) :=
    Real.sqrt_le_sqrt hlogXle
  have harg : C * Real.sqrt (Real.log X) / Real.log (Real.log X)
      ≤ C * Real.sqrt (Real.log Xmax) / Real.log 2 := by
    have h1 : C * Real.sqrt (Real.log X) ≤ C * Real.sqrt (Real.log Xmax) :=
      mul_le_mul_of_nonneg_left hsqrtlog hC.le
    calc C * Real.sqrt (Real.log X) / Real.log (Real.log X)
        ≤ (C * Real.sqrt (Real.log Xmax)) / Real.log (Real.log X) :=
          div_le_div_of_nonneg_right h1 hloglepos.le
      _ ≤ (C * Real.sqrt (Real.log Xmax)) / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2pos hlogle2
  have hsqrt : Real.sqrt X ≤ Real.sqrt Xmax := Real.sqrt_le_sqrt hX
  have hexp : Real.exp (C * Real.sqrt (Real.log X) / Real.log (Real.log X))
      ≤ Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_le_exp.mpr harg
  exact mul_le_mul hsqrt hexp (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma E0_nonneg {C x0 Xmax Qmax : ℝ} (hx0 : 0 ≤ x0) :
    0 ≤ Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)
      + max x0 (Qmax + 1) := by
  have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
  have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
  have h3 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0 (le_max_left _ _)
  exact add_nonneg (mul_nonneg h1 h2.le) h3

lemma ap_prefix_coprime {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C) (hK : 0 < K)
    (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax) (hr : Nat.Coprime r q)
    {X : ℕ} (hX : (X : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
      ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1) := by
  by_cases hsmall : (X : ℝ) < x0
  · have hle1 : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s| ≤ (X : ℝ) := by
      calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), |liR s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), (1 : ℝ) :=
            Finset.sum_le_sum fun s _ => abs_liR_le_one s
        _ = (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 X).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ (X : ℝ) := by
            have hc : (Finset.Icc 1 X).card ≤ X := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hc
    have hKb_nn : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    linarith [hle1, hsmall, le_max_left x0 (Qmax + 1), hKb_nn]
  · push_neg at hsmall
    by_cases hqle : (q : ℝ) ≤ Real.sqrt (X : ℝ)
    · have hAPx := hAP (X : ℝ) hsmall q r hq1 hqle hr
      rw [← sum_liR_eq_liouville] at hAPx
      rw [Nat.floor_natCast] at hAPx
      have hpos : 0 < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) (le_trans hx0 hsmall)
      have hb := sqrt_exp_le (C := C) (X := (X:ℝ)) (Xmax := Xmax) hC hpos hX (le_trans hx0 hsmall)
      have hKb : K * (Real.sqrt (X:ℝ) * Real.exp (C * Real.sqrt (Real.log (X:ℝ)) / Real.log (Real.log (X:ℝ))))
          ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hb hK.le
      have hmaxnn : (0:ℝ) ≤ max x0 (Qmax + 1) := le_trans (by linarith) (le_max_right _ _)
      have hsum_le : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) :=
        hAPx.trans hKb
      linarith [hsum_le, hmaxnn]
    · push_neg at hqle
      have hXlt_real : (X : ℝ) < (q : ℝ) * (q : ℝ) := by
        have hqnn : (0:ℝ) ≤ (q:ℝ) := by positivity
        have hspos : (0:ℝ) ≤ Real.sqrt (X:ℝ) := Real.sqrt_nonneg _
        have hdiff : 0 < ((q:ℝ) - Real.sqrt (X:ℝ)) * ((q:ℝ) + Real.sqrt (X:ℝ)) :=
          mul_pos (by linarith) (by linarith)
        have hsq : (Real.sqrt (X:ℝ)) ^ 2 = (X:ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [hdiff, hsq]
      have hXlt : X < q * q := by exact_mod_cast hXlt_real
      have hcard : ((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card ≤ q := by
        have hqpos : 0 < q := hq1
        have hinj : Set.InjOn (fun s => s / q)
            ↑((Finset.Icc 1 X).filter (fun s => s % q = r % q)) := by
          intro s1 h1 s2 h2 hdiv
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have e1 : s1 % q = r % q := h1.2
          have e2 : s2 % q = r % q := h2.2
          have h1' : s1 = q * (s1 / q) + r % q := by
            rw [← e1]; exact (Nat.div_add_mod s1 q).symm
          have h2' : s2 = q * (s2 / q) + r % q := by
            rw [← e2]; exact (Nat.div_add_mod s2 q).symm
          simp only at hdiv
          rw [hdiv] at h1'
          exact h1'.trans h2'.symm
        have himg : ∀ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), s / q ∈ Finset.range q := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hqpos]
          exact lt_of_le_of_lt hs.1.2 hXlt
        calc ((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card
            = (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).image (fun s => s / q)).card := by
              rw [Finset.card_image_of_injOn hinj]
          _ ≤ (Finset.range q).card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
              exact himg s hs
          _ = q := Finset.card_range q
      have hsum : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s| ≤ (q : ℝ) := by
        have h1 : |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
            ≤ (((Finset.Icc 1 X).filter (fun s => s % q = r % q)).card : ℝ) := by
          calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
              ≤ ∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), |liR s| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), (1 : ℝ) :=
                Finset.sum_le_sum fun s _ => abs_liR_le_one s
            _ = _ := by simp
        exact h1.trans (by exact_mod_cast hcard)
      have hKterm : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
        have h1 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
        have h2 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
        positivity
      calc |∑ s ∈ (Finset.Icc 1 X).filter (fun s => s % q = r % q), liR s|
          ≤ (q : ℝ) := hsum
        _ ≤ Qmax := hqQ
        _ ≤ Qmax + 1 := by linarith
        _ ≤ max x0 (Qmax + 1) := le_max_right _ _
        _ ≤ _ := by linarith


lemma ap_interval_coprime {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax) (hr : Nat.Coprime r q)
    {l h : ℕ} (hl : 1 ≤ l) (hhX : (h : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  by_cases hlh : l ≤ h
  · have hFG : (Finset.Icc 1 h).filter (fun s => s % q = r % q)
        = ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
          ∪ ((Finset.Icc l h).filter (fun s => s % q = r % q)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hs : s ≤ l - 1
        · exact Or.inl ⟨⟨h1, hs⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
        ((Finset.Icc l h).filter (fun s => s % q = r % q)) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    have hsum : ∑ s ∈ ((Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q))
          ∪ ((Finset.Icc l h).filter (fun s => s % q = r % q)), liR s
        = (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s)
          + (∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s) :=
      Finset.sum_union hdisj
    rw [← hFG] at hsum
    have hbF : |∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s|
        ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1) :=
      ap_prefix_coprime hAP hC hK hx0 hXmax hQmax hq1 hqQ hr (X := h) hhX
    have hbG : |∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s|
        ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1) := by
      refine ap_prefix_coprime hAP hC hK hx0 hXmax hQmax hq1 hqQ hr (X := l - 1) ?_
      have h1 : ((l - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast (le_trans (Nat.sub_le l 1) hlh)
      exact le_trans h1 hhX
    have hTeq : ∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s
        = (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
          - (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s) := by
      rw [hsum]; ring
    rw [hTeq]
    have := abs_sub
      (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
      (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s)
    linarith [abs_sub (∑ s ∈ (Finset.Icc 1 h).filter (fun s => s % q = r % q), liR s)
      (∑ s ∈ (Finset.Icc 1 (l - 1)).filter (fun s => s % q = r % q), liR s), hbF, hbG]
  · have hempty : Finset.Icc l h = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have hTempty : (Finset.Icc l h).filter (fun s => s % q = r % q) = ∅ := by
      rw [hempty]; simp
    rw [hTempty]
    simp only [Finset.sum_empty, abs_zero]
    have hx0nn : (0:ℝ) ≤ x0 := le_trans (by positivity) hx0
    have h1 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h2 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h3 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    have h2 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)

lemma ap_interval_general {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hXmax : 0 ≤ Xmax) (hQmax : (1 : ℝ) ≤ Qmax)
    {q r : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qmax)
    {l h : ℕ} (hl : 1 ≤ l) (hhX : (h : ℝ) ≤ Xmax) :
    |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  set a : ℕ := r % q with hadef
  set g : ℕ := Nat.gcd a q with hgdef
  set q' : ℕ := q / g with hq'def
  set a' : ℕ := a / g with ha'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
  have hgdq : g ∣ q := Nat.gcd_dvd_right a q
  have hgda : g ∣ a := Nat.gcd_dvd_left a q
  have hqm : g * q' = q := by rw [hq'def]; exact Nat.mul_div_cancel' hgdq
  have ham : g * a' = a := by rw [ha'def]; exact Nat.mul_div_cancel' hgda
  have hg1 : 1 ≤ g := hgpos
  have hq'1 : 1 ≤ q' := by
    rw [hq'def]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hgdq) hgpos
  have hq'Q : (q' : ℝ) ≤ Qmax := by
    have hle : q' ≤ q := by rw [hq'def]; exact Nat.div_le_self q g
    exact le_trans (by exact_mod_cast hle) hqQ
  have hcop' : Nat.Coprime a' q' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := q) (by omega : (0:ℕ) < Nat.gcd a q)
    have haeq : a / Nat.gcd a q = a' := by rw [ha'def, hgdef]
    have hqeq : q / Nat.gcd a q = q' := by rw [hq'def, hgdef]
    rwa [haeq, hqeq] at h
  have ha'lt : a' < q' := by
    have ha_lt : a < q := Nat.mod_lt _ (by omega)
    have hlt : g * a' < g * q' := by rw [ham, hqm]; exact ha_lt
    exact (Nat.mul_lt_mul_left hgpos).mp hlt
  set L : ℕ := (l + g - 1) / g with hLdef
  set U : ℕ := h / g with hUdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Nat.le_div_iff_mul_le hgpos]
    omega
  have hUX : (U : ℝ) ≤ Xmax := by
    have hUle : U ≤ h := by rw [hUdef]; exact Nat.div_le_self h g
    exact le_trans (by exact_mod_cast hUle) hhX
  have hmemp : ∀ s, (s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q))
      ↔ (s ∈ Finset.Icc l h ∧ s % q = a) := by
    intro s
    rw [Finset.mem_filter, hadef]
  have hcard1 : ∀ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q),
      g ∣ s ∧ s / g ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q') := by
    intro s hs
    obtain ⟨hsl, hmod⟩ := (hmemp s).mp hs
    obtain ⟨hls, hsh⟩ := Finset.mem_Icc.mp hsl
    -- g divides s
    have hdecomp : s = q * (s / q) + a := by
      have := Nat.div_add_mod s q
      rw [hmod] at this
      exact this.symm
    have hge : s = g * (q' * (s / q) + a') := by
      calc s = q * (s / q) + a := hdecomp
        _ = (g * q') * (s / q) + g * a' := by rw [hqm, ham]
        _ = g * (q' * (s / q) + a') := by ring
    have hgs : g ∣ s := ⟨q' * (s / q) + a', hge⟩
    refine ⟨hgs, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · -- L ≤ s / g
        rw [hLdef, Nat.div_le_iff_le_mul hgpos]
        have hsg : (s / g) * g = s := by
          rw [mul_comm]; exact Nat.mul_div_cancel' hgs
        rw [hsg]
        omega
      · -- s / g ≤ U
        rw [hUdef]
        exact Nat.div_le_div_right hsh
    · -- residue
      have hsg_eq : s / g = q' * (s / q) + a' := by
        have h1 : g * (s / g) = g * (q' * (s / q) + a') := by
          calc g * (s / g) = s := Nat.mul_div_cancel' hgs
            _ = g * (q' * (s / q) + a') := hge
        exact Nat.eq_of_mul_eq_mul_left hgpos h1
      rw [hsg_eq]
      simp only [Nat.mul_add_mod_self_left]
  have hcard2 : ∀ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'),
      g * u ∈ (Finset.Icc l h).filter (fun s => s % q = r % q) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hLu, hUu⟩, hmod⟩ := hu
    have hmod' : u % q' = a' := by
      rw [hmod, Nat.mod_eq_of_lt ha'lt]
    -- bounds
    have hgl : l ≤ g * u := by
      have h1 : l + g - 1 ≤ u * g + g - 1 := (Nat.div_le_iff_le_mul hgpos).mp hLu
      have h2 : u * g = g * u := Nat.mul_comm u g
      omega
    have hgu : g * u ≤ h := by
      have h1 : u * g ≤ h := (Nat.le_div_iff_mul_le hgpos).mp hUu
      calc g * u = u * g := Nat.mul_comm g u
        _ ≤ h := h1
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact ⟨hgl, hgu⟩
    · -- residue: (g*u) % q = r % q
      have hu_decomp : u = q' * (u / q') + a' := by
        have := Nat.div_add_mod u q'
        rw [hmod'] at this
        exact this.symm
      have hu' : g * u = g * (q' * (u / q') + a') := congrArg (fun x => g * x) hu_decomp
      have hgu_eq : g * u = q * (u / q') + a := by
        calc g * u = g * (q' * (u / q') + a') := hu'
          _ = (g * q') * (u / q') + g * a' := by ring
          _ = q * (u / q') + a := by rw [hqm, ham]
      rw [hgu_eq]
      simp only [Nat.mul_add_mod_self_left]
      have halt : a < q := by rw [hadef]; exact Nat.mod_lt r (by omega)
      rw [Nat.mod_eq_of_lt halt, hadef]
  -- equality of sums
  have hT_eq : (Finset.Icc l h).filter (fun s => s % q = r % q)
      = ((Finset.Icc L U).filter (fun u => u % q' = a' % q')).image (fun u => g * u) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hgs, hmem⟩ := hcard1 s hs
      exact Finset.mem_image.mpr ⟨s / g, hmem, Nat.mul_div_cancel' hgs⟩
    · intro hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      exact hcard2 u hu
  have hinj : Set.InjOn (fun u => g * u)
      ↑((Finset.Icc L U).filter (fun u => u % q' = a' % q')) := by
    intro u1 _ u2 _ hh
    exact Nat.eq_of_mul_eq_mul_left hgpos hh
  have hsum1 : ∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s
      = ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR (g * u) := by
    rw [hT_eq, Finset.sum_image hinj]
  have hsum2 : ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR (g * u)
      = liR g * ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    exact liR_mul hg1 (le_trans hL1 hu.1.1)
  have hbound := ap_interval_coprime hAP hC hK hx0 hXmax hQmax hq'1 hq'Q hcop' (l := L) (h := U) hL1 hUX
  calc |∑ s ∈ (Finset.Icc l h).filter (fun s => s % q = r % q), liR s|
      = |liR g * ∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := by
        rw [hsum1, hsum2]
    _ = |liR g| * |∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := abs_mul _ _
    _ = |∑ u ∈ (Finset.Icc L U).filter (fun u => u % q' = a' % q'), liR u| := by
        rw [abs_liR_eq_one, one_mul]
    _ ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := hbound


lemma Jset_ap_bound {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d a b m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hm1 : 1 ≤ m) (hmQ : (m : ℝ) ≤ Qmax)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax) :
    |∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
  have hXmaxnn : 0 ≤ Xmax := le_trans (by positivity) hXmax
  have hRHSnn : 0 ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) := by
    have h1 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
      have h2 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
      have h3 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
      positivity
    have hx0nn : 0 ≤ x0 := le_trans (by positivity) hx0
    have h2 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
    linarith
  by_cases hS : (Jset n d a b).filter (fun t => m ∣ n - d * t) = ∅
  · rw [hS]; simp only [Finset.sum_empty, abs_zero]
    exact hRHSnn
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hmd : Nat.Coprime m d := by
      have ht0' := ht0
      simp only [Finset.mem_filter] at ht0'
      obtain ⟨ht0J, ht0m⟩ := ht0'
      have hle : d * t0 ≤ n := by
        simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at ht0J
        obtain ⟨_, _, _, h4⟩ := ht0J
        omega
      have hgdv : Nat.gcd m d ∣ n := by
        have h1 : Nat.gcd m d ∣ n - d * t0 := dvd_trans (Nat.gcd_dvd_left m d) ht0m
        have h2 : Nat.gcd m d ∣ d * t0 := dvd_trans (Nat.gcd_dvd_right m d) (dvd_mul_right d t0)
        have h3 := Nat.dvd_add h1 h2
        rwa [Nat.sub_add_cancel hle] at h3
      have h4 : Nat.gcd m d ∣ Nat.gcd d n := Nat.dvd_gcd (Nat.gcd_dvd_right m d) hgdv
      rw [hcop.gcd_eq_one] at h4
      have hpos : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left d (by omega)
      rw [Nat.coprime_iff_gcd_eq_one]
      exact Nat.dvd_one.mp h4
    set h : ℕ := Nat.gcd n m with hhdef
    have hhpos : 0 < h := by rw [hhdef]; exact Nat.gcd_pos_of_pos_left m (by omega)
    have hhdn : h ∣ n := by rw [hhdef]; exact Nat.gcd_dvd_left n m
    have hhdm : h ∣ m := by rw [hhdef]; exact Nat.gcd_dvd_right n m
    set n' : ℕ := n / h with hn'def
    set m' : ℕ := m / h with hm'def
    have hhmul : h * m' = m := by rw [hm'def]; exact Nat.mul_div_cancel' hhdm
    have hhnmul : h * n' = n := by rw [hn'def]; exact Nat.mul_div_cancel' hhdn
    have hh1 : 1 ≤ h := hhpos
    have h4dh1 : 1 ≤ 4 * d * h := by
      have h1 : 0 < 4 * d := by omega
      have h2 := Nat.mul_pos h1 hhpos
      omega
    have hcop_nm : Nat.Coprime n' m' := by
      have h1 := Nat.coprime_div_gcd_div_gcd (m := n) (n := m) (by rw [← hhdef]; exact hhpos)
      have h2 : n / Nat.gcd n m = n' := by rw [hn'def, hhdef]
      have h3 : m / Nat.gcd n m = m' := by rw [hm'def, hhdef]
      rwa [h2, h3] at h1
    have hcop_dm' : Nat.Coprime d m' := by
      have h1 : m' ∣ m := by rw [hm'def]; exact Nat.div_dvd_of_dvd hhdm
      exact (hmd.coprime_dvd_left h1).symm
    have hm'1 : 1 ≤ m' := by
      have h1 : 0 < m' := by
        rw [hm'def]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hhdm) hhpos
      omega
    have hhm' : Nat.Coprime h d := hmd.coprime_dvd_left hhdm
    haveI : NeZero m' := ⟨by omega⟩
    let ud : (ZMod m')ˣ := ZMod.unitOfCoprime d hcop_dm'
    let un : (ZMod m')ˣ := ZMod.unitOfCoprime n' hcop_nm
    let ruz : (ZMod m')ˣ := un * ud⁻¹
    let r : ℕ := (ruz : ZMod m').val
    have hud : (ud : ZMod m') = (d : ZMod m') := ZMod.coe_unitOfCoprime d hcop_dm'
    have hun : (un : ZMod m') = (n' : ZMod m') := ZMod.coe_unitOfCoprime n' hcop_nm
    have hrval : ((r : ℕ) : ZMod m') = (ruz : ZMod m') := ZMod.natCast_zmod_val _
    have hr_cop : Nat.Coprime r m' := by
      have h1 : IsUnit ((r : ℕ) : ZMod m') := by
        rw [hrval]; exact ⟨ruz, rfl⟩
      exact (ZMod.isUnit_iff_coprime r m').mp h1
    have hmul_iff : ∀ x : ZMod m',
        (d : ZMod m') * x = (n' : ZMod m') ↔ x = (ruz : ZMod m') := by
      intro x
      rw [← hud, ← hun]
      constructor
      · intro hx
        calc x = (((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * (ud : ZMod m')) * x := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = ((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * ((ud : ZMod m') * x) := by ring
          _ = ((ud⁻¹ : (ZMod m')ˣ) : ZMod m') * (un : ZMod m') := by rw [hx]
          _ = (ruz : ZMod m') := by
              rw [← Units.val_mul]
              congr 1
              exact mul_comm _ _
      · intro hx
        rw [hx]
        simp only [ruz]
        rw [← Units.val_mul]
        congr 1
        rw [← mul_assoc, mul_comm (ud : (ZMod m')ˣ) un, mul_assoc, mul_inv_cancel, mul_one]
    have hstep : ∀ s : ℕ, d * s ≤ n' → (m' ∣ (n' - d * s) ↔ s % m' = r % m') := by
      intro s hle
      have hsub : n' - d * s + d * s = n' := Nat.sub_add_cancel hle
      have h1 : m' ∣ (n' - d * s) ↔ ((n' - d * s : ℕ) : ZMod m') = 0 :=
        (ZMod.natCast_eq_zero_iff (n' - d * s) m').symm
      have h2 : ((n' - d * s : ℕ) : ZMod m') = 0 ↔
          (n' : ZMod m') = (d : ZMod m') * (s : ZMod m') := by
        have ha : ((n' : ℕ) : ZMod m') = (((n' - d * s) + d * s : ℕ) : ZMod m') := by rw [hsub]
        rw [ha, Nat.cast_add, Nat.cast_mul]
        constructor
        · intro hz; rw [hz, zero_add]
        · intro heq
          have := congrArg (fun z => z - (d : ZMod m') * (s : ZMod m')) heq
          simpa [add_sub_cancel_right] using this
      have h3 : (n' : ZMod m') = (d : ZMod m') * (s : ZMod m') ↔
          (s : ZMod m') = (ruz : ZMod m') := by
        rw [eq_comm]
        exact hmul_iff (s : ZMod m')
      have h4 : (s : ZMod m') = (ruz : ZMod m') ↔ s % m' = r % m' := by
        rw [← hrval]
        exact (ZMod.natCast_eq_natCast_iff' s r m')
      rw [h1, h2, h3, h4]
    -- define L,U,W
    set L : ℕ := max 1 (max ((a + h - 1) / h) ((n + 4 * d * h - 1) / (4 * d * h))) with hLdef
    set U : ℕ := min (b / h) (3 * n / (4 * d * h)) with hUdef
    set W : Finset ℕ := (Finset.Icc L U).filter (fun s => s % m' = r % m') with hWdef
    have hL1 : 1 ≤ L := le_max_left _ _
    have hUh : U ≤ 3 * n / (4 * d * h) := min_le_right _ _
    have hUX : (U : ℝ) ≤ Xmax := by
      have hle1 : U ≤ 3 * n / (4 * d) := by
        refine le_trans hUh (Nat.div_le_div_left ?_ (by omega : 0 < 4 * d))
        have h1 : 4 * d * 1 ≤ 4 * d * h := Nat.mul_le_mul_left (4 * d) hh1
        simpa using h1
      calc (U : ℝ) ≤ ((3 * n / (4 * d) : ℕ) : ℝ) := by exact_mod_cast hle1
        _ ≤ (3 : ℝ) * (n:ℝ) / (4 * (d:ℝ)) := by
            have h := Nat.cast_div_le (α := ℝ) (m := 3 * n) (n := 4 * d)
            push_cast at h ⊢
            exact h
        _ ≤ Xmax := hXmax
    have hdivt : ∀ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), h ∣ t := by
      intro t ht
      obtain ⟨htJ, hm⟩ := Finset.mem_filter.mp ht
      simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
      obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
      have htle : d * t ≤ n := by omega
      have h1 : h ∣ n - d * t := dvd_trans hhdm hm
      have h2 : h ∣ n := hhdn
      have h3 : h ∣ n - (n - d * t) := Nat.dvd_sub h2 h1
      have h4 : n - (n - d * t) = d * t := by omega
      rw [h4] at h3
      exact hhm'.dvd_of_dvd_mul_left h3
    have hmemW : ∀ s, s ∈ W ↔ ((L ≤ s ∧ s ≤ U) ∧ s % m' = r % m') := by
      intro s; simp only [W, Finset.mem_filter, Finset.mem_Icc]
    -- forward map
    have htoW : ∀ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t),
        t / h ∈ W := by
      intro t ht
      obtain ⟨htJ, htm⟩ := (Finset.mem_filter.mp ht)
      simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
      obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
      have hdvd : h ∣ t := hdivt t ht
      have hh : h * (t / h) = t := Nat.mul_div_cancel' hdvd
      have hdtle : d * t ≤ n := by omega
      have hs1 : 1 ≤ t / h := by
        have hle : h ≤ t := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hle hhpos
      rw [hmemW]
      have hh' : (t / h) * h = t := by rw [mul_comm]; exact hh
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- L ≤ t / h
        rw [hLdef]
        refine max_le hs1 (max_le ?_ ?_)
        · rw [Nat.div_le_iff_le_mul hhpos]
          rw [hh']
          omega
        · rw [Nat.div_le_iff_le_mul (by positivity : 0 < 4 * d * h)]
          have e : (t / h) * (4 * d * h) = 4 * (d * t) := by
            rw [show (t / h) * (4 * d * h) = 4 * d * ((t / h) * h) by ring, hh']
            ring
          rw [e]
          omega
      · -- t / h ≤ U
        rw [hUdef]
        refine le_min ?_ ?_
        · rw [Nat.le_div_iff_mul_le hhpos, hh']
          exact htb
        · rw [Nat.le_div_iff_mul_le (by positivity : 0 < 4 * d * h)]
          have e : (t / h) * (4 * d * h) = 4 * (d * t) := by
            rw [show (t / h) * (4 * d * h) = 4 * d * ((t / h) * h) by ring, hh']
            ring
          rw [e]
          exact hthi
      · -- residue
        have hds : d * (t / h) ≤ n' := by
          have h1 : (d * (t / h)) * h ≤ n' * h := by
            have e1 : (d * (t / h)) * h = d * t := by
              rw [mul_assoc, hh']
            have e2 : n' * h = n := by rw [mul_comm]; exact hhnmul
            rw [e1, e2]; exact hdtle
          exact Nat.le_of_mul_le_mul_right h1 hhpos
        have hmdvd' : m' ∣ n' - d * (t / h) := by
          have heq : n - d * t = h * (n' - d * (t / h)) := by
            have e1 : h * (n' - d * (t / h)) = h * n' - h * (d * (t / h)) :=
              Nat.mul_sub_left_distrib h n' (d * (t / h))
            rw [e1, hhnmul]
            have e2 : h * (d * (t / h)) = d * (h * (t / h)) := by ring
            rw [e2, hh]
          have htm' : m ∣ h * (n' - d * (t / h)) := by rw [← heq]; exact htm
          rw [← hhmul] at htm'
          exact (Nat.mul_dvd_mul_iff_left hhpos).mp htm'
        exact (hstep (t / h) hds).mp hmdvd'
    -- reverse map
    have htoS : ∀ s ∈ W, h * s ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t) := by
      intro s hs
      rw [hmemW] at hs
      obtain ⟨⟨hLs, hUs⟩, hmod⟩ := hs
      have hLexp : max 1 (max ((a + h - 1) / h) ((n + 4 * d * h - 1) / (4 * d * h))) ≤ s := by
        rw [← hLdef]; exact hLs
      have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hLexp
      have hc1 : (a + h - 1) / h ≤ s :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLexp
      have hc2 : (n + 4 * d * h - 1) / (4 * d * h) ≤ s :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLexp
      have ha_le : a ≤ h * s := by
        have h1 := (Nat.div_le_iff_le_mul hhpos).mp hc1
        have e : s * h = h * s := Nat.mul_comm s h
        rw [e] at h1
        omega
      have hb_ge : h * s ≤ b := by
        have h1 : s ≤ b / h := le_trans hUs (min_le_left _ _)
        have h2 := (Nat.le_div_iff_mul_le hhpos).mp h1
        rwa [mul_comm s h] at h2
      have hn_le : n ≤ 4 * (d * (h * s)) := by
        have h1 := (Nat.div_le_iff_le_mul (by positivity : 0 < 4 * d * h)).mp hc2
        have e : s * (4 * d * h) = 4 * (d * (h * s)) := by ring
        rw [e] at h1
        have e1 : n + (4 * d * h - 1) = n + 4 * d * h - 1 := by
          rw [Nat.add_sub_assoc h4dh1]
        have e2 : 4 * (d * (h * s)) + (4 * d * h - 1) = 4 * (d * (h * s)) + 4 * d * h - 1 := by
          rw [Nat.add_sub_assoc h4dh1]
        have h1' : n + (4 * d * h - 1) ≤ 4 * (d * (h * s)) + (4 * d * h - 1) := by
          rw [e1, e2]; exact h1
        exact Nat.le_of_add_le_add_right h1'
      have h3n : 4 * (d * (h * s)) ≤ 3 * n := by
        have h1 : s ≤ 3 * n / (4 * d * h) := le_trans hUs (min_le_right _ _)
        have h2 := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * d * h)).mp h1
        have e : s * (4 * d * h) = 4 * (d * (h * s)) := by ring
        rwa [e] at h2
      have htsn : h * s ≤ n := by
        have hmul : 1 * (h * s) ≤ d * (h * s) := Nat.mul_le_mul_right (h * s) hd
        rw [one_mul] at hmul
        have h4 : 4 * (h * s) ≤ 4 * (d * (h * s)) := Nat.mul_le_mul_left 4 hmul
        have h5 : 4 * (h * s) ≤ 3 * n := le_trans h4 h3n
        omega
      have hmemJ : h * s ∈ Jset n d a b := by
        rw [Jset, Finset.mem_filter, Finset.mem_Icc]
        have h1s : 1 ≤ h * s := by
          have := Nat.mul_pos hhpos (by omega : 0 < s)
          omega
        exact ⟨⟨h1s, htsn⟩, ha_le, hb_ge, hn_le, h3n⟩
      refine Finset.mem_filter.mpr ⟨hmemJ, ?_⟩
      have hds : d * s ≤ n' := by
        have h1 : d * s * h ≤ n' * h := by
          have e1 : d * s * h = d * (h * s) := by ring
          have e2 : n' * h = n := by rw [mul_comm]; exact hhnmul
          rw [e1, e2]
          omega
        exact Nat.le_of_mul_le_mul_right h1 hhpos
      have hmdvd : m' ∣ n' - d * s := (hstep s hds).mpr hmod
      have heq : n - d * (h * s) = h * (n' - d * s) := by
        have e1 : h * (n' - d * s) = h * n' - h * (d * s) :=
          Nat.mul_sub_left_distrib h n' (d * s)
        rw [e1, hhnmul]
        have e2 : h * (d * s) = d * (h * s) := by ring
        rw [e2]
      rw [heq, ← hhmul]
      exact (Nat.mul_dvd_mul_iff_left hhpos).mpr hmdvd
    have hSeq : (Jset n d a b).filter (fun t => m ∣ n - d * t) = W.image (fun s => h * s) := by
      ext t
      constructor
      · intro ht
        have hdvd := hdivt t ht
        exact Finset.mem_image.mpr ⟨t / h, htoW t ht, Nat.mul_div_cancel' hdvd⟩
      · intro ht
        obtain ⟨s, hsW, hst⟩ := Finset.mem_image.mp ht
        rw [← hst]
        exact htoS s hsW
    have hinj : Set.InjOn (fun s => h * s) (W : Set ℕ) := by
      intro a1 _ a2 _ he
      exact Nat.eq_of_mul_eq_mul_left hhpos he
    have hsum1 : ∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t
        = ∑ s ∈ W, liR (h * s) := by
      rw [hSeq, Finset.sum_image hinj]
    have hsum2 : ∑ s ∈ W, liR (h * s) = liR h * ∑ s ∈ W, liR s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := by
        rw [hmemW] at hs; exact le_trans hL1 hs.1.1
      exact liR_mul hh1 hs1
    have hm'Q : (m' : ℝ) ≤ Qmax := by
      have h1 : m' ≤ m := by rw [hm'def]; exact Nat.div_le_self m h
      exact le_trans (by exact_mod_cast h1) hmQ
    have hWb := ap_interval_general hAP hC hK hx0 hXmaxnn hQmax (q := m') (r := r)
      hm'1 hm'Q hL1 hUX
    calc |∑ t ∈ (Jset n d a b).filter (fun t => m ∣ n - d * t), liR t|
        = |liR h * ∑ s ∈ W, liR s| := by rw [hsum1, hsum2]
      _ = |liR h| * |∑ s ∈ W, liR s| := abs_mul _ _
      _ = |∑ s ∈ W, liR s| := by rw [abs_liR_eq_one, one_mul]
      _ ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1)) := hWb

lemma Bk_bound {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d a b : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax)
    {k : ℕ} (hk1 : 1 ≤ k) (hkQ : (k : ℝ) ≤ Qmax) :
    |∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
        liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        + max x0 (Qmax + 1)) * Real.log (n : ℝ) := by
  set E0v : ℝ := K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
    + max x0 (Qmax + 1) with hE0v
  have hXmaxnn : 0 ≤ Xmax := le_trans (by positivity) hXmax
  set Tk : Finset ℕ := (Jset n d a b).filter (fun t => k ∣ n - d * t) with hTk
  have hmt : ∀ t ∈ Tk, 1 ≤ (n - d * t) / k := by
    intro t ht
    obtain ⟨htJ, hkt⟩ := Finset.mem_filter.mp ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
    have hdtle : d * t ≤ n := by omega
    have hpos : 0 < n - d * t := by omega
    have hle := Nat.le_of_dvd hpos hkt
    exact Nat.div_pos hle (by omega)
  have hUj : ∀ j : ℕ,
      (Tk.filter (fun t => j ≤ (n - d * t)/k - 1))
        = (Jset n d a (min b ((n - k*(j+1))/d))).filter (fun t => k ∣ n - d * t) := by
    intro j
    ext t
    simp only [Tk, Finset.mem_filter, Jset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩, hkt⟩, hj⟩
      have hdtle : d * t ≤ n := by omega
      have hpos : 0 < n - d * t := by omega
      have hm1 : 1 ≤ (n - d * t) / k := by
        exact Nat.div_pos (Nat.le_of_dvd hpos hkt) (by omega)
      have hj' : j + 1 ≤ (n - d * t) / k := by omega
      have hmul : (j + 1) * k ≤ n - d * t := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hj'
      have hmul' : k * (j + 1) ≤ n - d * t := by rw [mul_comm]; exact hmul
      have hle1 : t ≤ (n - k * (j + 1)) / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        have : t * d = d * t := Nat.mul_comm t d
        omega
      refine ⟨⟨⟨ht1, htn⟩, hta, ?_, htlo, hthi⟩, hkt⟩
      exact le_min htb hle1
    · rintro ⟨⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩, hkt⟩
      have htb' : t ≤ min b ((n - k * (j + 1)) / d) := htb
      have h1 : t ≤ b := le_trans htb' (min_le_left _ _)
      have h2 : t ≤ (n - k * (j + 1)) / d := le_trans htb' (min_le_right _ _)
      have hdtle : d * t ≤ n := by omega
      have hpos : 0 < n - d * t := by omega
      have hm1 : 1 ≤ (n - d * t) / k :=
        Nat.div_pos (Nat.le_of_dvd hpos hkt) (by omega)
      have hmul : t * d ≤ n - k * (j + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2
      have hmul' : k * (j + 1) ≤ n - d * t := by
        have : t * d = d * t := Nat.mul_comm t d
        omega
      have hj' : j + 1 ≤ (n - d * t) / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by
        rw [mul_comm]; exact hmul')
      refine ⟨⟨⟨⟨ht1, htn⟩, hta, h1, htlo, hthi⟩, hkt⟩, ?_⟩
      omega
  -- layer expansion
  have hlayer : ∀ t ∈ Tk,
      liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ j ∈ Finset.Icc 1 (n - 1),
            if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0 := by
    intro t ht
    have hm1 := hmt t ht
    obtain ⟨htJ, hkt⟩ := Finset.mem_filter.mp ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at htJ
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := htJ
    have hdtle : d * t ≤ n := by omega
    have hdivle : (n - d * t)/k ≤ n := by
      have h1 : (n - d * t)/k ≤ n - d * t := Nat.div_le_self _ _
      omega
    rw [log_sub_telescope ((n - d * t)/k) hm1, Finset.mul_sum]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  -- swap sums
  have hswap :
      ∑ t ∈ Tk, liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t) := by
    calc ∑ t ∈ Tk, liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)
        = ∑ t ∈ Tk, ∑ j ∈ Finset.Icc 1 (n - 1),
            (if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0) :=
          Finset.sum_congr rfl hlayer
      _ = ∑ j ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Tk,
            (if j ≤ (n - d * t)/k - 1 then liR t * (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (n - 1),
            (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hR : (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
              (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)
              = ∑ t ∈ Tk, if j ≤ (n - d * t)/k - 1 then
                  (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * liR t else 0 := by
            rw [Finset.mul_sum, Finset.sum_filter]
          rw [hR]
          refine Finset.sum_congr rfl fun t ht => ?_
          by_cases hc : j ≤ (n - d * t)/k - 1
          · simp [hc]; ring
          · simp [hc]
  rw [hswap]
  have hbound : ∀ j ∈ Finset.Icc 1 (n - 1),
      |(Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
        (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)|
        ≤ (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * (2 * E0v) := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (dlog_nonneg j (Finset.mem_Icc.mp hj).1)]
    have h1 : |∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t| ≤ 2 * E0v := by
      rw [hUj j]
      exact Jset_ap_bound hAP hC hK hx0 hQmax hn hd hcop hk1 hkQ hXmax
    exact mul_le_mul_of_nonneg_left h1 (dlog_nonneg j (Finset.mem_Icc.mp hj).1)
  calc |∑ j ∈ Finset.Icc 1 (n - 1),
          (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) *
            (∑ t ∈ Tk.filter (fun t => j ≤ (n - d * t)/k - 1), liR t)|
      ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
          (Real.log ((j+1:ℕ):ℝ) - Real.log ((j:ℕ):ℝ)) * (2 * E0v) :=
        Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum hbound)
    _ = 2 * E0v * Real.log (n : ℝ) := by
        rw [← Finset.sum_mul, ← log_sub_telescope n hn]
        ring


lemma SumA_eq (n d a b c : ℕ) (hc : 1 ≤ c) :
    (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
      = ∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) := by
  calc (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
      = ∑ t ∈ Jset n d a b, ∑ k ∈ Finset.Icc 1 c,
          (if k ∣ n - d * t then muR k * (liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases h1 : k ∣ n - d * t <;> simp [h1]
        ring
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b,
          (if k ∣ n - d * t then muR k * (liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum, Finset.sum_filter]

lemma SumB_eq (n d a b c : ℕ) :
    (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0))
      = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t) := by
  calc (∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0))
      = ∑ t ∈ Jset n d a b, ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases h1 : k * e ∣ n - d * t <;> simp [h1]
        ring
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b, ∑ e ∈ Finset.Icc 1 c,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c, ∑ t ∈ Jset n d a b,
          (if k * e ∣ n - d * t then (muR k * vmR e) * liR t else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mul_sum, Finset.sum_filter]


lemma main_bound_step {C K x0 Xmax Qmax : ℝ} (hAP : APHyp C K x0) (hC : 0 < C)
    (hK : 0 < K) (hx0 : Real.exp 2 ≤ x0) (hQmax : (1 : ℝ) ≤ Qmax)
    {n d c a b : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hcop : Nat.Coprime d n)
    (hc : 1 ≤ c) (hcQ : (c:ℝ)^2 ≤ Qmax)
    (hXmax : 3 * (n:ℝ) / (4 * (d:ℝ)) ≤ Xmax) :
    |∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)|
      ≤ 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          + max x0 (Qmax + 1))
        * ((c:ℝ) * Real.log (n:ℝ) + (c:ℝ)^2 * Real.log (c:ℝ)) := by
  set E0v : ℝ := K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
    + max x0 (Qmax + 1) with hE0v
  -- split
  have hsplit : ∀ t ∈ Jset n d a b, 1 ≤ n - d * t := by
    intro t ht
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨ht1, htn⟩, hta, htb, htlo, hthi⟩ := ht
    omega
  have hS : ∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)
      = (∑ t ∈ Jset n d a b, liR t *
            (∑ k ∈ Finset.Icc 1 c,
              if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
        - (∑ t ∈ Jset n d a b, liR t *
            (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
              if k * e ∣ n - d * t then muR k * vmR e else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Sfun_expand c (n - d * t) (hsplit t ht)]
    ring
  have hA : |∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c,
          if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0)|
      ≤ 2 * E0v * (c:ℝ) * Real.log (n:ℝ) := by
    rw [SumA_eq n d a b c hc]
    have hcard : (Finset.Icc 1 c).card = c := by rw [Nat.card_Icc]; omega
    calc |∑ k ∈ Finset.Icc 1 c, muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 c, |muR k *
          (∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
            liR t * Real.log (((n - d * t)/k : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 c, (2 * E0v * Real.log (n:ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
          have hkr : (k:ℝ) ≤ Qmax := by
            have h1 : (k:ℝ) ≤ (c:ℝ) := by exact_mod_cast hkc
            have h2 : (1:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
            have h3 : (c:ℝ) ≤ (c:ℝ)^2 := by nlinarith
            exact le_trans h1 (le_trans h3 hcQ)
          have hB := Bk_bound hAP hC hK hx0 hQmax (a := a) (b := b) hn hd hcop hXmax hk1 hkr
          have hmu := abs_muR_le_one k
          calc |muR k| * |∑ t ∈ (Jset n d a b).filter (fun t => k ∣ n - d * t),
                  liR t * Real.log (((n - d * t)/k : ℕ) : ℝ)|
              ≤ 1 * (2 * E0v * Real.log (n:ℝ)) :=
                mul_le_mul hmu hB (abs_nonneg _) (by norm_num)
            _ = 2 * E0v * Real.log (n:ℝ) := by ring
      _ = (c:ℝ) * (2 * E0v * Real.log (n:ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 2 * E0v * (c:ℝ) * Real.log (n:ℝ) := by ring
  have hB : |∑ t ∈ Jset n d a b, liR t *
        (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          if k * e ∣ n - d * t then muR k * vmR e else 0)|
      ≤ 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := by
    rw [SumB_eq n d a b c]
    have hcard : (Finset.Icc 1 c).card = c := by rw [Nat.card_Icc]; omega
    have hlam : (∑ e ∈ Finset.Icc 1 c, vmR e) ≤ (c:ℝ) * Real.log (c:ℝ) := by
      have h1 : ∀ e ∈ Finset.Icc 1 c, vmR e ≤ Real.log (c:ℝ) := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
        have hlog := ArithmeticFunction.vonMangoldt_le_log (n := e)
        have hle : Real.log (e:ℝ) ≤ Real.log (c:ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < e by omega)) (by exact_mod_cast he2)
        exact le_trans hlog hle
      calc ∑ e ∈ Finset.Icc 1 c, vmR e ≤ ∑ _e ∈ Finset.Icc 1 c, Real.log (c:ℝ) :=
            Finset.sum_le_sum h1
        _ = (c:ℝ) * Real.log (c:ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hInner : ∀ k ∈ Finset.Icc 1 c, ∀ e ∈ Finset.Icc 1 c,
        |(muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)|
          ≤ vmR e * (2 * E0v) := by
      intro k hk e he
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hec : e ≤ c := (Finset.mem_Icc.mp he).2
      have hvmn : 0 ≤ vmR e := ArithmeticFunction.vonMangoldt_nonneg
      have hke1 : 1 ≤ k * e := Nat.mul_pos (by omega) (by omega) |> Nat.succ_le_of_lt
      have hkeQ : ((k * e : ℕ) : ℝ) ≤ Qmax := by
        have h1 : k * e ≤ c * c := Nat.mul_le_mul hkc hec
        have h2 : ((k * e : ℕ) : ℝ) ≤ ((c:ℝ))^2 := by
          have h3 := (Nat.cast_le (α := ℝ)).mpr h1
          push_cast at h3 ⊢
          simpa [sq] using h3
        exact le_trans h2 hcQ
      have hB := Jset_ap_bound hAP hC hK hx0 hQmax hn hd hcop hke1 hkeQ hXmax (a := a) (b := b)
      have hmu := abs_muR_le_one k
      have h1 : |muR k| * |vmR e| ≤ 1 * vmR e := by
        rw [abs_of_nonneg hvmn]
        exact mul_le_mul_of_nonneg_right hmu hvmn
      rw [abs_mul, abs_mul]
      calc |muR k| * |vmR e| *
            |∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t|
          ≤ (1 * vmR e) * (2 * E0v) :=
            mul_le_mul h1 hB (abs_nonneg _) (by nlinarith [hvmn])
        _ = vmR e * (2 * E0v) := by ring
    calc |∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (muR k * vmR e) *
            (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)|
        ≤ ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            |(muR k * vmR e) *
              (∑ t ∈ (Jset n d a b).filter (fun t => k * e ∣ n - d * t), liR t)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun k hk => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c, vmR e * (2 * E0v) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun e he => hInner k hk e he
      _ = (c:ℝ) * (2 * E0v) * (∑ e ∈ Finset.Icc 1 c, vmR e) := by
          rw [Finset.sum_comm]
          have h2 : ∀ e ∈ Finset.Icc 1 c,
              (∑ k ∈ Finset.Icc 1 c, vmR e * (2 * E0v)) = (c:ℝ) * (vmR e * (2 * E0v)) := by
            intro e he
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h2]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ (c:ℝ) * (2 * E0v) * ((c:ℝ) * Real.log (c:ℝ)) := by
          refine mul_le_mul_of_nonneg_left hlam ?_
          have h1 : (0:ℝ) ≤ (c:ℝ) := by positivity
          have h2 : 0 ≤ (2 * E0v) := by
            have h3 : 0 ≤ K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)) := by
              have h4 : 0 ≤ Real.sqrt Xmax := Real.sqrt_nonneg _
              have h5 : 0 < Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) := Real.exp_pos _
              positivity
            have hx0nn : 0 ≤ x0 := le_trans (by positivity) hx0
            have h6 : 0 ≤ max x0 (Qmax + 1) := le_trans hx0nn (le_max_left _ _)
            linarith
          positivity
      _ = 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := by ring
  rw [hS]
  calc |(∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c,
            if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0))
        - (∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ n - d * t then muR k * vmR e else 0))|
      ≤ |∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c,
            if k ∣ n - d * t then muR k * Real.log (((n - d * t)/k : ℕ) : ℝ) else 0)|
        + |∑ t ∈ Jset n d a b, liR t *
          (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e ∣ n - d * t then muR k * vmR e else 0)| := abs_sub _ _
    _ ≤ 2 * E0v * (c:ℝ) * Real.log (n:ℝ) + 2 * E0v * (c:ℝ)^2 * Real.log (c:ℝ) := add_le_add hA hB
    _ = 2 * E0v * ((c:ℝ) * Real.log (n:ℝ) + (c:ℝ)^2 * Real.log (c:ℝ)) := by ring


lemma eventually_log_pow_le_rpow (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ A ≤ x ^ c := by
  rcases Nat.eq_zero_or_pos A with hA | hApos
  · subst hA
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
    simp only [pow_zero]
    exact Real.one_le_rpow hx (le_of_lt hc)
  · set r : ℝ := c / (A:ℝ) with hr
    have hAposR : (0:ℝ) < (A:ℝ) := by exact_mod_cast hApos
    have hrpos : 0 < r := div_pos hc hAposR
    have hlittle := isLittleO_log_rpow_atTop hrpos
    have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ ‖x ^ r‖ := hlittle.eventuallyLE
    filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, abs_of_nonneg hlogx] at hx
    have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg hxr] at hx
    calc (Real.log x) ^ A ≤ (x ^ r) ^ A := pow_le_pow_left₀ hlogx hx A
      _ = x ^ (r * (A:ℝ)) := by
          rw [← Real.rpow_natCast (x ^ r) A, ← Real.rpow_mul (by linarith)]
      _ = x ^ c := by
          congr 1
          simp only [hr]
          field_simp

lemma eventually_exp_sqrt_log_le_rpow {C : ℝ} (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp (C * Real.sqrt (Real.log x)) ≤ x ^ c := by
  have hCp : 0 < C / c := div_pos hC hc
  set t0 : ℝ := (C / c) ^ 2 with ht0
  have ht0pos : (0:ℝ) < t0 := by rw [ht0]; positivity
  filter_upwards [Filter.eventually_ge_atTop (Real.exp t0)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : t0 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos t0) hx
    rwa [Real.log_exp] at h1
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le ht0pos hlog
  have hsq : C / c ≤ Real.sqrt (Real.log x) := by
    have h2 : Real.sqrt t0 ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog
    have h3 : Real.sqrt t0 = C / c := by
      rw [ht0, Real.sqrt_sq (by positivity)]
    rwa [h3] at h2
  have hmul : C ≤ c * Real.sqrt (Real.log x) := by
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hc)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
  have hsq2 : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt (le_of_lt hlogpos)
  have hstep : C * Real.sqrt (Real.log x) ≤ c * Real.log x := by
    calc C * Real.sqrt (Real.log x) ≤ (c * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x) := by
          exact mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
      _ = c * Real.log x := by rw [mul_assoc, hsq2]
  calc Real.exp (C * Real.sqrt (Real.log x)) ≤ Real.exp (c * Real.log x) := Real.exp_le_exp.mpr hstep
    _ = x ^ c := by
        rw [Real.rpow_def_of_pos hxpos, mul_comm]


theorem mv05_of_AP {C K x0 : ℝ} (hAP : APHyp C K x0) (hC : 0 < C) (hK : 0 < K)
    (hx0 : Real.exp 2 ≤ x0) :
    (∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ d : ℕ, 1 ≤ d → d^5 ≤ 8^5*n^3 → Nat.Coprime d n →
      ∀ c : ℕ, 1 ≤ c → d*c^5 ≤ n → ∀ a b : ℕ,
      |∑ t ∈ Jset n d a b, liR t * Sfun c (n-d*t)| <
        ε * ((n:ℝ)/d) / (Real.log n)^A) := by
  intro A ε hε
  -- eventually conditions
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, K ≤ (n:ℝ)^(1/100:ℝ) / 8^(1/40:ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/100:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (K * 8^(1/40:ℝ)))] with n hn
    rw [le_div_iff₀ (by positivity)]
    exact hn
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      (2/5:ℝ) * Real.log (n:ℝ) - Real.log 8 ≥ (40*C/Real.log 2)^2 := by
    have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hthr : ∀ᶠ n : ℕ in Filter.atTop,
        (5/2:ℝ) * ((40*C/Real.log 2)^2 + Real.log 8) ≤ Real.log (n:ℝ) :=
      hlog.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hthr] with n hn
    nlinarith [hn]
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, x0 ≤ (n:ℝ)^(11/50:ℝ) / 8^(11/20:ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(11/50:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/50)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (x0 * 8^(11/20:ℝ)))] with n hn
    rw [le_div_iff₀ (by positivity)]
    exact hn
  have h4 : ∀ᶠ n : ℕ in Filter.atTop,
      16 * 8^(1/20:ℝ) * (Real.log (n:ℝ))^(A+1) < ε * (n:ℝ)^(1/50:ℝ) := by
    have hlogp : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n:ℝ))^(A+1) ≤ (n:ℝ)^(1/100:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        (eventually_log_pow_le_rpow (A+1) (by norm_num : (0:ℝ) < 1/100))
    have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/100:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
    have hbig : ∀ᶠ n : ℕ in Filter.atTop,
        16 * 8^(1/20:ℝ) / ε < (n:ℝ)^(1/100:ℝ) :=
      ht.eventually (Filter.eventually_gt_atTop _)
    filter_upwards [hlogp, hbig, Filter.eventually_ge_atTop (1:ℕ)] with n hn hb hn1
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnn : (0:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := Real.rpow_nonneg (le_of_lt hn0) _
    have hcpos : (0:ℝ) < 16 * 8^(1/20:ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hn hcpos.le
    have hmul2 : 16 * 8^(1/20:ℝ) * (n:ℝ)^(1/100:ℝ) < ε * (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) := by
      have h1' : 16 * 8^(1/20:ℝ) < ε * (n:ℝ)^(1/100:ℝ) := by
        have hm := mul_lt_mul_of_pos_left hb hε
        have heq : ε * (16 * 8^(1/20:ℝ) / ε) = 16 * 8^(1/20:ℝ) := by
          field_simp
        rwa [heq] at hm
      exact mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hn0 _)
    have hcomb : (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) = (n:ℝ)^(1/50:ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hR : ε * (n:ℝ)^(1/100:ℝ) * (n:ℝ)^(1/100:ℝ) = ε * (n:ℝ)^(1/50:ℝ) := by
      rw [mul_assoc, hcomb]
    rw [hR] at hmul2
    exact lt_of_le_of_lt hmul hmul2
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      (K ≤ (n:ℝ)^(1/100:ℝ) / 8^(1/40:ℝ)) ∧
      ((2/5:ℝ) * Real.log (n:ℝ) - Real.log 8 ≥ (40*C/Real.log 2)^2) ∧
      (x0 ≤ (n:ℝ)^(11/50:ℝ) / 8^(11/20:ℝ)) ∧
      (16 * 8^(1/20:ℝ) * (Real.log (n:ℝ))^(A+1) < ε * (n:ℝ)^(1/50:ℝ)) := by
    filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
    exact ⟨h1n, h2n, h3n, h4n⟩
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N0, hN0⟩ := hEv
  refine ⟨max 1025 N0, le_max_left _ _, fun n hn => ?_⟩
  have hn1025 : 1025 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hKb, hlogb, hx0b, hfin⟩ := hN0 n hnN0
  intro d hd hd5 hcop c hc hdc5 a b
  set T : ℝ := (n:ℝ) with hT
  set N : ℝ := T / (d:ℝ) with hN
  have hTge : (1025:ℝ) ≤ T := by rw [hT]; exact_mod_cast hn1025
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  -- d ≤ 8 T^{3/5}
  have hd_le : (d:ℝ) ≤ 8 * T^(3/5:ℝ) := by
    have hd5R : (d:ℝ)^(5:ℝ) ≤ (8:ℝ)^(5:ℝ) * T^(3:ℝ) := by
      have h : (d:ℝ)^5 ≤ (8:ℝ)^5 * (n:ℝ)^3 := by exact_mod_cast hd5
      rw [← Real.rpow_natCast (d:ℝ) 5, ← Real.rpow_natCast (8:ℝ) 5,
          ← Real.rpow_natCast (n:ℝ) 3] at h
      rwa [← hT] at h
    have h1 := Real.rpow_le_rpow (by positivity) hd5R (by norm_num : (0:ℝ) ≤ 1/5)
    have hl : ((d:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = (d:ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hdpos)]
      norm_num
    have hr : ((8:ℝ)^(5:ℝ) * T^(3:ℝ)) ^ (1/5:ℝ) = 8 * T^(3/5:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have ha : ((8:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = 8 := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
        norm_num
      have hb : (T^(3:ℝ)) ^ (1/5:ℝ) = T^(3/5:ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      rw [ha, hb]
    rwa [hl, hr] at h1
  -- N bounds
  have hNge : T^(2/5:ℝ) / 8 ≤ N := by
    have h1 : T / (8 * T^(3/5:ℝ)) ≤ T / (d:ℝ) := by
      refine div_le_div_of_nonneg_left (le_of_lt hTpos) (by positivity) hd_le
    have h2 : T / (8 * T^(3/5:ℝ)) = T^(2/5:ℝ) / 8 := by
      have h3 : T / T^(3/5:ℝ) = T^(2/5:ℝ) := by
        have hs := Real.rpow_sub (x := T) hTpos (1:ℝ) (3/5:ℝ)
        rw [show (1:ℝ) - 3/5 = 2/5 by norm_num, Real.rpow_one] at hs
        exact hs.symm
      rw [← h3]
      have hXne : T^(3/5:ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hTpos _)
      field_simp
    rw [h2] at h1
    exact h1
  have hNle : N ≤ T := by
    rw [hN]
    have h1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    exact div_le_self (le_of_lt hTpos) h1
  have hN2 : (2:ℝ) ≤ N := by
    -- T^{2/5} ≥ 16
    have hT15 : (4:ℝ) ≤ T^(1/5:ℝ) := by
      have h1 : ((4:ℝ)^(5:ℝ)) ≤ T := by
        have h1024 : (1024:ℝ) ≤ T := by
          rw [hT]
          have hh : (1024:ℕ) ≤ n := by omega
          exact_mod_cast hh
        norm_num
        exact h1024
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0:ℝ) ≤ 1/5)
      have h3 : ((4:ℝ)^(5:ℝ)) ^ (1/5:ℝ) = 4 := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      rwa [h3] at h2
    have hT25 : (16:ℝ) ≤ T^(2/5:ℝ) := by
      have h1 : (4:ℝ)^2 ≤ (T^(1/5:ℝ))^2 := pow_le_pow_left₀ (by norm_num) hT15 2
      have h2 : (T^(1/5:ℝ))^2 = T^(2/5:ℝ) := by
        rw [← Real.rpow_natCast (T^(1/5:ℝ)) 2, ← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      norm_num at h1
      linarith [h1, h2]
    linarith [hNge]
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN2
  have hNpos : 0 < N := by linarith
  -- K ≤ N^{1/40}
  have hK40 : K ≤ N^(1/40:ℝ) := by
    have h1 : (T^(2/5:ℝ) / 8) ^ (1/40:ℝ) ≤ N^(1/40:ℝ) :=
      Real.rpow_le_rpow (by positivity) hNge (by norm_num)
    have h2 : (T^(2/5:ℝ) / 8) ^ (1/40:ℝ) = T^(1/100:ℝ) / 8^(1/40:ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      congr 1
      rw [← Real.rpow_mul (le_of_lt hTpos)]
      norm_num
    linarith [hKb, h1, h2]
  -- exp bound
  have hexp : Real.exp (C * Real.sqrt (Real.log N) / Real.log 2) ≤ N^(1/40:ℝ) := by
    have hlogN_ge : (40*C/Real.log 2)^2 ≤ Real.log N := by
      have h1 : T^(2/5:ℝ) / 8 ≤ N := hNge
      have h2 : Real.log (T^(2/5:ℝ) / 8) ≤ Real.log N :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (T^(2/5:ℝ) / 8) = (2/5:ℝ) * Real.log T - Real.log 8 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hTpos]
      linarith [hlogb, h2, h3]
    have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN_ge
    have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt : 40 * C / Real.log 2 ≤ Real.sqrt (Real.log N) := by
      have h := Real.sqrt_le_sqrt hlogN_ge
      rwa [Real.sqrt_sq (by positivity)] at h
    have hstep : C * Real.sqrt (Real.log N) / Real.log 2 ≤ (1/40:ℝ) * Real.log N := by
      have hmul : (40*C/Real.log 2) * Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log N) * Real.sqrt (Real.log N) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (le_of_lt hlogN_pos)] at hmul
      have h2 : 40 * (C * Real.sqrt (Real.log N) / Real.log 2) ≤ Real.log N := by
        have e : 40 * (C * Real.sqrt (Real.log N) / Real.log 2)
            = (40*C/Real.log 2) * Real.sqrt (Real.log N) := by field_simp
        rw [e]; exact hmul
      linarith
    calc Real.exp (C * Real.sqrt (Real.log N) / Real.log 2)
        ≤ Real.exp ((1/40:ℝ) * Real.log N) := Real.exp_le_exp.mpr hstep
      _ = N^(1/40:ℝ) := by
          rw [Real.rpow_def_of_pos hNpos]
          ring_nf
  -- E0 bound
  set Xmax : ℝ := 3 * N / 4 with hXmaxdef
  set Qmax : ℝ := N^(2/5:ℝ) with hQmaxdef
  have hQmax1 : (1:ℝ) ≤ Qmax := by
    rw [hQmaxdef]
    exact Real.one_le_rpow hN1 (by norm_num : (0:ℝ) ≤ 2/5)
  have hXeq : 3 * (n:ℝ) / (4 * (d:ℝ)) = Xmax := by
    rw [hXmaxdef, hN]; push_cast; field_simp; ring
  have hE0 : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
      + max x0 (Qmax + 1) ≤ 4 * N^(11/20:ℝ) := by
    have hXle : Xmax ≤ N := by
      rw [hXmaxdef]; linarith [hNpos]
    have hXpos : 0 < Xmax := by rw [hXmaxdef]; linarith
    have hsqrtX : Real.sqrt Xmax ≤ Real.sqrt N := Real.sqrt_le_sqrt hXle
    have hlogXle : Real.log Xmax ≤ Real.log N := Real.log_le_log hXpos hXle
    have hlogXpos : 0 < Real.log Xmax := by
      have : (1:ℝ) < Xmax := by rw [hXmaxdef]; linarith
      exact Real.log_pos this
    have hexpX : Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2) ≤ N^(1/40:ℝ) := by
      have h1 : C * Real.sqrt (Real.log Xmax) / Real.log 2 ≤ C * Real.sqrt (Real.log N) / Real.log 2 := by
        have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have h2 : C * Real.sqrt (Real.log Xmax) ≤ C * Real.sqrt (Real.log N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogXle) (le_of_lt hC)
        exact div_le_div_of_nonneg_right h2 (le_of_lt hlog2pos)
      exact le_trans (Real.exp_le_exp.mpr h1) hexp
    have hKterm : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
        ≤ N^(11/20:ℝ) := by
      have h1 : Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2)
          ≤ Real.sqrt N * N^(1/40:ℝ) :=
        mul_le_mul hsqrtX hexpX (Real.exp_pos _).le (Real.sqrt_nonneg _)
      have h2 : K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
          ≤ N^(1/40:ℝ) * (Real.sqrt N * N^(1/40:ℝ)) :=
        mul_le_mul hK40 h1 (by positivity) (by positivity)
      have h3 : N^(1/40:ℝ) * (Real.sqrt N * N^(1/40:ℝ)) = N^(11/20:ℝ) := by
        have hsq : Real.sqrt N = N^(1/2:ℝ) := Real.sqrt_eq_rpow N
        rw [hsq]
        have e : N^(1/40:ℝ) * (N^(1/2:ℝ) * N^(1/40:ℝ))
            = N^(1/40:ℝ) * N^(1/40:ℝ) * N^(1/2:ℝ) := by ring
        rw [e, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
      linarith [h2, h3]
    have hx0bN : x0 ≤ N^(11/20:ℝ) := by
      have h1 : (T^(2/5:ℝ) / 8) ^ (11/20:ℝ) ≤ N^(11/20:ℝ) :=
        Real.rpow_le_rpow (by positivity) hNge (by norm_num)
      have h2 : (T^(2/5:ℝ) / 8) ^ (11/20:ℝ) = T^(11/50:ℝ) / 8^(11/20:ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        congr 1
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      linarith [hx0b, h1, h2]
    have hQle : Qmax ≤ N^(11/20:ℝ) := by
      rw [hQmaxdef]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h1le : (1:ℝ) ≤ N^(11/20:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hmaxle : max x0 (Qmax + 1) ≤ 3 * N^(11/20:ℝ) := by
      apply max_le
      · linarith [hx0bN, h1le]
      · linarith [hQle, h1le]
    linarith [hKterm, hmaxle]
  -- c bound
  have hc_le : (c:ℝ) ≤ N^(1/5:ℝ) := by
    have h1 : (c:ℝ)^5 ≤ N := by
      have h2 : (d:ℝ) * (c:ℝ)^5 ≤ T := by
        have h : ((d * c^5 : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hdc5
        push_cast at h
        rwa [← hT] at h
      rw [hN]
      exact (le_div_iff₀ hdpos).mpr (by linarith [h2])
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 1/5)
    have h4 : ((c:ℝ)^5) ^ (1/5:ℝ) = (c:ℝ) := by
      rw [← Real.rpow_natCast (c:ℝ) 5, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ (c:ℝ))]
      norm_num
    rwa [h4] at h3
  have hc2_le : (c:ℝ)^2 ≤ Qmax := by
    rw [hQmaxdef]
    have h1 : (c:ℝ)^2 ≤ (N^(1/5:ℝ))^2 := pow_le_pow_left₀ (by positivity) hc_le 2
    have h2 : (N^(1/5:ℝ))^2 = N^(2/5:ℝ) := by
      rw [← Real.rpow_natCast (N^(1/5:ℝ)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
      norm_num
    linarith [h1, h2]
  have hc_le2 : (c:ℝ) ≤ N^(2/5:ℝ) := by
    have h1 : N^(1/5:ℝ) ≤ N^(2/5:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num
    exact le_trans hc_le h1
  -- main bound
  have hmain := main_bound_step hAP hC hK hx0 hQmax1 (n := n) (d := d) (c := c) (a := a) (b := b)
    (by omega) hd hcop hc hc2_le (by rw [hXeq])
  have hE0' : 2 * (K * (Real.sqrt Xmax * Real.exp (C * Real.sqrt (Real.log Xmax) / Real.log 2))
      + max x0 (Qmax + 1))
      ≤ 2 * (4 * N^(11/20:ℝ)) := mul_le_mul_of_nonneg_left hE0 (by norm_num)
  -- Log bound
  have hlogc_le : Real.log (c:ℝ) ≤ Real.log T := by
    have hcn : (c:ℝ) ≤ T := by
      have h1 : (c:ℝ) ≤ N := le_trans hc_le (by
        have h2 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/5:ℝ) ≤ 1)
        rwa [Real.rpow_one] at h2)
      exact le_trans h1 hNle
    exact Real.log_le_log (by exact_mod_cast (show 0 < c by omega)) hcn
  -- assemble
  have hsum_le : |∑ t ∈ Jset n d a b, liR t * Sfun c (n - d * t)|
      ≤ 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ)) :=
    le_trans hmain (mul_le_mul_of_nonneg_right hE0' (by
      have : 0 ≤ (c:ℝ) * Real.log T := mul_nonneg (by positivity) (Real.log_nonneg hT1)
      have hc0 : 0 ≤ (c:ℝ)^2 := sq_nonneg _
      have : 0 ≤ Real.log (c:ℝ) := Real.log_nonneg (by exact_mod_cast hc)
      positivity))
  have hlogTpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hstep2 : 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ))
      ≤ 16 * N^(19/20:ℝ) * Real.log T := by
    have h1 : (c:ℝ) * Real.log T ≤ N^(2/5:ℝ) * Real.log T :=
      mul_le_mul_of_nonneg_right hc_le2 (Real.log_nonneg hT1)
    have h2 : (c:ℝ)^2 * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log T := by
      have h3 : (c:ℝ)^2 * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log (c:ℝ) :=
        mul_le_mul_of_nonneg_right hc2_le (Real.log_nonneg (by exact_mod_cast hc))
      have hlogc_nn : 0 ≤ Real.log (c:ℝ) := Real.log_nonneg (by exact_mod_cast hc)
      have h4 : N^(2/5:ℝ) * Real.log (c:ℝ) ≤ N^(2/5:ℝ) * Real.log T :=
        mul_le_mul_of_nonneg_left hlogc_le (by positivity)
      exact le_trans h3 h4
    have h5 : 2 * (4 * N^(11/20:ℝ)) * ((c:ℝ) * Real.log T + (c:ℝ)^2 * Real.log (c:ℝ))
        ≤ 2 * (4 * N^(11/20:ℝ)) * (N^(2/5:ℝ) * Real.log T + N^(2/5:ℝ) * Real.log T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [h1, h2]
    have h6 : 2 * (4 * N^(11/20:ℝ)) * (N^(2/5:ℝ) * Real.log T + N^(2/5:ℝ) * Real.log T)
        = 16 * (N^(11/20:ℝ) * N^(2/5:ℝ)) * Real.log T := by ring
    have h7 : N^(11/20:ℝ) * N^(2/5:ℝ) = N^(19/20:ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [h6, h7] at h5
    exact h5
  have hfinal : 16 * N^(19/20:ℝ) * Real.log T < ε * N / (Real.log T)^A := by
    have hlogpos : 0 < Real.log T := hlogTpos
    have hN20 : T^(1/50:ℝ) / 8^(1/20:ℝ) ≤ N^(1/20:ℝ) := by
      have h1 : (T^(2/5:ℝ) / 8) ^ (1/20:ℝ) ≤ N^(1/20:ℝ) :=
        Real.rpow_le_rpow (by positivity) hNge (by norm_num)
      have h2 : (T^(2/5:ℝ) / 8) ^ (1/20:ℝ) = T^(1/50:ℝ) / 8^(1/20:ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        congr 1
        rw [← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hN20 (le_of_lt hε)
    have hA' : 16 * (Real.log T)^(A+1) < ε * N^(1/20:ℝ) := by
      have h1 := hfin
      have h2 : ε * (T^(1/50:ℝ) / 8^(1/20:ℝ)) = ε * T^(1/50:ℝ) / 8^(1/20:ℝ) := by ring
      have h3 : ε * (T^(1/50:ℝ) / 8^(1/20:ℝ)) ≤ ε * N^(1/20:ℝ) := by
        simpa [mul_div_assoc] using hmul
      have h4 : 16 * 8^(1/20:ℝ) * (Real.log T)^(A+1) / 8^(1/20:ℝ)
          = 16 * (Real.log T)^(A+1) := by
        field_simp
      have h5 : 16 * 8^(1/20:ℝ) * (Real.log T)^(A+1) / 8^(1/20:ℝ)
          < ε * T^(1/50:ℝ) / 8^(1/20:ℝ) := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]
        exact h1
      linarith [h4, h5, h3]
    have hpowa : (Real.log T)^A * (Real.log T) = (Real.log T)^(A+1) := by
      rw [pow_succ]
    have : 16 * N^(19/20:ℝ) * Real.log T * (Real.log T)^A < ε * N := by
      calc 16 * N^(19/20:ℝ) * Real.log T * (Real.log T)^A
          = N^(19/20:ℝ) * (16 * ((Real.log T)^A * Real.log T)) := by ring
        _ = N^(19/20:ℝ) * (16 * (Real.log T)^(A+1)) := by rw [hpowa]
        _ < N^(19/20:ℝ) * (ε * N^(1/20:ℝ)) :=
            mul_lt_mul_of_pos_left hA' (Real.rpow_pos_of_pos hNpos _)
        _ = ε * (N^(19/20:ℝ) * N^(1/20:ℝ)) := by ring
        _ = ε * N := by
            rw [← Real.rpow_add hNpos]; norm_num
    have hposden : 0 < (Real.log T)^A := pow_pos hlogpos A
    rw [lt_div_iff₀ hposden]
    linarith [this]
  exact lt_of_le_of_lt hsum_le (lt_of_le_of_lt hstep2 hfinal)

end APBound

noncomputable def ApStmt : Prop := ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q → let bound : ℝ := min (1 + x / (q : ℝ)) (min (Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * Real.exp (C * Real.log x / Real.log (2 * (q : ℝ))))); |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.moebius n : ℝ)| ≤ K * bound ∧ |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), (ArithmeticFunction.liouville n : ℝ)| ≤ K * bound)

lemma hAP_of_apclosure (hAPstat : ApStmt)
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧ APHyp C K x0 := by
  obtain ⟨C, K, x0, hC, hK, hx0, hbd⟩ := hAPstat hGRH
  refine ⟨C, K, x0, hC, hK, hx0, ?_⟩
  intro x hx q a hq hqle hcop
  have h := (hbd x hx q a hq hqle hcop).2
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hK)
  exact le_trans (min_le_right _ _) (min_le_left _ _)


theorem moving (ap : ApStmt) (line : MvPairEight.Mid.CriticalLine) : MvPairEight.MV05 := by
  obtain ⟨C, K, x0, hC, hK, hx0, hAP⟩ := hAP_of_apclosure ap line
  have h := mv05_of_AP hAP hC hK hx0
  simpa only [MvPairEight.MV05, muR, vmR, Sfun, liR, Jset] using h
end
end MvPairEight.Basic05
