import Mathlib

open Real Chebyshev ArithmeticFunction
open scoped ArithmeticFunction

namespace ButheRow

/-- A multiplicative witness for the exact mass on the half-open integer interval. -/
def Jump (a b m : ℕ) : Prop :=
  0 < m ∧ psi b = psi a + Real.log m

theorem Jump.trans {a b c m n : ℕ} (h : Jump a b m) (k : Jump b c n) :
    Jump a c (m*n) := by
  refine ⟨Nat.mul_pos h.1 k.1, ?_⟩
  rw [k.2, h.2, Nat.cast_mul, Real.log_mul (by exact_mod_cast h.1.ne')
    (by exact_mod_cast k.1.ne'), add_assoc]

private theorem step (n : ℕ) : psi (n+1 : ℕ) = psi n + Λ (n+1) := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  exact Finset.sum_Ioc_succ_top (Nat.zero_le n) _

theorem primeJump (a p : ℕ) (e : a+1 = p) (hp : p.Prime) : Jump a p p := by
  refine ⟨hp.pos, ?_⟩
  simpa only [e, vonMangoldt_apply_prime hp] using step a

theorem primePowerJump (a p e : ℕ) (h : a+1 = p^e) (hp : p.Prime) (he : e ≠ 0) :
    Jump a (p^e) p := by
  refine ⟨hp.pos, ?_⟩
  simpa only [h, vonMangoldt_apply_pow he, vonMangoldt_apply_prime hp] using step a

private theorem prime_dvd_large_divisor {p k d : ℕ} (hp : p.Prime)
    (hd : 1 < d) (h : d ∣ p^k) : p ∣ d := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  cases j with
  | zero => simp at hd
  | succ j => simp [pow_succ]

/-- Coprime nontrivial factors exclude every prime power, even if both factors
are composite. This lets the generator provide a divisor without proving its primality. -/
private theorem silent {n d : ℕ} (hd : 1 < d) (hq : 1 < n/d) (hdiv : d ∣ n)
    (hc : Nat.Coprime d (n/d)) : Λ n = 0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  rintro h
  obtain ⟨p, k, hp, _, e⟩ := (isPrimePow_nat_iff _).mp h
  have h1 := prime_dvd_large_divisor hp hd (e ▸ hdiv : d ∣ p^k)
  have hh : n/d ∣ n := Nat.div_dvd_of_dvd hdiv
  have hh' : n/d ∣ p^k := by rwa [e]
  have h2 := prime_dvd_large_divisor hp hq hh'
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc h1 h2)

def silentRun (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ 1 < (a+1)/d ∧ d ∣ a+1 ∧ Nat.Coprime d ((a+1)/d))
      && silentRun (a+1) ds

theorem quiet (a : ℕ) (ds : List ℕ) (h : silentRun a ds = true) :
    Jump a (a+ds.length) 1 := by
  induction ds generalizing a with
  | nil => simp [Jump]
  | cons d ds ih =>
    simp only [silentRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd,hq,hdiv,hc⟩,ht⟩ := h
    have hz := silent hd hq hdiv hc
    obtain ⟨_, he⟩ := ih (a+1) ht
    refine ⟨by decide, ?_⟩
    rw [List.length_cons, show a + (ds.length+1) = (a+1)+ds.length by omega, he, step, hz]
    simp

/-- First-moment enclosures for the actual prime log mass; valid for any finite
set of positive reals in the cell. -/
theorem logMoment {ι : Type*} (s : Finset ι) (p : ι → ℝ) {a b : ℝ}
    (ha : 0 < a) (h : ∀ i ∈ s, a ≤ p i ∧ p i ≤ b) :
    (s.card : ℝ)*Real.log a + (∑ i ∈ s, (p i-a))/b ≤ ∑ i ∈ s, Real.log (p i) ∧
    ∑ i ∈ s, Real.log (p i) ≤ (s.card : ℝ)*Real.log a + (∑ i ∈ s, (p i-a))/a := by
  have single (i) (hi : i ∈ s) :
      Real.log a + (p i-a)/b ≤ Real.log (p i) ∧
      Real.log (p i) ≤ Real.log a + (p i-a)/a := by
    obtain ⟨hl, hu⟩ := h i hi
    have hp := ha.trans_le hl
    have hr := div_pos hp ha
    have hlo := Real.one_sub_inv_le_log_of_pos hr
    have hhi := Real.log_le_sub_one_of_pos hr
    rw [Real.log_div hp.ne' ha.ne', inv_div] at hlo
    rw [Real.log_div hp.ne' ha.ne'] at hhi
    have hl' : (p i-a)/b ≤ (p i-a)/p i :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hl) hp hu
    rw [sub_div (p i) a (p i), div_self hp.ne'] at hl'
    rw [sub_div (p i) a a, div_self ha.ne']
    exact ⟨by linarith, by linarith⟩
  have hlo := Finset.sum_le_sum fun i hi => (single i hi).1
  have hhi := Finset.sum_le_sum fun i hi => (single i hi).2
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    using And.intro hlo hhi

/-- Bridge for a closed real grid cell. Uses the right endpoint also when it
is a jump of the right-continuous Chebyshev function. -/
theorem gridCell {a b t l u marginLo marginHi : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hl : l ≤ psi a) (hu : psi b ≤ u)
    (hneg : 0 ≤ marginLo) (hpos : 0 ≤ marginHi)
    (hbottom : u-a ≤ marginLo*√a) (htop : b-l ≤ marginHi*√a) :
    -marginLo ≤ (t-psi t)/√t ∧ (t-psi t)/√t ≤ marginHi := by
  have hs := Real.sqrt_pos.mpr (ha.trans_le hat)
  have hmain := Real.sqrt_le_sqrt hat
  constructor
  · apply (le_div_iff₀ hs).2
    linarith [mul_le_mul_of_nonneg_left hmain hneg, psi_mono htb]
  · apply (div_le_iff₀ hs).2
    linarith [mul_le_mul_of_nonneg_left hmain hpos, psi_mono hat]

/-- Convert an exact jump product into integer bounds using only powers of two.
Sixteen powers give resolution log(2)/16 before rounding to whole units. -/
theorem jumpMass {a b m : ℕ} (h : Jump a b m) (k L U : ℕ)
    (hp : 2^k ≤ m^16 ∧ m^16 ≤ 2^(k+1))
    (hl : L*16000000000 ≤ k*693147180)
    (hu : (k+1)*693147181 ≤ U*16000000000) :
    (L : ℝ) ≤ psi b - psi a ∧ psi b - psi a ≤ U := by
  have hp1 : (2 : ℝ)^k ≤ (m : ℝ)^16 := by exact_mod_cast hp.1
  have hp2 : (m : ℝ)^16 ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hp.2
  have h1 := Real.log_le_log (by positivity : (0:ℝ)<2^k) hp1
  have hm : (0 : ℝ) < m := by exact_mod_cast h.1
  have h2 := Real.log_le_log (pow_pos hm _) hp2
  simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h1 h2
  have l : (L : ℝ)*16000000000 ≤ (k:ℝ)*693147180 := by exact_mod_cast hl
  have u : ((k:ℝ)+1)*693147181 ≤ (U:ℝ)*16000000000 := by exact_mod_cast hu
  have ll := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  have uu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : (0:ℝ) ≤ k+1)
  rw [h.2]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

/-- Uniform bounds on the centered *increment* relative to the left anchor. -/
def Drift (base a b : ℕ) (low high : ℤ) : Prop :=
  ∀ t : ℝ, a ≤ t → t ≤ b →
    low ≤ (t-base) - (psi t-psi base) ∧ (t-base) - (psi t-psi base) ≤ high

theorem driftCell {base a b L U : ℕ} {low high : ℤ}
    (hL : (L : ℝ) ≤ psi a - psi base) (hU : psi b - psi base ≤ U)
    (hl : low ≤ (a:ℤ)-base-U) (hu : (b:ℤ)-base-L ≤ high) : Drift base a b low high := by
  intro t hat htb
  have l : (low:ℝ) ≤ (a:ℝ)-base-U := by exact_mod_cast hl
  have u : (b:ℝ)-base-L ≤ high := by exact_mod_cast hu
  constructor <;> linarith [psi_mono hat, psi_mono htb]

theorem Drift.join {base a b c : ℕ} {low high : ℤ}
    (h : Drift base a b low high) (k : Drift base b c low high) : Drift base a c low high := by
  intro t hat htc
  rcases le_total t (b:ℝ) with hb | hb
  · exact h t hat hb
  · exact k t hb htc

end ButheRow
