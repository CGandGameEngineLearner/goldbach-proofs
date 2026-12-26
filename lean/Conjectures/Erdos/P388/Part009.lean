import Conjectures.Erdos.P388.Part008
import Mathlib.NumberTheory.Chebyshev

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

-- Runs.FinalBasic
section FileFinalBasic
section
namespace Consecutive.Final

open Ratio Filter Real

def FixedPair (a b : ℕ) : Prop :=
  ∀ k l : ℕ, 2 < l → l ≤ k →
    {(x, y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite

def Balanced (U V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |U n - V n| ≤ ε * U n

def FixedExclusion (b : ℕ) : Prop :=
  ∀ l : ℕ, 2 < l → ∀ x k y : ℕ → ℕ, Tendsto k atTop atTop →
    (∀ᶠ n in atTop, 0 < x n ∧ 0 < y n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (l : ℝ) - ε < log (x n) / log (k n)) →
    Balanced (fun n => k n * log (x n)) (fun n => l * log (y n)) →
    (∀ n, P (x n) (k n) / (k n).factorial ∣ b * P (y n) l) → False

noncomputable def singletonWeight (x k y l : ℕ) : ℝ :=
  ∑ p ∈ simplePrimes (P x k * P y l), log p

def HighRuns : Prop :=
  ∀ U : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ,
    l ≤ k → x+k ≤ y → singletonWeight x k y l ≤ U → log ↑(x+k) ≤ B*log k

def LowRuns : Prop :=
  ∀ U C : ℝ, 0 < C → ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ,
    l ≤ k → x+k ≤ y → log ↑(y+l) ≤ C * log k → U < singletonWeight x k y l

variable {a b x k y l : ℕ}

theorem lower_weight_gap (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hlk : l ≤ k) (hkx : k ≤ x) (hly : l ≤ y)
    (eq : a * P x k = b * P y l) :
    |k * log x - l * log y| ≤ k * (log 2 + log a + log b) := by
  have hk : 0 < k := lt_of_lt_of_le hl hlk
  have h₁ := log_add_le_max x k hk
  have h₂ := log_add_le_max y l hl
  rw [max_eq_left (log_mono_nat hkx)] at h₁
  rw [max_eq_left (log_mono_nat hly)] at h₂
  have h₃ := le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk)
  have h₄ := le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk)
  have h₅ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlk) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply abs_le.mpr
  constructor
  · linarith only [log_y_vs_log_x ha hb eq, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k),
      h₃, h₄, log_nat_nonneg b]
  · linarith only [log_y_vs_log_x hb ha eq.symm, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l),
      h₃, h₄, h₅, log_nat_nonneg a]

theorem balanced_of_ratio (ha : 0 < a) (hb : 0 < b) (x k y l : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (h : ∀ᶠ n in atTop, 0 < l n ∧ l n ≤ k n ∧ k n ≤ x n ∧ l n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) :
    Balanced (fun n => k n * log (x n)) (fun n => l n * log (y n)) := by
  intro ε hε
  filter_upwards [h, (log_k_tendsto.comp hk).eventually
    (eventually_ge_atTop ((log 2 + log a + log b)/ε))] with n hn hlog
  obtain ⟨hl, hlk, hkx, hly, heq⟩ := hn
  have hx := (div_le_iff₀ hε).mp (hlog.trans (log_mono_nat hkx))
  exact (lower_weight_gap ha hb hl hlk hkx hly heq).trans
    ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (k n))).trans_eq (by ring))

theorem fixed_right_bound (ha : 0 < a) (hb : 0 < b) (hfixed : FixedExclusion b)
    (hl : 2 < l) :
    ∃ K : ℕ, ∀ x k y : ℕ, x+k ≤ y → a * P x k = b * P y l → k ≤ K := by
  by_contra! hu
  choose x k y hxy heq hk using hu
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => (hk n).le) tendsto_id
  have hlo (ε : ℝ) (hε : 0 < ε) :=
    ht.eventually (eventually_log_x_lower ha hb hl ε hε)
  have hx : ∀ᶠ n in atTop, k n < x n := by
    filter_upwards [hlo 1 zero_lt_one] with n hn
    exact (hn _ _ (hxy n) (heq n)).1
  refine hfixed l hl x k y ht ?_ ?_ ?_ ?_
  · filter_upwards [hx] with n hn
    have := hxy n
    omega
  · intro ε hε
    filter_upwards [hlo ε hε] with n hn
    exact (hn _ _ (hxy n) (heq n)).2
  · apply balanced_of_ratio ha hb x k y (fun _ => l) ht
    filter_upwards [hx, ht.eventually (eventually_ge_atTop l)] with n hn hn'
    have := hxy n
    exact ⟨by omega, hn', hn.le, by omega, heq n⟩
  · intro n
    rw [← heq]
    exact (Nat.div_dvd_of_dvd (factorial_dvd_P _ _)).trans (dvd_mul_left _ _)

end Consecutive.Final
end
end FileFinalBasic

-- Runs.FinalGap
section FileFinalGap
section
namespace Consecutive.Final

open Ratio Filter Real Finset

variable {a b x k y l : ℕ}

theorem length_factorial_dvd (hlk : l ≤ k) (eq : a * P x k = b * P y l) :
    (k-l).factorial ∣ b * (y+l).choose l := by
  apply (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos l)).mp
  have h₁ := (Nat.factorial_mul_factorial_dvd_factorial hlk).trans (factorial_dvd_P x k)
  have h₂ : l.factorial * (k-l).factorial ∣ b * P y l :=
    eq ▸ dvd_mul_of_dvd_right h₁ a
  rwa [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm] at h₂

theorem two_pow_length_gap (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k)
    (eq : a * P x k = b * P y l) :
    2 ^ ((k-l)/2) ≤ b * (y+l) := by
  have h := length_factorial_dvd hlk eq
  have hc := Nat.choose_pos (Nat.le_add_left l y)
  have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.mul_pos hb hc).ne').mpr h 2
  rw [Nat.factorization_mul hb.ne' hc.ne', Finsupp.add_apply] at hf
  have hp := (div_le_factorization_factorial _ Nat.prime_two).trans hf
  have hb' : 2 ^ b.factorization 2 ≤ b := Nat.le_of_dvd hb
    ((Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hb' (Nat.pow_factorization_choose_le (by omega))

theorem log_length_gap (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k)
    (eq : a * P x k = b * P y l) :
    (k - (l : ℝ)) * log 2 ≤ 2 * (log b + log ↑(y+l)) + log 2 := by
  have h := log_mono_nat (two_pow_length_gap hb hl hlk eq)
  rw [log_nat_pow, Nat.cast_ofNat, log_nat_mul hb (by omega)] at h
  have h' : (k : ℝ) ≤ l + 2 * (((k-l)/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ l + 2 * ((k-l)/2) + 1 by omega)
  linarith only [h, mul_le_mul_of_nonneg_right h' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private theorem log_ratio_lower {z n N : ℕ} (hz : 0 < z) (hzn : z ≤ n) (hnN : n ≤ N) :
    (n : ℝ) - z ≤ N * (log n - log z) := by
  have hn : 0 < n := hz.trans_le hzn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have h := Real.log_le_sub_one_of_pos (div_pos hz' hn')
  rw [log_div hz'.ne' hn'.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h hn'.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hn'.ne', one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN)
    (sub_nonneg.mpr (log_mono_nat hzn))
  linarith only [h₁,h₂]

private theorem sum_Icc_doubled (l : ℕ) :
    (∑ i ∈ Icc 1 l, (i : ℝ))*2 = (l : ℝ)*(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih, Nat.cast_succ]
    ring

theorem log_P_lower_refined {z : ℕ} (hz : 0 < z) (hzy : z ≤ y) (l : ℕ) :
    (l : ℝ) * (y + (l : ℝ) - z) ≤ 2 * (y + (l : ℝ)) * (log (P y l) - l * log z) := by
  have h (i : ℕ) (hi : i ∈ Icc 1 l) :
      (y : ℝ) + i - z ≤ (y + (l : ℝ)) * (log ↑(y+i) - log z) := by
    have h₁ := log_ratio_lower (n := y+i) (N := y+l) hz (by omega)
      (Nat.add_le_add_left (mem_Icc.mp hi).2 _)
    simpa only [Nat.cast_add] using h₁
  have h₂ := sum_le_sum h
  have hc : #(Icc 1 l) = l := by simp
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, sum_const,
    hc, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h₂
  have hp : log ↑(P y l) = ∑ i ∈ Icc 1 l, log ↑(y+i) := by
    rw [P, Nat.cast_prod, log_prod]
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hp]
  linarith only [h₂, sum_Icc_doubled l, Nat.cast_nonneg (α := ℝ) l,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzy) (Nat.cast_nonneg (α := ℝ) l)]

theorem endpoint_gap (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) :
    l * (y + (l : ℝ) - (x + (k : ℝ))) ≤
    2 * (y + (l : ℝ)) * ((k - (l : ℝ)) * log ↑(x+k) + log a) := by
  have h := log_P_lower_refined (by omega : 0 < x+k) hxy l
  have h' : log (P y l) - l * log ↑(x+k) ≤ (k - (l : ℝ)) * log ↑(x+k) + log a := by
    linarith only [log_P_gap ha hb eq, log_P_le x k, log_nat_nonneg b]
  rw [← Nat.cast_add (R := ℝ) x k]
  exact h.trans (mul_le_mul_of_nonneg_left h' (by positivity))

end Consecutive.Final
end
end FileFinalGap

-- Runs.FinalChooseGap
section FileFinalChooseGap
section
namespace Consecutive.Final

open Ratio Real Finset

variable {a b x k y l p h : ℕ}

theorem choose_has_multiple (hp : p.Prime) (hk : 0 < k)
    (hd : p ^ h ∣ (x+k).choose k) :
    ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ p ^ h ∣ x+i := by
  by_cases h₀ : h = 0
  · exact ⟨1, zero_lt_one, hk, by simp [h₀]⟩
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (Nat.le_add_left k x))).mp hd
  let N := Nat.log p (x+k) + 1
  let S := (Ico 1 N).filter fun i => p^i ≤ k % p^i + x % p^i
  rw [Nat.factorization_choose' hp (show Nat.log p (x+k) < N by unfold N; omega)] at hv
  have hex : ∃ j ∈ S, h ≤ j := by
    by_contra! hnone
    have hs : S ⊆ Ico 1 h := fun i hi =>
      mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1, hnone i hi⟩
    have hcard := card_le_card hs
    rw [Nat.card_Ico] at hcard
    change h ≤ #S at hv
    omega
  obtain ⟨j,hj,hj'⟩ := hex
  have hu := (mem_filter.mp hj).2
  have ht := Nat.mod_lt x (show 0 < p^j from pow_pos hp.pos _)
  have hkm := Nat.mod_le k (p^j)
  refine ⟨p^j - x % p^j, by omega, by omega, (Nat.pow_dvd_pow p hj').trans ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le ht.le, Nat.mod_self]

theorem multiple_bounds_power (hp : p.Prime) {i : ℕ}
    (hi : 0 < i) (hik : i ≤ k) (hd : p ^ h ∣ x+i) :
    h ≤ ((x+k).choose k).factorization p + (Nat.lcmUpto k).factorization p := by
  let N := h + Nat.log p (x+k) + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (x+k) < N by unfold N; omega),
    Nat.factorization_lcmUpto k hp]
  have hs : Ico (Nat.log p k + 1) (h+1) ⊆
      (Ico 1 N).filter fun j => p^j ≤ k % p^j + x % p^j := by
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by unfold N; omega⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (by omega : Nat.log p k < j))]
    have hv := Nat.dvd_iff_mod_eq_zero.mp ((Nat.pow_dvd_pow p (by omega : j ≤ h)).trans hd)
    rw [← Nat.mod_add_mod] at hv
    by_contra! hlt
    rw [Nat.mod_eq_of_lt (by omega : x % p^j + i < p^j)] at hv
    exact hi.ne' (Nat.eq_zero_of_add_eq_zero_left hv)
  have hcard := card_le_card hs
  rw [Nat.card_Ico] at hcard
  omega

theorem choose_mul_dvd (hlk : l ≤ k) (eq : a * P x k = b * P y l) :
    (x+k).choose k ∣ b * (y+l).choose l := by
  apply (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos l)).mp
  have h₁ : l.factorial * (x+k).choose k ∣ P x k := by
    rw [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
    exact mul_dvd_mul (Nat.factorial_dvd_factorial hlk) dvd_rfl
  have h₂ : l.factorial * (x+k).choose k ∣ b * P y l :=
    eq ▸ dvd_mul_of_dvd_right h₁ a
  rwa [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm] at h₂

theorem gcd_choose_dvd_shift (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      ((y-(x+k)) + 2*k).choose (2*k) * Nat.lcmUpto (2*k) := by
  have hx := Nat.choose_pos (Nat.le_add_left k x)
  have hy := Nat.choose_pos (Nat.le_add_left l y)
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l) hx
  have hc := Nat.choose_pos (Nat.le_add_left (2*k) (y-(x+k)))
  refine (Nat.factorization_prime_le_iff_dvd hg.ne'
    (Nat.mul_pos hc (Nat.lcmUpto_pos _)).ne').mp ?_
  intro p hp
  let h := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl h)
  obtain ⟨i,hi,hik,hx'⟩ := choose_has_multiple hp (hl.trans_le hlk)
    (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,hj,hjl,hy'⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  have he : y+j - (x+i) = (y-(x+k)) + (k+j-i) := by omega
  have hdiff := Nat.dvd_sub hy' hx'
  rw [he] at hdiff
  rw [Nat.factorization_mul hc.ne' (Nat.lcmUpto_ne_zero _), Finsupp.add_apply]
  exact multiple_bounds_power hp (by omega : 0 < k+j-i) (by omega : k+j-i ≤ 2*k) hdiff

theorem choose_dvd_shift (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y)
    (eq : a * P x k = b * P y l) :
    (x+k).choose k ∣ b * (((y-(x+k)) + 2*k).choose (2*k) * Nat.lcmUpto (2*k)) := by
  refine dvd_trans ?_ (mul_dvd_mul_left b (gcd_choose_dvd_shift hl hlk hxy))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) (choose_mul_dvd hlk eq)

theorem log_P_eq_factorial (x k : ℕ) :
    log (P x k) = log k.factorial + log ((x+k).choose k) := by
  rw [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    log_nat_mul (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))]

theorem log_choose_lower (x k : ℕ) :
    k * (log x - log k) ≤ log ((x+k).choose k) := by
  have h := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ x)) (Nat.cast_nonneg k)
  linarith only [h, le_log_P x k, log_factorial_le k, log_P_eq_factorial x k]

theorem log_choose_upper (x k : ℕ) :
    log ((x+k).choose k) ≤ k * (log ↑(x+k) - log k + 1) := by
  linarith only [log_factorial_lower k, log_P_le x k, log_P_eq_factorial x k]

theorem log_lcmUpto_le (n : ℕ) :
    log (Nat.lcmUpto n) ≤ (log 4 + 4) * n := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

theorem log_separation (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y)
    (eq : a * P x k = b * P y l) :
    log x + log k ≤ 2 * log ↑(y-x) + log b + 2 * (log 4 + 5) := by
  have hk := hl.trans_le hlk
  have hd : 0 < y-x := by omega
  have hc := Nat.choose_pos (Nat.le_add_left (2*k) (y-(x+k)))
  have h := log_mono_nat (Nat.le_of_dvd
    (Nat.mul_pos hb (Nat.mul_pos hc (Nat.lcmUpto_pos _))) (choose_dvd_shift hl hlk hxy eq))
  rw [log_nat_mul hb (Nat.mul_pos hc (Nat.lcmUpto_pos _)), log_nat_mul hc (Nat.lcmUpto_pos _)] at h
  have h' := log_mono_nat (show (y-(x+k)) + 2*k ≤ 2*(y-x) by omega)
  rw [log_nat_mul (by decide : 0 < 2) hd, Nat.cast_ofNat] at h'
  have h₁ := (log_choose_upper (y-(x+k)) (2*k))
  have h₂ := log_lcmUpto_le (2*k)
  rw [log_nat_mul (by decide : 0 < 2) hk, Nat.cast_mul, Nat.cast_ofNat] at h₁
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₂
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  linarith only [h,h₁,h₂, log_choose_lower x k,
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg k),
    le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk)]

end Consecutive.Final
end
end FileFinalChooseGap

-- Runs.FinalDirection
section FileFinalDirection
section
namespace Consecutive.Final

open Ratio Real Finset

variable {a b x k y l A B p : ℕ}

def apart (m n : ℕ) : ℕ := max 1 (m - n + (n - m))

theorem apart_pos (m n : ℕ) : 0 < apart m n := by unfold apart; omega

theorem apart_dvd_of_ne {m n u : ℕ} (hne : m ≠ n)
    (hm : u ∣ m) (hn : u ∣ n) : u ∣ apart m n := by
  have h : apart m n = m - n + (n - m) := by unfold apart; omega
  rw [h]
  exact Nat.dvd_add (Nat.dvd_sub hm hn) (Nat.dvd_sub hn hm)

def exceptional (A B y l : ℕ) : Finset ℕ :=
  (Icc 1 l).filter fun j => B < A ∧ A ∣ B * (y+j)

def exceptions (A B y l : ℕ) : ℕ :=
  ∏ j ∈ exceptional A B y l, (y+j)

theorem exceptional_card (hB : 0 < B) (A y l : ℕ) :
    2 * #(exceptional A B y l) ≤ l + 1 := by
  let S := exceptional A B y l
  have hdis : Disjoint S (S.image Nat.succ) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hjS).2
    have h₃ : A ∣ B*(y+j) + B := by
      rw [← Nat.mul_succ, ← Nat.add_succ]
      exact h₁.2
    exact h₁.1.not_ge (Nat.le_of_dvd hB ((Nat.dvd_add_iff_right h₂.2).mpr h₃))
  have hs : S ∪ S.image Nat.succ ⊆ Icc 1 (l+1) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hi).1
      exact mem_Icc.mpr ⟨h₁,by omega⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hdis, card_image_of_injective _ Nat.succ_injective, Nat.card_Icc] at h
  change 2 * #S ≤ l+1
  omega

theorem exceptions_pos (A B y l : ℕ) : 0 < exceptions A B y l := by
  apply prod_pos
  intro j hj
  have := (mem_Icc.mp (mem_filter.mp hj).1).1
  omega

theorem log_exceptions_le (hB : 0 < B) (A y l : ℕ) :
    2 * log (exceptions A B y l) ≤ (l+1 : ℝ) * log ↑(y+l) := by
  have h : exceptions A B y l ≤ (y+l) ^ #(exceptional A B y l) :=
    prod_le_pow_card _ _ _ (fun _ hi => Nat.add_le_add_left ((mem_Icc.mp (mem_filter.mp hi).1).2) _)
  have hc : 2 * (#(exceptional A B y l) : ℝ) ≤ l + 1 := by
    exact_mod_cast exceptional_card hB A y l
  have h₁ := log_mono_nat h
  rw [log_nat_pow] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right hc (log_nat_nonneg (y+l))]

def offsetProduct (A B x k y l : ℕ) : ℕ :=
  ∏ t ∈ range (A*k + B*l + 1), apart (A*x+t) (B*(y+l))

theorem offsetProduct_pos (A B x k y l : ℕ) :
    0 < offsetProduct A B x k y l :=
  prod_pos fun _ _ => apart_pos _ _

theorem log_offsetProduct_le (A B x k y l : ℕ) :
    log (offsetProduct A B x k y l) ≤
      ↑(A*k+B*l+1) * (log (apart (A*x) (B*y)) + log ↑(A*k+B*l+1)) := by
  let T := A*k + B*l
  have h : offsetProduct A B x k y l ≤ (apart (A*x) (B*y) * (T+1)) ^ (T+1) := by
    unfold offsetProduct
    refine (prod_le_pow_card _ _ (apart (A*x) (B*y) * (T+1)) ?_).trans_eq ?_
    · intro t ht
      have ht' := mem_range.mp ht
      rw [Nat.mul_add B, Nat.mul_succ]
      have hT : T ≤ apart (A*x) (B*y) * T :=
        Nat.le_mul_of_pos_left _ (apart_pos _ _)
      unfold T apart at *
      omega
    · rw [card_range]
  have h₁ := log_mono_nat h
  rw [log_nat_pow, log_nat_mul (apart_pos _ _) (Nat.succ_pos _)] at h₁
  exact h₁

theorem term_dvd_exceptions_offset {d i j : ℕ} (hB : 0 < B) (hxy : x+k ≤ y)
    (hik : i ≤ k) (hj : 0 < j) (hjl : j ≤ l)
    (hx : d ∣ x+i) (hy : d ∣ y+j) (A : ℕ) :
    d ∣ exceptions A B y l * offsetProduct A B x k y l := by
  by_cases he : A*(x+i) = B*(y+j)
  · have hba : B < A := by
      by_contra! h
      have hh : A * (x+i) < B * (y+j) :=
        (Nat.mul_le_mul_right _ h).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hB)
      exact hh.ne he
    have he' : j ∈ exceptional A B y l :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjl⟩,hba,he ▸ dvd_mul_right _ _⟩
    exact dvd_mul_of_dvd_left (hy.trans (dvd_prod_of_mem (fun t => y+t) he')) _
  let t := A*i + B*(l-j)
  have ht : t ∈ range (A*k + B*l + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left A hik)
      (Nat.mul_le_mul_left B (Nat.sub_le l j))))
  have h₁ : A*x+t = A*(x+i)+B*(l-j) := by unfold t; ring
  have h₂ : B*(y+l) = B*(y+j) + B*(l-j) := by
    rw [← Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le hjl]
  have h₃ : d ∣ apart (A*x+t) (B*(y+l)) := by
    rw [h₁,h₂,show apart (A*(x+i)+B*(l-j)) (B*(y+j) + B*(l-j)) =
        apart (A*(x+i)) (B*(y+j)) by unfold apart; omega]
    exact apart_dvd_of_ne he (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  exact dvd_mul_of_dvd_right (h₃.trans
    (dvd_prod_of_mem (fun t => apart (A*x+t) (B*(y+l))) ht)) _

theorem gcd_choose_dvd_exceptions_offset (hB : 0 < B) (hk : 0 < k) (hl : 0 < l)
    (hxy : x+k ≤ y) (A : ℕ) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      exceptions A B y l * offsetProduct A B x k y l := by
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l)
    (Nat.choose_pos (Nat.le_add_left k x))
  have hp' := Nat.mul_pos (exceptions_pos A B y l) (offsetProduct_pos A B x k y l)
  refine (Nat.factorization_prime_le_iff_dvd hg.ne' hp'.ne').mp ?_
  intro p hp
  let h := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl h)
  obtain ⟨i,_,hik,hx⟩ := choose_has_multiple hp hk (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,hj,hjl,hy⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  exact (hp.pow_dvd_iff_le_factorization hp'.ne').mp
    (term_dvd_exceptions_offset hB hxy hik hj hjl hx hy A)

theorem ratio_dvd_exceptions_offset (hB : 0 < B) (hk : 0 < k) (hl : 0 < l)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    (y+l).choose l ∣ a * k.factorial *
      (exceptions A B y l * offsetProduct A B x k y l) := by
  refine dvd_trans ?_ (mul_dvd_mul_left (a*k.factorial)
    (gcd_choose_dvd_exceptions_offset hB hk hl hxy A))
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd ?_ (dvd_mul_left _ _)
  rw [mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose, ← P_eq_ascFactorial,
    eq, P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end Consecutive.Final
end
end FileFinalDirection

-- Runs.FinalDirectionLog
section FileFinalDirectionLog
section
namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l A B : ℕ}

theorem log_offsetProduct_le_uniform (hlk : l ≤ k) (hk : 0 < k) (A B x y : ℕ) :
    log (offsetProduct A B x k y l) ≤
      ↑(A+B+1) * (k : ℝ) * (log (apart (A*x) (B*y)) + (log ↑(A+B+1) + log k)) := by
  have h : A*k+B*l+1 ≤ (A+B+1)*k := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left B hlk)) hk
  have h₁ := log_mono_nat h
  rw [log_nat_mul (by omega) hk] at h₁
  have h₂ : (↑(A*k+B*l+1) : ℝ) ≤ ↑(A+B+1) * (k : ℝ) := by exact_mod_cast h
  exact (log_offsetProduct_le A B x k y l).trans (mul_le_mul h₂ (add_le_add le_rfl h₁)
    (add_nonneg (log_nat_nonneg _) (log_nat_nonneg _)) (by positivity))

theorem log_ratio_dvd (ha : 0 < a) (hB : 0 < B)
    (hlk : l ≤ k) (hl : 0 < l) (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    log ((y+l).choose l) ≤ log a + k * log k +
      (log (exceptions A B y l) + log (offsetProduct A B x k y l)) := by
  have hE := exceptions_pos A B y l
  have hO := offsetProduct_pos A B x k y l
  have hF := Nat.factorial_pos k
  have h := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hF) (Nat.mul_pos hE hO))
    (ratio_dvd_exceptions_offset hB (hl.trans_le hlk) hl hxy eq A))
  rw [log_nat_mul (Nat.mul_pos ha hF) (Nat.mul_pos hE hO),
    log_nat_mul ha hF, log_nat_mul hE hO] at h
  exact h.trans (add_le_add (add_le_add le_rfl (log_factorial_le k)) le_rfl)

private theorem quarter_weight (ha : 0 < a) (hB : 0 < B) (hlk : l ≤ k) (hl : 2 ≤ l)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    (l : ℝ) * log y ≤ 4 * log a + 8 * k * log k + 4 * k * log 2 +
      4 * log (offsetProduct A B x k y l) := by
  have hly : l ≤ y := by omega
  have h₁ := log_add_le_max y l (by omega)
  rw [max_eq_left (log_mono_nat hly)] at h₁
  have h₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h₃ : (l : ℝ)+1 ≤ 2*k := by
    exact_mod_cast (show l+1 ≤ 2*k by omega)
  have h₄ := mul_le_mul (Nat.cast_le.mpr hlk) (log_mono_nat hlk) (log_nat_nonneg _)
    (Nat.cast_nonneg k)
  linarith only [log_ratio_dvd ha hB hlk (by omega) hxy eq A, log_choose_lower y l,
    log_exceptions_le hB A y l,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (l : ℝ) + 1 by positivity),
    mul_le_mul_of_nonneg_right h₂ (log_nat_nonneg y),
    mul_le_mul_of_nonneg_right h₃ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), h₄]

theorem log_direction (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hlk : l ≤ k)
    (hl : 2 ≤ l) (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    log x ≤ 4 * log a + log b + 5 * log 2 + 8 * log k +
      4 * ↑(A+B+1) * (log (apart (A*x) (B*y)) + (log ↑(A+B+1) + log k)) := by
  have hk : 0 < k := by omega
  have h₁ := log_add_le_max y l (by omega)
  rw [max_eq_left (log_mono_nat (by omega : l ≤ y))] at h₁
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  linarith only [quarter_weight ha hB hlk hl hxy eq A, log_y_vs_log_x hb ha eq.symm,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlk) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
    le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk),
    le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk),
    log_offsetProduct_le_uniform hlk hk A B x y]

end Consecutive.Final
end
end FileFinalDirectionLog

-- Runs.FinalReduction
section FileFinalReduction
section
namespace Consecutive.Final

open Ratio Filter Real

variable {a b : ℕ}

def LongBound (a b : ℕ) : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → x+k ≤ y → a * P x k ≠ b * P y l

theorem longBound_of_runs (ha : 0 < a) (hb : 0 < b)
    (hhigh : HighRuns) (hlow : LowRuns) : LongBound a b := by
  let U := log ↑(a*b)
  obtain ⟨B,hB,hhigh'⟩ := hhigh U
  have hlow' := hlow U (2*B+2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlow'
  filter_upwards [hhigh', eventually_log_y_upper ha hb B hB,
    eventually_ge_atTop N] with l h₁ h₂ h₃
  intro x k y hlk hxy heq
  have hU : singletonWeight x k y l ≤ U := log_simplePrimes_le ha hb heq
  have hx := h₁ x k y hlk hxy hU
  have hy := h₂ x k y hlk hx heq
  exact (hN k (h₃.trans hlk) x y l hlk hxy hy).not_ge hU

theorem fixed_right_finite (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b)
    (l : ℕ) (hl : 2 < l) :
    {(x,k,y,m) : ℕ × ℕ × ℕ × ℕ | m = l ∧ l ≤ k ∧ x+k ≤ y ∧
      a * P x k = b * P y l}.Finite := by
  obtain ⟨K,hK⟩ := fixed_right_bound ha hb hfixed hl
  let f := fun k : ℕ => fun z : ℕ × ℕ => (z.1,k,z.2,l)
  let A := fun k : ℕ => {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}
  have hs : (⋃ k ∈ Set.Icc l K, f k '' A k).Finite :=
    (Set.finite_Icc l K).biUnion fun k hk => (hpair k l hl hk.1).image (f k)
  refine hs.subset ?_
  rintro ⟨x,k,y,m⟩ ⟨rfl,hlk,hxy,heq⟩
  exact Set.mem_biUnion ⟨hlk, hK x k y hxy heq⟩ ⟨(x,y),⟨hxy,heq⟩,rfl⟩

theorem general_of_bound (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b) (hlong : LongBound a b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hlong
  let A := fun l : ℕ => {(x,k,y,m) : ℕ × ℕ × ℕ × ℕ | m = l ∧ l ≤ k ∧ x+k ≤ y ∧
    a * P x k = b * P y l}
  have hf : (⋃ l ∈ Set.Ioo 2 L, A l).Finite :=
    (Set.finite_Ioo 2 L).biUnion fun l hl => fixed_right_finite ha hb hpair hfixed l hl.1
  refine ((finite_k_lt_l a b hb).union hf).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega, hxy, hkl, heq⟩
  have hlt : l < L := lt_of_not_ge fun h => hL l h x k y hkl hxy heq
  exact Or.inr (Set.mem_biUnion ⟨hl,hlt⟩ ⟨rfl,hkl,hxy,heq⟩)

theorem erdos_388_general_of_inputs (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b)
    (hhigh : HighRuns) (hlow : LowRuns) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_bound ha hb hpair hfixed (longBound_of_runs ha hb hhigh hlow)

theorem erdos_388_of_inputs (hpair : FixedPair 1 1) (hfixed : FixedExclusion 1)
    (hhigh : HighRuns) (hlow : LowRuns) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  refine (erdos_388_general_of_inputs 1 1 zero_lt_one zero_lt_one hpair hfixed hhigh hlow).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq⟩

end Consecutive.Final
end
end FileFinalReduction

-- Runs.FinalHigh
section FileFinalHigh
section
namespace Consecutive.Final

open Ratio Filter Real

def AbovePowers (x k : ℕ → ℕ) : Prop :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop, U * log (k n) < log (x n)

def Separated (x y : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c * log (x n) ≤ log (apart (A*x n) (B*y n))

def HighPair : Prop :=
  ∀ x k y l : ℕ → ℕ, Tendsto k atTop atTop → Tendsto l atTop atTop →
    (∀ᶠ n in atTop, l n ≤ k n ∧ 0 < x n ∧ x n ≤ y n) →
    AbovePowers x k →
    Balanced (fun n => k n * log (x n)) (fun n => l n * log (y n)) →
    Separated x y →
    (∀ᶠ n in atTop, k n * log (x n) ≤
      2 * log (Nat.gcd (P (x n) (k n)) (P (y n) (l n)))) → False

def PolynomialExclusion (a b : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
    x+k ≤ y → log ↑(y+l) ≤ C*log k → a*P x k ≠ b*P y l

variable {a b : ℕ}

theorem separated_of_ratio (ha : 0 < a) (hb : 0 < b) (x k y l : ℕ → ℕ)
    (ht : Tendsto k atTop atTop) (hhigh : AbovePowers x k)
    (h : ∀ᶠ n in atTop, 2 ≤ l n ∧ l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : Separated x y := by
  intro A B hB
  let R := (↑(A+B+1) : ℝ)
  let H := 4 * log a + log b + 5 * log 2 + 4 * R * log R
  have hR : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨1/(8*R), by positivity, ?_⟩
  filter_upwards [h, (log_k_tendsto.comp ht).eventually (eventually_ge_atTop H),
    hhigh (2*(9+4*R)) (by positivity)] with n hn hk hx
  obtain ⟨hl,hlk,hxy,heq⟩ := hn
  have hdir := log_direction ha hb hB hlk hl hxy heq A
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  change H ≤ log (k n) at hk
  unfold H R at *
  linarith only [hdir,hk,hx]

theorem high_contradiction (ha : 0 < a) (hb : 0 < b) (hp : HighPair)
    (x k y l : ℕ → ℕ) (ht : Tendsto k atTop atTop) (ht' : Tendsto l atTop atTop)
    (hhigh : AbovePowers x k)
    (h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : False := by
  have hkx : ∀ᶠ n in atTop, k n < x n := by
    filter_upwards [hhigh 1 one_pos] with n hn
    rw [one_mul] at hn
    exact lt_of_not_ge fun hle => hn.not_ge (log_mono_nat hle)
  refine hp x k y l ht ht' ?_ hhigh ?_ ?_ ?_
  · filter_upwards [h,hkx] with n hn hn'
    obtain ⟨hlk,hxy,_⟩ := hn
    exact ⟨hlk,by omega,by omega⟩
  · apply balanced_of_ratio ha hb x k y l ht
    filter_upwards [h,hkx,ht'.eventually (eventually_gt_atTop 0)] with n hn hn' hl
    obtain ⟨hlk,hxy,heq⟩ := hn
    exact ⟨hl,hlk,hn'.le,by omega,heq⟩
  · apply separated_of_ratio ha hb x k y l ht hhigh
    filter_upwards [h,ht'.eventually (eventually_ge_atTop 2)] with n hn hl
    exact ⟨hl,hn⟩
  · filter_upwards [h,hkx,ht.eventually (eventually_ge_atTop 1),
      (log_k_tendsto.comp ht).eventually (eventually_ge_atTop (2*log b))] with n hn hn' hk hu
    have hx := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ (x n))) (Nat.cast_nonneg (k n))
    have h₁ := le_mul_of_one_le_left (log_nat_nonneg (x n)) (Nat.one_le_cast.mpr hk)
    have h₂ := hu.trans (log_mono_nat hn'.le)
    linarith only [hx,h₁,h₂,le_log_P (x n) (k n), (log_gcd_lower ha hb hn.2.2).1]

theorem abovePowers_of_ratio (ha : 0 < a) (hb : 0 < b) (hlow : PolynomialExclusion a b)
    (x k y l : ℕ → ℕ) (ht : Tendsto k atTop atTop) (ht' : Tendsto l atTop atTop)
    (h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : AbovePowers x k := by
  intro U hU
  filter_upwards [h,ht'.eventually (eventually_gt_atTop 0), ht.eventually (eventually_ge_atTop 2),
    ht'.eventually (eventually_log_y_upper ha hb (U+2) (by positivity)),
    ht.eventually (hlow (2*(U+2)+2) (by positivity))] with n hn hl hk hu he
  obtain ⟨hlk,hxy,heq⟩ := hn
  by_contra! hx
  have hlk' : log 2 ≤ log (k n) := by
    simpa using (log_mono_nat (show 2 ≤ k n by assumption))
  have h₁ : max (log (x n)) (log (k n)) ≤ (U+1)*log (k n) := by
    apply max_le
    · linarith only [hx, log_nat_nonneg (k n)]
    · linarith only [mul_nonneg hU.le (log_nat_nonneg (k n))]
  have h₂ : log ↑(x n + k n) ≤ (U+2)*log (k n) := by
    linarith only [log_add_le_max (x n) (k n) (by omega), h₁, hlk']
  exact he _ _ _ hl hlk hxy (hu _ _ _ hlk h₂ heq) heq

theorem longBound_of_pair (ha : 0 < a) (hb : 0 < b)
    (hp : HighPair) (hlow : PolynomialExclusion a b) : LongBound a b := by
  rw [LongBound,eventually_atTop]
  by_contra! hu
  have hv (n : ℕ) : ∃ l x k y : ℕ, n ≤ l ∧ l ≤ k ∧ x+k ≤ y ∧ a * P x k = b * P y l := by
    obtain ⟨l,hn,x,k,y,hlk,hxy,heq⟩ := hu n
    exact ⟨l,x,k,y,hn,hlk,hxy,heq⟩
  choose l x k y hl hlk hxy heq using hv
  have ht' : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hlk ht'
  have h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n) :=
    Eventually.of_forall fun n => ⟨hlk n,hxy n,heq n⟩
  exact high_contradiction ha hb hp x k y l ht ht'
    (abovePowers_of_ratio ha hb hlow x k y l ht ht' h) h

end Consecutive.Final
end
end FileFinalHigh

-- Runs.FinalPair
section FileFinalPair
section
namespace Consecutive.Final

open Ratio Real Filter

def PairEstimate : Prop :=
  ∀ x k y l : ℕ → ℕ, ∀ M : ℕ → ℝ, Tendsto k atTop atTop → Tendsto l atTop atTop →
    (∀ᶠ n in atTop, 0 < x n ∧ 0 < y n) →
    (∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
      k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
      l n * log (y n) ≤ U*M n) →
    (∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n) →
    (∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      log (Nat.gcd (P (x n) (k n)) (P (y n) (l n))) < ε*M n

theorem PairEstimate.highPair (h : PairEstimate) : HighPair := by
  intro x k y l tk tl hxy hg hb hs hD
  let M := fun n => k n * log (x n)
  have hp : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n :=
    hxy.mono fun _ hn => ⟨hn.2.1,hn.2.1.trans_le hn.2.2⟩
  have hu : ∀ᶠ n in atTop, M n ≤ 2*(k n * log (x n)) ∧
      k n * log (x n) ≤ 2*M n ∧ M n ≤ 2*(l n * log (y n)) ∧
      l n * log (y n) ≤ 2*M n := by
    filter_upwards [hb (1/2) (by norm_num)] with n hn
    obtain ⟨h₁,h₂⟩ := abs_le.mp hn
    unfold M
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have he : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n := by
    intro ε hε
    filter_upwards [hxy,hg ε⁻¹ (by positivity),tk.eventually (eventually_gt_atTop 0)]
      with n hn hn' hk
    rw [max_eq_left hn.1]
    rw [inv_mul_lt_iff₀ hε] at hn'
    unfold M
    linarith only [mul_lt_mul_of_pos_left hn' (Nat.cast_pos.mpr hk : (0 : ℝ) < k n)]
  have hsep : ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n)) := by
    intro A B _ hB
    obtain ⟨c,hc,hc'⟩ := hs A B hB
    refine ⟨c,hc,?_⟩
    filter_upwards [hc',hxy] with n hn hn'
    rw [max_eq_left hn'.1]
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (k n))]
  obtain ⟨n,hu',hd⟩ :=
    ((h x k y l M tk tl hp ⟨2,by norm_num,hu⟩ he hsep (1/2) (by norm_num)).and hD).exists
  unfold M at hu'
  linarith

end Consecutive.Final
end
end FileFinalPair

-- Runs.FinalLow
section FileFinalLow
section
namespace Consecutive.Final

open Ratio Filter Real

variable {a b x k y l : ℕ}

theorem eventually_loglog (U ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, U + 2 * log (log k) < ε * log k := by
  filter_upwards [log_k_tendsto.eventually (eventually_gt_atTop (U / (ε/2))),
    log_k_tendsto.eventually (Real.isLittleO_log_id_atTop.def (by positivity : 0 < ε/4))]
    with k hk h
  rw [id_eq, norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nat_nonneg k)] at h
  linarith only [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hk,
    (le_abs_self _).trans h]

theorem eventually_sqlog_lt (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, D * (log k)^2 < ε * k := by
  filter_upwards [eventually_loglog (log D - log ε) 1 zero_lt_one,
    log_k_tendsto.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k h hk hk'
  rw [← log_lt_log_iff (by positivity) (by positivity), log_mul hD.ne' (by positivity),
    log_pow, log_mul hε.ne' (by positivity), Nat.cast_ofNat]
  linarith

theorem eventually_bounded_cost (a : ℕ) (hb : 0 < b) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k - (l : ℝ) ≤ D * (log k)^2 ∧
      2 * ((k - (l : ℝ)) * log ↑(x+k) + log a) ≤ D * (log k)^2 := by
  let A := (3 + 2*C) / log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + 2*(A*C+1), by positivity, ?_⟩
  filter_upwards [log_k_tendsto.eventually (eventually_ge_atTop 1),
    log_k_tendsto.eventually (eventually_ge_atTop (log a)),
    log_k_tendsto.eventually (eventually_ge_atTop (log b)),
    log_k_tendsto.eventually (eventually_ge_atTop (log 2))]
    with k hk hka hkb hk2
  intro x y l hl hlk hxy heq hlog
  have hd : k - (l : ℝ) ≤ A * log k := by
    apply le_of_mul_le_mul_right _ h2
    have hA' : A * log 2 = 3 + 2*C := div_mul_cancel₀ _ h2.ne'
    linarith only [log_length_gap hb hl hlk heq, hkb, hk2, hlog,
      congrArg (fun z : ℝ => z * log k) hA']
  have hlog' := (log_mono_nat (show x+k ≤ y+l by omega)).trans hlog
  have he := mul_le_mul hd hlog' (log_nat_nonneg _) (mul_nonneg hA.le (log_nat_nonneg _))
  have hsq : log k ≤ (log k)^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hsq hA.le
  have h₂ := mul_nonneg (by positivity : 0 ≤ A*C+1) (sq_nonneg (log k))
  have h₃ := mul_nonneg hA.le (sq_nonneg (log k))
  exact ⟨by linarith only [h₁,h₂,hd], by linarith only [he,hka,hsq,h₃]⟩

theorem eventually_endpoints_close (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      (1-ε)*k < l ∧ (y + (l : ℝ)) ≤ (1+ε)*(x + (k : ℝ)) := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  filter_upwards [h, eventually_sqlog_lt D ε hD hε,
    eventually_sqlog_lt D (1/2) hD (by norm_num),
    eventually_sqlog_lt D (ε/(2*(1+ε))) hD (by positivity)] with k hk h₁ h₂ h₃
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hd,he⟩ := hk x y l hl hlk hxy heq hlog
  have hhalf : (k : ℝ) ≤ 2*l := by linarith
  have h₄ : (1+ε)* (D * (log k)^2) ≤ ε*l := by
    have hh := (lt_div_iff₀ (show 0 < 2*(1+ε) by positivity)).mp
      (show D*(log k)^2 < ε * k/(2*(1+ε)) from h₃.trans_eq (by ring))
    linarith only [hh, mul_le_mul_of_nonneg_left hhalf hε.le]
  have h₅ : l * (y + (l : ℝ) - (x + (k : ℝ))) ≤ (y + (l : ℝ)) * (D * (log k)^2) := by
    linarith only [endpoint_gap ha hb (by omega : 0 < k) hxy heq,
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ y + (l : ℝ))]
  refine ⟨by linarith only [hd,h₁], ?_⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < l by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 1+ε by positivity),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ y + (l : ℝ))]

theorem eventually_low_log_x (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ (2-ε) * log k < log x := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  filter_upwards [h, eventually_endpoints_close ha hb C (1/2) hC (by norm_num),
    eventually_loglog (log (8*D) + log 2) (min ε 1) (by positivity),
    log_k_tendsto.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hk hc he hlogk hk'
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hl',hy⟩ := hc x y l hl hlk hxy heq hlog
  have h₁ : (k : ℝ)^2 ≤ 4 * l * (y + (l : ℝ) - (x + (k : ℝ))) := by
    have h₁ : (k : ℝ) ≤ 2*l := by linarith
    have h₂ : (x : ℝ) + k ≤ y := by exact_mod_cast hxy
    have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l)]
  have h₂ := (hk x y l hl hlk hxy heq hlog).2
  have h₃ : (k : ℝ)^2 ≤ (8*D)* (log k)^2 * (x + (k : ℝ)) := by
    have hx : (y + (l : ℝ)) ≤ 2 * (x + (k : ℝ)) := by
      linarith only [hy, Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) k]
    linarith only [h₁, endpoint_gap ha hb hk' hxy heq,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y + (l : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ D * (log k)^2 by positivity)]
  have h₄ := log_le_log (by positivity) h₃
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_pow, Nat.cast_ofNat, ← Nat.cast_add] at h₄
  have h₅ : (2-min ε 1) * log k < max (log x) (log k) := by
    linarith only [h₄, log_add_le_max x k hk', he]
  have h₆ : log k ≤ (2-min ε 1) * log k :=
    le_mul_of_one_le_left hlogk.le (by linarith only [min_le_right ε (1 : ℝ)])
  have hx : k < x := by
    by_contra! hx
    rw [max_eq_right (log_mono_nat hx)] at h₅
    exact h₅.not_ge h₆
  rw [max_eq_left (log_mono_nat hx.le)] at h₅
  exact ⟨hx,(mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ε 1) 2)
    hlogk.le).trans_lt h₅⟩

end Consecutive.Final
end
end FileFinalLow

-- Runs.FinalCubic
section FileFinalCubic
section
namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l : ℕ}

theorem eventually_separation_upper (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ log k + log ↑(y-x) ≤ D + log x + 2*log (log k) := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  refine ⟨|log (16*D)| + 1, by positivity, ?_⟩
  filter_upwards [h, eventually_endpoints_close ha hb C (1/2) hC (by norm_num),
    eventually_low_log_x ha hb C 1 hC zero_lt_one, log_k_tendsto.eventually (eventually_gt_atTop 0)]
    with k hk hc hlo hlogk
  intro x y l hl hlk hxy heq hlog
  have hkx := (hlo x y l hl hlk hxy heq hlog).1
  obtain ⟨hl',hy⟩ := hc x y l hl hlk hxy heq hlog
  have hk' := hl.trans_le hlk
  have hpos : 0 < y-x := by omega
  have h₁ : (k : ℝ) * ↑(y-x) ≤ 4 * l * (y + (l : ℝ) - (x + (k : ℝ))) := by
    have h₂ : (x : ℝ) + k ≤ y := by exact_mod_cast hxy
    have h₃ : (k : ℝ) ≤ 2*l := by linarith
    have h₄ : (y : ℝ) - x ≤ 2 * (y + (l : ℝ) - (x + (k : ℝ))) := by linarith
    rw [Nat.cast_sub (by omega : x ≤ y)]
    linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr (show (x : ℝ) ≤ y by linarith))]
  have h₂ := (hk x y l hl hlk hxy heq hlog).2
  have h₃ : (k : ℝ) * ↑(y-x) ≤ 16*D*x * (log k)^2 := by
    have hx : (y + (l : ℝ)) ≤ 4 * x := by
      linarith only [hy, (show (k : ℝ) ≤ x from Nat.cast_le.mpr hkx.le), Nat.cast_nonneg (α := ℝ) x]
    linarith only [h₁, endpoint_gap ha hb hk' hxy heq,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y + (l : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ D * (log k)^2 by positivity)]
  have hx' := hk'.trans hkx
  have h₄ := log_le_log (by positivity) h₃
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h₄
  exact ⟨hkx, by linarith only [h₄, le_abs_self (log (16*D))]⟩

theorem eventually_low_log_cubic (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ (3-ε) * log k < log x := by
  obtain ⟨D,_,h⟩ := eventually_separation_upper ha hb C hC
  filter_upwards [h, eventually_loglog (D + log b / 2 + (log 4 + 5)) (ε/2) (by positivity)]
    with k hk he
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hkx,hu⟩ := hk x y l hl hlk hxy heq hlog
  exact ⟨hkx, by linarith only [hu,he,log_separation hb hl hlk hxy heq]⟩

end Consecutive.Final
end
end FileFinalCubic

-- Runs.FinalFrequency
section FileFinalFrequency
section
namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l : ℕ}

theorem eventually_gap_relative (ha : 0 < a) (hb : 0 < b)
    (C U : ℝ) (hC : 0 < C) (hU : 0 < U) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      U * (y - (x : ℝ)) < x := by
  obtain ⟨D,_,h⟩ := eventually_separation_upper ha hb C hC
  filter_upwards [h, eventually_loglog (D + log U) 1 zero_lt_one] with k hk he
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hkx,hu⟩ := hk x y l hl hlk hxy heq hlog
  have hd : 0 < y-x := by omega
  have hx : 0 < x := by omega
  rw [← Nat.cast_sub (by omega : x ≤ y), ← log_lt_log_iff (by positivity) (by positivity),
    log_mul hU.ne' (by positivity)]
  linarith only [hu,he]

theorem eventually_gap_lower (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      (k : ℝ) ^ (2-ε) < y - (x : ℝ) := by
  filter_upwards [eventually_low_log_cubic ha hb C ε hC hε, eventually_gt_atTop 0,
    log_k_tendsto.eventually (eventually_gt_atTop ((log b + 2 * (log 4 + 5))/ε))]
    with k hk hk' he
  intro x y l hl hlk hxy heq hlog
  have h := (hk x y l hl hlk hxy heq hlog).2
  have hd : 0 < y-x := by omega
  rw [← Nat.cast_sub (by omega : x ≤ y), ← log_lt_log_iff (by positivity) (by positivity),
    log_rpow (by positivity)]
  linarith only [h, (div_lt_iff₀ hε).mp he, log_separation hb hl hlk hxy heq]

theorem gap_le_linear {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) (hxy : x ≤ y)
    (h : (1 + |(n : ℝ)|) * (y - (x : ℝ)) ≤ x) :
    y - (x : ℝ) ≤ |(m : ℝ)*x + (n : ℝ)*y| := by
  have hd : 0 ≤ y - (x : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hxy)
  by_cases hs : m+n = 0
  · have hn : n ≠ 0 := by omega
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hm : (m : ℝ) = -(n : ℝ) := by exact_mod_cast (show m = -n by omega)
    rw [hm, show -(n : ℝ)*x + (n : ℝ)*y = (n : ℝ)*(y-x) by ring,
      abs_mul, abs_of_nonneg hd]
    exact le_mul_of_one_le_left hd hn'
  have hs' : (1 : ℝ) ≤ |(m : ℝ)+n| := by exact_mod_cast Int.one_le_abs hs
  have hg := abs_sub_abs_le_abs_sub (((m : ℝ)+n)*x) ((n : ℝ)*(x-y))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x), abs_mul, abs_sub_comm (x : ℝ),
    abs_of_nonneg hd, show ((m : ℝ)+n)*x - (n : ℝ)*(x-y) = m*x + n*y by ring] at hg
  linarith only [h,hg,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg x)]

theorem frequency_bounds (ha : 0 < a) (hb : 0 < b) (C : ℝ) (hC : 0 < C)
    (h j : ℤ) (hne : h ≠ 0 ∨ j ≠ 0) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → log ↑(y+l) ≤ C*log k → a*P x k = b*P y l →
      (k : ℝ)^((99 : ℝ)/50) ≤ |(h : ℝ)*x+(j : ℝ)*y| ∧
      |(h : ℝ)*x+(j : ℝ)*y| ≤ (k : ℝ)^D := by
  refine ⟨max 2 (C+1), le_max_left _ _, ?_⟩
  filter_upwards [eventually_gap_lower ha hb C (1/50) hC (by norm_num),
    eventually_gap_relative ha hb C (1+|(j : ℝ)|) hC (by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|(h : ℝ)| + |(j : ℝ)|)),
    eventually_ge_atTop 1] with k hg hr hj hk
  intro x y l hl hlk hxy hlog heq
  have hxy' : (x : ℝ) ≤ y := Nat.cast_le.mpr (by omega)
  constructor
  · rw [show (99 : ℝ)/50 = 2-1/50 by norm_num]
    exact (hg x y l hl hlk hxy heq hlog).le.trans
      (gap_le_linear hne (by omega) (hr x y l hl hlk hxy heq hlog).le)
  have hx := Nat.cast_nonneg (α := ℝ) x
  have hy := Nat.cast_nonneg (α := ℝ) y
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hkp : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk'
  have hy' : (y : ℝ) ≤ (k : ℝ)^C :=
    (Nat.cast_le.mpr (Nat.le_add_right y l)).trans
      ((Real.le_rpow_iff_log_le (by positivity) hkp).mpr hlog)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx, abs_mul, abs_of_nonneg hy]
  calc
    _ ≤ (|(h : ℝ)| + |(j : ℝ)|) * y := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hxy' (abs_nonneg _)) le_rfl
    _ ≤ (k : ℝ)*(k : ℝ)^C := mul_le_mul hj hy' hy hkp.le
    _ = (k : ℝ)^(C+1) := by rw [Real.rpow_add_one hkp.ne', mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk' (le_max_right _ _)

end Consecutive.Final
end
end FileFinalFrequency

-- Runs.FinalShape
section FileFinalShape
section
namespace Consecutive.Final

open Ratio Real Filter

structure PairShape (x k y l : ℕ → ℕ) (M : ℕ → ℝ) : Prop where
  fst : Tendsto k atTop atTop
  snd : Tendsto l atTop atTop
  pos : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n
  size : ∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
    k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
    l n * log (y n) ≤ U*M n
  small : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
    ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n

def NoCancellation (x y : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c * max (x n : ℝ) (y n : ℝ) ≤ |(A : ℝ)*x n - (B : ℝ)*y n|

def LogDirections (x k y l : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n))

def BigGCD (x k y l : ℕ → ℕ) (M : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    γ*M n ≤ log (Nat.gcd (P (x n) (k n)) (P (y n) (l n)))

def CleanPair : Prop :=
  ∀ x k y l : ℕ → ℕ, ∀ M : ℕ → ℝ, PairShape x k y l M → NoCancellation x y →
    ∀ γ : ℝ, 0 < γ → BigGCD x k y l M γ → False

variable {x k y l u : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ}

theorem PairShape.comp (h : PairShape x k y l M) (hu : Tendsto u atTop atTop) :
    PairShape (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) := by
  obtain ⟨U,hU,hU'⟩ := h.size
  exact ⟨h.fst.comp hu, h.snd.comp hu, hu.eventually h.pos, ⟨U,hU,hu.eventually hU'⟩,
    fun ε hε => hu.eventually (h.small ε hε)⟩

theorem LogDirections.comp (h : LogDirections x k y l M) (hu : Tendsto u atTop atTop) :
    LogDirections (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) := by
  intro A B hA hB
  obtain ⟨c,hc,hc'⟩ := h A B hA hB
  exact ⟨c,hc,hu.eventually hc'⟩

theorem BigGCD.comp (h : BigGCD x k y l M γ) (hu : Tendsto u atTop atTop) :
    BigGCD (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) γ := hu.eventually h

theorem PairShape.mass_pos (h : PairShape x k y l M) : ∀ᶠ n in atTop, 0 < M n := by
  filter_upwards [h.small 1 zero_lt_one] with n hn
  rw [one_mul] at hn
  exact (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _)).trans_lt hn

theorem PairShape.max_tendsto (h : PairShape x k y l M) :
    Tendsto (fun n => max (k n) (l n)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) h.fst

theorem PairShape.small_const (h : PairShape x k y l M) (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * c < ε * M n := by
  filter_upwards [h.small ε hε, (log_k_tendsto.comp h.max_tendsto).eventually
    (eventually_ge_atTop c)] with n hn hc
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_lt hn

end Consecutive.Final
end
end FileFinalShape
