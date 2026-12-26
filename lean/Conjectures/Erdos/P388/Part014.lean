import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part013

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

-- Runs.FinalBlocks
section FileFinalBlocks
section
namespace Consecutive.Final

open Ratio Filter Real

variable {a b : ℕ}

theorem fixedPair (ha : 0 < a) (hb : 0 < b) : FixedPair a b := fixed_pair ha hb

theorem finite_bounded_first (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) ∧
      k₁ ≤ K}.Finite := by
  let f := fun k l : ℕ => fun z : ℕ × ℕ => (z.1,k,z.2,l)
  let A := fun k l : ℕ => {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}
  have hs : (⋃ k ∈ Set.Ioc 2 K, ⋃ l ∈ Set.Ioc 2 k, f k l '' A k l).Finite :=
    (Set.finite_Ioc 2 K).biUnion fun k _ =>
      (Set.finite_Ioc 2 k).biUnion fun l hl =>
        (fixed_pair ha hb k l hl.1 hl.2).image (f k l)
  refine ((finite_k_lt_l a b hb).union hs).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hK⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega,hxy,hkl,heq⟩
  · exact Or.inr (Set.mem_biUnion ⟨hk,hK⟩
      (Set.mem_biUnion ⟨hl,hkl⟩ ⟨(x,y),⟨hxy,heq⟩,rfl⟩))

theorem general_of_estimates (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hfixed : FixedExclusion b) (hpair : HighPair) (hlow : PolynomialExclusion a b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_bound ha hb (fixedPair ha hb) hfixed (longBound_of_pair ha hb hpair hlow)

theorem main_of_estimates (hfixed : FixedExclusion 1)
    (hpair : HighPair) (hlow : PolynomialExclusion 1 1) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  refine (general_of_estimates 1 1 zero_lt_one zero_lt_one hfixed hpair hlow).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq⟩

end Consecutive.Final
end
end FileFinalBlocks

-- Runs.FinalSubcubic
section FileFinalSubcubic
section
namespace Consecutive.Final

open Ratio Real Filter

variable {a b : ℕ}

theorem eventually_left_weight (ha : 0 < a) (hb : 0 < b) (r : ℝ) (hr : 1 ≤ r)
    (ε : ℝ) (hε : 0 < ε)
    (hlow : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → log ↑(y+l) ≤ (2*(r+1)+2)*log k →
      (r-ε)*log k < log x) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 2 < l → r ≤ l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → (r-ε)*log k < log x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_log_y_upper ha hb (r+1) (by linarith))
  have hf : ∀ᶠ k : ℕ in atTop, ∀ l ∈ Set.Ioo 2 L, ∀ x y : ℕ,
      x+k ≤ y → a*P x k = b*P y l → k < x ∧ (l : ℝ)-ε < log x / log k :=
    (eventually_all_finite (Set.finite_Ioo 2 L)).mpr fun l hl =>
      eventually_log_x_lower ha hb hl.1 ε hε
  filter_upwards [hlow,hf,eventually_gt_atTop 1] with k hk hfixed hk'
  intro x y l hl hrl hlk hxy heq
  have hlog : 0 < log k := log_pos (Nat.one_lt_cast.mpr hk')
  rcases lt_or_ge l L with hlt | hge
  · have h := (hfixed l ⟨hl,hlt⟩ x y hxy heq).2
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hrl ε) hlog.le).trans_lt
      ((lt_div_iff₀ hlog).mp h)
  by_contra! hx
  have hk₂ : log 2 ≤ log k := by simpa using log_mono_nat (show 2 ≤ k by omega)
  have h₁ : max (log x) (log k) ≤ r * log k := by
    exact max_le (hx.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hlog.le))
      (le_mul_of_one_le_left hlog.le hr)
  have h₂ : log ↑(x+k) ≤ (r+1)*log k := by
    linarith only [h₁,hk₂,log_add_le_max x k (by omega)]
  exact (hk x y l (by omega) hlk hxy heq (hL l hge _ _ _ hlk h₂ heq)).not_ge hx

theorem finite_below_exponent (ha : 0 < a) (hb : 0 < b) (r ε : ℝ) (hre : 0 ≤ r-ε)
    (h : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 2 < l → r ≤ l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → (r-ε)*log k < log x) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ r ≤ l ∧ (x : ℝ) ≤ (k : ℝ)^(r-ε)}.Finite := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ((finite_k_lt_l a b hb).union (finite_bounded_first ha hb K)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hrl,hx⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega,hxy,hkl,heq⟩
  refine Or.inr ⟨hk,hl,hxy,heq,?_⟩
  by_contra! hbig
  have hx' : 0 < x := by
    by_contra! hz
    have hx0 : x = 0 := by omega
    have h₁ := hK k hbig.le x y l hl hrl hkl hxy heq
    rw [hx0, Nat.cast_zero, log_zero] at h₁
    exact h₁.not_ge (mul_nonneg hre (log_nat_nonneg k))
  have hk' : 0 < k := by omega
  exact (hK k hbig.le x y l hl hrl hkl hxy heq).not_ge
    ((le_rpow_iff_log_le (by positivity) (by positivity)).mp hx)

theorem finite_subcubic (ha : 0 < a) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ (x : ℝ) ≤ (k : ℝ)^(3-ε)}.Finite := by
  let δ := min ε 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : (0 : ℝ) ≤ 3-δ := by unfold δ; linarith only [min_le_right ε (1 : ℝ)]
  have hu : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → log ↑(y+l) ≤ (2*(3+1)+2)*log k →
      (3-δ)*log k < log x := by
    filter_upwards [eventually_low_log_cubic ha hb (2*(3+1)+2) δ (by norm_num) hδ] with k hk
    exact fun x y l hl hlk hxy heq hy => (hk x y l hl hlk hxy heq hy).2
  refine (finite_below_exponent ha hb 3 δ hr
    (eventually_left_weight ha hb 3 (by norm_num) δ hδ hu)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hx⟩
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  exact ⟨hk,hl,hxy,heq,hl',hx.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (by omega)) (sub_le_sub_left (min_le_left ε 1) 3))⟩

theorem finite_below_second_length (ha : 0 < a) (hb : 0 < b)
    (hlow : PolynomialExclusion a b) (r ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε)
    (hre : ε ≤ r) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ r ≤ l ∧ (x : ℝ) ≤ (k : ℝ)^(r-ε)}.Finite := by
  refine finite_below_exponent ha hb r ε (sub_nonneg.mpr hre)
    (eventually_left_weight ha hb r hr ε hε ?_)
  filter_upwards [hlow (2*(r+1)+2) (by linarith)] with k hk
  exact fun x y l hl hlk hxy heq hy => False.elim (hk x y l hl hlk hxy hy heq)

end Consecutive.Final
end
end FileFinalSubcubic

-- Runs.FinalTranslate
section FileFinalTranslate
section
namespace Consecutive.Final

open Ratio Real Filter Finset

variable {A B k l x y : ℕ}

theorem apart_le_add (a b c d : ℕ) :
    apart (a+c) (b+d) ≤ apart a b + c + d := by unfold apart; omega

theorem apart_compare {a b c d T : ℕ} (h₁ : c < T) (h₂ : d < T)
    (ht : T < apart a b) :
    a+c ≠ b+d ∧ apart a b - T < apart (a+c) (b+d) ∧
    apart (a+c) (b+d) ≤ apart a b + T := by unfold apart at *; omega

theorem gcd_choose_dvd_translated (hA : 0 < A) (hB : 0 < B)
    (hk : 0 < k) (hl : 0 < l) (h : (A+B)*max k l < apart (A*x) (B*y)) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      P (apart (A*x) (B*y) - (A+B)*max k l) (2*((A+B)*max k l)) := by
  let T := (A+B)*max k l
  let z := apart (A*x) (B*y)
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l)
    (Nat.choose_pos (Nat.le_add_left k x))
  have hP := P_pos (z-T) (2*T)
  refine (Nat.factorization_prime_le_iff_dvd hg.ne' hP.ne').mp ?_
  intro p hp
  let v := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl v)
  obtain ⟨i,_,hik,hx⟩ := choose_has_multiple hp hk (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,_,hjl,hy⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  have hm : 0 < max k l := hk.trans_le (le_max_left _ _)
  have h₁ : A*i < T :=
    (Nat.mul_le_mul_left A (hik.trans (le_max_left _ _))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hm)
  have h₂ : B*j < T :=
    (Nat.mul_le_mul_left B (hjl.trans (le_max_right _ _))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hm)
  obtain ⟨h₃,h₄,h₅⟩ := apart_compare h₁ h₂ h
  have h₆ := apart_dvd_of_ne h₃
    (show p^v ∣ A*x+A*i by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right hx _)
    (show p^v ∣ B*y+B*j by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right hy _)
  refine (hp.pow_dvd_iff_le_factorization hP.ne').mp ?_
  rw [P_eq_Ioc]
  refine h₆.trans (dvd_prod_of_mem (fun i => i) (mem_Ioc.mpr ⟨h₄,?_⟩))
  change T < z at h
  change apart _ _ ≤ z+T at h₅
  omega

theorem gcd_dvd_pay_factorials (x k y l : ℕ) :
    Nat.gcd (P x k) (P y l) ∣ k.factorial * l.factorial *
      Nat.gcd ((x+k).choose k) ((y+l).choose l) := by
  rw [P_eq_ascFactorial, P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · refine (Nat.gcd_dvd_left _ _).trans ?_
    exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
  · refine (Nat.gcd_dvd_right _ _).trans ?_
    exact mul_dvd_mul (dvd_mul_left _ _) dvd_rfl

theorem log_gcd_translated (hA : 0 < A) (hB : 0 < B)
    (hk : 0 < k) (hl : 0 < l) (h : (A+B)*max k l < apart (A*x) (B*y)) :
    log (Nat.gcd (P x k) (P y l)) ≤ 2 * ↑(max k l) * log ↑(max k l) +
      log (Nat.gcd (P x k)
        (P (apart (A*x) (B*y) - (A+B)*max k l) (2*((A+B)*max k l)))) := by
  let T := (A+B)*max k l
  let z := apart (A*x) (B*y)
  have h₁ : Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      Nat.gcd (P x k) (P (z-T) (2*T)) := by
    refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ?_)
      (gcd_choose_dvd_translated hA hB hk hl h)
    rw [P_eq_ascFactorial,Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have h₂ := (gcd_dvd_pay_factorials x k y l).trans (mul_dvd_mul_left _ h₁)
  have fg := Nat.gcd_pos_of_pos_left (P (z-T) (2*T)) (P_pos x k)
  have fk := Nat.factorial_pos k
  have fl := Nat.factorial_pos l
  have h₃ := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos fk fl) fg) h₂)
  rw [log_nat_mul (Nat.mul_pos fk fl) fg, log_nat_mul fk fl] at h₃
  have kup := (log_factorial_le k).trans (mul_le_mul (Nat.cast_le.mpr (le_max_left k l))
    (log_mono_nat (le_max_left k l)) (log_nat_nonneg _) (Nat.cast_nonneg _))
  have lup := (log_factorial_le l).trans (mul_le_mul (Nat.cast_le.mpr (le_max_right k l))
    (log_mono_nat (le_max_right k l)) (log_nat_nonneg _) (Nat.cast_nonneg _))
  unfold T z at h₃
  linarith only [h₃,kup,lup]

end Consecutive.Final
end
end FileFinalTranslate

-- Runs.FinalNarrow
section FileFinalNarrow
section
namespace Consecutive.Final

open Ratio Real Filter

variable {A B : ℕ} {x y : ℕ → ℕ}

def Narrow (A B : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop,
    U * |(A:ℝ)*x n - (B:ℝ)*y n| ≤ min (x n : ℝ) (y n : ℝ)

private theorem near_both {x y A B u : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (h : (1 + u*(A+B)) * |A*x-B*y| ≤ max x y) :
    u * |A*x-B*y| ≤ min x y := by
  have h₁ := abs_nonneg (A*x-B*y)
  have h₂ := le_abs_self (A*x-B*y)
  have h₃ := neg_le_abs (A*x-B*y)
  have hx' := le_mul_of_one_le_left hx hA
  have hy' := le_mul_of_one_le_left hy hB
  have h₄ : max x y ≤ A*x + |A*x-B*y| := max_le (by linarith) (by linarith)
  have h₅ : max x y ≤ B*y + |A*x-B*y| := max_le (by linarith) (by linarith)
  apply le_min
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hA)
    linarith only [h,h₄,mul_nonneg (mul_nonneg hu (zero_le_one.trans hB)) h₁]
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hB)
    linarith only [h,h₅,mul_nonneg (mul_nonneg hu (zero_le_one.trans hA)) h₁]

theorem extract_narrow (h : ¬ NoCancellation x y) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∃ u : ℕ → ℕ,
      Tendsto u atTop atTop ∧ Narrow A B (x ∘ u) (y ∘ u) := by
  unfold NoCancellation at h
  push Not at h
  obtain ⟨A,B,hA,hB,hfail⟩ := h
  have hsel (n : ℕ) : ∃ i : ℕ, n ≤ i ∧
      n * |(A:ℝ)*x i - (B:ℝ)*y i| ≤ min (x i : ℝ) (y i : ℝ) := by
    let s := (1 : ℝ) + n*((A:ℝ)+B)
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨i,hi,hbad⟩ := frequently_atTop.mp (hfail s⁻¹ (by positivity)) n
    refine ⟨i,hi,near_both (Nat.one_le_cast.mpr hA) (Nat.one_le_cast.mpr hB)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_⟩
    exact ((lt_inv_mul_iff₀ hs).mp hbad).le
  choose u hu hn using hsel
  refine ⟨A,B,hA,hB,u,tendsto_atTop_mono hu tendsto_id,?_⟩
  intro U _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)]
    with n hU
  exact (mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans (hn n)

theorem cast_apart {m n : ℕ} (h : 1 < apart m n) :
    (apart m n : ℝ) = |(m : ℝ) - n| := by
  unfold apart at *
  rcases le_total m n with hmn | hmn
  · rw [show max 1 (m-n+(n-m)) = n-m by omega, Nat.cast_sub hmn, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
  · rw [show max 1 (m-n+(n-m)) = m-n by omega, Nat.cast_sub hmn,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]

theorem Narrow.to_apart (h : Narrow A B x y)
    (hne : ∀ᶠ n in atTop, 1 < apart (A*x n) (B*y n)) (U : ℝ) (hU : 0 < U) :
    ∀ᶠ n in atTop, U * ↑(apart (A*x n) (B*y n)) ≤ min (x n : ℝ) (y n : ℝ) := by
  filter_upwards [h U hU,hne] with n hn he
  rw [cast_apart he,Nat.cast_mul,Nat.cast_mul]
  exact hn

theorem clean_of_small {z : ℕ → ℕ}
    (h : ∀ U : ℝ, 0<U → ∀ᶠ n in atTop, U*(z n:ℝ) ≤ x n) : NoCancellation x z := by
  intro A B hA hB
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [h 1 zero_lt_one,h (2*B) (by positivity)] with n hn ht
  rw [one_mul] at hn
  rw [max_eq_left hn]
  have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (x n)) (Nat.one_le_cast.mpr hA)
  apply le_trans _ (le_abs_self _)
  linarith only [h₁,ht]

end Consecutive.Final
end
end FileFinalNarrow

-- Runs.FinalShift
section FileFinalShift
section
noncomputable section

namespace Consecutive.Final

open Ratio Real Filter

namespace Shift

def width (A B k l : ℕ) := (A+B)*max k l

def start (A B x k y l : ℕ) := apart (A*x) (B*y) - width A B k l

def size (A B k l : ℕ) := 2 * width A B k l

variable {A B : ℕ} {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

theorem width_le (hA : 0 < A) (B k l : ℕ) : max k l ≤ width A B k l :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem size_ge (hA : 0 < A) (B k l : ℕ) : max k l ≤ size A B k l :=
  (width_le hA B k l).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem small_width (H : PairShape x k y l M) (A B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ↑(max (k n) (l n)) * log ↑(size A B (k n) (l n)) < ε * M n := by
  let t := 2 * (A+B)
  have ht : ∀ k l, size A B k l ≤ (t+1)*max k l := by
    intro k l
    unfold size width t
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  filter_upwards [H.small (ε/2) (by positivity),
    H.small_const (log ↑(t+1)) (ε/2) (by positivity),
    H.max_tendsto.eventually (eventually_gt_atTop 0)] with n hn h₁ h₂
  have h := log_mono_nat (ht (k n) (l n))
  rw [log_nat_mul (Nat.succ_pos _) h₂] at h
  linarith only [hn,h₁,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (max (k n) (l n)))]

theorem small_size (H : PairShape x k y l M) (hA : 0 < A) (B : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ↑(max (k n) (size A B (k n) (l n))) *
        log ↑(max (k n) (size A B (k n) (l n))) < ε*M n := by
  let t := 2 * ((A : ℝ)+B)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [small_width H A B (ε/t) (by positivity)] with n hn
  rw [max_eq_right ((le_max_left ..).trans (size_ge hA B (k n) (l n)))]
  have hmul : (↑(size A B (k n) (l n)) : ℝ) = t * ↑(max (k n) (l n)) := by
    simp only [size,width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,t,mul_assoc]
  rw [hmul] at hn
  rw [hmul, mul_assoc]
  exact (mul_lt_mul_of_pos_left hn ht).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ ht.ne'])

theorem big_direction (H : PairShape x k y l M) (D : LogDirections x k y l M)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      size A B (k n) (l n) < apart (A*x n) (B*y n) ∧
      c*M n ≤ (size A B (k n) (l n)) * log ↑(start A B (x n) (k n) (y n) (l n)) := by
  obtain ⟨c,hc,hc'⟩ := D A B hA hB
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hc', small_width H A B c hc, H.small_const (log ↑(2:ℕ)) (c/2)
    (by positivity)] with n h hn hs
  let K := max (k n) (l n)
  let z := apart (A*x n) (B*y n)
  let t := width A B (k n) (l n)
  have hzt : 2*t < z := by
    by_contra! hle
    exact hn.not_ge (h.trans (mul_le_mul_of_nonneg_left (log_mono_nat hle) (Nat.cast_nonneg K)))
  have hu := log_mono_nat (show z ≤ 2*(z-t) by omega)
  rw [log_nat_mul (by decide) (by omega)] at hu
  have hl : c/2*M n ≤ K*log ↑(z-t) := by
    have h' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)
    change c*M n ≤ (K:ℝ) * log z at h
    change (K:ℝ) * log ↑(2:ℕ) < c/2*M n at hs
    rw [mul_add] at h'
    have h₁ := h.trans h'
    by_contra! he
    exact h₁.not_gt ((add_lt_add hs he).trans_eq (by ring))
  exact ⟨hzt,hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (size_ge hA B (k n) (l n))) (log_nat_nonneg _))⟩

end Shift

end Consecutive.Final
end
end
end FileFinalShift

-- Runs.FinalTransform
section FileFinalTransform
section
noncomputable section

namespace Consecutive.Final

open Ratio Real Filter Shift

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ} {A B : ℕ}

theorem transform (H : PairShape x k y l M) (D : LogDirections x k y l M)
    (hA : 0 < A) (hB : 0 < B) (h : Narrow A B x y)
    (hγ : 0 < γ) (hb : BigGCD x k y l M γ) :
    let z := fun n => start A B (x n) (k n) (y n) (l n)
    let t := fun n => size A B (k n) (l n)
    PairShape x k z t M ∧ NoCancellation x z ∧ BigGCD x k z t M (γ/2) := by
  intro z t
  let K := fun n => max (k n) (l n)
  let E := fun n => apart (A*x n) (B*y n)
  obtain ⟨c,hc,hc'⟩ := big_direction H D hA hB
  have hlarge : ∀ᶠ n in atTop, 1 < E n := by
    filter_upwards [hc',H.max_tendsto.eventually (eventually_ge_atTop 1)] with n hn hk
    exact (hk.trans (size_ge hA B (k n) (l n))).trans_lt hn.1
  have hsmall (U : ℝ) (hU : 0 < U) :
      ∀ᶠ n in atTop, U*(z n:ℝ) ≤ min (x n : ℝ) (y n : ℝ) := by
    filter_upwards [h.to_apart hlarge U hU] with n hn
    have hsub : z n ≤ E n := Nat.sub_le _ _
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) hU.le).trans hn
  have hclean : NoCancellation x z := clean_of_small fun U hU =>
    (hsmall U hU).mono fun n hn => hn.trans (min_le_left _ _)
  have hbad : BigGCD x k z t M (γ/2) := by
    filter_upwards [H.small (γ/4) (by positivity), hb, hc',
      H.fst.eventually (eventually_gt_atTop 0), H.snd.eventually (eventually_gt_atTop 0)]
      with n hs h₀ hn hk hl
    have hT := hn.1
    unfold size width at hT
    have hv := log_gcd_translated hA hB hk hl (lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hT)
    unfold z t start size width
    linarith only [hv,h₀,hs]
  have hzt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => size_ge hA B (k n) (l n)) H.max_tendsto
  refine ⟨⟨H.fst,hzt,?_,?_,small_size H hA B⟩,hclean,hbad⟩
  · filter_upwards [H.pos,hc'] with n hp hn
    have hT := hn.1
    unfold size at hT
    exact ⟨hp.1,Nat.sub_pos_of_lt ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt hT)⟩
  · obtain ⟨U,hU,hU'⟩ := H.size
    let s := 2*((A : ℝ)+B)
    let U' := max U (max (s*U) c⁻¹)
    have hu : U ≤ U' := le_max_left _ _
    have hs : s*U ≤ U' := le_max_of_le_right (le_max_left _ _)
    have hi : c⁻¹ ≤ U' := le_max_of_le_right (le_max_right _ _)
    refine ⟨U',hU.trans hu,?_⟩
    filter_upwards [hU',hc',hsmall 1 zero_lt_one,H.mass_pos] with n hn ht he hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
    rw [one_mul] at he
    obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
    have hx' : z n ≤ x n := Nat.cast_le.mp he₁
    have hy' : z n ≤ y n := Nat.cast_le.mp he₂
    have h₅ : (K n : ℝ)*log (z n) ≤ U*M n := by
      unfold K
      rcases le_total (l n) (k n) with hkl | hkl
      · rw [max_eq_left hkl]
        exact (mul_le_mul_of_nonneg_left (log_mono_nat hx') (Nat.cast_nonneg _)).trans h₂
      · rw [max_eq_right hkl]
        exact (mul_le_mul_of_nonneg_left (log_mono_nat hy') (Nat.cast_nonneg _)).trans h₄
    have h₆ : (t n : ℝ) = s * (K n : ℝ) := by
      simp only [t,s,size,width,K,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,mul_assoc]
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hu
      (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))),
      h₂.trans (mul_le_mul_of_nonneg_right hu hm.le),?_,?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hi
        (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _)))
      rw [le_inv_mul_iff₀ hc]
      exact ht.2
    · rw [h₆, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₅ (by unfold s; positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hm.le)

theorem CleanPair.pairEstimate (h : CleanPair) : PairEstimate := by
  intro x k y l M hk hl hp size small direc γ hγ
  have H : PairShape x k y l M := ⟨hk,hl,hp,size,small⟩
  have D : LogDirections x k y l M := direc
  by_contra fail
  have hsub := frequently_atTop.mp (not_eventually.mp fail)
  choose u hu hb using hsub
  have tu : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have H' := H.comp tu
  have D' := D.comp tu
  have hb' : BigGCD (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) γ :=
    Eventually.of_forall fun n => le_of_not_gt (hb n)
  by_cases hclean : NoCancellation (x ∘ u) (y ∘ u)
  · exact h _ _ _ _ _ H' hclean γ hγ hb'
  obtain ⟨A,B,hA,hB,v,tv,hv⟩ := extract_narrow hclean
  obtain ⟨Ht,hc,hb''⟩ := transform (H'.comp tv) (D'.comp tv) hA hB hv hγ (hb'.comp tv)
  exact h _ _ _ _ _ Ht hc _ (half_pos hγ) hb''

end Consecutive.Final
end
end
end FileFinalTransform
