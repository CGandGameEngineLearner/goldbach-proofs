import Mathlib
import Conjectures.Goldbach.AtgMovingVaughanVariance
import Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def loss (p : ℕ) : ℝ := 1/((p:ℝ)-1)^2
def fee (p : ℕ) := if 7 ≤ p ∧ p.Prime then 100000000 / ((p-1)^2) + 1 else 0

theorem loss_nn (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity

theorem fee_ge {p : ℕ} (hp : 7 ≤ p) (h : p.Prime) :
    loss p ≤ (fee p:ℝ)/100000000 := by
  have h1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h2 : 0 < (p-1)^2 := pow_pos (by omega : 0 < p-1) _
  have h3 : 100000000 ≤ fee p * (p-1)^2 := by
    rw [fee,ite_eq_left ⟨hp,h⟩,add_mul,one_mul,mul_comm (100000000 / _)]
    have := Nat.div_add_mod 100000000 ((p-1)^2)
    have := Nat.mod_lt 100000000 h2
    omega
  rw [loss,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h4 := Nat.cast_le (α := ℝ) |>.mpr h3
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at h4
  exact h4

def cert : ℕ → ℕ
  | 0 => 0
  | k+1 => cert k + fee k

theorem cert_eq (k : ℕ) : (∑ i ∈ range k, fee i) = cert k := by
  induction k with
  | zero => simp [cert]
  | succ k ih => rw [sum_range_succ,ih,cert]

set_option maxRecDepth 4096 in
theorem first_check : cert 501 ≤ 6230000 := by decide +kernel

theorem loss_small (s : Finset ℕ) (hs : ∀ p ∈ s, 7 ≤ p ∧ p.Prime ∧ p ≤ 500) :
    (∑ p ∈ s, loss p) ≤ 623/10000 := by
  refine (sum_le_sum (fun p hp => fee_ge (hs p hp).1 (hs p hp).2.1)).trans ?_
  rw [← sum_div,← Nat.cast_sum]
  have hh : ∑ i ∈ range 501, fee i ≤ 6230000 := by rw [cert_eq]; exact first_check
  have ht : ∑ i ∈ s, fee i ≤ 6230000 := by
    exact (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr
      (show i < 501 by have := (hs i hi).2.2; omega)) (fun _ _ _ => Nat.zero_le _)).trans hh
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)).trans (by norm_num)

theorem loss_tail (s : Finset ℕ) (hs : ∀ p ∈ s, 500 < p ∧ p.Prime) :
    (∑ p ∈ s, loss p) ≤ 1/990 := by
  let N := 251+s.sup id
  let g (k : ℕ) := 2*k+1
  have hh : s ⊆ (Ico 250 N).image g := by
    intro p hp
    obtain ⟨h1,h2⟩ := hs p hp
    obtain ⟨k,hk⟩ := h2.odd_of_ne_two (by omega)
    have hle : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨by omega,by unfold N; omega⟩,hk.symm⟩
  refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => loss_nn _)).trans ?_
  rw [sum_image (by intro a _ b _ h; unfold g at h; omega)]
  let F (k : ℕ) := -1/(4*((k:ℝ)-1))
  have hle (k : ℕ) (hk : k ∈ Ico 250 N) : loss (g k) ≤ F (k+1)-F k := by
    have hk1 : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by have := (mem_Ico.mp hk).1; omega)
    unfold loss g F
    push_cast
    rw [add_sub_cancel_right,add_sub_cancel_right]
    field_simp
    linarith
  refine (sum_le_sum hle).trans ?_
  have hN : 250 ≤ N := by unfold N; omega
  rw [sum_Ico_sub F hN]
  have hN' : (250:ℝ) ≤ N := by exact_mod_cast hN
  have hn : F N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  refine (sub_le_sub hn (le_refl (F 250))).trans ?_
  norm_num [F]

theorem prime_tail (s : Finset ℕ) (hs : ∀ p ∈ s, 7 ≤ p ∧ p.Prime) :
    (∑ p ∈ s, loss p) ≤ 635/10000 := by
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ 500)]
  refine (add_le_add (loss_small _ (fun p hp =>
    ⟨(hs p (mem_filter.mp hp).1).1,(hs p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩))
    (loss_tail _ (fun p hp =>
    ⟨not_le.mp (mem_filter.mp hp).2,(hs p (mem_filter.mp hp).1).2⟩))).trans ?_
  norm_num

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def mult (s : Finset ℕ) := ∏ p ∈ s, p

def truncSum (s : Finset ℕ) (f : ℕ → ℝ) (M : ℕ) :=
  ∑ t ∈ s.powerset, if mult t ≤ M then ∏ p ∈ t, f p else 0

def posPart (f : ℕ → ℝ) (p : ℕ) := max (f p) 0
def deficit (s : Finset ℕ) (f : ℕ → ℝ) := ∑ p ∈ s, max (-(f p)) 0

variable {s t : Finset ℕ} {p M N : ℕ}

theorem mult_dvd (h : p ∈ s) : p ∣ mult s := dvd_prod_of_mem _ h

theorem mult_le (hs : ∀ p ∈ s, 0 < p) (h : t ⊆ s) : mult t ≤ mult s :=
  Nat.le_of_dvd (prod_pos hs) (prod_dvd_prod_of_subset _ _ _ h)

theorem trunc_insert (hp : p ∉ s) (hp0 : 0 < p) (f : ℕ → ℝ) (M : ℕ) :
    truncSum (insert p s) f M = truncSum s f M + f p * truncSum s f (M/p) := by
  unfold truncSum
  rw [sum_powerset_insert hp,mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hpt : p ∉ t := fun hh => hp (mem_powerset.mp ht hh)
  simp only [mult,prod_insert hpt,mul_comm p, Nat.le_div_iff_mul_le hp0,mul_ite,mul_zero]

theorem trunc_nonneg (f : ℕ → ℝ) (M : ℕ) (s : Finset ℕ) :
    0 ≤ truncSum s (posPart f) M := by
  apply sum_nonneg
  intro t _
  split
  · exact prod_nonneg fun _ _ => le_max_right _ _
  · exact le_rfl

theorem trunc_mono (f : ℕ → ℝ) (h : t ⊆ s) (hM : M ≤ N) :
    truncSum t (posPart f) M ≤ truncSum s (posPart f) N := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) (fun a _ _ => ?_))
  · refine sum_le_sum fun u _ => ?_
    by_cases hu : mult u ≤ M
    · rw [ite_eq_left hu,ite_eq_left (hu.trans hM)]
    · rw [ite_eq_right hu]
      split
      · exact prod_nonneg fun _ _ => le_max_right _ _
      · exact le_rfl
  · split
    · exact prod_nonneg fun _ _ => le_max_right _ _
    · exact le_rfl

theorem trunc_bounds (s : Finset ℕ) (f : ℕ → ℝ) (hs : ∀ p ∈ s, 0 < p)
    (hc : deficit s f ≤ 1) (M : ℕ) :
    (1 - deficit s f)*truncSum s (posPart f) M ≤ truncSum s f M ∧
      truncSum s f M ≤ truncSum s (posPart f) M := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp [deficit,truncSum]
  | @insert p s hp ih =>
    have hp0 := hs p (mem_insert_self _ _)
    have hdef : deficit (insert p s) f = max (-f p) 0 + deficit s f := sum_insert hp
    rw [hdef] at hc
    have hc' : deficit s f ≤ 1 := (le_add_of_nonneg_left (le_max_right _ _)).trans hc
    have hsp : ∀ p ∈ s, 0 < p := fun q hq => hs _ (mem_insert_of_mem hq)
    have h1 := ih hsp hc' M
    have h2 := ih hsp hc' (M/p)
    rw [trunc_insert hp hp0,trunc_insert hp hp0,hdef]
    rcases le_total 0 (f p) with hf|hf
    · rw [show posPart f p = f p from max_eq_left hf,max_eq_right (neg_nonpos.mpr hf),zero_add,mul_add,
        mul_left_comm _ (f p)]
      exact ⟨add_le_add h1.1 (mul_le_mul_of_nonneg_left h2.1 hf), add_le_add h1.2 (mul_le_mul_of_nonneg_left h2.2 hf)⟩
    · rw [show posPart f p = 0 from max_eq_right hf,max_eq_left (neg_nonneg.mpr hf),zero_mul,add_zero]
      have hn := (mul_nonneg (sub_nonneg.mpr hc') (trunc_nonneg f (M/p) s)).trans h2.1
      have ht := h2.2.trans (trunc_mono f Subset.rfl (Nat.div_le_self M p))
      constructor
      · have hv := mul_le_mul_of_nonpos_left ht hf
        linarith only [hv,h1.1]
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hf hn)).trans h1.2

theorem sf_mult (hs : ∀ p ∈ s, p.Prime) : Squarefree (mult s) := by
  have hd := Nat.squarefree_prod_primeFactors (mult s)
  have he : (mult s).primeFactors = s := Nat.primeFactors_prod hs
  rw [he] at hd
  exact hd

def primesOdd (M : ℕ) := (Icc 3 M).filter Nat.Prime
def oddSet (M : ℕ) := (Icc 1 M).filter (fun q => Squarefree q ∧ Odd q)

theorem mem_odds {q : ℕ} :
    q ∈ oddSet M ↔ (1 ≤ q ∧ q ≤ M) ∧ Squarefree q ∧ Odd q := by
  simp only [oddSet,mem_filter,mem_Icc]

theorem primes_spec (hp : p ∈ primesOdd M) : p.Prime ∧ 3 ≤ p ∧ p ≤ M :=
  ⟨(mem_filter.mp hp).2,mem_Icc.mp (mem_filter.mp hp).1⟩

theorem trunc_eq (N M : ℕ) :
    (∑ q ∈ oddSet M, a N q) = truncSum (primesOdd M) (W N) M := by
  unfold truncSum
  rw [← sum_filter]
  have hs (s : Finset ℕ) (h : s ∈ (primesOdd M).powerset.filter (fun t => mult t ≤ M)) :
      ∀ p ∈ s, p.Prime := fun p hp =>
    (primes_spec (mem_powerset.mp (mem_filter.mp h).1 hp)).1
  refine sum_bij' (fun q _ => q.primeFactors) (fun s _ => mult s) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨hl,hu⟩,hsf,ho⟩ := mem_odds.mp hq
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(Nat.prod_primeFactors_of_squarefree hsf).le.trans hu⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hpp.two_le; omega,
      (Nat.le_of_dvd hl hpq).trans hu⟩,hpp⟩
  · intro s h
    have hsf := sf_mult (hs s h)
    refine mem_odds.mpr ⟨⟨Nat.pos_of_ne_zero hsf.ne_zero,(mem_filter.mp h).2⟩,hsf,?_⟩
    have hh : 2 ∉ (mult s).primeFactors := by
      rw [show (mult s).primeFactors = s from Nat.primeFactors_prod (hs s h)]
      intro h2
      have := (primes_spec (mem_powerset.mp (mem_filter.mp h).1 h2)).2.1
      omega
    exact Nat.not_even_iff_odd.mp (fun he => hh (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,even_iff_two_dvd.mp he,hsf.ne_zero⟩))
  · exact fun q hq => Nat.prod_primeFactors_of_squarefree (mem_odds.mp hq).2.1
  · exact fun s h => Nat.primeFactors_prod (hs s h)
  · exact fun q hq => factor N (mem_odds.mp hq).2.1

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def core (n : ℕ) := (1+W n 3)*(1+W n 5)
def plusCore (n : ℕ) := (1+posPart (W n) 3)*(1+posPart (W n) 5)
def bad (n : ℕ) := 635/10000 + max (-W n 3) 0 + max (-W n 5) 0
def penalty (n : ℕ) : ℝ := if 5 ∣ n then 1191/10000 else 96/1000

theorem bad_budget (n : ℕ) : bad n ≤ 1 ∧ core n-penalty n ≤ (1-bad n)*plusCore n := by
  by_cases h3 : 3 ∣ n <;> by_cases h5 : 5 ∣ n <;>
    norm_num [bad,core,penalty,plusCore,posPart,W,h3,h5,max_def]

theorem loss_majorant (p n : ℕ) (hp : p.Prime) : max (-W n p) 0 ≤ loss p := by
  rw [W,ite_eq_left hp]
  refine max_le ?_ (loss_nn _)
  by_cases h : p ∣ n
  · have ht : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    rw [ite_eq_left h]
    exact (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))).trans (loss_nn _)
  · rw [ite_eq_right h,loss]
    rw [zero_sub,neg_div,neg_neg]

theorem deficit_le (n M : ℕ) (hM : 15 ≤ M) : deficit (primesOdd M) (W n) ≤ bad n := by
  let s := (Icc 7 M).filter Nat.Prime
  have hs : primesOdd M = insert 5 (insert 3 s) := by
    ext p
    simp only [primesOdd,s,mem_insert,mem_filter,mem_Icc]
    by_cases h : 7 ≤ p
    · have h3 : p ≠ 3 := by omega
      have h5 : p ≠ 5 := by omega
      simp [h3,h5,h,show 3 ≤ p by omega]
    · interval_cases p <;> norm_num <;> omega
  have h3 : 3 ∉ s := by simp [s]
  have h5 : 5 ∉ insert 3 s := by simp [s]
  have hp : ∀ p ∈ s, 7 ≤ p ∧ p.Prime := fun _ h =>
    ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  rw [deficit,hs,sum_insert h5,sum_insert h3,bad]
  have hu := (sum_le_sum (fun p h => loss_majorant p n (hp p h).2)).trans (prime_tail s hp)
  linarith only [hu]

theorem core_eval (f : ℕ → ℝ) (M : ℕ) (hM : 15 ≤ M) :
    truncSum {3,5} f M = (1+f 3)*(1+f 5) := by
  have hs : ∀ t ∈ ({3,5} : Finset ℕ).powerset, mult t ≤ M := by
    intro t ht
    refine (mult_le (s := {3,5}) (by simp) (mem_powerset.mp ht)).trans ?_
    simpa [mult] using hM
  refine (sum_congr rfl (fun t ht => ite_eq_left (hs t ht))).trans ?_
  rw [← prod_one_add]
  simp

theorem core_le (n M : ℕ) (hM : 15 ≤ M) :
    plusCore n ≤ truncSum (primesOdd M) (posPart (W n)) M := by
  rw [plusCore,← core_eval _ _ hM]
  apply trunc_mono _ _ le_rfl
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl <;> norm_num [primesOdd] <;> omega

theorem sf_odd_bound (n M : ℕ) (hM : 15 ≤ M) :
    core n-penalty n ≤ ∑ q ∈ oddSet M, a n q := by
  rw [trunc_eq]
  have hd := deficit_le n M hM
  have hc := bad_budget n
  have ht := (trunc_bounds (primesOdd M) (W n)
    (fun p hp => (primes_spec hp).1.pos) (hd.trans hc.1) M).1
  exact hc.2.trans ((mul_le_mul (sub_le_sub_left hd 1) (core_le n M hM)
    (show 0 ≤ plusCore n by
      rw [plusCore,← core_eval _ _ hM]; exact trunc_nonneg _ _ _)
    (sub_nonneg.mpr (hd.trans hc.1))).trans ht)

theorem sf15 : Squarefree 15 := by
  have hh := sf_mult (s := {3,5}) (by simp; norm_num)
  simpa [mult] using hh

theorem pf15 : Nat.primeFactors 15 = {3,5} := by
  have hh := Nat.primeFactors_prod (s := {3,5}) (by simp; norm_num)
  simpa using hh

theorem odd_core (M : ℕ) (hM : 15 ≤ M) :
    (oddSet M).filter (fun q => q ∣ 15) = {1,3,5,15} := by
  ext q
  by_cases hq : q ≤ 15
  · interval_cases q <;> simp only [mem_filter,mem_odds,mem_insert,mem_singleton] <;>
      norm_num [Nat.odd_iff,sf15, Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree] <;> omega
  · have hn : ¬q ∣ 15 := fun h => hq (Nat.le_of_dvd (by decide) h)
    simp [hn]
    omega

theorem core_sum (n M : ℕ) (hM : 15 ≤ M) :
    (∑ q ∈ (oddSet M).filter (fun q => q ∣ 15), a n q) = core n := by
  rw [odd_core M hM]
  have h1 : a n 1 = 1 := by rw [factor n squarefree_one]; simp
  have h3 : a n 3 = W n 3 := by rw [factor n (by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 3).primeFactors]; simp
  have h5 : a n 5 = W n 5 := by rw [factor n (by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 5).primeFactors]; simp
  have h15 : a n 15 = W n 3 * W n 5 := by
    rw [factor n sf15,pf15]
    simp
  simp [h1,h3,h5,h15,core]
  ring

def tailSet (M : ℕ) := (oddSet M).filter fun q => ¬ q ∣ 15

theorem tail_lower (n M : ℕ) (hM : 15 ≤ M) :
    -penalty n ≤ ∑ q ∈ tailSet M, a n q := by
  have hh := sum_filter_add_sum_filter_not (oddSet M) (fun q => q ∣ 15) (a n)
  rw [core_sum n M hM] at hh
  unfold tailSet
  linarith only [hh,sf_odd_bound n M hM]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def angle (n q b : ℕ) := Real.cos (2*π*b*n/q)
def units (q : ℕ) := (Icc 1 (q/4)).filter (fun b => b.Coprime q)
def quarter (q n : ℕ) := ∑ b ∈ units q, angle n q b
def rawQ (q n : ℕ) := ∑ b ∈ Icc 1 (q/4), angle n q b
def quarterTerm (q n : ℕ) := quarter q n / (q.totient:ℝ)^2

variable {q d : ℕ}

theorem indic (hq : 0 < q) (b : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if b.Coprime q then (1:ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_intCast,
    Complex.ofReal_zero,Complex.ofReal_one]
  exact class_split_aux_coprime_indicator q b hq

theorem multiples (hq : 0 < q) (hd : d ∣ q) (n : ℕ) :
    (∑ b ∈ (Icc 1 (q/4)).filter (d ∣ ·), angle n q b) = rawQ (q/d) n := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  have he : q/4/d = q/d/4 := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  unfold rawQ
  symm
  refine sum_bij' (fun a _ => d*a) (fun b _ => b/d) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    rw [← he,Nat.le_div_iff_mul_le hd0,mul_comm] at h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 h1,h2⟩,dvd_mul_right _ _⟩
  · intro b hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    rw [← he]
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h1).1 h2) hd0,
      Nat.div_le_div_right (mem_Icc.mp h1).2⟩
  · exact fun a _ => Nat.mul_div_cancel_left _ hd0
  · exact fun _ hb => Nat.mul_div_cancel' (mem_filter.mp hb).2
  · intro a ha
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hd' : (0:ℝ) < d := by exact_mod_cast hd0
    have hq' : ((q/d:ℕ):ℝ) = (q:ℝ)/d := by
      rw [eq_div_iff hd'.ne']
      exact_mod_cast Nat.div_mul_cancel hd
    unfold angle
    rw [hq',Nat.cast_mul]
    congr 1
    field_simp

theorem quarter_swap (hq : 0 < q) (n : ℕ) :
    quarter q n = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q/d):ℝ) * rawQ d n := by
  calc
    _ = ∑ b ∈ Icc 1 (q/4), ∑ e ∈ q.divisors,
        if e ∣ b then (ArithmeticFunction.moebius e:ℝ)*angle n q b else 0 := by
      unfold quarter units
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      have hh := congrArg (fun t : ℝ => t * angle n q b) (indic hq b)
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using hh.symm
    _ = ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e:ℝ)*rawQ (q/e) n := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_filter,← mul_sum,multiples hq (Nat.dvd_of_mem_divisors he)]
    _ = _ := by
      rw [← Nat.sum_div_divisors q (fun d => (ArithmeticFunction.moebius (q/d):ℝ) * rawQ d n)]
      exact sum_congr rfl fun e he => by rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hq.ne']

theorem c_eq (q n : ℕ) :
    c q n = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q/d):ℝ) *
      (if d ∣ n then (d:ℝ) else 0) := by
  rw [c,sum_filter]
  exact sum_congr rfl fun d _ => by split <;> ring

theorem ram_eq (hq : 0 < q) (n : ℕ) :
    (∑ b ∈ (range q).filter (fun b => b.Coprime q), abelE ((n:ℝ)*b/q)) =
      (c q n:ℂ) := by
  rw [class_split_aux_ramanujan_divisor_formula q n hq,c,sum_filter]
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_intCast,Complex.ofReal_zero]

theorem full_eq (hq : 1 < q) (n : ℕ) :
    (∑ b ∈ (Icc 1 (q-1)).filter (fun b => b.Coprime q), angle n q b) = c q n := by
  have hs : (Icc 1 (q-1)).filter (fun b => b.Coprime q) =
      (range q).filter (fun b => b.Coprime q) := by
    ext b
    simp only [mem_filter,mem_range,mem_Icc]
    by_cases hb : b = 0
    · subst b; simp [hq.ne']
    · omega
  rw [hs,← Complex.ofReal_re (c q n),← ram_eq (by omega : 0 < q) n,Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [abelE,Complex.exp_ofReal_mul_I_re,angle]
  congr 1
  ring

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def lowerHalf (q : ℕ) := (Icc 1 (q/2)).filter (fun b => b.Coprime q)
variable {q n : ℕ}

theorem half_value (hq : 1 < q) (ho : Odd q) (n : ℕ) :
    (∑ b ∈ lowerHalf q, angle n q b) = c q n / 2 := by
  let U := (Icc 1 (q-1)).filter (fun b => b.Coprime q)
  have ho' := Nat.odd_iff.mp ho
  have hs : U.filter (fun b => b ≤ q/2) = lowerHalf q := by
    ext b; simp only [U,lowerHalf,mem_filter,mem_Icc]; omega
  have hu : (∑ b ∈ U.filter (fun b => ¬b ≤ q/2), angle n q b) =
      ∑ b ∈ lowerHalf q, angle n q b := by
    refine sum_bij' (fun b _ => q-b) (fun b _ => q-b) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [U,mem_filter,mem_Icc] at hb
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (Nat.coprime_self_sub_left (by omega)).mpr hb.1.2⟩
    · intro b hb
      simp only [lowerHalf,mem_filter,mem_Icc] at hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (Nat.coprime_self_sub_left (by omega)).mpr hb.2⟩,by omega⟩
    · intro b hb; simp only [U,mem_filter,mem_Icc] at hb; omega
    · intro b hb; simp only [lowerHalf,mem_filter,mem_Icc] at hb; omega
    · intro b hb
      simp only [U,mem_filter,mem_Icc] at hb
      have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      unfold angle
      rw [Nat.cast_sub (show b ≤ q by omega),show 2*π*((q:ℝ)-b)*n/q =
        n*(2*π)-2*π*b*n/q by field_simp, Real.cos_nat_mul_two_pi_sub]
  have hh := sum_filter_add_sum_filter_not U (fun b => b ≤ q/2) (angle n q)
  rw [hs,hu,show (∑ b ∈ U, angle n q b) = c q n from full_eq hq n] at hh
  linarith only [hh]

theorem half_pair (ho : Odd q) (m : ℕ) :
    quarter q (2*m) + quarter (2*q) (2*m) =
      ∑ b ∈ lowerHalf q, angle m q b := by
  have hp := Nat.coprime_two_left.mpr ho
  have he : quarter q (2*m) =
      ∑ b ∈ (lowerHalf q).filter Even, angle m q b := by
    refine sum_bij' (fun b _ => 2*b) (fun b _ => b/2) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hb1,hc⟩ := mem_filter.mp hb
      have := mem_Icc.mp hb1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hp,hc⟩⟩,even_iff_two_dvd.mpr (dvd_mul_right _ _)⟩
    · intro b hb
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      obtain ⟨hb3,hc⟩ := mem_filter.mp hb1
      have := mem_Icc.mp hb3
      have hbb := Nat.mul_div_cancel' (even_iff_two_dvd.mp hb2)
      have hbc : (2*(b/2)).Coprime q := hbb.symm ▸ hc
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(Nat.coprime_mul_iff_left.mp hbc).2⟩
    · intro b _; omega
    · exact fun b hb => Nat.mul_div_cancel' (even_iff_two_dvd.mp (mem_filter.mp hb).2)
    · intro b _; unfold angle; push_cast; congr 1; ring
  have hd : quarter (2*q) (2*m) =
      ∑ b ∈ (lowerHalf q).filter (fun b => ¬Even b), angle m q b := by
    have hu : units (2*q) = (lowerHalf q).filter (fun b => ¬Even b) := by
      ext b
      simp only [units,lowerHalf,mem_filter,mem_Icc,Nat.coprime_mul_iff_right,
        Nat.coprime_two_right,Nat.not_even_iff_odd]
      rw [show 2*q/4=q/2 by omega]; tauto
    rw [quarter,hu]
    refine sum_congr rfl fun b _ => ?_
    unfold angle
    push_cast
    congr 1
    ring
  rw [he,hd,sum_filter_add_sum_filter_not]

theorem paired (hq : 1 < q) (ho : Odd q) (hs : Squarefree q) (he : Even n) :
    quarterTerm q n + quarterTerm (2*q) n = a n q / 2 := by
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  have hp := Nat.coprime_two_left.mpr ho
  have hc : c q (2*m) = c q m := by
    rw [c_eq,c_eq]
    refine sum_congr rfl fun d hd => ?_
    have hdc := hp.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    simp only [hdc.dvd_mul_left]
  rw [quarterTerm,quarterTerm,Nat.totient_mul hp,Nat.totient_two,one_mul,
    ← add_div,half_pair ho,half_value hq ho,a,ite_eq_left hs,hc]
  ring

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory

def arch (k : ℕ) := ∫ t in (0:ℝ)..1/4, Real.cos (2*π*k*t)

theorem int_abs {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ (b-a)*C := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => C)
    hab (Eventually.of_forall (fun t ht => ?_)) (continuous_const.intervalIntegrable _ _)).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact h t ⟨ht.1.le,ht.2⟩
  · rw [intervalIntegral.integral_const,smul_eq_mul]

theorem arch_zero : arch 0 = 1/4 := by simp [arch,intervalIntegral.integral_const,smul_eq_mul]

theorem arch_le (k : ℕ) : |arch k| ≤ 1/4 :=
  (int_abs (by norm_num : (0:ℝ) ≤ 1/4) (fun t _ => Real.abs_cos_le_one _)).trans_eq (by ring)

theorem arch_formula {k : ℕ} (hk : 0 < k) : arch k = Real.sin (π*k/2)/(2*π*k) := by
  unfold arch
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2*π*k ≠ 0),
    integral_cos,mul_zero,Real.sin_zero,sub_zero,smul_eq_mul,
    show 2*π*k*(1/4)=π*k/2 by ring,inv_mul_eq_div]

theorem arch_one : arch 1 = 1/(2*π) := by
  rw [arch_formula (by decide),Nat.cast_one,mul_one,mul_one,Real.sin_pi_div_two]

theorem arch_two : arch 2 = 0 := by
  rw [arch_formula (by decide),Nat.cast_ofNat,show π*2/2=π by ring,Real.sin_pi,zero_div]

theorem arch_decay {k : ℕ} (hk : 0 < k) : |arch k| ≤ 1/(2*π*k) := by
  rw [arch_formula hk,abs_div,abs_of_pos (by positivity : 0 < 2*π*k)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

theorem approx_unit (u : ℝ) (j : ℕ) :
    |Real.cos (u*(1+j)) - ∫ t in (j:ℝ)..↑(j+1:ℕ), Real.cos (u*t)| ≤ |u| := by
  let f := fun _ : ℝ => Real.cos (u*(1+j))
  have hi : (∫ t in (j:ℝ)..↑(j+1:ℕ), f t) = Real.cos (u*(1+j)) := by
    simp [f,intervalIntegral.integral_const,smul_eq_mul]
  have ha : (j:ℝ) ≤ (↑(j+1:ℕ):ℝ) := by simp
  rw [← hi,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun t => Real.cos (u*t)) by fun_prop).intervalIntegrable _ _)]
  have hh := int_abs (f := fun t => f t-Real.cos (u*t)) (C := |u|) ha
  apply le_trans (hh ?_)
  · simp
  · intro t ht
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← mul_sub,abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hb := ht.2
    push_cast at hb
    rw [abs_le]
    constructor <;> linarith [ht.1]

theorem approx_sum (u : ℝ) (K : ℕ) :
    |(∑ j ∈ range K, Real.cos (u*(1+j))) - ∫ t in (0:ℝ)..K, Real.cos (u*t)| ≤ K*|u| := by
  have hi : Continuous (fun t => Real.cos (u*t)) := by fun_prop
  have he := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (n := K) (a := fun j => (j:ℝ)) (fun _ _ => hi.intervalIntegrable _ _)
  rw [Nat.cast_zero] at he
  rw [← he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => approx_unit u j)).trans_eq ?_)
  simp

set_option maxHeartbeats 500000 in
theorem approx_cos {d : ℕ} (hd : 0 < d) (k : ℕ) :
    |rawQ d k - d * arch k| ≤ 8*k+1 := by
  let K := d/4
  let u := 2*π*k/d
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hu : 0 ≤ u := by unfold u; positivity
  have hk0 : (K:ℝ) ≤ (d:ℝ)/4 := by exact_mod_cast (Nat.cast_div_le (m := d) (n := 4) (α := ℝ))
  have hk1 : (d:ℝ)/4 ≤ K+1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ d (show (0:ℕ)<4 by decide)).le
  have hv : (K:ℝ) * |u| ≤ 8*k := by
    rw [abs_of_nonneg hu]
    refine (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ d by linarith) hu).trans ?_
    unfold u
    rw [mul_div_cancel₀ _ hd0.ne']
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg k)]
  have he : rawQ d k = ∑ j ∈ range K, Real.cos (u*(1+j)) := by
    rw [rawQ,show Icc 1 (d/4) = Ico 1 (K+1) by ext; simp [K],sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ => ?_
    unfold angle u
    push_cast
    congr 1
    ring
  have hi : (∫ t in (0:ℝ)..(d:ℝ)/4, Real.cos (u*t)) = d*arch k := by
    have hh := intervalIntegral.integral_comp_div (a := 0) (b := (d:ℝ)/4)
      (fun x => Real.cos (2*π*k*x)) hd0.ne'
    rw [zero_div,show (d:ℝ)/4/d = 1/4 by field_simp,smul_eq_mul] at hh
    have hz (t : ℝ) : u*t = 2*π*k*(t/d) := by unfold u; ring
    simp_rw [hz]
    exact hh
  have hcont : Continuous (fun t => Real.cos (u*t)) := by fun_prop
  rw [he,← hi,← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 K) (hcont.intervalIntegrable K ((d:ℝ)/4)),← sub_sub]
  refine (abs_sub _ _).trans (add_le_add ((approx_sum u K).trans hv) ?_)
  exact (int_abs hk0 (fun t _ => Real.abs_cos_le_one _)).trans (by linarith)

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory

def width (q : ℕ) := 100000 * q.divisors.card^2

variable {q b n : ℕ}

theorem card_pos_q (hq : 0 < q) : 0 < q.divisors.card :=
  Finset.card_pos.mpr ⟨q,Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩⟩

theorem width_pos (hq : 0 < q) : 0 < width q := by
  have := card_pos_q hq
  unfold width
  positivity

theorem width_ev : ∀ᶠ q : ℕ in atTop, 2*(width q)^3 < q := by
  obtain ⟨C,hC,hτ⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1/12) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (4*(100000:ℝ)^6*C^12))] with q hq
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ q) 12
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1:ℝ)/12*(↑(12:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h1
  have h0 : 0 < (q:ℝ) := lt_trans (by positivity) hq
  have h2 : (2*(width q:ℝ)^3)^2 < (q:ℝ)^2 := by
    unfold width
    push_cast
    calc
      _ = 4*(100000:ℝ)^6*(q.divisors.card:ℝ)^12 := by ring
      _ ≤ 4*100000^6*(C^12*q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4*100000^6*C^12*q := by ring
      _ < _ := by rw [sq (q:ℝ)]; exact mul_lt_mul_of_pos_right hq h0
  have hh : (2:ℝ)*(width q:ℝ)^3 < q := by nlinarith only [h0,h2]
  exact_mod_cast hh

theorem width_error (hq : 0 < q) :
    (q.divisors.card:ℝ)*(10*q/width q) ≤ (q.totient:ℝ)/10000 := by
  have h1 := MVTail.ratio_le_card hq
  unfold MVTail.ratio at h1
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hc : 0 < (q.divisors.card:ℝ) := by exact_mod_cast card_pos_q hq
  rw [div_le_iff₀ hφ] at h1
  unfold width
  push_cast
  field_simp
  nlinarith

def closeTo (q n b : ℕ) := n.dist b ≤ width q ∧
  ∃ d ∈ q.divisors, q/d ≤ width q ∧ d ∣ b

theorem close_witness (h : closeTo q n b) :
    ∃ e ≤ width q, 0 < e ∧ q ∣ e*b := by
  obtain ⟨d,hd,he,hb⟩ := h.2
  obtain ⟨hd',hq⟩ := Nat.mem_divisors.mp hd
  refine ⟨q/d,he,Nat.div_pos (Nat.le_of_dvd (by omega) hd') (Nat.pos_of_dvd_of_pos hd' (by omega)),?_⟩
  convert Nat.mul_dvd_mul_left (q/d) hb using 1
  rw [Nat.div_mul_cancel hd']

theorem close_le {a : ℕ} (hq : 2*(width q)^3 < q) (ha : closeTo q n a) (hb : closeTo q n b) :
    b ≤ a := by
  obtain ⟨u,hu,hu0,hu'⟩ := close_witness ha
  obtain ⟨v,hv,hv0,hv'⟩ := close_witness hb
  have he : q ∣ u*v*(b-a) := by
    rw [Nat.mul_sub]
    apply Nat.dvd_sub
    · rw [mul_assoc]; exact dvd_mul_of_dvd_right hv' _
    · rw [mul_comm u v,mul_assoc]; exact dvd_mul_of_dvd_right hu' _
  have hd : b-a ≤ 2*width q := by
    have h1 := ha.1
    have h2 := hb.1
    unfold Nat.dist at h1 h2
    omega
  by_contra! hh
  have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hu0 hv0) (Nat.sub_pos_of_lt hh)) he
  exact (not_lt.mpr (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hd))) (by
    rw [show width q * width q * (2 * width q) = 2 * width q ^ 3 by ring]; exact hq)

theorem closest (hq : 2*(width q)^3 < q) (n : ℕ) :
    ∃ b, n.dist b ≤ width q ∧ ∀ a, closeTo q n a → a = b := by
  by_cases h : ∃ b, closeTo q n b
  · obtain ⟨b,hb⟩ := h
    exact ⟨b,hb.1,fun a ha => le_antisymm (close_le hq hb ha) (close_le hq ha hb)⟩
  · exact ⟨n,by simp,fun a ha => (h ⟨a,ha⟩).elim⟩

theorem dist_cast (n b : ℕ) : (n.dist b:ℝ) = |(n:ℝ)-b| := by
  rcases le_total n b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open OAI.Problem337.RealPhase BinaryRamanujanEuler

variable {q d b n : ℕ}

theorem raw_le (d n : ℕ) : |rawQ d n| ≤ d := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => Real.abs_cos_le_one _)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
  exact_mod_cast (by omega : d/4+1-1 ≤ d)

theorem raw_decay (d n : ℕ) :
    |rawQ d n| * integerDistance ((n:ℝ)/d) ≤ 8 := by
  have he : rawQ d n = (abelK (d/4) ((n:ℝ)/d)).re := by
    rw [rawQ,abelK,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [abelE,Complex.exp_ofReal_mul_I_re,angle]
    congr 1
    ring
  by_cases h : 1 ≤ d/4
  · rw [he]
    refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (integerDistance_nonneg _)).trans ?_
    have hp := MovingArc.periodic 1 (d/4) 1 h (fun _ => 1) (by norm_num) (fun _ => rfl) ((n:ℝ)/d)
    simpa only [abelK,Complex.ofReal_one,one_mul,Nat.cast_one,mul_one] using hp
  · simp [rawQ,show d/4=0 by omega]

theorem raw_period (hd : 0 < d) (h : d ∣ b) (n : ℕ) :
    rawQ d n = rawQ d (n.dist b) := by
  obtain ⟨j,rfl⟩ := h
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  refine sum_congr rfl fun a _ => ?_
  unfold angle
  rw [dist_cast,Nat.cast_mul,← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*π*a*↑n/↑d),
    Real.cos_abs]
  rw [show 2*π*a*|(n:ℝ)-d*j|/d=2*π*a/d*|(n:ℝ)-d*j| by ring,← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*π*a/↑d),
      ← abs_mul,Real.cos_abs]
  rw [show 2*π*a/↑d*((n:ℝ)-↑d*↑j) = 2*π*a*↑n/↑d-↑(a*j:ℕ)*(2*π) by
        push_cast; field_simp,Real.cos_sub_nat_mul_two_pi]

theorem far_decay (hq : 0 < q) (hd : d ∈ q.divisors)
    (h : q/d ≤ width q) (hu : ∀ a, closeTo q n a → a = b) (hb : ¬ d ∣ b) :
    |rawQ d n| ≤ 8*q/width q := by
  have hd' := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_dvd_of_pos hd' hq
  have hd1 : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hw : 0 < (width q:ℝ) := by exact_mod_cast width_pos hq
  let z := round ((n:ℝ)/d)
  have hr : |(n:ℝ)/d-(z:ℝ)| ≤ 1/2 := abs_sub_round _
  have h1 : 0 ≤ (z:ℤ) := by
    have ha : (-1:ℝ) < z := by linarith [(abs_le.mp hr).2,show 0 ≤ (n:ℝ)/d by positivity]
    have : (-1:ℤ) < z := by exact_mod_cast ha
    omega
  have hh : width q < n.dist (d*z.toNat) := by
    by_contra! hle
    have he := hu (d*z.toNat) ⟨hle,d,hd,h,dvd_mul_right _ _⟩
    exact hb (he ▸ dvd_mul_right d z.toNat)
  have hi : (width q:ℝ) ≤ integerDistance ((n:ℝ)/d) * d := by
    have hz : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1
    have hs : (width q:ℝ) ≤ (n.dist (d*z.toNat):ℝ) := by exact_mod_cast hh.le
    rw [dist_cast,Nat.cast_mul,hz] at hs
    change _ ≤ |(n:ℝ)/d-z| * d
    rwa [← abs_of_pos hd1,← abs_mul,abs_of_pos hd1,sub_mul,div_mul_cancel₀ _ hd1.ne',mul_comm (z:ℝ)]
  rw [le_div_iff₀ hw]
  refine (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (raw_decay d n) hd1.le).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_dvd hq hd') (by norm_num))

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def peak (n b : ℕ) : ℝ := if b = n then 0 else arch (n.dist b)
def spike (d n : ℕ) : ℝ := if d ∣ n then (d:ℝ) else 0

variable {q b n d : ℕ}

theorem peak_le (n b : ℕ) : |peak n b| ≤ 1/4 := by
  unfold peak
  split
  · norm_num
  · exact arch_le _

theorem spike_le (d n : ℕ) : |spike d n| ≤ d := by
  unfold spike
  split <;> simp

theorem small_err (n b d : ℕ) :
    |rawQ d n - spike d n/4 - spike d b * peak n b| ≤ 10*d := by
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [raw_le d n,spike_le d n,
    mul_le_mul (spike_le d b) (peak_le n b) (abs_nonneg _) (Nat.cast_nonneg _),show (0:ℝ) ≤ d by positivity]

theorem near_err (hq : 2*width q^3 < q) (hd : d ∈ q.divisors)
    (h : q/d ≤ width q) (hb : n.dist b ≤ width q) (hu : ∀ a, closeTo q n a → a = b) :
    |rawQ d n - spike d n/4 - spike d b * peak n b| ≤ 10*q/width q := by
  have hq0 : 0 < q := by omega
  have hw0 := width_pos hq0
  have hw : 0 < (width q:ℝ) := by exact_mod_cast hw0
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq0
  have hbn (hnd : d ∣ n) : n = b := hu n ⟨by simp,d,hd,h,hnd⟩
  by_cases hdb : d ∣ b
  · have he : spike d n/4 + spike d b * peak n b = d*arch (n.dist b) := by
      by_cases he : b = n
      · subst b
        simp [spike,peak,hdb,arch_zero]; ring
      · have hdn : ¬d ∣ n := fun hh => he (hbn hh).symm
        simp [spike,peak,hdb,hdn,he]
    rw [← sub_add_eq_sub_sub,he,raw_period hd0 hdb]
    refine (approx_cos hd0 _).trans ?_
    rw [le_div_iff₀ hw]
    have hq' : 2*(width q:ℝ)^3 < q := by exact_mod_cast hq
    have hw' : 1 ≤ (width q:ℝ) := by exact_mod_cast hw0
    have hb' : (n.dist b:ℝ) ≤ width q := by exact_mod_cast hb
    have h3 := pow_le_pow_right₀ hw' (by decide : 2 ≤ 3)
    nlinarith only [hw,hw',hb',hq',h3,mul_le_mul_of_nonneg_right hb' hw.le]
  · have hdn : ¬d ∣ n := fun hh => hdb ((hbn hh) ▸ hh)
    simp only [spike,ite_eq_right hdb,ite_eq_right hdn,zero_div,zero_mul,sub_zero]
    exact (far_decay hq0 hd h hu hdb).trans (div_le_div_of_nonneg_right (by linarith) hw.le)

theorem uniform_err (hq : 2*width q^3 < q) (hd : d ∈ q.divisors)
    (hb : n.dist b ≤ width q) (hu : ∀ a, closeTo q n a → a = b) :
    |rawQ d n - spike d n/4 - spike d b * peak n b| ≤ 10*q/width q := by
  by_cases h : q/d ≤ width q
  · exact near_err hq hd h hb hu
  have hw : 0 < (width q:ℝ) := by exact_mod_cast width_pos (by omega : 0 < q)
  have ht : d * width q ≤ q :=
    (Nat.mul_le_mul_left _ (not_le.mp h).le).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
  refine (small_err n b d).trans ?_
  rw [le_div_iff₀ hw,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num)

theorem peak_approx (hq : 2*width q^3 < q) (n : ℕ) :
    ∃ b, |quarter q n - c q n/4 - c q b*peak n b| ≤ (q.totient:ℝ)/10000 := by
  have hq0 : 0 < q := by omega
  obtain ⟨b,hb,hu⟩ := closest hq n
  refine ⟨b,?_⟩
  rw [quarter_swap hq0,c_eq,c_eq,sum_div,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (width_error hq0))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [mul_div_assoc,mul_assoc (ArithmeticFunction.moebius (q/d):ℝ) _ (peak n b),
    ← mul_sub,← mul_sub,abs_mul]
  have hm : |(ArithmeticFunction.moebius (q/d):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q/d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (uniform_err hq hd hb hu)

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def cf (b p : ℕ) : ℝ := if p ∣ b then 1 else -(1/((p:ℝ)-1))
def rc (q b : ℕ) := c q b / (q.totient:ℝ)
variable {q p b : ℕ}

theorem rc_prod (h : Squarefree q) (b : ℕ) :
    rc q b = ∏ p ∈ q.primeFactors, cf b p := by
  have hφ : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree h,
      Nat.div_self (Nat.pos_of_ne_zero h.ne_zero),one_mul,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
  have h0 : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h.ne_zero)
  have he : rc q b = a b q * q.totient := by rw [rc,a,ite_eq_left h]; field_simp
  rw [he,factor b h,hφ,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hh := Nat.prime_of_mem_primeFactors hp
  have hp0 : 1 < (p:ℝ) := by exact_mod_cast hh.one_lt
  rw [W,ite_eq_left hh,cf]
  split <;> field_simp; ring

theorem cf_le (hp : p.Prime) (b : ℕ) : |cf b p| ≤ 1 := by
  have h1 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [cf]
  split
  · simp
  · have h0 : 0 < (p:ℝ)-1 := by linarith
    rw [abs_neg,abs_of_pos (by positivity),div_le_iff₀ h0]
    linarith

theorem abs_prod_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b : ℕ) :
    |∏ p ∈ s, cf b p| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp => cf_le (hs p hp) b)

theorem rc_le (h : Squarefree q) (b : ℕ) : |rc q b| ≤ 1 := by
  rw [rc_prod h]
  exact abs_prod_le _ (fun _ => Nat.prime_of_mem_primeFactors) _

theorem rc_factor_le (h : Squarefree q) (hp : p ∈ q.primeFactors) (hb : ¬p ∣ b) :
    |rc q b| ≤ 1/((p:ℝ)-1) := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [rc_prod h,← prod_erase_mul _ _ hp,abs_mul,cf,ite_eq_right hb,abs_neg,abs_of_pos (by positivity : (0:ℝ)<1/(p-1))]
  exact mul_le_of_le_one_left (by positivity)
    (abs_prod_le _ (fun _ hj => Nat.prime_of_mem_primeFactors (mem_erase.mp hj).2) _)

theorem rc_low (h : Squarefree q) (b : ℕ) {v : ℝ} (hv : 0 < v)
    (hp : ∀ p ∈ q.primeFactors, v+1 ≤ (p:ℝ)) : -(1/v) ≤ rc q b := by
  by_cases ha : ∀ p ∈ q.primeFactors, p ∣ b
  · rw [rc_prod h,prod_eq_one (fun p hh => by rw [cf,ite_eq_left (ha p hh)])]
    exact le_trans (neg_nonpos.mpr (by positivity)) zero_le_one
  · push Not at ha
    obtain ⟨p,hp',hb⟩ := ha
    exact (abs_le.mp ((rc_factor_le h hp' hb).trans
      (one_div_le_one_div_of_le hv (by linarith [hp p hp'])))).1

theorem rc_odd (h : Squarefree q) (ho : Odd q) (b : ℕ) : -(1/2) ≤ rc q b := by
  apply rc_low h b (by norm_num)
  intro p hp
  have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  exact_mod_cast (by omega : 2 + 1 ≤ p)

theorem rc_good (h : Squarefree q) (ho : Odd q) (h3 : ¬ 3 ∣ q) (b : ℕ) : -(1/4) ≤ rc q b := by
  apply rc_low h b (by norm_num)
  intro p hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  have h2 := Nat.not_even_iff_odd.mpr ho
  have he : ¬2 ∣ p := fun hh => h2 (even_iff_two_dvd.mpr (hh.trans hpq))
  have hn : p ≠ 3 := fun hh => h3 (hh ▸ hpq)
  have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
  exact_mod_cast (by omega : 4 + 1 ≤ p)

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def tax (n q : ℕ) : ℝ :=
  if 5 ∣ n then if 5 ∣ q then 400/10000 else if 3 ∣ q then 798/10000 else 532/10000
  else 798/10000
variable {q b n k : ℕ}

theorem tax_min (n q : ℕ) : 400/10000 ≤ tax n q := by
  unfold tax; split_ifs <;> norm_num

theorem rc5 (h : Squarefree q) (h5 : 5 ∣ n) (hq5 : 5 ∣ q)
    (hk : n.dist b = 1 ∨ n.dist b = 3) : |rc q b| ≤ 1/4 := by
  have hb : ¬ 5 ∣ b := by unfold Nat.dist at hk; omega
  have hp : 5 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hq5,h.ne_zero⟩
  convert rc_factor_le h hp hb using 1
  norm_num

theorem one_bound (h : Squarefree q) (ho : Odd q) (hk : n.dist b = 1) :
    1/10000 - tax n q ≤ rc q b * arch 1 := by
  have h1 : 1/(2*π) ≤ 1594/10000 := by
    rw [div_le_iff₀ (by positivity : 0<2*π)]; linarith only [Real.pi_gt_d2]
  have h2 : 0 ≤ 1/(2*π) := by positivity
  have h3 := mul_le_mul_of_nonneg_right (rc_odd h ho b) h2
  rw [arch_one]
  by_cases hn : 5 ∣ n
  · by_cases hq5 : 5 ∣ q
    · have hh := mul_le_mul_of_nonneg_right (abs_le.mp (rc5 h hn hq5 (Or.inl hk))).1 h2
      rw [tax,ite_eq_left hn,ite_eq_left hq5]
      linarith only [h1,hh]
    · rw [tax,ite_eq_left hn,ite_eq_right hq5]
      split
      · linarith only [h1,h3]
      · rename_i hq3
        linarith only [h1,mul_le_mul_of_nonneg_right (rc_good h ho hq3 b) h2]
  · rw [tax,ite_eq_right hn]
    linarith only [h1,h3]

theorem three_bound (h : Squarefree q) (hk : n.dist b = 3) :
    1/10000 - tax n q ≤ rc q b * arch 3 := by
  have h1 : |arch 3| ≤ 531/10000 := by
    refine (arch_decay (by decide : 0 < 3)).trans ?_
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*π*↑(3:ℕ))]
    push_cast; linarith only [Real.pi_gt_d2]
  have hh : |rc q b * arch 3| ≤ tax n q - 1/10000 := by
    rw [abs_mul]
    by_cases ha : 5 ∣ n ∧ 5 ∣ q
    · refine (mul_le_mul (rc5 h ha.1 ha.2 (Or.inr hk)) h1 (abs_nonneg _) (by norm_num)).trans ?_
      linarith only [tax_min n q]
    · refine (mul_le_mul (rc_le h b) h1 (abs_nonneg _) zero_le_one).trans ?_
      unfold tax; split_ifs <;> norm_num
      tauto
  linarith only [(abs_le.mp hh).1]

theorem peak_low (h : Squarefree q) (ho : Odd q) (n b : ℕ) :
    1/10000 - tax n q ≤ rc q b * peak n b := by
  rw [peak]
  split
  · rw [mul_zero]; linarith [tax_min n q]
  · rename_i hb
    by_cases hh : 4 ≤ n.dist b
    · have h1 : |arch (n.dist b)| ≤ 399/10000 := by
        refine (arch_decay (show 0 < n.dist b by omega)).trans ?_
        have h4 : 4 ≤ (n.dist b:ℝ) := by exact_mod_cast hh
        rw [div_le_iff₀ (by positivity : 0 < 2*π*(n.dist b:ℝ))]
        nlinarith only [Real.pi_gt_d2,h4]
      have he : |rc q b * arch (n.dist b)| ≤ 399/10000 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (rc_le h b)).trans h1
      linarith only [(abs_le.mp he).1,tax_min n q]
    · have hk : n.dist b = 1 ∨ n.dist b = 2 ∨ n.dist b = 3 := by unfold Nat.dist at *; omega
      rcases hk with hk|hk|hk
      · rw [hk]; exact one_bound h ho hk
      · rw [hk,arch_two,mul_zero]; linarith [tax_min n q]
      · rw [hk]; exact three_bound h hk

theorem quarter_lower (hq : 2*width q^3 < q) (h : Squarefree q) (ho : Odd q) (n : ℕ) :
    a n q/4 - tax n q / (q.totient:ℝ) ≤ quarterTerm q n := by
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  obtain ⟨b,hb⟩ := peak_approx hq n
  have hh := peak_low h ho n b
  rw [rc,div_mul_eq_mul_div,le_div_iff₀ hφ] at hh
  rw [a,ite_eq_left h,quarterTerm]
  field_simp
  linarith only [hh,(abs_le.mp hb).1]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory ArithmeticFunction

def scale : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n ∧ n.Coprime 30 then (n:ℝ)/n.totient else 0,by simp⟩

def diff := scale * (moebius : ArithmeticFunction ℝ)

def localH : ArithmeticFunction ℝ :=
  ⟨fun n => diff n / (n:ℝ),by simp⟩

theorem scale_eval (n : ℕ) : scale n =
    if Squarefree n ∧ n.Coprime 30 then (n:ℝ)/n.totient else 0 := rfl

theorem scale_mult : scale.IsMultiplicative := by
  constructor
  · simp [scale_eval]
  intro m n h
  simp only [scale_eval,Nat.squarefree_mul h,Nat.coprime_mul_iff_left,Nat.totient_mul h,Nat.cast_mul]
  by_cases hm : Squarefree m ∧ m.Coprime 30
  · by_cases hn : Squarefree n ∧ n.Coprime 30
    · rw [ite_eq_left (show (Squarefree m ∧ Squarefree n) ∧ m.Coprime 30 ∧ n.Coprime 30 from
        ⟨⟨hm.1,hn.1⟩,hm.2,hn.2⟩),ite_eq_left hm,ite_eq_left hn]
      ring
    · have ha : ¬ ((Squarefree m ∧ Squarefree n) ∧ m.Coprime 30 ∧ n.Coprime 30) :=
        fun hh => hn ⟨hh.1.2,hh.2.2⟩
      rw [ite_eq_right ha,ite_eq_right hn,mul_zero]
  · have ha : ¬ ((Squarefree m ∧ Squarefree n) ∧ m.Coprime 30 ∧ n.Coprime 30) :=
      fun hh => hm ⟨hh.1.1,hh.2.1⟩
    rw [ite_eq_right ha,ite_eq_right hm,zero_mul]

theorem diff_mult : diff.IsMultiplicative := scale_mult.mul isMultiplicative_moebius.intCast

theorem localH_eval (n : ℕ) : localH n = diff n / (n:ℝ) := rfl

theorem localH_mult : localH.IsMultiplicative := by
  constructor
  · simp [localH_eval,diff_mult.1]
  intro m n h
  simp only [localH_eval,diff_mult.2 h,Nat.cast_mul]
  ring

theorem diff_sum (n : ℕ) : ∑ d ∈ n.divisors, diff d = scale n := by
  rw [← coe_mul_zeta_apply,diff,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

variable {p : ℕ}

theorem diff_pow (hp : p.Prime) (k : ℕ) :
    diff (p^(k+1)) = scale (p^(k+1)) - scale (p^k) := by
  rw [← diff_sum,← diff_sum,Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,
    sum_range_succ]
  ring

theorem scale_zero (hp : p.Prime) (k : ℕ) : scale (p^(k+2)) = 0 := by
  have hs : ¬ Squarefree (p^(k+2)) := by
    intro h
    have h1 : p*p ∣ p^(k+2) := by rw [← sq]; exact pow_dvd_pow _ (by omega)
    exact (Nat.prime_iff.mp hp).not_isUnit (h p h1)
  simp [scale_eval,hs]

theorem localH_zero (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) : localH (p^k) = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2+1 := ⟨k-3,by omega⟩
  rw [localH_eval,diff_pow hp,show j+2+1=j+1+2 by omega,scale_zero hp,scale_zero hp,sub_zero,zero_div]

theorem scale_p (hp : p.Prime) :
    scale p = if p ∣ 30 then 0 else (p:ℝ)/((p:ℝ)-1) := by
  simp only [scale_eval,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
    hp.coprime_iff_not_dvd, and_iff_right hp.squarefree,ite_not]

theorem localH_p (hp : p.Prime) :
    localH p = if p ∣ 30 then -(1/(p:ℝ)) else 1/((p:ℝ)*(p-1)) := by
  have ht : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hh := diff_pow hp 0
  rw [pow_zero,pow_one,scale_mult.1,scale_p hp] at hh
  rw [localH_eval,hh]
  split <;> field_simp <;> ring

theorem localH_pp (hp : p.Prime) :
    localH (p^2) = if p ∣ 30 then 0 else -(1/((p:ℝ)*(p-1))) := by
  have ht : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [localH_eval,diff_pow hp 1,pow_one,scale_p hp,scale_zero hp 0,Nat.cast_pow]
  split <;> field_simp <;> ring

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory ArithmeticFunction
open scoped Topology
variable {p : ℕ}

theorem local_tsum (hp : p.Prime) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑' k : ℕ, g (localH (p^k))) = g 1 + g (localH p) + g (localH (p^2)) := by
  rw [tsum_eq_sum (s := range 3) (fun k hk => by
    rw [localH_zero hp (le_of_not_gt (mt mem_range.mpr hk)),hg])]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,localH_mult.1]

theorem local_norm_bound (hp : p.Prime) :
    (∑' k : ℕ, ‖localH (p^k)‖) ≤ Real.exp (30*(1/(p:ℝ)^2)) := by
  rw [local_tsum hp (fun x => ‖x‖) norm_zero,localH_p hp,localH_pp hp]
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ)-1 := by linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  simp only [Real.norm_eq_abs,abs_one]
  split
  · rename_i hd
    have h30 : (p:ℝ) ≤ 30 := by exact_mod_cast Nat.le_of_dvd (by decide) hd
    rw [abs_neg,abs_of_pos (by positivity),abs_zero]
    field_simp
    linarith
  · rw [abs_neg,abs_of_pos (by positivity)]
    field_simp
    linarith

theorem norm_products (m : ℕ) :
    (∏ p ∈ m.primesBelow, ∑' k : ℕ, ‖localH (p^k)‖) ≤ Real.exp (30*(π^2/6)) := by
  have hs := hasSum_zeta_two.summable.sum_le_tsum m.primesBelow (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at hs
  refine (prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _))
    (fun p hp => local_norm_bound (Nat.mem_primesBelow.mp hp).2)).trans ?_
  rw [← Real.exp_sum,← mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by norm_num))

theorem localH_summable : Summable (fun q => ‖localH q‖) := by
  refine summable_of_sum_range_le (c := Real.exp (30*(π^2/6))) (fun _ => norm_nonneg _) fun m => ?_
  let f : ℕ → ℝ := fun q => ‖localH q‖
  have hf : f 1 = 1 := by simp [f,localH_mult.1]
  have hm : ∀ {a b : ℕ}, a.Coprime b → f (a*b) = f a*f b := by
    intro a b h; rw [show f (a*b) = ‖localH (a*b)‖ from rfl,localH_mult.2 h,norm_mul]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖) := by
    intro p hp
    refine summable_of_ne_finset_zero (s := range 3) fun k hk => ?_
    simp [f,localH_zero hp (le_of_not_gt (mt mem_range.mpr hk))]
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf hm hsum m).2
  have hs : Summable (m.smoothNumbers.indicator f) :=
    summable_subtype_iff_indicator.mp hh.summable
  have he : ∑' q : ℕ, m.smoothNumbers.indicator f q =
      ∏ p ∈ m.primesBelow, ∑' k : ℕ, f (p^k) := by
    rw [← tsum_subtype m.smoothNumbers f]; exact hh.tsum_eq
  refine le_trans ?_ (norm_products m)
  change (∑ q ∈ range m, f q) ≤ ∏ p ∈ m.primesBelow, ∑' k : ℕ, f (p^k)
  rw [← he]
  refine le_trans ?_ (hs.sum_le_tsum (range m) (fun q _ => ?_))
  · refine sum_le_sum fun q hq => ?_
    by_cases h : q = 0
    · subst q; simp [Set.indicator,f]
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h) (mem_range.mp hq))]
  · exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem local_value (hp : p.Prime) : (∑' k : ℕ, localH (p^k)) =
    if p ∣ 30 then 1-1/(p:ℝ) else 1 := by
  have he := local_tsum hp id rfl
  simp only [id_eq,localH_p hp,localH_pp hp] at he
  rw [he]
  split <;> ring

theorem prod_value (m : ℕ) (hm : 6 ≤ m) :
    (∏ p ∈ m.primesBelow, ∑' k : ℕ, localH (p^k)) = 8/30 := by
  have hi : ({2,3,5} : Finset ℕ) ⊆ m.primesBelow := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> rw [Nat.mem_primesBelow] <;> exact ⟨by omega,by decide⟩
  rw [← prod_subset hi]
  · simp [local_value (by decide : Nat.Prime 2),local_value (by decide : Nat.Prime 3),
      local_value (by decide : Nat.Prime 5)]
    norm_num
  · intro p hp hn
    have hpp := (Nat.mem_primesBelow.mp hp).2
    have hd : ¬p ∣ 30 := by
      intro h
      rw [show (30:ℕ)=2*3*5 by decide,hpp.dvd_mul,hpp.dvd_mul] at h
      simp only [mem_insert,mem_singleton] at hn
      have hh := hpp.two_le
      rcases h with (h|h)|h
      · have := Nat.le_of_dvd (by decide) h; omega
      · have := Nat.le_of_dvd (by decide) h; omega
      · have := Nat.le_of_dvd (by decide) h
        interval_cases p <;> norm_num at *
    rw [local_value hpp,ite_eq_right hd]

theorem localH_tsum : ∑' q, localH q = 8/30 := by
  have hh := localH_mult.eulerProduct localH_summable
  refine tendsto_nhds_unique hh (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 6] with m hm
  exact (prod_value m hm).symm

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open scoped Topology

def dyad (m : ℕ) := (harmonic m:ℝ) - harmonic (m/2)

theorem harmonic_cast (m : ℕ) :
    (harmonic m:ℝ) = ∑ j ∈ Icc 1 m, 1/(j:ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem dyad_sum (m : ℕ) : dyad m = ∑ j ∈ Ioc (m/2) m, 1/(j:ℝ) := by
  rw [dyad,harmonic_cast,harmonic_cast,sub_eq_iff_eq_add,add_comm]
  simp_rw [show ∀ t : ℕ, Icc 1 t = Ioc 0 t from fun t => by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)).symm

theorem dyad_bound (m : ℕ) : |dyad m| ≤ 2 := by
  rw [dyad_sum,abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  refine (sum_le_sum (g := fun _ => 1/((↑(m/2:ℕ):ℝ)+1))
    (fun j hj => one_div_le_one_div_of_le (by positivity) ?_)).trans ?_
  · exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp hj).1
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact_mod_cast (by omega : m-m/2 ≤ 2*(m/2+1))

theorem div_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => m/d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*d)] with m hm
  exact (Nat.le_div_iff_mul_le hd).mpr hm

theorem dyad_limit : Tendsto dyad atTop (𝓝 (Real.log 2)) := by
  have ht := div_limit (show 0 < 2 by decide)
  have ha := (Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log_add_one.comp ht)).add_const (Real.log 2)
  have hb := (Real.tendsto_harmonic_sub_log_add_one.sub
    (Real.tendsto_harmonic_sub_log.comp ht)).add_const (Real.log 2)
  rw [sub_self,zero_add] at ha hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ha ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have h : 0 < (↑(m/2:ℕ):ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
    have he : 2*(↑(m/2:ℕ):ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (by omega : 2*(m/2) ≤ m+1)
    have hh := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by norm_num) h.ne'] at hh
    simp only [Function.comp_apply,dyad]
    linarith only [hh]
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have he : (m:ℝ) ≤ 2*((↑(m/2:ℕ):ℝ)+1) := by exact_mod_cast (by omega : m ≤ 2*(m/2+1))
    have hh := Real.log_le_log h he
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    simp only [Function.comp_apply,dyad]
    linarith only [hh]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory ArithmeticFunction
open scoped Topology

def grain (q : ℕ) : ℝ := scale q / q
def cleanSet (m : ℕ) := (Ioc (m/2) m).filter (fun q => Squarefree q ∧ q.Coprime 30)
def harmonicTerm (m d : ℕ) := localH d * (harmonic (m/d):ℝ)

theorem grain_eval (q : ℕ) :
    grain q = if Squarefree q ∧ q.Coprime 30 then 1/(q.totient:ℝ) else 0 := by
  rw [grain,scale_eval]
  split
  · rename_i h
    have h0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.1.ne_zero
    field_simp
  · rw [zero_div]

theorem harmonic_zero_off (m d : ℕ) (h : d ∉ Icc 1 m) : harmonicTerm m d = 0 := by
  by_cases hd : d = 0
  · simp [harmonicTerm,hd]
  · rw [mem_Icc] at h
    simp [harmonicTerm,Nat.div_eq_of_lt (by omega : m < d)]

theorem grain_prefix (m : ℕ) :
    (∑ q ∈ Icc 1 m, grain q) = ∑' d, harmonicTerm m d := by
  simp only [grain,← diff_sum,sum_div]
  rw [VaryVaughan.div_sum m (fun q d => diff d / (q:ℝ)),tsum_eq_sum (harmonic_zero_off m)]
  refine sum_congr rfl fun d _ => ?_
  rw [harmonicTerm,harmonic_cast,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul,localH_eval]
  ring

theorem mass_formula (m : ℕ) :
    (∑ q ∈ cleanSet m, 1/(q.totient:ℝ)) = ∑' d, localH d * dyad (m/d) := by
  have he : (∑ q ∈ cleanSet m, 1/(q.totient:ℝ)) = ∑ q ∈ Ioc (m/2) m, grain q := by
    rw [cleanSet,sum_filter]
    exact sum_congr rfl fun q _ => (grain_eval q).symm
  have hs (a : ℕ) : Summable (harmonicTerm a) := summable_of_ne_finset_zero (harmonic_zero_off a)
  have hi : ∀ t : ℕ, Icc 1 t = Ioc 0 t := fun t => by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
  rw [he,← add_sub_cancel_left (∑ q ∈ Ioc 0 (m/2), grain q) (∑ q ∈ Ioc (m/2) m, grain q),
    sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _),← hi,← hi,grain_prefix,grain_prefix,
    ← (hs _).tsum_sub (hs _)]
  refine tsum_congr fun d => ?_
  rw [harmonicTerm,harmonicTerm,dyad,mul_sub,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d 2]

theorem mass_tendsto :
    Tendsto (fun m => ∑ q ∈ cleanSet m, 1/(q.totient:ℝ)) atTop (𝓝 (8/30 * Real.log 2)) := by
  have hs := localH_summable.mul_right 2
  have hl : Tendsto (fun m => ∑' d, localH d * dyad (m/d)) atTop
      (𝓝 (∑' d, localH d * Real.log 2)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun m d => localH d * dyad (m/d)) hs ?_ ?_
    · intro d
      by_cases hd : d = 0
      · simp [hd]
      · exact (dyad_limit.comp (div_limit (Nat.pos_of_ne_zero hd))).const_mul _
    · exact Eventually.of_forall fun m d => by
        rw [norm_mul,Real.norm_eq_abs (dyad _)]
        exact mul_le_mul_of_nonneg_left (dyad_bound _) (norm_nonneg _)
  rw [tsum_mul_right,localH_tsum] at hl
  simp_rw [mass_formula]
  exact hl

theorem mass_ev : ∀ᶠ m : ℕ in atTop, ∑ q ∈ cleanSet m, 1/(q.totient:ℝ) ≤ 1851/10000 := by
  have hh : 8/30 * Real.log 2 < 1851/10000 := by linarith only [Real.log_two_lt_d9]
  exact mass_tendsto.eventually (ge_mem_nhds hh)

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def lastSet (m : ℕ) := (tailSet m).filter (fun q => m/2 < q)
def cost (n q : ℕ) : ℝ := tax n q / q.totient

variable {q m j : ℕ}

theorem mem_last : q ∈ lastSet m ↔
    ((1 ≤ q ∧ q ≤ m) ∧ Squarefree q ∧ Odd q) ∧ ¬ q ∣ 15 ∧ m/2 < q := by
  simp only [lastSet,tailSet,mem_filter,mem_odds]; tauto

theorem gcd15_mem (q : ℕ) : q.gcd 15 ∈ ({1,3,5,15} : Finset ℕ) := by
  have h := Nat.gcd_dvd_right q 15
  generalize q.gcd 15 = j at *
  have hh := Nat.le_of_dvd (by decide) h
  interval_cases j <;> norm_num at *

theorem in_clean (h : q ∈ lastSet m) (he : q.gcd 15 = j) :
    q/j ∈ cleanSet (m/j) := by
  obtain ⟨⟨⟨hq,hqm⟩,hs,ho⟩,_,hl⟩ := mem_last.mp h
  subst j
  let r := q.gcd 15
  have hr : 0 < r := Nat.gcd_pos_of_pos_right q (by decide)
  have ha : q/r*r = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q 15)
  have hb : Squarefree (q/r*r) := ha.symm ▸ hs
  have hc : (q/r).Coprime 15 := by
    have h1 := Nat.coprime_of_squarefree_mul hb
    have h2 := Nat.coprime_div_gcd_div_gcd hr
    have hh := Nat.coprime_mul_iff_right.mpr ⟨h1,h2⟩
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right q 15)] at hh
  have h2 : (q/r).Coprime 2 := Nat.coprime_two_right.mpr
    (ho.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hqm⟩,
    hb.of_mul_left,(Nat.coprime_mul_iff_right (m := 2) (n := 15)).mpr ⟨h2,hc⟩⟩
  change m/r/2 < q/r
  rw [Nat.div_div_eq_div_mul,mul_comm r,← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul hr,ha]
  exact hl

theorem cost_nn (n q : ℕ) : 0 ≤ cost n q :=
  div_nonneg (le_trans (by norm_num) (tax_min n q)) (Nat.cast_nonneg _)

theorem cost_gcd (hq : Squarefree q) (n : ℕ) (he : q.gcd 15 = j) :
    cost n q = cost n j * (1/(↑(q/j:ℕ).totient:ℝ)) := by
  subst j
  have he (p : ℕ) (hp : p ∣ 15) : p ∣ q.gcd 15 ↔ p ∣ q :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left _ _),fun h => Nat.dvd_gcd h hp⟩
  have htax : tax n (q.gcd 15) = tax n q := by
    simp only [tax,he 5 (by decide),he 3 (by decide)]
  have hh : (q.gcd 15)*(q/q.gcd 15) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q 15)
  have hsf : Squarefree (q.gcd 15 * (q/q.gcd 15)) := by rw [hh]; exact hq
  have hφ := Nat.totient_mul (Nat.coprime_of_squarefree_mul hsf)
  rw [hh] at hφ
  rw [cost,cost,htax,hφ,Nat.cast_mul]
  ring

theorem fiber_bound (m n j : ℕ) :
    (∑ q ∈ (lastSet m).filter (fun q => q.gcd 15 = j), cost n q) ≤
      cost n j * ∑ d ∈ cleanSet (m/j), 1/(d.totient:ℝ) := by
  rw [mul_sum]
  have hdiv (q : ℕ) (hq : q ∈ (lastSet m).filter (fun q => q.gcd 15 = j)) :
      q/j*j=q := Nat.div_mul_cancel (by rw [← (mem_filter.mp hq).2]; exact Nat.gcd_dvd_left _ _)
  refine sum_le_sum_of_injOn (fun q => q/j) ?_ ?_ ?_ ?_
  · intro q hq b hb hh
    exact (hdiv q hq).symm.trans ((congrArg (fun x => x*j) hh).trans (hdiv b hb))
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact in_clean (mem_filter.mp hq).1 (mem_filter.mp hq).2
  · intro q hq
    exact (cost_gcd (mem_last.mp (mem_filter.mp hq).1).1.2.1 n (mem_filter.mp hq).2).le
  · exact fun _ _ _ => mul_nonneg (cost_nn n j) (by positivity)

theorem budget (n : ℕ) :
    (∑ j ∈ ({1,3,5,15} : Finset ℕ), cost n j * (1851/10000)) + penalty n/2 ≤ 796/10000 := by
  have h15 : Nat.totient 15 = 8 := by decide
  by_cases h : 5 ∣ n <;>
    norm_num [cost,tax,h,penalty,h15,Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 5)]

theorem cost_ev : ∀ᶠ m : ℕ in atTop, ∀ n, (∑ q ∈ lastSet m, cost n q) + penalty n/2 ≤ 796/10000 := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 mass_ev
  filter_upwards [eventually_ge_atTop (x*15)] with m hm n
  rw [← sum_fiberwise_of_maps_to (s := lastSet m) (g := fun q => q.gcd 15) (fun q _ => gcd15_mem q)]
  refine le_trans (add_le_add_left (sum_le_sum ?_) _) (budget n)
  intro j hj
  have hs : 0 < j ∧ j ≤ 15 := by
    simp only [mem_insert,mem_singleton] at hj
    omega
  exact (fiber_bound m n j).trans (mul_le_mul_of_nonneg_left (hx _ ((Nat.le_div_iff_mul_le hs.1).mpr
    ((Nat.mul_le_mul_left x hs.2).trans hm))) (cost_nn n j))

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory
open BinaryRamanujanEuler

def activeSet (m : ℕ) := (Icc 1 m).filter (fun q => Squarefree q ∧ ¬q ∣ 30)
def fullTail (m n : ℕ) : ℝ := ∑ q ∈ activeSet m, quarterTerm q n
variable {q m n : ℕ}

theorem mem_active : q ∈ activeSet m ↔ (1 ≤ q ∧ q ≤ m) ∧ Squarefree q ∧ ¬q ∣ 30 := by
  simp only [activeSet,mem_filter,mem_Icc]

theorem mem_tail : q ∈ tailSet m ↔ ((1 ≤ q ∧ q ≤ m) ∧ Squarefree q ∧ Odd q) ∧ ¬q ∣ 15 := by
  simp only [tailSet,mem_filter,mem_odds]

theorem active_odd (m : ℕ) : (activeSet m).filter Odd = tailSet m := by
  ext q
  rw [mem_filter,mem_active,mem_tail]
  by_cases ho : Odd q
  · have hh : q ∣ 30 ↔ q ∣ 15 :=
      (Nat.coprime_two_right.mpr ho).dvd_mul_left (n := 15)
    tauto
  · tauto

theorem double_active : 2*q ∈ (activeSet m).filter (fun q => ¬Odd q) ↔ q ∈ tailSet (m/2) := by
  have he : ¬Odd (2*q) := Nat.not_odd_iff_even.mpr (even_two_mul q)
  have hd : (2*q ∣ 30) ↔ q ∣ 15 := by rw [show (30:ℕ)=2*15 by decide,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  rw [mem_filter,mem_active,mem_tail,Nat.squarefree_mul_iff,Nat.coprime_two_left]
  have := Nat.prime_two.squarefree
  have h1 : 1 ≤ 2*q ↔ 1 ≤ q := by omega
  have h2 : 2*q ≤ m ↔ q ≤ m/2 := by omega
  tauto

theorem active_even (m : ℕ) :
    (activeSet m).filter (fun q => ¬Odd q) = (tailSet (m/2)).image (2 * ·) := by
  ext q
  constructor
  · intro h
    obtain ⟨d,rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mem_filter.mp h).2)
    exact mem_image.mpr ⟨d,double_active.mp h,rfl⟩
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact double_active.mpr hd

theorem tail_split (m : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ tailSet m, f q = (∑ q ∈ tailSet (m/2), f q) + ∑ q ∈ lastSet m, f q := by
  have he : (tailSet m).filter (fun q => ¬m/2 < q) = tailSet (m/2) := by
    ext q; simp only [mem_filter,mem_tail,not_lt]; have : q ≤ m/2 → q ≤ m := by omega
    tauto
  rw [← sum_filter_add_sum_filter_not _ (fun q => m/2 < q),he,add_comm]
  rfl

theorem full_pair (m : ℕ) (hn : Even n) :
    fullTail m n = (∑ q ∈ tailSet (m/2), a n q)/2 + ∑ q ∈ lastSet m, quarterTerm q n := by
  rw [fullTail,← sum_filter_add_sum_filter_not _ Odd,active_odd,active_even,sum_image
    (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),tail_split,add_right_comm,← sum_add_distrib,sum_div]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨⟨⟨h1,_⟩,hs,ho⟩,hd⟩ := mem_tail.mp hq
  have hq2 : 1 < q := by
    by_contra! hh
    have : q = 1 := by omega
    simp [this] at hd
  exact paired hq2 ho hs hn

theorem full_lower : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, Even n → -(796/10000:ℝ) ≤ fullTail m n := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 width_ev
  filter_upwards [cost_ev,eventually_ge_atTop 30,eventually_ge_atTop (2*x)] with m hc hm hm' n hn
  have hq : (∑ q ∈ lastSet m, (a n q / 4 - cost n q)) ≤ ∑ q ∈ lastSet m, quarterTerm q n := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨⟨_,hs,ho⟩,_,hl⟩ := mem_last.mp hq
    exact quarter_lower (hx _ (by omega)) hs ho n
  rw [sum_sub_distrib,← sum_div] at hq
  have ha := tail_lower n m (by omega)
  rw [tail_split] at ha
  rw [full_pair m hn]
  linarith only [hc n,hq,ha,tail_lower n (m/2) (by omega)]

theorem abs_quarter (hq : 0 < q) (n : ℕ) : |quarterTerm q n| ≤ q := by
  have hφ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [quarterTerm,abs_div,abs_of_nonneg (sq_nonneg (q.totient:ℝ))]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hφ)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => Real.abs_cos_le_one _)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

theorem abs_full (m n : ℕ) : |fullTail m n| ≤ (m:ℝ)^2 := by
  have hc : (activeSet m).card ≤ m := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (m:ℝ)) (fun q hq => ?_)).trans ?_)
  · obtain ⟨⟨hq0,hqm⟩,_⟩ := mem_active.mp hq
    exact (abs_quarter hq0 n).trans (Nat.cast_le.mpr hqm)
  · rw [sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end Residual
end
