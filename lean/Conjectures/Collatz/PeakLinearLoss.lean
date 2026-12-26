import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Loss26
open Finset
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (S : Finset ℕ) (f : ℕ → ℝ) := ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1
noncomputable def D (S : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x)
noncomputable def M (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) :=
  ∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x
noncomputable def rate : ℝ := (1 + Real.sqrt 3) / Real.sqrt 2
end Loss26

namespace Loss26
open Real Finset
noncomputable def rStar : ℝ := 96593/50000

theorem rateGap : 0 < rate ∧ rate < rStar ∧ 1 < rStar ∧ rStar^20 < 2^19 := by
  have hr : 0 < rate := by unfold rate; positivity
  have h : rate^2 = 2+√3 := by
    rw [rate, div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨hr, ?_, by norm_num [rStar], by norm_num [rStar]⟩
  rw [← sq_lt_sq₀ hr.le (by unfold rStar; positivity : 0 ≤ rStar), h]
  have ht : √3 < rStar^2-2 := by
    rw [← sq_lt_sq₀ (by positivity) (by norm_num [rStar] : 0 ≤ rStar^2-2),
      Real.sq_sqrt (by norm_num)]
    norm_num [rStar]
  linarith

theorem heightStep : ∃ L : ℕ, 0 < L ∧ ∀ h : ℕ, 0 < h →
    ∃ u : ℕ, 0 < u ∧ u ≤ h ∧ h ≤ L*u ∧
      2 * (√2)^u * rate^h ≤ 4*rStar^h := by
  obtain ⟨hr,hlt,_,_⟩ := rateGap
  have hq := (one_lt_div hr).mpr hlt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (√2) hq
  let L := k+1
  have hL : 0 < L := Nat.succ_pos _
  have hstep : √2 ≤ (rStar/rate)^L :=
    hk.le.trans (pow_le_pow_right₀ hq.le (Nat.le_succ _))
  refine ⟨L,hL,?_⟩
  intro h hh
  let m := (h-1)/L
  have hm : L*m ≤ h-1 := Nat.mul_div_le _ _
  have hm' : m ≤ h-1 := Nat.div_le_self _ _
  have hu : h ≤ L*(m+1) := by
    have e := Nat.mod_add_div (h-1) L
    change (h-1) % L + L*m = h-1 at e
    have a := Nat.mod_lt (h-1) hL
    rw [Nat.mul_succ]
    omega
  refine ⟨m+1,Nat.succ_pos _,by omega,hu,?_⟩
  have h1 : (√2)^m * rate^h ≤ rStar^h := by
    apply (le_div_iff₀ (pow_pos hr h)).mp
    rw [← div_pow]
    calc
      _ ≤ ((rStar/rate)^L)^m := pow_le_pow_left₀ (by positivity) hstep _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hq.le (by omega)
  have h2 : √2 ≤ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    _ = (2*√2)*((√2)^m*rate^h) := by rw [pow_succ]; ring
    _ ≤ 4*rStar^h := mul_le_mul (by linarith only [h2]) h1 (by positivity) (by norm_num)

theorem linearEstimate (f : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hf : f 0 ≤ 1)
    (step : ∀ h u : ℕ, u ≤ h →
      f h ≤ f (h-u) + h*d + 2*(√2)^u*rate^h)
    (L : ℕ) (hL : ∀ h : ℕ, 0 < h → ∃ u : ℕ, 0 < u ∧ u ≤ h ∧ h ≤ L*u ∧
      2 * (√2)^u * rate^h ≤ 4*rStar^h) (h : ℕ) :
    f h ≤ 10*rStar^h + L*(h:ℝ)*d := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh : h = 0
    · subst h
      simpa using (hf.trans (by norm_num : (1:ℝ) ≤ 10))
    obtain ⟨u,hu,huh,hlu,he⟩ := hL h (by omega)
    have hm := ih (h-u) (by omega)
    have ds : (L:ℝ)*(h-u:ℕ)*d+h*d ≤ L*(h:ℝ)*d := by
      have ha : (h:ℝ) ≤ L*(u:ℝ) := by exact_mod_cast hlu
      rw [Nat.cast_sub huh]
      nlinarith only [mul_le_mul_of_nonneg_right ha hd]
    have hs := rateGap.2.2.1
    have ha : 10*rStar^(h-u) ≤ 6*rStar^h := by
      calc
        _ ≤ 6 * rStar^(h-u+1) := by
          rw [pow_succ]
          have ht : 10 ≤ 6*rStar := by norm_num [rStar]
          nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ rStar^(h-u))]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.le (by omega)) (by norm_num)
    linarith only [step h u huh, hm, ds, ha, he]

end Loss26

namespace Loss26
open Finset Real Function

-- Adapted from Goldbach Proofs, Conjectures/Collatz/PeakPoints.lean
-- (Itinerary.recover, Itinerary.binary, binaryMoment, trajectoryBounds and tailBound).
-- The cutoff here is 2^(h-u), with the factor (sqrt 2)^u kept explicit.

private def word (h x : ℕ) := (range h).filter (fun i => T^[i] x % 2 = 1)

private theorem recover {h x y : ℕ} (he : word h x = word h y) : x ≡ y [MOD 2^h] := by
  have step (i z : ℕ) : 2 * T^[i+1] z =
      (if T^[i] z % 2 = 0 then 1 else 3) * T^[i] z + T^[i] z % 2 := by
    rw [iterate_succ_apply', T]
    split <;> omega
  have same (i : ℕ) (hi : i < h) : T^[i] x % 2 = T^[i] y % 2 := by
    have e : i ∈ word h x ↔ i ∈ word h y := by rw [he]
    simp only [word, mem_filter, mem_range, hi, true_and] at e
    omega
  suffices aux : ∀ k i : ℕ, i+k ≤ h → T^[i] x ≡ T^[i] y [MOD 2^k] from
    aux h 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    intro i hi
    have e := (ih (i+1) (by omega)).mul_left' 2
    rw [step, step, same i (by omega), ← pow_succ'] at e
    have cop : Nat.Coprime 2 (if T^[i] y % 2 = 0 then 1 else 3) := by split <;> decide
    exact Nat.ModEq.cancel_left_of_coprime (cop.pow_left _)
      (Nat.ModEq.add_right_cancel' _ e)

private theorem growth (h x : ℕ) :
    2^h * (2 * T^[h] x + 1) ≤ 3^(word h x).card * (2*x + 2^h) := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    have hm : 1 ≤ 3^(word h x).card := Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^h) hm
    have mem : h ∉ word h x := fun a => (Nat.lt_irrefl h) (mem_range.mp (mem_filter.mp a).1)
    by_cases he : T^[h] x % 2 = 1
    · have e : 2 * T (T^[h] x) = 3 * T^[h] x + 1 := by rw [T]; split <;> omega
      have f : (word (h+1) x).card = (word h x).card + 1 := by
        unfold word at mem ⊢
        rw [range_add_one, filter_insert, ite_eq_left he, card_insert_of_notMem mem]
      rw [f, pow_succ, pow_succ, iterate_succ_apply']
      nlinarith only [ih, hd, congrArg (2^h * ·) e, Nat.zero_le (2^h)]
    · have e : 2 * T (T^[h] x) = T^[h] x := by rw [T]; split <;> omega
      have f : (word (h+1) x).card = (word h x).card := by
        unfold word
        rw [range_add_one, filter_insert, ite_eq_right he]
      rw [f, pow_succ, iterate_succ_apply']
      nlinarith only [ih, hd, congrArg (2^h * ·) e]

private theorem wordWeight {x h u : ℕ} (hu : u ≤ h) (hx : x ≤ 2^h)
    (hl : 2^(h-u) < T^[h] x) :
    (√2)^h ≤ 2 * (√2)^u * (√3)^(word h x).card := by
  have e : 2^h * (2 * T^[h] x + 1) ≤ 2^h * (4 * 3^(word h x).card) := by
    calc
      _ ≤ 3^(word h x).card * (2*x + 2^h) := growth h x
      _ ≤ 3^(word h x).card * (4 * 2^h) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have t := Nat.le_of_mul_le_mul_left e (by positivity)
  have z : 2^(h-u) ≤ 4 * 3^(word h x).card := by omega
  have bound : (√2)^(h-u) ≤ 2 * (√3)^(word h x).card := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
      pow_right_comm (√3), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
    exact_mod_cast z
  calc
    _ = (√2)^u * (√2)^(h-u) := by rw [← pow_add, Nat.add_sub_of_le hu]
    _ ≤ (√2)^u * (2 * (√3)^(word h x).card) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

theorem bad (S : Finset ℕ) (h u : ℕ) (hs : ∀ x ∈ S, 0 < x) (hu : u ≤ h) :
    (((S.filter fun x => x ≤ 2^h ∧ 2^(h-u) < T^[h] x).card : ℕ) : ℝ) ≤
      2 * (Real.sqrt 2)^u * rate^h := by
  let A := S.filter fun x => x ≤ 2^h ∧ 2^(h-u) < T^[h] x
  have inj : Set.InjOn (word h) A := by
    intro x hx y hy he
    obtain ⟨hx0,hx1,_⟩ := mem_filter.mp hx
    obtain ⟨hy0,hy1,_⟩ := mem_filter.mp hy
    have xp := hs x hx0
    have yp := hs y hy0
    apply (recover he).eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment : (∑ x ∈ A, (√3)^(word h x).card) ≤ (1+√3)^h := by
    calc
      _ = ∑ v ∈ A.image (word h), (√3)^v.card :=
        (sum_image (f := fun v => (√3)^v.card) inj).symm
      _ ≤ ∑ v ∈ (range h).powerset, (√3)^v.card := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro v hv
        obtain ⟨x,_,rfl⟩ := mem_image.mp hv
        exact mem_powerset.mpr (filter_subset _ _)
      _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => √3) (range h)).symm
  rw [rate, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  change A.card * (√2)^h ≤ _
  calc
    _ = ∑ _x ∈ A, (√2)^h := by simp
    _ ≤ ∑ x ∈ A, 2 * (√2)^u * (√3)^(word h x).card := by
      refine sum_le_sum fun x hx => ?_
      exact wordWeight hu (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
    _ = 2 * (√2)^u * ∑ x ∈ A, (√3)^(word h x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (by positivity)

end Loss26


namespace Loss26
open Finset

private theorem pullOne (S : Finset ℕ) (f : ℕ → ℝ) (hv : V S f)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ S.filter (fun x => P (T x)), f x) ≤
      (∑ y ∈ S.filter P, f y) + D S f := by
  let C := S.filter (fun y => ¬ P y)
  have sub : C ⊆ S := filter_subset _ _
  have deficit : (∑ y ∈ C, f y) - (∑ x ∈ S.filter (fun x => T x ∈ C), f x) ≤ D S f := by
    rw [← sum_fiberwise_eq_sum_filter S C T f, ← sum_sub_distrib]
    unfold D
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left _ _))
    exact sum_le_sum fun _ _ => le_max_right _ _
  have sub' : S.filter (fun x => T x ∈ C) ⊆ S.filter (fun x => ¬ P (T x)) := by
    intro x hx
    obtain ⟨hs, ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs, (mem_filter.mp ht).2⟩
  have lift := sum_le_sum_of_subset_of_nonneg (f := f) sub'
    (fun x hx _ => (hv x (mem_filter.mp hx).1).2.1)
  unfold C at deficit
  linarith only [deficit, lift, sum_filter_add_sum_filter_not S P f,
    sum_filter_add_sum_filter_not S (fun x => P (T x)) f]

private theorem pullIter (S : Finset ℕ) (f : ℕ → ℝ) (hv : V S f) (b m : ℕ) :
    (∑ x ∈ S.filter (fun x => T^[m] x ≤ 2^b), f x) ≤ M S f b + (m:ℝ)*D S f := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    refine (pullOne S f hv (fun y => T^[m] y ≤ 2^b)).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    linarith only [ih]

theorem pull (S : Finset ℕ) (f : ℕ → ℝ) (hv : V S f) (h u : ℕ) :
    M S f h ≤ M S f (h-u) + (h:ℝ) * D S f +
      (((S.filter fun x => x ≤ 2^h ∧ 2^(h-u) < T^[h] x).card : ℕ) : ℝ) := by
  let A := S.filter (fun x => x ≤ 2^h)
  let P := fun x => T^[h] x ≤ 2^(h-u)
  have hgood : (∑ x ∈ A.filter P, f x) ≤ M S f (h-u) + (h:ℝ) * D S f := by
    refine le_trans ?_ (pullIter S f hv (h-u) h)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => (hv x (mem_filter.mp hx).1).2.1)
    intro x hx
    obtain ⟨ha, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, hp⟩
  have hbad : (∑ x ∈ A.filter (fun x => ¬ P x), f x) ≤
      (((S.filter fun x => x ≤ 2^h ∧ 2^(h-u) < T^[h] x).card : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ A.filter (fun x => ¬ P x), (1:ℝ) := by
        exact sum_le_sum fun x hx => (hv x (mem_filter.mp (mem_filter.mp hx).1).1).2.2
      _ = _ := by simp [A, P, filter_filter]
  change (∑ x ∈ A, f x) ≤ _
  rw [← sum_filter_add_sum_filter_not A P f]
  linarith only [hgood, hbad]

end Loss26


namespace Loss26
open Finset Filter

private def chainCode (u : ℕ × ℕ) : ℕ := (2*u.1+1)*2^u.2

private theorem chainInj : Function.Injective chainCode := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  change (2*i+1)*2^j = (2*k+1)*2^l at e
  suffices i = k ∧ j = l from Prod.ext this.1 this.2
  induction j generalizing l with
  | zero =>
    cases l with
    | zero => simp only [pow_zero,mul_one] at e; omega
    | succ l => rw [pow_zero,mul_one,pow_succ,← mul_assoc] at e; omega
  | succ j ih =>
    cases l with
    | zero => rw [pow_zero,mul_one,pow_succ,← mul_assoc] at e; omega
    | succ l =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at e
      have h := ih l (Nat.mul_right_cancel (by decide : 0 < 2) e)
      omega

private def chains (b m : ℕ) := ((range b) ×ˢ (range (m+1))).image chainCode

private theorem chainBound (b m : ℕ) (hb : 2*b = 2^(19*m)) :
    ∀ x ∈ chains b m, 0 < x ∧ x ≤ 2^(20*m) := by
  intro x hx
  obtain ⟨⟨i,j⟩, hu, rfl⟩ := mem_image.mp hx
  simp only [mem_product, mem_range] at hu
  change 0 < (2*i+1)*2^j ∧ (2*i+1)*2^j ≤ 2^(20*m)
  refine ⟨by positivity, ?_⟩
  rw [show 20*m = 19*m + m by omega, pow_add, ← hb]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem chainDefect (b m : ℕ) : D (chains b m) (fun _ => 1) ≤ b := by
  let S := chains b m
  let cost (x : ℕ) := max (0:ℝ) (1 - ∑ _y ∈ S.filter (fun y => T y = x), (1:ℝ))
  have le (i j : ℕ) (hi : i < b) (hj : j ≤ m) :
      cost (chainCode (i,j)) ≤ if j = m then 1 else 0 := by
    unfold cost
    split
    · exact max_le zero_le_one (sub_le_self _ (sum_nonneg fun _ _ => zero_le_one))
    · next h =>
      have hc : chainCode (i,j+1) = chainCode (i,j)*2 := by
        simp only [chainCode, pow_succ, mul_assoc]
      have hT : T (chainCode (i,j+1)) = chainCode (i,j) := by
        rw [hc, T, Nat.mul_mod_left, ite_eq_left rfl, Nat.mul_div_cancel _ (by decide)]
      have hm : chainCode (i,j+1) ∈ S.filter (fun y => T y = chainCode (i,j)) :=
        mem_filter.mpr ⟨mem_image.mpr ⟨(i,j+1), mem_product.mpr
          ⟨mem_range.mpr hi, mem_range.mpr (show j+1 < m+1 by omega)⟩, rfl⟩, hT⟩
      exact max_le le_rfl (sub_nonpos.mpr
        (single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) hm))
  change (∑ x ∈ ((range b) ×ˢ (range (m+1))).image chainCode, cost x) ≤ _
  rw [sum_image chainInj.injOn, sum_product]
  calc
    _ ≤ ∑ _i ∈ range b, ∑ j ∈ range (m+1), if j = m then (1:ℝ) else 0 :=
      sum_le_sum fun i hi => sum_le_sum fun j hj =>
        le i j (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp

theorem lower : ∀ r C : ℝ, 1 < r → r ^ 20 < 2 ^ 19 → 0 < C → ∀ H : ℕ,
    ∃ (S : Finset ℕ) (h : ℕ), H < h ∧ (∀ x ∈ S, 0 < x ∧ x ≤ 2 ^ h) ∧
      C * r ^ h + (h : ℝ) * D S (fun _ => 1) / 20 < M S (fun _ => 1) h := by
  intro r C hr hratio _ H
  have rp : 0 < r := zero_lt_one.trans hr
  have base : 1 < (2:ℝ)^19 / r^20 := (one_lt_div (by positivity)).mpr hratio
  have ht := tendsto_pow_atTop_atTop_of_one_lt base
  obtain ⟨m,hm,hc⟩ := ((eventually_gt_atTop H).and
    (ht.eventually (eventually_gt_atTop (2*C)))).exists
  let b : ℕ := 2^(19*m-1)
  have hb : 2*b = 2^(19*m) := by
    unfold b
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ 19*m by omega)]
  have big : C*r^(20*m) < (b:ℝ) := by
    change 2*C < ((2:ℝ)^19 / r^20)^m at hc
    rw [div_pow, ← pow_mul, ← pow_mul, lt_div_iff₀ (by positivity)] at hc
    have eq : 2*(b:ℝ) = (2:ℝ)^(19*m) := by exact_mod_cast hb
    rw [← eq, mul_assoc] at hc
    linarith only [hc]
  have hs := chainBound b m hb
  refine ⟨chains b m, 20*m, by omega, hs, ?_⟩
  have mass : M (chains b m) (fun _ => 1) (20*m) = (b:ℝ) * (m+1:ℕ) := by
    rw [M, filter_true_of_mem (fun x hx => (hs x hx).2), chains, sum_const,
      card_image_of_injective _ chainInj, card_product, card_range, card_range]
    simp
  have loss := mul_le_mul_of_nonneg_left (chainDefect b m) (Nat.cast_nonneg (α := ℝ) m)
  rw [mass]
  push_cast
  linarith only [big,loss]

end Loss26

open Loss26 Finset
theorem Conjectures.Collatz.PeakLinearLoss : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : Finset ℕ → (ℕ → ℝ) → Prop := fun S f => ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1; let D : Finset ℕ → (ℕ → ℝ) → ℝ := fun S f => ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let M : Finset ℕ → (ℕ → ℝ) → ℕ → ℝ := fun S f h => ∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x; (∃ r C B : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < C ∧ 0 < B ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), V S f → M S f h ≤ C * r ^ h + B * (h : ℝ) * D S f) ∧ (∀ r C : ℝ, 1 < r → r ^ 20 < 2 ^ 19 → 0 < C → ∀ H : ℕ, ∃ (S : Finset ℕ) (h : ℕ), H < h ∧ (∀ x ∈ S, 0 < x ∧ x ≤ 2 ^ h) ∧ C * r ^ h + (h : ℝ) * D S (fun _ => 1) / 20 < M S (fun _ => 1) h))) := by
  classical
  dsimp only
  obtain ⟨L,hL,hstep⟩ := heightStep
  refine ⟨⟨rStar,10,L,rateGap.2.2.1,rateGap.2.2.2,by norm_num,by positivity,?_⟩,lower⟩
  intro S f h hv
  change V S f at hv
  have hd : 0 ≤ D S f := sum_nonneg fun i _ => le_max_left _ _
  have hf : M S f 0 ≤ 1 := by
    let P := S.filter fun x => x ≤ 2^0
    have sub : P ⊆ {1} := by
      intro x hx
      obtain ⟨hs,ht⟩ := mem_filter.mp hx
      have hx' := (hv x hs).1
      rw [mem_singleton]
      norm_num at ht
      omega
    change (∑ x ∈ P, f x) ≤ 1
    calc
      _ ≤ ∑ _x ∈ P, (1:ℝ) := sum_le_sum fun x hx => (hv x (mem_filter.mp hx).1).2.2
      _ = (P.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast (card_le_card sub).trans (le_of_eq (card_singleton _))
  apply linearEstimate (M S f) (D S f) hd hf _ L hstep h
  intro k u hu
  have e := pull S f hv k u
  have a := bad S k u (fun x hx => (hv x hx).1) hu
  linarith only [e, a]
