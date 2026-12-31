import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Exact progression fibres and finite weighted summation by parts. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace GoldbachGL
def fiber (n q r : ℕ) := (range (n+1)).filter (fun i => i % q = r)
def recip (n k q : ℕ) : ℝ := 1 / ((fiber n q (k%q)).card : ℝ)

theorem fiber_size {n k q : ℕ} (hk : k ≤ n) (hq : 0 < q) :
    (fiber n q (k%q)).card = (n-k)/q + k/q + 1 := by
  have hrem : k % q ≤ n := (Nat.mod_le k q).trans hk
  have he : n - k % q = n-k + q*(k/q) := by
    have := Nat.mod_add_div k q
    omega
  have hd : (n-k%q)/q = (n-k)/q + k/q := by
    rw [he, Nat.add_mul_div_left _ _ hq]
  rw [← hd, ← card_range ((n-k%q)/q+1)]
  symm
  apply card_bij (fun i _ => k%q + q*i)
  · intro i hi
    have ht : i ≤ (n-k%q)/q := Nat.le_of_lt_succ (mem_range.mp hi)
    have hm := (Nat.le_div_iff_mul_le hq).mp ht
    rw [Nat.mul_comm] at hm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij)
  · intro b hb
    obtain ⟨hb, hmod⟩ := mem_filter.mp hb
    have hbn := mem_range.mp hb
    have hid := Nat.mod_add_div b q
    rw [hmod] at hid
    refine ⟨b/q, mem_range.mpr (Nat.lt_succ_of_le ?_), hid⟩
    rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
    omega

theorem recip_nonneg (n k q : ℕ) : 0 ≤ recip n k q := by
  unfold recip
  positivity

theorem recip_mono {n k u v : ℕ} (hk : k ≤ n) (hu : 0 < u) (huv : u ≤ v) :
    recip n k u ≤ recip n k v := by
  unfold recip
  rw [fiber_size hk hu, fiber_size hk (hu.trans_le huv)]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ
    (Nat.add_le_add (Nat.div_le_div_left huv hu) (Nat.div_le_div_left huv hu))

theorem recip_bound {n k q : ℕ} (hn : 0 < n) (hk : k ≤ n) (hq : 0 < q) :
    recip n k q ≤ 2 * (q : ℝ) / n := by
  have a := Nat.lt_mul_div_succ (n-k) hq
  have b := Nat.lt_mul_div_succ k hq
  have e : n = (n-k) + k := (Nat.sub_add_cancel hk).symm
  have h : n ≤ 2 * q * ((n-k)/q + k/q + 1) := by
    have t : n < q*((n-k)/q+1) + q*(k/q+1) := by omega
    nlinarith [Nat.zero_le (q*((n-k)/q)), Nat.zero_le (q*(k/q))]
  unfold recip
  rw [fiber_size hk hq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The initial prefix need not vanish. An exact Abel estimate on (a,b]. -/
theorem abel_aux (d F : ℕ → ℝ) (a b : ℕ) (B : ℝ) (hab : a ≤ b)
    (hd : ∀ i, a ≤ i → 0 ≤ d i)
    (hm : ∀ i, a ≤ i → d i ≤ d (i+1))
    (hf : ∀ i, a ≤ i → |F i| ≤ B) :
    |(∑ i ∈ Ioc a b, d i * (F i - F (i-1))) - d b * F b| ≤ d b * B := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Ioc_self, sum_empty, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hd a le_rfl)]
    exact mul_le_mul_of_nonneg_left (hf a le_rfl) (hd a le_rfl)
  | succ i hai ih =>
    rw [sum_Ioc_succ_top hai, Nat.add_sub_cancel]
    set S := ∑ j ∈ Ioc a i, d j * (F j - F (j-1))
    rw [show S + d (i+1)*(F (i+1)-F i) - d (i+1)*F (i+1) =
        (S - d i*F i) - (d (i+1)-d i)*F i by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm i hai))]
    have H := mul_le_mul_of_nonneg_left (hf i hai) (sub_nonneg.mpr (hm i hai))
    linarith

theorem abel (d F : ℕ → ℝ) (a b : ℕ) (B : ℝ) (hab : a ≤ b)
    (hd : ∀ i, a ≤ i → 0 ≤ d i)
    (hm : ∀ i, a ≤ i → d i ≤ d (i+1))
    (hf : ∀ i, a ≤ i → |F i| ≤ B) :
    |∑ i ∈ Ioc a b, d i * (F i - F (i-1))| ≤ 2*d b*B := by
  have h1 := abel_aux d F a b B hab hd hm hf
  have h2 : |d b*F b| ≤ d b*B := by
    rw [abs_mul, abs_of_nonneg (hd b hab)]
    exact mul_le_mul_of_nonneg_left (hf b hab) (hd b hab)
  set S := ∑ i ∈ Ioc a b, d i * (F i - F (i-1))
  calc
    |S| = |(S - d b * F b) + d b * F b| := by rw [sub_add_cancel]
    _ ≤ |S - d b * F b| + |d b * F b| := abs_add_le _ _
    _ ≤ 2*d b*B := by linarith

end GoldbachGL
