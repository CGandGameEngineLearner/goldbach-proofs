import Conjectures.Collatz.BasinAnchor.Walk
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Finset
noncomputable section
namespace AnchorFusion

def depth (r : ℕ) : ℕ := multiplicity 2 (3^r - 1 : ℕ)

lemma three_rem (r : ℕ) : (3:ℤ)^r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

lemma depth_dvd (r : ℕ) (j : ℕ) (hr : r ≠ 0) :
    (2:ℤ)^j ∣ (3:ℤ)^r - 1 ↔ j ≤ depth r := by
  have p : 1 < (3:ℕ)^r := one_lt_pow₀ (by decide) hr
  unfold depth
  rw [← multiplicity_dvd_iff_le (by omega : (3:ℕ)^r - 1 ≠ 0),
    ← Int.natCast_dvd_natCast, Int.ofNat_sub p.le, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]

lemma depth_bound {r : ℕ} (hr : 0 < r) : depth r ≤ 3 + multiplicity 2 r := by
  have em := Nat.multiplicity_pow_two_sub_one (x := 3) (by decide) (by decide)
    (show 2*r ≠ 0 by omega) (even_two_mul r)
  have e2 : multiplicity 2 (2:ℕ) = 1 := Nat.multiplicity_self (by decide)
  have e4 : multiplicity 2 (4:ℕ) = 2 := by
    change multiplicity 2 ((2:ℕ)^2) = 2
    rw [Nat.multiplicity_pow,e2]
  change depth (2*r) + 1 = multiplicity 2 (4:ℕ) + multiplicity 2 (2:ℕ) +
    multiplicity 2 (2*r : ℕ) at em
  rw [Nat.multiplicity_mul (by decide : 2 ≠ 0) hr.ne', e4, e2] at em
  have cmp : depth r ≤ depth (2*r) := by
    rw [← depth_dvd _ _ (by omega)]
    have h := (depth_dvd r (depth r) hr.ne').mpr le_rfl
    rw [two_mul, pow_add, show (3:ℤ)^r * 3^r - 1 = (3^r - 1) * (3^r + 1) by ring]
    exact dvd_mul_of_dvd_left h _
  omega

lemma depth_sum (n : ℕ) : ∑ i ∈ range n, (depth (i+1) + 1) ≤ 5*n := by
  have e : ∑ i ∈ range n, multiplicity 2 (i+1) = multiplicity 2 n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ,
        Nat.multiplicity_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),add_comm]
  calc
    _ ≤ ∑ i ∈ range n, (4 + multiplicity 2 (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      have := depth_bound (r := i+1) (Nat.succ_pos i)
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,e,sum_const,card_range,smul_eq_mul]
      have := multiplicity_factorial_le 2 n
      omega

lemma depth_single (i : ℕ) : depth (i+1) + 1 ≤ 5*(i+1) :=
  (single_le_sum (f := fun j => depth (j+1) + 1) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self i))).trans (depth_sum _)

def credit (d : ℕ) (c : ℤ) := Nat.findGreatest (fun j => (2:ℤ)^j ∣ c) d

lemma credit_le (d : ℕ) (c : ℤ) : credit d c ≤ d := Nat.findGreatest_le d

lemma credit_dvd (d : ℕ) (c : ℤ) : (2:ℤ)^(credit d c) ∣ c :=
  Nat.findGreatest_spec (P := fun j => (2:ℤ)^j ∣ c) (Nat.zero_le d) (by simp)

lemma credit_iff (d j : ℕ) (c : ℤ) :
    j ≤ credit d c ↔ j ≤ d ∧ (2:ℤ)^j ∣ c := by
  constructor
  · intro h
    exact ⟨h.trans (credit_le d c),(pow_dvd_pow 2 h).trans (credit_dvd d c)⟩
  · rintro ⟨h,e⟩
    exact Nat.le_findGreatest h e

lemma twice_dvd {j : ℕ} {a : ℤ} (ha : (2:ℤ)^j ∣ a) :
    (2:ℤ)^(j+1) ∣ 2*a := by
  rw [pow_succ']
  exact mul_dvd_mul_left _ ha

/-- On an inactive positive level the capped valuation drops by at least
one half in conditional mean, including at a zero discrepancy. -/
lemma credit_fall (r : ℕ) (hr : 0 < r) (c : ℤ) (hc : c % 2 = 0) :
    credit (depth r) (c / 2) + credit (depth r) ((3*c+1-3^r)/2) + 1 ≤
      2 * credit (depth r) c := by
  let d := depth r
  let v := credit d c
  let a := c/2
  let b := (3*c+1-3^r)/2
  change credit d a + credit d b + 1 ≤ 2*v
  have ha : 2*a = c := by unfold a; omega
  have hb : 2*b = 3*c+1-3^r := by
    unfold b
    have := three_rem r
    omega
  have va : credit d a ≤ d := credit_le _ _
  have vb : credit d b ≤ d := credit_le _ _
  have vc : v ≤ d := credit_le _ _
  by_cases h : v = d
  · rw [h]
    by_contra! hn
    have da := twice_dvd ((credit_iff d d a).mp (by omega)).2
    have db := twice_dvd ((credit_iff d d b).mp (by omega)).2
    have dd : (2:ℤ)^(d+1) ∣ 3^r-1 := by
      rw [show (3:ℤ)^r - 1 = 3*(2*a)-2*b by omega]
      exact dvd_sub (dvd_mul_of_dvd_right da 3) db
    have hh : d+1 ≤ d := (depth_dvd _ _ hr.ne').mp dd
    omega
  · have no : ¬(2:ℤ)^(v+1) ∣ c := by
      intro hd
      have hh : v+1 ≤ v := (credit_iff d (v+1) c).mpr ⟨by omega,hd⟩
      omega
    have ia : credit d a < v := by
      by_contra! e
      exact no (ha ▸ twice_dvd ((credit_iff d v a).mp e).2)
    have ib : credit d b < v := by
      by_contra! e
      have db := twice_dvd ((credit_iff d v b).mp e).2
      have dd := (depth_dvd r (v+1) hr.ne').mpr (by change v+1 ≤ d; omega)
      have dc := twice_dvd (credit_dvd d c)
      apply no
      convert dvd_sub (dvd_add db dd) dc using 1
      omega
    omega

end AnchorFusion
end
