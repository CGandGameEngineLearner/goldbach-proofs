import Conjectures.Oeis.A153330Goal3.Strata.Lanes
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
The minimum level surviving a word, rounded down. At q known ternary
digits the threshold is minimized over the remaining possibilities.
-/
namespace Strata.Term
open Strata.Packed

variable {k u q r i j x y : ℕ}

theorem band_eq (k : ℕ) : band k = 2^k := oneShift _
theorem band_pos (k : ℕ) : 0 < band k := by rw [band_eq]; exact Nat.two_pow_pos _
theorem band_succ (k : ℕ) : band (k+1) = 2 * band k := by rw [band_eq,band_eq,pow_succ']

def capQ : ℕ → ℕ
  | 0 => 56
  | 1 => 56
  | 2 => 104
  | 3 => 200
  | _ => 320

theorem ternary (q : ℕ) : 0 < m q := Nat.pow_pos (by decide)

theorem nesting (h : q ≤ 4) : capQ (min 4 (q+1)) ≤ 3 * capQ q := by
  interval_cases q <;> decide

theorem qscale (h : q ≤ 4) (hk : k ≤ 14) (h' : k + q ≤ 15) :
    capQ q * 2^k < 2^20 := by
  have he : k ≤ min 14 (15-q) := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (capQ q) (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  interval_cases q <;> decide

private theorem checkC : ∀ q : Fin 5, ∀ r : Fin 81, cut q r ≤ capQ q := by
  decide +kernel

theorem cut_le (hq : q ≤ 4) (hr : r < m q) : cut q r ≤ capQ q := by
  have hm : m q ≤ 81 := Nat.pow_le_pow_right (n := 3) (by decide) (show min 4 q ≤ 4 by omega)
  exact checkC ⟨q,by omega⟩ ⟨r,by omega⟩

def need : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, q, r, _ => cut q r
  | k+1, q, r, y =>
    if y % 2 = 0 then max (cut q r) (need k q (rho q r) (y/2) * 2)
    else max (cut q r) (need k (min 4 (q+1)) (om q r) ((3*y+1)/2) * 341 / 512 - 16)

theorem need_now (k q r y : ℕ) : cut q r ≤ need k q r y := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [need]; split <;> exact le_max_left _ _

theorem rho_lt (q r : ℕ) : rho q r < m q := Nat.mod_lt _ (ternary q)
theorem om_lt (q r : ℕ) : om q r < m (min 4 (q+1)) := by
  unfold om m
  rw [← min_assoc,min_self]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem need_le (hq : q ≤ 4) (hr : r < m q) (k y : ℕ) :
    need k q r y ≤ capQ q * 2^k := by
  induction k generalizing q r y with
  | zero => simpa [need] using cut_le hq hr
  | succ k ih =>
    have ht : cut q r ≤ capQ q * 2^(k+1) :=
      (cut_le hq hr).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [need]
    split
    · apply max_le ht
      rw [pow_succ,← mul_assoc]
      exact Nat.mul_le_mul_right _ (ih hq (rho_lt _ _) _)
    · apply max_le ht
      have h₁ := ih (by omega : min 4 (q+1) ≤ 4) (om_lt q r) ((3*y+1)/2)
      have h₂ := h₁.trans (Nat.mul_le_mul_right _ (nesting hq))
      rw [mul_assoc] at h₂
      rw [pow_succ,← mul_assoc]
      omega

theorem need_bound (hq : q ≤ 4) (hr : r < m q) (hk : k ≤ 14) (h : k+q ≤ 15) (y : ℕ) :
    need k q r y < 2^20 := (need_le hq hr _ _).trans_lt (qscale hq hk h)

theorem halve {a b n : ℕ} (h : a ≡ b [MOD 2*n]) : a/2 ≡ b/2 [MOD n] := by
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self b,h]

theorem need_congr (h : x ≡ y [MOD band k]) (q r : ℕ) :
    need k q r x = need k q r y := by
  induction k generalizing q r x y with
  | zero => rfl
  | succ k ih =>
    rw [band_succ] at h
    have hp : x % 2 = y % 2 := h.of_mul_right _
    rw [need, need, hp]
    split
    · rw [ih (halve h)]
    · rw [ih (halve ((h.mul_left 3).add_right 1))]

theorem inv3_mod (k : ℕ) : 3 * inv3 k ≡ 1 [MOD band k] := by
  have he : band k % 3 = if k % 2 = 0 then 1 else 2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [band_succ]
      have hh : 2*band k % 3 = 2*(band k % 3) % 3 := by
        rw [Nat.mul_mod]
      rw [hh,ih]
      split <;> split <;> first | decide | omega
  have hz : 3 * inv3 k = 1 + (if k % 2 == 0 then 2 else 1) * band k := by
    unfold inv3
    simp only [beq_iff_eq]
    split <;> simp_all <;> omega
  rw [hz]
  exact Nat.add_mul_mod_self_right _ _ _

theorem inv3_pow (k u : ℕ) : 3^u * (inv3 k)^u ≡ 1 [MOD band k] := by
  rw [← mul_pow]
  simpa only [one_pow] using (inv3_mod k).pow u

theorem off_mod (k u : ℕ) : 3^(u+1) * off k u ≡ (3^(u+1)+1)/2 [MOD band k] := by
  unfold off
  refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
  rw [mul_left_comm]
  simpa only [mul_one] using (inv3_pow k (u+1)).mul_left ((3^(u+1)+1)/2)

theorem odd_mod (k u i : ℕ) :
    3^(u+1)*((i+off k u) % band k) ≡ (3*(3^u*(2*i+1))+1)/2 [MOD band k] := by
  refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
  rw [mul_add]
  have he : (3*(3^u*(2*i+1))+1)/2 = 3^(u+1)*i + (3^(u+1)+1)/2 := by
    rw [show 3*(3^u*(2*i+1))+1 = 2*(3^(u+1)*i)+(3^(u+1)+1) by rw [pow_succ]; ring]
    exact Nat.mul_add_div (by decide) _ _
  rw [he]
  exact (off_mod k u).add_left _

end Strata.Term

/-!
The 54 weights in hundredths are from the mod81_opt row of
optimal_cnum_pareto.json in SatoriYoukai, collatz-step-differences-lean4.
The inequalities needed here are verified below.
-/
namespace Strata.Term

def weights : Nat := 0x7a601df0000016403770000051701c60000065f01700000017704c800000268028c000002b20167000001ad01fc00000458020d0000037a01b90000016002f50000043c01d200000568016d00000174050b00000341031b0000028f016f00000193021b00000320029c000006c00192000001820357000007c901ee000004d4015e000001650360000002590479000002e201980000029f0248000003a802330000
def cents (r : Nat) := (weights >>> (16*r)) &&& 65535

theorem cents_check : ∀ i : Fin 81, i.val % 3 ≠ 0 →
    350 ≤ cents i ∧ cents i ≤ 1993 ∧ cents i ≤ 2*cents (41*i.val % 81) ∧
    ∀ j : Fin 5, cut j (i.val % m j) * 100 ≤ 16*cents i := by
  decide +kernel

theorem m_dvd (q : ℕ) : m q ∣ 81 := pow_dvd_pow 3 (show min 4 q ≤ 4 by omega)

theorem m_mono {u v : ℕ} (h : u ≤ v) : m u ∣ m v :=
  pow_dvd_pow 3 (show min 4 u ≤ min 4 v by omega)

theorem m_step (q : ℕ) : m (q+1) ∣ 3 * m q := by
  unfold m
  rw [← pow_succ']
  exact pow_dvd_pow _ (by omega)

theorem cut_short (q x : ℕ) : cut q (x % m q) = cut (min 4 q) (x % m (min 4 q)) := by
  by_cases h : q ≤ 4
  · rw [min_eq_right h]
  rw [min_eq_left (by omega : 4 ≤ q)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ q)
  rw [add_comm]
  simp only [cut,m,min_eq_left (by omega : 4 ≤ j+4)]
  rfl

theorem cents_spec {r : ℕ} (hr : r < 81) (ht : r % 3 ≠ 0) :
    350 ≤ cents r ∧ cents r ≤ 1993 ∧ cents r ≤ 2*cents (41*r % 81) :=
  ⟨(cents_check ⟨r,hr⟩ ht).1,(cents_check ⟨r,hr⟩ ht).2.1,(cents_check ⟨r,hr⟩ ht).2.2.1⟩

theorem cut_cents {x : ℕ} (h : x % 3 ≠ 0) (q : ℕ) :
    cut q (x % m q) * 100 ≤ 16 * cents (x % 81) := by
  have hx : x % 81 % 3 ≠ 0 := by omega
  have H := (cents_check ⟨x % 81,by omega⟩ hx).2.2.2 ⟨min 4 q,by omega⟩
  dsimp only at H
  rw [Nat.mod_mod_of_dvd x (m_dvd _)] at H
  rw [cut_short]
  exact H

theorem by_two_mod (q x : ℕ) (he : x % 2 = 0) :
    41*x ≡ x/2 [MOD m q] := by
  apply Nat.ModEq.of_dvd (m_dvd q)
  unfold Nat.ModEq
  omega

theorem rho_mod (q x : ℕ) (he : x % 2 = 0) :
    rho q (x % m q) = x/2 % m q := by
  unfold rho
  exact ((Nat.mod_modEq x (m q)).mul_left 41).trans (by_two_mod _ _ he)

theorem om_mod (q x : ℕ) (ho : x % 2 = 1) :
    om q (x % m q) = (3*x+1)/2 % m (q+1) := by
  unfold om
  exact ((((Nat.mod_modEq x (m q)).mul_left' 3).of_dvd (m_step q)).add_right 1 |>.mul_left 41).trans
    (by_two_mod _ _ (by omega))

end Strata.Term

end A153330Goal3Proof
