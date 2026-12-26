import Conjectures.Oeis.A153330Goal3.Strata.Threshold
import Conjectures.Oeis.A153330Goal3.Strata.Path

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Term

variable {k n d w q r x y z a i : ℕ}

/-- Homogeneous propagation of a level equal to w / (16 d). -/
def Passed : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, x, w, d => x % 3 ≠ 0 ∧ 16*cents (x % 81)*d ≤ 100*w
  | k+1, x, w, d => x % 3 ≠ 0 ∧ 16*cents (x % 81)*d ≤ 100*w ∧
    Passed k (shortcutStep x) (if x % 2 = 0 then w else 3*(w+16*d)) (2*d)

theorem Passed.here (h : Passed k x w d) (q : ℕ) : cut q (x % m q) * d ≤ w := by
  have h' : x % 3 ≠ 0 ∧ 16*cents (x % 81)*d ≤ 100*w := by
    cases k with
    | zero => exact h
    | succ k => rw [Passed] at h; exact ⟨h.1,h.2.1⟩
  have he := (Nat.mul_le_mul_right d (cut_cents h'.1 q)).trans h'.2
  rw [mul_comm _ 100,mul_assoc] at he
  omega

theorem step_even (h : x % 2 = 0) : shortcutStep x = x/2 := by
  rw [shortcutStep,ite_eq_right (by omega : ¬ x % 2 = 1)]

theorem step_odd (h : x % 2 = 1) : shortcutStep x = (3*x+1)/2 := by
  rw [shortcutStep,ite_eq_left h]

theorem odd_cut {a b d : ℕ} (h : a * (2*d) ≤ 3*(b+16*d)) :
    (a * 341 / 512 - 16)*d ≤ b := by
  have he := Nat.mul_le_mul_right d (Nat.mul_div_le (a*341) 512)
  rw [mul_assoc, mul_comm a, mul_assoc] at he
  rw [mul_left_comm] at h
  rw [Nat.sub_mul,mul_comm a 341]
  omega

theorem Passed.need_le (h : Passed k x w d) (q : ℕ) :
    need k q (x % m q) x * d ≤ w := by
  induction k generalizing x w d q with
  | zero => exact h.here q
  | succ k ih =>
    have hc := h.here q
    rw [Passed] at h
    have hs := h.2.2
    rw [need]
    split
    next he =>
      rw [ite_eq_left he, step_even he] at hs
      rw [rho_mod _ _ he, ← Nat.mul_max_mul_right]
      exact max_le hc (by rw [mul_assoc]; exact ih hs q)
    next he =>
      have ho : x % 2 = 1 := by omega
      rw [ite_eq_right he,step_odd ho] at hs
      rw [om_mod _ _ ho, ← Nat.mul_max_mul_right]
      apply max_le hc
      apply odd_cut
      have he' := ih hs (min 4 (q+1))
      simp only [m,← min_assoc,min_self] at he' ⊢
      exact he'

theorem advance_even (n x y a : ℕ) (h : x ≡ y + a*2 [MOD 2*n]) :
    x/2 ≡ y/2 + a [MOD n] := by
  have ht := halve h
  rwa [Nat.add_mul_div_right _ _ (by decide : 0 < 2)] at ht

theorem advance_odd (n x y a : ℕ) (h : x ≡ y + a*2 [MOD 2*n]) :
    (3*x+1)/2 ≡ (3*y+1)/2 + 3*a [MOD n] := by
  have ht := halve ((h.mul_left 3).add_right 1)
  rwa [show 3*(y+a*2)+1 = (3*y+1)+3*a*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)] at ht

end Strata.Term

end A153330Goal3Proof
