import Mathlib
open Finset

theorem Conjectures.CenterManuscripts.UnitGyoryComparison : (by
  classical
  exact let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; let B := fun (d m r : ℕ) => let p := m^d; let s := d+p; let b := r*p; d*(16*d*s)^(2*(s+3))*p*(1+b)*b; ∀ (d m r s p : ℕ) (u : ℝ), 0 < d → 0 < m → 0 < r → s ≤ d+m^d → p ≤ m^d → 0 < u → u ≤ ((r*m^d : ℕ) : ℝ) → C d s p u ≤ (B d m r : ℝ)) := by
  classical
  intro C B d m r s p u hd hm hr hs hp hu h
  have h1 : (1:ℝ) ≤ ↑(r*m^d : ℕ) := by
    exact_mod_cast (show 1 ≤ r*m^d by exact Nat.succ_le_of_lt (by positivity))
  have q : max 1 (Real.log u) / max 1 (Real.log p) ≤ ↑(r*m^d : ℕ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < max 1 (Real.log p))).mpr
    exact (max_le h1 (by linarith [Real.log_le_sub_one_of_pos hu])).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  have a : (16*d*s)^(2*(s+3)) ≤ (16*d*(d+m^d))^(2*(d+m^d+3)) := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs) _).trans
    apply Nat.pow_le_pow_right (by positivity)
    omega
  dsimp [C,B]
  push_cast at h q ⊢
  have aa : (16*(d:ℝ)*s)^(2*(s+3)) ≤ (16*(d:ℝ)*(d+(m:ℝ)^d))^(2*(d+m^d+3)) := by
    exact_mod_cast a
  have pp : (p:ℝ) ≤ (m:ℝ)^d := by exact_mod_cast hp
  gcongr

