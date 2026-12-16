import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace Conjectures.Goldbach.Type2MovingArcMask_aux

def hits (D : ℕ) (w x : ℝ) (c : ℕ × ℕ) : Prop :=
  0 < c.1 ∧ c.1 ≤ D ∧ c.2 ≤ c.1 ∧ c.2.Coprime c.1 ∧
    |(c.1 : ℝ) * x - (c.2 : ℝ)| ≤ w

theorem hits_mono {D D' : ℕ} {w w' x : ℝ} {c : ℕ × ℕ}
    (hD : D ≤ D') (hw : w ≤ w') (hc : hits D w x c) : hits D' w' x c :=
  ⟨hc.1, hc.2.1.trans hD, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.trans hw⟩

theorem center_unique {D : ℕ} {w x : ℝ} {c c' : ℕ × ℕ}
    (hsmall : 2 * (D : ℝ) * w < 1) (hc : hits D w x c) (hc' : hits D w x c') :
    c = c' := by
  rcases c with ⟨q, a⟩
  rcases c' with ⟨s, b⟩
  rcases hc with ⟨hq, hqD, _, haq, hqx⟩
  rcases hc' with ⟨hs, hsD, _, hbs, hsx⟩
  change |(q : ℝ) * x - a| ≤ w at hqx
  change |(s : ℝ) * x - b| ≤ w at hsx
  have hqR : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hsR : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ w := (abs_nonneg _).trans hqx
  have hsum : (q : ℝ) + (s : ℝ) ≤ 2 * (D : ℝ) := by
    have hqD' : (q : ℝ) ≤ D := by exact_mod_cast hqD
    have hsD' : (s : ℝ) ≤ D := by exact_mod_cast hsD
    linarith
  have hdet : |(a : ℝ) * s - (b : ℝ) * q| < 1 := by
    calc
      _ = |(q : ℝ) * ((s : ℝ) * x - b) - (s : ℝ) * ((q : ℝ) * x - a)| := by
        congr 1
        ring
      _ ≤ |(q : ℝ) * ((s : ℝ) * x - b)| + |(s : ℝ) * ((q : ℝ) * x - a)| :=
        abs_sub _ _
      _ ≤ ((q : ℝ) + s) * w := by
        rw [abs_mul, abs_mul, abs_of_nonneg hqR, abs_of_nonneg hsR, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hsx hqR) (mul_le_mul_of_nonneg_left hqx hsR)
      _ ≤ 2 * (D : ℝ) * w := mul_le_mul_of_nonneg_right hsum hw
      _ < 1 := hsmall
  have hdetInt : |(a : ℤ) * s - (b : ℤ) * q| < 1 := by exact_mod_cast hdet
  have zeroDet : (a : ℤ) * s - (b : ℤ) * q = 0 := by
    by_contra hn
    exact (not_le_of_gt hdetInt) (Int.one_le_abs hn)
  have heq : a * s = b * q := by
    exact_mod_cast sub_eq_zero.mp zeroDet
  have hqs : q ∣ s :=
    haq.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left q b)
  have hsq : s ∣ q :=
    hbs.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left s a)
  have hden : q = s := Nat.dvd_antisymm hqs hsq
  subst s
  exact Prod.ext rfl (Nat.mul_right_cancel hq heq)

end Conjectures.Goldbach.Type2MovingArcMask_aux

namespace Conjectures.Goldbach
open Type2MovingArcMask_aux

/-- After the largest arc family selects a center, both moving bounds can be
tested on that same center. The denominator and radius bounds may vary independently. -/
theorem Type2MovingArcMask {D D' : ℕ} {w w' x : ℝ} {c : ℕ × ℕ}
    (hsmall : 2 * (D' : ℝ) * w' < 1) (hD : D ≤ D') (hw : w ≤ w')
    (hc : hits D' w' x c) :
    (∃ c', hits D w x c') ↔ c.1 ≤ D ∧ |(c.1 : ℝ) * x - (c.2 : ℝ)| ≤ w := by
  constructor
  · rintro ⟨c', hc'⟩
    have eq := center_unique hsmall hc (hits_mono hD hw hc')
    rw [eq]
    exact ⟨hc'.2.1, hc'.2.2.2.2⟩
  · rintro ⟨hDen, hRad⟩
    exact ⟨c, hc.1, hDen, hc.2.2.1, hc.2.2.2.1, hRad⟩

end Conjectures.Goldbach
