import Mathlib

/-- Restores the registered lemma `L-square-packing-projection-radius`. -/

private lemma proj_radius (x y a b u v X Y : ℝ) (hab : a^2+b^2=1) (huv : u ≠ 0 ∨ v ≠ 0)
    (h1 : abs (a*(X-x)+b*(Y-y)) < 1/2) (h2 : abs ((-b)*(X-x)+a*(Y-y)) < 1/2) :
    abs (u*(X-x)+v*(Y-y)) < (abs (u*a+v*b) + abs (v*a-u*b))/2 := by
  have ha2 : a^2 = 1 - b^2 := by linarith
  have hkey : u * (X-x) + v * (Y-y) =
      (u*a+v*b) * (a*(X-x)+b*(Y-y)) + (v*a-u*b) * ((-b)*(X-x)+a*(Y-y)) := by
    ring_nf
    rw [ha2]
    ring
  have hnonzero : (u*a+v*b) ≠ 0 ∨ (v*a-u*b) ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hu : u = 0 := by
      have e : u = a*(u*a+v*b) - b*(v*a-u*b) := by
        ring_nf
        rw [ha2]
        ring
      rw [hc1, hc2] at e
      linarith
    have hv : v = 0 := by
      have e : v = b*(u*a+v*b) + a*(v*a-u*b) := by
        ring_nf
        rw [ha2]
        ring
      rw [hc1, hc2] at e
      linarith
    rcases huv with h | h
    · exact h hu
    · exact h hv
  have hA : 0 ≤ abs (u*a+v*b) := abs_nonneg _
  have hB : 0 ≤ abs (v*a-u*b) := abs_nonneg _
  rw [hkey]
  have htri : abs ((u*a+v*b) * (a*(X-x)+b*(Y-y)) + (v*a-u*b) * ((-b)*(X-x)+a*(Y-y)))
      ≤ abs (u*a+v*b) * abs (a*(X-x)+b*(Y-y))
        + abs (v*a-u*b) * abs ((-b)*(X-x)+a*(Y-y)) := by
    refine le_trans (abs_add_le _ _) (le_of_eq ?_)
    rw [abs_mul, abs_mul]
  have hstrict : abs (u*a+v*b) * abs (a*(X-x)+b*(Y-y))
        + abs (v*a-u*b) * abs ((-b)*(X-x)+a*(Y-y))
      < abs (u*a+v*b) * (1/2) + abs (v*a-u*b) * (1/2) := by
    rcases hnonzero with hz | hz
    · have hAp : 0 < abs (u*a+v*b) := abs_pos.mpr hz
      have s1 := mul_lt_mul_of_pos_left h1 hAp
      have s2 := mul_le_mul_of_nonneg_left (le_of_lt h2) hB
      linarith
    · have hBp : 0 < abs (v*a-u*b) := abs_pos.mpr hz
      have s1 := mul_le_mul_of_nonneg_left (le_of_lt h1) hA
      have s2 := mul_lt_mul_of_pos_left h2 hBp
      linarith
  have hfin : abs (u*a+v*b) * (1/2) + abs (v*a-u*b) * (1/2)
      = (abs (u*a+v*b) + abs (v*a-u*b))/2 := by ring
  linarith [htri, hstrict]

theorem Conjectures.SquarePacking.ProjectionRadius :
    let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let radius := fun (a b u v : ℝ) => (|u*a+v*b| + |v*a-u*b|)/2; ∀ x y a b u v X Y : ℝ, a^2+b^2=1 → (u ≠ 0 ∨ v ≠ 0) → inside x y a b X Y → |u*(X-x)+v*(Y-y)| < radius a b u v := by
  dsimp only
  intro x y a b u v X Y hab huv hin
  exact proj_radius x y a b u v X Y hab huv hin.1 hin.2
