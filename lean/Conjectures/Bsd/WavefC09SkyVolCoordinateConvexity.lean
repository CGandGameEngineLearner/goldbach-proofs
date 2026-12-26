import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolCoordinateConvexity :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι : Type} [Finite ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι), (∀ (x y w : ℝ), 0 ≤ w → w ≤ 1 → S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i (w * x + (1 - w) * y)) ≤ w * S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i x) + (1 - w) * S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i y)) ∧ (∀ (x y z wx wy wz : ℝ), 0 ≤ wx → 0 ≤ wy → 0 ≤ wz → wx + wy + wz = 1 → S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i (wx * x + wy * y + wz * z)) ≤ wx * S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i x) + wy * S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i y) + wz * S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i z)) ∧ (∀ (s t u : ℝ), s < t → t < u → (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s)) / (t - s) ≤ (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i u) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t)) / (u - t))) := by
  intro G a S _
  intro ι _ E' hE k i
  have hc := Sky.Basic.convex (S := S) hE k i
  have htwo : ∀ (x y w : ℝ), 0 ≤ w → w ≤ 1 →
      S.vol E' (k + atOne i (w * x + (1 - w) * y)) ≤
        w * S.vol E' (k + atOne i x) +
          (1 - w) * S.vol E' (k + atOne i y) := by
    intro x y w hw hw1
    have h : S.vol E' (k + atOne i (w * x + (1 - w) * y)) ≤
        w * S.vol E' (k + atOne i x) +
          (1 - w) * S.vol E' (k + atOne i y) := by
      have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) hw
        (show (0 : ℝ) ≤ 1 - w by linarith)
        (show w + (1 - w) = 1 by ring)
      simpa [smul_eq_mul] using h
    exact h
  refine ⟨htwo, fun x y z wx wy wz hwx hwy hwz hwsum => ?_,
    fun s t u hst htu => ?_⟩
  · by_cases hwx1 : wx = 1
    · have hwy0 : wy = 0 := by linarith
      have hwz0 : wz = 0 := by linarith
      rw [hwx1, hwy0, hwz0]
      simp only [one_mul, zero_mul, add_zero]
      exact le_rfl
    · have hlt : wx < 1 := lt_of_le_of_ne (by linarith) hwx1
      have hpos : (0 : ℝ) < 1 - wx := by linarith
      have harg : wx * x + wy * y + wz * z =
          wx * x + (1 - wx) * ((wy / (1 - wx)) * y +
            (wz / (1 - wx)) * z) := by
        field_simp
        linarith [hwsum]
      have hwy' : 0 ≤ wy / (1 - wx) := by positivity
      have hwz' : 0 ≤ wz / (1 - wx) := by positivity
      have hsum' : wy / (1 - wx) + wz / (1 - wx) = 1 := by
        field_simp
        linarith [hwsum]
      have h1 := htwo x ((wy / (1 - wx)) * y + (wz / (1 - wx)) * z)
        wx hwx (le_of_lt hlt)
      have h2 : S.vol E' (k + atOne i
            ((wy / (1 - wx)) * y + (wz / (1 - wx)) * z)) ≤
          (wy / (1 - wx)) * S.vol E' (k + atOne i y) +
            (wz / (1 - wx)) * S.vol E' (k + atOne i z) := by
        have h := htwo y z (wy / (1 - wx)) hwy' (by linarith [hsum', hwz'])
        have heq : 1 - wy / (1 - wx) = wz / (1 - wx) := by
          linarith [hsum']
        rwa [heq] at h
      rw [harg]
      have h3 : (1 - wx) * S.vol E' (k + atOne i
            ((wy / (1 - wx)) * y + (wz / (1 - wx)) * z)) ≤
          wy * S.vol E' (k + atOne i y) +
            wz * S.vol E' (k + atOne i z) := by
        have h := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
        have e1 : (1 - wx) * ((wy / (1 - wx)) *
            S.vol E' (k + atOne i y)) =
            wy * S.vol E' (k + atOne i y) := by
          field_simp
        have e2 : (1 - wx) * ((wz / (1 - wx)) *
            S.vol E' (k + atOne i z)) =
            wz * S.vol E' (k + atOne i z) := by
          field_simp
        linarith [h, e1, e2]
      linarith [h1, h3]
  · have hpos1 : (0 : ℝ) < t - s := by linarith
    have hpos2 : (0 : ℝ) < u - t := by linarith
    have hpos3 : (0 : ℝ) < u - s := by linarith
    have hw : (0 : ℝ) ≤ (u - t) / (u - s) := by positivity
    have hw1 : (u - t) / (u - s) ≤ 1 := by
      rw [div_le_one hpos3]
      linarith
    have harg : ((u - t) / (u - s)) * s +
        (1 - (u - t) / (u - s)) * u = t := by
      field_simp
      ring
    have h := htwo s u ((u - t) / (u - s)) hw hw1
    rw [harg] at h
    have heq : 1 - (u - t) / (u - s) = (t - s) / (u - s) := by
      field_simp
      ring
    rw [heq] at h
    rw [div_le_iff₀ hpos1, div_mul_eq_mul_div, le_div_iff₀ hpos2]
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos3)
    have e1 : (u - s) * (((u - t) / (u - s)) *
        S.vol E' (k + atOne i s)) =
        (u - t) * S.vol E' (k + atOne i s) := by
      field_simp
    have e2 : (u - s) * (((t - s) / (u - s)) *
        S.vol E' (k + atOne i u)) =
        (t - s) * S.vol E' (k + atOne i u) := by
      field_simp
    nlinarith [hmul, e1, e2, hpos1, hpos2]
