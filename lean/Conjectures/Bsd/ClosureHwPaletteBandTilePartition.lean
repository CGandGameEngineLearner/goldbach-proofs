import Conjectures.Goldbach.BsdClosureExportArithTests

open Conjectures.Bsd.SeedTests.Window

/-- Tile partition proof following the approach in openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Assembly/Tiles.lean (Apache-2.0). -/
theorem Conjectures.Bsd.ClosureHwPaletteBandTilePartition : ∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (a x : ℝ), x ∈ Conjectures.Bsd.SeedTests.Window.band → ∃! i : Fin (P.n + 1), max ((i.val : ℝ) * P.period - P.wrap a) 0 < x ∧ x ≤ min ((i.val : ℝ) * P.period - P.wrap a + P.period) Conjectures.Bsd.SeedTests.Window.width ∧ P.wrap (x + a) = x - ((i.val : ℝ) * P.period - P.wrap a) := by

  intro P a x hx
  have hx' : 0 < x ∧ x ≤ width := hx
  have hp := P.period_pos
  have hmem (z : ℝ) : P.wrap z ∈ Set.Ioc 0 P.period := by
    simpa [Palette.wrap] using toIocMod_mem_Ioc hp 0 z
  have hwidth : (P.n : ℝ) * P.period = width := by
    unfold Palette.period
    have hn : (P.n : ℝ) ≠ 0 := by exact_mod_cast P.np.ne'
    field_simp
  let y := x + P.wrap a
  let j : ℤ := toIocDiv hp 0 y
  have hd : P.wrap y + (j : ℝ) * P.period = y :=
    toIocMod_add_toIocDiv_mul hp 0 y
  have hypos : 0 < y := by dsimp [y]; linarith [hx'.1, (hmem a).1]
  have hytop : y ≤ ((P.n : ℝ) + 1) * P.period := by
    calc
      y ≤ width + P.period := add_le_add hx'.2 (hmem a).2
      _ = _ := by rw [← hwidth]; ring
  have hj0 : 0 ≤ j := by
    by_contra hn
    have hj : j ≤ -1 := by omega
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right hj' hp.le
    linarith only [hd, hypos, (hmem y).2, hh]
  have hjtop : j ≤ (P.n : ℤ) := by
    by_contra hn
    have hj : (P.n : ℤ) + 1 ≤ j := by omega
    have hj' : (P.n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right hj' hp.le
    linarith only [hd, hytop, (hmem y).1, hh]
  let i : Fin (P.n + 1) := ⟨j.toNat, by omega⟩
  have hi : (i.val : ℝ) = (j : ℝ) := by
    change (j.toNat : ℝ) = (j : ℝ)
    exact_mod_cast Int.toNat_of_nonneg hj0
  let m : ℤ := toIocDiv hp 0 a
  have ha : P.wrap a + (m : ℝ) * P.period = a :=
    toIocMod_add_toIocDiv_mul hp 0 a
  have hw : P.wrap (x + a) = P.wrap y := by
    rw [show x + a = y + (m : ℝ) * P.period by dsimp [y]; linarith only [ha]]
    exact toIocMod_add_intCast_mul hp 0 y m
  have hAffine : P.wrap (x + a) = x - ((i.val : ℝ) * P.period - P.wrap a) := by
    rw [hw, hi]
    dsimp [y] at hd
    linarith only [hd]
  refine ⟨i, ⟨max_lt_iff.mpr ⟨?_, hx'.1⟩, le_min ?_ hx'.2, hAffine⟩, ?_⟩
  · rw [hi]
    dsimp [y] at hd
    linarith only [hd, (hmem y).1]
  · rw [hi]
    dsimp [y] at hd
    linarith only [hd, (hmem y).2]
  · intro k hk
    apply Fin.ext
    have he : (k.val : ℝ) * P.period = (i.val : ℝ) * P.period := by
      linarith only [hk.2.2, hAffine]
    have he' := mul_right_cancel₀ hp.ne' he
    exact_mod_cast he'
