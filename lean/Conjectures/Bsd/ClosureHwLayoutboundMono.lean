import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwLayoutboundMono : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U U' D D' c c' ζ g : ℝ), U' ≤ U → D ≤ D' → c' ≤ c → Conjectures.Bsd.SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g → Conjectures.Bsd.SeedTests.Window.LayoutBound S θ χ spin P X U' D' c' ζ g) := by
  intro S θ χ spin P X U U' D D' c c' ζ g hU hD hc h
  obtain ⟨R, hR⟩ := h
  refine ⟨R, ?_⟩
  intro n s x m σ hx hsep hm t a
  have hbase := hR n s x m σ
    (fun i hi => ⟨(hx i hi).1, le_trans (hx i hi).2 hU⟩) hsep hm t a
  refine le_trans ?_ (le_trans hbase ?_)
  · apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm p.1).le (hm p.2).le)
    have hw : (0:ℝ) ≤ Conjectures.Bsd.SeedTests.Window.width ^ 2 := sq_nonneg _
    have : Conjectures.Bsd.SeedTests.Window.width ^ 2 * c' ≤
        Conjectures.Bsd.SeedTests.Window.width ^ 2 * c :=
      mul_le_mul_of_nonneg_left hc hw
    linarith
  · exact mul_le_mul_of_nonneg_right hD
      (Finset.sum_nonneg fun i _ => sq_nonneg (m i))
