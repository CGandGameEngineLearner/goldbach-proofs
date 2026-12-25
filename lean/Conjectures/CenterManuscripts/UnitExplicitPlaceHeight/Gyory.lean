import Mathlib
import Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.LogBound
import Conjectures.CenterManuscripts.UnitArchimedeanLogBound
import Conjectures.CenterManuscripts.UnitSmallPlace
import Conjectures.CenterManuscripts.UnitReducedCoordinates

/- Assembly from verified modules of this directory. Order the two units by
   height. A unit of positive height has a place carrying at least the
   average negative logarithm. The smaller unit has a controlled
   multiplicative expansion in reduced coordinates. The archimedean and the
   finite place bounds then give the same explicit majorant. -/

theorem Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.Gyory.main : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let p := max 1 (T.sup (fun v => N v)); ∀ x : K, x ≠ 0 → 1-x ≠ 0 → (∀ v : NumberField.FinitePlace K, v ∉ T → v x = 1 ∧ v (1-x) = 1) → Height.logHeight₁ x ≤ C (Module.finrank ℚ K) s p (R T)) := by
  classical
  intro N R C K _ _ T s p x hx hy hT
  have hred := Conjectures.CenterManuscripts.UnitReducedCoordinates K T
  have hR : 0 < R T := hred.1
  have hC : 0 ≤ C (Module.finrank ℚ K) s p (R T) := by
    have hu : 0 ≤ R T := hR.le
    have hq : 0 ≤ max 1 (Real.log (R T)) / max 1 (Real.log (p : ℝ)) :=
      div_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
    change 0 ≤ ((Module.finrank ℚ K : ℕ) : ℝ) * (16 * (Module.finrank ℚ K : ℕ) * (s : ℝ)) ^ (2 * (s + 3)) * (p : ℝ) * (1 + max 1 (Real.log (R T)) / max 1 (Real.log (p : ℝ))) * R T
    have h1 : (0 : ℝ) ≤ 1 + max 1 (Real.log (R T)) / max 1 (Real.log (p : ℝ)) := by linarith
    positivity
  have key : ∀ a b : K, a + b = 1 → (a ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v a = 1) →
      (b ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v b = 1) →
      Height.logHeight₁ b ≤ Height.logHeight₁ a →
      Height.logHeight₁ a ≤ C (Module.finrank ℚ K) s p (R T) := by
    intro a b hab ha hb hle
    rcases le_or_gt (Height.logHeight₁ a) 0 with h0 | hpos
    · exact h0.trans hC
    obtain ⟨hs, hplace⟩ := Conjectures.CenterManuscripts.UnitSmallPlace K T a ha hpos
    have hE := hred.2 hs b hb
    rcases hplace with harch | hfin
    · exact Conjectures.CenterManuscripts.UnitArchimedeanLogBound K T a b hab ha hb hle hpos hs hE harch
    · exact Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.LogBound.main K T a b hab ha hb hle hpos hs hE hfin
  have ux : x ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v x = 1 := ⟨hx, fun v hv => (hT v hv).1⟩
  have uy : 1 - x ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v (1 - x) = 1 :=
    ⟨hy, fun v hv => (hT v hv).2⟩
  rcases le_or_gt (Height.logHeight₁ (1 - x)) (Height.logHeight₁ x) with h | h
  · exact key x (1 - x) (by ring) ux uy h
  · exact h.le.trans (key (1 - x) x (by ring) uy ux h.le)
