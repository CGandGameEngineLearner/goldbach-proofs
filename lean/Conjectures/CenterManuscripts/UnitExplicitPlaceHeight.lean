import Mathlib
import Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.Gyory
import Conjectures.CenterManuscripts.UnitGyoryComparison
import Conjectures.CenterManuscripts.UnitRegulatorEnvelope
import Conjectures.CenterManuscripts.UnitPrimeNormProduct

/- Assembly from verified modules of this directory. Take for the finite
   support the places at which the integer is not a unit. The product of
   their norms divides a power of the integer, the regulator envelope bounds
   the localized regulator, and the comparison of constants turns the height
   bound with arbitrary support into the coarse bound. -/

theorem Conjectures.CenterManuscripts.UnitExplicitPlaceHeight : (by
  classical
  exact let W := fun {K : Type} [Field K] [NumberField K] (m : ℕ) (x : K) => x ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v (m : K) = 1 → v x = 1; let major := fun (K : Type) [Field K] [NumberField K] (r : ℕ) => 0 < r ∧ (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K ≤ r; let B := fun (d m r : ℕ) => let p := m^d; let s := d+p; let b := r*p; d*(16*d*s)^(2*(s+3))*p*(1+b)*b; ∀ (K : Type) [Field K] [NumberField K], ∀ (m r : ℕ), 0 < m → major K r → ∀ x : K, W m x → W m (1-x) → Height.logHeight₁ x ≤ (B (Module.finrank ℚ K) m r : ℝ)) := by
  classical
  intro W major B K _ _ m r hm hr x hx hy
  obtain ⟨T, hTmem, hdvd⟩ := Conjectures.CenterManuscripts.UnitPrimeNormProduct K m hm
  have hsupp : ∀ v : NumberField.FinitePlace K, v ∉ T → v x = 1 ∧ v (1 - x) = 1 := by
    intro v hv
    have hv1 : v (m : K) = 1 := by
      by_contra h
      exact hv ((hTmem v).mpr h)
    exact ⟨hx.2 v hv1, hy.2 v hv1⟩
  have hg := Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.Gyory.main K T x hx.1 hy.1 hsupp
  obtain ⟨hs, hp, hR0, hR1⟩ := Conjectures.CenterManuscripts.UnitRegulatorEnvelope K T r hr
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hpow : 0 < m ^ Module.finrank ℚ K := pow_pos hm _
  have hle : (∏ v ∈ T, Ideal.absNorm v.maximalIdeal.asIdeal) ≤ m ^ Module.finrank ℚ K :=
    Nat.le_of_dvd hpow hdvd
  refine hg.trans (Conjectures.CenterManuscripts.UnitGyoryComparison _ m r _ _ _ hd hm hr.1
    (hs.trans (Nat.add_le_add_left hle _)) (hp.trans hle) hR0 (hR1.trans ?_))
  exact_mod_cast Nat.mul_le_mul_left r hle
