-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.WeilMeasure

open Filter Topology Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Ram
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open Automorphic (IsChar)
namespace Prime
variable {p : Nat.Primes} {n : ℕ} {s : ℝ} {e g : LocalWeilGroupProdSphere p → ℂ}

abbrev gap (φ : LocalWeilGroupProdSphere p → ℂ) (x : LocalWeilGroupProdSphere p) : ℝ≥0∞ := .ofReal ((φ 1).re - (φ x).re)

theorem cpt (s : ℝ) : IsCompact (LocalRamificationGroup p s : Set (LocalWeilGroupProdSphere p)) := descends.compact s

theorem meas_gap (h : IsChar n g) : Measurable (gap g) :=
  (continuous_const.sub (continuous_re.comp h.continuous)).measurable.ennreal_ofReal

theorem gap_nonneg (h : IsChar n g) (x) : 0 ≤ (g 1).re - (g x).re := by
  rw [h.map_one, natCast_re]; exact sub_nonneg.2 ((re_le_norm _).trans (h.norm_le x))

theorem cnd_eq_log_mul_lintegral_gap (h : IsChar n g) : cnd g = .ofReal (Real.log (p : ℕ)) *
    (∫⁻ x, gap g x ∂m p 0 + ∫⁻ r in Set.Ioi 1, ∫⁻ x, gap g x ∂prob (LocalRamificationGroup p r)) := by
  rw [cnd, restrict_zero, lintegral_smul_measure, lintegral_add_measure, (descends (p := p)).lintegral_spread (meas_gap h), smul_eq_mul]

theorem lintegral_gap (h : IsChar n g) (s y) :
    ∫⁻ x, gap g (x * y) ∂prob (LocalRamificationGroup p s) = .ofReal (n - (∫ x, g (x * y) ∂prob (LocalRamificationGroup p s)).re) := by
  have i : Integrable (fun x => g (x * y)) (prob (LocalRamificationGroup p s)) := integrable_prob (cpt (p := p) s) (h.continuous.comp (continuous_mul_const y))
  have i' : Integrable (fun x => (g (x * y)).re) (prob (LocalRamificationGroup p s)) := i.re
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const _).sub' i') (.of_forall fun x => gap_nonneg h _),
    integral_sub (integrable_const _) i', h.map_one]
  exact congrArg _ (congrArg₂ _ (by simp) (integral_re i))

theorem one_le (h : IsChar n g) (h' : ¬Kills g (LocalRamificationGroup p s)) : 1 ≤ ∫⁻ x, gap g x ∂prob (LocalRamificationGroup p s) := by
  have : CompactSpace (LocalRamificationGroup p s) := isCompact_iff_compactSpace.1 (cpt (p := p) s)
  have : IsProbabilityMeasure (Measure.haarMeasure ⊤ : Measure (LocalRamificationGroup p s)) := ⟨Measure.haarMeasure_self⟩
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 (h.comp (LocalRamificationGroup p s).subtype continuous_subtype_val)
  obtain ⟨ρ, hρ, eρ⟩ := FiniteCoverTheory.Completion.exists_isUnitaryRep ⟨π, cπ⟩
  have t : ∀ x, LinearMap.trace ℂ _ (ρ x) = g x := fun x => (eρ x).symm.trans (eπ x)
  have i : ∫ x, g x ∂prob (LocalRamificationGroup p s) = Module.finrank ℂ ρ.invariants := by
    rw [prob, dite_eq_left (cpt (p := p) s), ← hρ.integral_trace (Measure.haarMeasure ⊤)]
    simp only [t]
    exact integral_map measurable_subtype_coe.aemeasurable h.continuous.aestronglyMeasurable
  have l : Module.finrank ℂ ρ.invariants < n := by
    simpa using Submodule.finrank_lt (s := ρ.invariants) fun k => h' fun x hx => by
      have : ρ ⟨x, hx⟩ = ρ 1 := LinearMap.ext fun v => by
        have : v ∈ ρ.invariants := k ▸ Submodule.mem_top
        rw [this, this]
      exact (t ⟨x, hx⟩).symm.trans (this ▸ t 1)
  have := lintegral_gap h s 1
  simp only [mul_one] at this
  rw [this, i, natCast_re, ENNReal.one_le_ofReal, le_sub_iff_add_le']
  exact_mod_cast l

end Prime
open GeneralLinearForms.Converse.Prime

end GeneralLinearForms.Converse
