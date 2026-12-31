-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerParameters
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.LocalTwists
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LevelConductor
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Pow
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal
theorem deltaParam {B : DeltaBase} (hs : B.St_sym) {b : ℕ → ℂ}
    (A : DeltaAdelic b) (h : DeltaEquation b) (m : ℕ) :
    ∃ σ : Rep B.Z (m + 1), Schur σ ∧ (∀ t, σ (B.Z.real t) = 1) ∧
      ∃ ε, B.Data (trc σ) (fun p => sym m (roots (1 : DirichletCharacter ℂ 1) b p))
        ((ArchimedeanType.hol 11).shifts 0 m) (fun _ => 0) ε := by
  obtain ⟨ρ, s, ev, one⟩ := B.form 11 1 1 b (by decide) one_pos A
  obtain ⟨T, -, k, q, n, i⟩ := exists_sym m
  have s' (t) : (T.comp ρ) (B.Z.real t) = 1 := (congrArg T (s t)).trans (map_one T)
  have D := hs b ρ m _ h ev (isChar_traceCharacter (T.comp ρ))
    (fun t => by rw [trc, trc, s', map_one]) fun z => k (ρ z)
  refine ⟨T.comp ρ, ⟨m.succ_pos, fun M c => ?_⟩, s', D⟩
  refine i.2 M fun g => ?_
  obtain ⟨z, x⟩ := one rfl _ (n g)
  exact show Commute M (T (q g)).1 from x ▸ c z

end Pow
end GeneralLinearForms.ClassicalNewforms
