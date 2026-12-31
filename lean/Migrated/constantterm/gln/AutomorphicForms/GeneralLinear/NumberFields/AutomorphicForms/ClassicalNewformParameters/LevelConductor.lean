-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanRationality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FunctionalEquationUniqueness

open NumberField Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open Automorphic (IsChar)
open FiniteCoverTheory.Statement
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Match

theorem data (B : DeltaBase) {b : ℕ → ℂ} (h : DeltaEquation b)
    {d φ β μ a ε} (c : IsChar d φ) (D : B.Data φ β μ a ε)
    (ev : ∀ᶠ p : Nat.Primes in cofinite, β p = roots (1 : DirichletCharacter ℂ 1) b p) :
    (∀ p : Nat.Primes, β p = roots (1 : DirichletCharacter ℂ 1) b p) ∧
    μ = (ArchimedeanType.hol 11).shifts 0 1 ∧
    (∀ p : Nat.Primes, a p = (1 : ℕ).factorization p) ∧ ε = 1 := by
  unfold DeltaEquation at h
  obtain ⟨h1, h2, h3, h4⟩ := s_uniq _ _ _ _ _ _ _ _ (WeakFunctionalEquation.of_eqn D.2.1) h ev
  exact ⟨congrFun h1, h2, fun p => seven B c D h3 p p.2, h4⟩

end Match
open Match

theorem s_deltaMatch (B : DeltaBase) (hd : B.St_data) : B.St_deltaMatch := by
  intro b ρ h ev
  have c : IsChar 2 fun z => (ρ z).1.trace := ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous, fun z => (ρ z).2, fun _ => rfl⟩
  obtain ⟨β, μ, a, ε, D⟩ := B.exists_data c
  obtain ⟨_, r1⟩ := D.2.1.roots
  obtain ⟨h1, rfl, h3, rfl⟩ := data B h c D (((hd _ _ _ _ _ _ c D).1.and ev).mono fun p ⟨x, y⟩ => GeneralLinearForms.Proofs₂.SatakeMultisetEvaluation.p2 _ _
    (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 p).2 0 m).1 rfl) fun m => (Multiset.mem_filter.1 m).2 rfl) fun j _ =>
      (x j).symm.trans (by rw [← y, ← GaussianFoundations.Motives.Induction.trace_pow, map_pow]; rfl))
  simpa only [DeltaBase.Data, h1, h3] using D

end GeneralLinearForms.ClassicalNewforms
