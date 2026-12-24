import Conjectures.Goldbach.BsdClosurePlaceUnramIffInertia
import Conjectures.Goldbach.BsdClosurePlaceApiDifflog
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
namespace DOT1.RdLogGoodPlace
open NumberField Module
open OAI.NumberTheory.RankCircuits
open scoped BigOperators
theorem unram_of_finite_inertia_fixes {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : Nat.Primes} (v : FinEmb K p)
    (h : ∀ σ : Gal(K/ℚ), IsInertia v σ → ∀ x : K, σ x = x) : Unram K p := by
  apply (Conjectures.Goldbach.BsdClosurePlaceUnramIffInertia v).2
  intro σ hσ
  apply AlgEquiv.ext
  intro x
  simpa using h σ hσ x
theorem rd_le_of_good_place_fixes (K : Type) [Field K] [NumberField K]
    [IsGalois ℚ K] (S : Finset Nat.Primes)
    (h : ∀ p, p ∉ S → ∃ v : FinEmb K p,
      ∀ σ : Gal(K/ℚ), IsInertia v σ → ∀ x : K, σ x = x) :
    rdLog K ≤ Real.log (finrank ℚ K) + ∑ p ∈ S, Real.log p.val := by
  apply Conjectures.Goldbach.BsdClosurePlaceApiDifflog.{0,0}.2 K S
  intro p hp
  obtain ⟨v,hv⟩ := h p hp
  exact unram_of_finite_inertia_fixes v hv
end DOT1.RdLogGoodPlace
