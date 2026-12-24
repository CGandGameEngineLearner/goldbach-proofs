import Conjectures.Bsd.ClosureShaMonogenicDiscriminantStage
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
namespace Dot1Sha.DiscrReceiver
theorem padLocalDiff_of_internal_generator (K : Amb) [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) [Fact p.val.Prime] (d : ℕ) (ν : Fin d ≃ FinEmb K p)
    (T : NumberField.RingOfIntegers K →+* (Fin d → ↥(PadicComplexInt p.val)))
    (a : Algebra.adjoin ↥(PadicComplexInt p.val) (Set.range T))
    (ht : ∀ z : NumberField.RingOfIntegers K, ∀ i : Fin d, (T z i : Cp p) = ν i (z : K))
    (hmono : Algebra.adjoin ↥(PadicComplexInt p.val) {a} = ⊤) (e : Pad p) :
    localDiff K e = diffLog K p := by
  let A := Algebra.adjoin ↥(PadicComplexInt p.val) (Set.range T)
  have ha : A = Algebra.adjoin ↥(PadicComplexInt p.val)
      ({(a : Fin d → ↥(PadicComplexInt p.val))} : Set _) := by
    have hmap := congrArg (Subalgebra.map A.val) hmono
    rw [AlgHom.map_adjoin_singleton, Algebra.map_top, Subalgebra.range_val] at hmap
    exact hmap.symm
  obtain ⟨_, _, _, _, _, _, hgal⟩ :=
    Conjectures.Bsd.ClosureShaMonogenicDiscriminantStage K p d ν T (↑a) ht ha
  change localDiffAt (padRes K e) = diffLog K p
  exact (hgal (padRes K e)).symm
end Dot1Sha.DiscrReceiver
