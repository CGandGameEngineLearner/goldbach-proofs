import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwBudgetsSlackDeliver
import Conjectures.Bsd.ClosureHwCellshortDivert
import Conjectures.Bsd.ClosureHwCelllongDivert
import Conjectures.Bsd.ClosureHwUntwistedFlipClear

theorem Conjectures.Bsd.ClosureHwAirbudgetsPillars : (∀ (e : Conjectures.Bsd.SeedEc.Env), OAI.NumberTheory.RankCircuits.Assembly.Budgets (e.bad : Set Nat.Primes)ᶜ e.θ e.flip (e.r : ℝ) → (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) ∧ (e.Untwisted → ∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r) ∧ ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) := by
  intro e hb
  obtain ⟨hsc, hsf, hlong⟩ := Conjectures.Bsd.ClosureHwBudgetsSlackDeliver
    (e.bad : Set Nat.Primes)ᶜ e.θ e.flip (e.r : ℝ) hb (by exact_mod_cast e.r_pos)
  have hsub : ∀ S : Set Nat.Primes, (∀ p : Nat.Primes, p ∈ S → p ∉ e.bad) →
      S ⊆ (e.bad : Set Nat.Primes)ᶜ := by
    intro S hS p hp
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    exact hS p hp
  have hfin : ∀ S : Set Nat.Primes, Sᶜ.Finite →
      ((e.bad : Set Nat.Primes)ᶜ \ S).Finite := by
    intro S hS
    exact hS.subset (fun p hp => hp.2)
  have short_clear : ∀ S : Set Nat.Primes,
      (∀ p : Nat.Primes, p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
      Conjectures.Bsd.SeedTests.Window.CellShort S e.θ
        Conjectures.Bsd.SeedTests.Window.clear := by
    intro S hS hSf
    exact Conjectures.Bsd.ClosureHwCellshortDivert _ S e.θ _ (hsub S hS)
      (hfin S hSf) hsc
  have short_flip : ∀ S : Set Nat.Primes,
      (∀ p : Nat.Primes, p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
      Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip := by
    intro S hS hSf
    exact Conjectures.Bsd.ClosureHwCellshortDivert _ S e.θ _ (hsub S hS)
      (hfin S hSf) hsf
  have long_zero : ∀ S : Set Nat.Primes,
      (∀ p : Nat.Primes, p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
      Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0 := by
    intro S hS hSf
    exact Conjectures.Bsd.ClosureHwCelllongDivert _ S e.θ _ 0 (hsub S hS)
      (hfin S hSf) (hlong 0 (Or.inl rfl))
  have long_rank : e.Untwisted → ∀ S : Set Nat.Primes,
      (∀ p : Nat.Primes, p ∈ S → p ∉ e.bad) → Sᶜ.Finite →
      Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r := by
    intro hu S hS hSf
    exact Conjectures.Bsd.ClosureHwCelllongDivert _ S e.θ _ e.r (hsub S hS)
      (hfin S hSf) (hlong e.r (Or.inr ⟨le_refl _,
        Conjectures.Bsd.ClosureHwUntwistedFlipClear e hu⟩))
  refine ⟨short_clear, short_flip, long_zero, long_rank, ?_⟩
  intro r hr T hT
  set S := T ∩ (e.bad : Set Nat.Primes)ᶜ with hSdef
  have hbad : ∀ p : Nat.Primes, p ∈ S → p ∉ e.bad := by
    intro p hp
    have := hp.2
    simpa using this
  have hSf : Sᶜ.Finite := by
    have hcompl : Sᶜ = Tᶜ ∪ (e.bad : Set Nat.Primes) := by
      ext p
      simp only [hSdef, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union,
        Finset.mem_coe]
      tauto
    rw [hcompl]
    exact hT.union (Finset.finite_toSet e.bad)
  refine ⟨S, Set.inter_subset_left, hSf, short_clear S hbad hSf,
    short_flip S hbad hSf, ?_⟩
  rcases hr with rfl | ⟨rfl, hu⟩
  · exact long_zero S hbad hSf
  · exact long_rank hu S hbad hSf
