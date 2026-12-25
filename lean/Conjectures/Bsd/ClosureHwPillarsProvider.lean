import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwPillarsProvider : ((∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) → (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) → (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) → (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), e.Untwisted → (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r) → ∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) := by
  intro h1 h2 h3 h4 e r hr T hT
  set S := T ∩ {p | p ∉ e.bad} with hSdef
  have hbad : ∀ p ∈ S, p ∉ e.bad := fun p hp => hp.2
  have hfin : Sᶜ.Finite := by
    have hcompl : Sᶜ = Tᶜ ∪ ↑e.bad := by
      ext p
      simp only [hSdef, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_union, Finset.mem_coe]
      tauto
    rw [hcompl]
    exact hT.union (Finset.finite_toSet e.bad)
  refine ⟨S, Set.inter_subset_left, hfin, h1 e S hbad hfin,
    h2 e S hbad hfin, ?_⟩
  rcases hr with rfl | ⟨rfl, hu⟩
  · exact h3 e S hbad hfin
  · exact h4 e S hu hbad hfin
