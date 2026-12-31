import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S6
theorem Conjectures.Bsd.ClosureHwCellshortClear : (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) := by
  exact OddSite28.EC.pair29_site.2
