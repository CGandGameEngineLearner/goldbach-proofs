import Conjectures.Bsd.ClosureHwCellshortFlip.Proof.S6
theorem Conjectures.Bsd.ClosureHwCellshortFlip : (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) := by
  exact OddSite28.EC.pair29_site.1
