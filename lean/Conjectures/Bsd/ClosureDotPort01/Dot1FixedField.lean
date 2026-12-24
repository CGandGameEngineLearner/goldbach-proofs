import Conjectures.Bsd.ClosureShaGaloisOfConj
import Conjectures.Bsd.ClosureShaMemIffFixed
/- [NEED-PC1] Fixed field receiver, exact official source pins recorded in handoff. -/
noncomputable section
namespace Dot1ShaFixed
open OAI.NumberTheory.ShaFiniteness
theorem fixed_field (K : Amb) : invariants (fixer K : Set AutC) = K := by
  ext z
  change (∀ g : AutC, Fixes g K → g z = z) ↔ z ∈ K
  exact (Conjectures.Bsd.ClosureShaMemIffFixed (K := K) (z := z)).symm
end Dot1ShaFixed
