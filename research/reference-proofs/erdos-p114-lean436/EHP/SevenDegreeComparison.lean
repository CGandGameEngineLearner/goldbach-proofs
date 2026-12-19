module

public import EHP.SepticFineStripReduction
public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.All
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.All

@[expose] public section
noncomputable section
open Polynomial
open EHP.Certificates.SepticFineStrips

namespace EHP

/-- The sharp length comparison and its equality criterion for an arbitrary
monic complex polynomial of degree seven. -/
theorem septic_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7) :
    length p ≤ length (model 7) ∧ (length p = length (model 7) ↔ IsExtremalForm 7 p) :=
  septic_comparison_of_fine_strips SmallTop.heights SmallTop.cover
    LargeTop.heights LargeTop.cover p hp hd

end EHP
