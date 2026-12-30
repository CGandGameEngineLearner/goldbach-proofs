import FlagsAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Field WordComparison GRPoint
noncomputable section
theorem restrict_sector {F V U W : Type} [Field F] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (B : DualFrame (absoluteGaloisGroup F) V)
    (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
    (R : ∀ n, LegMaps W (absoluteGaloisGroup F) B.G B.J n)
    (e : U →ₗ[ℂ] W) (he : Function.Injective e)
    (ht : ∀ i u, e (wordOperator L i u) = wordOperator R i (e u))
    (support : SectorSupport B R) : SectorSupport B L := by
  intro g f hz
  apply LinearMap.ext
  intro y
  apply he
  let w := wordOfTest B.sub f (fun _ => g)
  change e (wordOperator L w y) = e 0
  have hw : wordOperator R w = 0 := support g f hz
  rw [ht,hw,map_zero]
  rfl

#print axioms restrict_sector
