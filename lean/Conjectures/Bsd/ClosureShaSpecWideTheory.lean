import Mathlib
import Conjectures.Bsd.ClosureExportShaSeedMainMega
import Conjectures.Bsd.ClosureShaSeedApproxTheory

/- The obstruction in ClosureShaSeedApproxTheory rules out a geometry
   before any choice of S, scale, or source fields. In particular this
   proves the conditional specification vacuously, without producing
   a wide arena for an actual elliptic curve. -/
theorem Conjectures.Bsd.ClosureShaSpecWideTheory : (Conjectures.Bsd.ShaSeedMainMega.Spec.WideTheory) := by
  constructor
  intro pads E
  exact (Conjectures.Bsd.SeedApproxObstruction.no_geo pads E).elim
