import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Conjectures.Bsd.ShaAvInitialL2V1

-- Specification note. In this version, FQ.Pool.Prediction is arbitrary.
-- Once a station supplies a mill, the first conjunct of Flux.Theorem
-- forces every proposition, even the constantly false prediction.
-- This proves the conditional statement and also exposes why a restriction
-- on admissible predictions is needed for a substantive pricing argument.
set_option maxHeartbeats 2000000 in
theorem Conjectures.Bsd.InitL2Plans : (Conjectures.Bsd.ShaAvInitialL2V1.BlockPlans) := by
  intro flux _music roster
  obtain ⟨K, hK, dock⟩ := roster
  refine ⟨K, hK, ?_⟩
  intro u hu p
  letI : Field u.F.K := u.F.field
  letI : NumberField u.F.K := u.F.nf
  obtain ⟨d, _⟩ := dock u.stage (by rw [← hu]; rfl) u.invites.complex
  let a := d.station.toPlates
  let z : FQ.Input := ⟨a.G, a.kC, a.C⟩
  let m : FQ.Mill z := ⟨a.C, a.V a.K0⟩
  let r : FQ.Pool z := ⟨u.n, fun _ => False⟩
  exact False.elim (flux.1 m r)
