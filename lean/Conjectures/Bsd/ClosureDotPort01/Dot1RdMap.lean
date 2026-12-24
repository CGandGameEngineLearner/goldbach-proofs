import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
import Conjectures.Bsd.ClosureShaSeed01.GaloisAmbient
/- [NEED-PC1] Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 Pad/Global.lean L42-48 Apache-2.0; blob bf33273434b2ca949699b6165541fa2bedbf1d0c. -/
noncomputable section
namespace Dot1ShaPad
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
private theorem rdIso {F G : Type} [Field F] [Field G] [NumberField F] [NumberField G] (f : F ≃+* G) : rdLog F = rdLog G := by
  let g : F ≃ₐ[ℚ] G := { f with commutes' := by simp }
  rw [rdLog, rdLog, NumberField.discr_eq_discr_of_algEquiv F g, g.toLinearEquiv.finrank_eq]
theorem rdMap (K : Amb) [NumberField K] (g : AutC) : rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K :=
  (rdIso (K.equivMap _).toRingEquiv).symm
end Dot1ShaPad
