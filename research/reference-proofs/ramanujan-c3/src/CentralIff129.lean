import CorrectedIff129
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

include hc in
theorem central_iff [Module.Finite ℂ V] (hz : z.val ∈ B.J) :
    CorrectedMatch s p t Q z ↔ TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  apply corrected_iff s p t Q z hc hz
  intro a
  apply tangent_commute Q.tangent
  intro x hx
  have e : Commute z.val x := congrArg Subtype.val (hc ⟨x,B.sub hx⟩).eq
  exact e.zpow_left a

#print axioms central_iff
