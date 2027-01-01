import RawCorrected129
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
theorem corrected_iff [Module.Finite ℂ V] (hz : z.val ∈ B.J)
    (hn : ∀ a : ℤ, conjMap (z.val ^ a) Q.N = Q.N) :
    CorrectedMatch s p t Q z ↔ TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  refine ⟨corrected_raw s p t Q z,?_⟩
  rintro ⟨g,hg,hf,n,h2,hN,ha⟩
  let P := correctedWD p Q z hc hz hn g hg hf.1
  have hw : WDRestriction s p t P := by
    refine ⟨?_,n,h2,?_,?_⟩
    · change FrobeniusPart (conjMap g.val
        ((z ^ (p.frame.degree p.frame.frob).toAdd).val * (Q.r p.frame.frob).val).val) _
      rw [p.frame.degree_frob,zpow_one]
      exact hf
    · change (conjMap g.val Q.N)^n = 0
      rw [← conjugate_power,hN,map_zero]
    intro a
    have e : (p.frame.degree a.val).toAdd = 0 := congrArg Multiplicative.toAdd a.property
    rw [ha,conjugate_product,conjugate_truncated]
    change _ = conjMap g.val
      ((z ^ (p.frame.degree a.val).toAdd).val * (Q.r a.val).val).val * _
    rw [e,zpow_zero,Subgroup.coe_one,one_mul]
    rfl
  refine ⟨P,⟨hw,g⁻¹,B.J.inv_mem hg,?_,conjugate_cancel g.val Q.N⟩,
    fun R h => same_restriction s p t P R h.1 hw⟩
  intro w
  change g⁻¹ * (g * degreeAction p z Q.r hc w * g⁻¹) * (g⁻¹)⁻¹ =
    degreeAction p z Q.r hc w
  group

#print axioms corrected_iff
