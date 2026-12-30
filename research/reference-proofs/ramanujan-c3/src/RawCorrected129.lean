import Rebased129
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

theorem corrected_raw (h : CorrectedMatch s p t Q z) :
    TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  obtain ⟨P,⟨hw,g,hg,hr,hn⟩,_⟩ := h
  have hm : FullMatchAt s p t P := by
    refine ⟨P,hw,1,B.J.one_mem,by simp,?_⟩
    simp [conjMap]
  refine (twist_match_iff s p t P _ _ _ g⁻¹ (B.J.inv_mem hg) ?_ ?_).mp hm
  · intro w
    have e : g.val * (P.r w).val * g.val⁻¹ =
        z.val ^ (p.frame.degree w).toAdd * (Q.r w).val := congrArg Subtype.val (hr w)
    rw [← e]
    change g.val⁻¹ * (g.val * (P.r w).val * g.val⁻¹) * (g.val⁻¹)⁻¹ = _
    group
  · rw [← hn]
    exact conjugate_cancel _ _

theorem same_restriction [Module.Finite ℂ V] (P : LocalWD p.frame (localDual B p))
    (hp : WDRestriction s p t P) (hq : WDRestriction s p t Q) : P = Q := by
  obtain ⟨hN,hr⟩ := restrictionUnique s p t (KummerInertiaNonzero F v p ℓ t ι) P Q hp hq
  cases P;cases Q
  congr

#print axioms corrected_raw
#print axioms same_restriction
