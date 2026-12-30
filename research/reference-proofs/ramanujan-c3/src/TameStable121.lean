import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.RestrictionUnique
import RawInertia121
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

variable [Module.Finite ℂ V]

theorem match_from_frob_inertia (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q)
    (g : B.G) (hg : g.val ∈ B.J)
    (hf : g * (show B.G from P.r p.geometricFrob) * g⁻¹ = Q.r p.geometricFrob)
    (hi : ∀ a, g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a) :
    (∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w) ∧ conjMap g.val P.N = Q.N := by
  have he : conjMap g.val (P.r p.geometricFrob).val.val =
      (Q.r p.geometricFrob).val.val := congrArg (fun x : B.G => x.val.val) hf
  have hs : Module.End.IsSemisimple (conjMap g.val (P.r p.geometricFrob).val.val) :=
    he.symm ▸ hq.1.1
  let W := P.rebase (show (localDual B p).G from g) hg hs
  have hw : WDRestriction z p t W := by
    obtain ⟨_,n,hn,hN,ha⟩ := hp
    refine ⟨?_,n,hn,?_,?_⟩
    · change FrobeniusPart (conjMap g.val (P.r p.geometricFrob).val.val) _
      rw [he]
      exact hq.1
    · change (conjMap g.val P.N)^n = 0
      rw [← conjugate_power,hN,map_zero]
    · intro a
      have eq : conjMap g.val (s.σ (p.toGlobal a.val)).val.val =
          (z.σ (p.toGlobal a.val)).val.val := congrArg (fun x : B.G => x.val.val) (hi a)
      rw [← eq,ha,conjugate_product,conjugate_truncated]
      rfl
  obtain ⟨eN,er⟩ := restrictionUnique z p t (KummerInertiaNonzero F v p ℓ t ι) W Q hw hq
  exact ⟨fun w => DFunLike.congr_fun er w,eN⟩

#print axioms match_from_frob_inertia
