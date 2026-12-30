import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
namespace ResearchSupport.Defs.Ramanujan.C3
open Field ResearchSupport.Defs.Ramanujan.Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s z : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {P Q : LocalWD p.frame (localDual B p)}

theorem truncate_extend {n m : ℕ} {X : Module.End ℂ V} (h : X^n = 0) (he : n ≤ m) (a : ℂ) :
    truncated n X a = truncated m X a := by
  apply Finset.sum_subset (Finset.range_mono he)
  intro i _ hi
  rw [pow_eq_zero_of_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)) h,smul_zero]

theorem raw_inertia_of_match (hp : WDRestriction s p t P) (hq : WDRestriction z p t Q)
    (g : B.G) (hr : ∀ w, g * (show B.G from P.r w) * g⁻¹ = Q.r w)
    (hN : conjMap g.val P.N = Q.N) (a : p.frame.degree.ker) :
    g * s.inertiaRep p a * g⁻¹ = z.inertiaRep p a := by
  obtain ⟨_,n,_,hn,ha⟩ := hp
  obtain ⟨_,m,_,hm,hb⟩ := hq
  apply Subtype.ext
  apply Units.ext
  change conjMap g.val (s.σ (p.toGlobal a.val)).val.val =
    (z.σ (p.toGlobal a.val)).val.val
  have hw : conjMap g.val (P.r a.val).val.val = (Q.r a.val).val.val :=
    congrArg (fun x : B.G => x.val.val) (hr a.val)
  rw [ha,hb,truncate_extend hn (Nat.le_max_left n m),
    truncate_extend hm (Nat.le_max_right n m),conjugate_product,hw,conjugate_truncated,hN]

#print axioms raw_inertia_of_match
