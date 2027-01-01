import SplitAgreement128
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

def CorrectedMatch : Prop :=
  ∃! P : LocalWD p.frame (localDual B p), WDRestriction s p t P ∧
    ∃ g : B.G, g.val ∈ B.J ∧
      (∀ w, g * (show B.G from P.r w) * g⁻¹ =
        z ^ (p.frame.degree w).toAdd * (show B.G from Q.r w)) ∧
      conjMap g.val P.N = Q.N

def degreeAction (ρ : p.weil →* B.G) (hc : ∀ a, Commute z a) : p.weil →* B.G where
  toFun w := z ^ (p.frame.degree w).toAdd * ρ w
  map_one' := by simp
  map_mul' w u := by
    rw [map_mul p.frame.degree,map_mul ρ,show (p.frame.degree w * p.frame.degree u).toAdd = (p.frame.degree w).toAdd + (p.frame.degree u).toAdd from rfl,zpow_add]
    rw [mul_assoc,← mul_assoc (z ^ (p.frame.degree u).toAdd),
      ((hc (ρ w)).zpow_left (p.frame.degree u).toAdd).eq,mul_assoc,mul_assoc]

theorem degree_inertia :
    (degreeAction p z Q.r hc).comp p.frame.degree.ker.subtype =
      (show p.weil →* B.G from Q.r).comp p.frame.degree.ker.subtype := by
  apply MonoidHom.ext
  intro a
  have e : (p.frame.degree a.val).toAdd = 0 := congrArg Multiplicative.toAdd a.property
  change z ^ (p.frame.degree a.val).toAdd * _ = _
  rw [e,zpow_zero,one_mul]
  rfl

#print axioms degree_inertia
