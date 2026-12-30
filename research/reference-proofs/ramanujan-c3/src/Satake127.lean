import CenterSpectrum127
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)

variable (C : PinnedAction D) (Q : LocalWD p.frame (localDual B p))

def SphericalTriple : Prop :=
  Q.N = 0 ∧ ∃ P : LocalWD p.frame (localDual B p), PureZero P ∧
    ∃ g : (localDual B p).G, g.val ∈ B.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w

theorem satake_unit (op : Q.openOrbit) (h : SphericalTriple p Q) :
    UnitRoots (d.shiftedWeil p C (Reynolds.based_orbit D).generates Q.r p.frame.frob).val.val := by
  obtain ⟨hz,P,hp,g,hg,he⟩ := h
  have hu := (spherical_spectrum P Q hp op hz g hg he).2.2
  let gen := (Reynolds.based_orbit D).generates
  let a := (placeDegree k v : ℤ) * (p.frame.degree p.frame.frob).toAdd
  have hc := (d.commutes C gen (Q.r p.frame.frob)).zpow_left a
  exact unit_product (show Commute (d.element ^ a).val (Q.r p.frame.frob).val.val from
    congrArg Units.val hc.eq) (d.center_spectrum a) hu

#print axioms satake_unit
