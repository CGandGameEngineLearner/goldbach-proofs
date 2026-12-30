import Select164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}


def unitChar (y : SatTorus r) : Multiplicative (Lattice r) →* ℂˣ where
  toFun a := ∏ i, y i ^ a.toAdd i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem char_read (y : SatTorus r) (a : Lattice r) :
    (unitChar y (Multiplicative.ofAdd a) : ℂ) = monomial y a := by
  change (↑(∏ i, y i ^ a i) : ℂ) = _
  simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val,monomial]

theorem realize_phase (h : realized F) (y : SatTorus r) (hu : dualStar y = y) :
    realized (F.rephase y hu) := by
  have hχ (a : Multiplicative (Lattice r)) : ‖(unitChar y a : ℂ)‖ = 1 := by
    change ‖(unitChar y (Multiplicative.ofAdd a.toAdd) : ℂ)‖ = 1
    rw [char_read]
    exact (F.rephase y hu).unit a.toAdd
  obtain ⟨k,L,_,_,_,_,_,v,x,hx,m,W,R,χ,hc,rfl⟩ := h
  refine ⟨k,L,_,_,_,_,_,v,x,hx,m,W,R,unitChar y,hχ,?_⟩
  simp only [Horosphere.rephase,char_read]

def Iw.retune (A : Iw F G) (y : SatTorus r) (hu : dualStar y = y) :
    Iw (F.rephase y hu) G :=
  ⟨A.K,A.Z,A.central,A.χ,A.unit,A.unram,A.inc,A.t,A.add,A.tor,A.integral,A.separate,A.cover⟩

#print axioms realize_phase
