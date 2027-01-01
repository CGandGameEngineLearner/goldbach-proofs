import Reflect162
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

namespace Horosphere
variable (F : Horosphere r N) (x : SatTorus r) (hx : dualStar x = x)

def rephase (hx : dualStar x = x) : Horosphere r N where
  D := F.D
  tor := F.tor
  phase := monomial x
  unit a := by
    rw [monomial,norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_zpow,(unitary_iff x).mp hx i,one_zpow]

theorem rephase_laws (h : F.Laws) : (F.rephase x hx).Laws := by
  refine ⟨h.tor_add,?_⟩
  intro a b
  exact congrFun (power_add a b) x

#print axioms rephase_laws
