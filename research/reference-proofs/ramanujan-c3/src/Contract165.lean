import Modular165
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

namespace Iw
variable (A : Iw F G)

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

variable {X : Type} [MeasurableSpace X] (ν : Measure X) (p : X → G)
variable (R : A.Radial μ ν p)

omit [LocallyCompactSpace N] in
theorem radial_contract {d : SatTorus r} (hd : ∀ a, monomial d a = (Real.sqrt (F.modulus μ a) : ℂ))
    (u : SatTorus r) (hu : dualStar u = u) : ‖R.ratio (d*u)‖ < 1 := by
  have he : monomial (d*u) R.b = monomial d R.b * monomial u R.b := by
    simp only [monomial,Pi.mul_apply,Units.val_mul,mul_zpow,Finset.prod_mul_distrib]
  rw [Radial.ratio,he,hd,R.root,norm_mul,A.unit,one_mul,norm_mul,
    show ‖monomial u R.b‖ = 1 from (F.rephase u hu).unit _,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans R.large).le)]
  exact inv_lt_one_of_one_lt₀ R.large
#print axioms radial_contract
