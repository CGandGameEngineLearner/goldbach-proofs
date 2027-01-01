import Annuli165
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

def modularChar (h : F.Laws) : Multiplicative (Lattice r) →* ℂ where
  toFun a := (Real.sqrt (F.modulus μ a.toAdd) : ℂ)
  map_one' := by simp [delta_zero μ h]
  map_mul' a b := by
    rw [toAdd_mul,delta_add μ h,Real.sqrt_mul (show 0 ≤ F.modulus μ a.toAdd from NNReal.coe_nonneg _),
      Complex.ofReal_mul]

theorem exists_modular (h : F.Laws) :
    ∃ d : SatTorus r, ∀ a, monomial d a = (Real.sqrt (F.modulus μ a) : ℂ) := by
  let f := modularChar μ h
  let U : Multiplicative (Lattice r) →* ℂˣ := f.toHomUnits
  let d : SatTorus r := fun i => U (Multiplicative.ofAdd (axis164 i))
  refine ⟨d,fun a => ?_⟩
  have e : U (Multiplicative.ofAdd a) = ∏ i, d i ^ a i := by
    have he : a = ∑ i, a i • axis164 i := by
      simpa only [Pi.basisFun_repr,axis164] using ((Pi.basisFun ℤ (Fin r)).sum_repr a).symm
    conv_lhs => rw [he,ofAdd_sum,map_prod]
    simp only [ofAdd_zsmul,map_zpow,d]
  have he := congrArg Units.val e
  rw [Units.coe_prod] at he
  simp only [Units.val_zpow_eq_zpow_val] at he
  exact he.symm
#print axioms exists_modular
