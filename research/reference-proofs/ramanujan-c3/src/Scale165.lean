import SliceConsequence164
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

omit [IsTopologicalGroup N] [BorelSpace N] [LocallyCompactSpace N] in
theorem volume_ne (a : Lattice r) : μ.real (F.K a : Set N) ≠ 0 :=
  (ENNReal.toReal_pos ((F.op a).measure_pos μ ⟨1,(F.K a).one_mem⟩).ne'
    ((F.cmp a).measure_lt_top (μ := μ)).ne).ne'

theorem delta_add (h : F.Laws) (a b : Lattice r) :
    F.modulus μ (a+b) = F.modulus μ a * F.modulus μ b := by
  apply mul_right_cancel₀ (volume_ne (F := F) μ 0)
  rw [← F.scale μ h, mul_assoc,← F.scale μ h,← F.scale μ h]
  rw [zero_add,zero_add,add_comm]

theorem delta_zero (h : F.Laws) : F.modulus μ 0 = 1 := by
  apply mul_right_cancel₀ (volume_ne (F := F) μ 0)
  rw [← F.scale μ h,zero_add,one_mul]

def weight (x : SatTorus r) (a : Lattice r) : ℂ :=
  (Real.sqrt (F.modulus μ a) : ℂ) * monomial x a

theorem weight_add (h : F.Laws) (x : SatTorus r) (a b : Lattice r) :
    weight (F := F) μ x (a+b) = weight (F := F) μ x a * weight (F := F) μ x b := by
  have e : monomial x (a+b) = monomial x a * monomial x b := congrFun (power_add a b) x
  unfold weight
  rw [delta_add μ h,Real.sqrt_mul (show 0 ≤ F.modulus μ a from NNReal.coe_nonneg _),
    Complex.ofReal_mul,e,mul_mul_mul_comm]
#print axioms weight_add
#print axioms delta_zero
