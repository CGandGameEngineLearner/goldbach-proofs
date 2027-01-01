import Indicator161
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
variable (A : Iw F G) [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]

def degree (q : G ⧸ A.K) := (A.parts q.out).a
def twist (q : G ⧸ A.K) := (A.χ (A.parts q.out).z : ℂ)
def mass (q : G ⧸ A.K) := Real.sqrt (F.modulus μ (A.degree q))

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N] in
theorem lead (a : Lattice r) : A.degree (↑(A.t a)) = a ∧ A.twist (↑(A.t a)) = 1 := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K (A.t a)
  have he : (↑(A.t a) : G ⧸ A.K).out =
      A.point 1 a * (1 : A.Z).val * k.val := by simp [hk,point]
  obtain ⟨hi,hχ⟩ := A.spec he
  exact ⟨congrArg Sigma.fst hi,by rw [twist,hχ,map_one,Units.val_one]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mass_pos (q : G ⧸ A.K) : 0 < A.mass μ q := by
  let e := (F.tor (A.degree q)).symm
  let : (μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e
  exact Real.sqrt_pos.mpr (show 0 < ((μ.map e).haarScalarFactor μ : ℝ) from
    NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _))

theorem sum_formula (a : Lattice r) :
    A.sphericalMap μ (A.charFn ho hc a) = ∑ q ∈ A.cosets ho hc a,
      (A.mass μ q : ℂ) • A.twist q • powerFn (A.degree q) := by
  unfold sphericalMap
  rw [LinearMap.comp_apply,Submodule.subtype_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,A.char_support]
  apply Finset.sum_congr rfl
  intro q hq
  rw [A.char_apply,ite_eq_left hq,one_smul]
  funext x
  exact mul_left_comm _ _ _

#print axioms mass_pos
#print axioms lead
#print axioms sum_formula
