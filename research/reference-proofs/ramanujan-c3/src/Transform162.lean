import Paired162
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
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace N] in
theorem satake_laurent (b : A.bi) : A.sphericalMap μ b ∈ laurent r := by
  unfold sphericalMap
  rw [LinearMap.comp_apply,Submodule.subtype_apply,Finsupp.linearCombination_apply,Finsupp.sum]
  apply (laurent r).sum_mem
  intro q _
  apply (laurent r).smul_mem
  exact (laurent r).smul_mem (A.χ (A.parts q.out).z : ℂ)
    ((laurent r).smul_mem (Real.sqrt (F.modulus μ (A.parts q.out).a) : ℂ)
      (power_mem (A.parts q.out).a))

def AdjointPair (b c : A.bi) : Prop :=
  let T := A.operator ho hc (A.fromBatch (fun i : Bool => if i then c else b))
  ∀ v, ⟪T false v,v⟫_ℂ = ⟪v,T true v⟫_ℂ

theorem adjoint_transform (h : F.Laws) (b c : A.bi) (ha : A.AdjointPair ho hc b c) :
    ∀ x, A.sphericalMap μ c x = star (A.sphericalMap μ b (dualStar x)) := by
  apply extend_star (A.satake_laurent μ b) (A.satake_laurent μ c)
  intro x hx
  let B := fun i : Bool => if i then c else b
  exact paired (A.operator ho hc (A.fromBatch B)) (fun i => A.sphericalMap μ (B i) x)
    ha (A.unit_approx ho hc μ B h x hx)

#print axioms adjoint_transform
