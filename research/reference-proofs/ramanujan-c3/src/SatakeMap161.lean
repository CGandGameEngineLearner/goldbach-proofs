import BatchKernel161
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
  (μ : Measure N) [μ.IsHaarMeasure]

def term (q : G ⧸ A.K) (x : SatTorus r) : ℂ :=
  (A.χ (A.parts q.out).z : ℂ) * ((Real.sqrt (F.modulus μ (A.parts q.out).a) : ℂ) *
    monomial x (A.parts q.out).a)

def sphericalMap : A.bi →ₗ[ℂ] (SatTorus r → ℂ) :=
  (Finsupp.linearCombination ℂ (A.term μ)).comp A.bi.subtype

theorem batch_transform [Fintype I] (b : I → A.bi) (i : I) :
    A.transform (A.fromBatch b) μ i = A.sphericalMap μ (b i) := by
  funext x
  change _ = (Finsupp.linearCombination ℂ (A.term μ) (b i).val) x
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ (A.support_sub b i) _
    (fun _ _ => by simp),Finset.sum_apply]
  unfold transform
  apply Finset.sum_congr rfl
  intro q _
  rw [Pi.smul_apply,smul_eq_mul,term,mul_assoc]
  rfl

#print axioms batch_transform
