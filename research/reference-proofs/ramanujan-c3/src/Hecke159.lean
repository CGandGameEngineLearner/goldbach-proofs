import PullRead159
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
variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

structure Kernel (I J : Type) where
  t : Finset J
  g : I → J → G
  c : I → J → ℂ
  left : ∀ i k, k ∈ A.K → ∃ σ : Equiv.Perm J, t.map σ.toEmbedding = t ∧
    ∀ j ∈ t, c i (σ j) = c i j ∧ ∃ l : A.K, k * g i j = g i (σ j) * l.val

variable (D : A.Kernel I J)
def operator (i : I) : End ℂ (CountingSpace F.Index) :=
  ∑ j ∈ D.t, D.c i j • A.pull ho hc (D.g i j)

theorem operator_read (i : I) (v : CountingSpace F.Index) (q : F.Index) :
    (A.operator ho hc D i v).val q =
      ∑ j ∈ D.t, D.c i j * A.eval v (A.base q * D.g i j) := by
  change readAxis (A.operator ho hc D i v) q = _
  rw [operator,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem rightK (g : G) (k : A.K) (v : CountingSpace F.Index) :
    A.eval v (g*k.val) = A.eval v g := by simpa using A.cov g 1 k v

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem leftK (i : I) (v : CountingSpace F.Index) (p : G) (k : A.K) :
    (∑ j ∈ D.t, D.c i j * A.eval v (p * (k.val * D.g i j))) =
      ∑ j ∈ D.t, D.c i j * A.eval v (p * D.g i j) := by
  obtain ⟨σ,hs,ht⟩ := D.left i k k.property
  conv => rhs; rw [← hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨h,l,e⟩ := ht j hj
  change _ = D.c i (σ j) * A.eval v (p * D.g i (σ j))
  rw [h,e,← mul_assoc,A.rightK]

#print axioms operator_read
#print axioms leftK
