import FlipPair163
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

theorem batch_pair [Fintype I] (B : I → A.bi) (i : I) (v w : CountingSpace F.Index) :
    ⟪A.operator ho hc (A.fromBatch B) i v,w⟫_ℂ = ∑' p, A.summand (B i) v w p := by
  rw [(A.summable ho hc (B i) v w).tsum_prod,lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  rw [tsum_eq_sum (s := A.supportBatch B) (fun q hq =>
    A.vanish (B i) v w a q (fun h => hq (A.support_sub B i h))),A.operator_read,sum_inner]
  rfl

theorem local_adjoint (b : A.bi) : A.AdjointPair ho hc b (A.adj ho hc b) := by
  intro v
  let B := fun i : Bool => if i then A.adj ho hc b else b
  change ⟪A.operator ho hc (A.fromBatch B) false v,v⟫_ℂ =
    ⟪v,A.operator ho hc (A.fromBatch B) true v⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) v (A.operator ho hc (A.fromBatch B) true v),
    A.batch_pair,A.batch_pair]
  change (∑' p, A.summand b v v p) = star (∑' p, A.summand (A.adj ho hc b) v v p)
  rw [← A.reversePerm.tsum_eq (A.summand (A.adj ho hc b) v v),tsum_star]
  exact tsum_congr (A.flip_pair ho hc b v v)

#print axioms local_adjoint
