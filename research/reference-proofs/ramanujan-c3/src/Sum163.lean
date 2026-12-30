import Flip163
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

def summand (b : A.bi) (v w : CountingSpace F.Index) (p : A.Edges) :=
  ⟪b.val p.2 * A.eval v (A.base p.1*p.2.out),w.val p.1⟫_ℂ

theorem vanish (b : A.bi) (v w : CountingSpace F.Index) (i : F.Index)
    (q : G ⧸ A.K) (hq : q ∉ b.val.support) : A.summand b v w (i,q) = 0 := by
  have he : b.val q = 0 := by simpa using hq
  simp [summand,he]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

include ho hc in
theorem summable (b : A.bi) (v w : CountingSpace F.Index) :
    Summable (A.summand b v w) := by
  let f := fun p : (G ⧸ A.K) × F.Index => A.summand b v w p.swap
  suffices h : Summable f from h.prod_symm
  apply summable_norm_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro q
    apply summable_norm_iff.mpr
    exact lp.summable_inner (𝕜 := ℂ) (b.val q • A.pull ho hc q.out v) w
  · apply summable_of_ne_finset_zero (s := b.val.support)
    intro q hq
    have hz : (fun i => ‖f (q,i)‖) = (fun _ => (0 : ℝ)) := by
      funext i
      change ‖A.summand b v w (i,q)‖ = 0
      rw [A.vanish b v w i q hq,norm_zero]
    rw [hz,tsum_zero]

#print axioms summable
