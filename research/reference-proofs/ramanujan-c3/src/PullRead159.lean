import Pull159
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

def pull (g : G) : End ℂ (CountingSpace F.Index) where
  toFun v := ⟨_,A.pull_mem ho hc g v⟩
  map_add' v w := by
    apply lp.ext
    funext q
    change A.eval (v+w) (A.base q*g) = A.eval v (A.base q*g) + A.eval w (A.base q*g)
    simp [eval,mul_add]
  map_smul' c v := by
    apply lp.ext
    funext q
    change A.eval (c • v) (A.base q*g) = c * A.eval v (A.base q*g)
    simp [eval,mul_left_comm]

theorem pull_read (g : G) (v : CountingSpace F.Index) (q : F.Index) :
    (A.pull ho hc g v).val q = (A.χ (A.parts g).z : ℂ) *
      v.val (F.proj (q.1 + (A.parts g).a)
        (F.rep q * F.tor q.1 (A.parts g).n)) := by
  change A.eval v (A.base q*g) = _
  conv => lhs;rw [(A.parts g).eq,← mul_assoc,← mul_assoc,A.cov,base,A.prod,A.at_point]

#print axioms pull_read
