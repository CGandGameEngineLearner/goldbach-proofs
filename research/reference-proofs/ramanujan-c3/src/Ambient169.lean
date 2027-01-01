import Average169
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace CompactLevel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* End ℂ E) (K : Subgroup G)

variable (hs : ∀ x : E, IsOpen {g : G | π g x = x})
attribute [local instance] SmoothModule.add SmoothModule.linear

def ambient (hs : ∀ x : E, IsOpen {g : G | π g x = x}) : SmoothModule G := { V := E, π := π, smooth := hs }

def act (T : BernsteinOperator G) : End ℂ E := T.op (ambient π hs)

omit [IsTopologicalGroup G] in
theorem commute_group (T : BernsteinOperator G) (g : G) : Commute (act π hs T) (π g) := by
  apply LinearMap.ext
  exact T.equivariant (ambient π hs) g

omit [IsTopologicalGroup G] in
theorem natural (T : BernsteinOperator G) (R : End ℂ E) (hc : ∀ g, Commute R (π g)) :
    Commute R (act π hs T) := by
  apply LinearMap.ext
  exact T.naturality (ambient π hs) (ambient π hs) R
    (fun g x => DFunLike.congr_fun (hc g).eq x)

variable (ho : IsOpen (K : Set G))

def reverseOp (T : BernsteinOperator G) : End ℂ E :=
  ∑ q ∈ (kernel ho T).support, star (kernel ho T q) • π q.out⁻¹

theorem reverse_commute (T : BernsteinOperator G) (R : End ℂ E) (hc : ∀ g, Commute R (π g)) :
    Commute R (reverseOp π K ho T) := by
  unfold reverseOp
  exact Commute.sum_right _ _ _ (fun q _ => (hc _).smul_right _)

theorem reverse_inner (hu : IsUnitaryAction π) (T : BernsteinOperator G)
    (x y : E) (hx : ∀ k ∈ K, π k x = x) :
    ⟪x,reverseOp π K ho T y⟫_ℂ = ⟪act π hs T x,y⟫_ℂ := by
  have h : act π hs T x = ∑ q ∈ (kernel ho T).support, kernel ho T q • π q.out x :=
    kernel_action ho T (ambient π hs) x hx
  rw [h,reverseOp,LinearMap.sum_apply,inner_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro q _
  have e := hu q.out x (π q.out⁻¹ y)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at e
  rw [LinearMap.smul_apply,inner_smul_right,inner_smul_left,← e]
  rfl
#print axioms natural
#print axioms reverse_commute
#print axioms reverse_inner
