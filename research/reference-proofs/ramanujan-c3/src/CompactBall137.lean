import AmbientTopology137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2

theorem closed_op (m : ℕ) : Topology.IsClosedEmbedding (GLop m) := by
  have h : Function.Surjective (GLop m) := by
    intro x
    refine ⟨⟨x.val.toLinearMap,x.inv.toLinearMap,?_,?_⟩,rfl⟩
    · exact congrArg ContinuousLinearMap.toLinearMap x.val_inv
    exact congrArg ContinuousLinearMap.toLinearMap x.inv_val
  exact ⟨embedding m,by rw [h.range_eq];exact isClosed_univ⟩

def ball (m : ℕ) (R : ℝ) : Set (End ℂ (Fin m → ℂ))ˣ :=
  {u | ‖(GLop m u).val‖ ≤ R ∧ ‖(GLop m u).inv‖ ≤ R}

theorem compact_ball (m : ℕ) (R : ℝ) : IsCompact (ball m R) := by
  let S := Metric.closedBall (0 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) R
  have hs : IsCompact S := isCompact_closedBall _ _
  have hc := (closed_op m).isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hs.prod (hs.image MulOpposite.continuous_op)))
  convert hc using 1
  ext u
  change _ ↔ (GLop m u).val ∈ S ∧ MulOpposite.op (GLop m u).inv ∈ MulOpposite.op '' S
  have e (x : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) : MulOpposite.op x ∈ MulOpposite.op '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact MulOpposite.op_injective h ▸ hy
    exact fun h => ⟨_,h,rfl⟩
  rw [e]
  simp [S,ball,Metric.mem_closedBall]

#print axioms compact_ball
