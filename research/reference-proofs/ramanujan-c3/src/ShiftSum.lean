import TraceSingle
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {A I : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem shift_sum (S : Set (I → A → ℂ)) (hs : ∀ f ∈ S, LocallyFixed f)
    (x y : shiftSpan S) {d : ℕ} (t : Fin d → A) (c : ℂ)
    (h : (∑ r, rightMove (t r) x.val) = c • y.val) :
    (∑ r, (shiftModule S hs).π (t r) x) = c • (show (shiftModule S hs).V from y) := by
  let z : Fin d → shiftSpan S := fun r => (shiftModule S hs).π (t r) x
  change (∑ r, z r) = c • y
  apply Subtype.ext
  rw [Submodule.coe_sum,Submodule.coe_smul]
  exact h
