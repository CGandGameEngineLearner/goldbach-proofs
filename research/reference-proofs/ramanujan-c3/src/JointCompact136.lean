import AxisSS136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

def JointApprox {X I : Type} (f : X → I → ℂ) (y : I → ℂ) : Prop :=
  ∀ s : Finset I, ∀ ε : ℝ, 0 < ε → ∃ x, ∀ i ∈ s, ‖f x i - y i‖ < ε

theorem joint_compact {X I : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → I → ℂ) (y : I → ℂ)
    (hc : ∀ i, Continuous (fun x => f x i)) (ha : JointApprox f y) :
    ∃ x, f x = y := by
  classical
  let R := {ε : ℝ // 0 < ε}
  let t := fun j : I × R => {x | ‖f x j.1 - y j.1‖ ≤ j.2.val}
  have closed (j) : IsClosed (t j) :=
    isClosed_le ((hc _).sub continuous_const).norm continuous_const
  have h (s : Finset (I × R)) : (Set.univ ∩ ⋂ i ∈ s, t i).Nonempty := by
    have he : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ s, ε ≤ j.2.val := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1,one_pos,by simp⟩
      | insert j s _ ih =>
        obtain ⟨ε,hε,h⟩ := ih
        refine ⟨min ε j.2.val,lt_min hε j.2.property,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|k
        · exact min_le_right _ _
        exact (min_le_left _ _).trans (h i k)
    obtain ⟨ε,hε,le⟩ := he
    obtain ⟨x,hx⟩ := ha (s.image Prod.fst) ε hε
    refine ⟨x,Set.mem_univ _,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact (hx i.1 (Finset.mem_image_of_mem _ hi)).le.trans (le i hi)
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty t closed h
  refine ⟨x,funext fun i => ?_⟩
  by_contra ne
  have e := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have he : ‖f x i - y i‖ ≤ ‖f x i - y i‖ / 2 :=
    Set.mem_iInter.mp hx (i,⟨_,half_pos e⟩)
  exact (not_lt.mpr he) (half_lt_self e)

#print axioms joint_compact
