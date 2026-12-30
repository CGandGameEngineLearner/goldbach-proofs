import CartanConsequence161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
namespace WeylAction
variable (A : WeylAction r W)

theorem separate (x y : SatTorus r)
    (he : ∀ f ∈ probes r W, A.test y f x = 0) : ∃ w : W, A.act w x = y := by
  let v := fun w => coords (A.act w x) - coords y
  by_contra! h
  have hp (w : W) : 0 < ‖v w‖ := norm_pos_iff.mpr fun hv =>
    h w (coords_embedding.injective (sub_eq_zero.mp hv))
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun w => ‖v w‖) Finset.univ_nonempty
  have hb : ∀ f ∈ probes r W, ‖∏ w, f (v w)‖ < ‖v a‖ ^ Fintype.card W := by
    intro f hf
    change ‖A.test y f x‖ < _
    rw [he f hf,norm_zero]
    exact pow_pos (hp a) _
  obtain ⟨u,hu⟩ := (detect r W).choose_spec v _ (hp a) hb
  exact hu.not_ge (ha u (Finset.mem_univ _))

#print axioms separate
