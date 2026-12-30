import AxisRotation136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
open Reynolds
variable (φ : W × SL →* B.G)

theorem diagonal_ss (hr : RegularSlice φ) (a : ℂˣ) :
    (axisRep φ a).IsSemisimple := by
  apply eigen_span_ss
  apply top_unique
  rw [← show Submodule.span ℂ _ = ⊤ from rotation_span φ hr]
  apply Submodule.span_mono
  rintro x ⟨z,hz,hx⟩
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  suffices he : axisRep φ a x ∈ Submodule.span ℂ ({x} : Set (Fin m → ℂ)) by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    exact ⟨c,hc.symm⟩
  let S := Submodule.span ℂ ({x} : Set (Fin m → ℂ))
  change axisRep φ a x ∈ S
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  have ex := (Submodule.mem_dualAnnihilator l).mp hl x (Submodule.subset_span (Set.mem_singleton x))
  have e := lattice_dense Reynolds.rotation rotation_injective (axis_span φ hr x l)
    (fun s => norm_eq_zero.mp ((eigen_int_norm (axisRep φ) _ h hz hx (s.toAdd 0) l).trans
      (by rw [ex,norm_zero])))
  exact congrFun e (fun _ => a)

theorem limit_frobenius (hr : RegularSlice φ) (hb : BoundedWeil (B := B) φ)
    (w : W) (a : ℂˣ) : (wdValue φ (w,diagonal a)).IsSemisimple := by
  have hc : Commute (weilAction φ w) (axisRep φ a) :=
    (show Commute (w,(1 : SL)) ((1 : W),diagonal a) from by
      unfold Commute SemiconjBy; simp).map (wdValue φ)
  rw [show (w,diagonal a) = (w,(1 : SL)) * ((1 : W),diagonal a) by simp,map_mul]
  exact End.IsSemisimple.mul_of_commute hc (bounded_ss φ hb w) (diagonal_ss φ hr a)

#print axioms limit_frobenius
