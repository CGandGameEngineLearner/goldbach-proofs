import Conjectures.EdgePublic.FerroTwoRootClustering.VaryLift
import Conjectures.EdgePublic.FerroTwoRootClustering.VaryBound

noncomputable section
namespace FTOD.Two
open Matrix NormedSpace Equiv Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker

section
variable {r l : ℕ}

/-- The Hamiltonian after cutting and reconnecting the boundary of a subbox. -/
def patchedH (hr : r ≤ l) (β : ℝ) : SpinOp (X l) :=
  (β / 2) • ∑ i, FSM.T (patched hr i)

def outsideH (r l : ℕ) (β : ℝ) : SpinOp (BoxOutside r l) :=
  (β / 2) • ∑ i : BoxOutside r l × Fin 3, FSM.T (Equiv.swap i.1 (outsideTip i))

theorem patched_split (hr : r ≤ l) (β : ℝ) :
    patchedH hr β = lift hr (spinH r β) + outer hr (outsideH r l β) := by
  obtain ⟨s,hs⟩ := seam_letters (boxSplit hr) FSM.tip outsideTip
  unfold patchedH spinH outsideH
  rw [← s.sum_comp,Fintype.sum_sum_type,map_smul,map_smul,map_sum,map_sum,
    ← smul_add]
  refine congrArg (fun z : SpinOp (X l) => (β/2) • z) ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => ?_
    rw [patched,hs]
    have he := tensor_T hr (tau r i) 1
    rw [T_unit] at he
    exact he.symm
  · refine sum_congr rfl fun i _ => ?_
    rw [patched,hs]
    have he := tensor_T hr 1 (Equiv.swap i.1 (outsideTip i))
    rw [T_unit] at he
    exact he.symm

theorem patched_symm (hr : r ≤ l) (β : ℝ) :
    (patchedH hr β)ᵀ = patchedH hr β := by
  rw [patchedH,transpose_smul,transpose_sum]
  congr 1
  refine sum_congr rfl fun i _ => FSM.T_transpose ?_
  obtain ⟨x,y,h⟩ := seam_swap (boxSplit hr) FSM.tip outsideTip i
  rw [patched,h,Equiv.swap_mul_self]

theorem patched_norm (hr : r ≤ l) {β : ℝ} (hb : 0 < β) :
    ‖patchedH hr β - spinH l β‖ ≤ 6 * β * ((r:ℝ)+3)^2 := by
  let f := fun i => FSM.T (patched hr i) - FSM.T (tau l i)
  have hs : ∑ i ∈ cutEdges r l, f i = ∑ i, f i := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp only [f,patched_agrees hr i hi,sub_self]
  have hh : ∀ i, ‖f i‖ ≤ 2 := by
    intro i
    exact (norm_sub_le _ _).trans ((add_le_add (Pack.T_norm _) (Pack.T_norm _)).trans
      (by norm_num))
  have hm : ‖∑ i, f i‖ ≤ (6 * ((r:ℝ)+3)^2) * 2 := by
    rw [← hs]
    have hl := (norm_sum_le (cutEdges r l) f).trans (sum_le_sum fun i _ => hh i)
    rw [sum_const,nsmul_eq_mul] at hl
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast cutEdges_card r l
  rw [patchedH,spinH,← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < β/2)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ β/2)).trans_eq (by ring)

private theorem lifted_exp {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : SpinOp A →ₐ[ℝ] SpinOp B) (D : SpinOp A) : exp (h D) = h (exp D) := by
  let _ : NormedAlgebra ℚ (SpinOp A) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.map_exp h h.toLinearMap.continuous_of_finiteDimensional D).symm

theorem patched_exp (hr : r ≤ l) (β : ℝ) :
    exp (patchedH hr β) =
      lift hr (exp (spinH r β)) * outer hr (exp (outsideH r l β)) := by
  rw [patched_split,Matrix.exp_add_of_commute _ _ (lift_outer_comm _ _ _),
    lifted_exp (lift hr) (spinH r β),lifted_exp (outer hr) (outsideH r l β)]

theorem patched_ratio_exp (hr : r ≤ l) (β : ℝ) (D : SpinOp (X r)) :
    trace (exp (lift hr D) * exp (patchedH hr β)) / trace (exp (patchedH hr β)) =
      trace (exp D * exp (spinH r β)) / part r β 0 := by
  have h := Bound.exp_trace_pos (patched_symm hr β)
  rw [patched_exp,lift_outer,tensor_trace] at h
  have hh : trace (exp (outsideH r l β)) ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [patched_exp,lifted_exp (lift hr) D,← mul_assoc,← map_mul,lift_outer,lift_outer,
    tensor_trace,tensor_trace,mul_div_mul_right _ _ hh,part_zero_trace]

end

theorem thermal_lift {r l : ℕ} (hr : r ≤ l) {β : ℝ} (hb : 0 < β)
    (D : SpinOp (X r)) (hd : Dᵀ = D)
    (P : SpinOp (X l)) (hp : P.PosSemidef) (hp' : (1-P).PosSemidef)
    (hl : ∃ P₀, P = lift hr P₀)
    (hc : Commute P (lift hr (spinH r β))) (hq : Commute P (lift hr D)) :
    thermal l β (P * lift hr D) ≤
      thermal l β P * Real.log (trace (exp D * exp (spinH r β)) / part r β 0) +
        (12 * β * ((r:ℝ)+3)^2 + 1) := by
  have hs : (lift hr D)ᵀ = lift hr D := by rw [lift_transpose,hd]
  have hu : Commute P (patchedH hr β) := by
    rw [patched_split]
    apply hc.add_right
    obtain ⟨P₀,rfl⟩ := hl
    exact lift_outer_comm _ _ _
  have h := Bound.weighted (patched_symm hr β) (heat_symmetric l β) hs hp hp' hu hq
  rw [patched_ratio_exp] at h
  rw [thermal,thermal,part_zero_trace]
  refine h.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact (mul_le_mul_of_nonneg_left (patched_norm hr hb) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end FTOD.Two
end
