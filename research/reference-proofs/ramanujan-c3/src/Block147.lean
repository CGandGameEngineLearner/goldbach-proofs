import Limit147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable (P : Square m) (hp : P * P = P)

theorem block_one : ‖(block P 1).det‖ = 1 := by
  rw [block,Matrix.mul_one,add_sub_cancel,Matrix.det_one,norm_one]

include hp in
theorem det_bounded (U : Subgroup (GLPoints m ℂ)) (hu : Uniform U)
    (x : GLPoints m ℂ) (hx : x ∈ U) (hc : P * x.val = x.val * P) :
    ‖(block P x.val).det‖ ≤ 1 := by
  obtain ⟨R,hR⟩ := hu
  have := compact_bound U R hR
  have ht : Continuous (fun g : U.topologicalClosure => (block P g.val.val).det) := by
    have ha : Continuous (fun g : U.topologicalClosure => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    unfold block
    exact (continuous_const.add (continuous_const.mul ha)).matrix_det
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  have e (n : ℕ) : ‖(block P (x^n).val).det‖ = ‖(block P x.val).det‖ ^ n := by
    induction n with
    | zero => rw [pow_zero,Units.val_one,block_one,pow_zero]
    | succ n ih => rw [pow_succ',Units.val_mul,det_block_mul _ _ _ hp hc,ih,pow_succ']
  by_contra! hn
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt b hn
  rw [← e] at h
  exact (hb ⟨x^n,U.le_topologicalClosure (U.pow_mem hx n)⟩ (Set.mem_univ _)).not_gt h

#print axioms det_bounded
