import NearRoot125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable [IsUltrametricDist K]

omit [IsAlgClosed K] in
theorem near_norm {x : K} (h : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  have hu := IsUltrametricDist.norm_add_le_max (x-1) 1
  rw [sub_add_cancel,norm_one,max_eq_right h.le] at hu
  have hl := IsUltrametricDist.norm_add_le_max (1-x) x
  rw [sub_add_cancel,norm_one,norm_sub_rev] at hl
  exact le_antisymm hu ((le_max_iff.mp hl).resolve_left h.not_ge)

def principal (K : Type) [NormedField K] [IsUltrametricDist K] (ε : ℝ) (he : 0 < ε)
    (hle : ε ≤ 1) : Subgroup Kˣ where
  carrier := {x | ‖(x : K)-1‖ < ε}
  one_mem' := by simpa
  mul_mem' := by
    intro a b ha hb
    change ‖(a : K)-1‖ < ε at ha
    change ‖(b : K)-1‖ < ε at hb
    change ‖(a : K)*b-1‖ < ε
    rw [show (a : K)*b-1 = (a : K)*(b-1)+(a-1) by ring]
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul,near_norm (ha.trans_le hle),one_mul]
    exact max_lt hb ha
  inv_mem' := by
    intro a ha
    change ‖(a : K)-1‖ < ε at ha
    change ‖(a⁻¹ : Kˣ).val-1‖ < ε
    rw [show (a⁻¹ : Kˣ).val-1 = (a⁻¹ : Kˣ).val*(1-a.val) by
      rw [mul_sub,mul_one,Units.inv_mul],norm_mul,Units.val_inv_eq_inv_val,norm_inv,
      near_norm (ha.trans_le hle),inv_one,one_mul,norm_sub_rev]
    exact ha

#print axioms principal
