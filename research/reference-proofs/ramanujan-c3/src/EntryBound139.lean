import PackedConsequence138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def compactSL : Subgroup SL where
  carrier := compactRank
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 = 1;simp
  mul_mem' := by
    intro u v hu hv
    unfold compactRank at *
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc u.val.conjTranspose,hu,Matrix.one_mul,hv]
  inv_mem' := by
    intro u hu
    change u.val.conjTranspose * u.val = 1 at hu
    have e : u.val * (u⁻¹).val = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel];rfl
    have f : u.val.conjTranspose = (u⁻¹).val := left_inv_eq_right_inv hu e
    change (u⁻¹).val.conjTranspose * (u⁻¹).val = 1
    rw [← f,Matrix.conjTranspose_conjTranspose,f,e]

theorem su_bound (u : compactSL) (i j : Fin 2) : ‖u.val.val i j‖ ≤ 1 := by
  have h : u.val.val.conjTranspose * u.val.val = 1 := u.property
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M j j).re) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,-Complex.ofReal_pow] at e
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖u.val.val 0 j‖,sq_nonneg ‖u.val.val 1 j‖]

#print axioms su_bound
