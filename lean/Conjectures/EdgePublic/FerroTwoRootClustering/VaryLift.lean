import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Two
open Matrix NormedSpace Equiv Finset
open scoped Classical Matrix.Norms.L2Operator Kronecker

variable {r l : ℕ}

def splitCol (hr : r ≤ l) : (X l → Bool) ≃ ((X r → Bool) × (BoxOutside r l → Bool)) where
  toFun u := (fun x => u (boxSplit hr (.inl x)), fun y => u (boxSplit hr (.inr y)))
  invFun p := Sum.elim p.1 p.2 ∘ (boxSplit hr).symm
  left_inv u := by
    ext x
    obtain ⟨a,rfl⟩ := (boxSplit hr).surjective x
    cases a <;> simp
  right_inv p := by ext x <;> simp

def tensor (hr : r ≤ l) (A : SpinOp (X r)) (B : SpinOp (BoxOutside r l)) : SpinOp (X l) :=
  Matrix.reindexAlgEquiv ℝ ℝ (splitCol hr).symm (A ⊗ₖ B)

theorem tensor_entry (hr : r ≤ l) (A : SpinOp (X r)) (B : SpinOp (BoxOutside r l))
    (x y : X l → Bool) :
    tensor hr A B x y =
      A (splitCol hr x).1 (splitCol hr y).1 * B (splitCol hr x).2 (splitCol hr y).2 := rfl

theorem tensor_one (hr : r ≤ l) : tensor hr 1 1 = 1 := by
  ext x y
  simp only [tensor_entry,Matrix.one_apply]
  have he : x = y ↔ (splitCol hr x).1 = (splitCol hr y).1 ∧ (splitCol hr x).2 = (splitCol hr y).2 := by
    rw [← (splitCol hr).injective.eq_iff,Prod.ext_iff]
  simp only [he,ite_and]
  split_ifs <;> simp_all

theorem tensor_mul (hr : r ≤ l) (A C : SpinOp (X r)) (B D : SpinOp (BoxOutside r l)) :
    tensor hr A B * tensor hr C D = tensor hr (A * C) (B * D) := by
  rw [tensor,tensor,tensor,← map_mul,mul_kronecker_mul]

theorem tensor_trace (hr : r ≤ l) (A : SpinOp (X r)) (B : SpinOp (BoxOutside r l)) :
    trace (tensor hr A B) = trace A * trace B := by
  rw [← trace_kronecker]
  exact (splitCol hr).sum_comp (fun i => (A ⊗ₖ B) i i)

def lift (hr : r ≤ l) : SpinOp (X r) →ₐ[ℝ] SpinOp (X l) :=
  AlgHom.ofLinearMap
    { toFun := fun A => tensor hr A 1
      map_add' := by intros; simp only [tensor,add_kronecker,map_add]
      map_smul' := by intros; simp only [tensor,smul_kronecker,map_smul,RingHom.id_apply] }
    (tensor_one hr) (fun A B => by
      change tensor hr (A*B) 1 = tensor hr A 1 * tensor hr B 1
      rw [tensor_mul,one_mul])

def outer (hr : r ≤ l) : SpinOp (BoxOutside r l) →ₐ[ℝ] SpinOp (X l) :=
  AlgHom.ofLinearMap
    { toFun := fun A => tensor hr 1 A
      map_add' := by intros; simp only [tensor,kronecker_add,map_add]
      map_smul' := by intros; simp only [tensor,kronecker_smul,map_smul,RingHom.id_apply] }
    (tensor_one hr) (fun A B => by
      change tensor hr 1 (A*B) = tensor hr 1 A * tensor hr 1 B
      rw [tensor_mul,one_mul])

theorem lift_outer (hr : r ≤ l) (A : SpinOp (X r)) (B : SpinOp (BoxOutside r l)) :
    lift hr A * outer hr B = tensor hr A B := by
  change tensor hr A 1 * tensor hr 1 B = _
  rw [tensor_mul,mul_one,one_mul]

theorem lift_outer_comm (hr : r ≤ l) (A : SpinOp (X r)) (B : SpinOp (BoxOutside r l)) :
    Commute (lift hr A) (outer hr B) := by
  show lift hr A * outer hr B = outer hr B * lift hr A
  rw [lift_outer]
  change _ = tensor hr 1 B * tensor hr A 1
  rw [tensor_mul,one_mul,mul_one]

theorem lift_transpose (hr : r ≤ l) (A : SpinOp (X r)) :
    (lift hr A)ᵀ = lift hr (Aᵀ) := by
  change (tensor hr A 1)ᵀ = tensor hr (Aᵀ) 1
  ext x y
  simp only [transpose_apply,tensor_entry,Matrix.one_apply]
  simp only [@eq_comm _ (splitCol hr y).2 (splitCol hr x).2]

theorem tensor_T (hr : r ≤ l) (u : Perm (X r)) (v : Perm (BoxOutside r l)) :
    tensor hr (FSM.T u) (FSM.T v) =
      FSM.T ((boxSplit hr).permCongr (Perm.sumCongr u v)) := by
  ext x y
  have he : y = x ∘ (boxSplit hr).permCongr (Perm.sumCongr u v) ↔
      (splitCol hr y).1 = (splitCol hr x).1 ∘ u ∧ (splitCol hr y).2 = (splitCol hr x).2 ∘ v := by
    rw [← (splitCol hr).injective.eq_iff,Prod.ext_iff]
    have hl : (splitCol hr (x ∘ (boxSplit hr).permCongr (Perm.sumCongr u v))).1 =
        (splitCol hr x).1 ∘ u := by
      ext i
      simp [splitCol,Equiv.permCongr, Perm.sumCongr]
    have hr' : (splitCol hr (x ∘ (boxSplit hr).permCongr (Perm.sumCongr u v))).2 =
        (splitCol hr x).2 ∘ v := by
      ext i
      simp [splitCol,Equiv.permCongr, Perm.sumCongr]
    rw [hl,hr']
  simp only [tensor_entry,FSM.T,he,ite_and]
  split_ifs <;> simp_all

theorem T_unit (A : Type) [Fintype A] : FSM.T (1 : Perm A) = 1 := by
  ext x y
  simp [FSM.T,Matrix.one_apply,eq_comm]

theorem lift_swap (hr : r ≤ l) (x y : X r) :
    lift hr (FSM.T (Equiv.swap x y)) =
      FSM.T (Equiv.swap (coord x : X l) (coord y : X l)) := by
  have h := tensor_T hr (Equiv.swap x y) 1
  rw [T_unit,Perm.sumCongr_swap_one,permCongr_swap,boxSplit_inl,boxSplit_inl] at h
  exact h

theorem lift_spinZ (hr : r ≤ l) (x : X r) :
    lift hr (spinZ x) = spinZ (coord x : X l) := by
  change tensor hr (spinZ x) 1 = _
  ext a b
  have he : (splitCol hr a).1 x = a (coord x : X l) := by
    change a (boxSplit hr (.inl x)) = _
    rw [boxSplit_inl]
  simp only [tensor_entry,spinZ,diagonal_apply,Matrix.one_apply,he]
  by_cases h : a = b
  · subst b
    simp
  · have hu : ¬ ((splitCol hr a).1 = (splitCol hr b).1 ∧
        (splitCol hr a).2 = (splitCol hr b).2) :=
      fun k => h ((splitCol hr).injective (Prod.ext k.1 k.2))
    simp only [ite_eq_right h]
    by_cases hh : (splitCol hr a).1 = (splitCol hr b).1
    · rw [ite_eq_right (mt (And.intro hh) hu),mul_zero]
    · rw [ite_eq_right hh,zero_mul]

theorem lift_spinM (hr : r ≤ l) :
    lift hr (spinM (X r)) = blockZ (boxSites r l) := by
  rw [← blockZ_univ,blockZ,map_sum,blockZ,boxSites,sum_image (coord_injective hr).injOn]
  exact sum_congr rfl (fun i _ => lift_spinZ hr i)

theorem lift_casimir (hr : r ≤ l) (B : Finset (X r)) :
    lift hr (casimir B) = casimir (B.image (@coord r l)) := by
  have h := coord_injective hr
  simp only [casimir,spinK_eq,map_add,map_smul,map_one,map_sum,
    card_image_of_injective _ h,sum_image h.injOn,h.eq_iff]
  simp only [apply_ite (lift hr),map_zero,lift_swap]


end FTOD.Two
end
