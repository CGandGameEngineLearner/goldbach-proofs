import Conjectures.EdgePublic.FerroTrueOrbitDensity.SlotField

noncomputable section
namespace FTOD.Axis
open Matrix Finset NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Matrix of a product action on all Boolean coordinates. -/
def slotProd (M : A → FSM.Mat Bool) : SpinOp A :=
  fun a b => ∏ i, M i (a i) (b i)

omit [DecidableEq A] in
theorem slotProd_one : slotProd (fun _ : A => 1) = 1 := by
  ext a b
  rw [Matrix.one_apply]
  change (∏ i, (1 : FSM.Mat Bool) (a i) (b i)) = _
  simp only [Matrix.one_apply,prod_boole,mem_univ,forall_const,funext_iff]

theorem slotProd_mul (M N : A → FSM.Mat Bool) :
    slotProd M * slotProd N = slotProd (fun i => M i * N i) := by
  ext a b
  rw [Matrix.mul_apply]
  change (∑ c : A → Bool, (∏ i, M i (a i) (c i)) * ∏ i, N i (c i) (b i)) =
    ∏ i, (M i * N i) (a i) (b i)
  simp only [Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (z : Bool) => M i (a i) z * N i z (b i))).symm

def singleSlot (i : A) (D : FSM.Mat Bool) : SpinOp A :=
  slotProd (fun j => if j = i then D else 1)

theorem singleSlot_coeff (i : A) (D : FSM.Mat Bool) (a b : A → Bool) :
    singleSlot i D a b = D (a i) (b i) *
      ∏ j ∈ univ.erase i, (1 : FSM.Mat Bool) (a j) (b j) := by
  unfold singleSlot slotProd
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  refine congrArg (D (a i) (b i) * ·) (prod_congr rfl fun j hj => ?_)
  rw [ite_eq_right (mem_erase.mp hj).1]

def slotLinear (i : A) : FSM.Mat Bool →ₗ[ℝ] SpinOp A where
  toFun := singleSlot i
  map_add' D E := by
    ext a b
    rw [Matrix.add_apply,singleSlot_coeff,singleSlot_coeff,singleSlot_coeff,
      Matrix.add_apply, add_mul]
  map_smul' t D := by
    ext a b
    change singleSlot i (t • D) a b = (t • singleSlot i D) a b
    rw [Matrix.smul_apply,singleSlot_coeff,singleSlot_coeff,
      Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem singleSlot_one (i : A) : singleSlot i 1 = 1 := by
  simpa only [singleSlot,ite_self] using (slotProd_one (A:=A))

theorem singleSlot_mul (i : A) (D E : FSM.Mat Bool) :
    singleSlot i (D*E) = singleSlot i D * singleSlot i E := by
  unfold singleSlot
  rw [slotProd_mul]
  refine congrArg slotProd (funext fun j => ?_)
  by_cases h : j = i <;> simp [h]

def slotAlg (i : A) : FSM.Mat Bool →ₐ[ℝ] SpinOp A :=
  AlgHom.ofLinearMap (slotLinear i) (singleSlot_one i) (singleSlot_mul i)

theorem singleSlot_exp (i : A) (D : FSM.Mat Bool) :
    exp (singleSlot i D) = singleSlot i (exp D) := by
  let _ : NormedAlgebra ℚ (FSM.Mat Bool) := .restrictScalars ℚ ℝ _
  have h : Continuous (slotAlg i) := (slotAlg i).toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp (slotAlg i) h D).symm

theorem singleSlot_comm {i j : A} (h : i ≠ j) (D E : FSM.Mat Bool) :
    Commute (singleSlot i D) (singleSlot j E) := by
  unfold Commute SemiconjBy singleSlot
  rw [slotProd_mul,slotProd_mul]
  refine congrArg slotProd (funext fun k => ?_)
  by_cases e : k = i
  · subst k
    simp [h]
  simp [e]

theorem slotProd_exp (B : Finset A) (D : FSM.Mat Bool) :
    exp (∑ i ∈ B, singleSlot i D) = slotProd (fun i => if i ∈ B then exp D else 1) := by
  induction B using Finset.induction_on with
  | empty => simp [slotProd_one]
  | @insert i B hi ih =>
    have hc : Commute (singleSlot i D) (∑ j ∈ B, singleSlot j D) :=
      Commute.sum_right B (fun j => singleSlot j D) _ (fun j hj =>
        singleSlot_comm (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)) D D)
    rw [sum_insert hi, Matrix.exp_add_of_commute _ _ hc, ih, singleSlot_exp,singleSlot,
      slotProd_mul]
    refine congrArg slotProd (funext fun j => ?_)
    by_cases he : j = i
    · subst j
      simp [hi]
    simp [he]

theorem singleSlot_field (i : A) (d : ℝ) :
    singleSlot i (bitField d) = spinZ i + d • spinX i := by
  ext a b
  rw [singleSlot_coeff, Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,
    spinZ,Matrix.diagonal_apply]
  by_cases h : ∀ j, j ≠ i → a j = b j
  · have hm : (∏ j ∈ univ.erase i, (1 : FSM.Mat Bool) (a j) (b j)) = 1 := by
      refine prod_eq_one fun j hj => ?_
      rw [Matrix.one_apply, ite_eq_left (h j (mem_erase.mp hj).1)]
    rw [hm,mul_one]
    by_cases he : a i = b i
    · have h₁ : a = b := funext fun j => by
        by_cases e : j = i
        · subst j; exact he
        exact h j e
      subst b
      have hn : a ≠ spinFlip i a := by
        intro e
        have hh := congrFun e i
        rw [spinFlip_self] at hh
        cases h' : a i <;> simp [h'] at hh
      simp [bitField,spinX,hn]
    have hflip : b = spinFlip i a := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [spinFlip_self]
        cases h₁ : a i <;> cases h₂ : b i <;> simp_all
      rw [spinFlip_other hj]
      exact (h j hj).symm
    have hn : a ≠ b := fun e => he (congrFun e i)
    rw [ite_eq_right hn, bitField, ite_eq_right he,spinX,ite_eq_left hflip]
    ring
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hz : (∏ j ∈ univ.erase i, (1 : FSM.Mat Bool) (a j) (b j)) = 0 := by
    refine prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) ?_
    rw [Matrix.one_apply, ite_eq_right he]
  have hn : a ≠ b := fun e => he (congrFun e j)
  have hh : b ≠ spinFlip i a := fun e => he ((spinFlip_other hj a).symm.trans (congrFun e j).symm)
  rw [hz,mul_zero,ite_eq_right hn,spinX,ite_eq_right hh,mul_zero,add_zero]

theorem block_field_exp (B : Finset A) (k d : ℝ) :
    exp (k • (blockZ B + d • blockX B)) =
      slotProd (fun i => bitExp (if i ∈ B then k else 0) d) := by
  have he : k • (blockZ B + d • blockX B) =
      ∑ i ∈ B, singleSlot i (k • bitField d) := by
    rw [blockZ,blockX,Finset.smul_sum,← sum_add_distrib,Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← singleSlot_field]
    exact (map_smul (slotLinear i) k (bitField d)).symm
  rw [he,slotProd_exp]
  refine congrArg slotProd (funext fun i => ?_)
  by_cases h : i ∈ B <;> simp [h,bitExp]

theorem total_field_exp (p : ℝ) :
    exp (p • spinM A) = slotProd (fun _ : A => bitExp p 0) := by
  simpa only [blockZ_univ,zero_smul, add_zero,mem_univ,ite_true] using
    block_field_exp (univ : Finset A) p 0

theorem slot_tensor {l : ℕ} (B : Finset (X l)) (p k d : ℝ) (hp : 0 ≤ p) (hk : 0 < k) :
    ∃ M : X l → FSM.Mat Bool,
      (∀ a b, (exp (k • (blockZ B + d • blockX B)) * exp (p • spinM (X l))) a b =
        ∏ i, M i (a i) (b i)) ∧ (∀ i, (M i).det = 1) ∧
      (∀ i, ‖M i‖ ≤ Real.exp (TailField.profile B p (k*(1+d^2)) i / 2)) := by
  refine ⟨slotField B p k d,?_,slotField_det B p k d,slotField_bound B d hp hk.le⟩
  intro a b
  rw [block_field_exp,total_field_exp,slotProd_mul]
  unfold slotProd
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ B <;> simp [slotField,hi]

end FTOD.Axis
