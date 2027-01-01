import RotationConsequence146
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def KernelProjection (Y P : Square m) : Prop :=
  Y * P = 0 ∧ ∀ v, Y *ᵥ v = 0 → P *ᵥ v = v

theorem idempotent {Y P : Square m} (h : KernelProjection Y P) : P * P = P := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  apply h.2
  rw [Matrix.mulVec_mulVec,h.1,Matrix.zero_mulVec]

theorem projection_singular {Y P : Square m} (h : KernelProjection Y P) (hy : Y ≠ 0) :
    P.det = 0 := by
  by_contra hn
  obtain ⟨p,rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hn)
  apply hy
  have e := congrArg (fun X : Square m => X * (p⁻¹).val) h.1
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] using e

theorem sum_invertible {Y P : Square m} (h : KernelProjection Y P) (hc : P * Y = 0) :
    (Y+P).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  have e : P * (Y+P) = P := by rw [Matrix.mul_add,hc,idempotent h,zero_add]
  have hp := congrArg (fun x => P *ᵥ x) he
  simp only [Matrix.mulVec_mulVec,e] at hp
  rw [Matrix.add_mulVec,Matrix.add_mulVec,hp] at he
  have hz : Y *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub,add_right_cancel he,sub_self]
  apply sub_eq_zero.mp
  rw [← h.2 _ hz,Matrix.mulVec_sub,hp,sub_self]

#print axioms sum_invertible
#print axioms projection_singular

def block (P X : Square m) := P + (1-P)*X

theorem block_product (P X Y : Square m) (hp : P*P = P) (hc : P*X = X*P) :
    block P (X*Y) = block P X * block P Y := by
  have h : (1-P)*P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  have h' : P*(1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have hx : (1-P)*X*P = 0 := by rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,h,Matrix.zero_mul]
  unfold block
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hp,hx,zero_add,← Matrix.mul_assoc P,h',
    Matrix.zero_mul,add_zero,← Matrix.mul_assoc _ (1-P),Matrix.mul_sub,Matrix.mul_one,hx,
    sub_zero,Matrix.mul_assoc]

theorem det_block_mul (P X Y : Square m) (hp : P*P=P) (hc : P*X=X*P) :
    ‖(block P (X*Y)).det‖ = ‖(block P X).det‖ * ‖(block P Y).det‖ := by
  rw [block_product P X Y hp hc,Matrix.det_mul,norm_mul]

#print axioms det_block_mul
