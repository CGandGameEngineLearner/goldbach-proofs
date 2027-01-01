import FixedLowering
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {A : Type} [Ring A] [Algebra ℂ A]

def innerLie (u : Aˣ) : A ≃ₗ⁅ℂ⁆ A where
  toFun := conjMap u
  invFun := conjMap u⁻¹
  left_inv x := by rw [Integration.conj_mul,inv_mul_cancel];simp [conj_apply]
  right_inv x := by rw [Integration.conj_mul,mul_inv_cancel];simp [conj_apply]
  map_add' := map_add (conjMap u)
  map_smul' := map_smul (conjMap u)
  map_lie' := conj_bracket u _ _

theorem inner_commute (u v : Aˣ) (h : Commute u.val v.val) :
    Function.Commute (innerLie u) (innerLie v) := by
  intro x
  change conjMap u (conjMap v x) = conjMap v (conjMap u x)
  rw [Integration.conj_mul,Integration.conj_mul,show u*v = v*u from Units.ext h.eq]

theorem inner_fixed (u : Aˣ) (x : A) : innerLie u x = x ↔ Commute u.val x := by
  change u.val * x * (u⁻¹).val = x ↔ u.val * x = x * u.val
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (· * u.val) h
  · intro h
    rw [h,mul_assoc,Units.mul_inv,mul_one]

theorem inner_twice (u : Aˣ) (h : u*u = 1) : Function.Involutive (innerLie u) := by
  intro x
  change conjMap u (conjMap u x) = x
  rw [Integration.conj_mul,h]
  simp [conj_apply]
