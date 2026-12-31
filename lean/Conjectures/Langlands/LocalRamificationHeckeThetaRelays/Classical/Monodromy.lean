import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilDeligne
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Transfer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

namespace LanglandsBCKit.LocalInterfaces

/-! A degree-two Weil–Deligne parameter as an ordinary L-group lift.
Cayley–Hamilton makes the additive action exactly 1 + t N. -/

noncomputable section
namespace LanglandsBCLocal.Weil

open SemidirectProduct

variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] {q : ℕ}

def modulus (d : W →* Multiplicative ℤ) (hq : 1 < q) : W →* ℂ where
  toFun w := (q : ℂ) ^ (-(d w).toAdd)
  map_one' := by simp
  map_mul' a b := by
    have h : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
    rw [map_mul]
    change (q : ℂ) ^ (-((d a).toAdd + (d b).toAdd)) = _
    rw [neg_add, zpow_add₀ h]

def scaling (d : W →* Multiplicative ℤ) (hq : 1 < q) : W →* MulAut (Multiplicative ℂ) where
  toFun w := AddEquiv.toMultiplicative
    { toFun := fun t => modulus d hq w * t
      invFun := fun t => modulus d hq w⁻¹ * t
      left_inv := fun t => by dsimp only; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv := fun t => by dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      map_add' := fun _ _ => mul_add _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro t
    apply Multiplicative.toAdd.injective
    change modulus d hq 1 * t.toAdd = t.toAdd
    rw [map_one, one_mul]
  map_mul' a b := by
    apply MulEquiv.ext
    intro t
    apply Multiplicative.toAdd.injective
    change modulus d hq (a * b) * t.toAdd = modulus d hq a * (modulus d hq b * t.toAdd)
    rw [map_mul, mul_assoc]

abbrev Deligne (d : W →* Multiplicative ℤ) (hq : 1 < q) :=
  Multiplicative ℂ ⋊[scaling d hq] W

variable [TopologicalSpace W] {d : W →* Multiplicative ℤ} {φ : W}

namespace Parameter

variable (D : Parameter d φ q V)

theorem square [Module.Finite ℂ V] (hV : Module.finrank ℂ V = 2) :
    D.monodromy ^ 2 = 0 := by
  have h := LinearMap.aeval_self_charpoly D.monodromy
  rw [IsNilpotent.charpoly_eq_X_pow_finrank D.property.nilpotent, hV, map_pow,
    Polynomial.aeval_X] at h
  exact h

def integrate (hq : 1 < q) (hN : D.monodromy ^ 2 = 0) :
    Representation ℂ (Deligne d hq) V where
  toFun a := (1 + a.left.toAdd • D.monodromy) * D.rep a.right
  map_one' := by simp
  map_mul' a b := by
    have h₂ (v : V) : D.monodromy (D.monodromy v) = 0 := by
      rw [pow_two] at hN
      exact LinearMap.congr_fun hN v
    have hl : (a * b).left.toAdd =
        a.left.toAdd + (q : ℂ) ^ (-(d a.right).toAdd) * b.left.toAdd := rfl
    have hg (v : V) : D.rep a.right (D.monodromy v) =
        (q : ℂ) ^ (-(d a.right).toAdd) • D.monodromy (D.rep a.right v) :=
      D.property.geometric _ _
    apply LinearMap.ext
    intro v
    simp only [hl, SemidirectProduct.mul_right, map_mul, mul_apply_eq_comp,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul,
      hg, h₂, smul_zero, add_zero, add_smul]
    rw [smul_comm, ← mul_smul]
    abel

theorem integrate_apply {hq : 1 < q} {hN : D.monodromy ^ 2 = 0}
    (a : Deligne d hq) (v : V) :
    D.integrate hq hN a v = D.rep a.right v + a.left.toAdd • D.monodromy (D.rep a.right v) :=
  rfl

end Parameter
end LanglandsBCLocal.Weil
end

end LanglandsBCKit.LocalInterfaces
