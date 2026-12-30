import Adjoint161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

def unitPoint (u : Fin r → Circle) : SatTorus r := fun i => Circle.toUnits (u i)

theorem unitPoint_fixed (u : Fin r → Circle) : dualStar (unitPoint u) = unitPoint u :=
  (unitary_iff _).mpr (fun i => Circle.norm_coe (u i))

def frequency (a : Lattice r) : (Fin r → Circle) →* ℂ where
  toFun u := powerFn a (unitPoint u)
  map_one' := by simp [powerFn,monomial,unitPoint]
  map_mul' u v := by
    simp only [powerFn,monomial,unitPoint,Pi.mul_apply,map_mul,Units.val_mul,mul_zpow,
      Finset.prod_mul_distrib]

theorem circle_sep {a b : ℤ} (h : ∀ z : Circle, (z : ℂ)^a = (z : ℂ)^b) : a = b := by
  by_contra he
  let d := a-b
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr he)
  let z := Circle.exp (Real.pi / (d : ℝ))
  have hn : (z : ℂ) ≠ 0 := (Circle.toUnits z).ne_zero
  have e : (z : ℂ)^d = 1 := by
    rw [show d = a-b from rfl,zpow_sub₀ hn,h z,div_self (zpow_ne_zero _ hn)]
  have ex : (z : ℂ)^d = -1 := by
    unfold z
    rw [Circle.coe_exp,← Complex.exp_int_mul,Complex.ofReal_div,Complex.ofReal_intCast,
      ← mul_assoc,mul_div_cancel₀ _ hd,Complex.exp_pi_mul_I]
  rw [e] at ex
  norm_num at ex

#print axioms frequency
#print axioms circle_sep
