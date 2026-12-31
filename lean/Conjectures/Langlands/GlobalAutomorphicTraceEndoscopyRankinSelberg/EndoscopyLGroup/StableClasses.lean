
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Local
open Matrix

variable {F : Type} [Field F]

/-- In the basis (1,θ), θ² = cθ - d. -/
def quad (c d x y : F) := x*x + c*x*y + d*y*y

def mult (c d x y : F) : Matrix (Fin 2) (Fin 2) F := !![x,-d*y;y,x+c*y]

theorem norm_det (c d x y : F) : (mult c d x y).det = quad c d x y := by
  simp [mult,det_fin_two,quad]
  ring

theorem norm_scale (c d x y t : F) :
    quad c d (t*x) (t*y) = t^2 * quad c d x y := by unfold quad; ring

theorem mul_commutes (c d a b x y : F) :
    Commute (mult c d a b) (mult c d x y) := by
  unfold Commute SemiconjBy mult
  rw [mul_fin_two,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem centralizer {a b c d : F} (hb : b ≠ 0) (M : Matrix (Fin 2) (Fin 2) F)
    (h : Commute M (mult c d a b)) : M = mult c d (M 0 0) (M 1 0) := by
  have e := congrFun (congrFun h.eq 0) 0
  have f := congrFun (congrFun h.eq 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, mult] at e f
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · change M 0 1 = -d * M 1 0
    apply mul_right_cancel₀ hb
    linear_combination e
  · rfl
  · change M 1 1 = M 0 0 + c * M 1 0
    apply mul_right_cancel₀ hb
    linear_combination f

def Primitive (v : F → ℤ) (x y : F) :=
  (x ≠ 0 ∧ v x = 0 ∧ (y = 0 ∨ 0 ≤ v y)) ∨
  (y ≠ 0 ∧ v y = 0 ∧ (x = 0 ∨ 0 ≤ v x))

/-- Atomic local inputs: normalized discrete valuation, nonsingular residual
quadratic algebra, and surjectivity of norm on units. No value at zero is used. -/
structure UnramifiedQuad (F : Type) [Field F] where
  c : F
  d : F
  v : F → ℤ
  add : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  pi : Fˣ
  uniformizer : v pi = 1
  separable : c^2 - 4*d ≠ 0
  discUnit : v (c^2 - 4*d) = 0
  residual : ∀ x y, Primitive v x y → quad c d x y ≠ 0 ∧ v (quad c d x y) = 0
  unitNorm : ∀ u : Fˣ, v u = 0 → ∃ x y, quad c d x y = u

namespace UnramifiedQuad
variable (E : UnramifiedQuad F)

theorem v_one : E.v 1 = 0 := by
  have h := E.add 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

def val : Fˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (E.v u)
  map_one' := congrArg _ E.v_one
  map_mul' u v := congrArg _ (E.add u v u.ne_zero v.ne_zero)

theorem v_pow (n : ℤ) : E.v (↑(E.pi ^ n)) = n := by
  have h := congrArg Multiplicative.toAdd (map_zpow E.val E.pi n)
  simpa [val,E.uniformizer] using h

theorem v_div {x t : F} (hx : x ≠ 0) (ht : t ≠ 0) : E.v (x/t) = E.v x - E.v t := by
  have h := E.add (x/t) t (div_ne_zero hx ht) ht
  rw [div_mul_cancel₀ x ht] at h
  omega

theorem normalize (x y : F) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ Primitive E.v (x/t) (y/t) := by
  by_cases hx : x = 0
  · have hy := h.resolve_left (not_not.mpr hx)
    exact ⟨y,hy,Or.inr ⟨div_ne_zero hy hy, by rw [div_self hy,E.v_one],
      Or.inl (by rw [hx,zero_div])⟩⟩
  by_cases hy : y = 0
  · exact ⟨x,hx,Or.inl ⟨div_ne_zero hx hx, by rw [div_self hx,E.v_one],
      Or.inl (by rw [hy,zero_div])⟩⟩
  rcases le_total (E.v x) (E.v y) with e | e
  · exact ⟨x,hx,Or.inl ⟨div_ne_zero hx hx, by rw [div_self hx,E.v_one],
      Or.inr (by rw [E.v_div hy hx]; omega)⟩⟩
  · exact ⟨y,hy,Or.inr ⟨div_ne_zero hy hy, by rw [div_self hy,E.v_one],
      Or.inr (by rw [E.v_div hx hy]; omega)⟩⟩

theorem norm_even (x y : F) (h : quad E.c E.d x y ≠ 0) : Even (E.v (quad E.c E.d x y)) := by
  obtain ⟨t,ht,hp⟩ := E.normalize x y (by
    by_contra! e
    simp [e.1,e.2,quad] at h)
  obtain ⟨hn,hv⟩ := E.residual _ _ hp
  have e := norm_scale E.c E.d (x/t) (y/t) t
  rw [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht] at e
  rw [e, E.add _ _ (pow_ne_zero _ ht) hn, hv, add_zero, sq, E.add _ _ ht ht]
  exact ⟨_,rfl⟩

def kappa : Fˣ →* ℤˣ where
  toFun u := (E.v u).negOnePow
  map_one' := by change (E.v 1).negOnePow = 1; rw [E.v_one]; rfl
  map_mul' u v := by
    change (E.v ((u:F)*v)).negOnePow = _
    rw [E.add _ _ u.ne_zero v.ne_zero, Int.negOnePow_add]

theorem norm_iff (u : Fˣ) : (∃ x y, quad E.c E.d x y = u) ↔ E.kappa u = 1 := by
  change _ ↔ (E.v u).negOnePow = 1
  rw [Int.negOnePow_eq_one_iff]
  constructor
  · rintro ⟨x,y,h⟩
    rw [← h]
    exact E.norm_even x y (h ▸ u.ne_zero)
  · rintro ⟨n,hn⟩
    let t := E.pi^n
    have ht : E.v (t : F) = n := E.v_pow n
    have h : E.v (↑(u/(t*t)) : F) = 0 := by
      rw [Units.val_div_eq_div_val, Units.val_mul, E.v_div u.ne_zero
        (mul_ne_zero t.ne_zero t.ne_zero), E.add _ _ t.ne_zero t.ne_zero, ht,hn]
      omega
    obtain ⟨x,y,e⟩ := E.unitNorm _ h
    refine ⟨t*x,t*y,?_⟩
    rw [norm_scale, e, Units.val_div_eq_div_val, Units.val_mul, sq,
      mul_div_cancel₀ _ (mul_ne_zero t.ne_zero t.ne_zero)]

theorem nontrivial : E.kappa E.pi = -1 := by
  change (E.v E.pi).negOnePow = _
  rw [E.uniformizer]
  rfl

end UnramifiedQuad
end Local

end LanglandsGroups.EndoscopyLGroup
