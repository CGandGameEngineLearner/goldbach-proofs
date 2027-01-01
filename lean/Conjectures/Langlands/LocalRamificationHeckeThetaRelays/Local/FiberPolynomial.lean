import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralOrbit

namespace LanglandsBCKit.LocalInterfaces

/-! A polynomial for each fiber of a finite group map. Translation
moves the coefficients equivariantly. Interpolation on the integral
orbit controls the product even at residue characteristic two. -/

noncomputable section
namespace LanglandsBCLocal.Local.FiberPolynomial

open Polynomial ValuativeRel
variable {G J E : Type*} [Group G] [Group J] [Field E] [ValuativeRel E]
  (r : G →* J) (z : G → integers E)

abbrev Over (t : J) := {g : G // r g = t}

def translate (s : G) : Over r 1 ≃ Over r (r s) where
  toFun a := ⟨s*a.val,by rw [map_mul, a.property, mul_one]⟩
  invFun a := ⟨s⁻¹*a.val,by rw [map_mul,map_inv,a.property, inv_mul_cancel]⟩
  left_inv a := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv a := Subtype.ext (mul_inv_cancel_left _ _)

variable [Finite G]

def poly (t : J) : Polynomial (integers E) :=
  let _ := Fintype.ofFinite (Over r t)
  ∏ i : Over r t, (X - C (z i.val))

abbrev fieldPoly (t : J) : Polynomial E := (poly r z t).map (integers E).subtype

theorem integralCoeff (t : J) (n : ℕ) :
    valuation E ((fieldPoly r z t).coeff n) ≤ 1 := by
  delta fieldPoly
  rw [coeff_map]
  exact ((poly r z t).coeff n).property

theorem factors (t : J) :
    let _ := Fintype.ofFinite (Over r t)
    fieldPoly r z t = ∏ i : Over r t, (X - C (z i.val : E)) := by
  delta fieldPoly poly
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Subring.subtype_apply]

theorem equivariant (s : G) (a : E →+* E) (h : ∀ g, a (z g) = z (s*g)) :
    (fieldPoly r z 1).map a = fieldPoly r z (r s) := by
  let _ := Fintype.ofFinite (Over r 1)
  let _ := Fintype.ofFinite (Over r (r s))
  rw [factors, factors, Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C,h]
  exact Equiv.prod_comp (translate r s) (fun i => X - C (z i.val : E))

theorem value (t : J) :
    let _ := Fintype.ofFinite (Over r t)
    valuation E ((fieldPoly r z t).eval (z 1)) =
      ∏ i : Over r t, valuation E ((z i.val : E) - z 1) := by
  let _ := Fintype.ofFinite (Over r t)
  rw [factors, eval_prod, map_prod]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [eval_sub,eval_C,eval_X,Valuation.map_sub_swap])

theorem first : (fieldPoly r z 1).eval (z 1 : E) = 0 := by
  let _ := Fintype.ofFinite (Over r 1)
  rw [factors,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨1,map_one r⟩ : Over r 1))
    (by simp)

theorem lower (t : J) (inj : Function.Injective z)
    (p : Polynomial (integers E)) (c : integers E)
    (h : ∀ i : Over r t, p.eval (z i.val) = c) :
    valuation E ((integers E).subtype (p.eval (z 1)) - c) ≤
      valuation E ((fieldPoly r z t).eval (z 1)) := by
  let _ := Fintype.ofFinite (Over r t)
  have hd : poly r z t ∣ p - C c := productDivides (fun i : Over r t => z i.val)
    (inj.comp Subtype.val_injective) _ _ (fun i _ => by rw [eval_sub,h,eval_C,sub_self])
  have he := (evalRingHom (z 1)).map_dvd hd
  change eval (z 1) (poly r z t) ∣ eval (z 1) (p - C c) at he
  rw [eval_sub,eval_C] at he
  change _ ≤ valuation E ((fieldPoly r z t).eval ((integers E).subtype (z 1)))
  delta fieldPoly
  rw [eval_map_apply]
  exact integralBound (E := E) he

omit [Finite G] in
theorem evalBound (p : Polynomial E) (x : integers E) {b : ValueGroupWithZero E}
    (hc : ∀ i, valuation E (p.coeff i) ≤ b) :
    valuation E (p.eval (x : E)) ≤ b := by
  rw [eval_eq_sum_range]
  apply (valuation E).map_sum_le
  intro i _
  rw [map_mul,map_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le
    (show valuation E (x : E) ≤ 1 from x.property) : valuation E (x : E) ^ i ≤ 1)
    zero_le).trans ((mul_one _).le.trans (hc i))

end LanglandsBCLocal.Local.FiberPolynomial
end

end LanglandsBCKit.LocalInterfaces
