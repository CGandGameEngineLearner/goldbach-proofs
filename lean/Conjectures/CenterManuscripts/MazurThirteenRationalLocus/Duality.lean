import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Root

namespace X13.Cover

open Polynomial NumberField

noncomputable section

/- The coefficient of the highest term of the standard representative.
   A product of two quadratic polynomials lies in its kernel. -/
def top : K →ₗ[ℚ] ℚ :=
  (lcoeff ℚ 5).comp (AdjoinRoot.modByMonicHom monic_F)

private theorem top_eval {p : ℚ[X]} (h : p.natDegree ≤ 5) :
    top (aeval z p) = p.coeff 5 := by
  rw [eval_mk, top, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic_F).mpr (degree_lt_degree (by rw [deg_F]; omega)),
    lcoeff_apply]

theorem top_low {p : ℚ[X]} (h : p.natDegree ≤ 4) :
    top (aeval z p) = 0 := by
  rw [top_eval (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem top_high : top (z^5) = 1 := by
  have h := top_eval (p := X^5) (by simp)
  simpa using h

def iota : K := (-z^3 - z^2 + 2*z + 1) / (2*z*(z+1))

private theorem sos :
    (-z^3 - z^2 + 2*z + 1)^2 + (2*z*(z+1))^2 = 0 := by
  have h := z_zero
  simp [F, map_ofNat] at h
  linear_combination h

private theorem denom_ne : 2*z*(z+1) ≠ 0 := by
  intro h
  have hz := sos
  rw [h, zero_pow (by decide), add_zero, sq_eq_zero_iff] at hz
  rcases (mul_eq_zero.mp h) with h0 | h1
  · have : z = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [this] at hz
    norm_num at hz
  · rw [show z = -1 from eq_neg_of_add_eq_zero_left h1] at hz
    norm_num at hz

theorem iota_sq : iota^2 = -1 := by
  rw [iota, div_pow, div_eq_iff (pow_ne_zero 2 denom_ne)]
  linear_combination sos

abbrev V := Fin 3 → ℚ

def quad (a : V) : ℚ[X] := C (a 0) + C (a 1)*X + C (a 2)*X^2

theorem quad_deg (a : V) : (quad a).natDegree ≤ 2 := by
  unfold quad
  compute_degree!

def Q : V →ₗ[ℚ] K :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun a => aeval z (quad a)
    map_zero' := by simp [quad]
    map_add' := by
      intro a b
      have h : quad (a+b) = quad a + quad b := by
        simp [quad]
        ring
      rw [h, map_add]
  }

theorem Q_def (a : V) : Q a = aeval z (quad a) := rfl

theorem top_mul_Q (a b : V) : top (Q a * Q b) = 0 := by
  rw [Q_def, Q_def, ← map_mul]
  exact top_low (natDegree_mul_le.trans (by have := quad_deg a; have := quad_deg b; omega))

private theorem poly_split (a b : V)
    (h : 2*X*(X+1)*quad a + (-X^3-X^2+2*X+1)*quad b = 0) :
    a = 0 ∧ b = 0 := by
  have he :
      C (b 0) +
      C (2*a 0 + 2*b 0 + b 1)*X +
      C (2*a 0 + 2*a 1 - b 0 + 2*b 1 + b 2)*X^2 +
      C (2*a 1 + 2*a 2 - b 0 - b 1 + 2*b 2)*X^3 +
      C (2*a 2 - b 1 - b 2)*X^4 +
      C (-b 2)*X^5 = 0 := by
    rw [← h]
    simp [quad, map_ofNat]
    ring
  have hc (n : ℕ) := congrArg (fun p : ℚ[X] => p.coeff n) he
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  simp only [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C, coeff_zero] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  constructor <;> funext n <;> fin_cases n <;> simp <;> linarith only [h0,h1,h2,h3,h4,h5]

def split : V × V →ₗ[ℚ] K :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun a => Q a.1 + iota * Q a.2
    map_zero' := by simp
    map_add' := by intro a b; simp; ring
  }

theorem split_def (a : V × V) : split a = Q a.1 + iota * Q a.2 := rfl

private theorem split_inj : Function.Injective split := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a,b⟩ h
  change Q a + iota*Q b = 0 at h
  have hc : 2*X*(X+1)*quad a + (-X^3-X^2+2*X+1)*quad b = 0 := by
    apply z_short
    · unfold quad
      compute_degree!
    · simp only [map_add, map_mul, map_sub, map_pow, map_neg, map_one, aeval_X, map_ofNat,
        ← Q_def]
      have he : 2*z*(z+1)*iota = -z^3-z^2+2*z+1 := mul_div_cancel₀ _ denom_ne
      rw [← he, mul_assoc _ iota, ← mul_add, h, mul_zero]
  exact Prod.ext (poly_split a b hc).1 (poly_split a b hc).2

def splitEquiv : (V × V) ≃ₗ[ℚ] K :=
  LinearEquiv.ofInjectiveOfFinrankEq split split_inj (by
    simp [Module.finrank_prod, V, z_fin])

theorem split_apply (a : V × V) : splitEquiv a = Q a.1 + iota * Q a.2 := rfl

theorem Q_inj : Function.Injective Q := by
  intro a b h
  have hx : (a, (0 : V)) = (b, 0) := splitEquiv.injective (by simp [split_apply, h])
  exact congrArg Prod.fst hx

end
end X13.Cover
