
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Algebra.Group.AddChar



namespace LanglandsGaloisGeo.LLCGL2Hitchin.Converse
noncomputable section

open Fintype Algebra
variable {k E C : Type*} [Field k] [Field E] [Field C] [Fintype k] [Fintype E]
  [Algebra k E]

/-- Twisting by a character of the base field via the norm. The argument b indexes
the additive frequencies. At b = 1 this is the Gauss sum for ψ composed with trace. -/
def twistedGauss (χ : MulChar E C) (η : MulChar k C) (ψ : AddChar k C) (b : k) : C :=
  ∑ x : E, χ x * η (Algebra.norm k x) * ψ (b * trace k E x)

/-- Regularity excludes the fixed points of the Frobenius action on characters. -/
def Regular (k : Type*) [Fintype k] (χ : MulChar E C) : Prop :=
  ∃ x : E, χ (x ^ card k) ≠ χ x

/-- Central restriction on the residue field. -/
def SameCenter (k : Type*) [Field k] [Algebra k E] (χ χ' : MulChar E C) : Prop :=
  ∀ b : k, χ (algebraMap k E b) = χ' (algebraMap k E b)

theorem norm_frob (k : Type*) [Field k] [Fintype k] [Algebra k E] (x : E) :
    Algebra.norm k (x ^ card k) = Algebra.norm k x :=
  Algebra.norm_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic k E) x

theorem trace_frob (k : Type*) [Field k] [Fintype k] [Algebra k E] (x : E) :
    trace k E (x ^ card k) = trace k E x :=
  Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic k E) x

omit [Fintype k] in
theorem scale_sum (χ : MulChar E C) (η : MulChar k C) {a : E} (ha : a ≠ 0) (f : E → C) :
    χ a * η (Algebra.norm k a) * (∑ x : E, χ x * η (Algebra.norm k x) * f (a * x)) =
      ∑ x : E, χ x * η (Algebra.norm k x) * f x := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => ?_
  rw [Equiv.mulLeft₀_apply, map_mul, map_mul, map_mul]
  ac_rfl

omit [Fintype k] in
theorem gauss_scale (χ : MulChar E C) (η : MulChar k C) (ψ : AddChar k C)
    {b : k} (hb : b ≠ 0) :
    χ (algebraMap k E b) * η (Algebra.norm k (algebraMap k E b)) *
      twistedGauss χ η ψ b = twistedGauss χ η ψ 1 := by
  have h := scale_sum χ η ((map_ne_zero_iff (algebraMap k E)
    (algebraMap k E).injective).2 hb) (fun x => ψ (trace k E x))
  simpa only [twistedGauss, ← Algebra.smul_def, map_smul, smul_eq_mul, one_mul] using h

/-- The missing frequency is zero because no norm twist of a regular character is trivial. -/
theorem gauss_zero {χ : MulChar E C} (hχ : Regular k χ) (η : MulChar k C) (ψ : AddChar k C) :
    twistedGauss χ η ψ 0 = 0 := by
  obtain ⟨x, hx⟩ := hχ
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hx (by rw [zero_pow Fintype.card_ne_zero])
  have h₁ := scale_sum χ η hx₀ (fun _ => 1)
  have h₂ := scale_sum χ η (pow_ne_zero (card k) hx₀) (fun _ => 1)
  rw [norm_frob] at h₂
  by_contra hs
  simp only [twistedGauss, zero_mul, AddChar.map_zero_eq_one] at hs
  exact hx (mul_right_cancel₀
    (MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx₀)))
    (mul_right_cancel₀ hs (h₂.trans h₁.symm)))

/-- A single additive character suffices for every additive frequency. -/
theorem gauss_all {χ χ' : MulChar E C} {ψ : AddChar k C} (hχ : Regular k χ)
    (hχ' : Regular k χ') (hcent : SameCenter k χ χ')
    (hg : ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1)
    (η : MulChar k C) (b : k) :
    twistedGauss χ η ψ b = twistedGauss χ' η ψ b := by
  by_cases hb : b = 0
  · rw [hb, gauss_zero hχ, gauss_zero hχ']
  have hb' := (map_ne_zero_iff (algebraMap k E) (algebraMap k E).injective).mpr hb
  have ha := MulChar.apply_ne_zero_iff (χ := χ) |>.mpr (isUnit_iff_ne_zero.mpr hb')
  have hn := MulChar.apply_ne_zero_iff (χ := η) |>.mpr
    (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff (R := k) |>.mpr hb'))
  apply mul_left_cancel₀ (mul_ne_zero ha hn)
  rw [gauss_scale χ η ψ hb, hcent b, gauss_scale χ' η ψ hb, hg]

section Inversion

variable [CharZero C] [DecidableEq k] [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)]

/-- Dual orthogonality on kˣ, with zero extension at the non-unit. -/
theorem mul_orthogonal (C : Type*) [Field C] [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)]
    [Fintype (MulChar k C)] (x : k) :
    ∑ η : MulChar k C, η x = if x = 1 then (card (MulChar k C) : C) else 0 := by
  split_ifs with hx
  · simp [hx]
  obtain ⟨ξ, hξ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity k C hx
  refine eq_zero_of_mul_eq_self_left hξ ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft ξ) _ _ fun η => (MulChar.mul_apply ξ η x).symm

omit [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)] in
theorem add_orthogonal {ψ : AddChar k C} (hψ : ψ ≠ 1) (x : k) :
    ∑ b : k, ψ (b * x) = if x = 0 then (card k : C) else 0 := by
  split_ifs with hx
  · simp [hx]
  simp_rw [mul_comm _ x]
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr
    (fun h => hψ ((ψ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hx)).mp h))

/-- Recover all norm-fibers by multiplicative Fourier inversion. -/
theorem norm_fiber {f g : E → C} {d : k} (hd : d ≠ 0)
    (h : ∀ η : MulChar k C,
      ∑ x : E, f x * η (Algebra.norm k x) = ∑ x : E, g x * η (Algebra.norm k x)) :
    ∑ x : E, (if Algebra.norm k x = d then f x else 0) =
      ∑ x : E, (if Algebra.norm k x = d then g x else 0) := by
  let := Fintype.ofFinite (MulChar k C)
  have inv (w : E → C) :
      ∑ η : MulChar k C, (∑ x : E, w x * η (Algebra.norm k x)) * η d⁻¹ =
        (∑ x : E, (if Algebra.norm k x = d then w x else 0)) * (card (MulChar k C) : C) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_assoc, ← map_mul, ← Finset.mul_sum, mul_orthogonal, ← div_eq_mul_inv,
      div_eq_one_iff_eq hd]
    split_ifs <;> simp
  apply mul_right_cancel₀ (Nat.cast_ne_zero (R := C) |>.mpr (Fintype.card_ne_zero
    (α := MulChar k C)))
  rw [← inv f, ← inv g]
  simp_rw [h]

omit [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)] in
/-- Recover all trace-fibers by additive Fourier inversion. -/
theorem trace_fiber {f g : E → C} {ψ : AddChar k C} (hψ : ψ ≠ 1) (t : k)
    (h : ∀ b : k, ∑ x : E, f x * ψ (b * trace k E x) = ∑ x : E, g x * ψ (b * trace k E x)) :
    ∑ x : E, (if trace k E x = t then f x else 0) =
      ∑ x : E, (if trace k E x = t then g x else 0) := by
  have inv (w : E → C) :
      ∑ b : k, (∑ x : E, w x * ψ (b * trace k E x)) * ψ (b * -t) =
        (∑ x : E, (if trace k E x = t then w x else 0)) * (card k : C) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add, ← Finset.mul_sum, add_orthogonal hψ, ← sub_eq_add_neg, sub_eq_zero]
    split_ifs <;> simp
  apply mul_right_cancel₀ (Nat.cast_ne_zero (R := C) |>.mpr (Fintype.card_ne_zero (α := k)))
  rw [← inv f, ← inv g]
  simp_rw [h]

/-- Twisted Gauss sums determine the pushforward of the character by (trace, norm). -/
theorem joint_fiber {χ χ' : MulChar E C} {ψ : AddChar k C} (hψ : ψ ≠ 1)
    (hχ : Regular k χ) (hχ' : Regular k χ') (hcent : SameCenter k χ χ')
    (hg : ∀ η : MulChar k C, twistedGauss χ η ψ 1 = twistedGauss χ' η ψ 1)
    (t : k) {d : k} (hd : d ≠ 0) :
    ∑ x : E with trace k E x = t ∧ Algebra.norm k x = d, χ x =
    ∑ x : E with trace k E x = t ∧ Algebra.norm k x = d, χ' x := by
  simp_rw [Finset.sum_filter, ite_and]
  apply trace_fiber hψ t
  intro b
  simp only [ite_mul, zero_mul]
  apply norm_fiber hd
  intro η
  simp_rw [mul_right_comm (χ _) (ψ _), mul_right_comm (χ' _) (ψ _)]
  exact gauss_all hχ hχ' hcent hg η b

end Inversion

end
end LanglandsGaloisGeo.LLCGL2Hitchin.Converse
