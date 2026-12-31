import Conjectures.LanglandsBridges.Assembly.HeightCharacter

namespace V1Assembly.TraceRoute

variable {N : ℕ} {O : Type} [CommRing O] [Algebra ℂ O]

noncomputable def twVal (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
    (pt ev : O →ₐ[ℂ] ℂ) (η : Fin N → ℂˣ) (d : Fin N → ℤ) : ℂ :=
  ev (e (AddMonoidAlgebra.single d 1)) / pt (e (AddMonoidAlgebra.single d 1)) *
    ((∏ j, η j ^ d j : ℂˣ) : ℂ)

theorem twVal_monomial (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
    (pt : O →ₐ[ℂ] ℂ) (η : Fin N → ℂˣ) (d : Fin N → ℤ) (c : ℝ) (hc : 0 < c) :
    ∃ k : ℂˣ, ∀ ev : O →ₐ[ℂ] ℂ, (c : ℂ) * twVal e pt ev η d =
      ev (e (AddMonoidAlgebra.single d (k : ℂ))) := by
  have hm : pt (e (AddMonoidAlgebra.single d 1)) *
      pt (e (AddMonoidAlgebra.single (-d) 1)) = 1 := by
    simp [← map_mul, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
  let u := ∏ j, η j ^ d j
  let k := Units.mk0 ((c : ℂ) / pt (e (AddMonoidAlgebra.single d 1)) * (u : ℂ))
    (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
      (left_ne_zero_of_mul_eq_one hm)) u.ne_zero)
  refine ⟨k, fun ev => ?_⟩
  have scale : AddMonoidAlgebra.single d (k : ℂ) =
      (k : ℂ) • AddMonoidAlgebra.single d (1 : ℂ) := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [scale, map_smul, map_smul, smul_eq_mul]
  simp only [twVal, k, Units.val_mk0, u, div_eq_mul_inv]
  ring

#print axioms twVal_monomial
end V1Assembly.TraceRoute
