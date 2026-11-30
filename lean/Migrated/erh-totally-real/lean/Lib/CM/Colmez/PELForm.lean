import Mathlib.Algebra.Quaternion

/-!
# The skew form of the quaternionic PEL datum

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1,
(3.1.1)–(3.1.2). There `B` is a quaternion algebra over the totally real field `F`, `E/F` the CM
extension, `B' = B ⊗_F E`, `b ↦ b̄` the involution of `B'` induced by the canonical involution of
`B` and the complex conjugation of `E`, `γ' ∈ B'` invertible with `γ̄' = -γ'`, and on `V' = B'`

  `ψ'(v, w) = tr_{E/ℚ} tr_{B'/E} (γ' v w̄)`                                   (3.1.1)

"This form induces an involution `*` on `B'` by"

  `ψ'(ℓ v, w) = ψ'(v, ℓ* w)`,   `ℓ* = γ'⁻¹ ℓ̄ γ'`.                            (3.1.2)

This file proves that `ψ'` is skew-symmetric and that (3.1.2) holds:

* `New.Colmez.pelForm`, `pelForm_swap`, `pelForm_mul_left`: for any ring with an anti-involution
  and an additive map `T` with `T (a b) = T (b a)` and `T ā = T a`.
* `New.Colmez.quaternionBar`, `quaternionTrace`, `quaternionPelForm_swap`,
  `quaternionPelForm_mul_left`: for `B' = ℍ[E, a, 0, c]` (which is `B ⊗_F E` for
  `B = ℍ[F, a, 0, c]`),
  an involution `σ` of `E` fixing `a` and `c`, and an additive map `τ` on `E` with `τ ∘ σ = τ`
  (for instance `tr_{E/ℚ}`).
-/

namespace New.Colmez

section Abstract

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- The form `ψ(v, w) = T (γ v w̄)` of (3.1.1), for an additive map `T` and a map `bar`. -/
def pelForm (T : A →+ M) (bar : A → A) (γ v w : A) : M := T (γ * v * bar w)

/-- `ψ` is skew-symmetric: `ψ(w, v) = -ψ(v, w)`, when `bar` is an anti-involution, `T` is a trace
(`T (a b) = T (b a)`) invariant under `bar`, and `γ̄ = -γ`. -/
theorem pelForm_swap (T : A →+ M) {bar : A → A} (h_anti : ∀ a b, bar (a * b) = bar b * bar a)
    (h_invol : ∀ a, bar (bar a) = a) (hT_comm : ∀ a b, T (a * b) = T (b * a))
    (hT_bar : ∀ a, T (bar a) = T a) {γ : A} (hγ : bar γ = -γ) (v w : A) :
    pelForm T bar γ w v = -pelForm T bar γ v w := by
  unfold pelForm
  calc T (γ * w * bar v) = T (bar (γ * w * bar v)) := (hT_bar _).symm
    _ = T (v * (bar w * bar γ)) := by rw [h_anti, h_anti, h_invol]
    _ = -T (v * bar w * γ) := by rw [hγ, mul_neg, mul_neg, map_neg, ← mul_assoc]
    _ = -T (γ * (v * bar w)) := by rw [hT_comm]
    _ = -T (γ * v * bar w) := by rw [mul_assoc]

/-- The adjoint identity (3.1.2): `ψ(ℓ v, w) = ψ(v, ℓ* w)` with `ℓ* = γ⁻¹ ℓ̄ γ`, where `u` is the
inverse of `γ`. -/
theorem pelForm_mul_left (T : A →+ M) {bar : A → A} (h_anti : ∀ a b, bar (a * b) = bar b * bar a)
    (h_invol : ∀ a, bar (bar a) = a) (hT_comm : ∀ a b, T (a * b) = T (b * a))
    {γ u : A} (hγ : bar γ = -γ) (hu : u * γ = 1) (hu' : γ * u = 1) (ℓ v w : A) :
    pelForm T bar γ (ℓ * v) w = pelForm T bar γ v (u * bar ℓ * γ * w) := by
  have h_one : bar 1 = 1 := by
    have h1 : bar (bar 1) = 1 := h_invol 1
    have h2 : bar (bar 1 * 1) = bar 1 * bar (bar 1) := h_anti _ _
    rw [mul_one, h1, mul_one] at h2
    exact h2.symm
  have h_bar_u : bar u = -u := by
    have h1 : bar u * γ = -1 := by
      have h := congrArg bar hu'
      rw [h_anti, hγ, mul_neg, h_one] at h
      exact neg_eq_iff_eq_neg.1 h
    calc bar u = bar u * (γ * u) := by rw [hu', mul_one]
      _ = bar u * γ * u := (mul_assoc _ _ _).symm
      _ = -u := by rw [h1, neg_one_mul]
  unfold pelForm
  have h_bar : bar (u * bar ℓ * γ * w) = bar w * γ * ℓ * u := by
    rw [h_anti, h_anti, h_anti, h_invol, hγ, h_bar_u]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [h_bar]
  calc T (γ * (ℓ * v) * bar w) = T (γ * ℓ * (v * bar w)) := by simp only [mul_assoc]
    _ = T (v * bar w * (γ * ℓ)) := hT_comm _ _
    _ = T (u * γ * (v * bar w * (γ * ℓ))) := by rw [hu, one_mul]
    _ = T (u * (γ * (v * bar w * (γ * ℓ)))) := by rw [mul_assoc]
    _ = T (γ * (v * bar w * (γ * ℓ)) * u) := hT_comm _ _
    _ = T (γ * v * (bar w * γ * ℓ * u)) := by simp only [mul_assoc]

end Abstract

/-! ### The algebra `B' = ℍ[E, a, 0, c]` with the involution of (3.1.1) -/

section Quaternion

open Quaternion

variable {E M : Type*} [CommRing E] [AddCommGroup M] {a c : E}

/-- The involution `b ↦ b̄` of `B' = ℍ[E, a, 0, c]` induced by the canonical involution of the
quaternion algebra and by `σ` on the coefficients:
`r + x i + y j + z k ↦ σ r - σ x i - σ y j - σ z k`. -/
def quaternionBar (σ : E →+* E) (z : ℍ[E,a,0,c]) : ℍ[E,a,0,c] :=
  ⟨σ z.re, -σ z.imI, -σ z.imJ, -σ z.imK⟩

/-- `b ↦ b̄` reverses products, when `σ` fixes the parameters `a` and `c`. -/
theorem quaternionBar_mul (σ : E →+* E) (ha : σ a = a) (hc : σ c = c) (z w : ℍ[E,a,0,c]) :
    quaternionBar σ (z * w) = quaternionBar σ w * quaternionBar σ z := by
  obtain ⟨r, i, j, k⟩ := z
  obtain ⟨r', i', j', k'⟩ := w
  simp only [quaternionBar, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk.injEq, map_add,
    map_sub, map_mul, map_zero, ha, hc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `b ↦ b̄` is an involution, when `σ` is. -/
theorem quaternionBar_quaternionBar (σ : E →+* E) (hσ : ∀ e, σ (σ e) = e) (z : ℍ[E,a,0,c]) :
    quaternionBar σ (quaternionBar σ z) = z := by
  obtain ⟨r, i, j, k⟩ := z
  simp [quaternionBar, hσ]

/-- The map `b ↦ τ (tr_{B'/E} b)`, with the reduced trace `tr_{B'/E} b = 2 re b`. -/
def quaternionTrace (τ : E →+ M) : ℍ[E,a,0,c] →+ M where
  toFun z := τ (z.re + z.re)
  map_zero' := by simp
  map_add' z w := by
    obtain ⟨r, i, j, k⟩ := z
    obtain ⟨r', i', j', k'⟩ := w
    simp only [QuaternionAlgebra.mk_add_mk, ← map_add]
    congr 1
    ring

/-- The reduced trace is a trace: `tr (z w) = tr (w z)`. -/
theorem quaternionTrace_mul_comm (τ : E →+ M) (z w : ℍ[E,a,0,c]) :
    quaternionTrace τ (z * w) = quaternionTrace τ (w * z) := by
  obtain ⟨r, i, j, k⟩ := z
  obtain ⟨r', i', j', k'⟩ := w
  simp only [quaternionTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuaternionAlgebra.mk_mul_mk]
  congr 1
  ring

/-- The reduced trace of `b̄` is `σ` of the reduced trace of `b`; so `τ ∘ tr` is invariant under
`b ↦ b̄` when `τ ∘ σ = τ`. -/
theorem quaternionTrace_quaternionBar (σ : E →+* E) (τ : E →+ M) (hτ : ∀ e, τ (σ e) = τ e)
    (z : ℍ[E,a,0,c]) : quaternionTrace τ (quaternionBar σ z) = quaternionTrace τ z := by
  simp only [quaternionTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, quaternionBar, ← map_add, hτ]

/-- **(3.1.1) is skew-symmetric.** On `B' = ℍ[E, a, 0, c]` with `σ` an involution of `E` fixing
`a` and `c`, `τ` additive with `τ ∘ σ = τ`, and `γ̄ = -γ`: `ψ'(w, v) = -ψ'(v, w)` for
`ψ'(v, w) = τ (tr_{B'/E} (γ v w̄))`. -/
theorem quaternionPelForm_swap (σ : E →+* E) (ha : σ a = a) (hc : σ c = c)
    (hσ : ∀ e, σ (σ e) = e) (τ : E →+ M) (hτ : ∀ e, τ (σ e) = τ e)
    {γ : ℍ[E,a,0,c]} (hγ : quaternionBar σ γ = -γ) (v w : ℍ[E,a,0,c]) :
    pelForm (quaternionTrace τ) (quaternionBar σ) γ w v =
      -pelForm (quaternionTrace τ) (quaternionBar σ) γ v w :=
  pelForm_swap _ (quaternionBar_mul σ ha hc) (quaternionBar_quaternionBar σ hσ)
    (quaternionTrace_mul_comm τ) (quaternionTrace_quaternionBar σ τ hτ) hγ v w

/-- **(3.1.2).** In the same setting, with `u = γ⁻¹`: `ψ'(ℓ v, w) = ψ'(v, ℓ* w)` for
`ℓ* = γ⁻¹ ℓ̄ γ`. -/
theorem quaternionPelForm_mul_left (σ : E →+* E) (ha : σ a = a) (hc : σ c = c)
    (hσ : ∀ e, σ (σ e) = e) (τ : E →+ M)
    {γ u : ℍ[E,a,0,c]} (hγ : quaternionBar σ γ = -γ) (hu : u * γ = 1) (hu' : γ * u = 1)
    (ℓ v w : ℍ[E,a,0,c]) :
    pelForm (quaternionTrace τ) (quaternionBar σ) γ (ℓ * v) w =
      pelForm (quaternionTrace τ) (quaternionBar σ) γ v (u * quaternionBar σ ℓ * γ * w) :=
  pelForm_mul_left _ (quaternionBar_mul σ ha hc) (quaternionBar_quaternionBar σ hσ)
    (quaternionTrace_mul_comm τ) hγ hu hu' ℓ v w

end Quaternion

end New.Colmez
