import Lib.CM.Colmez.PELPolarization
import Lib.CM.Colmez.PELForm

/-!
# The global quaternionic PEL datum and its real places (Yuan–Zhang §3.1)

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1.

`B' = B ⊗_F E` is `ℍ[E, a, 0, c]` for `B = ℍ[F, a, 0, c]` and `E = F(ε)`, `ε² = a`. This file
gives, for a ring homomorphism `φ : E → ℂ` with `φ ε = i s` (`s` real; so `φ a = −s²`) and
`φ c = c'` real, the model of `B'` at the real place below `φ`:

* `splitB φ s : ℍ[E, a, 0, c] → M₂(ℂ)`, a ring homomorphism (`splitB_one`, `splitB_add`,
  `splitB_mul`), with `tr (splitB q) = φ (tr_{B'/E} q)` (`trace_splitB`);
* `splitB_quaternionBar`: the involution of `B'` (`New.Colmez.quaternionBar`: canonical involution
  of `B`, the conjugation `σ` of `E`) becomes `barE c'`, when `φ ∘ σ` is the complex conjugate of
  `φ`;
* `trR_splitB_pel`: so the form `ψ'` of (3.1.1), before the trace from `F` to `ℚ`, is at this
  place the form `psiE` of `PELPolarization.lean`;
* `splitB_scalar`, `splitB_cm`: the two copies of `E` in `B'` — the coefficient field acts by the
  scalar `φ e`; the subfield `F + F i_B` of `B` goes to `diag (φ₁ e, \bar{φ₁ e})`. With
  `hodgeMatrix_mul_splitChange` (the complex structure of the CM point is right multiplication by
  `diag (−i, i)`): on the part of `V'_τ` where the complex structure is `+i` (the second column)
  right multiplication by `e ∈ E ⊂ B` is multiplication by `\bar{φ₁ e}`;
* `pelGamma ε α β = α i_B + β ε` (`α, β ∈ F`), with `quaternionBar_pelGamma` (`γ̄' = −γ'`),
  `pelGamma_mul_inv` (invertible when its reduced norm `a (β² − α²)` is) and
  `splitB_pelGamma : splitB γ' = i s · diag (β + α, β − α)`;
* **`pelGamma_polarization_def`**, **`pelGamma_polarization_split`**: `ψ'` polarises the complex
  structure at a definite place (`c' < 0`) iff-direction `φ (β + α) > 0`, `φ (β − α) > 0`, and at
  the split place (`c' > 0`), for the complex structure of every point of the upper half-plane
  in the real model, when `φ (β + α) < 0 < φ (β − α)`.

Hence the global choice `β + α = −c`, `β − α = 1` (`c` positive at the split place only) is a
`γ'` as in the source, provided the embedding `φ_σ` of `E` at each definite place is the one with
`φ_σ ε = + i s_σ`, `s_σ > 0`: the polarisation determines the CM type `Φ₁`.
-/

noncomputable section

namespace New.Colmez.PELHodge

open Matrix Complex
open scoped Quaternion

variable {E : Type*} [CommRing E] {a c : E}

/-- The model of `B' = ℍ[E, a, 0, c]` at the real place below `φ : E → ℂ`. -/
def splitB (φ : E →+* ℂ) (s : ℝ) (q : ℍ[E,a,0,c]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![φ q.re + Complex.I * s * φ q.imI, φ c * (φ q.imJ + Complex.I * s * φ q.imK);
    φ q.imJ - Complex.I * s * φ q.imK, φ q.re - Complex.I * s * φ q.imI]

private lemma I_mul_I_mul (x y : ℂ) : Complex.I * x * (Complex.I * y) = -(x * y) := by
  linear_combination x * y * Complex.I_mul_I

theorem splitB_one (φ : E →+* ℂ) (s : ℝ) : splitB φ s (1 : ℍ[E,a,0,c]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitB]

theorem splitB_add (φ : E →+* ℂ) (s : ℝ) (q q' : ℍ[E,a,0,c]) :
    splitB φ s (q + q') = splitB φ s q + splitB φ s q' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitB] <;> ring

/-- The model is multiplicative when `φ a = −s²`. -/
theorem splitB_mul (φ : E →+* ℂ) {s : ℝ} (ha : φ a = -((s : ℂ) ^ 2)) (q q' : ℍ[E,a,0,c]) :
    splitB φ s (q * q') = splitB φ s q * splitB φ s q' := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  obtain ⟨r0, r1, r2, r3⟩ := q'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [splitB, QuaternionAlgebra.mk_mul_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, map_add, map_sub, map_mul,
      map_zero, ha]
    linear_combination (-(s : ℂ) ^ 2 * φ q1 * φ r1 + (s : ℂ) ^ 2 * φ c * φ q3 * φ r3) * hI
  · simp only [splitB, QuaternionAlgebra.mk_mul_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, map_add, map_sub, map_mul,
      map_zero, ha]
    linear_combination (-(s : ℂ) ^ 2 * φ c * φ q1 * φ r3 + (s : ℂ) ^ 2 * φ c * φ q3 * φ r1) * hI
  · simp only [splitB, QuaternionAlgebra.mk_mul_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, map_add, map_sub, map_mul,
      map_zero, ha]
    linear_combination (-(s : ℂ) ^ 2 * φ q1 * φ r3 + (s : ℂ) ^ 2 * φ q3 * φ r1) * hI
  · simp only [splitB, QuaternionAlgebra.mk_mul_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue, map_add, map_sub, map_mul,
      map_zero, ha]
    linear_combination (-(s : ℂ) ^ 2 * φ q1 * φ r1 + (s : ℂ) ^ 2 * φ c * φ q3 * φ r3) * hI

/-- The trace of the model is `φ` of the reduced trace. -/
theorem trace_splitB (φ : E →+* ℂ) (s : ℝ) (q : ℍ[E,a,0,c]) :
    (splitB φ s q).trace = φ (q.re + q.re) := by
  rw [Matrix.trace_fin_two]
  simp [splitB]

/-- The involution of `B'` in the model: `barE`. -/
theorem splitB_quaternionBar (φ : E →+* ℂ) (σ : E →+* E)
    (hσ : ∀ e, φ (σ e) = starRingEnd ℂ (φ e)) {c' : ℝ} (hc : φ c = c') (hc' : c' ≠ 0) (s : ℝ)
    (q : ℍ[E,a,0,c]) :
    splitB φ s (New.Colmez.quaternionBar σ q) = barE c' (splitB φ s q) := by
  have hc'' : (c' : ℂ) ≠ 0 := by exact_mod_cast hc'
  obtain ⟨q0, q1, q2, q3⟩ := q
  ext i j
  fin_cases i <;> fin_cases j
  · simp [splitB, barE, New.Colmez.quaternionBar, hσ, Complex.conj_ofReal]
  · simp [splitB, barE, New.Colmez.quaternionBar, hσ, hc, Complex.conj_ofReal]
    ring
  · simp [splitB, barE, New.Colmez.quaternionBar, hσ, hc, Complex.conj_ofReal]
    field_simp
    ring
  · simp [splitB, barE, New.Colmez.quaternionBar, hσ, Complex.conj_ofReal]

/-- **The form (3.1.1) at a real place**: `tr_{ℂ/ℝ} φ (tr_{B'/E} (γ v w̄)) = ψ_E (γ; v, w)`. -/
theorem trR_splitB_pel (φ : E →+* ℂ) (σ : E →+* E) (hσ : ∀ e, φ (σ e) = starRingEnd ℂ (φ e))
    {c' : ℝ} (hc : φ c = c') (hc' : c' ≠ 0) {s : ℝ} (ha : φ a = -((s : ℂ) ^ 2))
    (γ v w : ℍ[E,a,0,c]) :
    2 * (φ ((γ * v * New.Colmez.quaternionBar σ w).re +
        (γ * v * New.Colmez.quaternionBar σ w).re)).re =
      psiE c' (splitB φ s γ) (splitB φ s v) (splitB φ s w) := by
  rw [psiE, trR, ← splitB_quaternionBar φ σ hσ hc hc', ← splitB_mul φ ha, ← splitB_mul φ ha,
    trace_splitB]

/-- The coefficient field `E` of `B' = B ⊗_F E` acts by the scalar `φ e`. -/
theorem splitB_scalar (φ : E →+* ℂ) (s : ℝ) (e : E) :
    splitB φ s (⟨e, 0, 0, 0⟩ : ℍ[E,a,0,c]) = φ e • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitB]

/-- The subfield `E = F + F i_B` of `B` goes to `diag (φ₁ e, \bar{φ₁ e})`, `φ₁ (u + v i_B) =
φ u + i s φ v`. -/
theorem splitB_cm (φ : E →+* ℂ) (s : ℝ) (u v : E) :
    splitB φ s (⟨u, v, 0, 0⟩ : ℍ[E,a,0,c]) =
      Matrix.diagonal ![φ u + Complex.I * s * φ v, φ u - Complex.I * s * φ v] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitB]

/-! ### The element `γ'` -/

/-- `γ' = α i_B + β ε`: `α (i_B ⊗ 1) + β (1 ⊗ ε)` in `B ⊗_F E`. -/
def pelGamma (ε α β : E) : ℍ[E,a,0,c] := ⟨β * ε, α, 0, 0⟩

/-- `γ̄' = −γ'`, when the conjugation `σ` of `E` fixes `α`, `β` and sends `ε` to `−ε`. -/
theorem quaternionBar_pelGamma (σ : E →+* E) {ε α β : E} (hε : σ ε = -ε) (hα : σ α = α)
    (hβ : σ β = β) :
    New.Colmez.quaternionBar σ (pelGamma ε α β : ℍ[E,a,0,c]) = -pelGamma ε α β := by
  simp [New.Colmez.quaternionBar, pelGamma, hε, hα, hβ]

/-- **`γ'` is invertible** when its reduced norm `a (β² − α²)` is: with `d` the inverse of the
reduced norm, `γ'⁻¹ = d γ̄'` (canonical involution of `B'`). -/
theorem pelGamma_mul_inv {ε α β d : E} (hε : ε * ε = a) (hd : d * (a * (β * β - α * α)) = 1) :
    (pelGamma ε α β : ℍ[E,a,0,c]) * ⟨d * (β * ε), -(d * α), 0, 0⟩ = 1 ∧
      (⟨d * (β * ε), -(d * α), 0, 0⟩ : ℍ[E,a,0,c]) * pelGamma ε α β = 1 := by
  constructor
  · ext
    · simp only [pelGamma, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.re_one]
      linear_combination (d * β * β) * hε + hd
    · simp only [pelGamma, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.imI_one]
      ring
    · simp [pelGamma]
    · simp [pelGamma]
  · ext
    · simp only [pelGamma, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.re_one]
      linear_combination (d * β * β) * hε + hd
    · simp only [pelGamma, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.imI_one]
      ring
    · simp [pelGamma]
    · simp [pelGamma]

/-- `γ'` in the model: `i s · diag (β + α, β − α)`. -/
theorem splitB_pelGamma (φ : E →+* ℂ) {s : ℝ} {ε α β : E} (hε : φ ε = Complex.I * s)
    {α' β' : ℝ} (hα : φ α = α') (hβ : φ β = β') :
    splitB φ s (pelGamma ε α β : ℍ[E,a,0,c]) = gammaE s (β' + α') (β' - α') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitB, pelGamma, gammaE, hε, hα, hβ] <;> ring

/-- **The polarisation at a definite place** (`φ c < 0`): with `φ ε = i s`, `s > 0`, and
`φ (β + α) > 0`, `φ (β − α) > 0`, the form `ψ'` is positive on the scalar complex structure. -/
theorem pelGamma_polarization_def (φ : E →+* ℂ) {s : ℝ} (hs : 0 < s) {ε α β : E}
    (hε : φ ε = Complex.I * s) {α' β' c' : ℝ} (hα : φ α = α') (hβ : φ β = β') (hc' : c' < 0)
    (h1 : 0 < β' + α') (h2 : 0 < β' - α') {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < psiE c' (splitB φ s (pelGamma ε α β : ℍ[E,a,0,c])) X (Complex.I • X) := by
  rw [splitB_pelGamma φ hε hα hβ]
  exact polarization_E_def_pos hc' hs h1 h2 hX

/-- **The polarisation at the split place** (`φ c = p² > 0`), in the real model, for the complex
structure of every `z` in the upper half-plane: with `φ ε = i s`, `s > 0`, and
`φ (β + α) < 0 < φ (β − α)`. -/
theorem pelGamma_polarization_split (φ : E →+* ℂ) {s p : ℝ} (hs : 0 < s) (hp : p ≠ 0)
    {ε α β : E} (hε : φ ε = Complex.I * s) {α' β' : ℝ} (hα : φ α = α') (hβ : φ β = β')
    (h1 : β' + α' < 0) (h2 : 0 < β' - α') {z : ℂ} (hz : 0 < z.im)
    {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : m ≠ 0) :
    0 < psiSplit (splitChange s p * splitB φ s (pelGamma ε α β : ℍ[E,a,0,c]) *
      (splitChange s p)⁻¹) m (m * hodgeMatrix z) := by
  rw [splitB_pelGamma φ hε hα hβ]
  exact polarization_split_pos_of_gammaE hs hp h1 h2 hz hm

end New.Colmez.PELHodge

end
