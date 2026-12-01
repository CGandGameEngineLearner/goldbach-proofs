import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# The Hodge structure of the quaternionic PEL datum at the real places (Yuan–Zhang §3.1)

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1,
pp. 19–21. There `B` is a quaternion algebra over the totally real field `F`, split at one real
place `τ` and definite at the others, `E/F` is a CM extension, `B' = B ⊗_F E`, `V' = B'`, and

  `ψ'(v, w) = tr_{E/ℚ} tr_{B'/E} (γ' v w̄)`,  `γ̄' = −γ'`.                       (3.1.1)

"The composition of `h'` and the action of `G'(ℝ)` on `V'_ℝ` induce a Hodge structure on `V'` of
weights `(−1, 0)` and `(0, −1)`. One can choose a `γ` such that `ψ'` induces a polarization of the
Hodge structure `(V', h')`: `ψ'(x, x h'(i)⁻¹) ≥ 0` for all `x ∈ V'_ℝ`", and the action of `B'` on
the Lie algebra has trace `t (tr_{B'/E} ℓ)`, `t` the trace of `Φ₁ + Φ₂`.

At a real place `σ` of `F`, `V'_σ = B_σ ⊗_ℝ ℂ` is `M₂(ℂ)`, and `G'(ℝ)` acts on the right. This
file proves the statements of the source place by place, as linear algebra on `M₂(ℂ)`.

**The split place `τ`** (`B_τ = M₂(ℝ)`; `h (x + yi) = [[x, y], [−y, x]]⁻¹`, `h_E = 1`).
* `barSplit X = adj (X̄)` is the involution of `B'_τ`; `trR X = tr_{ℂ/ℝ} tr X`.
* `hodgeMatrix z`, for `z ∈ ℂ ∖ ℝ`, is the real matrix `N_z` with `N_z (z, 1)ᵀ = −i (z, 1)ᵀ`; for
  `z = i` it is `h(i)⁻¹`. `hodgeMatrix_mul_self`: `N_z² = −1`, so right multiplication by `N_z` is
  a complex structure on `M₂(ℂ)` commuting with the left action of `B'_τ`.
* `hodgeMatrix_unique`, `mul_hodgeMatrix_eq`: `N_z` is the only real matrix with that eigenvector,
  hence `g N_z = N_{g z} g` for a real invertible `g` acting on `z` by the Möbius transformation —
  the conjugacy class of `h'` is `𝔥^±` with `g h g⁻¹ ↦ g (i)`.
* `psiSplit_mul_hodgeMatrix`: `ψ (m N_z, m' N_z) = ψ (m, m')`.
* `polarization_split`: with `γ = −h(i)`, `ψ (m, m N_z) = (2 / y) (y² (|a|² + |c|²) + |a x + b|² +
  |c x + d|²)` for `m = [[a, b], [c, d]]`, `z = x + y i`. So `ψ` is a polarisation for `z` in the
  upper half-plane and `−ψ` for `z` in the lower half-plane (`polarization_split_pos`).
* `hodgeColumn`, `mul_hodgeColumn`, `hodgeColumn_mul_hodgeMatrix`, `exists_unique_hodgeColumn`:
  `M₂(ℂ) = ℂ² (1, −z) ⊕ ℂ² (1, −z̄)` as left `M₂(ℂ)`-modules, and `N_z` acts on the two
  parts by `i` and `−i`: the Lie algebra is `ℂ² ⊕ \bar{ℂ²}`, on which `ℓ` has trace
  `tr ℓ + \bar{tr ℓ}` — the trace condition at `τ` (`τ₁ + τ₂` applied to `tr_{B'/E} ℓ`).

**A definite place `σ ≠ τ`** (`B_σ = ℍ`; `h = 1`, `h_E (z) = z⁻¹`).
* `barDef X = X̄ᵀ` is the involution of `B'_σ` (under `ℍ ⊗ ℂ ≅ M₂(ℂ)`).
* `polarization_def`: with `γ = i t`, `t > 0` real, `ψ (m, i m) = 2 t ‖m‖²`; the complex structure
  is multiplication by `i`, so `E` acts on the Lie algebra through the embedding of `Φ₁`, with trace
  `2 tr ℓ` on `M₂(ℂ) = (ℂ²)²`.
-/

noncomputable section

namespace New.Colmez.PELHodge

open Matrix Complex

/-- The matrix `h(i) = [[0, −1], [1, 0]]` at the split place. -/
def rot : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The involution of `B'_τ = M₂(ℝ) ⊗ ℂ`: the adjugate of the entrywise conjugate. -/
def barSplit (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (X.map (starRingEnd ℂ)).adjugate

/-- The involution of `B'_σ = ℍ ⊗ ℂ ≅ M₂(ℂ)` at a definite place: the conjugate transpose. -/
def barDef (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := X.conjTranspose

/-- The trace `tr_{ℂ/ℝ} tr_{M₂(ℂ)/ℂ}`. -/
def trR (X : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (X.trace).re

lemma barSplit_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    barSplit X = !![starRingEnd ℂ (X 1 1), -starRingEnd ℂ (X 0 1);
      -starRingEnd ℂ (X 1 0), starRingEnd ℂ (X 0 0)] := by
  rw [barSplit, Matrix.adjugate_fin_two]
  simp

/-- `barSplit` is an anti-involution of `M₂(ℂ)`. -/
theorem barSplit_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    barSplit (X * Y) = barSplit Y * barSplit X := by
  rw [barSplit, barSplit, barSplit, Matrix.map_mul, Matrix.adjugate_mul_distrib]

theorem barSplit_barSplit (X : Matrix (Fin 2) (Fin 2) ℂ) : barSplit (barSplit X) = X := by
  rw [barSplit_apply, barSplit_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem barDef_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) : barDef (X * Y) = barDef Y * barDef X :=
  Matrix.conjTranspose_mul X Y

theorem barDef_barDef (X : Matrix (Fin 2) (Fin 2) ℂ) : barDef (barDef X) = X :=
  Matrix.conjTranspose_conjTranspose X

/-- The trace is a trace: `trR (X Y) = trR (Y X)`. -/
theorem trR_mul_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : trR (X * Y) = trR (Y * X) := by
  rw [trR, trR, Matrix.trace_mul_comm]

theorem trR_barSplit (X : Matrix (Fin 2) (Fin 2) ℂ) : trR (barSplit X) = trR X := by
  rw [barSplit_apply, trR, trR, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp
  ring

theorem trR_barDef (X : Matrix (Fin 2) (Fin 2) ℂ) : trR (barDef X) = trR X := by
  rw [barDef, trR, trR, Matrix.trace_conjTranspose]
  simp

/-- The form `ψ(v, w) = tr_{ℂ/ℝ} tr (γ v w̄)` of (3.1.1) at the split place. -/
def psiSplit (γ v w : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := trR (γ * v * barSplit w)

/-- The form of (3.1.1) at a definite place. -/
def psiDef (γ v w : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := trR (γ * v * barDef w)

/-! ### The split place: the complex structures `h'_z` -/

/-- The real matrix `N_z` of the complex structure attached to `z ∈ ℂ ∖ ℝ`: for `z = i` it is
`h(i)⁻¹ = [[0, 1], [−1, 0]]`. -/
def hodgeMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(z.re / z.im : ℝ), ((z.re ^ 2 + z.im ^ 2) / z.im : ℝ); -(1 / z.im : ℝ), (z.re / z.im : ℝ)]

lemma hodgeMatrix_I : hodgeMatrix Complex.I = !![0, 1; -1, 0] := by
  simp [hodgeMatrix]

/-- `N_z² = −1`: right multiplication by `N_z` is a complex structure. -/
theorem hodgeMatrix_mul_self {z : ℂ} (hz : z.im ≠ 0) : hodgeMatrix z * hodgeMatrix z = -1 := by
  have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [hodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring

/-- `N_z (z, 1)ᵀ = −i (z, 1)ᵀ`. -/
theorem hodgeMatrix_mulVec {z : ℂ} (hz : z.im ≠ 0) :
    hodgeMatrix z *ᵥ ![z, 1] = (-Complex.I) • ![z, 1] := by
  ext i
  fin_cases i
  · refine Complex.ext ?_ ?_ <;>
      · simp [hodgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_pow]
        first | (field_simp; ring) | field_simp
  · refine Complex.ext ?_ ?_ <;>
      · simp [hodgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_pow]
        first | (field_simp; ring) | field_simp

/-- `N_z` is real: it is fixed by the entrywise conjugation. -/
lemma hodgeMatrix_map_conj (z : ℂ) : (hodgeMatrix z).map (starRingEnd ℂ) = hodgeMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeMatrix, Complex.conj_ofReal]

/-- The involution of the split place sends `N_z` to `−N_z` (as `det N_z = 1`, `N_z⁻¹ = −N_z`). -/
theorem barSplit_hodgeMatrix (z : ℂ) : barSplit (hodgeMatrix z) = -hodgeMatrix z := by
  rw [barSplit_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeMatrix, Complex.conj_ofReal]

/-- **`N_z` is determined by its eigenvector.** A matrix `N` with real entries (fixed by the
entrywise conjugation) and `N (z, 1)ᵀ = −i (z, 1)ᵀ`, `z ∉ ℝ`, is `N_z`. -/
theorem hodgeMatrix_unique {z : ℂ} (hz : z.im ≠ 0) {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : N.map (starRingEnd ℂ) = N) (hNz : N *ᵥ ![z, 1] = (-Complex.I) • ![z, 1]) :
    N = hodgeMatrix z := by
  have hd : z - starRingEnd ℂ z ≠ 0 := by
    intro h
    have h1 : (z - starRingEnd ℂ z).im = 0 := by rw [h]; simp
    simp at h1
    exact hz (by linarith)
  -- two matrices with the same real structure and the same action on `(z, 1)` agree
  have aux : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.map (starRingEnd ℂ) = M → M *ᵥ ![z, 1] = 0 →
      M = 0 := by
    intro M hM hMz
    have e (i : Fin 2) : M i 0 * z + M i 1 = 0 := by
      have := congrFun hMz i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have r (i j : Fin 2) : starRingEnd ℂ (M i j) = M i j := by
      have := congrFun (congrFun hM i) j
      simpa using this
    have e' (i : Fin 2) : M i 0 * starRingEnd ℂ z + M i 1 = 0 := by
      have := congrArg (starRingEnd ℂ) (e i)
      simpa [r] using this
    have h0 (i : Fin 2) : M i 0 = 0 := by
      have : M i 0 * (z - starRingEnd ℂ z) = 0 := by linear_combination e i - e' i
      exact (mul_eq_zero.mp this).resolve_right hd
    ext i j
    fin_cases j
    · exact h0 i
    · have := e i
      rw [h0 i, zero_mul, zero_add] at this
      exact this
  have h := aux (N - hodgeMatrix z)
    (by
      ext i j
      have a := congrFun (congrFun hN i) j
      have b := congrFun (congrFun (hodgeMatrix_map_conj z) i) j
      simp only [Matrix.map_apply] at a b
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, a, b])
    (by rw [Matrix.sub_mulVec, hNz, hodgeMatrix_mulVec hz, sub_self])
  exact sub_eq_zero.mp h

/-- **The conjugacy class of `h'` is `𝔥^±`.** For a real matrix `g` and `z ∉ ℝ` with
`g (z, 1)ᵀ = λ (w, 1)ᵀ`, `λ ≠ 0`, `w ∉ ℝ` (so `w = g z` under the Möbius action):
`g N_z = N_w g`. -/
theorem mul_hodgeMatrix_eq {z w c : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hc : c ≠ 0)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.map (starRingEnd ℂ) = g) (hdet : g.det ≠ 0)
    (hgz : g *ᵥ ![z, 1] = c • ![w, 1]) :
    g * hodgeMatrix z = hodgeMatrix w * g := by
  have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hdet
  -- `g N_z g⁻¹` is real and has the eigenvector `(w, 1)`
  have h1 : (g * hodgeMatrix z * g⁻¹).map (starRingEnd ℂ) = g * hodgeMatrix z * g⁻¹ := by
    rw [Matrix.map_mul, Matrix.map_mul, hg, hodgeMatrix_map_conj]
    congr 1
    have r (a b : Fin 2) : starRingEnd ℂ (g a b) = g a b := by
      have := congrFun (congrFun hg a) b
      simpa using this
    rw [Matrix.inv_def]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    congr 1
    · rw [Ring.inverse_eq_inv', map_inv₀]
      congr 1
      rw [Matrix.det_fin_two]
      simp [r]
    · rw [Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [r]
  have hinv : g⁻¹ *ᵥ ![w, 1] = c⁻¹ • ![z, 1] := by
    have h2 : g⁻¹ *ᵥ (g *ᵥ ![z, 1]) = ![z, 1] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hunit, Matrix.one_mulVec]
    rw [hgz, Matrix.mulVec_smul] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h3 : (g * hodgeMatrix z * g⁻¹) *ᵥ ![w, 1] = (-Complex.I) • ![w, 1] := by
    rw [← Matrix.mulVec_mulVec, hinv, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      hodgeMatrix_mulVec hz, Matrix.mulVec_smul, hgz, smul_smul, smul_smul]
    congr 1
    field_simp
  have h4 := hodgeMatrix_unique hw h1 h3
  rw [← h4, Matrix.mul_assoc, Matrix.nonsing_inv_mul g hunit, Matrix.mul_one]

/-- The form `ψ` is invariant under the complex structure: `ψ (m N_z, m' N_z) = ψ (m, m')`. -/
theorem psiSplit_mul_hodgeMatrix {z : ℂ} (hz : z.im ≠ 0) (γ m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    psiSplit γ (m * hodgeMatrix z) (m' * hodgeMatrix z) = psiSplit γ m m' := by
  rw [psiSplit, psiSplit, barSplit_mul, barSplit_hodgeMatrix]
  have h : γ * (m * hodgeMatrix z) * (-hodgeMatrix z * barSplit m') = γ * m * barSplit m' := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (γ * m), hodgeMatrix_mul_self hz]
    simp
  rw [h]

/-- Left multiplication commutes with the complex structure: `(ℓ m) N_z = ℓ (m N_z)`. -/
theorem mul_mul_hodgeMatrix (ℓ m : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    ℓ * m * hodgeMatrix z = ℓ * (m * hodgeMatrix z) := Matrix.mul_assoc ℓ m _

/-- **The polarisation at the split place.** With `γ = −h(i)`, for `m = [[a, b], [c, d]]` and
`z = x + y i`: `ψ (m, m N_z) = (2 / y) (y² (|a|² + |c|²) + |a x + b|² + |c x + d|²)`. -/
theorem polarization_split {z : ℂ} (hz : z.im ≠ 0) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    psiSplit (-rot) m (m * hodgeMatrix z) =
      2 / z.im * (z.im ^ 2 * (Complex.normSq (m 0 0) + Complex.normSq (m 1 0)) +
        Complex.normSq (m 0 0 * z.re + m 0 1) + Complex.normSq (m 1 0 * z.re + m 1 1)) := by
  rw [psiSplit, barSplit_apply, trR, Matrix.trace_fin_two]
  simp only [rot, hodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, Complex.neg_im, map_add, map_mul, map_neg, Complex.conj_ofReal,
    Complex.zero_re, Complex.one_re, Complex.zero_im, Complex.one_im]
  field_simp
  ring

/-- `ψ` is a polarisation of `h'_z` for `z` in the upper half-plane (and `−ψ` for `z` in the lower
half-plane): `ψ (m, m N_z)` has the sign of `Im z` for `m ≠ 0`. -/
theorem polarization_split_pos {z : ℂ} (hz : 0 < z.im) {m : Matrix (Fin 2) (Fin 2) ℂ}
    (hm : m ≠ 0) : 0 < psiSplit (-rot) m (m * hodgeMatrix z) := by
  rw [polarization_split hz.ne']
  refine mul_pos (div_pos two_pos hz) ?_
  by_contra hle
  have hz2 : 0 < z.im ^ 2 := by positivity
  have h0 : z.im ^ 2 * (Complex.normSq (m 0 0) + Complex.normSq (m 1 0)) +
      Complex.normSq (m 0 0 * z.re + m 0 1) + Complex.normSq (m 1 0 * z.re + m 1 1) = 0 :=
    le_antisymm (not_lt.mp hle) (add_nonneg (add_nonneg (mul_nonneg hz2.le
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
  have h1 : Complex.normSq (m 0 0) = 0 := by
    nlinarith [Complex.normSq_nonneg (m 0 0), Complex.normSq_nonneg (m 1 0),
      Complex.normSq_nonneg (m 0 0 * z.re + m 0 1), Complex.normSq_nonneg (m 1 0 * z.re + m 1 1)]
  have h2 : Complex.normSq (m 1 0) = 0 := by
    nlinarith [Complex.normSq_nonneg (m 0 0), Complex.normSq_nonneg (m 1 0),
      Complex.normSq_nonneg (m 0 0 * z.re + m 0 1), Complex.normSq_nonneg (m 1 0 * z.re + m 1 1)]
  have h3 : Complex.normSq (m 0 0 * z.re + m 0 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (m 0 0), Complex.normSq_nonneg (m 1 0),
      Complex.normSq_nonneg (m 0 0 * z.re + m 0 1), Complex.normSq_nonneg (m 1 0 * z.re + m 1 1)]
  have h4 : Complex.normSq (m 1 0 * z.re + m 1 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (m 0 0), Complex.normSq_nonneg (m 1 0),
      Complex.normSq_nonneg (m 0 0 * z.re + m 0 1), Complex.normSq_nonneg (m 1 0 * z.re + m 1 1)]
  rw [Complex.normSq_eq_zero] at h1 h2 h3 h4
  rw [h1, zero_mul, zero_add] at h3
  rw [h2, zero_mul, zero_add] at h4
  apply hm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

/-! ### The split place: the Hodge decomposition and the trace condition -/

/-- The matrix `v wᵀ` with `w = (1, −z)`: the part of `M₂(ℂ)` attached to the row `(1, −z)`. -/
def hodgeColumn (z : ℂ) (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ v i * ![1, -z] j

/-- The decomposition is one of left `M₂(ℂ)`-modules: `ℓ (v wᵀ) = (ℓ v) wᵀ`. -/
theorem mul_hodgeColumn (ℓ : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (v : Fin 2 → ℂ) :
    ℓ * hodgeColumn z v = hodgeColumn z (ℓ *ᵥ v) := by
  ext i j
  simp only [hodgeColumn, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- On the part of the row `(1, −z)` the complex structure `N_z` is multiplication by `i`, and on
the part of the row `(1, −z̄)` it is multiplication by `−i`. -/
theorem hodgeColumn_mul_hodgeMatrix {z : ℂ} (hz : z.im ≠ 0) (v : Fin 2 → ℂ) :
    hodgeColumn z v * hodgeMatrix z = hodgeColumn z (Complex.I • v) ∧
      hodgeColumn (starRingEnd ℂ z) v * hodgeMatrix z =
        hodgeColumn (starRingEnd ℂ z) ((-Complex.I) • v) := by
  have key (w : ℂ) (c : ℂ) (hw : -(z.re / z.im : ℝ) + w * (1 / z.im : ℝ) = c)
      (hw' : ((z.re ^ 2 + z.im ^ 2) / z.im : ℝ) - w * (z.re / z.im : ℝ) = -(c * w)) :
      hodgeColumn w v * hodgeMatrix z = hodgeColumn w (c • v) := by
    ext i j
    fin_cases j
    · simp only [hodgeColumn, hodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue]
      linear_combination v i * hw
    · simp only [hodgeColumn, hodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        Fin.mk_one, Fin.isValue]
      linear_combination v i * hw'
  constructor
  · refine key _ _ ?_ ?_ <;> refine Complex.ext ?_ ?_ <;>
      · simp [-Complex.ofReal_pow]
        first | (field_simp; ring) | field_simp
  · refine key _ _ ?_ ?_ <;> refine Complex.ext ?_ ?_ <;>
      · simp [-Complex.ofReal_pow]
        first | (field_simp; ring) | field_simp

/-- **The Hodge decomposition at the split place.** Every `m ∈ M₂(ℂ)` is uniquely
`v₁ (1, −z) + v₂ (1, −z̄)` with `v₁, v₂ ∈ ℂ²`. With `mul_hodgeColumn` and
`hodgeColumn_mul_hodgeMatrix`: as a module over `M₂(ℂ)` with the complex structure `N_z`,
`M₂(ℂ)` is `ℂ² ⊕ \bar{ℂ²}`, so `ℓ` acts on the Lie algebra with trace `tr ℓ + \bar{tr ℓ}`. -/
theorem exists_unique_hodgeColumn {z : ℂ} (hz : z.im ≠ 0) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃! v : (Fin 2 → ℂ) × (Fin 2 → ℂ),
      m = hodgeColumn z v.1 + hodgeColumn (starRingEnd ℂ z) v.2 := by
  have hd : z - starRingEnd ℂ z ≠ 0 := by
    intro h
    have h1 : (z - starRingEnd ℂ z).im = 0 := by rw [h]; simp
    simp at h1
    exact hz (by linarith)
  refine ⟨(fun i ↦ -(m i 0 * starRingEnd ℂ z + m i 1) / (z - starRingEnd ℂ z),
    fun i ↦ (m i 0 * z + m i 1) / (z - starRingEnd ℂ z)), ?_, ?_⟩
  · ext i j
    fin_cases j <;>
      · simp [hodgeColumn]
        field_simp
        ring
  · rintro ⟨v₁, v₂⟩ hv
    have h0 (i : Fin 2) : m i 0 = v₁ i + v₂ i := by
      have := congrFun (congrFun hv i) 0
      simpa [hodgeColumn] using this
    have h1 (i : Fin 2) : m i 1 = -(v₁ i * z) - v₂ i * starRingEnd ℂ z := by
      have := congrFun (congrFun hv i) 1
      simpa [hodgeColumn, sub_eq_add_neg] using this
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only
      rw [h0, h1, eq_div_iff hd]
      ring
    · simp only
      rw [h0, h1, eq_div_iff hd]
      ring

/-! ### A definite place -/

/-- **The polarisation at a definite place.** With `γ = i t` (`t` real) and the complex structure
`h'(i)⁻¹ = i`: `ψ (m, i m) = 2 t ‖m‖²`. -/
theorem polarization_def (t : ℝ) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    psiDef ((Complex.I * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) m (Complex.I • m) =
      2 * t * ∑ i, ∑ j, Complex.normSq (m i j) := by
  rw [psiDef, barDef, trR, Matrix.trace_fin_two]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    smul_eq_mul, Complex.star_def, Complex.conj_I]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.mul_im, Complex.neg_im]
  ring

/-- `γ = i t` is skew for the involution of a definite place: `γ̄ = −γ`. -/
theorem barDef_I_smul (t : ℝ) :
    barDef ((Complex.I * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      -((Complex.I * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [barDef, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- `γ = −h(i)` is skew for the involution of the split place: `γ̄ = −γ`. -/
theorem barSplit_neg_rot : barSplit (-rot) = -(-rot) := by
  rw [barSplit_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

end New.Colmez.PELHodge

end
