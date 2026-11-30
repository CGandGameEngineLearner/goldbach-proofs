import Lib.CM.Colmez.PELRealModels

/-!
# The polarisation of the quaternionic PEL datum: which `γ'` works (Yuan–Zhang §3.1)

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1:
"One can choose a `γ` such that `ψ'` induces a polarization of the Hodge structure `(V', h')`:
`ψ'(x, x h'(i)⁻¹) ≥ 0` for all `x ∈ V'_ℝ`."

This file determines, at each real place and in the model over `E` of `PELRealModels.lean`, for
which `γ' = α (i_B ⊗ 1) + β (1 ⊗ i_E)` (`α, β` real; in the model over `E` this is
`gammaE s a b = i s · diag (a, b)` with `a = β + α`, `b = β − α`) the form is a polarisation.

* `polarization_E`: `ψ (X, X · diag (−i, i)) = 2 s (−a (|x₀₀|² + |x₀₁|²/c) + b (c |x₁₀|² + |x₁₁|²))`
  — the complex structure of the CM point `z₀` at the split place (`c > 0`): a polarisation iff
  `a < 0 < b` (`polarization_E_split_pos`).
* `polarization_E_scalar`: `ψ (X, i X) = 2 s (a (|x₀₀|² − |x₀₁|²/c) + b (|x₁₁|² − c |x₁₀|²))` — the
  complex structure of a definite place (`c < 0`): a polarisation iff `a > 0` and `b > 0`
  (`polarization_E_def_pos`).

So a global `γ'` must have `β + α` negative at `τ` and positive at the other real places, and
`β − α` positive everywhere: with `c` the second parameter of `B` (positive at `τ` only),
`β + α = −c`, `β − α = 1` is a choice.

* `psiSplit_mul_right`: `ψ (m g, m' g) = det g · ψ (m, m')` for a real matrix `g`.
* `polarization_split_pos_of_base`: at the split place, if `ψ_γ` is a polarisation for the complex
  structure of one point `i s` of the upper half-plane then it is one for every `z` in the upper
  half-plane (the source's "for all" over the conjugacy class of `h'`).
* `psiSplit_conj_splitChange`: the form of the real model is the form of the model over `E`.
* `polarization_split_pos_of_gammaE`: the conclusion at the split place, for all `z`.
-/

noncomputable section

namespace New.Colmez.PELHodge

open Matrix Complex

/-- The form `ψ(v, w) = tr_{ℂ/ℝ} tr (γ v w̄)` in the model over `E`. -/
def psiE (c : ℝ) (γ X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := trR (γ * X * barE c Y)

/-- `γ' = α (i_B ⊗ 1) + β (1 ⊗ i_E)` in the model over `E`: `i s · diag (a, b)` with `a = β + α`,
`b = β − α`. -/
def gammaE (s a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I * s * a, Complex.I * s * b]

/-- `γ'` is skew for the involution: `γ̄' = −γ'`. -/
theorem barE_gammaE (c s a b : ℝ) : barE c (gammaE s a b) = -gammaE s a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [barE, gammaE, Complex.conj_ofReal]

/-- **The form on the complex structure of the CM point**, in the model over `E`. -/
theorem polarization_E (c s a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    psiE c (gammaE s a b) X (X * Matrix.diagonal ![-Complex.I, Complex.I]) =
      2 * s * (-a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / c) +
        b * (c * Complex.normSq (X 1 0) + Complex.normSq (X 1 1))) := by
  rw [psiE, trR, Matrix.trace_fin_two]
  simp only [gammaE, barE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp [Complex.normSq_apply]
  ring

/-- **The form on the scalar complex structure**, in the model over `E`. -/
theorem polarization_E_scalar (c s a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    psiE c (gammaE s a b) X (Complex.I • X) =
      2 * s * (a * (Complex.normSq (X 0 0) - Complex.normSq (X 0 1) / c) +
        b * (Complex.normSq (X 1 1) - c * Complex.normSq (X 1 0))) := by
  rw [psiE, trR, Matrix.trace_fin_two]
  simp only [gammaE, barE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul]
  simp [Complex.normSq_apply]
  ring

private lemma exists_normSq_pos {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < Complex.normSq (X 0 0) ∨ 0 < Complex.normSq (X 0 1) ∨ 0 < Complex.normSq (X 1 0) ∨
      0 < Complex.normSq (X 1 1) := by
  by_contra h
  simp only [not_or, Complex.normSq_pos, not_not] at h
  apply hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- At the split place (`c > 0`), `γ'` with `a < 0 < b` polarises the complex structure of the CM
point. -/
theorem polarization_E_split_pos {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (ha : a < 0) (hb : 0 < b)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < psiE c (gammaE s a b) X (X * Matrix.diagonal ![-Complex.I, Complex.I]) := by
  rw [polarization_E]
  have h00 := Complex.normSq_nonneg (X 0 0)
  have h01 := Complex.normSq_nonneg (X 0 1)
  have h10 := Complex.normSq_nonneg (X 1 0)
  have h11 := Complex.normSq_nonneg (X 1 1)
  have ha' : 0 < -a := by linarith
  refine mul_pos (by positivity) ?_
  rcases exists_normSq_pos hX with h | h | h | h
  · have : 0 < -a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / c) :=
      mul_pos ha' (add_pos_of_pos_of_nonneg h (by positivity))
    have : 0 ≤ b * (c * Complex.normSq (X 1 0) + Complex.normSq (X 1 1)) := by positivity
    linarith
  · have : 0 < -a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / c) :=
      mul_pos ha' (add_pos_of_nonneg_of_pos h00 (by positivity))
    have : 0 ≤ b * (c * Complex.normSq (X 1 0) + Complex.normSq (X 1 1)) := by positivity
    linarith
  · have : 0 ≤ -a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / c) := by positivity
    have : 0 < b * (c * Complex.normSq (X 1 0) + Complex.normSq (X 1 1)) :=
      mul_pos hb (add_pos_of_pos_of_nonneg (by positivity) h11)
    linarith
  · have : 0 ≤ -a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / c) := by positivity
    have : 0 < b * (c * Complex.normSq (X 1 0) + Complex.normSq (X 1 1)) :=
      mul_pos hb (add_pos_of_nonneg_of_pos (by positivity) h)
    linarith

/-- At a definite place (`c < 0`), `γ'` with `a > 0`, `b > 0` polarises the scalar complex
structure. -/
theorem polarization_E_def_pos {c s a b : ℝ} (hc : c < 0) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < psiE c (gammaE s a b) X (Complex.I • X) := by
  rw [polarization_E_scalar]
  have h00 := Complex.normSq_nonneg (X 0 0)
  have h01 := Complex.normSq_nonneg (X 0 1)
  have h10 := Complex.normSq_nonneg (X 1 0)
  have h11 := Complex.normSq_nonneg (X 1 1)
  have hc' : 0 < -c := by linarith
  have e1 : Complex.normSq (X 0 0) - Complex.normSq (X 0 1) / c =
      Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / (-c) := by
    rw [div_neg]; ring
  have e2 : Complex.normSq (X 1 1) - c * Complex.normSq (X 1 0) =
      Complex.normSq (X 1 1) + (-c) * Complex.normSq (X 1 0) := by ring
  rw [e1, e2]
  refine mul_pos (by positivity) ?_
  rcases exists_normSq_pos hX with h | h | h | h
  · have : 0 < a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / (-c)) :=
      mul_pos ha (add_pos_of_pos_of_nonneg h (by positivity))
    have : 0 ≤ b * (Complex.normSq (X 1 1) + (-c) * Complex.normSq (X 1 0)) := by positivity
    linarith
  · have : 0 < a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / (-c)) :=
      mul_pos ha (add_pos_of_nonneg_of_pos h00 (by positivity))
    have : 0 ≤ b * (Complex.normSq (X 1 1) + (-c) * Complex.normSq (X 1 0)) := by positivity
    linarith
  · have : 0 ≤ a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / (-c)) := by positivity
    have : 0 < b * (Complex.normSq (X 1 1) + (-c) * Complex.normSq (X 1 0)) :=
      mul_pos hb (add_pos_of_nonneg_of_pos h11 (by positivity))
    linarith
  · have : 0 ≤ a * (Complex.normSq (X 0 0) + Complex.normSq (X 0 1) / (-c)) := by positivity
    have : 0 < b * (Complex.normSq (X 1 1) + (-c) * Complex.normSq (X 1 0)) :=
      mul_pos hb (add_pos_of_pos_of_nonneg h (by positivity))
    linarith

/-! ### The split place: from the CM point to every point of the upper half-plane -/

/-- `ψ (m g, m' g) = det g · ψ (m, m')` for a real matrix `g`: the group `G'(ℝ)` acts on `ψ'` by
similitudes. -/
theorem psiSplit_mul_right {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.map (starRingEnd ℂ) = g)
    {d : ℝ} (hd : g.det = d) (γ m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    psiSplit γ (m * g) (m' * g) = d * psiSplit γ m m' := by
  have hbar : barSplit g = g.adjugate := by rw [barSplit, hg]
  have h : γ * (m * g) * barSplit (m' * g) = (d : ℂ) • (γ * m * barSplit m') := by
    rw [barSplit_mul, hbar]
    calc γ * (m * g) * (g.adjugate * barSplit m')
        = γ * m * (g * g.adjugate) * barSplit m' := by simp only [Matrix.mul_assoc]
      _ = (d : ℂ) • (γ * m * barSplit m') := by
        rw [Matrix.mul_adjugate, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [psiSplit, psiSplit, h, trR, trR, Matrix.trace_smul]
  simp
  ring

/-- **A polarisation at one point is a polarisation on the whole upper half-plane.** -/
theorem polarization_split_pos_of_base {γ : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (hs : 0 < s)
    (h0 : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, m ≠ 0 →
      0 < psiSplit γ m (m * hodgeMatrix (Complex.I * s)))
    {z : ℂ} (hz : 0 < z.im) {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : m ≠ 0) :
    0 < psiSplit γ m (m * hodgeMatrix z) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let g : Matrix (Fin 2) (Fin 2) ℂ := !![((z.im / s : ℝ) : ℂ), ((z.re : ℝ) : ℂ); 0, 1]
  have hg : g.map (starRingEnd ℂ) = g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, Complex.conj_ofReal]
  have hdet : g.det = ((z.im / s : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp [g]
  have hd_pos : 0 < z.im / s := div_pos hz hs
  have hims : (Complex.I * (s : ℂ)).im ≠ 0 := by simp [hs.ne']
  have hgz : g *ᵥ ![Complex.I * s, 1] = (1 : ℂ) • ![z, 1] := by
    ext i
    fin_cases i
    · simp only [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Pi.smul_apply, smul_eq_mul, one_mul, mul_one]
      push_cast
      have h : ((z.im : ℂ) / s) * (Complex.I * s) = z.im * Complex.I := by field_simp
      rw [h, add_comm]
      exact Complex.re_add_im z
    · simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcomm : g * hodgeMatrix (Complex.I * s) = hodgeMatrix z * g :=
    mul_hodgeMatrix_eq hims hz.ne' one_ne_zero hg
      (by rw [hdet]; exact_mod_cast hd_pos.ne') hgz
  have hmg : m * g ≠ 0 := by
    intro h
    apply hm
    have hunit : IsUnit g.det := by
      rw [hdet]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd_pos.ne')
    have := congrArg (· * g⁻¹) h
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hunit] using this
  have h1 := h0 (m * g) hmg
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, psiSplit_mul_right hg hdet] at h1
  exact (mul_pos_iff_of_pos_left hd_pos).1 h1

/-! ### The split place: the real model and the model over `E` carry the same form -/

lemma splitChange_det (s p : ℝ) : (splitChange s p).det = -(2 * Complex.I * s * p) := by
  rw [Matrix.det_fin_two]
  simp [splitChange]
  ring

lemma isUnit_splitChange_det {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0) :
    IsUnit (splitChange s p).det := by
  rw [splitChange_det]
  exact isUnit_iff_ne_zero.mpr (by simp [hs, hp])

/-- **The form of the real model is the form of the model over `E`**:
`ψ_split (C γ C⁻¹; C X C⁻¹, C Y C⁻¹) = ψ_E (γ; X, Y)`. -/
theorem psiSplit_conj_splitChange {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0)
    (γ X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    psiSplit (splitChange s p * γ * (splitChange s p)⁻¹)
        (splitChange s p * X * (splitChange s p)⁻¹)
        (splitChange s p * Y * (splitChange s p)⁻¹) = psiE (p ^ 2) γ X Y := by
  have hu := isUnit_splitChange_det hs hp
  have hinv : (splitChange s p)⁻¹ * splitChange s p = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv' : splitChange s p * (splitChange s p)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h : splitChange s p * Y * (splitChange s p)⁻¹ * splitChange s p = splitChange s p * Y := by
    rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hb := barSplit_mul_splitChange hs hp h
  have hbar : barSplit (splitChange s p * Y * (splitChange s p)⁻¹) =
      splitChange s p * barE (p ^ 2) Y * (splitChange s p)⁻¹ := by
    calc barSplit (splitChange s p * Y * (splitChange s p)⁻¹)
        = barSplit (splitChange s p * Y * (splitChange s p)⁻¹) *
            (splitChange s p * (splitChange s p)⁻¹) := by rw [hinv', Matrix.mul_one]
      _ = barSplit (splitChange s p * Y * (splitChange s p)⁻¹) * splitChange s p *
            (splitChange s p)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hb]
  have hprod : splitChange s p * γ * (splitChange s p)⁻¹ *
      (splitChange s p * X * (splitChange s p)⁻¹) *
      (splitChange s p * barE (p ^ 2) Y * (splitChange s p)⁻¹) =
      splitChange s p * ((γ * X * barE (p ^ 2) Y) * (splitChange s p)⁻¹) := by
    calc _ = splitChange s p * γ * ((splitChange s p)⁻¹ * splitChange s p) * X *
          ((splitChange s p)⁻¹ * splitChange s p) * barE (p ^ 2) Y * (splitChange s p)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [psiSplit, psiE, hbar, hprod, trR_mul_comm, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- **The polarisation at the split place, for every point of the upper half-plane.** In the real
model, `γ' = C · i s · diag (a, b) · C⁻¹` with `a < 0 < b` gives `ψ' (m, m N_z) > 0` for all
`m ≠ 0` and all `z` in the upper half-plane. -/
theorem polarization_split_pos_of_gammaE {s p a b : ℝ} (hs : 0 < s) (hp : p ≠ 0) (ha : a < 0)
    (hb : 0 < b) {z : ℂ} (hz : 0 < z.im) {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : m ≠ 0) :
    0 < psiSplit (splitChange s p * gammaE s a b * (splitChange s p)⁻¹) m
      (m * hodgeMatrix z) := by
  have hu := isUnit_splitChange_det hs.ne' hp
  have hinv : (splitChange s p)⁻¹ * splitChange s p = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv' : splitChange s p * (splitChange s p)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  refine polarization_split_pos_of_base hs (fun m hm ↦ ?_) hz hm
  let X : Matrix (Fin 2) (Fin 2) ℂ := (splitChange s p)⁻¹ * m * splitChange s p
  have hmX : m = splitChange s p * X * (splitChange s p)⁻¹ := by
    calc m = splitChange s p * (splitChange s p)⁻¹ * m *
          (splitChange s p * (splitChange s p)⁻¹) := by
          rw [hinv', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [X, Matrix.mul_assoc]
  have hX : X ≠ 0 := by
    intro h0
    apply hm
    rw [hmX, h0, Matrix.mul_zero, Matrix.zero_mul]
  have hN : m * hodgeMatrix (Complex.I * s) =
      splitChange s p * (X * Matrix.diagonal ![-Complex.I, Complex.I]) *
        (splitChange s p)⁻¹ := by
    have h1 : hodgeMatrix (Complex.I * s) =
        splitChange s p * Matrix.diagonal ![-Complex.I, Complex.I] * (splitChange s p)⁻¹ := by
      rw [← hodgeMatrix_mul_splitChange hs.ne' p, Matrix.mul_assoc, hinv', Matrix.mul_one]
    calc m * hodgeMatrix (Complex.I * s)
        = splitChange s p * X * ((splitChange s p)⁻¹ * splitChange s p) *
            Matrix.diagonal ![-Complex.I, Complex.I] * (splitChange s p)⁻¹ := by
          rw [h1, hmX]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hN]
  have hpsi : psiSplit (splitChange s p * gammaE s a b * (splitChange s p)⁻¹) m
      (splitChange s p * (X * Matrix.diagonal ![-Complex.I, Complex.I]) * (splitChange s p)⁻¹) =
      psiE (p ^ 2) (gammaE s a b) X (X * Matrix.diagonal ![-Complex.I, Complex.I]) := by
    rw [← psiSplit_conj_splitChange hs.ne' hp, ← hmX]
  rw [hpsi]
  exact polarization_E_split_pos (by positivity) hs ha hb hX

end New.Colmez.PELHodge

end
