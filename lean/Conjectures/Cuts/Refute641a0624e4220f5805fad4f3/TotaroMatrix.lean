import Mathlib

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

open scoped BigOperators Classical Matrix
open Matrix

variable {n : Type 0} [Fintype n] [DecidableEq n]

/-- Spectral exponential `U * diag(exp(t * λ_i)) * Uᴴ` for a real symmetric matrix `Y`. -/
def symExp {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (t : ℝ) : Matrix n n ℝ :=
  (hY.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => Real.exp (t * hY.eigenvalues i)) *
    (hY.eigenvectorUnitary : Matrix n n ℝ)ᴴ

/-- Spectral square root `U * diag(sqrt(λ_i)) * Uᴴ` for a real positive definite matrix `H`. -/
def posDefSqrt {H : Matrix n n ℝ} (hH : H.PosDef) : Matrix n n ℝ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hH.isHermitian.eigenvalues i)) *
    (hH.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ

/-- Spectral inverse square root `U * diag(1 / sqrt(λ_i)) * Uᴴ`. -/
def posDefInvSqrt {H : Matrix n n ℝ} (hH : H.PosDef) : Matrix n n ℝ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹) *
    (hH.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᴴ

lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᴴ * (U : Matrix n n ℝ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

lemma unitary_mul_transpose (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using unitary_mul_conjTranspose U

lemma unitary_transpose_mul (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using unitary_conjTranspose_mul U

lemma conj_diag_mul (U : Matrix.unitaryGroup n ℝ) (d1 d2 : n → ℝ) :
    ((U : Matrix n n ℝ) * diagonal d1 * (U : Matrix n n ℝ)ᴴ) *
      ((U : Matrix n n ℝ) * diagonal d2 * (U : Matrix n n ℝ)ᴴ) =
      (U : Matrix n n ℝ) * diagonal (fun i => d1 i * d2 i) * (U : Matrix n n ℝ)ᴴ := by
  have hu : (U : Matrix n n ℝ)ᴴ * (U : Matrix n n ℝ) = 1 := unitary_conjTranspose_mul U
  calc ((U : Matrix n n ℝ) * diagonal d1 * (U : Matrix n n ℝ)ᴴ) *
        ((U : Matrix n n ℝ) * diagonal d2 * (U : Matrix n n ℝ)ᴴ)
      = (U : Matrix n n ℝ) * diagonal d1 * ((U : Matrix n n ℝ)ᴴ * (U : Matrix n n ℝ)) *
          diagonal d2 * (U : Matrix n n ℝ)ᴴ := by simp [Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * (diagonal d1 * diagonal d2) * (U : Matrix n n ℝ)ᴴ := by
        rw [hu, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = _ := by rw [diagonal_mul_diagonal]

lemma conj_diag_apply (U : Matrix n n ℝ) (d : n → ℝ) (i j : n) :
    (U * diagonal d * Uᴴ) i j = ∑ k : n, U i k * d k * U j k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma spectral_eq_conj_diag {Y : Matrix n n ℝ} (hY : Y.IsHermitian) :
    Y = (hY.eigenvectorUnitary : Matrix n n ℝ) * diagonal hY.eigenvalues *
      (hY.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hY.spectral_theorem

lemma symExp_zero {Y : Matrix n n ℝ} (hY : Y.IsHermitian) :
    symExp hY 0 = 1 := by
  unfold symExp
  simp only [zero_mul, Real.exp_zero, diagonal_one, Matrix.mul_one]
  exact unitary_mul_conjTranspose _

lemma symExp_add {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (s t : ℝ) :
    symExp hY (s + t) = symExp hY s * symExp hY t := by
  unfold symExp
  rw [conj_diag_mul]
  congr 3; funext i; rw [add_mul, Real.exp_add]

lemma symExp_isHermitian {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (t : ℝ) :
    (symExp hY t).IsHermitian := by
  unfold symExp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  simp [Matrix.mul_assoc]

lemma symExp_posDef {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (t : ℝ) :
    (symExp hY t).PosDef := by
  have hD : (diagonal (fun i => Real.exp (t * hY.eigenvalues i))).PosDef :=
    Matrix.PosDef.diagonal fun i => Real.exp_pos _
  have hU_inj : Function.Injective (fun v : n → ℝ => Matrix.vecMul v (hY.eigenvectorUnitary : Matrix n n ℝ)) := by
    intro v w hvw
    have := congrArg (fun u => Matrix.vecMul u (hY.eigenvectorUnitary : Matrix n n ℝ)ᴴ) hvw
    simpa [Matrix.vecMul_vecMul, unitary_mul_transpose] using this
  exact hD.mul_mul_conjTranspose_same hU_inj

lemma symExp_det {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (t : ℝ) :
    (symExp hY t).det = Real.exp (t * Y.trace) := by
  unfold symExp
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      unitary_mul_conjTranspose, Matrix.det_one, one_mul, Matrix.det_diagonal,
      ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  simpa using hY.trace_eq_sum_eigenvalues.symm

lemma symExp_inv {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (t : ℝ) :
    (symExp hY t)⁻¹ = symExp hY (-t) := by
  apply Matrix.inv_eq_right_inv
  rw [← symExp_add, add_neg_cancel, symExp_zero]

lemma hasDerivAt_symExp_entry {Y : Matrix n n ℝ} (hY : Y.IsHermitian) (i j : n) (t : ℝ) :
    HasDerivAt (fun s => symExp hY s i j) ((Y * symExp hY t) i j) t := by
  let U : Matrix n n ℝ := hY.eigenvectorUnitary
  have hfun : (fun s => symExp hY s i j) =
      fun s => ∑ k : n, U i k * Real.exp (s * hY.eigenvalues k) * U j k := by
    funext s
    exact conj_diag_apply U (fun k => Real.exp (s * hY.eigenvalues k)) i j
  rw [hfun]
  have hd : HasDerivAt (fun s => ∑ k : n, U i k * Real.exp (s * hY.eigenvalues k) * U j k)
      (∑ k : n, U i k * (Real.exp (t * hY.eigenvalues k) * hY.eigenvalues k) * U j k) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun s => s * hY.eigenvalues k) (hY.eigenvalues k) t := by
      simpa using (hasDerivAt_id t).mul_const (hY.eigenvalues k)
    have h2 := h1.exp
    simpa [mul_assoc] using (h2.const_mul (U i k)).mul_const (U j k)
  convert hd using 1
  have hprod : Y * symExp hY t =
      U * diagonal (fun k => hY.eigenvalues k * Real.exp (t * hY.eigenvalues k)) * Uᴴ := by
    calc Y * symExp hY t
        = (U * diagonal hY.eigenvalues * Uᴴ) *
            (U * diagonal (fun k => Real.exp (t * hY.eigenvalues k)) * Uᴴ) := by
          exact congrArg (· * symExp hY t) (spectral_eq_conj_diag hY)
      _ = _ := conj_diag_mul hY.eigenvectorUnitary _ _
  rw [hprod, conj_diag_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma posDefSqrt_isHermitian {H : Matrix n n ℝ} (hH : H.PosDef) :
    (posDefSqrt hH).IsHermitian := by
  unfold posDefSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  simp [Matrix.mul_assoc]

lemma posDefInvSqrt_isHermitian {H : Matrix n n ℝ} (hH : H.PosDef) :
    (posDefInvSqrt hH).IsHermitian := by
  unfold posDefInvSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  simp [Matrix.mul_assoc]

lemma posDefSqrt_mul_self {H : Matrix n n ℝ} (hH : H.PosDef) :
    posDefSqrt hH * posDefSqrt hH = H := by
  unfold posDefSqrt
  rw [conj_diag_mul]
  have hd : (fun i => Real.sqrt (hH.isHermitian.eigenvalues i) * Real.sqrt (hH.isHermitian.eigenvalues i)) =
      hH.isHermitian.eigenvalues := funext fun i => Real.mul_self_sqrt (hH.eigenvalues_pos i).le
  rw [hd]
  exact (spectral_eq_conj_diag hH.isHermitian).symm

lemma posDefSqrt_mul_invSqrt {H : Matrix n n ℝ} (hH : H.PosDef) :
    posDefSqrt hH * posDefInvSqrt hH = 1 := by
  unfold posDefSqrt posDefInvSqrt
  rw [conj_diag_mul]
  have hd : (fun i => Real.sqrt (hH.isHermitian.eigenvalues i) * (Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹) =
      fun _ => 1 := funext fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hH.eigenvalues_pos i)).ne'
  rw [hd, diagonal_one, Matrix.mul_one]
  exact unitary_mul_conjTranspose _

lemma posDefInvSqrt_mul_sqrt {H : Matrix n n ℝ} (hH : H.PosDef) :
    posDefInvSqrt hH * posDefSqrt hH = 1 := by
  have h1 := congrArg Matrix.conjTranspose (posDefSqrt_mul_invSqrt hH)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      posDefSqrt_isHermitian hH, posDefInvSqrt_isHermitian hH] at h1
  exact h1

lemma posDefInvSqrt_mul_self {H : Matrix n n ℝ} (hH : H.PosDef) :
    posDefInvSqrt hH * posDefInvSqrt hH = H⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  have hsq := posDefSqrt_mul_self hH
  calc H * (posDefInvSqrt hH * posDefInvSqrt hH)
      = (posDefSqrt hH * posDefSqrt hH) * (posDefInvSqrt hH * posDefInvSqrt hH) :=
        congrArg (· * _) hsq.symm
    _ = posDefSqrt hH * (posDefSqrt hH * posDefInvSqrt hH) * posDefInvSqrt hH := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [posDefSqrt_mul_invSqrt hH, Matrix.mul_one, posDefSqrt_mul_invSqrt hH]

/-- Loewner monotonicity of determinant: `0 < B ≤ A → det B ≤ det A`. -/
lemma det_le_of_posSemidef_sub {A B : Matrix n n ℝ} (hB : B.PosDef) (hAB : (A - B).PosSemidef) :
    B.det ≤ A.det := by
  let S := posDefInvSqrt hB
  have hS_herm : S.IsHermitian := posDefInvSqrt_isHermitian hB
  let M := S * A * S
  have hM_sub : (M - 1).PosSemidef := by
    have heq : M - 1 = S * (A - B) * Sᴴ := by
      rw [hS_herm, Matrix.mul_sub, Matrix.sub_mul]
      have hsq := posDefSqrt_mul_self hB
      have hSBS : S * B * S = 1 := by
        calc S * B * S = S * (posDefSqrt hB * posDefSqrt hB) * S :=
              congrArg (fun X => S * X * S) hsq.symm
          _ = (S * posDefSqrt hB) * (posDefSqrt hB * S) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [posDefInvSqrt_mul_sqrt hB, posDefSqrt_mul_invSqrt hB, Matrix.mul_one]
      rw [hSBS]
    rw [heq]
    exact hAB.mul_mul_conjTranspose_same S
  have hM_herm : M.IsHermitian := by
    have := hM_sub.isHermitian
    have heq : M = (M - 1) + 1 := by abel
    rw [heq]
    exact this.add Matrix.isHermitian_one
  have heig : ∀ i : n, (1 : ℝ) ≤ hM_herm.eigenvalues i := by
    intro i
    let v := hM_herm.eigenvectorBasis i
    have hv_norm : ∑ j : n, (v j) ^ 2 = 1 := by
      have := hM_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at this
      have hsq : √(∑ j : n, ‖v j‖ ^ 2) ^ 2 = 1 := by rw [this]; norm_num
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hv_eig : M.mulVec (fun j => v j) = hM_herm.eigenvalues i • (fun j => v j) := by
      simpa using hM_herm.mulVec_eigenvectorBasis i
    have hnn : 0 ≤ star (fun j => v j) ⬝ᵥ (M - 1).mulVec (fun j => v j) :=
      hM_sub.dotProduct_mulVec_nonneg (fun j => v j)
    have hquad : star (fun j => v j) ⬝ᵥ (M - 1).mulVec (fun j => v j) =
        hM_herm.eigenvalues i - 1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hdot : star (fun j => v j) ⬝ᵥ (fun j => v j) = 1 := by
        simp only [dotProduct, Pi.star_apply, star_trivial]
        simpa [sq] using hv_norm
      rw [hdot, mul_one]
    linarith
  have hdetM : (1 : ℝ) ≤ M.det := by
    rw [show M.det = ∏ i : n, hM_herm.eigenvalues i by simpa using hM_herm.det_eq_prod_eigenvalues]
    refine Finset.induction_on (Finset.univ : Finset n) (by simp) fun a s ha ih => ?_
    rw [Finset.prod_insert ha]
    have h1 := heig a
    nlinarith
  have hdet_rel : M.det = A.det / B.det := by
    have hdetS : S.det * S.det = B.det⁻¹ := by
      rw [← Matrix.det_mul, posDefInvSqrt_mul_self hB, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    change (S * A * S).det = A.det / B.det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetS, div_eq_mul_inv, mul_comm]
  rw [hdet_rel, one_le_div hB.det_pos] at hdetM
  exact hdetM

/-- Cauchy-Schwarz for Gram determinants: `(det (Pᵀ Q))^2 ≤ det (Pᵀ P) * det (Qᵀ Q)`. -/
lemma det_gram_sq_le {k : Type 0} [Fintype k] [DecidableEq k]
    (P Q : Matrix n k ℝ) (hP : (Pᵀ * P).PosDef) :
    (Pᵀ * Q).det ^ 2 ≤ (Pᵀ * P).det * (Qᵀ * Q).det := by
  let A := Qᵀ * Q
  let M := Pᵀ * Q
  let G := Pᵀ * P
  let B := Mᵀ * G⁻¹ * M
  have hR : (A - B).PosSemidef := by
    let R := Q - P * G⁻¹ * M
    have hRtR : Rᵀ * R = A - B := by
      have hG_sym : Gᵀ = G := hP.isHermitian
      have hGi_sym : G⁻¹ᵀ = G⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hG_sym]
      have hGiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
      simp only [R, Matrix.transpose_sub, Matrix.transpose_mul, hGi_sym, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_assoc]
      have h1 : Mᵀ * (G⁻¹ * (Pᵀ * Q)) = B := by simp [B, M, Matrix.mul_assoc]
      have h2 : Qᵀ * (P * (G⁻¹ * M)) = B := by
        have hM : Qᵀ * P = Mᵀ := by simp [M, Matrix.transpose_mul]
        calc Qᵀ * (P * (G⁻¹ * M)) = (Qᵀ * P) * (G⁻¹ * M) := by simp [Matrix.mul_assoc]
          _ = Mᵀ * G⁻¹ * M := by rw [hM]; simp [Matrix.mul_assoc]
      have h3 : Mᵀ * (G⁻¹ * (Pᵀ * (P * (G⁻¹ * M)))) = B := by
        calc Mᵀ * (G⁻¹ * (Pᵀ * (P * (G⁻¹ * M))))
            = Mᵀ * ((G⁻¹ * G) * (G⁻¹ * M)) := by simp [G, Matrix.mul_assoc]
          _ = Mᵀ * G⁻¹ * M := by rw [hGiG, Matrix.one_mul]; simp [Matrix.mul_assoc]
      rw [h1, h2, h3]
      abel
    rw [← hRtR]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  by_cases hMdet : M.det = 0
  · rw [hMdet, sq, mul_zero]
    exact mul_nonneg hP.det_pos.le (Matrix.posSemidef_conjTranspose_mul_self Q).det_nonneg
  · have hMinj : Function.Injective M.mulVec := by
      intro u v huv
      have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
      have := congrArg M⁻¹.mulVec huv
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu] using this
    have hB_pos : B.PosDef := by
      have hGi : G⁻¹.PosDef := hP.inv
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using hGi.conjTranspose_mul_mul_same hMinj
    have hle := det_le_of_posSemidef_sub hB_pos hR
    have hdetB : B.det = M.det ^ 2 / G.det := by
      simp only [B, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      ring
    rw [hdetB, div_le_iff₀ hP.det_pos] at hle
    linarith

/-- Midpoint-convex continuous function on `ℝ` is convex on `ℝ`. -/
lemma convexOn_of_continuous_midpoint {f : ℝ → ℝ} (hc : Continuous f)
    (hmid : ∀ x y : ℝ, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hdyad : ∀ (k : ℕ) (m : ℕ), m ≤ 2 ^ k →
      let t : ℝ := (m : ℝ) / (2 ^ k : ℝ)
      f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y := by
    intro k
    induction k with
    | zero =>
      intro m hm
      interval_cases m <;> simp
    | succ k ih =>
      intro m hm
      by_cases heven : m % 2 = 0
      · have hm2 : m / 2 ≤ 2 ^ k := by omega
        have ht : (m : ℝ) / (2 ^ (k + 1) : ℝ) = ((m / 2 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
          have h2 : m = 2 * (m / 2) := by omega
          conv_lhs => rw [h2]
          push_cast; rw [pow_succ]; field_simp
        dsimp only; rw [ht]; exact ih (m / 2) hm2
      · have hm1 : m / 2 ≤ 2 ^ k := by omega
        have hm2 : m / 2 + 1 ≤ 2 ^ k := by omega
        let t1 : ℝ := ((m / 2 : ℕ) : ℝ) / (2 ^ k : ℝ)
        let t2 : ℝ := ((m / 2 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)
        let t : ℝ := (m : ℝ) / (2 ^ (k + 1) : ℝ)
        have ht : t = (t1 + t2) / 2 := by
          have h2 : m = 2 * (m / 2) + 1 := by omega
          simp only [t, t1, t2]
          conv_lhs => rw [h2]
          push_cast; rw [pow_succ]; field_simp; ring
        have harg : (1 - t) * x + t * y =
            (((1 - t1) * x + t1 * y) + ((1 - t2) * x + t2 * y)) / 2 := by
          rw [ht]; ring
        have hrhs : (1 - t) * f x + t * f y =
            (((1 - t1) * f x + t1 * f y) + ((1 - t2) * f x + t2 * f y)) / 2 := by
          rw [ht]; ring
        dsimp only
        rw [harg, hrhs]
        calc f ((((1 - t1) * x + t1 * y) + ((1 - t2) * x + t2 * y)) / 2)
            ≤ (f ((1 - t1) * x + t1 * y) + f ((1 - t2) * x + t2 * y)) / 2 := hmid _ _
          _ ≤ (((1 - t1) * f x + t1 * f y) + ((1 - t2) * f x + t2 * f y)) / 2 := by
              linarith [ih (m / 2) hm1, ih (m / 2 + 1) hm2]
  have hb1 : b ≤ 1 := by linarith
  let seq : ℕ → ℝ := fun k => ((⌊b * (2 ^ k : ℝ)⌋₊ : ℕ) : ℝ) / (2 ^ k : ℝ)
  have hseq_le : ∀ k, f ((1 - seq k) * x + seq k * y) ≤ (1 - seq k) * f x + seq k * f y := by
    intro k
    refine hdyad k ⌊b * (2 ^ k : ℝ)⌋₊ ?_
    exact Nat.floor_le_of_le (by
      have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      calc b * (2 ^ k : ℝ) ≤ 1 * (2 ^ k : ℝ) := by nlinarith
        _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ => b - 1 / (2 ^ k : ℝ)) (h := fun _ => b) ?_ tendsto_const_nhds ?_ ?_
    · have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 ^ k : ℝ)) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
      simpa using tendsto_const_nhds.sub hinv
    · intro k
      have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hlt := Nat.lt_floor_add_one (b * (2 ^ k : ℝ))
      simp only [seq]
      rw [le_div_iff₀ hpow, sub_mul, one_div_mul_cancel hpow.ne']
      linarith
    · intro k
      have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      simp only [seq]
      rw [div_le_iff₀ hpow]
      exact Nat.floor_le (mul_nonneg hb hpow.le)
  have hL : Filter.Tendsto (fun k => f ((1 - seq k) * x + seq k * y)) Filter.atTop
      (nhds (f ((1 - b) * x + b * y))) :=
    (hc.tendsto _).comp (((tendsto_const_nhds.sub hseq_tendsto).mul_const x).add (hseq_tendsto.mul_const y))
  have hR : Filter.Tendsto (fun k => (1 - seq k) * f x + seq k * f y) Filter.atTop
      (nhds ((1 - b) * f x + b * f y)) :=
    ((tendsto_const_nhds.sub hseq_tendsto).mul_const (f x)).add (hseq_tendsto.mul_const (f y))
  have hfinal := le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hseq_le)
  have ha_eq : a = 1 - b := by linarith
  simpa [ha_eq, smul_eq_mul] using hfinal

/-- Geodesic convexity: `t ↦ log det(Bᵀ e^{t Y} B)` is convex on `ℝ`. -/
lemma convexOn_log_det_symExp {k : Type 0} [Fintype k] [DecidableEq k]
    {Y : Matrix n n ℝ} (hY : Y.IsHermitian)
    (B : Matrix n k ℝ) (hB : Function.Injective B.mulVec) :
    ConvexOn ℝ Set.univ (fun t => Real.log (Bᵀ * symExp hY t * B).det) := by
  have hpos : ∀ t : ℝ, 0 < (Bᵀ * symExp hY t * B).det := fun t => by
    have hpd : (Bᵀ * symExp hY t * B).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (symExp_posDef hY t).conjTranspose_mul_mul_same hB
    exact hpd.det_pos
  have hcont : Continuous (fun t => Real.log (Bᵀ * symExp hY t * B).det) := by
    refine Continuous.log ?_ fun t => (hpos t).ne'
    have hce : Continuous (fun t => symExp hY t) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_symExp_entry hY i j t).continuousAt
    exact ((continuous_const.matrix_mul hce).matrix_mul continuous_const).matrix_det
  refine convexOn_of_continuous_midpoint hcont fun t1 t2 => ?_
  let P := symExp hY (t1 / 2) * B
  let Q := symExp hY (t2 / 2) * B
  have hP_gram : Pᵀ * P = Bᵀ * symExp hY t1 * B := by
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsh : (symExp hY (t1 / 2))ᵀ = symExp hY (t1 / 2) := symExp_isHermitian hY (t1 / 2)
    rw [hsh, ← Matrix.mul_assoc (symExp hY (t1 / 2)), ← symExp_add, add_halves]
  have hQ_gram : Qᵀ * Q = Bᵀ * symExp hY t2 * B := by
    simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsh : (symExp hY (t2 / 2))ᵀ = symExp hY (t2 / 2) := symExp_isHermitian hY (t2 / 2)
    rw [hsh, ← Matrix.mul_assoc (symExp hY (t2 / 2)), ← symExp_add, add_halves]
  have hPQ_gram : Pᵀ * Q = Bᵀ * symExp hY ((t1 + t2) / 2) * B := by
    simp only [P, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsh : (symExp hY (t1 / 2))ᵀ = symExp hY (t1 / 2) := symExp_isHermitian hY (t1 / 2)
    rw [hsh, ← Matrix.mul_assoc (symExp hY (t1 / 2)), ← symExp_add, ← add_div]
  have hP_pd : (Pᵀ * P).PosDef := by
    rw [hP_gram]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (symExp_posDef hY t1).conjTranspose_mul_mul_same hB
  have hsq := det_gram_sq_le P Q hP_pd
  rw [hP_gram, hQ_gram, hPQ_gram] at hsq
  have hlog := Real.log_le_log (sq_pos_of_pos (hpos ((t1 + t2) / 2))) hsq
  rw [Real.log_pow, Real.log_mul (hpos t1).ne' (hpos t2).ne'] at hlog
  push_cast at hlog
  linarith

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
