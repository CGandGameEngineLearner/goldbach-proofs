import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MultiscaleLevel

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

section MultiscaleGrad

lemma vcross_eq_leviCivita (u v : Vec3) (a : Fin 3) :
    vcross u v a = ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * u b * v c := by
  fin_cases a <;> simp [vcross, Fin.sum_univ_three, leviCivita] <;> ring

lemma vnormSq_vcross_le (u v : Vec3) : vnormSq (vcross u v) ≤ vnormSq u * vnormSq v := by
  have hlag : vnormSq u * vnormSq v - vnormSq (vcross u v) = vdot u v ^ 2 := by
    unfold vnormSq vdot vcross
    simp [Fin.sum_univ_three]
    ring
  nlinarith [sq_nonneg (vdot u v)]

lemma vnorm_vcross_le (u v : Vec3) : vnorm (vcross u v) ≤ vnorm u * vnorm v := by
  have hsq : vnorm (vcross u v) ^ 2 ≤ (vnorm u * vnorm v) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq, vnorm_sq]
    exact vnormSq_vcross_le u v
  have h1 := vnorm_nonneg (vcross u v)
  have h2 := mul_nonneg (vnorm_nonneg u) (vnorm_nonneg v)
  nlinarith

lemma vnorm_smul_vec (c : ℝ) (u : Vec3) : vnorm (fun a => c * u a) = |c| * vnorm u := by
  have hsq : vnormSq (fun a => c * u a) = c ^ 2 * vnormSq u := by
    unfold vnormSq vdot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold vnorm
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vnorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec3) :
    vnorm (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, vnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vnorm_zero_vec]
  | insert j s hj ih =>
    have heq : (fun a => ∑ i ∈ insert j s, f i a) = (fun a => f j a + ∑ i ∈ s, f i a) := by
      funext a; exact Finset.sum_insert hj
    rw [heq, Finset.sum_insert hj]
    exact (vnorm_add_le (f j) (fun a => ∑ i ∈ s, f i a)).trans (by linarith)

lemma vcross_sub_left (u1 u2 v : Vec3) (a : Fin 3) :
    vcross u1 v a - vcross u2 v a = vcross (fun c => u1 c - u2 c) v a := by
  fin_cases a <;> simp [vcross] <;> ring

lemma vcross_sub_right (u v1 v2 : Vec3) (a : Fin 3) :
    vcross u v1 a - vcross u v2 a = vcross u (fun c => v1 c - v2 c) a := by
  fin_cases a <;> simp [vcross] <;> ring

lemma vcross_smul_right (c : ℝ) (u v : Vec3) (a : Fin 3) :
    c * vcross u v a = vcross u (fun b => c * v b) a := by
  fin_cases a <;> simp [vcross] <;> ring

lemma vcross_sum_right {ι : Type*} (s : Finset ι) (u : Vec3) (f : ι → Vec3) (a : Fin 3) :
    vcross u (fun c => ∑ i ∈ s, f i c) a = ∑ i ∈ s, vcross u (f i) a := by
  fin_cases a <;> simp [vcross, Finset.mul_sum, Finset.sum_sub_distrib]

lemma qExpR_conjTranspose_mul_le_opNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (X Q : Matrix n n ℂ) :
    qExpR ρ ((X * Q)ᴴ * (X * Q)) ≤ opNorm X ^ 2 * qExpR ρ (Qᴴ * Q) := by
  have hB : ∀ B : Matrix n n ℂ, qExpR ρ (Bᴴ * B) = ∑ i, hρ.isHermitian.eigenvalues i *
      ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := fun B => by
    change (qExp ρ (Bᴴ * B)).re = _
    rw [qExp_eq_sum_eigs hρ.isHermitian (Bᴴ * B), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint,
      Matrix.conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]
    change ((hρ.isHermitian.eigenvalues i : ℂ) *
      ((‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hB (X * Q), hB Q, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmv : ‖toEucCLM (X * Q) (hρ.isHermitian.eigenvectorBasis i)‖ ≤
      opNorm X * ‖toEucCLM Q (hρ.isHermitian.eigenvectorBasis i)‖ := by
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply]
    exact norm_mulVec_le_opNorm X _
  have hsq : ‖toEucCLM (X * Q) (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 ≤
      opNorm X ^ 2 * ‖toEucCLM Q (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hmv 2
  have hev := hρ.eigenvalues_nonneg i
  nlinarith

lemma qExpR_mul_conjTranspose_le_opNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (Q X : Matrix n n ℂ) :
    qExpR ρ ((Q * X) * (Q * X)ᴴ) ≤ opNorm X ^ 2 * qExpR ρ (Q * Qᴴ) := by
  have h := qExpR_conjTranspose_mul_le_opNorm_sq hρ Xᴴ Qᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, opNorm_conjTranspose] at h
  have h1 : (Q * X) * (Xᴴ * Qᴴ) = (Q * X) * (Q * X)ᴴ := by rw [Matrix.conjTranspose_mul]
  rw [h1] at h
  exact h

private lemma P_swap_mul_sigmaDot_left (l : ℕ) (x y : X l) (n : Vec3) :
    P_swap l x y * sigmaDot l x n = sigmaDot l y n * P_swap l x y := by
  unfold sigmaDot
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, P_swap_mul_sigma_left]

private lemma P_swap_mul_sigmaDot_right (l : ℕ) (x y : X l) (n : Vec3) :
    P_swap l x y * sigmaDot l y n = sigmaDot l x n * P_swap l x y := by
  unfold sigmaDot
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, P_swap_mul_sigma_right]

private lemma sharp_op_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {P O Q : Matrix n n ℂ}
    (hPOP : P * O * P = -O)
    (hOQ : O * Q = O) (hQO : Q * O = O) (hPQ : P * Q = Q * P) :
    let H : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - P)
    O = H * (O * (1 - H) * Q) + (Q * (1 - H) * O) * H := by
  intro H
  have h1H : (1 : Matrix n n ℂ) - H = ((1 / 2 : ℝ) : ℂ) • (1 + P) := by
    dsimp only [H]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  have h1HQ : (1 - H) * Q = Q * (1 - H) := by
    rw [h1H, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hPQ]
  have hterm1 : H * (O * (1 - H) * Q) = H * O * (1 - H) := by
    rw [Matrix.mul_assoc O (1 - H) Q, h1HQ, ← Matrix.mul_assoc O Q (1 - H), hOQ, Matrix.mul_assoc]
  have hterm2 : (Q * (1 - H) * O) * H = (1 - H) * O * H := by
    rw [← h1HQ, Matrix.mul_assoc (1 - H) Q O, hQO]
  rw [hterm1, hterm2, h1H]
  dsimp only [H]
  have hsum : (((1 / 2 : ℝ) : ℂ) • (1 - P)) * O * (((1 / 2 : ℝ) : ℂ) • (1 + P)) +
      (((1 / 2 : ℝ) : ℂ) • (1 + P)) * O * (((1 / 2 : ℝ) : ℂ) • (1 - P)) =
      (((1 / 4 : ℝ) : ℂ) • ((1 - P) * O * (1 + P) + (1 + P) * O * (1 - P))) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    congr 1; push_cast; ring
  rw [hsum]
  have hexp : (1 - P) * O * (1 + P) + (1 + P) * O * (1 - P) = (4 : ℂ) • O := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    have hij := congr_arg (fun M : Matrix n n ℂ => M i j) hPOP
    simp only [Matrix.neg_apply] at hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hij]; ring
  rw [hexp, smul_smul]
  have h1 : (((1 / 4 : ℝ) : ℂ) * (4 : ℂ)) = 1 := by push_cast; ring
  rw [h1, one_smul]

private lemma idemp_of_one_sub_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : (1 - A) * (1 - A) = 1 - A) : A * A = A := by
  have h2 : (1 : Matrix n n ℂ) - A - (A - A * A) = 1 - A := by
    calc (1 : Matrix n n ℂ) - A - (A - A * A)
        = (1 - A) * (1 - A) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      _ = 1 - A := h
  ext η ζ
  have hij := congr_arg (fun M : Matrix n n ℂ => M η ζ) h2
  simp only [Matrix.sub_apply] at hij
  linear_combination hij

private lemma sharp_proj_algebra {n : Type*} [Fintype n] [DecidableEq n]
    {P Sx Sy Ax Ay : Matrix n n ℂ}
    (hP2 : P * P = 1)
    (hSx_h : Sxᴴ = Sx) (hSy_h : Syᴴ = Sy) (hAx_h : Axᴴ = Ax) (hAy_h : Ayᴴ = Ay)
    (hSx2 : Sx * Sx = 1) (hSy2 : Sy * Sy = 1)
    (hSxAy : Sx * Ay = Ay * Sx) (hAxSy : Ax * Sy = Sy * Ax) (hSxSy : Sx * Sy = Sy * Sx)
    (hPSx : P * Sx = Sy * P) (hPSy : P * Sy = Sx * P)
    (hPAx : P * Ax = Ay * P) (hPAy : P * Ay = Ax * P) :
    let O : Matrix n n ℂ := (1 - Sx) * Ay - Ax * (1 - Sy)
    let Px : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - Sx)
    let Py : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - Sy)
    let Q : Matrix n n ℂ := Px + Py - Px * Py
    Oᴴ = O ∧ P * O * P = -O ∧ Qᴴ = Q ∧ Q * Q = Q ∧
    O * Q = O ∧ Q * O = O ∧ P * Q = Q * P ∧ (Px * Py).PosSemidef := by
  intro O Px Py Q
  have hO_herm : Oᴴ = O := by
    dsimp only [O]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hSx_h, hSy_h, hAx_h, hAy_h]
    have h1 : Ay * (1 - Sx) = (1 - Sx) * Ay := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hSxAy]
    have h2 : (1 - Sy) * Ax = Ax * (1 - Sy) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAxSy]
    rw [h1, h2]
  have hPOP : P * O * P = -O := by
    have hP1x : P * (1 - Sx) = (1 - Sy) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPSx]
    have hP1y : P * (1 - Sy) = (1 - Sx) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPSy]
    have h1 : P * ((1 - Sx) * Ay) * P = Ax * (1 - Sy) := by
      calc P * ((1 - Sx) * Ay) * P
          = (P * (1 - Sx)) * Ay * P := by simp only [Matrix.mul_assoc]
        _ = (1 - Sy) * (P * Ay) * P := by rw [hP1x]; simp only [Matrix.mul_assoc]
        _ = (1 - Sy) * Ax * (P * P) := by rw [hPAy]; simp only [Matrix.mul_assoc]
        _ = (1 - Sy) * Ax := by rw [hP2, Matrix.mul_one]
        _ = Ax * (1 - Sy) := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAxSy]
    have h2 : P * (Ax * (1 - Sy)) * P = (1 - Sx) * Ay := by
      calc P * (Ax * (1 - Sy)) * P
          = (P * Ax) * (1 - Sy) * P := by simp only [Matrix.mul_assoc]
        _ = Ay * (P * (1 - Sy)) * P := by rw [hPAx]; simp only [Matrix.mul_assoc]
        _ = Ay * (1 - Sx) * (P * P) := by rw [hP1y]; simp only [Matrix.mul_assoc]
        _ = Ay * (1 - Sx) := by rw [hP2, Matrix.mul_one]
        _ = (1 - Sx) * Ay := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hSxAy]
    dsimp only [O]; rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]; abel
  have hPx_herm : Pxᴴ = Px := by
    dsimp only [Px]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSx_h]; simp
  have hPy_herm : Pyᴴ = Py := by
    dsimp only [Py]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSy_h]; simp
  have hPx_sq : Px * Px = Px := by
    dsimp only [Px]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hSx2]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; push_cast
    split_ifs <;> ring
  have hPy_sq : Py * Py = Py := by
    dsimp only [Py]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hSy2]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; push_cast
    split_ifs <;> ring
  have hPxPy_comm : Px * Py = Py * Px := by
    dsimp only [Px, Py]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    refine congrArg ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • ·) ?_
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSxSy]
    ext η ζ; simp only [Matrix.sub_apply]; ring
  have hQ_herm : Qᴴ = Q := by
    dsimp only [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hPx_herm, hPy_herm, hPxPy_comm]
  have h1Q : (1 : Matrix n n ℂ) - Q = (1 - Px) * (1 - Py) := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]; abel
  have hcomm1 : (1 - Px) * (1 - Py) = (1 - Py) * (1 - Px) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPxPy_comm]
    ext η ζ; simp only [Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> ring
  have hQ_sq : Q * Q = Q := by
    refine idemp_of_one_sub_idemp ?_
    have hid1x : (1 - Px) * (1 - Px) = 1 - Px := proj_comp_idemp hPx_sq
    have hid1y : (1 - Py) * (1 - Py) = 1 - Py := proj_comp_idemp hPy_sq
    rw [h1Q]
    calc (1 - Px) * (1 - Py) * ((1 - Px) * (1 - Py))
        = (1 - Px) * ((1 - Py) * (1 - Px)) * (1 - Py) := by simp only [Matrix.mul_assoc]
      _ = (1 - Px) * (1 - Px) * ((1 - Py) * (1 - Py)) := by rw [← hcomm1]; simp only [Matrix.mul_assoc]
      _ = (1 - Px) * (1 - Py) := by rw [hid1x, hid1y]
  have hOQ : O * Q = O := by
    have hPx_Ay : Ay * (1 - Px) = (1 - Px) * Ay := by
      dsimp only [Px]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hSxAy]
    have h2Px : 1 - Sx = (2 : ℂ) • Px := by
      dsimp only [Px]; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have h2Py : 1 - Sy = (2 : ℂ) • Py := by
      dsimp only [Py]; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hPx0 : Px * (1 - Px) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPx_sq, sub_self]
    have hPy0 : Py * (1 - Py) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPy_sq, sub_self]
    have hO1Q : O * (1 - Q) = 0 := by
      dsimp only [O]; rw [h1Q, h2Px, h2Py, Matrix.sub_mul]
      have hz1 : ((2 : ℂ) • Px * Ay) * ((1 - Px) * (1 - Py)) = 0 := by
        calc ((2 : ℂ) • Px * Ay) * ((1 - Px) * (1 - Py))
            = (2 : ℂ) • (Px * (Ay * (1 - Px)) * (1 - Py)) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = (2 : ℂ) • ((Px * (1 - Px)) * Ay * (1 - Py)) := by rw [hPx_Ay]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPx0, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      have hz2 : (Ax * (2 : ℂ) • Py) * ((1 - Px) * (1 - Py)) = 0 := by
        calc (Ax * (2 : ℂ) • Py) * ((1 - Px) * (1 - Py))
            = (2 : ℂ) • (Ax * (Py * (1 - Py)) * (1 - Px)) := by rw [hcomm1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hPy0, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      rw [hz1, hz2, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one] at hO1Q
    exact (sub_eq_zero.mp hO1Q).symm
  have hQO : Q * O = O := by
    have h := congr_arg Matrix.conjTranspose hOQ
    rw [Matrix.conjTranspose_mul, hQ_herm, hO_herm] at h; exact h
  have hPQ : P * Q = Q * P := by
    have hPPx : P * Px = Py * P := by
      dsimp only [Px, Py]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPSx]
    have hPPy : P * Py = Px * P := by
      dsimp only [Px, Py]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPSy]
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hPPx, hPPy]
    have hprod : P * (Px * Py) = Px * Py * P := by
      calc P * (Px * Py) = (P * Px) * Py := (Matrix.mul_assoc _ _ _).symm
        _ = Py * (P * Py) := by rw [hPPx, Matrix.mul_assoc]
        _ = (Py * Px) * P := by rw [hPPy, Matrix.mul_assoc]
        _ = Px * Py * P := by rw [hPxPy_comm]
    rw [hprod]; abel
  have hPxPy_psd : (Px * Py).PosSemidef := by
    have heq : Px * Py = (Px * Py)ᴴ * (Px * Py) := by
      conv_rhs => rw [Matrix.conjTranspose_mul, hPy_herm, hPx_herm, ← hPxPy_comm]
      calc Px * Py = (Px * Px) * (Py * Py) := by rw [hPx_sq, hPy_sq]
        _ = Px * (Px * Py) * Py := by simp only [Matrix.mul_assoc]
        _ = Px * (Py * Px) * Py := by rw [hPxPy_comm]
        _ = (Px * Py) * (Px * Py) := by simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨hO_herm, hPOP, hQ_herm, hQ_sq, hOQ, hQO, hPQ, hPxPy_psd⟩

private lemma sharp_cs_bound {n : Type*} [Fintype n] [DecidableEq n]
    {τ H O Q : Matrix n n ℂ} (hτ : τ.PosSemidef)
    (hH_h : Hᴴ = H) (hH_sq : H * H = H)
    (hQ_h : Qᴴ = Q) (hQ_sq : Q * Q = Q)
    (hO_dec : O = H * (O * (1 - H) * Q) + (Q * (1 - H) * O) * H)
    (hop1 : opNorm (O * (1 - H)) ≤ 4) (hop2 : opNorm ((1 - H) * O) ≤ 4) :
    |qExpR τ O| ≤ 8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) := by
  have hH_psd : H.PosSemidef := by
    have heq : H = Hᴴ * H := by rw [hH_h, hH_sq]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self H
  have hQ_psd : Q.PosSemidef := by
    have heq : Q = Qᴴ * Q := by rw [hQ_h, hQ_sq]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hH_nn : 0 ≤ qExpR τ H := qExpR_nonneg_of_posSemidef hτ hH_psd
  have hQ_nn : 0 ≤ qExpR τ Q := qExpR_nonneg_of_posSemidef hτ hQ_psd
  have hH_AA : H * Hᴴ = H := by rw [hH_h, hH_sq]
  have hH_BB : Hᴴ * H = H := by rw [hH_h, hH_sq]
  have hQ_BB : Qᴴ * Q = Q := by rw [hQ_h, hQ_sq]
  have hQ_AA : Q * Qᴴ = Q := by rw [hQ_h, hQ_sq]
  have hcs1 : ‖qExp τ (H * (O * (1 - H) * Q))‖ ≤ 4 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ H (O * (1 - H) * Q)
    rw [hH_AA] at hcs
    have hB := qExpR_conjTranspose_mul_le_opNorm_sq hτ (O * (1 - H)) Q
    rw [hQ_BB] at hB
    have hB4 : qExpR τ ((O * (1 - H) * Q)ᴴ * (O * (1 - H) * Q)) ≤ 16 * qExpR τ Q :=
      hB.trans (mul_le_mul_of_nonneg_right (by nlinarith [opNorm_nonneg (O * (1 - H))]) hQ_nn)
    have hsq : Real.sqrt (qExpR τ ((O * (1 - H) * Q)ᴴ * (O * (1 - H) * Q))) ≤ 4 * Real.sqrt (qExpR τ Q) := by
      calc _ ≤ Real.sqrt (16 * qExpR τ Q) := Real.sqrt_le_sqrt hB4
        _ = 4 * Real.sqrt (qExpR τ Q) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact hcs.trans (by nlinarith [Real.sqrt_nonneg (qExpR τ H)])
  have hcs2 : ‖qExp τ ((Q * (1 - H) * O) * H)‖ ≤ 4 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ (Q * ((1 - H) * O)) H
    rw [hH_BB, ← Matrix.mul_assoc Q (1 - H) O] at hcs
    have hA := qExpR_mul_conjTranspose_le_opNorm_sq hτ Q ((1 - H) * O)
    rw [hQ_AA, ← Matrix.mul_assoc Q (1 - H) O] at hA
    have hA4 : qExpR τ ((Q * (1 - H) * O) * (Q * (1 - H) * O)ᴴ) ≤ 16 * qExpR τ Q :=
      hA.trans (mul_le_mul_of_nonneg_right (by nlinarith [opNorm_nonneg ((1 - H) * O)]) hQ_nn)
    have hsq : Real.sqrt (qExpR τ ((Q * (1 - H) * O) * (Q * (1 - H) * O)ᴴ)) ≤ 4 * Real.sqrt (qExpR τ Q) := by
      calc _ ≤ Real.sqrt (16 * qExpR τ Q) := Real.sqrt_le_sqrt hA4
        _ = 4 * Real.sqrt (qExpR τ Q) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact hcs.trans (by nlinarith [Real.sqrt_nonneg (qExpR τ H)])
  have hqsum : qExp τ O = qExp τ (H * (O * (1 - H) * Q)) + qExp τ ((Q * (1 - H) * O) * H) := by
    conv_lhs => rw [hO_dec]
    unfold qExp; rw [Matrix.mul_add, Matrix.trace_add]
  change |(qExp τ O).re| ≤ _
  calc |(qExp τ O).re| ≤ ‖qExp τ O‖ := Complex.abs_re_le_norm _
    _ = ‖qExp τ (H * (O * (1 - H) * Q)) + qExp τ ((Q * (1 - H) * O) * H)‖ := by rw [hqsum]
    _ ≤ ‖qExp τ (H * (O * (1 - H) * Q))‖ + ‖qExp τ ((Q * (1 - H) * O) * H)‖ := norm_add_le _ _
    _ ≤ 8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) := by linarith only [hcs1, hcs2]

lemma grad_sigma_cross_current_sharp (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {x y : X l} (hxy : x ≠ y) {n : Vec3} (hn : ∑ a : Fin 3, n a ^ 2 = 1) (a : Fin 3) :
    |(qExpR τ (sigma l y a) - qExpR τ (sigma l x a)) +
      4 * vcross n (fun c => qExpR τ (J_bond l x y c)) a| ≤
      6 * Real.sqrt (qExpR τ (h_bond l x y) * (q_site l τ x n + q_site l τ y n)) := by
  set O : Mat l := (1 - sigmaDot l x n) * sigma l y a - sigma l x a * (1 - sigmaDot l y n)
  set P : Mat l := P_swap l x y
  set H : Mat l := h_bond l x y
  set Px : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l x n)
  set Py : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l y n)
  set Q : Mat l := Px + Py - Px * Py
  have hcomm_sig : ∀ b c : Fin 3, sigma l x b * sigma l y c = sigma l y c * sigma l x b := fun b c =>
    siteOp_comm_ne l hxy _ _
  have hcomm_sd_sig : sigmaDot l x n * sigma l y a = sigma l y a * sigmaDot l x n := by
    rw [sigmaDot_eq_siteOp, sigma]; exact siteOp_comm_ne l hxy _ _
  have hcomm_sig_sd : sigma l x a * sigmaDot l y n = sigmaDot l y n * sigma l x a := by
    rw [sigmaDot_eq_siteOp, sigma]; exact siteOp_comm_ne l hxy _ _
  have hcomm_sd_sd : sigmaDot l x n * sigmaDot l y n = sigmaDot l y n * sigmaDot l x n := by
    rw [sigmaDot_eq_siteOp, sigmaDot_eq_siteOp]; exact siteOp_comm_ne l hxy _ _
  have hid : (sigma l y a - sigma l x a) +
      ((4 : ℝ) : ℂ) • ∑ b : Fin 3, ∑ c : Fin 3, ((leviCivita a b c * n b : ℝ) : ℂ) • J_bond l x y c = O := by
    have h4J : ((4 : ℝ) : ℂ) • ∑ b : Fin 3, ∑ c : Fin 3,
          ((leviCivita a b c * n b : ℝ) : ℂ) • J_bond l x y c =
        sigma l x a * sigmaDot l y n - sigmaDot l x n * sigma l y a := by
      ext η ζ
      unfold J_bond spinOp sigmaDot
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sub_apply]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
      have hL : ((4 : ℝ) : ℂ) * ∑ b : Fin 3, (∑ c : Fin 3, ((leviCivita a b c * n b : ℝ) : ℂ) •
            ∑ p : Fin 3, ∑ q : Fin 3, (leviCivita c p q : ℂ) •
              (((1 / 2 : ℝ) : ℂ) • sigma l x p * ((1 / 2 : ℝ) : ℂ) • sigma l y q)) η ζ =
          ∑ b : Fin 3, ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            (leviCivita a b c : ℂ) * (leviCivita c p q : ℂ) * (n b : ℂ) *
              (sigma l x p * sigma l y q) η ζ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      have hR1 : ∑ q : Fin 3, (sigma l x a * ((n q : ℂ) • sigma l y q)) η ζ =
          ∑ q : Fin 3, (n q : ℂ) * (sigma l x a * sigma l y q) η ζ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      have hR2 : ∑ p : Fin 3, (((n p : ℂ) • sigma l x p) * sigma l y a) η ζ =
          ∑ p : Fin 3, (n p : ℂ) * (sigma l x p * sigma l y a) η ζ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hL, hR1, hR2]
      fin_cases a <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
    rw [h4J]
    dsimp only [O]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hqO : qExpR τ O = (qExpR τ (sigma l y a) - qExpR τ (sigma l x a)) +
      4 * vcross n (fun c => qExpR τ (J_bond l x y c)) a := by
    rw [← hid, vcross_eq_leviCivita]
    unfold qExpR
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [← hqO]
  have hSx2 : sigmaDot l x n * sigmaDot l x n = 1 := by
    rw [sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
  have hSy2 : sigmaDot l y n * sigmaDot l y n = 1 := by
    rw [sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
  rcases sharp_proj_algebra (P_swap_sq l x y) (sigmaDot_herm l x n).eq (sigmaDot_herm l y n).eq
      (sigma_herm l x a).eq (sigma_herm l y a).eq hSx2 hSy2 hcomm_sd_sig hcomm_sig_sd hcomm_sd_sd
      (P_swap_mul_sigmaDot_left l x y n) (P_swap_mul_sigmaDot_right l x y n)
      (P_swap_mul_sigma_left l x y a) (P_swap_mul_sigma_right l x y a) with
    ⟨hO_herm, hPOP, hQ_herm, hQ_sq, hOQ, hQO, hPQ, hPxPy_psd⟩
  have hO_dec : O = H * (O * (1 - H) * Q) + (Q * (1 - H) * O) * H :=
    sharp_op_decomp hPOP hOQ hQO hPQ
  have hopO : opNorm O ≤ 4 := by
    have hsd1 : opNorm (sigmaDot l x n) ≤ 1 := by
      have h := sigmaDot_opNorm_le l x n; rw [hn, Real.sqrt_one] at h; exact h
    have hsd2 : opNorm (sigmaDot l y n) ≤ 1 := by
      have h := sigmaDot_opNorm_le l y n; rw [hn, Real.sqrt_one] at h; exact h
    have h1x : opNorm (1 - sigmaDot l x n) ≤ 2 :=
      (opNorm_sub_le 1 (sigmaDot l x n)).trans (by linarith [opNorm_one_le (n := Cfg l)])
    have h1y : opNorm (1 - sigmaDot l y n) ≤ 2 :=
      (opNorm_sub_le 1 (sigmaDot l y n)).trans (by linarith [opNorm_one_le (n := Cfg l)])
    have hsx : opNorm (sigma l x a) ≤ 1 := sigma_opNorm_le l x a
    have hsy : opNorm (sigma l y a) ≤ 1 := sigma_opNorm_le l y a
    have ht1 : opNorm ((1 - sigmaDot l x n) * sigma l y a) ≤ 2 :=
      (opNorm_mul_le _ _).trans (by nlinarith [opNorm_nonneg (sigma l y a)])
    have ht2 : opNorm (sigma l x a * (1 - sigmaDot l y n)) ≤ 2 :=
      (opNorm_mul_le _ _).trans (by nlinarith [opNorm_nonneg (1 - sigmaDot l y n)])
    exact (opNorm_sub_le _ _).trans (by linarith)
  have hop1H : opNorm (1 - H) ≤ 1 := by
    have h1H_psd : (1 - H).PosSemidef := by
      have hsq : (1 - H) * (1 - H) = 1 - H := proj_comp_idemp (h_bond_sq l x y)
      have hh : (1 - H)ᴴ = 1 - H := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (h_bond_herm l x y).eq]
      have hmul : (1 - H) = (1 - H)ᴴ * (1 - H) := by rw [hh, hsq]
      rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hH_psd : (1 - (1 - H)).PosSemidef := by
      rw [sub_sub_cancel]
      have hmul : H = Hᴴ * H := by rw [(h_bond_herm l x y).eq, h_bond_sq l x y]
      rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self H
    exact opNorm_posSemidef_le_of_le_one h1H_psd hH_psd
  have hop_O1H : opNorm (O * (1 - H)) ≤ 4 :=
    (opNorm_mul_le _ _).trans (by nlinarith [opNorm_nonneg (1 - H), opNorm_nonneg O])
  have hop_1HO : opNorm ((1 - H) * O) ≤ 4 :=
    (opNorm_mul_le _ _).trans (by nlinarith [opNorm_nonneg (1 - H), opNorm_nonneg O])
  have hqQ : qExpR τ Q ≤ (q_site l τ x n + q_site l τ y n) / 2 := by
    have hqPx : qExpR τ Px = q_site l τ x n / 2 := by
      dsimp only [Px]; unfold q_site qExpR
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
    have hqPy : qExpR τ Py = q_site l τ y n / 2 := by
      dsimp only [Py]; unfold q_site qExpR
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
    have hsplit : qExpR τ Q = qExpR τ Px + qExpR τ Py - qExpR τ (Px * Py) := by
      dsimp only [Q]; unfold qExpR
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
        Complex.sub_re, Complex.add_re]
    linarith [qExpR_nonneg_of_posSemidef hτ.psd hPxPy_psd]
  have hqQ_nn : 0 ≤ qExpR τ Q := by
    have hQ_psd : Q.PosSemidef := by
      have heq : Q = Qᴴ * Q := by rw [hQ_herm, hQ_sq]
      rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self Q
    exact qExpR_nonneg_of_posSemidef hτ.psd hQ_psd
  have hH_nn : 0 ≤ qExpR τ H := qExpR_h_bond_nonneg hτ x y
  have hre : |qExpR τ O| ≤ 8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) :=
    sharp_cs_bound hτ.psd (h_bond_herm l x y).eq (h_bond_sq l x y) hQ_herm hQ_sq hO_dec hop_O1H hop_1HO
  have hfinal : 8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) ≤
      6 * Real.sqrt (qExpR τ H * (q_site l τ x n + q_site l τ y n)) := by
    have hqxy_nn : 0 ≤ q_site l τ x n + q_site l τ y n :=
      by linarith [q_site_nonneg l hτ x hn, q_site_nonneg l hτ y hn]
    have hsq_le : (8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q)) ^ 2 ≤
        (6 * Real.sqrt (qExpR τ H * (q_site l τ x n + q_site l τ y n))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hH_nn, Real.sq_sqrt hqQ_nn,
        Real.sq_sqrt (mul_nonneg hH_nn hqxy_nn)]
      have hmul := mul_le_mul_of_nonneg_left hqQ hH_nn
      have hprod_nn := mul_nonneg hH_nn hqxy_nn
      linarith only [hmul, hprod_nn]
    have h1 : 0 ≤ 8 * Real.sqrt (qExpR τ H) * Real.sqrt (qExpR τ Q) := by positivity
    have h2 : 0 ≤ 6 * Real.sqrt (qExpR τ H * (q_site l τ x n + q_site l τ y n)) := by positivity
    nlinarith only [hsq_le, h1, h2]
  exact hre.trans hfinal

lemma level_end_tc6_bound {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω)
    (nBlock : Ω → BIdx l s → Vec3) (hnBlock : ∀ ω Q, vnormSq (nBlock ω Q) = 1) :
    let nSite : Ω → X l → Vec3 := fun ω x =>
      nBlock ω (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) x)
    let mSite : Ω → Field l := fun ω x a => qExpR (Ens.state ω) (sigma l x a)
    let jEdge : Ω → E l → Vec3 := fun ω e c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)
    let A_blk : ℝ := ∑ ω : Ω, Ens.prob ω * ∑ Q : BIdx l s,
      ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q)
    ∑ ω : Ω, Ens.prob ω * ∑ e : E l,
      vnorm (fun a => gradF (mSite ω) e a + 4 * vcross (nSite ω e.1) (jEdge ω e) a) ≤
      26 * Real.sqrt (Ens.avgExpR (H_R l) * A_blk) := by
  intro nSite mSite jEdge A_blk
  have hn_sq : ∀ ω Q, ∑ a : Fin 3, nBlock ω Q a ^ 2 = 1 := fun ω Q => by
    have h := hnBlock ω Q; unfold vnormSq vdot at h
    exact (Finset.sum_congr rfl fun a _ => sq _).trans h
  have hpt : ∀ ω : Ω, ∀ e : E l,
      vnorm (fun a => gradF (mSite ω) e a + 4 * vcross (nSite ω e.1) (jEdge ω e) a) ≤
      6 * Real.sqrt 3 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) *
          (q_site l (Ens.state ω) e.1 (nSite ω e.1) +
           q_site l (Ens.state ω) (tip e) (nSite ω e.1))) := fun ω e => by
    have hcoord : ∀ a : Fin 3,
        |gradF (mSite ω) e a + 4 * vcross (nSite ω e.1) (jEdge ω e) a| ≤
        6 * Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) *
          (q_site l (Ens.state ω) e.1 (nSite ω e.1) +
           q_site l (Ens.state ω) (tip e) (nSite ω e.1))) := fun a =>
      grad_sigma_cross_current_sharp l (Ens.state_dens ω) (site_ne_tip e)
        (hn_sq ω (blockOf (by omega) (by omega) e.1)) a
    have hv := vnorm_le_of_coord_le _ (by positivity) hcoord
    linarith
  have hsum_q : ∀ ω : Ω,
      ∑ e : E l, (q_site l (Ens.state ω) e.1 (nSite ω e.1) +
        q_site l (Ens.state ω) (tip e) (nSite ω e.1)) ≤
      6 * ∑ Q : BIdx l s, ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) := fun ω => by
    have hsplit : ∑ e : E l, (q_site l (Ens.state ω) e.1 (nSite ω e.1) +
        q_site l (Ens.state ω) (tip e) (nSite ω e.1)) =
        ∑ d : Fin 3, ∑ x : X l, (q_site l (Ens.state ω) x (nSite ω x) +
          q_site l (Ens.state ω) (tip (x, d)) (nSite ω x)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsplit]
    have hd_le : ∀ d : Fin 3,
        ∑ x : X l, (q_site l (Ens.state ω) x (nSite ω x) +
          q_site l (Ens.state ω) (tip (x, d)) (nSite ω x)) ≤
        2 * ∑ Q : BIdx l s, ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) := fun d => by
      have hcov : (Finset.univ : Finset (X l)) = (Finset.univ : Finset (BIdx l s)).biUnion (block l s) :=
        (block_cover l s (by omega) (by omega)).symm
      conv_lhs => rw [hcov]
      rw [Finset.sum_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun Q _ => ?_
      have heq : ∑ x ∈ block l s Q, (q_site l (Ens.state ω) x (nSite ω x) +
          q_site l (Ens.state ω) (tip (x, d)) (nSite ω x)) =
          (∑ x ∈ block l s Q, q_site l (Ens.state ω) x (nBlock ω Q)) +
          (∑ x ∈ block l s Q, q_site l (Ens.state ω) (tip (x, d)) (nBlock ω Q)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp only [nSite]; rw [blockOf_eq_of_mem (by omega) (by omega) hx]
      rw [heq]
      have h1 : ∑ x ∈ block l s Q, q_site l (Ens.state ω) x (nBlock ω Q) ≤
          ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (block_subset_blockPlus hs hsl Q)
          (fun z _ _ => q_site_nonneg l (Ens.state_dens ω) z (hn_sq ω Q))
      have hinj : Function.Injective (fun x : X l => tip (x, d)) := by
        intro x1 x2 h
        ext i
        have hi := congr_fun h i
        dsimp only [tip] at hi
        by_cases hid : i = d
        · simp only [if_pos hid] at hi; exact add_right_cancel hi
        · simp only [if_neg hid, add_zero] at hi; exact hi
      have h2 : ∑ x ∈ block l s Q, q_site l (Ens.state ω) (tip (x, d)) (nBlock ω Q) ≤
          ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) := by
        have himg : ∑ z ∈ (block l s Q).image (fun x : X l => tip (x, d)),
            q_site l (Ens.state ω) z (nBlock ω Q) =
            ∑ x ∈ block l s Q, q_site l (Ens.state ω) (tip (x, d)) (nBlock ω Q) :=
          Finset.sum_image (fun x1 _ x2 _ h => hinj h)
        rw [← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun z _ _ => q_site_nonneg l (Ens.state_dens ω) z (hn_sq ω Q))
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact tip_mem_blockPlus_of_mem_block hs hsl hx d
      linarith
    calc ∑ d : Fin 3, ∑ x : X l, (q_site l (Ens.state ω) x (nSite ω x) +
          q_site l (Ens.state ω) (tip (x, d)) (nSite ω x))
        ≤ ∑ _d : Fin 3, (2 * ∑ Q : BIdx l s, ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q)) :=
          Finset.sum_le_sum fun d _ => hd_le d
      _ = 6 * ∑ Q : BIdx l s, ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) := by
          rw [Fin.sum_univ_three]; ring
  have hS_le : ∑ ω : Ω, Ens.prob ω * ∑ e : E l,
      vnorm (fun a => gradF (mSite ω) e a + 4 * vcross (nSite ω e.1) (jEdge ω e) a) ≤
      6 * Real.sqrt 3 * ∑ ωe : Ω × E l, Ens.prob ωe.1 *
        Real.sqrt (qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2)) *
          (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
           q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Ens.prob_nn ω)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hpt ω e
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × E l))
    (fun ωe => Real.sqrt (Ens.prob ωe.1 * qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2))))
    (fun ωe => Real.sqrt (Ens.prob ωe.1 *
      (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
       q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))))
  have hlhs : ∀ ωe : Ω × E l,
      Real.sqrt (Ens.prob ωe.1 * qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2))) *
      Real.sqrt (Ens.prob ωe.1 *
        (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
         q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) =
      Ens.prob ωe.1 * Real.sqrt (qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2)) *
        (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
         q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) := fun ωe => by
    have hp := Ens.prob_nn ωe.1
    have hh := qExpR_h_bond_nonneg (Ens.state_dens ωe.1) ωe.2.1 (tip ωe.2)
    have hq : 0 ≤ q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
        q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1) := by
      have h1 := q_site_nonneg l (Ens.state_dens ωe.1) ωe.2.1 (hn_sq ωe.1 (blockOf (by omega) (by omega) ωe.2.1))
      have h2 := q_site_nonneg l (Ens.state_dens ωe.1) (tip ωe.2) (hn_sq ωe.1 (blockOf (by omega) (by omega) ωe.2.1))
      linarith only [h1, h2]
    rw [Real.sqrt_mul hp, Real.sqrt_mul hp, Real.sqrt_mul hh]
    have hsq : Real.sqrt (Ens.prob ωe.1) * Real.sqrt (Ens.prob ωe.1) = Ens.prob ωe.1 :=
      Real.mul_self_sqrt hp
    linear_combination Real.sqrt (qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2))) *
      Real.sqrt (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
        q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1)) * hsq
  have hr1 : ∑ ωe : Ω × E l,
      Real.sqrt (Ens.prob ωe.1 * qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2))) ^ 2 =
      Ens.avgExpR (H_R l) := by
    have h1 : ∀ ωe : Ω × E l,
        Real.sqrt (Ens.prob ωe.1 * qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2))) ^ 2 =
        Ens.prob ωe.1 * qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2)) := fun ωe =>
      Real.sq_sqrt (mul_nonneg (Ens.prob_nn ωe.1) (qExpR_h_bond_nonneg (Ens.state_dens ωe.1) _ _))
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    unfold Ensemble.avgExpR
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [← Finset.mul_sum, qExpR_H_R_eq_sum]
  have hr2 : ∑ ωe : Ω × E l,
      Real.sqrt (Ens.prob ωe.1 *
        (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
         q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) ^ 2 ≤ 6 * A_blk := by
    have h1 : ∀ ωe : Ω × E l,
        Real.sqrt (Ens.prob ωe.1 *
          (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
           q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) ^ 2 =
        Ens.prob ωe.1 * (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
          q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1)) := fun ωe =>
      Real.sq_sqrt (mul_nonneg (Ens.prob_nn ωe.1) (by
        have h1 := q_site_nonneg l (Ens.state_dens ωe.1) ωe.2.1 (hn_sq ωe.1 (blockOf (by omega) (by omega) ωe.2.1))
        have h2 := q_site_nonneg l (Ens.state_dens ωe.1) (tip ωe.2) (hn_sq ωe.1 (blockOf (by omega) (by omega) ωe.2.1))
        linarith only [h1, h2]))
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    dsimp only [A_blk]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hsum_q ω) (Ens.prob_nn ω)
  simp_rw [hlhs] at hcs
  rw [hr1] at hcs
  have hHR_nn : 0 ≤ Ens.avgExpR (H_R l) := by
    rw [Ensemble.avgExpR_H_R_eq_sum]
    exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (Ens.prob_nn ω) (qExpR_h_bond_nonneg (Ens.state_dens ω) _ _)
  have hA_nn : 0 ≤ A_blk :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (Ens.prob_nn ω)
      (Finset.sum_nonneg fun Q _ => Finset.sum_nonneg fun z _ =>
        q_site_nonneg l (Ens.state_dens ω) z (hn_sq ω Q))
  have hsq_all : (6 * Real.sqrt 3 * ∑ ωe : Ω × E l, Ens.prob ωe.1 *
      Real.sqrt (qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2)) *
        (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
         q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1)))) ^ 2 ≤
      (26 * Real.sqrt (Ens.avgExpR (H_R l) * A_blk)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (mul_nonneg hHR_nn hA_nn)]
    have hprod : Ens.avgExpR (H_R l) * (∑ ωe : Ω × E l,
        Real.sqrt (Ens.prob ωe.1 *
          (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
           q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) ^ 2) ≤
        Ens.avgExpR (H_R l) * (6 * A_blk) :=
      mul_le_mul_of_nonneg_left hr2 hHR_nn
    nlinarith [mul_nonneg hHR_nn hA_nn]
  have hnn1 : 0 ≤ 6 * Real.sqrt 3 * ∑ ωe : Ω × E l, Ens.prob ωe.1 *
      Real.sqrt (qExpR (Ens.state ωe.1) (h_bond l ωe.2.1 (tip ωe.2)) *
        (q_site l (Ens.state ωe.1) ωe.2.1 (nSite ωe.1 ωe.2.1) +
         q_site l (Ens.state ωe.1) (tip ωe.2) (nSite ωe.1 ωe.2.1))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ωe _ => mul_nonneg (Ens.prob_nn ωe.1) (Real.sqrt_nonneg _))
  have hnn2 : 0 ≤ 26 * Real.sqrt (Ens.avgExpR (H_R l) * A_blk) := by positivity
  exact hS_le.trans (by nlinarith)

noncomputable def M_of (d : ℝ) (s : ℕ) : ℕ := Nat.ceil (((s : ℝ) * Real.sqrt d)⁻¹)

lemma M_of_bounds {d : ℝ} (hd : 0 < d) {s : ℕ} (hs : 1 ≤ s) (hsd : (s : ℝ) * Real.sqrt d ≤ 1) :
    1 ≤ M_of d s ∧
    1 / (M_of d s : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 * d ∧
    (M_of d s : ℝ) ^ 2 ≤ 4 / ((s : ℝ) ^ 2 * d) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hprod_pos : 0 < (s : ℝ) * Real.sqrt d := mul_pos hs_pos hsqd_pos
  have hinv_ge : 1 ≤ ((s : ℝ) * Real.sqrt d)⁻¹ := one_le_inv₀ hprod_pos |>.mpr hsd
  have hM_ge_r : ((s : ℝ) * Real.sqrt d)⁻¹ ≤ (M_of d s : ℝ) := Nat.le_ceil _
  have hM_ge1 : 1 ≤ M_of d s := by
    have h1 : (1 : ℝ) ≤ (M_of d s : ℝ) := hinv_ge.trans hM_ge_r
    exact_mod_cast h1
  have hM_le_r : (M_of d s : ℝ) ≤ 2 * ((s : ℝ) * Real.sqrt d)⁻¹ := by
    have hlt := Nat.ceil_lt_add_one (inv_nonneg.mpr hprod_pos.le)
    change (M_of d s : ℝ) < ((s : ℝ) * Real.sqrt d)⁻¹ + 1 at hlt
    linarith
  have hM_pos : (0 : ℝ) < (M_of d s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_eq : ((s : ℝ) * Real.sqrt d) ^ 2 = (s : ℝ) ^ 2 * d := by
    rw [mul_pow, Real.sq_sqrt hd.le]
  refine ⟨hM_ge1, ?_, ?_⟩
  · have h1 : (1 / (M_of d s : ℝ)) ≤ (s : ℝ) * Real.sqrt d := by
      rw [div_le_iff₀ hM_pos]
      have hm := mul_le_mul_of_nonneg_left hM_ge_r hprod_pos.le
      rwa [mul_inv_cancel₀ hprod_pos.ne'] at hm
    have h2 : (1 / (M_of d s : ℝ)) ^ 2 ≤ ((s : ℝ) * Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, one_pow, hsq_eq] at h2
    exact h2
  · have h2 : (M_of d s : ℝ) ^ 2 ≤ (2 * ((s : ℝ) * Real.sqrt d)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hM_pos.le hM_le_r 2
    rw [mul_pow, inv_pow, hsq_eq] at h2
    exact h2.trans_eq (by ring)

private lemma levelStep_step_E_A_D {l s sPrev : ℕ} {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (hs : 1 ≤ s) (hss : s ≤ sPrev) (hsPrev_le : sPrev ≤ 3 * s)
    (hslP : 8 * sPrev ≤ l + 3) (hsd : (s : ℝ) * Real.sqrt d ≤ 1)
    (h_s_d : 16 ≤ (s : ℝ) ^ 5 * d)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω)
    (nPrevBlock : Ω → BIdx l sPrev → Vec3)
    (hnPrev : ∀ ω Qp, vnormSq (nPrevBlock ω Qp) = 1)
    (hE_prev : Ens.avgExpR (H_R l) ≤ 2 * (V l : ℝ) * d)
    (hA_prev : ∑ ω : Ω, Ens.prob ω * ∑ Qp : BIdx l sPrev,
      ∑ x ∈ blockPlus l sPrev Qp, q_site l (Ens.state ω) x (nPrevBlock ω Qp) ≤
        90000000000 * (V l : ℝ) * (sPrev : ℝ) ^ 2 * d)
    {D_base : ℝ} (hD_base_nn : 0 ≤ D_base)
    (hD_prev : Ens.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (sPrev : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((sPrev : ℝ) ^ 10 * d))
    (h2s : 2 * s ≤ sPrev) :
    let M : ℕ := M_of d s
    let Ens' := levelStep s M Ens
    let nOldSite : Ω → X l → Vec3 := fun ω x =>
      nPrevBlock ω (blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3) x)
    let nNewSite : SeqRec M (levelList l s).length → X l → Vec3 := fun r x =>
      levelN l s M r (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) x)
    (Ens'.avgExpR (H_R l) ≤ Ens.avgExpR (H_R l) + 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d)) ∧
    (∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr * ∑ Q : BIdx l s,
      ((∑ z ∈ blockPlus l s Q, q_site l (Ens'.state ωr) z (levelN l s M ωr.2 Q)) +
       ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) ≤
      90000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d) ∧
    (Ens'.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d)) ∧
    (∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr *
      ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) ≤
      4000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d) := by
  intro M Ens' nOldSite nNewSite
  have hsl : 8 * s ≤ l + 3 := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsPrev_pos : (0 : ℝ) < (sPrev : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rcases M_of_bounds hd hs hsd with ⟨hM1, hMinv2, hM2⟩
  have hs10d2 : (256 : ℝ) ≤ (s : ℝ) ^ 10 * d ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) h_s_d 2
    rw [mul_pow, ← pow_mul] at h1
    norm_num at h1
    exact h1
  have hM2_s6 : (M : ℝ) ^ 2 / (s : ℝ) ^ 6 ≤ (4 / 256 : ℝ) * ((s : ℝ) ^ 2 * d) := by
    have h1 : (M : ℝ) ^ 2 / (s : ℝ) ^ 6 ≤ (4 / ((s : ℝ) ^ 2 * d)) / (s : ℝ) ^ 6 :=
      div_le_div_of_nonneg_right hM2 (by positivity)
    have h2 : (4 / ((s : ℝ) ^ 2 * d)) / (s : ℝ) ^ 6 = 4 / ((s : ℝ) ^ 10 * d ^ 2) * ((s : ℝ) ^ 2 * d) := by
      field_simp [hs_pos.ne', hd.ne']
    rw [h2] at h1
    have h3 : 4 / ((s : ℝ) ^ 10 * d ^ 2) ≤ 4 / 256 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs10d2
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hM2_s8 : (M : ℝ) ^ 2 / (s : ℝ) ^ 8 ≤ 4 / ((s : ℝ) ^ 10 * d) := by
    have h1 : (M : ℝ) ^ 2 / (s : ℝ) ^ 8 ≤ (4 / ((s : ℝ) ^ 2 * d)) / (s : ℝ) ^ 8 :=
      div_le_div_of_nonneg_right hM2 (by positivity)
    exact h1.trans_eq (by field_simp [hs_pos.ne', hd.ne'])
  have h108_le_d : 108 / ((s : ℝ) ^ 10 * d) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    have : (s : ℝ) ^ 10 * d * d = (s : ℝ) ^ 10 * d ^ 2 := by ring
    nlinarith
  have hE_drift : Ens'.avgExpR (H_R l) ≤ Ens.avgExpR (H_R l) + 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
    have hd1 := levelStep_H_R_drift (M := M) hs hsl Ens
    have hle := (le_abs_self _).trans hd1
    have h2 : 27 * (V l : ℝ) * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 ≤ 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
      rw [show 27 * (V l : ℝ) * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 = (27 * (V l : ℝ)) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 8) by ring]
      exact (mul_le_mul_of_nonneg_left hM2_s8 (by positivity)).trans_eq (by ring)
    linarith only [hle, h2]
  set A_cur : ℝ := ∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr * ∑ Q : BIdx l s,
      ((∑ z ∈ blockPlus l s Q, q_site l (Ens'.state ωr) z (levelN l s M ωr.2 Q)) +
       ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a))
  have hA_cur : A_cur ≤ 90000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
    have hfl7 := levelStep_fl7_bound hs hsl hM1 Ens
    have hE_tight : Ens'.avgExpR (H_R l) ≤ (2 + 108 / 256 : ℝ) * (V l : ℝ) * d := by
      have h1 : 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) ≤ (108 / 256 : ℝ) * (V l : ℝ) * d := by
        have h1a : 108 / ((s : ℝ) ^ 10 * d ^ 2) ≤ 108 / 256 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs10d2
        have h1b : 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) =
            (108 / ((s : ℝ) ^ 10 * d ^ 2)) * ((V l : ℝ) * d) := by
          field_simp [hs_pos.ne', hd.ne']
        rw [h1b]
        exact (mul_le_mul_of_nonneg_right h1a (by positivity)).trans_eq (by ring)
      linarith only [hE_drift, hE_prev, h1]
    have hacc_b : 4320 * (V l : ℝ) * (144 / (M : ℝ) ^ 2 + 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) ≤
        1300000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
      have h1 : 144 / (M : ℝ) ^ 2 ≤ 144 * ((s : ℝ) ^ 2 * d) := by
        rw [show 144 / (M : ℝ) ^ 2 = 144 * (1 / (M : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hMinv2 (by norm_num)
      have h2 : 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 ≤ 153 * ((s : ℝ) ^ 2 * d) := by
        rw [show 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 = 9792 * ((M : ℝ) ^ 2 / (s : ℝ) ^ 6) by ring]
        exact (mul_le_mul_of_nonneg_left hM2_s6 (by norm_num)).trans_eq (by ring)
      have h3 : 144 / (M : ℝ) ^ 2 + 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 ≤ 297 * ((s : ℝ) ^ 2 * d) := by linarith only [h1, h2]
      have hm := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4320 * (V l : ℝ))
      have hsd2_nn : 0 ≤ (V l : ℝ) * (s : ℝ) ^ 2 * d := by positivity
      linarith only [hm, hsd2_nn]
    have hHR_b : 35000000000 * (s : ℝ) ^ 2 * Ens'.avgExpR (H_R l) ≤
        (35000000000 * (2 + 108 / 256 : ℝ)) * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
      have hm := mul_le_mul_of_nonneg_left hE_tight (by positivity : (0 : ℝ) ≤ 35000000000 * (s : ℝ) ^ 2)
      exact hm.trans_eq (by ring)
    have hVsd_nn : 0 ≤ (V l : ℝ) * (s : ℝ) ^ 2 * d := by positivity
    change A_cur ≤ _ at hfl7
    linarith only [hfl7, hacc_b, hHR_b, hVsd_nn]
  have hA_prev_s : ∑ ω : Ω, Ens.prob ω * ∑ Qp : BIdx l sPrev,
      ∑ x ∈ blockPlus l sPrev Qp, q_site l (Ens.state ω) x (nPrevBlock ω Qp) ≤
      810000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
    have hs3 : (sPrev : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hsPrev_le
    have hs3_sq : (sPrev : ℝ) ^ 2 ≤ 9 * (s : ℝ) ^ 2 := by nlinarith
    exact hA_prev.trans (by
      have hm := mul_le_mul_of_nonneg_left hs3_sq (by positivity : (0 : ℝ) ≤ 90000000000 * (V l : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right hm hd.le
      linarith only [hm2])
  have hfl8 := levelStep_fl8_bound hs hss hslP hM1 Ens nPrevBlock hnPrev
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h136_bd : (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) ≤
      5 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
    have h1 : 136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 ≤ 5 * ((s : ℝ) ^ 2 * d) := by
      rw [show 136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 =
        (136 * Real.sqrt 3) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 6) by ring]
      have hm := mul_le_mul (by linarith only [hsqrt3_le] : 136 * Real.sqrt 3 ≤ 272) hM2_s6 (by positivity) (by norm_num)
      have hsd_nn : 0 ≤ (s : ℝ) ^ 2 * d := by positivity
      linarith only [hm, hsd_nn]
    exact (mul_le_mul_of_nonneg_left h1 hV_pos.le).trans_eq (by ring)
  have hD_cur : Ens'.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
    let parent : BIdx l s → BIdx l sPrev := fun Q =>
      blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3)
        (blockRep hs (by omega : s ≤ l + 3) Q)
    let predQ : Ω → BIdx l s → Vec3 := fun ω Q => nPrevBlock ω (parent Q)
    have hpred := levelStep_relEnt_pred hs hM1 β Ens predQ
    have hsum_y_le : ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
        Ens'.prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
        8000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d / (s : ℝ) ^ 3 := by
      have hcard_mul : (s : ℝ) ^ 3 * ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
          Ens'.prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
          ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
            Ens'.prob ωr * ((block l s Q).card : ℝ) *
              vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ωr _ => ?_
        have hcg : (s : ℝ) ^ 3 ≤ ((block l s Q).card : ℝ) := by
          exact_mod_cast block_card_ge (by omega) (by omega) Q
        have hnn : 0 ≤ Ens'.prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) :=
          mul_nonneg (Ens'.prob_nn ωr) (vnormSq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hcg hnn
        linarith only [hm]
      have hpart2 : ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
          Ens'.prob ωr * ((block l s Q).card : ℝ) *
            vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
          8000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
        have h2 := hfl8.2
        change ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
            Ens'.prob ωr * ((block l s Q).card : ℝ) *
              vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤ _ at h2
        have hVsd_nn : 0 ≤ (V l : ℝ) * (s : ℝ) ^ 2 * d := by positivity
        linarith only [h2, hA_cur, hA_prev_s, h136_bd, hVsd_nn]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) ^ 3)]
      linarith only [hcard_mul, hpart2]
    have hM2_term : (M : ℝ) ^ 2 * ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
        Ens'.prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
        32000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 := by
      have hsum_nn : 0 ≤ ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
          Ens'.prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) :=
        Finset.sum_nonneg fun Q _ => Finset.sum_nonneg fun ωr _ =>
          mul_nonneg (Ens'.prob_nn ωr) (vnormSq_nonneg _)
      have hm := mul_le_mul hM2 hsum_y_le hsum_nn (by positivity)
      exact hm.trans_eq (by field_simp [hs_pos.ne', hd.ne']; ring)
    have hlog10 : Real.log 10 ≤ 10 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
      linarith only [h]
    have h2s_r : 2 * (s : ℝ) ≤ (sPrev : ℝ) := by exact_mod_cast h2s
    have hpow3 : 2 * (s : ℝ) ^ 3 ≤ (sPrev : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) h2s_r 3
      rw [mul_pow] at h
      have hp := pow_pos hs_pos 3
      linarith only [h, hp]
    have hpow10 : 2 * (s : ℝ) ^ 10 ≤ (sPrev : ℝ) ^ 10 := by
      have h := pow_le_pow_left₀ (by positivity) h2s_r 10
      rw [mul_pow] at h
      have hp := pow_pos hs_pos 10
      linarith only [h, hp]
    have h3div : 70000000000000 * (V l : ℝ) / (sPrev : ℝ) ^ 3 ≤
        35000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hsPrev_pos 3) (pow_pos hs_pos 3)]
      calc 70000000000000 * (V l : ℝ) * (s : ℝ) ^ 3
          = (35000000000000 * (V l : ℝ)) * (2 * (s : ℝ) ^ 3) := by ring
        _ ≤ (35000000000000 * (V l : ℝ)) * (sPrev : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow3 (by positivity)
        _ = 35000000000000 * (V l : ℝ) * (sPrev : ℝ) ^ 3 := by ring
    have h10div : 216 * β * (V l : ℝ) / ((sPrev : ℝ) ^ 10 * d) ≤
        108 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hsPrev_pos 10) hd) (mul_pos (pow_pos hs_pos 10) hd)]
      calc 216 * β * (V l : ℝ) * ((s : ℝ) ^ 10 * d)
          = (108 * β * (V l : ℝ) * d) * (2 * (s : ℝ) ^ 10) := by ring
        _ ≤ (108 * β * (V l : ℝ) * d) * (sPrev : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_left hpow10 (by positivity)
        _ = 108 * β * (V l : ℝ) * ((sPrev : ℝ) ^ 10 * d) := by ring
    have hβE : β * (Ens'.avgExpR (H_R l) - Ens.avgExpR (H_R l)) ≤
        108 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
      have hm := mul_le_mul_of_nonneg_left (show Ens'.avgExpR (H_R l) - Ens.avgExpR (H_R l) ≤
        108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) by linarith only [hE_drift]) hβ.le
      exact hm.trans_eq (by ring)
    have hlog_term : 3 * ((V l : ℝ) / (s : ℝ) ^ 3) * Real.log 10 ≤ 30 * (V l : ℝ) / (s : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hlog10 (by positivity : (0 : ℝ) ≤ 3 * ((V l : ℝ) / (s : ℝ) ^ 3))
      exact hm.trans_eq (by ring)
    have hVs3_nn : 0 ≤ (V l : ℝ) / (s : ℝ) ^ 3 := by positivity
    have hcomb : 30 * (V l : ℝ) / (s : ℝ) ^ 3 + 35000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
        32000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 ≤ 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 := by
      rw [show 30 * (V l : ℝ) / (s : ℝ) ^ 3 + 35000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
          32000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 = 67000000000030 * ((V l : ℝ) / (s : ℝ) ^ 3) by ring,
        show 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 = 70000000000000 * ((V l : ℝ) / (s : ℝ) ^ 3) by ring]
      linarith only [hVs3_nn]
    have h10comb : 108 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) +
        108 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) = 216 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by ring
    change Ens'.avgRelEnt β ≤ _ at hpred
    linarith only [hpred, hD_prev, h3div, h10div, hβE, hlog_term, hM2_term, hcomb, h10comb]
  have hdiff_site : ∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr *
      ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) ≤
      4000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
    have h1_fl8 := hfl8.1
    change ∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr *
        ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) ≤ _ at h1_fl8
    have hVsd_nn : 0 ≤ (V l : ℝ) * (s : ℝ) ^ 2 * d := by positivity
    linarith only [h1_fl8, hA_cur, hA_prev_s, h136_bd, hVsd_nn]
  exact ⟨hE_drift, hA_cur, hD_cur, hdiff_site⟩

private lemma levelStep_step_Z_partB {l s : ℕ} {d : ℝ}
    (hd : 0 < d) (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    (hsd : (s : ℝ) * Real.sqrt d ≤ 1) (h_s_d : 16 ≤ (s : ℝ) ^ 5 * d)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω)
    (hE_prev : Ens.avgExpR (H_R l) ≤ 2 * (V l : ℝ) * d) :
    let M : ℕ := M_of d s
    let Ens' := levelStep s M Ens
    ∑ ω : Ω, ∑ e : E l, vnorm (fun c =>
        (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
        Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) ≤
      100000 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) +
      25000 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) := by
  intro M Ens'
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rcases M_of_bounds hd hs hsd with ⟨_, _, hM2⟩
  have hs10d2 : (256 : ℝ) ≤ (s : ℝ) ^ 10 * d ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) h_s_d 2
    rw [mul_pow, ← pow_mul] at h1; norm_num at h1; exact h1
  have hM2_s8 : (M : ℝ) ^ 2 / (s : ℝ) ^ 8 ≤ 4 / ((s : ℝ) ^ 10 * d) := by
    have h1 : (M : ℝ) ^ 2 / (s : ℝ) ^ 8 ≤ (4 / ((s : ℝ) ^ 2 * d)) / (s : ℝ) ^ 8 :=
      div_le_div_of_nonneg_right hM2 (by positivity)
    exact h1.trans_eq (by field_simp [hs_pos.ne', hd.ne'])
  have h108_le_d : 108 / ((s : ℝ) ^ 10 * d) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    have : (s : ℝ) ^ 10 * d * d = (s : ℝ) ^ 10 * d ^ 2 := by ring
    nlinarith only [hs10d2, this]
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  have hptB : ∀ ω : Ω, ∀ e : E l,
      vnorm (fun c =>
        (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
        Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) ≤
      2 * Ens.prob ω * (4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
        1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) := fun ω e => by
    have hnn : 0 ≤ Ens.prob ω * (4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
      1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) := mul_nonneg (Ens.prob_nn ω) (by positivity)
    have hv := vnorm_le_of_coord_le _ hnn
      (fun c => levelStep_cond_J_bond_drift (M := M) hs hsl Ens ω e c)
    have hmul := mul_le_mul_of_nonneg_left hsqrt3_le hnn
    linarith only [hv, hmul]
  have hsumB := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
    Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hptB ω e
  have hcardE : (Fintype.card (E l) : ℝ) = 3 * (V l : ℝ) := by
    unfold E; rw [Fintype.card_prod, card_X, Fintype.card_fin]; push_cast; ring
  have hcsB : ∑ ω : Ω, ∑ e : E l, Ens.prob ω *
      Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) ≤
      3 * (V l : ℝ) * Real.sqrt d := by
    set S_B : ℝ := ∑ p : Ω × E l, Ens.prob p.1 *
      Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)
    have hSB_eq : ∑ ω : Ω, ∑ e : E l, Ens.prob ω *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) = S_B :=
      (Fintype.sum_prod_type (fun p : Ω × E l => Ens.prob p.1 *
        Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8))).symm
    rw [hSB_eq]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × E l))
      (fun p => Real.sqrt (Ens.prob p.1))
      (fun p => Real.sqrt (Ens.prob p.1) *
        Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8))
    have hl1 : ∀ p : Ω × E l,
        Real.sqrt (Ens.prob p.1) * (Real.sqrt (Ens.prob p.1) *
          Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) =
        Ens.prob p.1 * Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) +
          9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (Ens.prob_nn p.1)]
    have hr1 : ∑ p : Ω × E l, Real.sqrt (Ens.prob p.1) ^ 2 = 3 * (V l : ℝ) := by
      simp_rw [Real.sq_sqrt (Ens.prob_nn _)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Ens.prob_sum, mul_one, hcardE]
    have hr2 : ∑ p : Ω × E l, (Real.sqrt (Ens.prob p.1) *
        Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) ^ 2 ≤
        3 * (V l : ℝ) * d := by
      have h1 : ∀ p : Ω × E l, (Real.sqrt (Ens.prob p.1) *
          Real.sqrt (qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) ^ 2 =
          Ens.prob p.1 * qExpR (Ens.state p.1) (h_bond l p.2.1 (tip p.2)) +
          Ens.prob p.1 * (9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) := fun p => by
        rw [mul_pow, Real.sq_sqrt (Ens.prob_nn p.1),
          Real.sq_sqrt (by linarith only [qExpR_h_bond_nonneg (Ens.state_dens p.1) p.2.1 (tip p.2),
            show (0 : ℝ) ≤ 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 by positivity]), mul_add]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsum_h : ∑ ω : Ω, ∑ e : E l, Ens.prob ω * qExpR (Ens.state ω) (h_bond l e.1 (tip e)) =
          Ens.avgExpR (H_R l) := by
        unfold Ensemble.avgExpR
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum, qExpR_H_R_eq_sum]
      have hsum_c : ∑ ω : Ω, ∑ _e : E l, Ens.prob ω * (9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) =
          27 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 8) := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul, Ens.prob_sum, one_mul, hcardE]; ring
      rw [hsum_h, hsum_c]
      have h9 : 27 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 8) ≤ (V l : ℝ) * d := by
        have h1 := mul_le_mul_of_nonneg_left hM2_s8 (by positivity : (0 : ℝ) ≤ 27 * (V l : ℝ))
        have h2 : 27 * (V l : ℝ) * (4 / ((s : ℝ) ^ 10 * d)) = (V l : ℝ) * (108 / ((s : ℝ) ^ 10 * d)) := by ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h108_le_d hV_pos.le)
      linarith only [hE_prev, h9]
    simp_rw [hl1] at hcs1
    rw [hr1] at hcs1
    have hsq_le : S_B ^ 2 ≤ (3 * (V l : ℝ) * Real.sqrt d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd.le]
      have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ 3 * (V l : ℝ))
      have hrew : 3 * (V l : ℝ) * (3 * (V l : ℝ) * d) = (3 * (V l : ℝ)) ^ 2 * d := by ring
      linarith only [hcs1, hm, hrew]
    have hnn1 : 0 ≤ S_B :=
      Finset.sum_nonneg fun p _ => mul_nonneg (Ens.prob_nn p.1) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ 3 * (V l : ℝ) * Real.sqrt d := by positivity
    nlinarith only [hsq_le, hnn1, hnn2]
  have hrhs_eq : ∑ ω : Ω, ∑ e : E l,
      2 * Ens.prob ω * (4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
        1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) =
      (8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) *
        (∑ ω : Ω, ∑ e : E l, Ens.prob ω *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) +
      6174 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 7) := by
    have h1 : ∀ ω : Ω, ∀ e : E l,
        2 * Ens.prob ω * (4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
            Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
          1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) =
        (8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) * (Ens.prob ω *
            Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) +
        Ens.prob ω * (2058 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) := fun ω e => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    calc ∑ ω : Ω, Ens.prob ω * ∑ _e : E l, (2058 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7)
        = ∑ ω : Ω, Ens.prob ω * ((3 * (V l : ℝ)) * (2058 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7)) := by
          refine Finset.sum_congr rfl fun ω _ => congrArg (Ens.prob ω * ·) ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE]
      _ = (∑ ω : Ω, Ens.prob ω) * (6174 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 7)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ = 6174 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 7) := by rw [Ens.prob_sum, one_mul]
  rw [hrhs_eq] at hsumB
  have ht1 : (8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) *
      (∑ ω : Ω, ∑ e : E l, Ens.prob ω *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) ≤
      100000 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) := by
    have h1 := mul_le_mul_of_nonneg_left hcsB (by positivity : (0 : ℝ) ≤ 8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)
    have h2 : 8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 * (3 * (V l : ℝ) * Real.sqrt d) ≤
        98784 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) := by
      have hm := mul_le_mul_of_nonneg_right hM2 (by positivity : (0 : ℝ) ≤ 24696 * (V l : ℝ) * Real.sqrt d / (s : ℝ) ^ 6)
      have hl : (M : ℝ) ^ 2 * (24696 * (V l : ℝ) * Real.sqrt d / (s : ℝ) ^ 6) =
          8232 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 * (3 * (V l : ℝ) * Real.sqrt d) := by ring
      have hsqd_div : Real.sqrt d / d = (Real.sqrt d)⁻¹ := by
        rw [div_eq_iff hd.ne']
        calc Real.sqrt d = (Real.sqrt d)⁻¹ * (Real.sqrt d * Real.sqrt d) := by
              rw [← mul_assoc, inv_mul_cancel₀ hsqd_pos.ne', one_mul]
          _ = (Real.sqrt d)⁻¹ * d := by rw [Real.mul_self_sqrt hd.le]
      have hr : 4 / ((s : ℝ) ^ 2 * d) * (24696 * (V l : ℝ) * Real.sqrt d / (s : ℝ) ^ 6) =
          98784 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) := by
        calc 4 / ((s : ℝ) ^ 2 * d) * (24696 * (V l : ℝ) * Real.sqrt d / (s : ℝ) ^ 6)
            = (98784 * (V l : ℝ) / (s : ℝ) ^ 8) * (Real.sqrt d / d) := by ring
          _ = (98784 * (V l : ℝ) / (s : ℝ) ^ 8) * (Real.sqrt d)⁻¹ := by rw [hsqd_div]
          _ = 98784 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) := by ring
      rw [hl, hr] at hm
      exact hm
    have hnn : 0 ≤ (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) := by positivity
    have hrew : 98784 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) =
        98784 * ((V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d)) := by ring
    have hrew2 : 100000 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) =
        100000 * ((V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d)) := by ring
    linarith only [h1, h2, hnn, hrew, hrew2]
  have ht2 : 6174 * (V l : ℝ) * ((M : ℝ) ^ 2 / (s : ℝ) ^ 7) ≤
      25000 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) := by
    have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM2 (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 7))
      (by positivity : (0 : ℝ) ≤ 6174 * (V l : ℝ))
    have hr : 6174 * (V l : ℝ) * (4 / ((s : ℝ) ^ 2 * d) / (s : ℝ) ^ 7) =
        24696 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) := by ring
    rw [hr] at hm
    have hnn : 0 ≤ (V l : ℝ) / ((s : ℝ) ^ 9 * d) := by positivity
    have hrew : 24696 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) = 24696 * ((V l : ℝ) / ((s : ℝ) ^ 9 * d)) := by ring
    have hrew2 : 25000 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) = 25000 * ((V l : ℝ) / ((s : ℝ) ^ 9 * d)) := by ring
    linarith only [hm, hnn, hrew, hrew2]
  linarith only [hsumB, ht1, ht2]

lemma levelStep_Z_telescoping_step {l s sPrev : ℕ} {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (hs : 1 ≤ s) (hss : s ≤ sPrev) (hsPrev_le : sPrev ≤ 3 * s)
    (hslP : 8 * sPrev ≤ l + 3) (hsd : (s : ℝ) * Real.sqrt d ≤ 1)
    (h_s_d : 16 ≤ (s : ℝ) ^ 5 * d)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω)
    (nPrevBlock : Ω → BIdx l sPrev → Vec3)
    (hnPrev : ∀ ω Qp, vnormSq (nPrevBlock ω Qp) = 1)
    (hE_prev : Ens.avgExpR (H_R l) ≤ 2 * (V l : ℝ) * d)
    (hA_prev : ∑ ω : Ω, Ens.prob ω * ∑ Qp : BIdx l sPrev,
      ∑ x ∈ blockPlus l sPrev Qp, q_site l (Ens.state ω) x (nPrevBlock ω Qp) ≤
        90000000000 * (V l : ℝ) * (sPrev : ℝ) ^ 2 * d)
    {D_base : ℝ} (hD_base_nn : 0 ≤ D_base)
    (hD_prev : Ens.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (sPrev : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((sPrev : ℝ) ^ 10 * d))
    (h2s : 2 * s ≤ sPrev) :
    let M : ℕ := M_of d s
    let Ens' := levelStep s M Ens
    let nOldSite : Ω → X l → Vec3 := fun ω x =>
      nPrevBlock ω (blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3) x)
    let nNewSite : SeqRec M (levelList l s).length → X l → Vec3 := fun r x =>
      levelN l s M r (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) x)
    (Ens'.avgExpR (H_R l) ≤ Ens.avgExpR (H_R l) + 108 * (V l : ℝ) / ((s : ℝ) ^ 10 * d)) ∧
    (∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr * ∑ Q : BIdx l s,
      ((∑ z ∈ blockPlus l s Q, q_site l (Ens'.state ωr) z (levelN l s M ωr.2 Q)) +
       ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) ≤
      90000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d) ∧
    (Ens'.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d)) ∧
    (∑ ω : Ω, ∑ e : E l, vnorm (fun a =>
      (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
        vcross (nNewSite r e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
      Ens.prob ω * vcross (nOldSite ω e.1) (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) ≤
      7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
      63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ) +
      105000000 * (V l : ℝ) / (s : ℝ) ^ 4 +
      100000 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) +
      25000 * (V l : ℝ) / ((s : ℝ) ^ 9 * d)) := by
  intro M Ens' nOldSite nNewSite
  have hsl : 8 * s ≤ l + 3 := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
  rcases levelStep_step_E_A_D hβ hd hs hss hsPrev_le hslP hsd h_s_d Ens nPrevBlock hnPrev
      hE_prev hA_prev hD_base_nn hD_prev h2s with ⟨hE_drift, hA_cur, hD_cur, hdiff_site⟩
  have hZ_step : ∑ ω : Ω, ∑ e : E l, vnorm (fun a =>
      (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
        vcross (nNewSite r e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
      Ens.prob ω * vcross (nOldSite ω e.1) (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) ≤
      7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
      63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ) +
      105000000 * (V l : ℝ) / (s : ℝ) ^ 4 +
      100000 * (V l : ℝ) / ((s : ℝ) ^ 8 * Real.sqrt d) +
      25000 * (V l : ℝ) / ((s : ℝ) ^ 9 * d) := by
    have hsplit_pt : ∀ ω : Ω, ∀ e : E l,
        vnorm (fun a =>
          (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
            vcross (nNewSite r e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
          Ens.prob ω * vcross (nOldSite ω e.1) (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) ≤
        (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          vnorm (fun a => nNewSite r e.1 a - nOldSite ω e.1 a) *
          vnorm (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c))) +
        vnorm (fun c =>
          (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
            qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
          Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) := fun ω e => by
      let u1 : Vec3 := fun a => ∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
        vcross (fun c => nNewSite r e.1 c - nOldSite ω e.1 c)
          (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a
      let u2 : Vec3 := vcross (nOldSite ω e.1) (fun c =>
        (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
        Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c))
      have heq : (fun a =>
          (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
            vcross (nNewSite r e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
          Ens.prob ω * vcross (nOldSite ω e.1) (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) =
          fun a => u1 a + u2 a := by
        funext a
        dsimp only [u1, u2]
        rw [← vcross_sub_right, vcross_sum_right, ← vcross_smul_right]
        have hsum_eq : ∑ r : SeqRec M (levelList l s).length,
            vcross (nOldSite ω e.1) (fun c => Ens'.prob (ω, r) *
              qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a =
            ∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
              vcross (nOldSite ω e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a :=
          Finset.sum_congr rfl fun r _ => (vcross_smul_right _ _ _ a).symm
        rw [hsum_eq]
        have hsub : ∀ r : SeqRec M (levelList l s).length,
            Ens'.prob (ω, r) * vcross (fun c => nNewSite r e.1 c - nOldSite ω e.1 c)
              (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a =
            Ens'.prob (ω, r) * vcross (nNewSite r e.1)
              (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a -
            Ens'.prob (ω, r) * vcross (nOldSite ω e.1)
              (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a := fun r => by
          rw [← vcross_sub_left]; ring
        simp_rw [hsub, Finset.sum_sub_distrib]
        ring
      rw [heq]
      have htri := vnorm_add_le u1 u2
      have hu1 : vnorm u1 ≤ ∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          vnorm (fun a => nNewSite r e.1 a - nOldSite ω e.1 a) *
          vnorm (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) := by
        refine (vnorm_finset_sum_le Finset.univ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [vnorm_smul_vec, abs_of_nonneg (Ens'.prob_nn (ω, r)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (vnorm_vcross_le _ _) (Ens'.prob_nn (ω, r))
      have hu2 : vnorm u2 ≤ vnorm (fun c =>
          (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
            qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
          Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) := by
        have hv1 : vnorm (nOldSite ω e.1) = 1 := by
          unfold vnorm; rw [hnPrev ω _, Real.sqrt_one]
        exact (vnorm_vcross_le _ _).trans_eq (by rw [hv1, one_mul])
      linarith
    have hsum_split : ∑ ω : Ω, ∑ e : E l, vnorm (fun a =>
        (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
          vcross (nNewSite r e.1) (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
        Ens.prob ω * vcross (nOldSite ω e.1) (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) ≤
        (∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ e : E l, Ens'.prob ωr *
          vnorm (fun a => nNewSite ωr.2 e.1 a - nOldSite ωr.1 e.1 a) *
          vnorm (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c))) +
        (∑ ω : Ω, ∑ e : E l, vnorm (fun c =>
          (∑ r : SeqRec M (levelList l s).length, Ens'.prob (ω, r) *
            qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) -
          Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c))) := by
      refine (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun e _ => hsplit_pt ω e).trans ?_
      simp_rw [Finset.sum_add_distrib]
      refine le_of_eq (congrArg (· + _) ?_)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun ω _ => Finset.sum_comm
    have hpartA : ∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ e : E l, Ens'.prob ωr *
        vnorm (fun a => nNewSite ωr.2 e.1 a - nOldSite ωr.1 e.1 a) *
        vnorm (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) ≤
        7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
        63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ) +
        105000000 * (V l : ℝ) / (s : ℝ) ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Ω × SeqRec M (levelList l s).length) × E l))
        (fun p => Real.sqrt (Ens'.prob p.1) * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a))
        (fun p => Real.sqrt (Ens'.prob p.1) * vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c)))
      have hl : ∀ p : (Ω × SeqRec M (levelList l s).length) × E l,
          (Real.sqrt (Ens'.prob p.1) * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a)) *
          (Real.sqrt (Ens'.prob p.1) * vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c))) =
          Ens'.prob p.1 * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a) *
          vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c)) := fun p => by
        have hsq := Real.mul_self_sqrt (Ens'.prob_nn p.1)
        linear_combination vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a) *
          vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c)) * hsq
      have hr1 : ∑ p : (Ω × SeqRec M (levelList l s).length) × E l,
          (Real.sqrt (Ens'.prob p.1) * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a)) ^ 2 ≤
          12000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d := by
        have h1 : ∀ p : (Ω × SeqRec M (levelList l s).length) × E l,
            (Real.sqrt (Ens'.prob p.1) * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a)) ^ 2 =
            Ens'.prob p.1 * vnormSq (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a) := fun p => by
          rw [mul_pow, Real.sq_sqrt (Ens'.prob_nn p.1), vnorm_sq]
        simp_rw [h1]
        rw [Fintype.sum_prod_type]
        have h3x : ∀ ωr : Ω × SeqRec M (levelList l s).length,
            ∑ e : E l, Ens'.prob ωr * vnormSq (fun a => nNewSite ωr.2 e.1 a - nOldSite ωr.1 e.1 a) =
            3 * (Ens'.prob ωr * ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a)) := fun ωr => by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          have hfin3 : ∀ x : X l,
              ∑ _i : Fin 3, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) =
              3 * vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) := fun x => by
            rw [Fin.sum_univ_three]; ring
          simp_rw [hfin3, ← Finset.mul_sum]; ring
        simp_rw [h3x, ← Finset.mul_sum]
        linarith only [hdiff_site]
      have hr2 : ∑ p : (Ω × SeqRec M (levelList l s).length) × E l,
          (Real.sqrt (Ens'.prob p.1) * vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 ≤
          4 * (Ens'.avgRelEnt β / β) := by
        have h1 : ∀ p : (Ω × SeqRec M (levelList l s).length) × E l,
            (Real.sqrt (Ens'.prob p.1) * vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 =
            Ens'.prob p.1 * ∑ c : Fin 3, qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c) ^ 2 := fun p => by
          rw [mul_pow, Real.sq_sqrt (Ens'.prob_nn p.1), vnorm_sq]
          unfold vnormSq vdot
          exact congrArg (Ens'.prob p.1 * ·) (Finset.sum_congr rfl fun c _ => (sq _).symm)
        simp_rw [h1]
        rw [Fintype.sum_prod_type]
        calc ∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ e : E l,
              Ens'.prob ωr * ∑ c : Fin 3, qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c) ^ 2
            = ∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr *
                ∑ e : E l, ∑ c : Fin 3, qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c) ^ 2 :=
              Finset.sum_congr rfl fun ωr _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ ωr : Ω × SeqRec M (levelList l s).length, Ens'.prob ωr *
                (4 * (relEntGibbs (Ens'.state_dens ωr).hermitian (H_R_herm l) β / β)) :=
              Finset.sum_le_sum fun ωr _ => mul_le_mul_of_nonneg_left
                (current_l2_bound l (Ens'.state_dens ωr) hβ) (Ens'.prob_nn ωr)
          _ = 4 * (Ens'.avgRelEnt β / β) := by
              unfold Ensemble.avgRelEnt; rw [Finset.sum_div, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ωr _ => by ring
      simp_rw [hl] at hcs
      set S_A : ℝ := ∑ p : (Ω × SeqRec M (levelList l s).length) × E l,
        Ens'.prob p.1 * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a) *
        vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c))
      have hS_A_eq : ∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ e : E l, Ens'.prob ωr *
          vnorm (fun a => nNewSite ωr.2 e.1 a - nOldSite ωr.1 e.1 a) *
          vnorm (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) = S_A :=
        (Fintype.sum_prod_type (fun p : (Ω × SeqRec M (levelList l s).length) × E l =>
          Ens'.prob p.1 * vnorm (fun a => nNewSite p.1.2 p.2.1 a - nOldSite p.1.1 p.2.1 a) *
          vnorm (fun c => qExpR (Ens'.state p.1) (J_bond l p.2.1 (tip p.2) c)))).symm
      rw [hS_A_eq]
      have hS_A_nn : 0 ≤ S_A := Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (Ens'.prob_nn p.1) (vnorm_nonneg _)) (vnorm_nonneg _)
      have hD'_div : Ens'.avgRelEnt β / β ≤
          D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
          216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d) := by
        have h1 := div_le_div_of_nonneg_right hD_cur hβ.le
        exact h1.trans_eq (by field_simp [hβ.ne', hs_pos.ne', hd.ne'])
      have hsq_S : S_A ^ 2 ≤
          49000000000000 * ((s : ℝ) ^ 2 * d) * ((V l : ℝ) *
            (D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
              216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d))) := by
        have hprod := mul_le_mul hr1 (hr2.trans (mul_le_mul_of_nonneg_left hD'_div (by norm_num)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have hrew : (12000000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d) *
            (4 * (D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
              216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d))) =
            48000000000000 * ((s : ℝ) ^ 2 * d) * ((V l : ℝ) *
              (D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
                216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d))) := by ring
        have hnn : 0 ≤ ((s : ℝ) ^ 2 * d) * ((V l : ℝ) *
            (D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
              216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d))) := by positivity
        linarith only [hcs, hprod, hrew, hnn]
      have hS_le_sqrt : S_A ≤ 7000000 * (s : ℝ) * Real.sqrt d *
          Real.sqrt ((V l : ℝ) * D_base / β +
            70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) +
            216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) := by
        have hsq_eq : (7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt ((V l : ℝ) * D_base / β +
              70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) +
              216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d))) ^ 2 =
            49000000000000 * ((s : ℝ) ^ 2 * d) * ((V l : ℝ) *
              (D_base / β + 70000000000000 * (V l : ℝ) / (β * (s : ℝ) ^ 3) +
                216 * (V l : ℝ) / ((s : ℝ) ^ 10 * d))) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le,
            Real.sq_sqrt (by positivity)]
          ring
        have hr_nn : 0 ≤ 7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt ((V l : ℝ) * D_base / β +
              70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) +
              216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) := by positivity
        nlinarith only [hsq_S, hsq_eq, hS_A_nn, hr_nn]
      have hsqrt_add_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
        intro x y hx hy
        have hsq : Real.sqrt (x + y) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hx, hy]),
            show (Real.sqrt x + Real.sqrt y) ^ 2 = Real.sqrt x ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) + Real.sqrt y ^ 2 by ring,
            Real.sq_sqrt hx, Real.sq_sqrt hy]
          have hm : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          linarith only [hm]
        have hnn1 : 0 ≤ Real.sqrt (x + y) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt x + Real.sqrt y := by linarith only [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
        nlinarith only [hsq, hnn1, hnn2]
      have hsqrt_split : Real.sqrt ((V l : ℝ) * D_base / β +
            70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) +
            216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) ≤
          Real.sqrt ((V l : ℝ) * D_base / β) +
          Real.sqrt (70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3)) +
          Real.sqrt (216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) := by
        have h1 := hsqrt_add_le
          (show 0 ≤ (V l : ℝ) * D_base / β + 70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) by positivity)
          (show 0 ≤ 216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d) by positivity)
        have h2 := hsqrt_add_le
          (show 0 ≤ (V l : ℝ) * D_base / β by positivity)
          (show 0 ≤ 70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3) by positivity)
        linarith only [h1, h2]
      have ht2 : 7000000 * (s : ℝ) * Real.sqrt d *
          Real.sqrt (70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3)) ≤
          63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ) := by
        have hsq : (7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt (70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3))) ^ 2 ≤
            (63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), Real.sq_sqrt hs_pos.le]
          field_simp [hβ.ne', hs_pos.ne']
          have hnn : 0 ≤ d * (V l : ℝ) ^ 2 := by positivity
          nlinarith only [hnn]
        have h1 : 0 ≤ 7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt (70000000000000 * (V l : ℝ) ^ 2 / (β * (s : ℝ) ^ 3)) := by positivity
        have h2 : 0 ≤ 63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s : ℝ) := by positivity
        nlinarith only [hsq, h1, h2]
      have ht3 : 7000000 * (s : ℝ) * Real.sqrt d *
          Real.sqrt (216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) ≤
          105000000 * (V l : ℝ) / (s : ℝ) ^ 4 := by
        have hsq : (7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt (216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d))) ^ 2 ≤
            (105000000 * (V l : ℝ) / (s : ℝ) ^ 4) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
            Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)]
          field_simp [hs_pos.ne', hd.ne']
          have hnn : 0 ≤ (V l : ℝ) ^ 2 := by positivity
          nlinarith only [hnn]
        have h1 : 0 ≤ 7000000 * (s : ℝ) * Real.sqrt d *
            Real.sqrt (216 * (V l : ℝ) ^ 2 / ((s : ℝ) ^ 10 * d)) := by positivity
        have h2 : 0 ≤ 105000000 * (V l : ℝ) / (s : ℝ) ^ 4 := by positivity
        nlinarith only [hsq, h1, h2]
      have hm := mul_le_mul_of_nonneg_left hsqrt_split
        (by positivity : (0 : ℝ) ≤ 7000000 * (s : ℝ) * Real.sqrt d)
      linarith only [hS_le_sqrt, hm, ht2, ht3]
    have hpartB := levelStep_step_Z_partB hd hs hsl hsd h_s_d Ens hE_prev
    linarith only [hsum_split, hpartA, hpartB]
  exact ⟨hE_drift, hA_cur, hD_cur, hZ_step⟩

end MultiscaleGrad

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
