import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TwistBounds
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorTrace
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.DiscreteFourier

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section HelixUpper

def e3Vec : Vec3 := fun a => if a = 2 then 1 else 0

def helixCE : ℝ := 200

def helixCS : ℝ := 7000

def axisVec (k : Fin 3) (φ : ℝ) : Fin 3 → ℝ := fun a => if a = k then φ else 0

lemma hu_e3Vec_sq : ∑ a : Fin 3, e3Vec a ^ 2 = 1 := by
  simp [Fin.sum_univ_three, e3Vec]

lemma hu_card_X_eq_V (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

lemma hu_qExp_smul {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    qExp ρ (c • A) = c * qExp ρ A := by
  unfold qExp; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma hu_qExp_add {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExp ρ (A + B) = qExp ρ A + qExp ρ B := by
  unfold qExp; rw [Matrix.mul_add, Matrix.trace_add]

lemma hu_qExp_sub {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExp ρ (A - B) = qExp ρ A - qExp ρ B := by
  unfold qExp; rw [Matrix.mul_sub, Matrix.trace_sub]

lemma hu_qExp_sum {n ι : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (s : Finset ι)
    (f : ι → Matrix n n ℂ) : qExp ρ (∑ i ∈ s, f i) = ∑ i ∈ s, qExp ρ (f i) := by
  unfold qExp; rw [Finset.mul_sum, Matrix.trace_sum]

lemma hu_qExpR_smul {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (c : ℝ) (A : Matrix n n ℂ) :
    qExpR ρ ((c : ℂ) • A) = c * qExpR ρ A := by
  unfold qExpR; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma hu_qExpR_add {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExpR ρ (A + B) = qExpR ρ A + qExpR ρ B := by
  unfold qExpR; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

lemma hu_qExpR_sub {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExpR ρ (A - B) = qExpR ρ A - qExpR ρ B := by
  unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

lemma hu_qExpR_sum {n ι : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (s : Finset ι)
    (f : ι → Matrix n n ℂ) : qExpR ρ (∑ i ∈ s, f i) = ∑ i ∈ s, qExpR ρ (f i) := by
  unfold qExpR; rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

lemma hu_qExpR_one {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    qExpR ρ 1 = 1 := by
  unfold qExpR; rw [Matrix.mul_one, hρ.tr_one, Complex.one_re]

lemma hu_qExp_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] (ρ U A : Matrix n n ℂ) :
    qExp (U * ρ * Uᴴ) A = qExp ρ (Uᴴ * A * U) := by
  unfold qExp
  calc (U * ρ * Uᴴ * A).trace
      = ((ρ * Uᴴ * A) * U).trace := by
          rw [show U * ρ * Uᴴ * A = U * (ρ * Uᴴ * A) by simp only [mul_assoc], Matrix.trace_mul_comm]
    _ = (ρ * (Uᴴ * A * U)).trace := by simp only [mul_assoc]

lemma hu_qExpR_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] (ρ U A : Matrix n n ℂ) :
    qExpR (U * ρ * Uᴴ) A = qExpR ρ (Uᴴ * A * U) :=
  congrArg Complex.re (hu_qExp_unitary_conj ρ U A)

lemma hu_add_sq_le {n : Type*} [Fintype n] [DecidableEq n] {ρ X Y : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    qExpR ρ ((X + Y) * (X + Y)) ≤ 2 * qExpR ρ (X * X) + 2 * qExpR ρ (Y * Y) := by
  have hid : ((2 : ℝ) : ℂ) • (X * X) + ((2 : ℝ) : ℂ) • (Y * Y) - (X + Y) * (X + Y) =
      (X - Y)ᴴ * (X - Y) := by
    rw [Matrix.conjTranspose_sub, hX.eq, hY.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hnn : 0 ≤ qExpR ρ (((2 : ℝ) : ℂ) • (X * X) + ((2 : ℝ) : ℂ) • (Y * Y) - (X + Y) * (X + Y)) := by
    rw [hid]; exact qExpR_nonneg_of_posSemidef hρ (Matrix.posSemidef_conjTranspose_mul_self _)
  rw [hu_qExpR_sub, hu_qExpR_add, hu_qExpR_smul, hu_qExpR_smul] at hnn
  linarith only [hnn]

lemma hu_psd_sq_le {n : Type*} [Fintype n] [DecidableEq n] {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hX : X.PosSemidef) {C : ℝ} (hXC : opNorm X ≤ C) :
    qExpR ρ (X * X) ≤ C * qExpR ρ X := by
  have hC_eig : ∀ i : n, hX.isHermitian.eigenvalues i ≤ C := fun i => by
    have hnorm := norm_mulVec_le_opNorm X (hX.isHermitian.eigenvectorBasis i)
    rw [toEucCLM_eigenvector hX.isHermitian i, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      hX.isHermitian.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at hnorm
    exact (le_abs_self _).trans (hnorm.trans hXC)
  have hdiff : ((C : ℂ) • X - X * X) = hermFunc hX.isHermitian (fun t => C * t - t ^ 2) := by
    unfold hermFunc
    have h1 : (fun t : ℝ => ((C * t - t ^ 2 : ℝ) : ℂ)) =
        fun (t : ℝ) => (C : ℂ) * (t : ℂ) - (t : ℂ) * (t : ℂ) := funext fun t => by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, sq]
    rw [h1, ← hermFuncC_sub, ← hermFuncC_smul, ← hermFuncC_mul, hermFuncC_id]
  have hpsd : ((C : ℂ) • X - X * X).PosSemidef := by
    rw [hdiff]
    refine hermFunc_posSemidef hX.isHermitian _ fun i => ?_
    have h0 := hX.eigenvalues_nonneg i
    have hle := hC_eig i
    nlinarith only [h0, hle]
  have hnn := qExpR_nonneg_of_posSemidef hρ hpsd
  rw [hu_qExpR_sub, hu_qExpR_smul] at hnn
  linarith only [hnn]

lemma hu_proj_sum_herm {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (P : ι → Matrix n n ℂ) (hH : ∀ i ∈ s, (P i).IsHermitian) :
    (∑ i ∈ s, P i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hH i hi).eq

lemma hu_proj_sum_idemp {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (P : ι → Matrix n n ℂ)
    (hId : ∀ i ∈ s, P i * P i = P i)
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    (∑ i ∈ s, P i) * (∑ i ∈ s, P i) = ∑ i ∈ s, P i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact hId i hi
  · intro j hj hji; exact hOrth i hi j hj hji.symm
  · intro h; exact absurd hi h

lemma hu_proj_sum_comm {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (P : ι → Matrix n n ℂ) (H : Matrix n n ℂ)
    (hC : ∀ i ∈ s, P i * H = H * P i) :
    (∑ i ∈ s, P i) * H = H * (∑ i ∈ s, P i) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => hC i hi

lemma hu_rodrigues_half_turn {w u : Fin 3 → ℝ} (hw : ∑ a : Fin 3, w a ^ 2 = 1) :
    rodrigues (fun a => Real.pi * w a) u =
      fun c => 2 * (∑ a : Fin 3, w a * u a) * w c - u c := by
  have hsum : ∑ a : Fin 3, (Real.pi * w a) ^ 2 = Real.pi ^ 2 := by
    calc ∑ a : Fin 3, (Real.pi * w a) ^ 2
        = Real.pi ^ 2 * ∑ a : Fin 3, w a ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = Real.pi ^ 2 := by rw [hw, mul_one]
  have hr : Real.sqrt (∑ a : Fin 3, (Real.pi * w a) ^ 2) = Real.pi := by
    rw [hsum, Real.sqrt_sq Real.pi_pos.le]
  unfold rodrigues; dsimp only
  rw [hr, if_neg Real.pi_pos.ne', Real.cos_pi, Real.sin_pi]
  funext c
  have hdot : ∑ a : Fin 3, Real.pi * w a * u a = Real.pi * ∑ a : Fin 3, w a * u a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hdot]; field_simp [Real.pi_pos.ne']; ring

lemma hu_exists_rot_e3_to_u (u : Vec3) (hu : vnormSq u = 1) :
    ∃ v : Fin 3 → ℝ, rodrigues v e3Vec = u := by
  have hu_sq : ∑ a : Fin 3, u a ^ 2 = 1 := by
    unfold vnormSq vdot at hu
    rw [← hu]; exact Finset.sum_congr rfl fun a _ => sq (u a)
  by_cases hneg : u 2 = -1
  · have h01 : u 0 = 0 ∧ u 1 = 0 := by
      simp only [Fin.sum_univ_three] at hu_sq
      rw [hneg] at hu_sq
      have h0 : u 0 ^ 2 = 0 := by nlinarith only [hu_sq, sq_nonneg (u 0), sq_nonneg (u 1)]
      have h1 : u 1 ^ 2 = 0 := by nlinarith only [hu_sq, sq_nonneg (u 0), sq_nonneg (u 1)]
      exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1⟩
    let w : Fin 3 → ℝ := fun a => if a = 0 then 1 else 0
    have hw : ∑ a : Fin 3, w a ^ 2 = 1 := by simp [Fin.sum_univ_three, w]
    refine ⟨fun a => Real.pi * w a, ?_⟩
    rw [hu_rodrigues_half_turn hw]
    funext c; fin_cases c <;> simp [Fin.sum_univ_three, w, e3Vec, h01.1, h01.2, hneg]
  · have hu2_ge : -1 < u 2 := by
      simp only [Fin.sum_univ_three] at hu_sq
      have hle : u 2 ^ 2 ≤ 1 := by nlinarith only [hu_sq, sq_nonneg (u 0), sq_nonneg (u 1)]
      have hge : -1 ≤ u 2 := by nlinarith only [hle]
      exact lt_of_le_of_ne hge (Ne.symm hneg)
    set N : ℝ := Real.sqrt (2 * (1 + u 2))
    have hNpos : 0 < N := Real.sqrt_pos.mpr (by linarith only [hu2_ge])
    have hNsq : N ^ 2 = 2 * (1 + u 2) := Real.sq_sqrt (by linarith only [hu2_ge])
    let w : Fin 3 → ℝ := fun a => (u a + e3Vec a) / N
    have hw : ∑ a : Fin 3, w a ^ 2 = 1 := by
      have hnum : ∑ a : Fin 3, (u a + e3Vec a) ^ 2 = 2 * (1 + u 2) := by
        simp [Fin.sum_univ_three, e3Vec] at hu_sq ⊢; linarith only [hu_sq]
      calc ∑ a : Fin 3, w a ^ 2
          = (∑ a : Fin 3, (u a + e3Vec a) ^ 2) / N ^ 2 := by
              simp only [w, div_pow, ← Finset.sum_div]
        _ = 1 := by rw [hnum, hNsq, div_self (by linarith only [hu2_ge])]
    refine ⟨fun a => Real.pi * w a, ?_⟩
    rw [hu_rodrigues_half_turn hw]
    have hdot : ∑ a : Fin 3, w a * e3Vec a = (1 + u 2) / N := by
      simp [Fin.sum_univ_three, w, e3Vec]; ring
    funext c
    rw [hdot]; dsimp only [w]
    have h2 : 2 * ((1 + u 2) / N) * ((u c + e3Vec c) / N) = u c + e3Vec c := by
      calc 2 * ((1 + u 2) / N) * ((u c + e3Vec c) / N)
          = (2 * (1 + u 2)) / N ^ 2 * (u c + e3Vec c) := by ring
        _ = u c + e3Vec c := by rw [hNsq, div_self (by linarith only [hu2_ge]), one_mul]
    rw [h2]; ring

lemma hu_uniform_siteProd_comm_H_R (l : ℕ) (M : Mat2) :
    siteProd l (fun _ => M) * H_R l = H_R l * siteProd l (fun _ => M) := by
  unfold H_R; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold h_bond
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have hsw : P_swap l e.1 (tip e) * siteProd l (fun _ => M) =
      siteProd l (fun _ => M) * P_swap l e.1 (tip e) := P_perm_mul_siteProd (Equiv.swap e.1 (tip e)) _
  rw [hsw]

theorem global_rot_to_e3 (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (u : Vec3) (hu : vnormSq u = 1) (β : ℝ) :
    ∃ γ : Mat l, IsDensity γ ∧
      (∀ hγ : IsDensity γ, relEntGibbs hγ.hermitian (H_R_herm l) β =
        relEntGibbs hτ.hermitian (H_R_herm l) β) ∧
      (∀ x : X l, q_site l γ x e3Vec = q_site l τ x u) := by
  rcases hu_exists_rot_e3_to_u u hu with ⟨v, hv⟩
  set U : Mat l := siteProd l (fun _ => mat2Dag (rot2 v))
  have hU_unit : Uᴴ * U = 1 :=
    siteProd_unitary fun _ => by rw [mat2Dag_dag]; exact rot2_unitary_right v
  have hcomm : U * H_R l = H_R l * U := hu_uniform_siteProd_comm_H_R l (mat2Dag (rot2 v))
  have hγ_dens : IsDensity (U * τ * Uᴴ) := hτ.unitary_conj hU_unit
  refine ⟨U * τ * Uᴴ, hγ_dens, fun hγ => ?_, fun x => ?_⟩
  · have hE : qExpR (U * τ * Uᴴ) (H_R l) = qExpR τ (H_R l) := by
      rw [hu_qExpR_unitary_conj, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul]
    have hrel := relEntGibbs_unitary_conj hτ.hermitian (H_R_herm l) hU_unit β
    rw [hE, sub_self, mul_zero, add_zero] at hrel
    exact hrel
  · unfold q_site
    rw [hu_qExpR_unitary_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_unit]
    have hconj : Uᴴ * sigmaDot l x e3Vec * U = sigmaDot l x u := by
      have hUh : Uᴴ = siteProd l (fun _ => rot2 v) := by
        dsimp only [U]; rw [siteProd_conjTranspose]
        exact congrArg (siteProd l) (funext fun _ => mat2Dag_dag (rot2 v))
      have hUU : U = (siteProd l (fun _ => rot2 v))ᴴ := by
        rw [← hUh, Matrix.conjTranspose_conjTranspose]
      rw [hUh, hUU, sigmaDot_eq_siteOp,
        siteProd_conj_siteOp (fun _ => rot2 v) (fun _ => rot2_unitary_right v) x _,
        ← siteOp_mul_same, ← siteOp_mul_same, ← siteOp_conjTranspose, ← sigmaDot_eq_siteOp]
      change rotU l x v * sigmaDot l x e3Vec * (rotU l x v)ᴴ = sigmaDot l x u
      rw [rotU_conj_sigmaDot, hv]
    rw [hconj]

lemma hu_rot2_axis (k : Fin 3) (φ : ℝ) :
    rot2 (axisVec k φ) = fun b1 b2 =>
      (Real.cos (φ / 2) : ℂ) * mat2One b1 b2 + Complex.I * (Real.sin (φ / 2) : ℂ) * pauli2 k b1 b2 := by
  have hsum : ∑ a : Fin 3, axisVec k φ a ^ 2 = φ ^ 2 := by
    rw [Finset.sum_eq_single k]
    · simp [axisVec]
    · intro a _ hak; simp [axisVec, hak]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hpauli : ∀ b1 b2, ∑ a : Fin 3, (axisVec k φ a : ℂ) * pauli2 a b1 b2 = (φ : ℂ) * pauli2 k b1 b2 := by
    intro b1 b2; rw [Finset.sum_eq_single k]
    · simp [axisVec]
    · intro a _ hak; simp [axisVec, hak]
    · intro h; exact absurd (Finset.mem_univ k) h
  unfold rot2; dsimp only
  rw [hsum, Real.sqrt_sq_eq_abs]
  by_cases h0 : φ = 0
  · subst h0; simp
  · rw [if_neg (abs_ne_zero.mpr h0)]
    funext b1 b2; rw [hpauli b1 b2]
    have hcos : Real.cos (|φ| / 2) = Real.cos (φ / 2) := by
      rcases abs_cases φ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, neg_div, Real.cos_neg]
    have hsin : (Real.sin (|φ| / 2) / |φ|) * φ = Real.sin (φ / 2) := by
      rcases le_or_gt 0 φ with hge | hlt
      · rw [abs_of_nonneg hge, div_mul_cancel₀ _ h0]
      · rw [abs_of_neg hlt, neg_div, Real.sin_neg]; field_simp [h0]
    rw [hcos]
    have hc : Complex.I * ((Real.sin (|φ| / 2) / |φ| : ℝ) : ℂ) * ((φ : ℂ) * pauli2 k b1 b2) =
        Complex.I * (Real.sin (φ / 2) : ℂ) * pauli2 k b1 b2 := by
      rw [← hsin]; simp only [Complex.ofReal_mul]; ring
    rw [hc]

lemma hu_rot2_axis_add (k : Fin 3) (φ ψ : ℝ) :
    mat2Mul (rot2 (axisVec k φ)) (rot2 (axisVec k ψ)) = rot2 (axisVec k (φ + ψ)) := by
  rw [hu_rot2_axis, hu_rot2_axis, hu_rot2_axis]
  have hadd : (φ + ψ) / 2 = φ / 2 + ψ / 2 := by ring
  rw [hadd, Real.cos_add, Real.sin_add]
  funext b1 b2
  fin_cases k <;> cases b1 <;> cases b2 <;> apply Complex.ext <;>
    simp [mat2Mul, mat2One, pauli2] <;> ring

lemma hu_rot2_axis_dag (k : Fin 3) (φ : ℝ) :
    mat2Dag (rot2 (axisVec k φ)) = rot2 (axisVec k (-φ)) := by
  rw [rot2_dag]; refine congrArg rot2 (funext fun a => ?_); unfold axisVec; split_ifs <;> simp

lemma hu_rot2_axis_sub_two_pi (k : Fin 3) (φ : ℝ) :
    rot2 (axisVec k (φ - 2 * Real.pi)) = mat2Smul (-1) (rot2 (axisVec k φ)) := by
  rw [hu_rot2_axis, hu_rot2_axis]
  have h1 : (φ - 2 * Real.pi) / 2 = φ / 2 - Real.pi := by ring
  rw [h1, Real.cos_sub_pi, Real.sin_sub_pi]
  funext b1 b2; unfold mat2Smul; simp only [Complex.ofReal_neg]; ring

lemma hu_rotY_conj_rotZ (α δ : ℝ) (hδ : 0 < δ) :
    mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (rot2 (axisVec 2 δ))) (rot2 (axisVec 1 α)) =
      rot2 (fun a => if a = 0 then δ * Real.sin α else if a = 2 then δ * Real.cos α else 0) := by
  let v : Fin 3 → ℝ := fun a => if a = 0 then δ * Real.sin α else if a = 2 then δ * Real.cos α else 0
  have hv_sq : ∑ a : Fin 3, v a ^ 2 = δ ^ 2 := by
    simp [Fin.sum_univ_three, v]
    nlinarith only [Real.sin_sq_add_cos_sq α]
  have hv_r : Real.sqrt (∑ a : Fin 3, v a ^ 2) = δ := by rw [hv_sq, Real.sqrt_sq hδ.le]
  rw [hu_rot2_axis, hu_rot2_axis, hu_rot2_axis]
  unfold rot2; dsimp only
  rw [hv_r, if_neg hδ.ne']
  have hsin_a : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at h; exact h
  have hcos_a : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul' (α / 2); rw [show 2 * (α / 2) = α by ring] at h; exact h
  have hsc_a : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  have hv_sum : ∀ b1 b2,
      Complex.I * ((Real.sin (δ / 2) / δ : ℝ) : ℂ) * ∑ a : Fin 3, (v a : ℂ) * pauli2 a b1 b2 =
      Complex.I * (Real.sin (δ / 2) : ℂ) *
        ((Real.sin α : ℂ) * pauli2 0 b1 b2 + (Real.cos α : ℂ) * pauli2 2 b1 b2) := by
    intro b1 b2
    simp only [Fin.sum_univ_three, v, Fin.reduceEq, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero]
    rw [mul_assoc Complex.I, mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show Real.sin (δ / 2) / δ * (δ * Real.sin α) = Real.sin (δ / 2) * Real.sin α by field_simp [hδ.ne'],
      show Real.sin (δ / 2) / δ * (δ * Real.cos α) = Real.sin (δ / 2) * Real.cos α by field_simp [hδ.ne']]
    simp only [Complex.ofReal_mul]; ring
  funext b1 b2
  rw [hv_sum b1 b2, hsin_a, hcos_a]
  simp only [neg_div, Real.cos_neg, Real.sin_neg]
  generalize Real.cos (α / 2) = ca at hsc_a ⊢
  generalize Real.sin (α / 2) = sa at hsc_a ⊢
  generalize Real.cos (δ / 2) = cd
  generalize Real.sin (δ / 2) = sd
  cases b1 <;> cases b2 <;> apply Complex.ext <;>
    simp [mat2Mul, mat2One, pauli2, sq] <;>
    (first | ring1 | (linear_combination cd * hsc_a; done) | (linear_combination -cd * hsc_a; done)
           | (linear_combination sd * hsc_a; done) | (linear_combination -sd * hsc_a; done))

noncomputable def helixTheta (l : ℕ) (x : X l) : ℝ :=
  2 * Real.pi * ((x 0).val : ℝ) / R l

noncomputable def helixU2 (l : ℕ) (α : ℝ) (x : X l) : Mat2 :=
  mat2Mul (rot2 (axisVec 2 (helixTheta l x))) (rot2 (axisVec 1 α))

noncomputable def helixU (l : ℕ) (α : ℝ) : Mat l :=
  siteProd l (helixU2 l α)

noncomputable def helixV (l : ℕ) (α : ℝ) : Fin 3 → ℝ :=
  let δ := 2 * Real.pi / R l
  fun a => if a = 0 then δ * Real.sin α else if a = 2 then δ * Real.cos α else 0

lemma hu_helixU2_unitary (l : ℕ) (α : ℝ) (x : X l) :
    mat2Mul (mat2Dag (helixU2 l α x)) (helixU2 l α x) = mat2One := by
  unfold helixU2
  rw [mat2Dag_mul, mat2Mul_assoc, ← mat2Mul_assoc (mat2Dag (rot2 (axisVec 2 (helixTheta l x)))),
    rot2_unitary, mat2Mul_one_left, rot2_unitary]

lemma hu_helixU2_unitary_right (l : ℕ) (α : ℝ) (x : X l) :
    mat2Mul (helixU2 l α x) (mat2Dag (helixU2 l α x)) = mat2One := by
  unfold helixU2
  rw [mat2Dag_mul, mat2Mul_assoc, ← mat2Mul_assoc (rot2 (axisVec 1 α)),
    rot2_unitary_right, mat2Mul_one_left, rot2_unitary_right]

lemma hu_helixU_unitary (l : ℕ) (α : ℝ) : (helixU l α)ᴴ * helixU l α = 1 :=
  siteProd_unitary (hu_helixU2_unitary l α)

lemma hu_helixU_unitary_right (l : ℕ) (α : ℝ) : helixU l α * (helixU l α)ᴴ = 1 :=
  siteProd_unitary_right (hu_helixU2_unitary_right l α)

lemma hu_helix_conj_h_bond_ne (l : ℕ) (α : ℝ) {e : E l} (hne : e.2 ≠ 0) :
    (helixU l α)ᴴ * h_bond l e.1 (tip e) * helixU l α = h_bond l e.1 (tip e) := by
  have htip0 : (tip e) 0 = e.1 0 := by unfold tip; simp [hne.symm]
  have hu_eq : helixU2 l α (tip e) = helixU2 l α e.1 := by
    unfold helixU2 helixTheta; rw [htip0]
  have hsw : (helixU l α)ᴴ * P_swap l e.1 (tip e) * helixU l α = P_swap l e.1 (tip e) := by
    unfold helixU
    rw [Matrix.mul_assoc, P_swap, P_perm_mul_siteProd, ← Matrix.mul_assoc,
      siteProd_conjTranspose, siteProd_mul]
    have hf : (fun z => mat2Mul (mat2Dag (helixU2 l α z)) (helixU2 l α (Equiv.swap e.1 (tip e) z))) =
        fun _ => mat2One := funext fun z => by
      by_cases h1 : z = e.1
      · subst h1; rw [Equiv.swap_apply_left, hu_eq]; exact hu_helixU2_unitary l α _
      · by_cases h2 : z = tip e
        · subst h2; rw [Equiv.swap_apply_right, ← hu_eq]; exact hu_helixU2_unitary l α _
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hu_helixU2_unitary l α z
    rw [hf, siteProd_one, Matrix.one_mul]
  unfold h_bond
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hu_helixU_unitary, hsw]

lemma hu_helix_conj_h_bond_zero (l : ℕ) (α : ℝ) {e : E l} (he0 : e.2 = 0) :
    (helixU l α)ᴴ * h_bond l e.1 (tip e) * helixU l α = twistedBond l e (helixV l α) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hRpos : 0 < R l := R_pos l
  have hδpos : 0 < 2 * Real.pi / R l := by positivity
  have hne : e.1 ≠ tip e := site_ne_tip e
  have htip0 : (tip e) 0 = e.1 0 + 1 := by unfold tip; simp [he0]
  have hlt : (e.1 0).val < l + 3 := ZMod.val_lt (e.1 0)
  have hval : ((tip e) 0).val = ((e.1 0).val + 1) % (l + 3) := by
    rw [htip0, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3)]
  have hstep : ∃ s : ℂ, s * s = 1 ∧ star s = s ∧
      mat2Mul (mat2Dag (helixU2 l α e.1)) (helixU2 l α (tip e)) = mat2Smul s (rot2 (helixV l α)) := by
    have hmul : mat2Mul (mat2Dag (helixU2 l α e.1)) (helixU2 l α (tip e)) =
        mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
          (rot2 (axisVec 2 (helixTheta l (tip e) - helixTheta l e.1)))) (rot2 (axisVec 1 α)) := by
      unfold helixU2
      rw [mat2Dag_mul, hu_rot2_axis_dag, hu_rot2_axis_dag]
      have hreassoc : mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (rot2 (axisVec 2 (-helixTheta l e.1))))
          (mat2Mul (rot2 (axisVec 2 (helixTheta l (tip e)))) (rot2 (axisVec 1 α))) =
          mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
            (mat2Mul (rot2 (axisVec 2 (-helixTheta l e.1))) (rot2 (axisVec 2 (helixTheta l (tip e))))))
            (rot2 (axisVec 1 α)) := by simp only [mat2Mul_assoc]
      rw [hreassoc, hu_rot2_axis_add,
        show -helixTheta l e.1 + helixTheta l (tip e) = helixTheta l (tip e) - helixTheta l e.1 by ring]
    by_cases hwrap : (e.1 0).val + 1 < l + 3
    · refine ⟨1, by ring, star_one _, ?_⟩
      have hdiff : helixTheta l (tip e) - helixTheta l e.1 = 2 * Real.pi / R l := by
        unfold helixTheta; rw [hval, Nat.mod_eq_of_lt hwrap]; push_cast; ring
      rw [hmul, hdiff, hu_rotY_conj_rotZ α (2 * Real.pi / R l) hδpos]
      funext b1 b2; unfold mat2Smul helixV; simp
    · refine ⟨-1, by ring, by simp, ?_⟩
      have heq_m : (e.1 0).val + 1 = l + 3 := by omega
      have hval0 : ((tip e) 0).val = 0 := by rw [hval, heq_m, Nat.mod_self]
      have hRcast : ((e.1 0).val : ℝ) + 1 = R l := by
        rw [← R_cast_eq]; exact_mod_cast heq_m
      have hdiff : helixTheta l (tip e) - helixTheta l e.1 = 2 * Real.pi / R l - 2 * Real.pi := by
        unfold helixTheta; rw [hval0]; push_cast
        have : ((e.1 0).val : ℝ) = R l - 1 := by linarith only [hRcast]
        rw [this]; field_simp [hRpos.ne']; ring
      rw [hmul, hdiff, hu_rot2_axis_sub_two_pi]
      have hsm : mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (mat2Smul (-1) (rot2 (axisVec 2 (2 * Real.pi / R l)))))
          (rot2 (axisVec 1 α)) = mat2Smul (-1)
          (mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (rot2 (axisVec 2 (2 * Real.pi / R l)))) (rot2 (axisVec 1 α))) := by
        funext b1 b2; unfold mat2Mul mat2Smul; ring
      rw [hsm, hu_rotY_conj_rotZ α (2 * Real.pi / R l) hδpos]; rfl
  rcases hstep with ⟨s, hs2, hsstar, hstep_eq⟩
  have hrev : mat2Mul (mat2Dag (helixU2 l α (tip e))) (helixU2 l α e.1) =
      mat2Smul s (mat2Dag (rot2 (helixV l α))) := by
    have hdag := congrArg mat2Dag hstep_eq
    rw [mat2Dag_mul, mat2Dag_dag] at hdag
    rw [hdag]; funext b1 b2; unfold mat2Dag mat2Smul; rw [star_mul, hsstar, mul_comm]
  have hsw : (helixU l α)ᴴ * P_swap l e.1 (tip e) * helixU l α =
      rotU l e.1 (helixV l α) * P_swap l e.1 (tip e) * (rotU l e.1 (helixV l α))ᴴ := by
    have hrhs : rotU l e.1 (helixV l α) * P_swap l e.1 (tip e) * (rotU l e.1 (helixV l α))ᴴ =
        (siteOp l e.1 (rot2 (helixV l α)) * siteOp l (tip e) (mat2Dag (rot2 (helixV l α)))) *
          P_swap l e.1 (tip e) := by
      rw [Matrix.mul_assoc]
      change siteOp l e.1 (rot2 (helixV l α)) * (P_swap l e.1 (tip e) * (siteOp l e.1 (rot2 (helixV l α)))ᴴ) = _
      rw [siteOp_conjTranspose, P_swap, P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_left, Matrix.mul_assoc]
    rw [hrhs]
    unfold helixU
    rw [Matrix.mul_assoc, P_swap, P_perm_mul_siteProd, ← Matrix.mul_assoc,
      siteProd_conjTranspose, siteProd_mul]
    refine congrArg (· * P_swap l e.1 (tip e)) ?_
    ext η ζ
    rw [siteOp_mul_siteOp_ne_apply l hne]
    unfold siteProd
    by_cases h : ∀ z, z ≠ e.1 → z ≠ tip e → η z = ζ z
    · rw [if_pos h]
      have hx_mem : e.1 ∈ (Finset.univ : Finset (X l)) := Finset.mem_univ e.1
      have hy_mem : tip e ∈ (Finset.univ : Finset (X l)).erase e.1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (tip e)⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hx_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase e.1) _ hy_mem]
      have hrest : ∏ z ∈ (Finset.univ.erase e.1).erase (tip e),
          mat2Mul (mat2Dag (helixU2 l α z)) (helixU2 l α (Equiv.swap e.1 (tip e) z)) (η z) (ζ z) = 1 :=
        Finset.prod_eq_one fun z hz => by
          have hzy : z ≠ tip e := (Finset.mem_erase.mp hz).1
          have hzx : z ≠ e.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, hu_helixU2_unitary l α z]
          simp [mat2One, h z hzx hzy]
      dsimp only
      rw [hrest, mul_one, Equiv.swap_apply_left, Equiv.swap_apply_right, hstep_eq, hrev]
      unfold mat2Smul
      calc s * rot2 (helixV l α) (η e.1) (ζ e.1) * (s * mat2Dag (rot2 (helixV l α)) (η (tip e)) (ζ (tip e)))
          = (s * s) * (rot2 (helixV l α) (η e.1) (ζ e.1) * mat2Dag (rot2 (helixV l α)) (η (tip e)) (ζ (tip e))) := by ring
        _ = rot2 (helixV l α) (η e.1) (ζ e.1) * mat2Dag (rot2 (helixV l α)) (η (tip e)) (ζ (tip e)) := by rw [hs2, one_mul]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨z, hzx, hzy, hne_z⟩
      exact Finset.prod_eq_zero (Finset.mem_univ z) (by
        dsimp only
        rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, hu_helixU2_unitary l α z]
        simp [mat2One, hne_z])
  unfold h_bond twistedBond
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hu_helixU_unitary, hsw]

lemma hu_qExpR_sum_sigma_le_one (l : ℕ) {γ : Mat l} (hγ : IsDensity γ) {x y : X l} (hxy : x ≠ y) :
    qExpR γ (∑ a : Fin 3, sigma l x a * sigma l y a) ≤ 1 := by
  have hnn : 0 ≤ qExpR γ (h_bond l x y) := qExpR_nonneg_of_posSemidef hγ.psd (h_bond_psd l x y)
  unfold h_bond at hnn
  rw [P_swap_eq_heisenberg l hxy, hu_qExpR_smul, hu_qExpR_sub, hu_qExpR_one hγ,
    hu_qExpR_smul, hu_qExpR_add, hu_qExpR_one hγ] at hnn
  linarith only [hnn]

lemma hu_factorize_sigmaDot_pair (l : ℕ) {γ : Mat l} (hγ : IsDensity γ)
    {x y : X l} (hxy : x ≠ y) (v : Fin 3 → ℝ) (hv : ∑ a : Fin 3, v a ^ 2 = 1) (hv1 : ∑ a : Fin 3, |v a| ≤ 2) :
    v 2 ^ 2 - 6 * (Real.sqrt (q_site l γ x e3Vec) + Real.sqrt (q_site l γ y e3Vec)) ≤
      qExpR γ (sigmaDot l x v * sigmaDot l y v) := by
  set By : Mat l := sigmaDot l y v
  have hcomm_xy : By * sigmaDot l x e3Vec = sigmaDot l x e3Vec * By := by
    dsimp only [By]; rw [sigmaDot_eq_siteOp, sigmaDot_eq_siteOp]
    exact siteOp_comm_ne l hxy.symm _ _
  have hop_y : opNorm By ≤ 1 :=
    (sigmaDot_opNorm_le l y v).trans (by rw [hv, Real.sqrt_one])
  have h1 : ‖qExp γ (sigmaDot l x v * By) - (v 2 : ℂ) * qExp γ By‖ ≤
      4 * Real.sqrt 2 * Real.sqrt (q_site l γ x e3Vec) := by
    have hexp : qExp γ (sigmaDot l x v * By) - (v 2 : ℂ) * qExp γ By =
        ∑ a : Fin 3, (v a : ℂ) * (qExp γ (sigma l x a * By) - (e3Vec a : ℂ) * qExp γ By) := by
      unfold sigmaDot
      rw [Finset.sum_mul, hu_qExp_sum]
      have hv2 : (v 2 : ℂ) * qExp γ By =
          ∑ a : Fin 3, (v a : ℂ) * ((e3Vec a : ℂ) * qExp γ By) := by
        simp [Fin.sum_univ_three, e3Vec]
      rw [hv2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, hu_qExp_smul]; ring
    rw [hexp]
    calc ‖∑ a : Fin 3, _‖
        ≤ ∑ a : Fin 3, ‖(v a : ℂ) * (qExp γ (sigma l x a * By) -
            (e3Vec a : ℂ) * qExp γ By)‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin 3, |v a| * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ x e3Vec)) :=
          Finset.sum_le_sum fun a _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hf := factorize_sigma_left l hγ x hu_e3Vec_sq a By hcomm_xy
            have hle : 2 * Real.sqrt 2 * opNorm By * Real.sqrt (q_site l γ x e3Vec) ≤
                2 * Real.sqrt 2 * 1 * Real.sqrt (q_site l γ x e3Vec) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop_y (by positivity)) (Real.sqrt_nonneg _)
            linarith only [hf, hle]
      _ = (∑ a : Fin 3, |v a|) * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ x e3Vec)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ x e3Vec)) :=
          mul_le_mul_of_nonneg_right hv1 (by positivity)
      _ = 4 * Real.sqrt 2 * Real.sqrt (q_site l γ x e3Vec) := by ring
  have h2 : ‖qExp γ By - (v 2 : ℂ)‖ ≤ 4 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec) := by
    have hexp : qExp γ By - (v 2 : ℂ) =
        ∑ a : Fin 3, (v a : ℂ) * (qExp γ (sigma l y a * 1) - (e3Vec a : ℂ) * qExp γ 1) := by
      dsimp only [By]; unfold sigmaDot
      rw [hu_qExp_sum]
      have h1_tr : qExp γ 1 = 1 := by unfold qExp; rw [Matrix.mul_one, hγ.tr_one]
      have hv2 : (v 2 : ℂ) = ∑ a : Fin 3, (v a : ℂ) * ((e3Vec a : ℂ) * qExp γ 1) := by
        rw [h1_tr]; simp [Fin.sum_univ_three, e3Vec]
      rw [hv2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_one, hu_qExp_smul]; ring
    rw [hexp]
    calc ‖∑ a : Fin 3, _‖
        ≤ ∑ a : Fin 3, ‖(v a : ℂ) * (qExp γ (sigma l y a * 1) - (e3Vec a : ℂ) * qExp γ 1)‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin 3, |v a| * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec)) :=
          Finset.sum_le_sum fun a _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hf := factorize_sigma_left l hγ y hu_e3Vec_sq a (1 : Mat l) (by simp)
            have hop1 : opNorm (1 : Mat l) ≤ 1 := opNorm_one_le
            have hle : 2 * Real.sqrt 2 * opNorm (1 : Mat l) * Real.sqrt (q_site l γ y e3Vec) ≤
                2 * Real.sqrt 2 * 1 * Real.sqrt (q_site l γ y e3Vec) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop1 (by positivity)) (Real.sqrt_nonneg _)
            linarith only [hf, hle]
      _ = (∑ a : Fin 3, |v a|) * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (2 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec)) :=
          mul_le_mul_of_nonneg_right hv1 (by positivity)
      _ = 4 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec) := by ring
  have hv2_le : |v 2| ≤ 1 := by
    have hsq : v 2 ^ 2 ≤ 1 := by
      rw [← hv]; exact Finset.single_le_sum (fun a _ => sq_nonneg (v a)) (Finset.mem_univ 2)
    rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (v 2)]
  have hcomb : ‖qExp γ (sigmaDot l x v * By) - ((v 2 ^ 2 : ℝ) : ℂ)‖ ≤
      4 * Real.sqrt 2 * (Real.sqrt (q_site l γ x e3Vec) + Real.sqrt (q_site l γ y e3Vec)) := by
    have hsp : qExp γ (sigmaDot l x v * By) - ((v 2 ^ 2 : ℝ) : ℂ) =
        (qExp γ (sigmaDot l x v * By) - (v 2 : ℂ) * qExp γ By) +
        (v 2 : ℂ) * (qExp γ By - (v 2 : ℂ)) := by push_cast; ring
    rw [hsp]
    have htr := norm_add_le (qExp γ (sigmaDot l x v * By) - (v 2 : ℂ) * qExp γ By)
      ((v 2 : ℂ) * (qExp γ By - (v 2 : ℂ)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htr
    have h2' : |v 2| * ‖qExp γ By - (v 2 : ℂ)‖ ≤
        1 * (4 * Real.sqrt 2 * Real.sqrt (q_site l γ y e3Vec)) :=
      mul_le_mul hv2_le h2 (norm_nonneg _) zero_le_one
    linarith only [htr, h1, h2']
  have hre : |qExpR γ (sigmaDot l x v * By) - v 2 ^ 2| ≤
      4 * Real.sqrt 2 * (Real.sqrt (q_site l γ x e3Vec) + Real.sqrt (q_site l γ y e3Vec)) := by
    have hsub : ((qExp γ (sigmaDot l x v * By) - ((v 2 ^ 2 : ℝ) : ℂ)).re) =
        qExpR γ (sigmaDot l x v * By) - v 2 ^ 2 := by
      rw [Complex.sub_re, Complex.ofReal_re]; rfl
    rw [← hsub]; exact (Complex.abs_re_le_norm _).trans hcomb
  have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith only [this]
  have hsum_nn : 0 ≤ Real.sqrt (q_site l γ x e3Vec) + Real.sqrt (q_site l γ y e3Vec) := by positivity
  have habs_le := neg_abs_le (qExpR γ (sigmaDot l x v * By) - v 2 ^ 2)
  nlinarith only [hre, h4s2, hsum_nn, habs_le]

lemma hu_sum_sqrt_q_le (l : ℕ) {γ : Mat l} (hγ : IsDensity γ) {η : ℝ} (hη : 0 ≤ η)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) ≤ (V l : ℝ) * Real.sqrt η := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X l))
    (fun _ => (1 : ℝ)) (fun x => Real.sqrt (q_site l γ x e3Vec))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hu_card_X_eq_V, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) ^ 2 = ∑ x : X l, q_site l γ x e3Vec :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (q_site_nonneg l hγ x hu_e3Vec_sq)
  rw [hsq] at hcs
  have hsum_le : ∑ x : X l, q_site l γ x e3Vec ≤ (V l : ℝ) * η := by
    have hm := mul_le_mul_of_nonneg_left hpol hVpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul] at hm
  have hsq_bd : (∑ x : X l, Real.sqrt (q_site l γ x e3Vec)) ^ 2 ≤ ((V l : ℝ) * Real.sqrt η) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη]
    exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_le hVpos.le).trans_eq (by ring))
  have hLnn : 0 ≤ ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hRnn : 0 ≤ (V l : ℝ) * Real.sqrt η := mul_nonneg hVpos.le (Real.sqrt_nonneg _)
  nlinarith only [hsq_bd, hLnn, hRnn]

lemma hu_E0_eq_image (l : ℕ) :
    Finset.univ.filter (fun e : E l => e.2 = 0) = Finset.univ.image (fun x : X l => (x, (0 : Fin 3))) := by
  ext ⟨x, d⟩; simp [eq_comm]

lemma hu_helix_quad_bound (l : ℕ) {r η : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη0 : 0 < η)
    {γ : Mat l} (hγ : IsDensity γ)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    let α := Real.arccos r
    let δ := 2 * Real.pi / R l
    let vHat : Fin 3 → ℝ := fun a => if a = 0 then Real.sin α else if a = 2 then Real.cos α else 0
    ∑ e ∈ Finset.univ.filter (fun e : E l => e.2 = 0),
      ((1 - Real.cos δ) / 4) * qExpR γ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat) ≤
      (Real.pi ^ 2 / 2 * (1 - r ^ 2) + 96 * Real.sqrt η) * R l := by
  intro α δ vHat
  have hRpos : 0 < R l := R_pos l
  have hδpos : 0 < δ := by positivity
  have hcos_α : Real.cos α = r := Real.cos_arccos (by linarith only [hr0]) hr1
  have hsin_nn : 0 ≤ Real.sin α := by rw [Real.sin_arccos r]; exact Real.sqrt_nonneg _
  have hvHat_sq : ∑ a : Fin 3, vHat a ^ 2 = 1 := by
    simp [Fin.sum_univ_three, vHat]
  have hvHat_l1 : ∑ a : Fin 3, |vHat a| ≤ 2 := by
    simp [Fin.sum_univ_three, vHat]
    rw [abs_of_nonneg hsin_nn, hcos_α, abs_of_nonneg hr0]
    linarith only [Real.sin_le_one α, hr1]
  set E0 : Finset (E l) := Finset.univ.filter (fun e : E l => e.2 = 0)
  have hE0_card : E0.card = V l := by
    dsimp only [E0]; rw [hu_E0_eq_image l, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, hu_card_X_eq_V]
  have hE0_e1 : ∑ e ∈ E0, Real.sqrt (q_site l γ e.1 e3Vec) = ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := by
    dsimp only [E0]; rw [hu_E0_eq_image l, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  have hE0_tip : ∑ e ∈ E0, Real.sqrt (q_site l γ (tip e) e3Vec) = ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := by
    dsimp only [E0]; rw [hu_E0_eq_image l, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
    let φ : X l ≃ X l :=
      { toFun := fun x => tip (x, (0 : Fin 3))
        invFun := fun x i => if i = 0 then x 0 - 1 else x i
        left_inv := fun x => by
          ext i; by_cases h : i = 0
          · subst h; simp [tip]
          · simp [tip, h]
        right_inv := fun x => by
          ext i; by_cases h : i = 0
          · subst h; simp [tip]
          · simp [tip, h] }
    exact Fintype.sum_equiv φ (fun x => Real.sqrt (q_site l γ (tip (x, (0 : Fin 3))) e3Vec))
      (fun x => Real.sqrt (q_site l γ x e3Vec)) fun _ => rfl
  have hcos_nn : 0 ≤ (1 - Real.cos δ) / 4 := by linarith only [Real.cos_le_one δ]
  have hcos_le : (1 - Real.cos δ) / 4 ≤ Real.pi ^ 2 / (2 * R l ^ 2) := by
    have h1 := trig_one_sub_cos_le hδpos.le
    calc (1 - Real.cos δ) / 4 ≤ (δ ^ 2 / 2) / 4 := by linarith only [h1]
      _ = Real.pi ^ 2 / (2 * R l ^ 2) := by dsimp only [δ]; field_simp [hRpos.ne']; ring
  have hterm_le : ∀ e ∈ E0, ((1 - Real.cos δ) / 4) *
        qExpR γ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat) ≤
      (Real.pi ^ 2 / (2 * R l ^ 2)) *
        ((1 - r ^ 2) + 6 * (Real.sqrt (q_site l γ e.1 e3Vec) + Real.sqrt (q_site l γ (tip e) e3Vec))) := by
    intro e _
    have hne := site_ne_tip e
    have h1 := hu_qExpR_sum_sigma_le_one l hγ hne
    have h2 := hu_factorize_sigmaDot_pair l hγ hne vHat hvHat_sq hvHat_l1
    have hv2 : vHat 2 = r := by simp [vHat, hcos_α]
    rw [hv2] at h2
    have hdiff_le : qExpR γ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat) ≤
        (1 - r ^ 2) + 6 * (Real.sqrt (q_site l γ e.1 e3Vec) + Real.sqrt (q_site l γ (tip e) e3Vec)) := by
      rw [hu_qExpR_sub]; linarith only [h1, h2]
    have hrhs_nn : 0 ≤ (1 - r ^ 2) + 6 * (Real.sqrt (q_site l γ e.1 e3Vec) + Real.sqrt (q_site l γ (tip e) e3Vec)) := by
      nlinarith only [hr0, hr1, Real.sqrt_nonneg (q_site l γ e.1 e3Vec), Real.sqrt_nonneg (q_site l γ (tip e) e3Vec)]
    exact (mul_le_mul_of_nonneg_left hdiff_le hcos_nn).trans (mul_le_mul_of_nonneg_right hcos_le hrhs_nn)
  have hsq_le := hu_sum_sqrt_q_le l hγ hη0.le hpol
  calc ∑ e ∈ E0, _ ≤ ∑ e ∈ E0, (Real.pi ^ 2 / (2 * R l ^ 2)) *
          ((1 - r ^ 2) + 6 * (Real.sqrt (q_site l γ e.1 e3Vec) + Real.sqrt (q_site l γ (tip e) e3Vec))) :=
        Finset.sum_le_sum hterm_le
    _ = (Real.pi ^ 2 / (2 * R l ^ 2)) * ((V l : ℝ) * (1 - r ^ 2) +
          12 * ∑ x : X l, Real.sqrt (q_site l γ x e3Vec)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hE0_card, nsmul_eq_mul]
        have h6 : ∑ e ∈ E0, 6 * (Real.sqrt (q_site l γ e.1 e3Vec) + Real.sqrt (q_site l γ (tip e) e3Vec)) =
            12 * ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hE0_e1, hE0_tip]; ring
        rw [h6]
    _ ≤ (Real.pi ^ 2 / (2 * R l ^ 2)) * ((V l : ℝ) * (1 - r ^ 2) + 12 * ((V l : ℝ) * Real.sqrt η)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsq_le]) (by positivity)
    _ = (Real.pi ^ 2 / 2 * (1 - r ^ 2) + 6 * Real.pi ^ 2 * Real.sqrt η) * R l := by
        rw [V_eq_R_pow l]; field_simp [hRpos.ne']; ring
    _ ≤ (Real.pi ^ 2 / 2 * (1 - r ^ 2) + 96 * Real.sqrt η) * R l := by
        have hpi2 : 6 * Real.pi ^ 2 ≤ 96 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hpi2, Real.sqrt_nonneg η]) hRpos.le

lemma hu_helix_lin_bound (l : ℕ) {β r η : ℝ} (hβ : 1 ≤ β) (hη0 : 0 < η)
    {γ : Mat l} (hγ : IsDensity γ)
    (hrel : relEntGibbs hγ.hermitian (H_R_herm l) β ≤ η * β * R l) :
    let α := Real.arccos r
    let δ := 2 * Real.pi / R l
    |∑ e ∈ Finset.univ.filter (fun e : E l => e.2 = 0),
      (Real.sin δ / δ) * ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)| ≤
      16 * Real.sqrt η * R l := by
  intro α δ
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hδpos : 0 < δ := by positivity
  set E0 : Finset (E l) := Finset.univ.filter (fun e : E l => e.2 = 0)
  have hE0_card : E0.card = V l := by
    dsimp only [E0]; rw [hu_E0_eq_image l, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, hu_card_X_eq_V]
  have hvH_sq : ∑ a : Fin 3, helixV l α a ^ 2 = δ ^ 2 := by
    simp [Fin.sum_univ_three, helixV]; nlinarith only [Real.sin_sq_add_cos_sq α]
  rw [← Finset.mul_sum, abs_mul]
  have hsin_le : |Real.sin δ / δ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδpos, div_le_one hδpos]
    exact (Real.abs_sin_le_abs).trans_eq (abs_of_pos hδpos)
  have hsq_J : (∑ e ∈ E0, ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)) ^ 2 ≤
      (16 * Real.sqrt η * R l) ^ 2 := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq E0 (fun _ => (1 : ℝ))
      (fun e => ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a))
    simp only [one_mul, one_pow, Finset.sum_const, hE0_card, nsmul_eq_mul, mul_one] at hcs1
    have hcs2 : ∑ e ∈ E0, (∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)) ^ 2 ≤
        δ ^ 2 * ∑ e : E l, ∑ a : Fin 3, qExpR γ (J_bond l e.1 (tip e) a) ^ 2 := by
      calc ∑ e ∈ E0, (∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)) ^ 2
          ≤ ∑ e ∈ E0, δ ^ 2 * ∑ a : Fin 3, qExpR γ (J_bond l e.1 (tip e) a) ^ 2 :=
            Finset.sum_le_sum fun e _ => by
              have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
                (helixV l α) (fun a => qExpR γ (J_bond l e.1 (tip e) a))
              rwa [hvH_sq] at hc
        _ = δ ^ 2 * ∑ e ∈ E0, ∑ a : Fin 3, qExpR γ (J_bond l e.1 (tip e) a) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ δ ^ 2 * ∑ e : E l, ∑ a : Fin 3, qExpR γ (J_bond l e.1 (tip e) a) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hl2 : ∑ e : E l, ∑ a : Fin 3, qExpR γ (J_bond l e.1 (tip e) a) ^ 2 ≤ 4 * (η * R l) :=
      (current_l2_bound l hγ hβpos).trans (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hβpos).mpr (by linarith only [hrel])) (by norm_num))
    have hbd1 : (∑ e ∈ E0, ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)) ^ 2 ≤
        16 * Real.pi ^ 2 * η * R l ^ 2 :=
      (hcs1.trans (mul_le_mul_of_nonneg_left (hcs2.trans (mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)))
        hVpos.le)).trans_eq (by dsimp only [δ]; rw [V_eq_R_pow l]; field_simp [hRpos.ne']; ring)
    have hrhs : (16 * Real.sqrt η * R l) ^ 2 = 256 * η * R l ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hη0.le]; ring
    rw [hrhs]
    have hpi2 : 16 * Real.pi ^ 2 ≤ 256 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    have hηR : 0 ≤ η * R l ^ 2 := mul_nonneg hη0.le (sq_nonneg (R l))
    calc (∑ e ∈ E0, ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)) ^ 2
        ≤ (16 * Real.pi ^ 2) * (η * R l ^ 2) := by linarith only [hbd1]
      _ ≤ 256 * (η * R l ^ 2) := mul_le_mul_of_nonneg_right hpi2 hηR
      _ = 256 * η * R l ^ 2 := by ring
  have habs_J : |∑ e ∈ E0, ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a)| ≤ 16 * Real.sqrt η * R l := by
    have hRnn : 0 ≤ 16 * Real.sqrt η * R l := by positivity
    rw [← sq_abs] at hsq_J
    nlinarith only [hsq_J, hRnn, abs_nonneg (∑ e ∈ E0, ∑ a : Fin 3, helixV l α a * qExpR γ (J_bond l e.1 (tip e) a))]
  exact (mul_le_mul hsin_le habs_J (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma hu_helix_relEnt_bound (l : ℕ) {β r η : ℝ} (hβ : 1 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη0 : 0 < η) {γ : Mat l} (hγ : IsDensity γ)
    (hrel : relEntGibbs hγ.hermitian (H_R_herm l) β ≤ η * β * R l)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    let α := Real.arccos r
    let χ := helixU l α * γ * (helixU l α)ᴴ
    ∃ hχ : IsDensity χ,
      relEntGibbs hχ.hermitian (H_R_herm l) β ≤
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η) * β * R l := by
  intro α χ
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hU_unit : (helixU l α)ᴴ * helixU l α = 1 := hu_helixU_unitary l α
  have hχ_dens : IsDensity χ := hγ.unitary_conj hU_unit
  refine ⟨hχ_dens, ?_⟩
  set δ : ℝ := 2 * Real.pi / R l
  have hδpos : 0 < δ := by positivity
  set vH : Fin 3 → ℝ := helixV l α
  have hvH_sq : ∑ a : Fin 3, vH a ^ 2 = δ ^ 2 := by
    simp [Fin.sum_univ_three, vH, helixV]; nlinarith only [Real.sin_sq_add_cos_sq α]
  have hvH_r : Real.sqrt (∑ a : Fin 3, vH a ^ 2) = δ := by rw [hvH_sq, Real.sqrt_sq hδpos.le]
  let vHat : Fin 3 → ℝ := fun a => if a = 0 then Real.sin α else if a = 2 then Real.cos α else 0
  set E0 : Finset (E l) := Finset.univ.filter (fun e : E l => e.2 = 0)
  have hEdiff : qExpR χ (H_R l) - qExpR γ (H_R l) =
      ∑ e ∈ E0, qExpR γ (twistedBond l e vH - h_bond l e.1 (tip e)) := by
    rw [hu_qExpR_unitary_conj, ← hu_qExpR_sub]
    unfold H_R
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hu_qExpR_sum]
    have hterm : ∀ e : E l,
        qExpR γ ((helixU l α)ᴴ * h_bond l e.1 (tip e) * helixU l α - h_bond l e.1 (tip e)) =
        if e.2 = 0 then qExpR γ (twistedBond l e vH - h_bond l e.1 (tip e)) else 0 := fun e => by
      by_cases he0 : e.2 = 0
      · rw [if_pos he0, hu_helix_conj_h_bond_zero l α he0]
      · rw [if_neg he0, hu_helix_conj_h_bond_ne l α he0, sub_self]; simp [qExpR]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rfl
  have hsplit : ∀ e ∈ E0, qExpR γ (twistedBond l e vH - h_bond l e.1 (tip e)) =
      ((1 - Real.cos δ) / 4) * qExpR γ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat) -
      (Real.sin δ / δ) * ∑ a : Fin 3, vH a * qExpR γ (J_bond l e.1 (tip e) a) := by
    intro e _
    have htw := twistedBond_sub_h_bond_eq l e vH (by rw [hvH_r]; exact hδpos.ne')
    dsimp only at htw; rw [hvH_r] at htw
    have hdot_eq : ((δ ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 vH * sigmaDot l (tip e) vH) =
        sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat := by
      have hv_smul : ∀ z : X l, sigmaDot l z vH = (δ : ℂ) • sigmaDot l z vHat := fun z => by
        rw [← sigmaDot_smul]
        refine congrArg (sigmaDot l z) (funext fun a => ?_)
        dsimp only [vH, helixV, vHat]; split_ifs <;> ring
      rw [hv_smul e.1, hv_smul (tip e), Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      have h1 : ((δ ^ 2 : ℝ)⁻¹ : ℂ) * (δ : ℂ) * (δ : ℂ) = 1 := by
        have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδpos.ne'
        push_cast; field_simp [hδc]
      rw [h1, one_smul]
    rw [htw, hdot_eq, hu_qExpR_sub, hu_qExpR_smul, hu_qExpR_smul, hu_qExpR_sum]
    refine congrArg₂ (· - ·) rfl (congrArg ((Real.sin δ / δ) * ·)
      (Finset.sum_congr rfl fun a _ => hu_qExpR_smul _ _ _))
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib] at hEdiff
  have hquad : ∑ e ∈ E0, ((1 - Real.cos δ) / 4) *
        qExpR γ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          sigmaDot l e.1 vHat * sigmaDot l (tip e) vHat) ≤
      (Real.pi ^ 2 / 2 * (1 - r ^ 2) + 96 * Real.sqrt η) * R l :=
    hu_helix_quad_bound l hr0 hr1 hη0 hγ hpol
  have hlin : |∑ e ∈ E0, (Real.sin δ / δ) * ∑ a : Fin 3, vH a * qExpR γ (J_bond l e.1 (tip e) a)| ≤
      16 * Real.sqrt η * R l :=
    hu_helix_lin_bound l hβ hη0 hγ hrel
  have hneg := neg_abs_le (∑ e ∈ E0, (Real.sin δ / δ) * ∑ a : Fin 3, vH a * qExpR γ (J_bond l e.1 (tip e) a))
  have hEdiff_le : qExpR χ (H_R l) - qExpR γ (H_R l) ≤
      (Real.pi ^ 2 / 2 * (1 - r ^ 2) + helixCE * Real.sqrt η) * R l := by
    have hsum1 : (Real.pi ^ 2 / 2 * (1 - r ^ 2) + 96 * Real.sqrt η) * R l + 16 * Real.sqrt η * R l ≤
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + helixCE * Real.sqrt η) * R l := by
      unfold helixCE
      have h1 : 0 ≤ (88 : ℝ) * Real.sqrt η * R l := by positivity
      linarith only [h1]
    linarith only [hEdiff, hquad, hlin, hneg, hsum1]
  have huc : relEntGibbs hχ_dens.hermitian (H_R_herm l) β =
      relEntGibbs hγ.hermitian (H_R_herm l) β + β * (qExpR χ (H_R l) - qExpR γ (H_R l)) :=
    relEntGibbs_unitary_conj hγ.hermitian (H_R_herm l) hU_unit β
  have hβE := mul_le_mul_of_nonneg_left hEdiff_le hβpos.le
  calc relEntGibbs hχ_dens.hermitian (H_R_herm l) β
      = relEntGibbs hγ.hermitian (H_R_herm l) β + β * (qExpR χ (H_R l) - qExpR γ (H_R l)) := huc
    _ ≤ η * β * R l + β * ((Real.pi ^ 2 / 2 * (1 - r ^ 2) + helixCE * Real.sqrt η) * R l) := by
        linarith only [hrel, hβE]
    _ = (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η) * β * R l := by ring

lemma hu_sum_cos_sin_zmod (l : ℕ) :
    (∑ z : ZMod (l + 3), Real.cos (2 * Real.pi * (z.val : ℝ) / R l) = 0) ∧
    (∑ z : ZMod (l + 3), Real.sin (2 * Real.pi * (z.val : ℝ) / R l) = 0) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod (l + 3)) ≠ 0 := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3), ZMod.val_zero] at hv; omega
  have hps := phase1D_sum l (1 : ZMod (l + 3))
  rw [if_neg h1ne0] at hps
  have hterm : ∀ z : ZMod (l + 3), phase1D l (1 : ZMod (l + 3)) z =
      (Real.cos (2 * Real.pi * (z.val : ℝ) / R l) : ℂ) +
      (Real.sin (2 * Real.pi * (z.val : ℝ) / R l) : ℂ) * Complex.I := fun z => by
    unfold phase1D
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3), one_mul]
    rw [show 2 * Real.pi * Complex.I * (z.val : ℂ) / (R l : ℂ) =
      ((2 * Real.pi * (z.val : ℝ) / R l : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hterm] at hps
  constructor
  · have hre := congrArg Complex.re hps
    rw [Complex.re_sum, Complex.zero_re] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at hre
    exact hre
  · have him := congrArg Complex.im hps
    rw [Complex.im_sum, Complex.zero_im] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero] at him
    exact him

noncomputable def helixVec (α θ : ℝ) (a : Fin 3) : Fin 3 → ℝ :=
  if a = 0 then fun c => if c = 0 then Real.cos θ * Real.cos α else if c = 1 then Real.sin θ else -Real.cos θ * Real.sin α
  else if a = 1 then fun c => if c = 0 then -Real.sin θ * Real.cos α else if c = 1 then Real.cos θ else Real.sin θ * Real.sin α
  else fun c => if c = 0 then Real.sin α else if c = 1 then 0 else Real.cos α

lemma hu_helixVec_sq (α θ : ℝ) (a : Fin 3) : ∑ c : Fin 3, helixVec α θ a c ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq θ
  fin_cases a <;> simp [Fin.sum_univ_three, helixVec] <;> nlinarith only [h1, h2]

lemma hu_helixVec_l1 (α θ : ℝ) (a : Fin 3) : ∑ c : Fin 3, |helixVec α θ a c| ≤ 3 := by
  have hle : ∀ c : Fin 3, |helixVec α θ a c| ≤ 1 := fun c => by
    have hsq : helixVec α θ a c ^ 2 ≤ 1 := by
      rw [← hu_helixVec_sq α θ a]
      exact Finset.single_le_sum (fun d _ => sq_nonneg (helixVec α θ a d)) (Finset.mem_univ c)
    rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (helixVec α θ a c)]
  calc ∑ c : Fin 3, |helixVec α θ a c| ≤ ∑ _c : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun c _ => hle c
    _ = 3 := by simp

lemma hu_helix_conj_pauli2 (α θ : ℝ) (a : Fin 3) :
    mat2Mul (mat2Mul (mat2Dag (mat2Mul (rot2 (axisVec 2 θ)) (rot2 (axisVec 1 α)))) (pauli2 a))
      (mat2Mul (rot2 (axisVec 2 θ)) (rot2 (axisVec 1 α))) =
      fun b1 b2 => ∑ c : Fin 3, (helixVec α θ a c : ℂ) * pauli2 c b1 b2 := by
  have hsin_a : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at h; exact h
  have hcos_a : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul' (α / 2); rw [show 2 * (α / 2) = α by ring] at h; exact h
  have hsin_t : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact h
  have hcos_t : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact h
  have hsc_a : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  have hsc_t : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hstep1 : ∀ a' : Fin 3, mat2Mul (mat2Mul (rot2 (axisVec 2 (-θ))) (pauli2 a')) (rot2 (axisVec 2 θ)) =
      fun b1 b2 =>
        if a' = 0 then (Real.cos θ : ℂ) * pauli2 0 b1 b2 + (Real.sin θ : ℂ) * pauli2 1 b1 b2
        else if a' = 1 then (-(Real.sin θ) : ℂ) * pauli2 0 b1 b2 + (Real.cos θ : ℂ) * pauli2 1 b1 b2
        else pauli2 2 b1 b2 := fun a' => by
    rw [hu_rot2_axis, hu_rot2_axis]
    funext b1 b2
    rw [hsin_t, hcos_t]
    simp only [neg_div, Real.cos_neg, Real.sin_neg]
    generalize Real.cos (θ / 2) = ct at hsc_t ⊢
    generalize Real.sin (θ / 2) = st at hsc_t ⊢
    fin_cases a' <;> cases b1 <;> cases b2 <;> apply Complex.ext <;>
      simp [mat2Mul, mat2One, pauli2, sq] <;>
      (first | ring1 | (linear_combination hsc_t; done) | (linear_combination -hsc_t; done))
  have hstep2 : ∀ c : Fin 3, mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (pauli2 c)) (rot2 (axisVec 1 α)) =
      fun b1 b2 =>
        if c = 0 then (Real.cos α : ℂ) * pauli2 0 b1 b2 - (Real.sin α : ℂ) * pauli2 2 b1 b2
        else if c = 1 then pauli2 1 b1 b2
        else (Real.sin α : ℂ) * pauli2 0 b1 b2 + (Real.cos α : ℂ) * pauli2 2 b1 b2 := fun c => by
    rw [hu_rot2_axis, hu_rot2_axis]
    funext b1 b2
    rw [hsin_a, hcos_a]
    simp only [neg_div, Real.cos_neg, Real.sin_neg]
    generalize Real.cos (α / 2) = ca at hsc_a ⊢
    generalize Real.sin (α / 2) = sa at hsc_a ⊢
    fin_cases c <;> cases b1 <;> cases b2 <;> apply Complex.ext <;>
      simp [mat2Mul, mat2One, pauli2, sq] <;>
      (first | ring1 | (linear_combination hsc_a; done) | (linear_combination -hsc_a; done))
  rw [mat2Dag_mul, hu_rot2_axis_dag, hu_rot2_axis_dag]
  have hreassoc : mat2Mul (mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (rot2 (axisVec 2 (-θ)))) (pauli2 a))
      (mat2Mul (rot2 (axisVec 2 θ)) (rot2 (axisVec 1 α))) =
      mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (mat2Mul (mat2Mul (rot2 (axisVec 2 (-θ))) (pauli2 a)) (rot2 (axisVec 2 θ))))
        (rot2 (axisVec 1 α)) := by simp only [mat2Mul_assoc]
  rw [hreassoc]
  fin_cases a
  · change mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (mat2Mul (mat2Mul (rot2 (axisVec 2 (-θ))) (pauli2 0)) (rot2 (axisVec 2 θ)))) (rot2 (axisVec 1 α)) =
      fun b1 b2 => ∑ c : Fin 3, (helixVec α θ 0 c : ℂ) * pauli2 c b1 b2
    rw [hstep1 0]
    have hlin : mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (fun b1 b2 => (Real.cos θ : ℂ) * pauli2 0 b1 b2 + (Real.sin θ : ℂ) * pauli2 1 b1 b2))
        (rot2 (axisVec 1 α)) =
      fun b1 b2 => (Real.cos θ : ℂ) * mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (pauli2 0)) (rot2 (axisVec 1 α)) b1 b2 +
        (Real.sin θ : ℂ) * mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (pauli2 1)) (rot2 (axisVec 1 α)) b1 b2 := by
      funext b1 b2; unfold mat2Mul; ring
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [hlin, hstep2 0, hstep2 1]
    funext b1 b2; simp [Fin.sum_univ_three, helixVec]; ring
  · change mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (mat2Mul (mat2Mul (rot2 (axisVec 2 (-θ))) (pauli2 1)) (rot2 (axisVec 2 θ)))) (rot2 (axisVec 1 α)) =
      fun b1 b2 => ∑ c : Fin 3, (helixVec α θ 1 c : ℂ) * pauli2 c b1 b2
    rw [hstep1 1]
    have hlin : mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (fun b1 b2 => (-(Real.sin θ) : ℂ) * pauli2 0 b1 b2 + (Real.cos θ : ℂ) * pauli2 1 b1 b2))
        (rot2 (axisVec 1 α)) =
      fun b1 b2 => (-(Real.sin θ) : ℂ) * mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (pauli2 0)) (rot2 (axisVec 1 α)) b1 b2 +
        (Real.cos θ : ℂ) * mat2Mul (mat2Mul (rot2 (axisVec 1 (-α))) (pauli2 1)) (rot2 (axisVec 1 α)) b1 b2 := by
      funext b1 b2; unfold mat2Mul; ring
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [hlin, hstep2 0, hstep2 1]
    funext b1 b2; simp [Fin.sum_univ_three, helixVec]; ring
  · change mat2Mul (mat2Mul (rot2 (axisVec 1 (-α)))
        (mat2Mul (mat2Mul (rot2 (axisVec 2 (-θ))) (pauli2 2)) (rot2 (axisVec 2 θ)))) (rot2 (axisVec 1 α)) =
      fun b1 b2 => ∑ c : Fin 3, (helixVec α θ 2 c : ℂ) * pauli2 c b1 b2
    rw [hstep1 2]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [hstep2 2]
    funext b1 b2; simp [Fin.sum_univ_three, helixVec]

lemma hu_helix_conj_sigma (l : ℕ) (α : ℝ) (x : X l) (a : Fin 3) :
    (helixU l α)ᴴ * sigma l x a * helixU l α = sigmaDot l x (helixVec α (helixTheta l x) a) := by
  have hUh : (helixU l α)ᴴ = siteProd l (fun z => mat2Dag (helixU2 l α z)) :=
    siteProd_conjTranspose l (helixU2 l α)
  have hU : helixU l α = (siteProd l (fun z => mat2Dag (helixU2 l α z)))ᴴ := by
    rw [← hUh, Matrix.conjTranspose_conjTranspose]
  rw [hUh, hU, sigma,
    siteProd_conj_siteOp (fun z => mat2Dag (helixU2 l α z))
      (fun z => by rw [mat2Dag_dag]; exact hu_helixU2_unitary l α z) x (pauli2 a),
    mat2Dag_dag, sigmaDot_eq_siteOp]
  exact congrArg (siteOp l x) (hu_helix_conj_pauli2 α (helixTheta l x) a)

noncomputable def helixS (l : ℕ) (a : Fin 3) : Mat l :=
  (((V l : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : X l, sigma l x a

lemma hu_helixS_herm (l : ℕ) (a : Fin 3) : (helixS l a).IsHermitian := by
  unfold Matrix.IsHermitian helixS
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  refine congrArg₂ HSMul.hSMul (by simp) (Finset.sum_congr rfl fun x _ => (sigma_herm l x a).eq)

lemma hu_helixS_opNorm_le (l : ℕ) (a : Fin 3) : opNorm (helixS l a) ≤ 1 := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  unfold helixS
  rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le)]
  have hsig : ∀ x : X l, opNorm (sigma l x a) ≤ 1 := fun x => by
    have hs : sigma l x a = sigmaDot l x (fun c => if c = a then 1 else 0) := by
      unfold sigmaDot; rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hs]; refine (sigmaDot_opNorm_le l x _).trans ?_
    have h1 : ∑ c : Fin 3, (if c = a then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single a]; simp; intro c _ hca; simp [hca]; intro h; exact absurd (Finset.mem_univ a) h
    rw [h1, Real.sqrt_one]
  calc (V l : ℝ)⁻¹ * opNorm (∑ x : X l, sigma l x a)
      ≤ (V l : ℝ)⁻¹ * ∑ _x : X l, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((opNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hsig x))
          (inv_nonneg.mpr hVpos.le)
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, hu_card_X_eq_V, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hVpos.ne']

lemma hu_sum_helixS_sq_eq (l : ℕ) :
    ∑ a : Fin 3, helixS l a * helixS l a = ((4 / (V l : ℝ) ^ 2 : ℝ) : ℂ) • L_sq l := by
  have hS : ∀ a : Fin 3, helixS l a = ((2 / (V l : ℝ) : ℝ) : ℂ) • L_op l a := fun a => by
    unfold helixS L_op spinOp
    rw [← Finset.smul_sum, smul_smul]
    refine congrArg (· • ∑ x : X l, sigma l x a) ?_
    rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by ring)
  unfold L_sq; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hS a, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine congrArg (· • (L_op l a * L_op l a)) ?_
  rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by ring)

lemma hu_sum_helixVec_e3 (l : ℕ) (α : ℝ) (a : Fin 3) :
    (V l : ℝ)⁻¹ * ∑ x : X l, helixVec α (helixTheta l x) a 2 =
      if a = 2 then Real.cos α else 0 := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hsum_X : ∀ f : ZMod (l + 3) → ℝ,
      ∑ x : X l, f (x 0) = ((l + 3) ^ 2 : ℝ) * ∑ z : ZMod (l + 3), f z := fun f => by
    let e : X l ≃ ZMod (l + 3) × (ZMod (l + 3) × ZMod (l + 3)) :=
      { toFun := fun x => (x 0, (x 1, x 2))
        invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b, c⟩ => rfl }
    rw [Fintype.sum_equiv e (fun x => f (x 0)) (fun p => f p.1) (fun _ => rfl), Fintype.sum_prod_type]
    have hcard : ∀ z : ZMod (l + 3), ∑ _q : ZMod (l + 3) × ZMod (l + 3), f z = ((l + 3) ^ 2 : ℝ) * f z := fun z => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]; push_cast; ring
    simp_rw [hcard, ← Finset.mul_sum]
  rcases hu_sum_cos_sin_zmod l with ⟨hcos0, hsin0⟩
  fin_cases a
  · have h0 : ∀ x : X l, helixVec α (helixTheta l x) 0 2 =
        -(Real.sin α * Real.cos (2 * Real.pi * ((x 0).val : ℝ) / R l)) := fun x => by
      simp [helixVec, helixTheta]; ring
    change (V l : ℝ)⁻¹ * ∑ x : X l, helixVec α (helixTheta l x) 0 2 = 0
    simp_rw [h0, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hsum_X (fun z => Real.cos (2 * Real.pi * (z.val : ℝ) / R l)), hcos0]
    ring
  · have h1 : ∀ x : X l, helixVec α (helixTheta l x) 1 2 =
        Real.sin α * Real.sin (2 * Real.pi * ((x 0).val : ℝ) / R l) := fun x => by
      simp [helixVec, helixTheta]; ring
    change (V l : ℝ)⁻¹ * ∑ x : X l, helixVec α (helixTheta l x) 1 2 = 0
    simp_rw [h1, ← Finset.mul_sum]
    rw [hsum_X (fun z => Real.sin (2 * Real.pi * (z.val : ℝ) / R l)), hsin0]
    ring
  · have h2 : ∀ x : X l, helixVec α (helixTheta l x) 2 2 = Real.cos α := fun x => by
      simp [helixVec]
    change (V l : ℝ)⁻¹ * ∑ x : X l, helixVec α (helixTheta l x) 2 2 = Real.cos α
    simp_rw [h2, Finset.sum_const, Finset.card_univ, hu_card_X_eq_V, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]

lemma hu_helix_var_bound (l : ℕ) {r η : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη0 : 0 < η)
    {γ : Mat l} (hγ : IsDensity γ)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    let α := Real.arccos r
    let χ := helixU l α * γ * (helixU l α)ᴴ
    let v0 : Vec3 := fun a => if a = 2 then r else 0
    ∑ a : Fin 3, qExpR χ ((helixS l a - (v0 a : ℂ) • 1) * (helixS l a - (v0 a : ℂ) • 1)) ≤
      54 * (Real.sqrt η + 1 / (V l : ℝ)) := by
  intro α χ v0
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hcos_α : Real.cos α = r := Real.cos_arccos (by linarith only [hr0]) hr1
  have hU_unit : (helixU l α)ᴴ * helixU l α = 1 := hu_helixU_unitary l α
  have hterm : ∀ a : Fin 3,
      qExpR χ ((helixS l a - (v0 a : ℂ) • 1) * (helixS l a - (v0 a : ℂ) • 1)) ≤
        18 * Real.sqrt η + 4 / (V l : ℝ) := by
    intro a
    let D : X l → Mat l := fun x =>
      sigmaDot l x (helixVec α (helixTheta l x) a) - (helixVec α (helixTheta l x) a 2 : ℂ) • 1
    have hD_norm : ∀ x : X l, opNorm (D x) ≤ 2 := fun x => by
      dsimp only [D]
      have h1 : opNorm (sigmaDot l x (helixVec α (helixTheta l x) a)) ≤ 1 :=
        (sigmaDot_opNorm_le l x _).trans (by rw [hu_helixVec_sq, Real.sqrt_one])
      have h2 : opNorm ((helixVec α (helixTheta l x) a 2 : ℂ) • (1 : Mat l)) ≤ 1 := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |helixVec α (helixTheta l x) a 2| ≤ 1 := by
          have hsq : helixVec α (helixTheta l x) a 2 ^ 2 ≤ 1 := by
            rw [← hu_helixVec_sq α (helixTheta l x) a]
            exact Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ 2)
          rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (helixVec α (helixTheta l x) a 2)]
        exact (mul_le_mul habs (opNorm_one_le (n := Cfg l)) (opNorm_nonneg _) zero_le_one).trans_eq (mul_one _)
      linarith only [h1, h2, opNorm_sub_le (sigmaDot l x (helixVec α (helixTheta l x) a))
        ((helixVec α (helixTheta l x) a 2 : ℂ) • (1 : Mat l))]
    have hconj_A : (helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * helixU l α =
        (((V l : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : X l, D x := by
      have hv0_eq : v0 a = (V l : ℝ)⁻¹ * ∑ x : X l, helixVec α (helixTheta l x) a 2 := by
        rw [hu_sum_helixVec_e3 l α a, hcos_α]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_unit]
      unfold helixS
      rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hu_helix_conj_sigma]
      rw [hv0_eq, Complex.ofReal_mul, Complex.ofReal_sum, ← smul_smul, Finset.sum_smul, ← smul_sub,
        ← Finset.sum_sub_distrib]
    have hq_exp : qExpR χ ((helixS l a - (v0 a : ℂ) • 1) * (helixS l a - (v0 a : ℂ) • 1)) =
        (V l : ℝ)⁻¹ ^ 2 * ∑ x : X l, ∑ y : X l, qExpR γ (D x * D y) := by
      rw [hu_qExpR_unitary_conj,
        show (helixU l α)ᴴ * ((helixS l a - (v0 a : ℂ) • 1) * (helixS l a - (v0 a : ℂ) • 1)) * helixU l α =
          ((helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * helixU l α) *
          ((helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * helixU l α) by
            rw [show ((helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * helixU l α) *
                ((helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * helixU l α) =
              (helixU l α)ᴴ * (helixS l a - (v0 a : ℂ) • 1) * (helixU l α * (helixU l α)ᴴ) *
                (helixS l a - (v0 a : ℂ) • 1) * helixU l α by simp only [mul_assoc],
              hu_helixU_unitary_right, Matrix.mul_one]; simp only [mul_assoc],
        hconj_A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show (((V l : ℝ)⁻¹ : ℝ) : ℂ) * (((V l : ℝ)⁻¹ : ℝ) : ℂ) = (((V l : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by
          rw [← Complex.ofReal_mul, ← sq],
        hu_qExpR_smul, Finset.sum_mul, hu_qExpR_sum]
      refine congrArg ((V l : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [Finset.mul_sum, hu_qExpR_sum]
    have hdiag : ∀ x : X l, qExpR γ (D x * D x) ≤ 4 := fun x =>
      ((le_abs_self _).trans (abs_qExpR_le_opNorm hγ _)).trans
        ((opNorm_mul_le _ _).trans (by nlinarith only [hD_norm x, opNorm_nonneg (D x)]))
    have hoff : ∀ x y : X l, x ≠ y → qExpR γ (D x * D y) ≤ 18 * Real.sqrt (q_site l γ x e3Vec) := by
      intro x y hxy
      set Dy : Mat l := D y
      have hcomm : Dy * sigmaDot l x e3Vec = sigmaDot l x e3Vec * Dy := by
        dsimp only [Dy, D]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          sigmaDot_eq_siteOp, sigmaDot_eq_siteOp, siteOp_comm_ne l hxy.symm]
      have hde : qExp γ (D x * Dy) =
          ∑ c : Fin 3, (helixVec α (helixTheta l x) a c : ℂ) *
            (qExp γ (sigma l x c * Dy) - (e3Vec c : ℂ) * qExp γ Dy) := by
        have hDx : D x = sigmaDot l x (helixVec α (helixTheta l x) a) -
            (helixVec α (helixTheta l x) a 2 : ℂ) • 1 := rfl
        rw [hDx, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hu_qExp_sub, hu_qExp_smul]
        unfold sigmaDot
        rw [Finset.sum_mul, hu_qExp_sum]
        have h2 : (helixVec α (helixTheta l x) a 2 : ℂ) * qExp γ Dy =
            ∑ c : Fin 3, (helixVec α (helixTheta l x) a c : ℂ) * ((e3Vec c : ℂ) * qExp γ Dy) := by
          simp [Fin.sum_univ_three, e3Vec]
        rw [h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_mul, hu_qExp_smul]; ring
      have hbd : ‖qExp γ (D x * Dy)‖ ≤ 18 * Real.sqrt (q_site l γ x e3Vec) := by
        rw [hde]
        calc ‖∑ c : Fin 3, _‖
            ≤ ∑ c : Fin 3, ‖(helixVec α (helixTheta l x) a c : ℂ) *
                (qExp γ (sigma l x c * Dy) - (e3Vec c : ℂ) * qExp γ Dy)‖ := norm_sum_le _ _
          _ ≤ ∑ c : Fin 3, |helixVec α (helixTheta l x) a c| * (6 * Real.sqrt (q_site l γ x e3Vec)) :=
              Finset.sum_le_sum fun c _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hf := factorize_sigma_left l hγ x hu_e3Vec_sq c Dy hcomm
                have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
                  have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                  linarith only [this]
                have h1 : 2 * Real.sqrt 2 * opNorm Dy * Real.sqrt (q_site l γ x e3Vec) ≤
                    6 * Real.sqrt (q_site l γ x e3Vec) := by
                  have hDy : opNorm Dy ≤ 2 := hD_norm y
                  have := mul_le_mul_of_nonneg_left hDy (by positivity : 0 ≤ 2 * Real.sqrt 2)
                  nlinarith only [this, h4s2, Real.sqrt_nonneg (q_site l γ x e3Vec)]
                exact hf.trans h1
          _ = (∑ c : Fin 3, |helixVec α (helixTheta l x) a c|) * (6 * Real.sqrt (q_site l γ x e3Vec)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 3 * (6 * Real.sqrt (q_site l γ x e3Vec)) :=
              mul_le_mul_of_nonneg_right (hu_helixVec_l1 α (helixTheta l x) a) (by positivity)
          _ = 18 * Real.sqrt (q_site l γ x e3Vec) := by ring
      exact ((le_abs_self _).trans (Complex.abs_re_le_norm (qExp γ (D x * Dy)))).trans hbd
    rw [hq_exp]
    have hsum_xy : ∑ x : X l, ∑ y : X l, qExpR γ (D x * D y) ≤
        4 * (V l : ℝ) + 18 * (V l : ℝ) * ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := by
      have hx_bd : ∀ x : X l, ∑ y : X l, qExpR γ (D x * D y) ≤
          4 + 18 * (V l : ℝ) * Real.sqrt (q_site l γ x e3Vec) := fun x => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have herase : ∑ y ∈ Finset.univ.erase x, qExpR γ (D x * D y) ≤
            18 * (V l : ℝ) * Real.sqrt (q_site l γ x e3Vec) := by
          calc ∑ y ∈ Finset.univ.erase x, qExpR γ (D x * D y)
              ≤ ∑ _y ∈ Finset.univ.erase x, (18 * Real.sqrt (q_site l γ x e3Vec)) :=
                Finset.sum_le_sum fun y hy => hoff x y (Finset.ne_of_mem_erase hy).symm
            _ = ((Finset.univ.erase x).card : ℝ) * (18 * Real.sqrt (q_site l γ x e3Vec)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (V l : ℝ) * (18 * Real.sqrt (q_site l γ x e3Vec)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hc : (Finset.univ.erase x).card ≤ V l := by
                  rw [← hu_card_X_eq_V l, ← Finset.card_univ]; exact Finset.card_le_card (Finset.erase_subset _ _)
                exact_mod_cast hc
            _ = 18 * (V l : ℝ) * Real.sqrt (q_site l γ x e3Vec) := by ring
        linarith only [hdiag x, herase]
      calc ∑ x : X l, ∑ y : X l, qExpR γ (D x * D y)
          ≤ ∑ x : X l, (4 + 18 * (V l : ℝ) * Real.sqrt (q_site l γ x e3Vec)) :=
            Finset.sum_le_sum fun x _ => hx_bd x
        _ = 4 * (V l : ℝ) + 18 * (V l : ℝ) * ∑ x : X l, Real.sqrt (q_site l γ x e3Vec) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hu_card_X_eq_V,
              nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hsqrt_le := hu_sum_sqrt_q_le l hγ hη0.le hpol
    calc (V l : ℝ)⁻¹ ^ 2 * ∑ x : X l, ∑ y : X l, qExpR γ (D x * D y)
        ≤ (V l : ℝ)⁻¹ ^ 2 * (4 * (V l : ℝ) + 18 * (V l : ℝ) * ((V l : ℝ) * Real.sqrt η)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hsum_xy, hsqrt_le, hVpos]) (sq_nonneg _)
      _ = 18 * Real.sqrt η + 4 / (V l : ℝ) := by field_simp [hVpos.ne']; ring
  calc ∑ a : Fin 3, qExpR χ ((helixS l a - (v0 a : ℂ) • 1) * (helixS l a - (v0 a : ℂ) • 1))
      ≤ ∑ _a : Fin 3, (18 * Real.sqrt η + 4 / (V l : ℝ)) := Finset.sum_le_sum fun a _ => hterm a
    _ = 54 * Real.sqrt η + 12 / (V l : ℝ) := by simp; ring
    _ ≤ 54 * (Real.sqrt η + 1 / (V l : ℝ)) := by
        have h1 : 0 ≤ 1 / (V l : ℝ) := by positivity
        have h2 : 12 / (V l : ℝ) = 12 * (1 / (V l : ℝ)) := by ring
        linarith only [h1, h2]

lemma hu_helix_sector_conc (l : ℕ) {r δ η : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) (hη0 : 0 < η) (hVδ : 4 / (V l : ℝ) ≤ δ ^ 2)
    {γ : Mat l} (hγ : IsDensity γ)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    let α := Real.arccos r
    let χ := helixU l α * γ * (helixU l α)ᴴ
    let S_good : Finset ℕ := (Finset.range (V l / 2 + 1)).filter fun q : ℕ => |1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ
    let P_good : Mat l := ∑ q ∈ S_good, P_sec l q
    1 - qExpR χ P_good ≤ helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4 := by
  intro α χ S_good P_good
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hχ_dens : IsDensity χ := hγ.unitary_conj (hu_helixU_unitary l α)
  let v0 : Vec3 := fun a => if a = 2 then r else 0
  let A : Fin 3 → Mat l := fun a => helixS l a - (v0 a : ℂ) • 1
  have hA_herm : ∀ a : Fin 3, (A a).IsHermitian := fun a => by
    unfold Matrix.IsHermitian; dsimp only [A]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (hu_helixS_herm l a).eq]
    simp
  have hA_norm : ∀ a : Fin 3, opNorm (A a) ≤ 2 := fun a => by
    dsimp only [A]
    have h1 := hu_helixS_opNorm_le l a
    have hv : |v0 a| ≤ 1 := by
      dsimp only [v0]; split_ifs
      · rw [abs_of_nonneg hr0]; exact hr1
      · simp
    have h2 : opNorm ((v0 a : ℂ) • (1 : Mat l)) ≤ 1 := by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hv (opNorm_one_le (n := Cfg l)) (opNorm_nonneg _) zero_le_one).trans_eq (mul_one _)
    linarith only [h1, h2, opNorm_sub_le (helixS l a) ((v0 a : ℂ) • (1 : Mat l))]
  set B : Mat l := ((4 / (V l : ℝ) ^ 2 : ℝ) : ℂ) • L_sq l - ((r ^ 2 : ℝ) : ℂ) • 1
  set Xm : Mat l := ∑ a : Fin 3, A a * A a
  set Ym : Mat l := ((2 * r : ℝ) : ℂ) • A 2
  have hB_eq : B = Xm + Ym := by
    have hS_exp : ∀ a : Fin 3, helixS l a * helixS l a =
        A a * A a + ((2 * v0 a : ℝ) : ℂ) • A a + ((v0 a ^ 2 : ℝ) : ℂ) • 1 := fun a => by
      have hs : helixS l a = A a + (v0 a : ℂ) • 1 := by dsimp only [A]; abel
      rw [hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext η ζ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hsum : ∑ a : Fin 3, helixS l a * helixS l a = Xm + Ym + ((r ^ 2 : ℝ) : ℂ) • 1 := by
      simp_rw [hS_exp, Finset.sum_add_distrib]
      have hY : ∑ a : Fin 3, ((2 * v0 a : ℝ) : ℂ) • A a = Ym := by
        rw [Fin.sum_univ_three]
        have h0 : v0 0 = 0 := by simp [v0]
        have h1 : v0 1 = 0 := by simp [v0]
        have h2 : v0 2 = r := by simp [v0]
        rw [h0, h1, h2]
        simp only [mul_zero, Complex.ofReal_zero, zero_smul, zero_add]
        rfl
      have hR : ∑ a : Fin 3, ((v0 a ^ 2 : ℝ) : ℂ) • (1 : Mat l) = ((r ^ 2 : ℝ) : ℂ) • 1 := by
        rw [Fin.sum_univ_three]
        have h0 : v0 0 = 0 := by simp [v0]
        have h1 : v0 1 = 0 := by simp [v0]
        have h2 : v0 2 = r := by simp [v0]
        rw [h0, h1, h2]
        simp only [zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero, zero_smul, zero_add]
      rw [hY, hR]
    dsimp only [B]; rw [← hu_sum_helixS_sq_eq l, hsum]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hXm_psd : Xm.PosSemidef := by
    dsimp only [Xm]
    refine Finset.sum_induction (fun a : Fin 3 => A a * A a) (fun M : Mat l => M.PosSemidef)
      (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero fun a _ => ?_
    rw [show A a * A a = (A a)ᴴ * A a by rw [(hA_herm a).eq]]
    exact Matrix.posSemidef_conjTranspose_mul_self (A a)
  have hXm_norm : opNorm Xm ≤ 12 := by
    dsimp only [Xm]
    calc opNorm (∑ a : Fin 3, A a * A a)
        ≤ ∑ a : Fin 3, opNorm (A a * A a) := opNorm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun a _ =>
          (opNorm_mul_le _ _).trans (by nlinarith only [hA_norm a, opNorm_nonneg (A a)])
      _ = 12 := by simp; norm_num
  have hYm_herm : Ym.IsHermitian := by
    unfold Matrix.IsHermitian; dsimp only [Ym]
    rw [Matrix.conjTranspose_smul, (hA_herm 2).eq]; simp
  have hB2_bd : qExpR χ (B * B) ≤ 1728 * (Real.sqrt η + 1 / (V l : ℝ)) := by
    rw [hB_eq]
    have h1 := hu_add_sq_le hχ_dens.psd hXm_psd.isHermitian hYm_herm
    have h2 := hu_psd_sq_le hχ_dens.psd hXm_psd hXm_norm
    have h3 : qExpR χ (Ym * Ym) ≤ 4 * qExpR χ Xm := by
      have hYY : Ym * Ym = ((4 * r ^ 2 : ℝ) : ℂ) • (A 2 * A 2) := by
        dsimp only [Ym]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        refine congrArg (· • (A 2 * A 2)) ?_
        rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by ring)
      rw [hYY, hu_qExpR_smul]
      have hA2_nn : 0 ≤ qExpR χ (A 2 * A 2) := by
        rw [show A 2 * A 2 = (A 2)ᴴ * A 2 by rw [(hA_herm 2).eq]]
        exact qExpR_nonneg_of_posSemidef hχ_dens.psd (Matrix.posSemidef_conjTranspose_mul_self _)
      have hle_sum : qExpR χ (A 2 * A 2) ≤ qExpR χ Xm := by
        dsimp only [Xm]; rw [hu_qExpR_sum]
        exact Finset.single_le_sum (f := fun a : Fin 3 => qExpR χ (A a * A a)) (fun a _ => by
          rw [show A a * A a = (A a)ᴴ * A a by rw [(hA_herm a).eq]]
          exact qExpR_nonneg_of_posSemidef hχ_dens.psd (Matrix.posSemidef_conjTranspose_mul_self _))
          (Finset.mem_univ (2 : Fin 3))
      have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
      nlinarith only [hA2_nn, hle_sum, hr2]
    have hXm_le : qExpR χ Xm ≤ 54 * (Real.sqrt η + 1 / (V l : ℝ)) := by
      dsimp only [Xm]; rw [hu_qExpR_sum]
      exact hu_helix_var_bound l hr0 hr1 hη0 hγ hpol
    linarith only [h1, h2, h3, hXm_le]
  let lam : ℕ → ℝ := fun q => (4 / (V l : ℝ) ^ 2) * casEig l q - r ^ 2
  have hBP : ∀ q : ℕ, B * P_sec l q = (lam q : ℂ) • P_sec l q := fun q => by
    dsimp only [B, lam]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, L_sq_mul_P_sec, smul_smul,
      Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]
  have hB2_spec : B * B = ∑ q ∈ Finset.range (V l / 2 + 1), ((lam q ^ 2 : ℝ) : ℂ) • P_sec l q := by
    calc B * B = B * B * 1 := (Matrix.mul_one _).symm
      _ = B * B * ∑ q ∈ Finset.range (V l / 2 + 1), P_sec l q := by rw [sum_P_sec_eq_one]
      _ = ∑ q ∈ Finset.range (V l / 2 + 1), B * (B * P_sec l q) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]
      _ = ∑ q ∈ Finset.range (V l / 2 + 1), ((lam q ^ 2 : ℝ) : ℂ) • P_sec l q :=
          Finset.sum_congr rfl fun q _ => by
            rw [hBP q, Matrix.mul_smul, hBP q, smul_smul, ← Complex.ofReal_mul, ← sq]
  set S_bad : Finset ℕ := (Finset.range (V l / 2 + 1)).filter fun q : ℕ => ¬(|1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ)
  have hbad_lam : ∀ q ∈ S_bad, δ ^ 4 / 4 ≤ lam q ^ 2 := by
    intro q hq
    have hq_le : 2 * q ≤ V l := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1); omega
    have hge_δ : δ ≤ |1 - 2 * (q : ℝ) / (V l : ℝ) - r| := not_lt.mp (Finset.mem_filter.mp hq).2
    set m : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
    have hm0 : 0 ≤ m := by
      dsimp only [m]
      have h2q : 2 * (q : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hq_le
      rw [sub_nonneg, div_le_one hVpos]; exact h2q
    have hm1 : m ≤ 1 := by
      dsimp only [m]; have hnn : 0 ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
      linarith only [hnn]
    have hlam_eq : lam q = m ^ 2 - r ^ 2 + 2 * m / (V l : ℝ) := by
      dsimp only [lam, m]; unfold casEig jVal; field_simp [hVpos.ne']; ring
    rw [hlam_eq]
    rcases le_or_gt r m with hrm | hmr
    · rw [abs_of_nonneg (by linarith only [hrm])] at hge_δ
      have h1 : δ ^ 2 ≤ m ^ 2 - r ^ 2 := by
        have hfac : m ^ 2 - r ^ 2 = (m - r) * (m + r) := by ring
        rw [hfac]; nlinarith only [hge_δ, hr0, hm0, hδ]
      have h2 : 0 ≤ 2 * m / (V l : ℝ) := by positivity
      have h3 : δ ^ 2 / 2 ≤ m ^ 2 - r ^ 2 + 2 * m / (V l : ℝ) := by linarith only [h1, h2, sq_nonneg δ]
      nlinarith only [h3, sq_nonneg δ]
    · rw [abs_of_neg (by linarith only [hmr])] at hge_δ
      have h1 : δ ^ 2 ≤ r ^ 2 - m ^ 2 := by
        have hfac : r ^ 2 - m ^ 2 = (r - m) * (r + m) := by ring
        rw [hfac]; nlinarith only [hge_δ, hr0, hm0, hδ]
      have h2 : 2 * m / (V l : ℝ) ≤ 2 / (V l : ℝ) := div_le_div_of_nonneg_right (by linarith only [hm1]) hVpos.le
      have h2V : 2 / (V l : ℝ) ≤ δ ^ 2 / 2 := by
        have hhalf : 2 / (V l : ℝ) = (4 / (V l : ℝ)) / 2 := by ring
        linarith only [hVδ, hhalf]
      have h3 : δ ^ 2 / 2 ≤ -(m ^ 2 - r ^ 2 + 2 * m / (V l : ℝ)) := by linarith only [h1, h2, h2V]
      nlinarith only [h3, sq_nonneg δ]
  have h1_sub : 1 - qExpR χ P_good = ∑ q ∈ S_bad, qExpR χ (P_sec l q) := by
    have hsum1 : ∑ q ∈ Finset.range (V l / 2 + 1), qExpR χ (P_sec l q) = 1 := by
      rw [← hu_qExpR_sum, sum_P_sec_eq_one, hu_qExpR_one hχ_dens]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (V l / 2 + 1))
      (fun q => |1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ) (fun q => qExpR χ (P_sec l q))
    dsimp only [P_good]; rw [hu_qExpR_sum]
    change 1 - ∑ q ∈ S_good, qExpR χ (P_sec l q) = ∑ q ∈ S_bad, qExpR χ (P_sec l q)
    linarith only [hsum1, hpart]
  have hmarkov : (δ ^ 4 / 4) * (1 - qExpR χ P_good) ≤ qExpR χ (B * B) := by
    rw [h1_sub, hB2_spec, hu_qExpR_sum, Finset.mul_sum]
    have hsub : ∑ q ∈ S_bad, (δ ^ 4 / 4) * qExpR χ (P_sec l q) ≤
        ∑ q ∈ S_bad, lam q ^ 2 * qExpR χ (P_sec l q) :=
      Finset.sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_right (hbad_lam q hq) (qExpR_nonneg_of_posSemidef hχ_dens.psd (P_sec_psd l q))
    have hle_all : ∑ q ∈ S_bad, lam q ^ 2 * qExpR χ (P_sec l q) ≤
        ∑ q ∈ Finset.range (V l / 2 + 1), lam q ^ 2 * qExpR χ (P_sec l q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
        mul_nonneg (sq_nonneg _) (qExpR_nonneg_of_posSemidef hχ_dens.psd (P_sec_psd l q))
    have heq_r : ∑ q ∈ Finset.range (V l / 2 + 1), qExpR χ (((lam q ^ 2 : ℝ) : ℂ) • P_sec l q) =
        ∑ q ∈ Finset.range (V l / 2 + 1), lam q ^ 2 * qExpR χ (P_sec l q) :=
      Finset.sum_congr rfl fun q _ => hu_qExpR_smul _ _ _
    rw [heq_r]; exact hsub.trans hle_all
  have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ 4
  have hfinal := hmarkov.trans hB2_bd
  rw [le_div_iff₀ hδ4_pos]
  unfold helixCS
  have hnn : 0 ≤ Real.sqrt η + 1 / (V l : ℝ) := by positivity
  linarith only [hfinal, hnn]

theorem exists_good_sector_of_polarized (l : ℕ) {β r δ η : ℝ}
    (hβ : 1 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hη0 : 0 < η) (_hη1 : η ≤ 1)
    (hVδ : 4 / (V l : ℝ) ≤ δ ^ 2)
    (hsmall : helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4 ≤ 1 / 2)
    {γ : Mat l} (hγ : IsDensity γ)
    (hrel : relEntGibbs hγ.hermitian (H_R_herm l) β ≤ η * β * R l)
    (hpol : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η) :
    ∃ q : ℕ, 2 * q ≤ V l ∧ |1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ ∧
      -Real.log (pr l β q) / (β * R l) ≤
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η + Real.log 2 / (β * R l)) /
          (1 - helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4) +
        Real.log ((V l : ℝ) + 1) / (β * R l) := by
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hβR_pos : 0 < β * R l := mul_pos hβpos hRpos
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  set α : ℝ := Real.arccos r
  set χ : Mat l := helixU l α * γ * (helixU l α)ᴴ
  have hχ_ex : ∃ hχ : IsDensity χ,
      relEntGibbs hχ.hermitian (H_R_herm l) β ≤
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η) * β * R l :=
    hu_helix_relEnt_bound l hβ hr0 hr1 hη0 hγ hrel hpol
  rcases hχ_ex with ⟨hχ_dens, hχ_rel⟩
  set S_good : Finset ℕ := (Finset.range (V l / 2 + 1)).filter fun q => |1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ
  set P_good : Mat l := ∑ q ∈ S_good, P_sec l q
  set epsS : ℝ := helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4
  have hconc : 1 - qExpR χ P_good ≤ epsS := hu_helix_sector_conc l hr0 hr1 hδ hη0 hVδ hγ hpol
  have h1m_pos : 0 < 1 - epsS := by linarith only [hsmall]
  have hq_ge : 1 - epsS ≤ qExpR χ P_good := by linarith only [hconc]
  have hS_ne : S_good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hP0 : P_good = 0 := by dsimp only [P_good]; rw [hemp, Finset.sum_empty]
    have hq0 : qExpR χ P_good = 0 := by rw [hP0]; simp [qExpR]
    linarith only [hq0, hq_ge, h1m_pos]
  have hP_herm : P_good.IsHermitian :=
    hu_proj_sum_herm S_good (P_sec l) fun q _ => P_sec_herm l q
  have hP_idemp : P_good * P_good = P_good :=
    hu_proj_sum_idemp S_good (P_sec l) (fun q _ => P_sec_idemp l q) fun p hp q hq hne => by
      have hp2 : 2 * p ≤ V l := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1); omega
      have hq2 : 2 * q ≤ V l := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1); omega
      exact P_sec_orth hp2 hq2 hne
  have hP_comm : P_good * H_R l = H_R l * P_good :=
    hu_proj_sum_comm S_good (P_sec l) (H_R l) fun q _ => P_sec_comm_H_R l q
  have hZpos : 0 < gibbsZ (H_R_herm l) β := gibbsZ_pos (H_R_herm l) β
  set p_good : ℝ := (P_good * gibbsMat (H_R_herm l) β).trace.re / gibbsZ (H_R_herm l) β
  have hp_eq : p_good = ∑ q ∈ S_good, pr l β q := by
    dsimp only [p_good, P_good]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : 2 * q ≤ V l := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1); omega
    rw [sector_trace_eq l β hq2, gibbsZ_H_R]; rfl
  have hpr_pos : ∀ q ∈ S_good, 0 < pr l β q := fun q hq => by
    have hq2 : 2 * q ≤ V l := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1); omega
    have h1 := sector_Z_pos l β hβpos hq2
    rw [sector_trace_eq l β hq2] at h1
    have hZ : 0 < Z l β := by rw [← gibbsZ_H_R]; exact hZpos
    unfold pr; exact div_pos h1 hZ
  have hp_pos : 0 < p_good := by
    rw [hp_eq]; exact Finset.sum_pos hpr_pos hS_ne
  have hp_le1 : p_good ≤ 1 := by
    dsimp only [p_good]
    rw [div_le_one hZpos]
    have hQ_psd : (1 - P_good).PosSemidef := by
      have hQh : (1 - P_good).IsHermitian := by
        unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
      rw [show 1 - P_good = (1 - P_good)ᴴ * (1 - P_good) by rw [hQh.eq, proj_comp_idemp hP_idemp]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnn := qExpR_nonneg_of_posSemidef (gibbsMat_posSemidef (H_R_herm l) β) hQ_psd
    unfold qExpR at hnn
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, gibbsMat_trace, Complex.ofReal_re,
      Matrix.trace_mul_comm] at hnn
    linarith only [hnn]
  have hdp : qExpR χ P_good * (-Real.log p_good) ≤
      relEntGibbs hχ_dens.hermitian (H_R_herm l) β + Real.log 2 :=
    (two_event_data_processing hχ_dens (H_R_herm l) hP_herm hP_idemp hP_comm β hβpos).2.2.2 hp_pos
  have hlog_nn : 0 ≤ -Real.log p_good := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1)
  have h1m_log : (1 - epsS) * (-Real.log p_good) ≤
      (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η) * β * R l + Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hq_ge hlog_nn
    linarith only [hm, hdp, hχ_rel]
  have hlog_p_bd : -Real.log p_good / (β * R l) ≤
      (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η + Real.log 2 / (β * R l)) / (1 - epsS) := by
    rw [div_le_div_iff₀ hβR_pos h1m_pos]
    have hr : (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η + Real.log 2 / (β * R l)) * (β * R l) =
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η) * β * R l + Real.log 2 := by
      rw [add_mul, div_mul_cancel₀ _ hβR_pos.ne']; ring
    rw [hr, mul_comm (-Real.log p_good) (1 - epsS)]
    exact h1m_log
  rcases Finset.exists_max_image S_good (pr l β) hS_ne with ⟨q, hq_mem, hq_max⟩
  have hq2 : 2 * q ≤ V l := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1); omega
  have hq_dist : |1 - 2 * (q : ℝ) / (V l : ℝ) - r| < δ := (Finset.mem_filter.mp hq_mem).2
  have hcard_le : (S_good.card : ℝ) ≤ (V l : ℝ) + 1 := by
    have hc : S_good.card ≤ V l + 1 := by
      have h1 : S_good.card ≤ (Finset.range (V l / 2 + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_range] at h1; omega
    exact_mod_cast hc
  have hp_le_max : p_good ≤ ((V l : ℝ) + 1) * pr l β q := by
    rw [hp_eq]
    calc ∑ q' ∈ S_good, pr l β q'
        ≤ ∑ _q' ∈ S_good, pr l β q := Finset.sum_le_sum fun q' hq' => hq_max q' hq'
      _ = (S_good.card : ℝ) * pr l β q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((V l : ℝ) + 1) * pr l β q := mul_le_mul_of_nonneg_right hcard_le (hpr_pos q hq_mem).le
  have hlog_pig : -Real.log (pr l β q) ≤ -Real.log p_good + Real.log ((V l : ℝ) + 1) := by
    have hlog_le := Real.log_le_log hp_pos hp_le_max
    rw [Real.log_mul (by linarith only [hVpos] : ((V l : ℝ) + 1) ≠ 0) (hpr_pos q hq_mem).ne'] at hlog_le
    linarith only [hlog_le]
  refine ⟨q, hq2, hq_dist, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hlog_pig hβR_pos.le
  rw [add_div] at hdiv
  linarith only [hdiv, hlog_p_bd]

end HelixUpper

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
