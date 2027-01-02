import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.CurrentBounds

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section SectorWeights

def IsRotVec (l : ℕ) (A : Fin 3 → Mat l) : Prop :=
  (∀ a, (A a).IsHermitian) ∧
  (∀ c a, matComm (L_op l c) (A a) = Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • A d)

private lemma rotVec_cross_comm_poly {n : Type*} [Fintype n] [DecidableEq n]
    {L U W : Fin 3 → Matrix n n ℂ}
    (hU : ∀ c a, matComm (L c) (U a) = Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • U d)
    (hW : ∀ c a, matComm (L c) (W a) = Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • W d)
    (e a : Fin 3) :
    matComm (L e) (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) • (U c * W d)) =
      Complex.I • ∑ f : Fin 3, (leviCivita e a f : ℂ) •
        (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita f c d : ℂ) • (U c * W d)) := by
  have hlc : ∀ p q : Fin 3,
      (∑ c : Fin 3, leviCivita a c q * leviCivita e c p) +
      (∑ d : Fin 3, leviCivita a p d * leviCivita e d q) =
      ∑ f : Fin 3, leviCivita e a f * leviCivita f p q := fun p q => by
    fin_cases e <;> fin_cases a <;> fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three, leviCivita]
  rw [matComm_sum_right]
  have hstep : ∀ c : Fin 3, matComm (L e) (∑ d : Fin 3, (leviCivita a c d : ℂ) • (U c * W d)) =
      Complex.I • ∑ d : Fin 3, (leviCivita a c d : ℂ) •
        ((∑ p : Fin 3, (leviCivita e c p : ℂ) • (U p * W d)) +
         (∑ q : Fin 3, (leviCivita e d q : ℂ) • (U c * W q))) := fun c => by
    rw [matComm_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hL : (∑ p : Fin 3, (leviCivita e c p : ℂ) • U p) * W d =
        ∑ p : Fin 3, (leviCivita e c p : ℂ) • (U p * W d) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Matrix.smul_mul _ _ _
    have hR : U c * (∑ q : Fin 3, (leviCivita e d q : ℂ) • W q) =
        ∑ q : Fin 3, (leviCivita e d q : ℂ) • (U c * W q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Matrix.mul_smul _ _ _
    rw [matComm_smul_right, matComm_mul_right, hU e c, hW e d,
      Matrix.smul_mul, Matrix.mul_smul, hL, hR, ← smul_add,
      smul_smul, mul_comm (leviCivita a c d : ℂ) Complex.I, ← smul_smul]
  simp_rw [hstep, ← Finset.smul_sum]
  refine congrArg (Complex.I • ·) ?_
  ext η ζ
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hsplit : ∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) *
        ((∑ p : Fin 3, (leviCivita e c p : ℂ) * (U p * W d) η ζ) +
         (∑ q : Fin 3, (leviCivita e d q : ℂ) * (U c * W q) η ζ)) =
      (∑ p : Fin 3, ∑ q : Fin 3, (∑ c : Fin 3, (leviCivita a c q : ℂ) * (leviCivita e c p : ℂ)) * (U p * W q) η ζ) +
      (∑ p : Fin 3, ∑ q : Fin 3, (∑ d : Fin 3, (leviCivita a p d : ℂ) * (leviCivita e d q : ℂ)) * (U p * W q) η ζ) := by
    have h0 : ∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) *
          ((∑ p : Fin 3, (leviCivita e c p : ℂ) * (U p * W d) η ζ) +
           (∑ q : Fin 3, (leviCivita e d q : ℂ) * (U c * W q) η ζ)) =
        (∑ c : Fin 3, ∑ d : Fin 3, ∑ p : Fin 3, (leviCivita a c d : ℂ) * (leviCivita e c p : ℂ) * (U p * W d) η ζ) +
        (∑ c : Fin 3, ∑ d : Fin 3, ∑ q : Fin 3, (leviCivita a c d : ℂ) * (leviCivita e d q : ℂ) * (U c * W q) η ζ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ HAdd.hAdd (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    rw [h0]; refine congrArg₂ HAdd.hAdd ?_ ?_
    · rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  have hR : ∑ f : Fin 3, (leviCivita e a f : ℂ) *
        ∑ p : Fin 3, ∑ q : Fin 3, (leviCivita f p q : ℂ) * (U p * W q) η ζ =
      ∑ p : Fin 3, ∑ q : Fin 3, (∑ f : Fin 3, (leviCivita e a f : ℂ) * (leviCivita f p q : ℂ)) * (U p * W q) η ζ := by
    have h0 : ∑ f : Fin 3, (leviCivita e a f : ℂ) *
          ∑ p : Fin 3, ∑ q : Fin 3, (leviCivita f p q : ℂ) * (U p * W q) η ζ =
        ∑ f : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, (leviCivita e a f : ℂ) * (leviCivita f p q : ℂ) * (U p * W q) η ζ :=
      Finset.sum_congr rfl fun f _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [h0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  rw [hsplit, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc := congr_arg Complex.ofReal (hlc p q)
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] at hc
  rw [← add_mul, hc]

lemma rotVec_cross_comm {l : ℕ} {U W : Fin 3 → Mat l}
    (hU : ∀ c a, matComm (L_op l c) (U a) = Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • U d)
    (hW : ∀ c a, matComm (L_op l c) (W a) = Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • W d)
    (e a : Fin 3) :
    matComm (L_op l e) (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) • (U c * W d)) =
      Complex.I • ∑ f : Fin 3, (leviCivita e a f : ℂ) •
        (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita f c d : ℂ) • (U c * W d)) :=
  rotVec_cross_comm_poly hU hW e a

lemma T_op_isRotVec (l : ℕ) (f : X l → ℝ) : IsRotVec l (T_op l f) := by
  refine ⟨T_op_herm l f, fun c a => ?_⟩
  unfold T_op; rw [matComm_smul_right, matComm_sum_right]
  have ht : ∀ x : X l, matComm (L_op l c) ((f x : ℂ) • sigma l x a) =
      Complex.I • ∑ d : Fin 3, (leviCivita c a d : ℂ) • ((f x : ℂ) • sigma l x d) := fun x => by
    rw [matComm_smul_right, L_op_comm_sigma, smul_comm, Finset.smul_sum]
    exact congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
  simp_rw [ht, ← Finset.smul_sum, smul_comm (((V l : ℝ)⁻¹ : ℝ) : ℂ) Complex.I]
  refine congrArg (Complex.I • ·) ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [← Finset.smul_sum, smul_comm]

lemma B_op_isRotVec (l : ℕ) (b : ℝ) (k : Fin 3) : IsRotVec l (B_op l b k) := by
  refine ⟨B_op_herm l b k, fun e a => ?_⟩
  have hsplit : ∀ g : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (leviCivita g c d : ℂ) • (C_op l k c * S_op l k d + S_op l k d * C_op l k c) =
      (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita g c d : ℂ) • (C_op l k c * S_op l k d)) -
      (∑ c : Fin 3, ∑ d : Fin 3, (leviCivita g c d : ℂ) • (S_op l k c * C_op l k d)) := fun g => by
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hsw : ∑ c : Fin 3, ∑ d : Fin 3, (leviCivita g c d : ℂ) • (S_op l k d * C_op l k c) =
        -(∑ c : Fin 3, ∑ d : Fin 3, (leviCivita g c d : ℂ) • (S_op l k c * C_op l k d)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [leviCivita_swap23 g c d, Complex.ofReal_neg, neg_smul]
    rw [hsw, sub_eq_add_neg]
  have hC : IsRotVec l (C_op l k) := T_op_isRotVec l (fCos l k)
  have hS : IsRotVec l (S_op l k) := T_op_isRotVec l (fSin l k)
  have hc1 := rotVec_cross_comm hC.2 hS.2 e a
  have hc2 := rotVec_cross_comm hS.2 hC.2 e a
  unfold B_op
  rw [matComm_smul_right, hsplit a, matComm_sub_right, hc1, hc2, ← smul_sub,
    smul_comm (((2 * b)⁻¹ : ℝ) : ℂ) Complex.I]
  refine congrArg (Complex.I • ·) ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← smul_sub, smul_comm, ← hsplit f]

lemma A_helix_isRotVec (l : ℕ) (b : ℝ) (idx : Fin 9) : IsRotVec l (A_helix l b idx) :=
  A_helix_cases (P := IsRotVec l) (fun k => T_op_isRotVec l (fCos l k))
    (fun k => T_op_isRotVec l (fSin l k)) (fun k => B_op_isRotVec l b k) idx

lemma rotVec_L_sq_comm {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) (a : Fin 3) :
    matComm (L_sq l) (A a) =
      (2 : ℂ) • A a +
      (2 * Complex.I) • ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b) := by
  unfold L_sq; rw [matComm_sum_left]
  have hstep : ∀ b : Fin 3, matComm (L_op l b * L_op l b) (A a) =
      matComm (L_op l b) (matComm (L_op l b) (A a)) + (2 : ℂ) • (matComm (L_op l b) (A a) * L_op l b) := fun b => by
    rw [matComm_mul_left]; unfold matComm
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · have hterm : ∀ b : Fin 3, matComm (L_op l b) (matComm (L_op l b) (A a)) =
        (-1 : ℂ) • ∑ d : Fin 3, (∑ c : Fin 3, (leviCivita b a c : ℂ) * (leviCivita b c d : ℂ)) • A d := fun b => by
      rw [hA.2 b a, matComm_smul_right, matComm_sum_right]
      have h2 : ∀ c : Fin 3, matComm (L_op l b) ((leviCivita b a c : ℂ) • A c) =
          Complex.I • ∑ d : Fin 3, ((leviCivita b a c : ℂ) * (leviCivita b c d : ℂ)) • A d := fun c => by
        rw [matComm_smul_right, hA.2 b c, smul_comm, Finset.smul_sum]
        exact congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => smul_smul _ _ _)
      simp_rw [h2, ← Finset.smul_sum, smul_smul, Complex.I_mul_I]
      refine congrArg ((-1 : ℂ) • ·) ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
    simp_rw [hterm, ← Finset.smul_sum]; rw [Finset.sum_comm]
    have hcoeff : ∀ d : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita b a c * leviCivita b c d =
        if d = a then (-2 : ℝ) else 0 := fun d => by
      fin_cases a <;> fin_cases d <;> simp [Fin.sum_univ_three, leviCivita] <;> norm_num
    have hsum_eq : ∑ d : Fin 3, ∑ b : Fin 3,
          (∑ c : Fin 3, (leviCivita b a c : ℂ) * (leviCivita b c d : ℂ)) • A d = (-2 : ℂ) • A a := by
      rw [Finset.sum_eq_single a]
      · rw [← Finset.sum_smul]; have hc := congr_arg Complex.ofReal (hcoeff a)
        simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at hc
        rw [hc]
      · intro d _ hda; rw [← Finset.sum_smul]; have hc := congr_arg Complex.ofReal (hcoeff d)
        simp only [hda, ↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at hc
        rw [hc, zero_smul]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum_eq, smul_smul]; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  · have h2 : ∀ b : Fin 3, matComm (L_op l b) (A a) * L_op l b =
        Complex.I • ∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b) := fun b => by
      rw [hA.2 b a, Matrix.smul_mul, Finset.sum_mul]
      exact congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => Matrix.smul_mul _ _ _)
    simp_rw [h2, ← Finset.smul_sum, smul_smul]

lemma rotVec_casimir_cubic {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) (a : Fin 3) :
    matComm (L_sq l) (matComm (L_sq l) (A a)) - (2 : ℂ) • matComm (L_sq l) (A a) -
      (4 : ℂ) • (A a * L_sq l) =
      -(4 : ℂ) • ((∑ b : Fin 3, A b * L_op l b) * L_op l a) := by
  have hD_mul : ∀ (X : Mat l) (b : Fin 3), matComm (L_sq l) (X * L_op l b) = matComm (L_sq l) X * L_op l b :=
    fun X b => by
      have h0 : matComm (L_sq l) (L_op l b) = 0 := sub_eq_zero.mpr (L_op_comm_L_sq l b).symm
      rw [matComm_mul_right, h0, Matrix.mul_zero, add_zero]
  have hstep1 : matComm (L_sq l) (matComm (L_sq l) (A a)) - (2 : ℂ) • matComm (L_sq l) (A a) =
      (2 * Complex.I) • ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita b a c : ℂ) • (matComm (L_sq l) (A c) * L_op l b) := by
    nth_rw 1 [rotVec_L_sq_comm hA a]
    rw [matComm_add_right, matComm_smul_right, matComm_smul_right, matComm_sum_right]
    have hsub : (2 : ℂ) • matComm (L_sq l) (A a) +
          (2 * Complex.I) • ∑ b : Fin 3, matComm (L_sq l)
            (∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b)) - (2 : ℂ) • matComm (L_sq l) (A a) =
        (2 * Complex.I) • ∑ b : Fin 3, matComm (L_sq l)
          (∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b)) := by
      ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hsub]
    refine congrArg ((2 * Complex.I) • ·) (Finset.sum_congr rfl fun b _ => ?_)
    rw [matComm_sum_right]
    exact Finset.sum_congr rfl fun c _ => by rw [matComm_smul_right, hD_mul]
  have hstep2 : (2 * Complex.I) • ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita b a c : ℂ) • (matComm (L_sq l) (A c) * L_op l b) =
      (4 * Complex.I) • (∑ b : Fin 3, ∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b)) +
      (-4 : ℂ) • ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        ((∑ c : Fin 3, leviCivita b a c * leviCivita p c q : ℝ) : ℂ) • (A q * L_op l p * L_op l b) := by
    have hsub_D : ∀ b c : Fin 3, (leviCivita b a c : ℂ) • (matComm (L_sq l) (A c) * L_op l b) =
        (2 : ℂ) • ((leviCivita b a c : ℂ) • (A c * L_op l b)) +
        (2 * Complex.I) • ∑ p : Fin 3, ∑ q : Fin 3,
          ((leviCivita b a c * leviCivita p c q : ℝ) : ℂ) • (A q * L_op l p * L_op l b) := fun b c => by
      rw [rotVec_L_sq_comm hA c, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_add,
        smul_comm (leviCivita b a c : ℂ) (2 : ℂ), smul_comm (leviCivita b a c : ℂ) (2 * Complex.I)]
      refine congrArg₂ HAdd.hAdd rfl (congrArg ((2 * Complex.I) • ·) ?_)
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    simp_rw [hsub_D, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
    have hc2 : (2 * Complex.I) * (2 * Complex.I) = -4 := by
      have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      linear_combination 4 * hI2
    rw [show (2 * Complex.I) * (2 : ℂ) = 4 * Complex.I by ring, hc2]
    refine congrArg₂ HAdd.hAdd rfl (congrArg ((-4 : ℂ) • ·) (Finset.sum_congr rfl fun b _ => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_smul, Complex.ofReal_sum]
  have hcontract : ∀ b p q : Fin 3, ∑ c : Fin 3, leviCivita b a c * leviCivita p c q =
      (if b = q then (1 : ℝ) else 0) * (if a = p then 1 else 0) -
      (if b = p then 1 else 0) * (if a = q then 1 else 0) := fun b p q => by
    fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three, leviCivita]
  have hpiece2 : ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        ((∑ c : Fin 3, leviCivita b a c * leviCivita p c q : ℝ) : ℂ) • (A q * L_op l p * L_op l b) =
      (∑ b : Fin 3, A b * L_op l a * L_op l b) - A a * L_sq l := by
    simp_rw [hcontract, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    refine congrArg₂ HSub.hSub ?_ ?_
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro q _ hqb; simp [hqb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro p _ hpa; exact Finset.sum_eq_zero fun _ _ => by simp [hpa.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · unfold L_sq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, Complex.ofReal_one, one_smul]; simp only [mul_assoc]
        · intro q _ hqa; simp [hqa.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro p _ hpb; exact Finset.sum_eq_zero fun _ _ => by simp [hpb.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
  have hswapL : ∑ b : Fin 3, A b * L_op l a * L_op l b =
      (∑ b : Fin 3, A b * L_op l b) * L_op l a +
      Complex.I • ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita b a c : ℂ) • (A c * L_op l b) := by
    have hterm : ∀ b : Fin 3, A b * L_op l a * L_op l b =
        A b * L_op l b * L_op l a + Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • (A b * L_op l c) := fun b => by
      have hcomm : L_op l a * L_op l b = L_op l b * L_op l a +
          Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • L_op l c := by
        have hc := L_op_comm_L_op l a b; unfold matComm at hc
        ext η ζ; have hce := congr_fun (congr_fun hc η) ζ
        simp only [Matrix.sub_apply, Matrix.add_apply] at hce ⊢; linear_combination hce
      rw [show A b * L_op l a * L_op l b = A b * (L_op l a * L_op l b) by simp only [mul_assoc],
        hcomm, Matrix.mul_add, Matrix.mul_smul, Finset.mul_sum]
      exact congrArg₂ HAdd.hAdd (by simp only [mul_assoc])
        (congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => Matrix.mul_smul _ _ _))
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_mul]
    refine congrArg₂ HAdd.hAdd rfl (congrArg (Complex.I • ·) ?_); rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      have hlc : leviCivita a c b = leviCivita b a c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
      rw [hlc]
  rw [hstep1, hstep2, hpiece2, hswapL]
  ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring

lemma rotVec_scalar_herm {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) :
    (∑ b : Fin 3, A b * L_op l b).IsHermitian := by
  have hcomm_sum : ∑ b : Fin 3, matComm (L_op l b) (A b) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [hA.2 b b, Finset.sum_eq_zero fun d _ => by
        have h : leviCivita b b d = 0 := by fin_cases b <;> fin_cases d <;> simp [leviCivita]
        rw [h, Complex.ofReal_zero, zero_smul], smul_zero]
  unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sum]
  have h1 : ∑ b : Fin 3, (A b * L_op l b)ᴴ = ∑ b : Fin 3, L_op l b * A b :=
    Finset.sum_congr rfl fun b _ => by rw [Matrix.conjTranspose_mul, (L_op_herm l b).eq, (hA.1 b).eq]
  rw [h1]; exact sub_eq_zero.mp (by rw [← Finset.sum_sub_distrib]; exact hcomm_sum)

lemma rotVec_scalar_comm_L_op {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) (c : Fin 3) :
    L_op l c * (∑ b : Fin 3, A b * L_op l b) = (∑ b : Fin 3, A b * L_op l b) * L_op l c := by
  apply sub_eq_zero.mp; change matComm (L_op l c) (∑ b : Fin 3, A b * L_op l b) = 0
  rw [matComm_sum_right]
  have hterm : ∀ b : Fin 3, matComm (L_op l c) (A b * L_op l b) =
      Complex.I • (∑ d : Fin 3, (leviCivita c b d : ℂ) • (A d * L_op l b)) +
      Complex.I • (∑ d : Fin 3, (leviCivita c b d : ℂ) • (A b * L_op l d)) := fun b => by
    rw [matComm_mul_right, hA.2 c b, L_op_comm_L_op l c b, Matrix.smul_mul, Matrix.mul_smul,
      Finset.sum_mul, Finset.mul_sum]
    exact congrArg₂ HAdd.hAdd (congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => Matrix.smul_mul _ _ _))
      (congrArg (Complex.I • ·) (Finset.sum_congr rfl fun _ _ => Matrix.mul_smul _ _ _))
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← smul_add]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun b d => (leviCivita c b d : ℂ) • (A d * L_op l b)), ← Finset.sum_add_distrib]
  have hz : ∑ b : Fin 3, ((∑ d : Fin 3, (leviCivita c d b : ℂ) • (A b * L_op l d)) +
      ∑ d : Fin 3, (leviCivita c b d : ℂ) • (A b * L_op l d)) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun d _ => by rw [leviCivita_swap23 c d b, Complex.ofReal_neg, neg_smul, add_neg_cancel]
  rw [hz, smul_zero]

lemma rotVec_scalar_comm_L_sq {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) :
    L_sq l * (∑ b : Fin 3, A b * L_op l b) = (∑ b : Fin 3, A b * L_op l b) * L_sq l := by
  set S := ∑ b : Fin 3, A b * L_op l b
  unfold L_sq; rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc L_op l c * L_op l c * S
      = L_op l c * (L_op l c * S) := by simp only [mul_assoc]
    _ = L_op l c * (S * L_op l c) := by rw [rotVec_scalar_comm_L_op hA c]
    _ = (L_op l c * S) * L_op l c := by simp only [mul_assoc]
    _ = (S * L_op l c) * L_op l c := by rw [rotVec_scalar_comm_L_op hA c]
    _ = S * (L_op l c * L_op l c) := by simp only [mul_assoc]

lemma rotVec_scalar_comm_P_sec {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) (q : ℕ) :
    P_sec l q * (∑ b : Fin 3, A b * L_op l b) = (∑ b : Fin 3, A b * L_op l b) * P_sec l q :=
  hermFuncC_commute_of_commute (L_sq_herm l)
    (fun x => ((if x = casEig l q then (1 : ℝ) else 0 : ℝ) : ℂ)) (rotVec_scalar_comm_L_sq hA)

lemma P_sec_sandwich_L_sq_comm (l p q : ℕ) (X : Mat l) :
    P_sec l p * matComm (L_sq l) X * P_sec l q =
      ((casEig l p - casEig l q : ℝ) : ℂ) • (P_sec l p * X * P_sec l q) := by
  unfold matComm; rw [Matrix.mul_sub, Matrix.sub_mul]
  have h1 : P_sec l p * (L_sq l * X) * P_sec l q = (casEig l p : ℂ) • (P_sec l p * X * P_sec l q) := by
    rw [show P_sec l p * (L_sq l * X) * P_sec l q = (P_sec l p * L_sq l) * X * P_sec l q by simp only [mul_assoc],
      P_sec_mul_L_sq, Matrix.smul_mul, Matrix.smul_mul]
  have h2 : P_sec l p * (X * L_sq l) * P_sec l q = (casEig l q : ℂ) • (P_sec l p * X * P_sec l q) := by
    rw [show P_sec l p * (X * L_sq l) * P_sec l q = P_sec l p * X * (L_sq l * P_sec l q) by simp only [mul_assoc],
      L_sq_mul_P_sec, Matrix.mul_smul]
  rw [h1, h2, Complex.ofReal_sub, sub_smul]

lemma rotVec_sandwich_cubic {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A) (p q : ℕ) (a : Fin 3) :
    ((((jVal l p - jVal l q - 1) * (jVal l p - jVal l q + 1) *
        (jVal l p + jVal l q) * (jVal l p + jVal l q + 2) : ℝ) : ℂ)) •
      (P_sec l p * A a * P_sec l q) =
      -(4 : ℂ) • (P_sec l p * P_sec l q * (∑ b : Fin 3, A b * L_op l b) * L_op l a) := by
  have hcub := congr_arg (fun M : Mat l => P_sec l p * M * P_sec l q) (rotVec_casimir_cubic hA a)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    P_sec_sandwich_L_sq_comm l p q (matComm (L_sq l) (A a)),
    P_sec_sandwich_L_sq_comm l p q (A a)] at hcub
  have hAL : P_sec l p * (A a * L_sq l) * P_sec l q = (casEig l q : ℂ) • (P_sec l p * A a * P_sec l q) := by
    rw [show P_sec l p * (A a * L_sq l) * P_sec l q = P_sec l p * A a * (L_sq l * P_sec l q) by simp only [mul_assoc],
      L_sq_mul_P_sec, Matrix.mul_smul]
  set S := ∑ b : Fin 3, A b * L_op l b
  have hR : P_sec l p * (S * L_op l a) * P_sec l q = P_sec l p * P_sec l q * S * L_op l a := by
    calc P_sec l p * (S * L_op l a) * P_sec l q
        = P_sec l p * S * (L_op l a * P_sec l q) := by simp only [mul_assoc]
      _ = P_sec l p * S * (P_sec l q * L_op l a) := by rw [(P_sec_comm_L_op l q a).symm]
      _ = P_sec l p * (S * P_sec l q) * L_op l a := by simp only [mul_assoc]
      _ = P_sec l p * (P_sec l q * S) * L_op l a := by rw [(rotVec_scalar_comm_P_sec hA q).symm]
      _ = P_sec l p * P_sec l q * S * L_op l a := by simp only [mul_assoc]
  rw [hAL, hR] at hcub
  have hpoly : (casEig l p - casEig l q) * (casEig l p - casEig l q) -
      2 * (casEig l p - casEig l q) - 4 * casEig l q =
      (jVal l p - jVal l q - 1) * (jVal l p - jVal l q + 1) *
        (jVal l p + jVal l q) * (jVal l p + jVal l q + 2) := by unfold casEig; ring
  rw [← hcub, ← hpoly]
  ext η ζ; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

theorem rotVec_selection_rule {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A)
    {p q : ℕ} (hp : 2 * p ≤ V l) (hq : 2 * q ≤ V l)
    (h1 : p ≠ q) (h2 : p ≠ q + 1) (h3 : q ≠ p + 1) (a : Fin 3) :
    P_sec l p * A a * P_sec l q = 0 := by
  have hcub := rotVec_sandwich_cubic hA p q a
  rw [P_sec_orth hp hq h1, Matrix.zero_mul, Matrix.zero_mul, smul_zero] at hcub
  have hjp : 0 ≤ jVal l p := by
    unfold jVal
    have : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp
    linarith
  have hjq : 0 ≤ jVal l q := by
    unfold jVal
    have : (2 * q : ℝ) ≤ V l := by exact_mod_cast hq
    linarith
  have hdiff : jVal l p - jVal l q = (q : ℝ) - (p : ℝ) := by unfold jVal; ring
  have hf1 : jVal l p - jVal l q - 1 ≠ 0 := fun h =>
    h3 (Nat.cast_injective (show (q : ℝ) = ((p + 1 : ℕ) : ℝ) by push_cast; linarith))
  have hf2 : jVal l p - jVal l q + 1 ≠ 0 := fun h =>
    h2 (Nat.cast_injective (show (p : ℝ) = ((q + 1 : ℕ) : ℝ) by push_cast; linarith))
  have hf3 : jVal l p + jVal l q ≠ 0 := fun h => by
    have : (p : ℝ) = (q : ℝ) := by unfold jVal at hjp hjq h; linarith
    exact h1 (Nat.cast_injective this)
  exact (smul_eq_zero.mp hcub).resolve_left
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) (by linarith)))

theorem rotVec_diag_eq {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A)
    {q : ℕ} (_hq : 2 * q ≤ V l) (a : Fin 3) :
    (casEig l q : ℂ) • (P_sec l q * A a * P_sec l q) =
      P_sec l q * (∑ b : Fin 3, A b * L_op l b) * L_op l a * P_sec l q := by
  have hcub := rotVec_sandwich_cubic hA q q a
  have hpoly : (jVal l q - jVal l q - 1) * (jVal l q - jVal l q + 1) *
      (jVal l q + jVal l q) * (jVal l q + jVal l q + 2) = -4 * casEig l q := by unfold casEig; ring
  rw [hpoly, P_sec_idemp] at hcub
  set S := ∑ b : Fin 3, A b * L_op l b
  have hR : P_sec l q * S * L_op l a * P_sec l q = P_sec l q * S * L_op l a := by
    calc P_sec l q * S * L_op l a * P_sec l q
        = P_sec l q * S * (L_op l a * P_sec l q) := by simp only [mul_assoc]
      _ = P_sec l q * S * (P_sec l q * L_op l a) := by rw [(P_sec_comm_L_op l q a).symm]
      _ = P_sec l q * (S * P_sec l q) * L_op l a := by simp only [mul_assoc]
      _ = P_sec l q * (P_sec l q * S) * L_op l a := by rw [(rotVec_scalar_comm_P_sec hA q).symm]
      _ = (P_sec l q * P_sec l q) * S * L_op l a := by simp only [mul_assoc]
      _ = P_sec l q * S * L_op l a := by rw [P_sec_idemp]
  rw [hR]; ext η ζ
  have he := congr_fun (congr_fun hcub η) ζ
  simp only [Matrix.smul_apply, smul_eq_mul] at he ⊢
  push_cast at he
  apply mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0)
  linear_combination he

lemma P_sec_mul_L_op_zero_of_j0 {l q : ℕ} (hq : 2 * q = V l) (a : Fin 3) :
    P_sec l q * L_op l a = 0 := by
  have hj0 : jVal l q = 0 := by
    unfold jVal
    have : (2 * q : ℝ) = V l := by exact_mod_cast hq
    linarith
  have hcas0 : casEig l q = 0 := by unfold casEig; rw [hj0, zero_mul]
  have hsum0 : ∑ c : Fin 3, (P_sec l q * L_op l c)ᴴ * (P_sec l q * L_op l c) = 0 := by
    have ht : ∀ c : Fin 3, (P_sec l q * L_op l c)ᴴ * (P_sec l q * L_op l c) = P_sec l q * (L_op l c * L_op l c) := fun c => by
      rw [Matrix.conjTranspose_mul, (L_op_herm l c).eq, (P_sec_herm l q).eq,
        show L_op l c * P_sec l q * (P_sec l q * L_op l c) = L_op l c * (P_sec l q * P_sec l q) * L_op l c by simp only [mul_assoc],
        P_sec_idemp, (P_sec_comm_L_op l q c).symm]; simp only [mul_assoc]
    simp_rw [ht, ← Finset.mul_sum]
    change P_sec l q * L_sq l = 0; rw [P_sec_mul_L_sq, hcas0, Complex.ofReal_zero, zero_smul]
  have htr_nn : ∀ c : Fin 3, 0 ≤ ((P_sec l q * L_op l c)ᴴ * (P_sec l q * L_op l c)).trace.re := fun c => by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (P_sec l q * L_op l c)
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
  have htr_sum : ∑ c : Fin 3, ((P_sec l q * L_op l c)ᴴ * (P_sec l q * L_op l c)).trace.re = 0 := by
    have h := congr_arg (fun M : Mat l => M.trace.re) hsum0
    rwa [Matrix.trace_sum, Complex.re_sum, Matrix.trace_zero, Complex.zero_re] at h
  have hpsd_a := Matrix.posSemidef_conjTranspose_mul_self (P_sec l q * L_op l a)
  have htr_im : ((P_sec l q * L_op l a)ᴴ * (P_sec l q * L_op l a)).trace.im = 0 := by
    rw [hpsd_a.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => by simp
  have hmat0 := hpsd_a.trace_eq_zero_iff.mp (Complex.ext
    ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => htr_nn c).mp htr_sum a (Finset.mem_univ a)) htr_im)
  ext η ζ
  have hdiag : ∑ θ : Cfg l, ‖(P_sec l q * L_op l a) θ ζ‖ ^ 2 = 0 := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hmat0 ζ) ζ)
    rw [Matrix.mul_apply, Matrix.zero_apply, Complex.re_sum, Complex.zero_re] at h
    rw [← h]; refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hdiag η (Finset.mem_univ η)))

theorem rotVec_diag_zero_of_j0 {l : ℕ} {A : Fin 3 → Mat l} (hA : IsRotVec l A)
    {q : ℕ} (hq : 2 * q = V l) (a : Fin 3) :
    P_sec l q * L_op l a = 0 ∧ P_sec l q * A a * P_sec l q = 0 := by
  refine ⟨P_sec_mul_L_op_zero_of_j0 hq a, ?_⟩
  have hcomm0 : ∀ c b : Fin 3,
      Complex.I • ∑ d : Fin 3, (leviCivita c b d : ℂ) • (P_sec l q * A d * P_sec l q) = 0 := fun c b => by
    have hPL := P_sec_mul_L_op_zero_of_j0 hq c
    have hLP : L_op l c * P_sec l q = 0 := by rw [(P_sec_comm_L_op l q c).symm, hPL]
    have hL : P_sec l q * matComm (L_op l c) (A b) * P_sec l q = 0 := by
      unfold matComm; rw [Matrix.mul_sub, Matrix.sub_mul,
        show P_sec l q * (L_op l c * A b) * P_sec l q = (P_sec l q * L_op l c) * A b * P_sec l q by simp only [mul_assoc],
        show P_sec l q * (A b * L_op l c) * P_sec l q = P_sec l q * A b * (L_op l c * P_sec l q) by simp only [mul_assoc],
        hPL, hLP, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self]
    rw [hA.2 c b, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul] at hL
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hL
  fin_cases a
  · simpa [Fin.sum_univ_three, leviCivita, Complex.I_ne_zero] using hcomm0 1 2
  · simpa [Fin.sum_univ_three, leviCivita, Complex.I_ne_zero] using hcomm0 2 0
  · simpa [Fin.sum_univ_three, leviCivita, Complex.I_ne_zero] using hcomm0 0 1

noncomputable def W_sec (l : ℕ) (b : ℝ) (τ : Mat l) (p : ℕ) : ℝ :=
  if 2 * p ≤ V l then
    ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A_helix l b idx a * P_sec l p * A_helix l b idx a)
  else 0

noncomputable def W_plus (l : ℕ) (b : ℝ) (τ : Mat l) (q : ℕ) : ℝ :=
  if 1 ≤ q then W_sec l b τ (q - 1) else 0

noncomputable def W_stay (l : ℕ) (b : ℝ) (τ : Mat l) (q : ℕ) : ℝ := W_sec l b τ q
noncomputable def W_minus (l : ℕ) (b : ℝ) (τ : Mat l) (q : ℕ) : ℝ := W_sec l b τ (q + 1)

noncomputable def W_tot (l : ℕ) (b : ℝ) (τ : Mat l) : ℝ :=
  ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A_helix l b idx a * A_helix l b idx a)

lemma W_sec_nonneg (l : ℕ) (b : ℝ) {τ : Mat l} (hτ : IsDensity τ) (p : ℕ) : 0 ≤ W_sec l b τ p := by
  unfold W_sec; split_ifs with hp
  · refine Finset.sum_nonneg fun idx _ => Finset.sum_nonneg fun a _ => ?_
    have heq : A_helix l b idx a * P_sec l p * A_helix l b idx a =
        (P_sec l p * A_helix l b idx a)ᴴ * (P_sec l p * A_helix l b idx a) := by
      rw [Matrix.conjTranspose_mul, (A_helix_herm l b idx a).eq, (P_sec_herm l p).eq,
        show A_helix l b idx a * P_sec l p * (P_sec l p * A_helix l b idx a) =
          A_helix l b idx a * (P_sec l p * P_sec l p) * A_helix l b idx a by simp only [mul_assoc], P_sec_idemp]
    rw [heq]; exact qExpR_nonneg_of_posSemidef hτ.psd (Matrix.posSemidef_conjTranspose_mul_self _)
  · exact le_rfl

lemma qExpR_sandwich_of_supp {l q : ℕ} {τ : Mat l} (hτ : IsDensity τ)
    (hsupp : P_sec l q * τ = τ) (M : Mat l) : qExpR τ (P_sec l q * M * P_sec l q) = qExpR τ M := by
  have hτP : τ * P_sec l q = τ := by
    have h := congr_arg Matrix.conjTranspose hsupp
    rwa [Matrix.conjTranspose_mul, hτ.hermitian.eq, (P_sec_herm l q).eq] at h
  unfold qExpR; refine congrArg Complex.re ?_
  calc (τ * (P_sec l q * M * P_sec l q)).trace
      = (P_sec l q * (τ * P_sec l q * M)).trace := by
          rw [show τ * (P_sec l q * M * P_sec l q) = (τ * P_sec l q * M) * P_sec l q by simp only [mul_assoc],
            Matrix.trace_mul_comm]
    _ = (τ * M).trace := by
          rw [show P_sec l q * (τ * P_sec l q * M) = (P_sec l q * τ) * P_sec l q * M by simp only [mul_assoc],
            hsupp, hτP]

lemma sum_W_sec_weighted {l q : ℕ} (b : ℝ) {τ : Mat l} (hτ : IsDensity τ)
    (hsupp : P_sec l q * τ = τ) (hq : 2 * q ≤ V l) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.range (V l / 2 + 1), w p * W_sec l b τ p =
      (if 1 ≤ q then w (q - 1) else 0) * W_plus l b τ q +
      w q * W_stay l b τ q + w (q + 1) * W_minus l b τ q := by
  have hq_mem : q ∈ Finset.range (V l / 2 + 1) := Finset.mem_range.mpr (by omega)
  have hfar : ∀ p ∈ Finset.range (V l / 2 + 1),
      p ≠ q → p ≠ q + 1 → (1 ≤ q → p ≠ q - 1) → w p * W_sec l b τ p = 0 := by
    intro p hp hne1 hne2 hne3
    have hp_le : 2 * p ≤ V l := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); omega
    have hq_ne : q ≠ p + 1 := fun heq => hne3 (by omega) (by omega)
    have hW0 : W_sec l b τ p = 0 := by
      unfold W_sec; rw [if_pos hp_le]
      refine Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun a _ => ?_
      rw [← qExpR_sandwich_of_supp hτ hsupp,
        show P_sec l q * (A_helix l b idx a * P_sec l p * A_helix l b idx a) * P_sec l q =
          (P_sec l q * A_helix l b idx a * P_sec l p) * A_helix l b idx a * P_sec l q by simp only [mul_assoc],
        rotVec_selection_rule (A_helix_isRotVec l b idx) hq hp_le hne1.symm hq_ne hne2 a,
        Matrix.zero_mul, Matrix.zero_mul]
      simp [qExpR]
    rw [hW0, mul_zero]
  by_cases h1q : 1 ≤ q
  · have hqm1_mem : q - 1 ∈ Finset.range (V l / 2 + 1) := Finset.mem_range.mpr (by omega)
    by_cases hqp1 : 2 * (q + 1) ≤ V l
    · have hqp1_mem : q + 1 ∈ Finset.range (V l / 2 + 1) := Finset.mem_range.mpr (by omega)
      have hsub : ({q - 1, q, q + 1} : Finset ℕ) ⊆ Finset.range (V l / 2 + 1) := fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun p hp hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact hfar p hp hn.2.1 hn.2.2 (fun _ => hn.1)),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
      unfold W_plus W_stay W_minus; rw [if_pos h1q, if_pos h1q]; ring
    · have hsub : ({q - 1, q} : Finset ℕ) ⊆ Finset.range (V l / 2 + 1) := fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun p hp hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have hp_le : 2 * p ≤ V l := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); omega
        exact hfar p hp hn.2 (by omega) (fun _ => hn.1)),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      unfold W_plus W_stay W_minus
      have hWm : W_sec l b τ (q + 1) = 0 := if_neg hqp1
      rw [if_pos h1q, if_pos h1q, hWm, mul_zero, add_zero]
  · have hq0 : q = 0 := by omega
    subst hq0
    have hV2 : 2 * (0 + 1) ≤ V l := by
      have h27 : 27 ≤ V l := by unfold V; calc 27 = 3 ^ 3 := by norm_num
                                         _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have h1_mem : 1 ∈ Finset.range (V l / 2 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (V l / 2 + 1) := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun p hp hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hfar p hp hn.1 hn.2 (fun h => absurd h (by omega))),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    unfold W_plus W_stay W_minus; simp

theorem W_sum_eq_W_tot (l : ℕ) (b : ℝ) {τ : Mat l} (hτ : IsDensity τ)
    {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ) :
    W_plus l b τ q + W_stay l b τ q + W_minus l b τ q = W_tot l b τ := by
  have hsum_all : ∑ p ∈ Finset.range (V l / 2 + 1), W_sec l b τ p = W_tot l b τ := by
    have h1 : ∑ p ∈ Finset.range (V l / 2 + 1), W_sec l b τ p =
        ∑ p ∈ Finset.range (V l / 2 + 1), ∑ idx : Fin 9, ∑ a : Fin 3,
          qExpR τ (A_helix l b idx a * P_sec l p * A_helix l b idx a) :=
      Finset.sum_congr rfl fun p hp => by
        unfold W_sec; rw [if_pos (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); omega)]
    rw [h1, Finset.sum_comm]; unfold W_tot
    refine Finset.sum_congr rfl fun idx _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← qExpR_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_P_sec_eq_one, Matrix.mul_one]
  have hw := sum_W_sec_weighted b hτ hsupp hq (fun _ => (1 : ℝ))
  simp only [one_mul] at hw; rw [← hsum_all, hw]
  by_cases h1q : 1 ≤ q
  · rw [if_pos h1q, one_mul]
  · unfold W_plus; rw [if_neg h1q, if_neg h1q, zero_mul]

theorem W_stay_eq (l : ℕ) (b : ℝ) {τ : Mat l} (hτ : IsDensity τ)
    {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ) :
    (2 * q = V l → W_stay l b τ q = 0) ∧
    (2 * q < V l → W_stay l b τ q = (casEig l q)⁻¹ *
      ∑ idx : Fin 9, qExpR τ ((∑ a : Fin 3, A_helix l b idx a * L_op l a) *
        (∑ a : Fin 3, A_helix l b idx a * L_op l a))) := by
  constructor
  · intro heq; unfold W_stay W_sec; rw [if_pos hq]
    refine Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun a _ => ?_
    rw [← qExpR_sandwich_of_supp hτ hsupp,
      show P_sec l q * (A_helix l b idx a * P_sec l q * A_helix l b idx a) * P_sec l q =
        (P_sec l q * A_helix l b idx a * P_sec l q) * A_helix l b idx a * P_sec l q by simp only [mul_assoc],
      (rotVec_diag_zero_of_j0 (A_helix_isRotVec l b idx) heq a).2, Matrix.zero_mul, Matrix.zero_mul]
    simp [qExpR]
  · intro hlt
    have hcas_pos : 0 < casEig l q := by
      unfold casEig jVal
      have : (2 * q : ℝ) < V l := by exact_mod_cast hlt
      nlinarith
    have hidx : ∀ idx : Fin 9, casEig l q * ∑ a : Fin 3, qExpR τ (A_helix l b idx a * P_sec l q * A_helix l b idx a) =
        qExpR τ ((∑ a : Fin 3, A_helix l b idx a * L_op l a) * (∑ a : Fin 3, A_helix l b idx a * L_op l a)) := by
      intro idx; set A := A_helix l b idx; set S := ∑ a : Fin 3, A a * L_op l a
      have hA_rv : IsRotVec l A := A_helix_isRotVec l b idx
      have hLA : ∑ a : Fin 3, L_op l a * A a = S := by
        have hh := (rotVec_scalar_herm hA_rv).eq
        rw [Matrix.conjTranspose_sum] at hh
        simpa only [Matrix.conjTranspose_mul, (L_op_herm l _).eq, (hA_rv.1 _).eq] using hh
      have ht : ∀ a : Fin 3, (casEig l q : ℂ) • (P_sec l q * (A a * P_sec l q * A a) * P_sec l q) =
          P_sec l q * S * (L_op l a * A a) * P_sec l q := fun a => by
        calc (casEig l q : ℂ) • (P_sec l q * (A a * P_sec l q * A a) * P_sec l q)
            = ((casEig l q : ℂ) • (P_sec l q * A a * P_sec l q)) * (A a * P_sec l q) := by
                rw [Matrix.smul_mul]; simp only [mul_assoc]
          _ = P_sec l q * S * (L_op l a * P_sec l q) * A a * P_sec l q := by
                rw [rotVec_diag_eq hA_rv hq a]; simp only [mul_assoc]; rfl
          _ = P_sec l q * (S * P_sec l q) * L_op l a * A a * P_sec l q := by
                rw [(P_sec_comm_L_op l q a).symm]; simp only [mul_assoc]
          _ = P_sec l q * S * (L_op l a * A a) * P_sec l q := by
                rw [(rotVec_scalar_comm_P_sec hA_rv q).symm,
                  show P_sec l q * (P_sec l q * S) * L_op l a * A a * P_sec l q =
                    (P_sec l q * P_sec l q) * S * (L_op l a * A a) * P_sec l q by simp only [mul_assoc],
                  P_sec_idemp]
      have hL : casEig l q * ∑ a : Fin 3, qExpR τ (A a * P_sec l q * A a) =
          qExpR τ (∑ a : Fin 3, (casEig l q : ℂ) • (P_sec l q * (A a * P_sec l q * A a) * P_sec l q)) := by
        rw [Finset.mul_sum, qExpR_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [qExpR_smul, qExpR_sandwich_of_supp hτ hsupp]
      rw [hL]; simp_rw [ht]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hLA,
        show P_sec l q * S * S * P_sec l q = P_sec l q * (S * S) * P_sec l q by simp only [mul_assoc],
        qExpR_sandwich_of_supp hτ hsupp]
    unfold W_stay W_sec; rw [if_pos hq]
    have hm : casEig l q * ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A_helix l b idx a * P_sec l q * A_helix l b idx a) =
        ∑ idx : Fin 9, qExpR τ ((∑ a : Fin 3, A_helix l b idx a * L_op l a) *
          (∑ a : Fin 3, A_helix l b idx a * L_op l a)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ => hidx idx
    rw [← hm, ← mul_assoc, inv_mul_cancel₀ hcas_pos.ne', one_mul]

lemma qExpR_L_sq_of_supp {l q : ℕ} {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ) :
    qExpR τ (L_sq l) = casEig l q := by
  rw [← qExpR_sandwich_of_supp hτ hsupp,
    show P_sec l q * L_sq l * P_sec l q = (casEig l q : ℂ) • P_sec l q by
      rw [P_sec_mul_L_sq, Matrix.smul_mul, P_sec_idemp], qExpR_smul]
  have h1 : qExpR τ (P_sec l q) = 1 := by
    unfold qExpR; rw [Matrix.trace_mul_comm, hsupp, hτ.tr_one]; simp
  rw [h1, mul_one]

theorem W_balance_bound (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {τ : Mat l} (hτ : IsDensity τ) {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ) :
    |jVal l q * W_plus l b τ q - W_stay l b τ q - (jVal l q + 1) * W_minus l b τ q| ≤
      13824 * (jVal l q + 1) / (b ^ 2 * (V l : ℝ)) ∧
    |W_plus l b τ q - W_minus l b τ q| ≤ 15552 / (b ^ 2 * (jVal l q + 1)) := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  set j := jVal l q
  have hj_nn : 0 ≤ j := by
    dsimp only [j]; unfold jVal
    have : (2 * q : ℝ) ≤ V l := by exact_mod_cast hq
    linarith
  have hj1_pos : 0 < j + 1 := by linarith
  set A := A_helix l b
  have hLHS : ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A idx a * matComm (L_sq l) (A idx a)) =
      2 * (j + 1) * W_plus l b τ q - 2 * j * W_minus l b τ q := by
    have ht : ∀ idx a, qExpR τ (A idx a * matComm (L_sq l) (A idx a)) =
        ∑ p ∈ Finset.range (V l / 2 + 1), (casEig l p - casEig l q) * qExpR τ (A idx a * P_sec l p * A idx a) := by
      intro idx a; unfold matComm; rw [Matrix.mul_sub, qExpR_sub]
      have h1 : A idx a * (L_sq l * A idx a) =
          ∑ p ∈ Finset.range (V l / 2 + 1), (casEig l p : ℂ) • (A idx a * P_sec l p * A idx a) := by
        calc A idx a * (L_sq l * A idx a)
            = A idx a * ((∑ p ∈ Finset.range (V l / 2 + 1), P_sec l p) * L_sq l * A idx a) := by
                rw [sum_P_sec_eq_one, Matrix.one_mul]
          _ = ∑ p ∈ Finset.range (V l / 2 + 1), A idx a * (P_sec l p * L_sq l) * A idx a := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]
          _ = _ := Finset.sum_congr rfl fun p _ => by rw [P_sec_mul_L_sq, Matrix.mul_smul, Matrix.smul_mul]
      have h2 : qExpR τ (A idx a * (A idx a * L_sq l)) =
          ∑ p ∈ Finset.range (V l / 2 + 1), casEig l q * qExpR τ (A idx a * P_sec l p * A idx a) := by
        rw [← qExpR_sandwich_of_supp hτ hsupp,
          show P_sec l q * (A idx a * (A idx a * L_sq l)) * P_sec l q =
            (casEig l q : ℂ) • (P_sec l q * (A idx a * A idx a) * P_sec l q) by
            rw [show P_sec l q * (A idx a * (A idx a * L_sq l)) * P_sec l q =
              P_sec l q * (A idx a * A idx a) * (L_sq l * P_sec l q) by simp only [mul_assoc],
              L_sq_mul_P_sec, Matrix.mul_smul],
          qExpR_smul, qExpR_sandwich_of_supp hτ hsupp, ← Finset.mul_sum]
        exact congrArg (casEig l q * ·) (by
          rw [← qExpR_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_P_sec_eq_one, Matrix.mul_one])
      rw [h1, qExpR_sum, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [qExpR_smul]; ring
    simp_rw [ht]
    calc ∑ idx : Fin 9, ∑ a : Fin 3, ∑ p ∈ Finset.range (V l / 2 + 1),
            (casEig l p - casEig l q) * qExpR τ (A idx a * P_sec l p * A idx a)
        = ∑ p ∈ Finset.range (V l / 2 + 1), (casEig l p - casEig l q) * W_sec l b τ p := by
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          unfold W_sec; rw [if_pos (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); omega), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = 2 * (j + 1) * W_plus l b τ q - 2 * j * W_minus l b τ q := by
          rw [sum_W_sec_weighted b hτ hsupp hq (fun p => casEig l p - casEig l q),
            sub_self, zero_mul, add_zero, show casEig l (q + 1) - casEig l q = -2 * j by
              dsimp only [j]; unfold casEig jVal; push_cast; ring]
          by_cases h1q : 1 ≤ q
          · rw [if_pos h1q, show casEig l (q - 1) - casEig l q = 2 * (j + 1) by
              dsimp only [j]; unfold casEig jVal; rw [Nat.cast_sub h1q]; push_cast; ring]; ring
          · unfold W_plus; rw [if_neg h1q, if_neg h1q]; ring
  have hRHS : ∀ idx : Fin 9, ∑ a : Fin 3, A idx a * matComm (L_sq l) (A idx a) =
      (2 : ℂ) • (∑ a : Fin 3, A idx a * A idx a) +
      Complex.I • ∑ d : Fin 3, (∑ a : Fin 3, ∑ c : Fin 3,
        (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)) * L_op l d := by
    intro idx
    have hA_rv : IsRotVec l (A idx) := A_helix_isRotVec l b idx
    have hs : ∀ a : Fin 3, A idx a * matComm (L_sq l) (A idx a) = (2 : ℂ) • (A idx a * A idx a) +
        (2 * Complex.I) • ∑ d : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d) := fun a => by
      rw [rotVec_L_sq_comm hA_rv a, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, Finset.mul_sum]
      refine congrArg₂ HAdd.hAdd rfl (congrArg ((2 * Complex.I) • ·) (Finset.sum_congr rfl fun d _ => ?_))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul]; simp only [mul_assoc]
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.smul_sum]
    refine congrArg₂ HAdd.hAdd rfl ?_
    rw [Finset.sum_comm, show (2 * Complex.I) • ∑ d : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
        (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d) =
      Complex.I • ∑ d : Fin 3, (2 : ℂ) • ∑ a : Fin 3, ∑ c : Fin 3,
        (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d) by rw [← Finset.smul_sum, smul_smul, mul_comm]]
    refine congrArg (Complex.I • ·) (Finset.sum_congr rfl fun d _ => ?_)
    have hsw : ∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d) =
        -(∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx c * A idx a * L_op l d)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [leviCivita_swap23 d a c, Complex.ofReal_neg, neg_smul]
    have h2s : (2 : ℂ) • ∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d) =
        (∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx a * A idx c * L_op l d)) -
        (∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • (A idx c * A idx a * L_op l d)) := by
      rw [sub_eq_add_neg, ← hsw]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [h2s, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [← smul_sub, ← Matrix.sub_mul, Matrix.smul_mul]; rfl
  have hbal : 2 * (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q) =
      ∑ idx : Fin 9, ∑ d : Fin 3, qExpR τ (Complex.I • ((∑ a : Fin 3, ∑ c : Fin 3,
        (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)) * L_op l d)) := by
    have hL2 : ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A idx a * matComm (L_sq l) (A idx a)) =
        2 * W_tot l b τ + ∑ idx : Fin 9, ∑ d : Fin 3, qExpR τ (Complex.I • ((∑ a : Fin 3, ∑ c : Fin 3,
          (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)) * L_op l d)) := by
      have hi : ∀ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A idx a * matComm (L_sq l) (A idx a)) =
          2 * (∑ a : Fin 3, qExpR τ (A idx a * A idx a)) + ∑ d : Fin 3, qExpR τ (Complex.I •
            ((∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)) * L_op l d)) := fun idx => by
        rw [← qExpR_sum, hRHS idx, qExpR_add, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          qExpR_smul, qExpR_sum, Finset.smul_sum, qExpR_sum]
      simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    linear_combination hL2 - hLHS - 2 * W_sum_eq_W_tot l b hτ hq hsupp
  have h1_bd : |j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q| ≤
      13824 * (j + 1) / (b ^ 2 * (V l : ℝ)) := by
    have htd : ∀ (idx : Fin 9) (d : Fin 3), |qExpR τ (Complex.I • ((∑ a : Fin 3, ∑ c : Fin 3,
        (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)) * L_op l d))| ≤
        1024 * (j + 1) / (b ^ 2 * (V l : ℝ)) := by
      intro idx d
      set M := ∑ a : Fin 3, ∑ c : Fin 3, (leviCivita d a c : ℂ) • matComm (A idx a) (A idx c)
      have hMn : opNorm M ≤ 1024 / (b ^ 2 * (V l : ℝ)) := by
        dsimp only [M]; refine (opNorm_sum_le _ _).trans ?_
        calc ∑ a : Fin 3, opNorm _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, |leviCivita d a c| * (512 / (b ^ 2 * (V l : ℝ))) :=
              Finset.sum_le_sum fun a _ => (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
                rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (A_helix_comm_opNorm_le l hb0 hb1 idx a c) (abs_nonneg _))
          _ = 1024 / (b ^ 2 * (V l : ℝ)) := by
              rw [show ∑ a : Fin 3, ∑ c : Fin 3, |leviCivita d a c| * (512 / (b ^ 2 * (V l : ℝ))) =
                (∑ a : Fin 3, ∑ c : Fin 3, |leviCivita d a c|) * (512 / (b ^ 2 * (V l : ℝ))) by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
                sum_abs_leviCivita]; ring
      have hqM : Real.sqrt (qExpR τ (M * Mᴴ)) ≤ 1024 / (b ^ 2 * (V l : ℝ)) :=
        (Real.sqrt_le_sqrt (((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
          ((opNorm_mul_le _ _).trans (by
            rw [opNorm_conjTranspose]
            exact (mul_le_mul hMn hMn (opNorm_nonneg M) (by positivity)).trans_eq (sq _).symm)))).trans_eq
          (Real.sqrt_sq (by positivity))
      have hqL : Real.sqrt (qExpR τ ((L_op l d)ᴴ * L_op l d)) ≤ j + 1 := by
        have h1 : qExpR τ ((L_op l d)ᴴ * L_op l d) ≤ (j + 1) ^ 2 := by
          rw [(L_op_herm l d).eq]
          have hle := Finset.single_le_sum (f := fun c : Fin 3 => qExpR τ (L_op l c * L_op l c))
            (fun c _ => by
              rw [show L_op l c * L_op l c = (L_op l c)ᴴ * L_op l c by rw [(L_op_herm l c).eq]]
              exact qExpR_nonneg_of_posSemidef hτ.psd (Matrix.posSemidef_conjTranspose_mul_self _))
            (Finset.mem_univ d)
          have hsum : ∑ c : Fin 3, qExpR τ (L_op l c * L_op l c) = casEig l q := by
            rw [← qExpR_sum]; exact qExpR_L_sq_of_supp hτ hsupp
          have hc : casEig l q ≤ (j + 1) ^ 2 := by dsimp only [j]; unfold casEig; nlinarith
          linarith
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hj1_pos.le)
      have habs : |qExpR τ (Complex.I • (M * L_op l d))| ≤ ‖qExp τ (M * L_op l d)‖ :=
        (Complex.abs_re_le_norm (qExp τ (Complex.I • (M * L_op l d)))).trans_eq
          (by rw [qExp_smul, norm_mul, Complex.norm_I, one_mul])
      exact (habs.trans (qExp_cauchy_schwarz_sqrt hτ.psd M (L_op l d))).trans
        ((mul_le_mul hqM hqL (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
    have hs : |2 * (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q)| ≤
        27 * (1024 * (j + 1) / (b ^ 2 * (V l : ℝ))) := by
      rw [hbal]
      calc |∑ idx : Fin 9, ∑ d : Fin 3, _| ≤ ∑ _idx : Fin 9, ∑ _d : Fin 3, (1024 * (j + 1) / (b ^ 2 * (V l : ℝ))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => htd idx d))
        _ = 27 * (1024 * (j + 1) / (b ^ 2 * (V l : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h27 : 27 * (1024 * (j + 1) / (b ^ 2 * (V l : ℝ))) =
        2 * (13824 * (j + 1) / (b ^ 2 * (V l : ℝ))) := by ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), h27] at hs; linarith
  refine ⟨h1_bd, ?_⟩
  have hWtot_bd : W_tot l b τ ≤ 1728 / b ^ 2 := by
    unfold W_tot
    calc ∑ idx : Fin 9, ∑ a : Fin 3, qExpR τ (A_helix l b idx a * A_helix l b idx a)
        ≤ ∑ _idx : Fin 9, ∑ _a : Fin 3, (64 / b ^ 2) :=
          Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun a _ =>
            ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ((opNorm_mul_le _ _).trans
              ((mul_le_mul (A_helix_opNorm_le l hb0 hb1 idx a) (A_helix_opNorm_le l hb0 hb1 idx a)
                (opNorm_nonneg _) (by positivity)).trans_eq (by ring)))
      _ = 1728 / b ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hWp_nn : 0 ≤ W_plus l b τ q := by unfold W_plus; split_ifs; exact W_sec_nonneg l b hτ _; exact le_rfl
  have hW0_nn : 0 ≤ W_stay l b τ q := W_sec_nonneg l b hτ q
  have hWm_nn : 0 ≤ W_minus l b τ q := W_sec_nonneg l b hτ (q + 1)
  have hWpW0 : W_plus l b τ q + W_stay l b τ q ≤ 1728 / b ^ 2 := by linarith [W_sum_eq_W_tot l b hτ hq hsupp]
  have hprod : (j + 1) * |W_plus l b τ q - W_minus l b τ q| ≤
      13824 * (j + 1) / (b ^ 2 * (V l : ℝ)) + 1728 / b ^ 2 := by
    rw [show (j + 1) * |W_plus l b τ q - W_minus l b τ q| =
        |(j + 1) * (W_plus l b τ q - W_minus l b τ q)| by rw [abs_mul, abs_of_pos hj1_pos],
      show (j + 1) * (W_plus l b τ q - W_minus l b τ q) =
        (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q) + (W_plus l b τ q + W_stay l b τ q) by ring]
    have ht := abs_add_le (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q)
      (W_plus l b τ q + W_stay l b τ q)
    rw [abs_of_nonneg (by linarith : 0 ≤ W_plus l b τ q + W_stay l b τ q)] at ht; linarith
  have hj1_le_V : j + 1 ≤ (V l : ℝ) := by
    have hV27 : (27 : ℝ) ≤ V l := by
      rw [V_eq_R_pow l]; have := R_ge_three l; nlinarith [sq_nonneg (R l)]
    dsimp only [j]; unfold jVal; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hdiv := div_le_div_of_nonneg_right hprod hj1_pos.le
  rw [mul_div_cancel_left₀ _ hj1_pos.ne'] at hdiv
  calc |W_plus l b τ q - W_minus l b τ q|
      ≤ 13824 / b ^ 2 * (V l : ℝ)⁻¹ + 1728 / (b ^ 2 * (j + 1)) :=
        hdiv.trans_eq (by field_simp [hb0.ne', hVpos.ne', hj1_pos.ne'])
    _ ≤ 13824 / b ^ 2 * (j + 1)⁻¹ + 1728 / (b ^ 2 * (j + 1)) := by
        linarith [mul_le_mul_of_nonneg_left ((inv_le_inv₀ hVpos hj1_pos).mpr hj1_le_V)
          (by positivity : 0 ≤ 13824 / b ^ 2)]
    _ = 15552 / (b ^ 2 * (j + 1)) := by field_simp [hb0.ne', hj1_pos.ne']; ring

end SectorWeights

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
