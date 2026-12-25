import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMono

/-!
Sign symmetry (first assertion of Lemma reflection24).

Conjugating by a diagonal sign matrix replaces `A, B, C` by `e2 e3 A, e1 e3 B, e1 e2 C`.
Hence every monomial of entry 13 of a word matrix has exponent parities `010` or `101`, and
every monomial of entry 23 has parities `100` or `011`.
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

/-- Scaling of the letters. -/
def scl (c : Fin 3 → ℤ) : P3 →ₐ[ℤ] P3 := aeval (fun i => C (c i) * X i)

theorem scl_monomial (c : Fin 3 → ℤ) (s : Fin 3 →₀ ℕ) (a : ℤ) :
    scl c (monomial s a) = monomial s (a * ∏ i, c i ^ s i) := by
  rw [scl, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [algebraMap_int_eq, eq_intCast, map_mul, map_prod, map_pow]
  ring

theorem coeff_scl (c : Fin 3 → ℤ) (p : P3) (s : Fin 3 →₀ ℕ) :
    (scl c p).coeff s = (∏ i, c i ^ s i) * p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [scl_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring
  | add p q hp hq => simp [map_add, hp, hq, mul_add]

/-- Diagonal sign matrix. -/
def Dg (ε : Fin 3 → ℤ) : M3 := Matrix.diagonal (fun i => (ε i : P3))

/-- The letter scaling attached to a sign vector. -/
def sgn (ε : Fin 3 → ℤ) : Fin 3 → ℤ := ![ε 1 * ε 2, ε 0 * ε 2, ε 0 * ε 1]

theorem conj_Smat (ε : Fin 3 → ℤ) (hε : ∀ i, ε i * ε i = 1) (i : Fin 3) :
    Dg ε * Smat i * Dg ε = (scl (sgn ε)).toRingHom.mapMatrix (Smat i) := by
  have h0 := hε 0
  have h1 := hε 1
  have h2 := hε 2
  have q0 : ((ε 0 : P3)) * (ε 0 : P3) = 1 := by exact_mod_cast h0
  have q1 : ((ε 1 : P3)) * (ε 1 : P3) = 1 := by exact_mod_cast h1
  have q2 : ((ε 2 : P3)) * (ε 2 : P3) = 1 := by exact_mod_cast h2
  refine Matrix.ext (fun a b => ?_)
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [Dg, Smat, scl, sgn, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;>
    first
    | (linear_combination (X 2 : P3) * q0) | (linear_combination (X 1 : P3) * q0)
    | (linear_combination (X 2 : P3) * q1) | (linear_combination (X 0 : P3) * q1)
    | (linear_combination (X 1 : P3) * q2) | (linear_combination (X 0 : P3) * q2)
    | (linear_combination (-(X 2 : P3)) * q0) | (linear_combination q0)
    | (linear_combination q1) | (linear_combination q2) | ring

theorem Dg_mul_Dg (ε : Fin 3 → ℤ) (hε : ∀ i, ε i * ε i = 1) : Dg ε * Dg ε = 1 := by
  rw [Dg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact_mod_cast hε i

theorem conj_wmat (ε : Fin 3 → ℤ) (hε : ∀ i, ε i * ε i = 1) (w : List (Fin 3)) :
    Dg ε * wmat w * Dg ε = (scl (sgn ε)).toRingHom.mapMatrix (wmat w) := by
  induction w with
  | nil => simp [Dg_mul_Dg ε hε]
  | cons i w ih =>
    rw [wmat_cons, map_mul, ← ih, ← conj_Smat ε hε i]
    calc Dg ε * (Smat i * wmat w) * Dg ε
        = Dg ε * Smat i * (Dg ε * Dg ε) * wmat w * Dg ε := by
          rw [Dg_mul_Dg ε hε]; noncomm_ring
      _ = Dg ε * Smat i * Dg ε * (Dg ε * wmat w * Dg ε) := by noncomm_ring

theorem entry_sym (ε : Fin 3 → ℤ) (hε : ∀ i, ε i * ε i = 1) (w : List (Fin 3)) (a b : Fin 3)
    (s : Fin 3 →₀ ℕ) :
    (ε a * ε b) * (wmat w a b).coeff s = (∏ i, sgn ε i ^ s i) * (wmat w a b).coeff s := by
  have h := congrArg (fun M : M3 => (M a b).coeff s) (conj_wmat ε hε w)
  simp only [Dg, Matrix.diagonal_mul, Matrix.mul_diagonal, RingHom.mapMatrix_apply,
    Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [coeff_scl] at h
  rw [← h]
  have : ((ε a : P3) * wmat w a b * (ε b : P3)) = C (ε a * ε b) * wmat w a b := by
    simp only [map_mul, eq_intCast]; ring
  rw [this, coeff_C_mul]

/-- Parities of the monomials in entry 13. -/
theorem parity13 (w : List (Fin 3)) (s : Fin 3 →₀ ℕ) (hs : (wmat w 0 2).coeff s ≠ 0) :
    (s 1 + s 2) % 2 = 1 ∧ (s 0 + s 2) % 2 = 0 ∧ (s 0 + s 1) % 2 = 1 := by
  have key : ∀ ε : Fin 3 → ℤ, (∀ i, ε i * ε i = 1) →
      ε 0 * ε 2 = ∏ i, sgn ε i ^ s i := fun ε hε =>
    mul_right_cancel₀ hs (entry_sym ε hε w 0 2 s)
  have k1 := key ![-1, 1, 1] (by intro i; fin_cases i <;> simp)
  have k2 := key ![1, -1, 1] (by intro i; fin_cases i <;> simp)
  have k3 := key ![1, 1, -1] (by intro i; fin_cases i <;> simp)
  simp [sgn, Fin.prod_univ_three] at k1 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.even_or_odd (s 1 + s 2) with h | h
    · rw [← pow_add, h.neg_one_pow] at k1; norm_num at k1
    · exact Nat.odd_iff.mp h
  · rcases Nat.even_or_odd (s 0 + s 2) with h | h
    · exact Nat.even_iff.mp h
    · rw [← pow_add, h.neg_one_pow] at k2; norm_num at k2
  · rcases Nat.even_or_odd (s 0 + s 1) with h | h
    · rw [← pow_add, h.neg_one_pow] at k3; norm_num at k3
    · exact Nat.odd_iff.mp h

/-- Parities of the monomials in entry 23. -/
theorem parity23 (w : List (Fin 3)) (s : Fin 3 →₀ ℕ) (hs : (wmat w 1 2).coeff s ≠ 0) :
    (s 1 + s 2) % 2 = 0 ∧ (s 0 + s 2) % 2 = 1 ∧ (s 0 + s 1) % 2 = 1 := by
  have key : ∀ ε : Fin 3 → ℤ, (∀ i, ε i * ε i = 1) →
      ε 1 * ε 2 = ∏ i, sgn ε i ^ s i := fun ε hε =>
    mul_right_cancel₀ hs (entry_sym ε hε w 1 2 s)
  have k1 := key ![-1, 1, 1] (by intro i; fin_cases i <;> simp)
  have k2 := key ![1, -1, 1] (by intro i; fin_cases i <;> simp)
  have k3 := key ![1, 1, -1] (by intro i; fin_cases i <;> simp)
  simp [sgn, Fin.prod_univ_three] at k1 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.even_or_odd (s 1 + s 2) with h | h
    · exact Nat.even_iff.mp h
    · rw [← pow_add, h.neg_one_pow] at k1; norm_num at k1
  · rcases Nat.even_or_odd (s 0 + s 2) with h | h
    · rw [← pow_add, h.neg_one_pow] at k2; norm_num at k2
    · exact Nat.odd_iff.mp h
  · rcases Nat.even_or_odd (s 0 + s 1) with h | h
    · rw [← pow_add, h.neg_one_pow] at k3; norm_num at k3
    · exact Nat.odd_iff.mp h

end

end SurfaceCore
