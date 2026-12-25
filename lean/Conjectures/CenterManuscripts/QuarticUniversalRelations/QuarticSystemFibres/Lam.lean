import Conjectures.CenterManuscripts.CuspSquareCoefficients
import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Rho

/-! The linear functionals lambda_h on Q[T], and lambda_h (L^2) = h(n). -/

open Polynomial

namespace QSF
noncomputable section

/-- L = 1 + 4 sum n_i T^(3^i) over Z -/
def LZ (m : ℕ) (n : Fin (m + 1) → ℤ) : ℤ[X] :=
  C 1 + ∑ i : Fin (m + 1), monomial (3 ^ i.val) (4 * n i)

/-- L over Q -/
def LQ (m : ℕ) (n : Fin (m + 1) → ℤ) : ℚ[X] := (LZ m n).map (Int.castRingHom ℚ)

lemma sq_coeffs (m : ℕ) (n : Fin (m + 1) → ℤ) :
    (LZ m n ^ 2).coeff 0 = 1 ^ 2 ∧
    (∀ i, (LZ m n ^ 2).coeff (3 ^ i.val) = 8 * 1 * n i ∧
      (LZ m n ^ 2).coeff (2 * 3 ^ i.val) = 16 * (n i) ^ 2) ∧
    ∀ i j, i < j → (LZ m n ^ 2).coeff (3 ^ i.val + 3 ^ j.val) = 32 * n i * n j :=
  Conjectures.CenterManuscripts.CuspSquareCoefficients (m + 1) 1 n

/-- the base-3 exponent of a monomial -/
def ee {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) : ℕ := ∑ i, σ i * 3 ^ (i : ℕ)

/-- the scale of a monomial -/
def scale {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) : ℤ := (LZ m (fun _ => 1) ^ 2).coeff (ee σ)

/-- lambda_h(p) -/
def lam (m : ℕ) (h : MvPolynomial (Fin (m + 1)) ℤ) (p : ℚ[X]) : ℚ :=
  ∑ σ ∈ h.support, (h.coeff σ : ℚ) * p.coeff (ee σ) / (scale σ : ℚ)

lemma lam_add (m : ℕ) (h : MvPolynomial (Fin (m + 1)) ℤ) (p q : ℚ[X]) :
    lam m h (p + q) = lam m h p + lam m h q := by
  unfold lam
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_add]; ring

lemma lam_C_mul (m : ℕ) (h : MvPolynomial (Fin (m + 1)) ℤ) (c : ℚ) (p : ℚ[X]) :
    lam m h (C c * p) = c * lam m h p := by
  unfold lam
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_C_mul]; ring

lemma lam_zero (m : ℕ) (h : MvPolynomial (Fin (m + 1)) ℤ) : lam m h 0 = 0 := by
  simp [lam]

lemma lam_neg (m : ℕ) (h : MvPolynomial (Fin (m + 1)) ℤ) (p : ℚ[X]) :
    lam m h (-p) = - lam m h p := by
  rw [show -p = C (-1) * p by simp, lam_C_mul]; ring

theorem classify {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) (h : ∑ i, σ i ≤ 2) :
    σ = 0 ∨ (∃ i, σ = Finsupp.single i 1) ∨ (∃ i, σ = Finsupp.single i 2) ∨
      (∃ i l, i < l ∧ σ = Finsupp.single i 1 + Finsupp.single l 1) := by
  classical
  by_cases h0 : ∀ i, σ i = 0
  · left; ext i; simp [h0 i]
  push_neg at h0
  obtain ⟨i, hi⟩ := h0
  have hs := Finset.add_sum_erase Finset.univ (fun j => σ j) (Finset.mem_univ i)
  by_cases h2 : 2 ≤ σ i
  · have hz : ∀ j ∈ Finset.univ.erase i, σ j = 0 :=
      (Finset.sum_eq_zero_iff).mp (by omega)
    right; right; left
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj, hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)]
  have h1 : σ i = 1 := by omega
  by_cases hz : ∀ j ∈ Finset.univ.erase i, σ j = 0
  · right; left
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp [h1]
    · simp [Finsupp.single_apply, Ne.symm hj, hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)]
  push_neg at hz
  obtain ⟨l, hl, hl0⟩ := hz
  have hli : l ≠ i := (Finset.mem_erase.mp hl).1
  have hs2 := Finset.add_sum_erase (Finset.univ.erase i) (fun j => σ j) hl
  have hz2 : ∀ j ∈ (Finset.univ.erase i).erase l, σ j = 0 :=
    (Finset.sum_eq_zero_iff).mp (by omega)
  have hl1 : σ l = 1 := by omega
  have key : σ = Finsupp.single i 1 + Finsupp.single l 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [Finsupp.single_apply, hli, h1]
    by_cases hj' : j = l
    · subst hj'; simp [Finsupp.single_apply, hj, hl1]
    · simp [Finsupp.single_apply, Ne.symm hj, Ne.symm hj',
        hz2 j (Finset.mem_erase.mpr ⟨hj', Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩)]
  right; right; right
  rcases lt_or_gt_of_ne hli with hlt | hlt
  · exact ⟨l, i, hlt, key.trans (add_comm _ _)⟩
  · exact ⟨i, l, hlt, key⟩

theorem ee_single {m : ℕ} (i : Fin (m + 1)) (a : ℕ) :
    ee (Finsupp.single i a) = a * 3 ^ i.val := by
  classical
  unfold ee
  simp [Finsupp.single_apply]

theorem ee_add {m : ℕ} (σ τ : Fin (m + 1) →₀ ℕ) : ee (σ + τ) = ee σ + ee τ := by
  unfold ee; simp [add_mul, Finset.sum_add_distrib]

theorem prod_single {m : ℕ} (n : Fin (m + 1) → ℤ) (i : Fin (m + 1)) (a : ℕ) :
    ∏ j, n j ^ (Finsupp.single i a) j = n i ^ a := by
  classical
  simp [Finsupp.single_apply]

theorem coeff_shape {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) (h : ∑ i, σ i ≤ 2) (n : Fin (m + 1) → ℤ) :
    (LZ m n ^ 2).coeff (ee σ) = scale σ * ∏ i, n i ^ σ i ∧ scale σ ≠ 0 := by
  have A := sq_coeffs m n
  have B := sq_coeffs m (fun _ => 1)
  unfold scale
  rcases classify σ h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, l, hil, rfl⟩
  · simp [ee, A.1, B.1]
  · rw [ee_single, one_mul, (A.2.1 i).1, (B.2.1 i).1, prod_single]; norm_num
  · rw [ee_single, (A.2.1 i).2, (B.2.1 i).2, prod_single]; norm_num
  · rw [ee_add, ee_single, ee_single, one_mul, one_mul, A.2.2 i l hil, B.2.2 i l hil]
    have : ∏ j, n j ^ ((Finsupp.single i 1 + Finsupp.single l 1 : Fin (m + 1) →₀ ℕ) j) =
        n i * n l := by
      simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, prod_single, pow_one]
    rw [this]; norm_num; ring

theorem LQ_sq_coeff (m : ℕ) (n : Fin (m + 1) → ℤ) (e : ℕ) :
    (LQ m n ^ 2).coeff e = ((LZ m n ^ 2).coeff e : ℚ) := by
  rw [LQ, ← Polynomial.map_pow, coeff_map]; rfl

theorem lam_L2 {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) (hdeg : h.totalDegree ≤ 2)
    (n : Fin (m + 1) → ℤ) : lam m h (LQ m n ^ 2) = (MvPolynomial.eval n h : ℚ) := by
  rw [MvPolynomial.eval_eq']
  unfold lam
  push_cast
  apply Finset.sum_congr rfl
  intro σ hσ
  have hd : ∑ i, σ i ≤ 2 := by
    have := MvPolynomial.le_totalDegree hσ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  obtain ⟨e1, e2⟩ := coeff_shape σ hd n
  rw [LQ_sq_coeff, e1]
  push_cast
  have : (scale σ : ℚ) ≠ 0 := by exact_mod_cast e2
  field_simp

end
end QSF
