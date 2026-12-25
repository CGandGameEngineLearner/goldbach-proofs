import Mathlib
import Conjectures.CenterManuscripts.CuspSquareCoefficients
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Digits

/-! Quadratic monomials, the functionals lam_h, and lam_h (c L^2) = c h(n). -/

open Polynomial

namespace CDB
noncomputable section

theorem sq_coeffs (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) :
    (LL m k n ^ 2).coeff 0 = k ^ 2 ∧
    (∀ i, (LL m k n ^ 2).coeff (3 ^ i.val) = 8 * k * n i ∧
      (LL m k n ^ 2).coeff (2 * 3 ^ i.val) = 16 * (n i) ^ 2) ∧
    ∀ i j, i < j → (LL m k n ^ 2).coeff (3 ^ i.val + 3 ^ j.val) = 32 * n i * n j :=
  Conjectures.CenterManuscripts.CuspSquareCoefficients (m + 1) k n

def ex {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) : ℕ := ∑ i, σ i * 3 ^ i.val

theorem classify {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) (h : ∑ i, σ i ≤ 2) :
    σ = 0 ∨ (∃ i, σ = Finsupp.single i 1) ∨ (∃ i, σ = Finsupp.single i 2) ∨
      (∃ i l, i < l ∧ σ = Finsupp.single i 1 + Finsupp.single l 1) := by
  classical
  by_cases h0 : ∀ i, σ i = 0
  · left; ext i; simp [h0 i]
  push Not at h0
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
  push Not at hz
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

theorem ex_single {m : ℕ} (i : Fin (m + 1)) (a : ℕ) :
    ex (Finsupp.single i a) = a * 3 ^ i.val := by
  classical
  unfold ex
  simp [Finsupp.single_apply]

theorem ex_add {m : ℕ} (σ τ : Fin (m + 1) →₀ ℕ) : ex (σ + τ) = ex σ + ex τ := by
  unfold ex; simp [add_mul, Finset.sum_add_distrib]

theorem prod_single {m : ℕ} (n : Fin (m + 1) → ℤ) (i : Fin (m + 1)) (a : ℕ) :
    ∏ j, n j ^ (Finsupp.single i a) j = n i ^ a := by
  classical
  simp [Finsupp.single_apply]

/-- normalising constants c_sigma -/
def cc {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) : ℤ := (LL m 1 (fun _ => 1) ^ 2).coeff (ex σ)

theorem coeff_shape {m : ℕ} (σ : Fin (m + 1) →₀ ℕ) (h : ∑ i, σ i ≤ 2) (n : Fin (m + 1) → ℤ) :
    (LL m 1 n ^ 2).coeff (ex σ) = cc σ * ∏ i, n i ^ σ i ∧ cc σ ≠ 0 := by
  have A := sq_coeffs m 1 n
  have B := sq_coeffs m 1 (fun _ => 1)
  unfold cc
  rcases classify σ h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, l, hil, rfl⟩
  · simp [ex, A.1, B.1]
  · rw [ex_single, one_mul, (A.2.1 i).1, (B.2.1 i).1, prod_single]; norm_num
  · rw [ex_single, (A.2.1 i).2, (B.2.1 i).2, prod_single]; norm_num
  · rw [ex_add, ex_single, ex_single, one_mul, one_mul, A.2.2 i l hil, B.2.2 i l hil]
    have : ∏ j, n j ^ ((Finsupp.single i 1 + Finsupp.single l 1 : Fin (m + 1) →₀ ℕ) j) = n i * n l := by
      simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, prod_single, pow_one]
    rw [this]; norm_num; ring

def lam {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) (w : ℚ[X]) : ℚ :=
  ∑ σ ∈ h.support, (h.coeff σ : ℚ) * w.coeff (ex σ) / (cc σ : ℚ)

theorem lam_add {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) (w w' : ℚ[X]) :
    lam h (w + w') = lam h w + lam h w' := by
  unfold lam; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _; rw [coeff_add]; ring

theorem lam_smul {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) (c : ℚ) (w : ℚ[X]) :
    lam h (C c * w) = c * lam h w := by
  unfold lam; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; rw [coeff_C_mul]; ring

theorem lam_zero {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) : lam h 0 = 0 := by
  simp [lam]

theorem LQ_sq_coeff (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) (e : ℕ) :
    (LQ m k n ^ 2).coeff e = ((LL m k n ^ 2).coeff e : ℚ) := by
  rw [LQ, ← Polynomial.map_pow, coeff_map]; rfl

theorem lam_L2 {m : ℕ} (h : MvPolynomial (Fin (m + 1)) ℤ) (hdeg : h.totalDegree ≤ 2)
    (n : Fin (m + 1) → ℤ) (c : ℚ) :
    lam h (C c * LQ m 1 n ^ 2) = c * (MvPolynomial.eval n h : ℚ) := by
  rw [lam_smul, MvPolynomial.eval_eq']
  congr 1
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
  have : (cc σ : ℚ) ≠ 0 := by exact_mod_cast e2
  field_simp

end
end CDB
