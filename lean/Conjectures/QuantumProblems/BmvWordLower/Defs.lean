import Mathlib

/-!
Shared definitions and interface types for `Conjectures.QuantumProblems.BmvWordLower`.

Mathematical proof structure follows Saturnboots (2026),
*The lower bound in the refined Bessis--Moussa--Villani conjecture*
(Open Quantum Problems M14), building on Dinh--Le--Vuong (arXiv:2610.31851)
and Mlotkowski--Penson--Zyczkowski (arXiv:1211.7259).
-/

open scoped ComplexOrder

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Normalized mean trace of all words with `n` copies of `A` and `m` copies of `B`. -/
def wordAvg {d : ℕ} (n m : ℕ) (A B : Mat d) : ℂ :=
  let W := (Finset.univ : Finset (Fin (n + m) → Bool)).filter
    (fun w => (Finset.univ.filter (fun i => w i = true)).card = n)
  (∑ w ∈ W, (List.ofFn (fun i => if w i then A else B)).prod.trace) /
    ((Nat.choose (n + m) n : ℕ) : ℂ)

/-- Real power of a Hermitian (in particular positive definite) matrix via `cfc`. -/
def matPow {d : ℕ} (A : Mat d) (p : ℝ) : Mat d :=
  cfc (fun x : ℝ => x ^ p) A

/-- Eigenvalues of a Hermitian matrix sorted in nondecreasing order. -/
def sortedEigenvalues {d : ℕ} {M : Mat d} (hM : M.IsHermitian) : Fin d → ℝ :=
  hM.eigenvalues ∘ Tuple.sort hM.eigenvalues

lemma sortedEigenvalues_monotone {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    Monotone (sortedEigenvalues hM) :=
  Tuple.monotone_sort hM.eigenvalues

lemma sum_sortedEigenvalues {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ j : Fin d, f (sortedEigenvalues hM j) = ∑ j : Fin d, f (hM.eigenvalues j) :=
  Equiv.sum_comp (Tuple.sort hM.eigenvalues) (fun i => f (hM.eigenvalues i))

/-- Spectral bounds for any Hermitian matrix on `Fin d` (`0 < d`). -/
def specMin {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian) : ℝ :=
  sortedEigenvalues hM ⟨0, hd⟩

def specMax {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian) : ℝ :=
  sortedEigenvalues hM ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩

lemma specMin_le_eigenvalues {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian) (i : Fin d) :
    specMin hd hM ≤ hM.eigenvalues i := by
  have h1 : specMin hd hM ≤ sortedEigenvalues hM ((Tuple.sort hM.eigenvalues).symm i) :=
    sortedEigenvalues_monotone hM (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  simpa [sortedEigenvalues] using h1

lemma eigenvalues_le_specMax {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian) (i : Fin d) :
    hM.eigenvalues i ≤ specMax hd hM := by
  have h1 : sortedEigenvalues hM ((Tuple.sort hM.eigenvalues).symm i) ≤ specMax hd hM :=
    sortedEigenvalues_monotone hM (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt ((Tuple.sort hM.eigenvalues).symm i).isLt))
  simpa [sortedEigenvalues] using h1

lemma specMin_pos_of_posDef {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.PosDef) :
    0 < specMin hd hM.isHermitian :=
  hM.eigenvalues_pos _

/-- Trace of `cfc f M` for a Hermitian matrix equals the sum of `f` over its eigenvalues. -/
lemma trace_cfc_re {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace.re = ∑ i : Fin d, f (hM.eigenvalues i) := by
  rw [hM.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have htr : (((hM.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues) *
      star (hM.eigenvectorUnitary : Mat d))).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues)).trace := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal]
  simp [Function.comp_def]

/-- Matrix pinching data: a unitary `U` diagonalizing `A` with real diagonal `a_vec`,
pinched diagonal `d_vec` of `U* B U`, and a nonnegative integrable planar density `k`
supported on `[a_min, a_max] × [b_min, b_max]` realizing the Dinh--Le--Vuong pinching formula. -/
structure PinchingData {d : ℕ} (A B : Mat d) (a_min a_max b_min b_max : ℝ) where
  U : Matrix.unitaryGroup (Fin d) ℂ
  a_vec : Fin d → ℝ
  d_vec : Fin d → ℝ
  hA_diag : A = U.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star U.val
  hd_diag : ∀ i : Fin d, (star U.val * B * U.val) i i = (d_vec i : ℂ)
  ha_bounds : ∀ i : Fin d, a_min ≤ a_vec i ∧ a_vec i ≤ a_max
  hd_bounds : ∀ i : Fin d, b_min ≤ d_vec i ∧ d_vec i ≤ b_max
  k : ℝ × ℝ → ℝ
  hk_nonneg : ∀ p : ℝ × ℝ, 0 ≤ k p
  hk_support : ∀ p : ℝ × ℝ, p ∉ Set.Icc a_min a_max ×ˢ Set.Icc b_min b_max → k p = 0
  hk_integrable : MeasureTheory.Integrable k MeasureTheory.volume
  hpinch : ∀ (s t : ℝ) (I : Set ℝ) (h : ℝ → ℝ),
    IsOpen I →
    (∀ a ∈ Set.Icc a_min a_max, ∀ b ∈ Set.Icc b_min b_max, s * a + t * b ∈ I) →
    ContDiffOn ℝ 2 h I →
    (cfc h (s • A + t • B)).trace.re =
      (∑ i : Fin d, h (s * a_vec i + t * d_vec i)) +
      t ^ 2 * ∫ p : ℝ × ℝ, deriv (deriv h) (s * p.1 + t * p.2) * k p

end Conjectures.QuantumProblems.BmvWordLower
end
