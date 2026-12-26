import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroAux
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroSubspace
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFil

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

section KempfNess

section MainKempfNess

variable {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_smul_real_kn {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  change (c • A)ᴴ = c • A
  rw [Matrix.conjTranspose_smul, star_trivial, hA]

lemma tendsto_finset_sum_kn {ι α : Type 0} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (L i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_sum_kn {ι α : Type 0} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum_kn {ι α : Type 0} [TopologicalSpace α]
    (s : Finset ι) (K : Set α) (f : ι → α → ℝ) (h : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma diagonal_add_kn {ι : Type 0} [DecidableEq ι] (d1 d2 : ι → ℝ) :
    Matrix.diagonal d1 + Matrix.diagonal d2 = Matrix.diagonal (fun i => d1 i + d2 i) := by
  ext a b; by_cases h : a = b <;> simp [h]

lemma diagonal_sub_kn {ι : Type 0} [DecidableEq ι] (d1 d2 : ι → ℝ) :
    Matrix.diagonal d1 - Matrix.diagonal d2 = Matrix.diagonal (fun i => d1 i - d2 i) := by
  ext a b; by_cases h : a = b <;> simp [h]

lemma conj_diag_mul_T {k : Type 0} [Fintype k] [DecidableEq k]
    (U : Matrix.unitaryGroup k ℝ) (d1 d2 : k → ℝ) :
    (U.1 * Matrix.diagonal d1 * U.1ᵀ) * (U.1 * Matrix.diagonal d2 * U.1ᵀ) =
      U.1 * Matrix.diagonal (fun i => d1 i * d2 i) * U.1ᵀ :=
  conj_diag_mul U d1 d2

lemma posDef_inv_conj_diag {k : Type 0} [Fintype k] [DecidableEq k]
    {H : Matrix k k ℝ} (hH : H.PosDef) :
    H⁻¹ = hH.isHermitian.eigenvectorUnitary.1 *
      Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i)⁻¹) *
      hH.isHermitian.eigenvectorUnitary.1ᵀ := by
  let U := hH.isHermitian.eigenvectorUnitary
  let d := hH.isHermitian.eigenvalues
  refine Matrix.inv_eq_right_inv ?_
  have hH_eq : H = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hH.isHermitian
  conv_lhs => arg 1; rw [hH_eq]
  change (U.1 * Matrix.diagonal d * U.1ᵀ) * (U.1 * Matrix.diagonal (fun i => (d i)⁻¹) * U.1ᵀ) = 1
  rw [conj_diag_mul_T]
  have h1 : Matrix.diagonal (fun i => d i * (d i)⁻¹) = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact mul_inv_cancel₀ (hH.eigenvalues_pos i).ne'
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [h1, Matrix.mul_one, unitary_mul_transpose]

lemma posDefSqrt_one_kn {k : Type 0} [Fintype k] [DecidableEq k] :
    posDefSqrt (Matrix.PosDef.one (n := k) (R := ℝ)) = 1 := by
  let h1_pd : (1 : Matrix k k ℝ).PosDef := Matrix.PosDef.one
  let U := h1_pd.isHermitian.eigenvectorUnitary
  have hev1 : ∀ i : k, h1_pd.isHermitian.eigenvalues i = 1 := by
    intro i
    have hdiag : Matrix.diagonal h1_pd.isHermitian.eigenvalues = 1 := by
      have h0 : (1 : Matrix k k ℝ) = U.1 * Matrix.diagonal h1_pd.isHermitian.eigenvalues * U.1ᵀ :=
        spectral_eq_conj_diag h1_pd.isHermitian
      have h1 := congrArg (fun M => U.1ᵀ * M * U.1) h0
      simp only [Matrix.mul_one] at h1
      have hL : U.1ᵀ * U.1 = 1 := unitary_transpose_mul U
      have hR : U.1ᵀ * (U.1 * Matrix.diagonal h1_pd.isHermitian.eigenvalues * U.1ᵀ) * U.1 =
          Matrix.diagonal h1_pd.isHermitian.eigenvalues := by
        calc U.1ᵀ * (U.1 * Matrix.diagonal h1_pd.isHermitian.eigenvalues * U.1ᵀ) * U.1
            = (U.1ᵀ * U.1) * Matrix.diagonal h1_pd.isHermitian.eigenvalues * (U.1ᵀ * U.1) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal h1_pd.isHermitian.eigenvalues := by
                rw [hL, Matrix.one_mul, Matrix.mul_one]
      rw [hL, hR] at h1
      exact h1.symm
    have h := congrFun (congrFun hdiag i) i
    simpa using h
  have hsq : Matrix.diagonal (fun i => Real.sqrt (h1_pd.isHermitian.eigenvalues i)) = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [hev1 i]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hdef : posDefSqrt h1_pd = U.1 * Matrix.diagonal (fun i => Real.sqrt (h1_pd.isHermitian.eigenvalues i)) * U.1ᵀ := rfl
  rw [hdef, hsq, Matrix.mul_one, unitary_mul_transpose]

lemma dotProduct_hermitian_mulVec {k : Type 0} [Fintype k]
    {A : Matrix k k ℝ} (hA : A.IsHermitian) (w v : k → ℝ) :
    dotProduct w (A.mulVec v) = dotProduct (A.mulVec w) v := by
  have hT : Aᵀ = A := hA
  simp only [dotProduct, Matrix.mulVec]
  trans ∑ r, ∑ s, w r * A r s * v s
  · refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by
      have hrs : A r s = A s r := by
        have := congrFun (congrFun hT s) r; simpa [Matrix.transpose_apply] using this
      rw [hrs]; ring

lemma conj_diag_mulVec_col {k : Type 0} [Fintype k] [DecidableEq k]
    (U : Matrix.unitaryGroup k ℝ) (c : k → ℝ) (j : k) :
    (U.1 * Matrix.diagonal c * U.1ᵀ).mulVec (fun r => U.1 r j) =
      (c j) • (fun r => U.1 r j) := by
  have hstep : U.1ᵀ.mulVec (fun r => U.1 r j) = Pi.single (M := fun _ => ℝ) j (1 : ℝ) := by
    funext i
    have h := congrFun (congrFun (unitary_transpose_mul U) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] at h ⊢
    simpa [eq_comm] using h
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep]
  funext r
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

lemma hermitian_mulVec_eigCol {k : Type 0} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.IsHermitian) (j : k) :
    A.mulVec (fun r => hA.eigenvectorUnitary.1 r j) =
      (hA.eigenvalues j) • (fun r => hA.eigenvectorUnitary.1 r j) := by
  have hspec := congrArg (fun M : Matrix k k ℝ => M.mulVec (fun r => hA.eigenvectorUnitary.1 r j))
    (spectral_eq_conj_diag hA)
  rw [hspec]
  exact conj_diag_mulVec_col hA.eigenvectorUnitary hA.eigenvalues j

lemma symExp_mulVec_eigCol {k : Type 0} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.IsHermitian) (t : ℝ) (j : k) :
    (symExp hA t).mulVec (fun r => hA.eigenvectorUnitary.1 r j) =
      (Real.exp (t * hA.eigenvalues j)) • (fun r => hA.eigenvectorUnitary.1 r j) :=
  conj_diag_mulVec_col hA.eigenvectorUnitary (fun i => Real.exp (t * hA.eigenvalues i)) j

lemma posDef_of_lower_bound {k : Type 0} [Fintype k] [DecidableEq k]
    {H : Matrix k k ℝ} (hH : H.IsHermitian)
    (hpos : ∀ v : k → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) : H.PosDef := by
  refine ⟨hH, fun v hv => ?_⟩
  have hv_fun : (fun i => v i) ≠ 0 := fun h0 => hv (Finsupp.ext fun i => congrFun h0 i)
  have hsum : (v.sum fun i xi => v.sum fun j xj => xi * H i j * xj) =
      dotProduct (fun i => v i) (H.mulVec (fun i => v i)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simpa [star_trivial, hsum] using hpos (fun i => v i) hv_fun


/-- Total degree of a finite family of filtrations `F : Fin r → RFil n`. -/
def famDeg {r : ℕ} (F : Fin r → RFil n) (U : Submodule ℝ (n → ℝ)) : ℝ :=
  ∑ i : Fin r, (F i).deg U

/-- Semistability of `(n → ℝ, F)` at slope `μ`. -/
def FamSemistable {r : ℕ} (F : Fin r → RFil n) (μ : ℝ) : Prop :=
  famDeg F ⊤ = μ * (Fintype.card n : ℝ) ∧
    ∀ U : Submodule ℝ (n → ℝ), famDeg F U ≤ μ * (Module.finrank ℝ U : ℝ)

/-- Total Kempf-Ness potential for `F : Fin r → RFil n`. -/
def famPhi {r : ℕ} (F : Fin r → RFil n) (H : Matrix n n ℝ) : ℝ :=
  ∑ i : Fin r, (F i).phi H

/-- Total Kempf-Ness gradient for `F : Fin r → RFil n`. -/
def famGrad {r : ℕ} (F : Fin r → RFil n) {H : Matrix n n ℝ} (hH : H.PosDef) : Matrix n n ℝ :=
  ∑ i : Fin r, (F i).grad hH

set_option maxHeartbeats 4000000 in
/-- Core regularized Kempf-Ness theorem: if `(n → ℝ, F)` is semistable of slope `μ` with `card n > 0`,
then for every `δ > 0` there exists `H.PosDef` with `‖famGrad F hH - μ • 1‖_F < δ`. -/
theorem exists_small_grad {r : ℕ} (F : Fin r → RFil n) {μ : ℝ}
    (hne : 0 < Fintype.card n) (hss : FamSemistable F μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : Matrix n n ℝ) (hH : H.PosDef), frobNorm (famGrad F hH - μ • (1 : Matrix n n ℝ)) < δ := by
  let N := Fintype.card n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hne
  -- Step 1: Linear bound |famPhi F H| ≤ CΦ * log S(H) for all H ∈ PD_1
  let CΦ : ℝ := ∑ i : Fin r,
    (N : ℝ) * (∑ k : Fin (N - 1), ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩))
  have hCΦ_nn : 0 ≤ CΦ := Finset.sum_nonneg fun i _ =>
    mul_nonneg hN_pos.le (Finset.sum_nonneg fun k _ => sub_nonneg.mpr ((F i).mono (Fin.le_def.mpr (Nat.le_succ k.1))))
  -- S(H) := (H + H.adjugate).trace = (H + H⁻¹).trace on det H = 1
  let S : Matrix n n ℝ → ℝ := fun H => (H + H.adjugate).trace
  have hH_inv_eq_adj : ∀ H : Matrix n n ℝ, H.det = 1 → H⁻¹ = H.adjugate := by
    intro H hdet
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have hS_bounds : ∀ {H : Matrix n n ℝ} (hH : H.PosDef), H.det = 1 →
      2 * (N : ℝ) ≤ S H ∧
      (H - (S H)⁻¹ • (1 : Matrix n n ℝ)).PosSemidef ∧
      ((S H) • (1 : Matrix n n ℝ) - H).PosSemidef := by
    intro H hH hdet
    let U := hH.isHermitian.eigenvectorUnitary
    let d := hH.isHermitian.eigenvalues
    have hd_pos : ∀ i : n, 0 < d i := fun i => hH.eigenvalues_pos i
    have hH_eq : H = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hH.isHermitian
    have hHinv_eq : H⁻¹ = U.1 * Matrix.diagonal (fun i => (d i)⁻¹) * U.1ᵀ := posDef_inv_conj_diag hH
    have hS_eq : S H = ∑ i : n, (d i + (d i)⁻¹) := by
      dsimp [S]
      rw [← hH_inv_eq_adj H hdet, hHinv_eq, hH_eq, ← Matrix.add_mul, ← Matrix.mul_add,
          diagonal_add_kn, Matrix.trace_mul_cycle, unitary_transpose_mul, Matrix.one_mul,
          Matrix.trace_diagonal]
    have h2N : 2 * (N : ℝ) ≤ S H := by
      rw [hS_eq]
      have hterm : ∀ i : n, (2 : ℝ) ≤ d i + (d i)⁻¹ := fun i => by
        have hpos := hd_pos i
        have hsq : 0 ≤ (d i - 1) ^ 2 / d i := by positivity
        have : d i + (d i)⁻¹ - 2 = (d i - 1) ^ 2 / d i := by field_simp [hpos.ne']; ring
        linarith
      calc 2 * (N : ℝ) = ∑ _i : n, (2 : ℝ) := by simp [N, mul_comm]
        _ ≤ ∑ i : n, (d i + (d i)⁻¹) := Finset.sum_le_sum fun i _ => hterm i
    have hS_pos : 0 < S H := by linarith
    have hnn_d : ∀ j : n, 0 ≤ d j + (d j)⁻¹ := fun j => by
      exact add_nonneg (hd_pos j).le (inv_pos.mpr (hd_pos j)).le
    have hdi_le : ∀ i : n, d i ≤ S H := fun i => by
      rw [hS_eq]
      have h1 : d i ≤ d i + (d i)⁻¹ := le_add_of_nonneg_right (inv_pos.mpr (hd_pos i)).le
      exact h1.trans (Finset.single_le_sum (f := fun j => d j + (d j)⁻¹) (fun j _ => hnn_d j) (Finset.mem_univ i))
    have hdi_ge : ∀ i : n, (S H)⁻¹ ≤ d i := fun i => by
      have hinv_le : (d i)⁻¹ ≤ S H := by
        rw [hS_eq]
        have h1 : (d i)⁻¹ ≤ d i + (d i)⁻¹ := le_add_of_nonneg_left (hd_pos i).le
        exact h1.trans (Finset.single_le_sum (f := fun j => d j + (d j)⁻¹) (fun j _ => hnn_d j) (Finset.mem_univ i))
      calc (S H)⁻¹ ≤ ((d i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hd_pos i)) hinv_le
        _ = d i := inv_inv (d i)
    have h1_eq : (1 : Matrix n n ℝ) = U.1 * Matrix.diagonal (fun _ => (1 : ℝ)) * U.1ᵀ := by
      simp [unitary_mul_transpose]
    refine ⟨h2N, ?_, ?_⟩
    · have hsub : H - (S H)⁻¹ • (1 : Matrix n n ℝ) =
          U.1 * Matrix.diagonal (fun i => d i - (S H)⁻¹) * U.1ᵀ := by
        have hsm : (S H)⁻¹ • (1 : Matrix n n ℝ) = U.1 * Matrix.diagonal (fun _ => (S H)⁻¹) * U.1ᵀ := by
          rw [h1_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
          congr 2; ext a b; by_cases h : a = b <;> simp [h]
        rw [hsm]
        conv_lhs => arg 1; rw [hH_eq]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub_kn]
      rw [hsub]
      have hd_psd : (Matrix.diagonal (fun i => d i - (S H)⁻¹)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hdi_ge i)
      have hpsd := hd_psd.conjTranspose_mul_mul_same U.1ᵀ
      have hUT : U.1ᵀᴴ = U.1 := by change U.1ᵀᵀ = U.1; exact Matrix.transpose_transpose U.1
      rw [hUT] at hpsd
      exact hpsd
    · have hsub : (S H) • (1 : Matrix n n ℝ) - H =
          U.1 * Matrix.diagonal (fun i => S H - d i) * U.1ᵀ := by
        have hsm : (S H) • (1 : Matrix n n ℝ) = U.1 * Matrix.diagonal (fun _ => S H) * U.1ᵀ := by
          rw [h1_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
          congr 2; ext a b; by_cases h : a = b <;> simp [h]
        rw [hsm]
        conv_lhs => arg 2; rw [hH_eq]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub_kn]
      rw [hsub]
      have hd_psd : (Matrix.diagonal (fun i => S H - d i)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hdi_le i)
      have hpsd := hd_psd.conjTranspose_mul_mul_same U.1ᵀ
      have hUT : U.1ᵀᴴ = U.1 := by change U.1ᵀᵀ = U.1; exact Matrix.transpose_transpose U.1
      rw [hUT] at hpsd
      exact hpsd
  have hPhi_bound : ∀ {H : Matrix n n ℝ} (hH : H.PosDef), H.det = 1 →
      |famPhi F H| ≤ CΦ * Real.log (S H) := by
    intro H hH hdet
    obtain ⟨h2N, hlo, hhi⟩ := hS_bounds hH hdet
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hne
    have hS_ge1 : 1 ≤ S H := by linarith
    unfold famPhi
    calc |∑ i : Fin r, (F i).phi H|
        ≤ ∑ i : Fin r, |(F i).phi H| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin r, ((N : ℝ) * ∑ k : Fin (N - 1),
            ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩)) * Real.log (S H) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold RFil.phi
          rw [dif_pos hne, hdet, Real.log_one, mul_zero, zero_add]
          calc |∑ k : Fin (N - 1), ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) *
                  logGramDet H ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))|
              ≤ ∑ k : Fin (N - 1), |((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) *
                  logGramDet H ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin (N - 1), ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) *
                  ((N : ℝ) * Real.log (S H)) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hdiff_nn : 0 ≤ (F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩ :=
                  sub_nonneg.mpr ((F i).mono (Fin.le_def.mpr (Nat.le_succ k.1)))
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
                have hlg := abs_logGramDet_le hH ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)) hS_ge1 hlo hhi
                have hdim_le : (Module.finrank ℝ ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)) : ℝ) ≤ N := by
                  have h1 := Submodule.finrank_le ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))
                  rw [Module.finrank_pi] at h1
                  exact_mod_cast h1
                exact hlg.trans (mul_le_mul_of_nonneg_right hdim_le (Real.log_nonneg hS_ge1))
            _ = ((N : ℝ) * ∑ k : Fin (N - 1), ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩)) *
                  Real.log (S H) := by
                rw [← Finset.sum_mul]; ring
      _ = CΦ * Real.log (S H) := by rw [← Finset.sum_mul]
  -- Step 2: Uniform compactness lower bound on unit sphere S0 = {Y | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1}
  let η : ℝ := δ / (4 * Real.sqrt (N : ℝ))
  have hη_pos : 0 < η := div_pos hδ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hN_pos))
  -- For any fixed Y ∈ S0, lim_{s→∞} famPhi F (symExp hY s) / s ≥ 0 by semistability!
  have hrecess_nn : ∀ (Y : Matrix n n ℝ) (hY : Y.IsHermitian), Y.trace = 0 →
      ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun t => famPhi F (symExp hY t) / t) Filter.atTop (nhds L) := by
    intro Y hY htr
    let σ := eigSort hY
    let ev := fun a : Fin N => hY.eigenvalues (σ a)
    let E : Fin N → Submodule ℝ (n → ℝ) := fun a => lowerEigenspace hY (ev a)
    have h1_pd : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
    have hsqrt1 : posDefSqrt h1_pd = 1 := posDefSqrt_one_kn
    have hinv1 : posDefInvSqrt h1_pd = 1 := by
      have := posDefSqrt_mul_invSqrt h1_pd
      rwa [hsqrt1, Matrix.one_mul] at this
    have hlim : Filter.Tendsto (fun t => famPhi F (symExp hY t) / t) Filter.atTop
        (nhds (ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * famDeg F ⊤ -
          ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩))) := by
      have hfun : (fun t => famPhi F (symExp hY t) / t) =
          fun t => ∑ i : Fin r, (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd) / t := by
        funext t; unfold famPhi; rw [Finset.sum_div, hsqrt1]; simp
      rw [hfun]
      have hsum := tendsto_finset_sum_kn Finset.univ
        (fun i : Fin r => fun t => (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd) / t)
        (fun i : Fin r => if hne : 0 < Fintype.card n then
          ev ⟨Fintype.card n - 1, Nat.sub_lt hne zero_lt_one⟩ * (F i).deg ⊤ -
            ∑ a : Fin (Fintype.card n - 1),
              (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
                (F i).deg ((lowerEigenspace hY (ev ⟨a.1, by omega⟩)).map (posDefInvSqrt h1_pd).mulVecLin)
          else 0)
        (fun i _ => (F i).tendsto_phi_div h1_pd hY)
      have heq_lim :
          (∑ i : Fin r, if hne : 0 < Fintype.card n then
            ev ⟨Fintype.card n - 1, Nat.sub_lt hne zero_lt_one⟩ * (F i).deg ⊤ -
              ∑ a : Fin (Fintype.card n - 1),
                (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
                  (F i).deg ((lowerEigenspace hY (ev ⟨a.1, by omega⟩)).map (posDefInvSqrt h1_pd).mulVecLin)
            else 0) =
          ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * famDeg F ⊤ -
            ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩) := by
        simp only [dif_pos hne, hinv1, Matrix.mulVecLin_one, Submodule.map_id,
          Finset.sum_sub_distrib, famDeg, Finset.mul_sum]
        refine congrArg₂ (· - ·) rfl ?_
        rw [Finset.sum_comm]
      rwa [heq_lim] at hsum
    have htr_ev : ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ) -
        ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
          (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ) = 0 := by
      have ht_top := tendsto_logGramDet_div h1_pd hY ⊤
      dsimp only at ht_top
      rw [dif_pos hne] at ht_top
      have ht_zero : Filter.Tendsto
          (fun t => logGramDet (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd) ⊤ / t)
          Filter.atTop (nhds 0) := by
        have h0 : ∀ t : ℝ, logGramDet (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd) ⊤ / t = 0 := fun t => by
          rw [hsqrt1, Matrix.one_mul, Matrix.mul_one, logGramDet_top (symExp_posDef hY t),
              symExp_det, htr, mul_zero, Real.exp_zero, Real.log_one, zero_div]
        simp_rw [h0]; exact tendsto_const_nhds
      have heq := tendsto_nhds_unique ht_top ht_zero
      have htop_inf : ∀ X : Submodule ℝ (n → ℝ),
          Module.finrank ℝ ((⊤ ⊓ X : Submodule ℝ (n → ℝ))) = Module.finrank ℝ X := fun X => by
        rw [top_inf_eq]
      rw [hsqrt1, Matrix.mulVecLin_one, Submodule.map_id, finrank_top, Module.finrank_pi] at heq
      simp only [htop_inf] at heq
      exact heq
    refine ⟨_, ?_, hlim⟩
    have hlim_eq : ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * famDeg F ⊤ -
        ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩) =
        ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
          (μ * (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ) - famDeg F (E ⟨a.1, by omega⟩)) := by
      rw [hss.1]
      have hmul : μ * (ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ)) =
          μ * ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
            (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ) := by
        have : ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ) =
            ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ) := by linarith [htr_ev]
        rw [this]
      calc ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (μ * (N : ℝ)) -
            ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩)
          = μ * (ev ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ * (N : ℝ)) -
            ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩) := by ring
        _ = μ * (∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ)) -
            ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * famDeg F (E ⟨a.1, by omega⟩) := by
            rw [hmul]
        _ = ∑ a : Fin (N - 1), (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
              (μ * (Module.finrank ℝ (E ⟨a.1, by omega⟩) : ℝ) - famDeg F (E ⟨a.1, by omega⟩)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
    rw [hlim_eq]
    refine Finset.sum_nonneg fun a _ => mul_nonneg
      (sub_nonneg.mpr (monotone_eigSort hY (Fin.le_def.mpr (Nat.le_succ a.1))))
      (sub_nonneg.mpr (hss.2 _))
  -- Compactness of S0 = {Y | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1} -> uniform R0 > 0
  let S0 : Set {Y : Matrix n n ℝ // Y.IsHermitian} :=
    {p | p.1.trace = 0 ∧ frobNorm p.1 = 1}
  have hS0_compact : IsCompact S0 := by
    -- Image in Matrix n n ℝ is closed and bounded
    have hclosed : IsClosed {Y : Matrix n n ℝ | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1} := by
      have hc1 : IsClosed {Y : Matrix n n ℝ | Y.IsHermitian} := by
        have hfun : {Y : Matrix n n ℝ | Y.IsHermitian} = {Y : Matrix n n ℝ | Yᵀ = Y} := rfl
        rw [hfun]
        exact isClosed_eq continuous_id.matrix_transpose continuous_id
      have hc2 : IsClosed {Y : Matrix n n ℝ | Y.trace = 0} :=
        isClosed_eq (continuous_finset_sum_kn Finset.univ (fun i (Y : Matrix n n ℝ) => Y i i)
          fun i _ => (continuous_apply i).comp (continuous_apply i)) continuous_const
      have hc3 : IsClosed {Y : Matrix n n ℝ | frobNorm Y = 1} := by
        have hcont : Continuous (fun Y : Matrix n n ℝ => frobNorm Y) :=
          Real.continuous_sqrt.comp (continuous_finset_sum_kn Finset.univ _ fun i _ =>
            continuous_finset_sum_kn Finset.univ _ fun j _ => ((continuous_apply j).comp (continuous_apply i)).pow 2)
        exact isClosed_eq hcont continuous_const
      exact hc1.inter (hc2.inter hc3)
    have hbdd : Bornology.IsBounded {Y : Matrix n n ℝ | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1} := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix n n ℝ)]
      refine ⟨1, fun Y ⟨_, _, hfn⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
      intro i j
      simpa [Real.norm_eq_abs, hfn] using abs_entry_le_frobNorm Y i j
    have hcomp_mat : IsCompact {Y : Matrix n n ℝ | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1} :=
      Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    have hpre : S0 = Subtype.val ⁻¹' {Y : Matrix n n ℝ | Y.IsHermitian ∧ Y.trace = 0 ∧ frobNorm Y = 1} := by
      ext ⟨Y, hY⟩; exact ⟨fun h => ⟨hY, h⟩, fun h => h.2⟩
    rw [hpre]
    exact (Topology.IsClosedEmbedding.subtypeVal (isClosed_eq continuous_id.matrix_transpose continuous_id)).isCompact_preimage hcomp_mat
  -- Continuity of Y ↦ famPhi F (symExp Y.2 t) on {Y // Y.IsHermitian}
  have hphi_cont_Y : ∀ t : ℝ, Continuous (fun p : {Y : Matrix n n ℝ // Y.IsHermitian} => famPhi F (symExp p.2 t)) := by
    intro t
    have hce := symExp_continuous_in_mat (n := n) t
    unfold famPhi
    refine continuous_finset_sum_kn Finset.univ _ fun i _ => ?_
    have hfun : (fun p : {Y : Matrix n n ℝ // Y.IsHermitian} => (F i).phi (symExp p.2 t)) =
        fun p => (F i).wt ⟨0, hne⟩ * Real.log (symExp p.2 t).det +
          ∑ k : Fin (Fintype.card n - 1),
            ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) *
              logGramDet (symExp p.2 t) ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)) := by
      funext p; unfold RFil.phi; rw [dif_pos hne]
    rw [hfun]
    have hdet_cont : Continuous (fun p : {Y : Matrix n n ℝ // Y.IsHermitian} => Real.log (symExp p.2 t).det) :=
      Continuous.log hce.matrix_det fun p => (symExp_posDef p.2 t).det_pos.ne'
    refine (continuous_const.mul hdet_cont).add (continuous_finset_sum_kn Finset.univ _ fun k _ =>
      continuous_const.mul ?_)
    change Continuous (fun p : {Y : Matrix n n ℝ // Y.IsHermitian} =>
      Real.log (((orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)))ᵀ * symExp p.2 t *
        orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))).det))
    refine Continuous.log ((continuous_const.matrix_mul hce).matrix_mul continuous_const).matrix_det fun p => ?_
    have hpd : ((orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)))ᵀ * symExp p.2 t *
        orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))).PosDef :=
      (symExp_posDef p.2 t).conjTranspose_mul_mul_same (orthMat_injective _)
    exact hpd.det_pos.ne'
  -- For each p ∈ S0, find R_p > 0 with famPhi F (symExp p.2 R_p) / R_p > -η
  have hex_Rp : ∀ p ∈ S0, ∃ R > 0, -η < famPhi F (symExp p.2 R) / R := by
    intro p hp
    obtain ⟨L, hL_nn, hL_lim⟩ := hrecess_nn p.1 p.2 hp.1
    have hev := (hL_lim.eventually (lt_mem_nhds (by linarith : -η < L))).and (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨R, hR1, hR2⟩ := hev.exists
    exact ⟨R, hR2, hR1⟩
  -- Extract finite subcover of S0!
  let openU : ℝ → Set {Y : Matrix n n ℝ // Y.IsHermitian} :=
    fun R => {p | -η < famPhi F (symExp p.2 R) / R}
  have hopenU : ∀ R : ℝ, IsOpen (openU R) := fun R =>
    isOpen_lt continuous_const ((hphi_cont_Y R).div_const R)
  have hcov : S0 ⊆ ⋃ R ∈ Set.Ioi (0 : ℝ), openU R := by
    intro p hp
    obtain ⟨R, hR_pos, hR_lt⟩ := hex_Rp p hp
    exact Set.mem_biUnion hR_pos hR_lt
  obtain ⟨sR_set, hsR_sub, hsR_fin, hsR_cov_set⟩ := hS0_compact.elim_finite_subcover_image (fun R _ => hopenU R) hcov
  let sR : Finset ℝ := hsR_fin.toFinset
  have hsR_pos : ∀ R ∈ sR, 0 < R := fun R hR => hsR_sub (hsR_fin.mem_toFinset.mp hR)
  have hsR_cov : S0 ⊆ ⋃ R ∈ sR, openU R := fun p hp => by
    have hmem := hsR_cov_set hp
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨R, hR, hpR⟩ := hmem
    exact ⟨R, hsR_fin.mem_toFinset.mpr hR, hpR⟩
  let Rmax : ℝ := sR.fold max 1 id
  have hRmax_ge1 : 1 ≤ Rmax := by
    have : ∀ (s : Finset ℝ), 1 ≤ s.fold max 1 id := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    exact this sR
  have hRmax_ge : ∀ R ∈ sR, R ≤ Rmax := by
    intro R hR
    have : ∀ (s : Finset ℝ), R ∈ s → R ≤ s.fold max 1 id := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => intro h; exact (Finset.notMem_empty R h).elim
      | insert a s ha ih =>
        intro hmem
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih hs)
    exact this sR hR
  -- Monotonicity of slope of convex function with f(0) = 0:
  have hconv_unif : ∀ (Y : Matrix n n ℝ) (hY : Y.IsHermitian), Y.trace = 0 → frobNorm Y = 1 →
      ∀ s ≥ Rmax, -η * s ≤ famPhi F (symExp hY s) := by
    intro Y hY htr hfn s hs
    have hp_mem : (⟨Y, hY⟩ : {Y : Matrix n n ℝ // Y.IsHermitian}) ∈ ⋃ R ∈ sR, openU R :=
      hsR_cov ⟨htr, hfn⟩
    simp only [Set.mem_iUnion] at hp_mem
    obtain ⟨R, hR_mem, hR_lt⟩ := hp_mem
    have hR_pos : 0 < R := hsR_pos R hR_mem
    have hR_le_s : R ≤ s := (hRmax_ge R hR_mem).trans hs
    have hs_pos : 0 < s := lt_of_lt_of_le hR_pos hR_le_s
    -- By convexity of g(t) = famPhi F (symExp hY t) with g(0) = 0:
    -- g(R) = g((R/s)*s + (1 - R/s)*0) ≤ (R/s)*g(s) + (1 - R/s)*0 = (R/s)*g(s)
    have h1_pd : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
    have hsqrt1 : posDefSqrt h1_pd = 1 := posDefSqrt_one_kn
    have hg_conv : ConvexOn ℝ Set.univ (fun t => famPhi F (symExp hY t)) := by
      have hfun : (fun t => famPhi F (symExp hY t)) =
          fun t => ∑ i : Fin r, (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd) := by
        funext t; unfold famPhi; rw [hsqrt1]; simp
      rw [hfun]
      have hsum : ∀ (u : Finset (Fin r)),
          ConvexOn ℝ Set.univ (fun t => ∑ i ∈ u, (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd)) := by
        intro u; classical
        induction u using Finset.induction_on with
        | empty => simpa using convexOn_const (0 : ℝ) convex_univ
        | insert a u ha ih =>
          have hf : (fun t => ∑ i ∈ insert a u, (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd)) =
              (fun t => (F a).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd)) +
              (fun t => ∑ i ∈ u, (F i).phi (posDefSqrt h1_pd * symExp hY t * posDefSqrt h1_pd)) := by
            funext t; exact Finset.sum_insert ha
          rw [hf]
          exact ((F a).convexOn_phi_symExp h1_pd hY).add ih
      exact hsum Finset.univ
    have hg0 : famPhi F (symExp hY 0) = 0 := by
      rw [symExp_zero]; unfold famPhi; simp [RFil.phi_one]
    have hsec := hg_conv.2 (Set.mem_univ s) (Set.mem_univ (0 : ℝ))
      (div_nonneg hR_pos.le hs_pos.le)
      (sub_nonneg.mpr ((div_le_one hs_pos).mpr hR_le_s)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hg0] at hsec
    have hRs : R / s * s = R := div_mul_cancel₀ R hs_pos.ne'
    rw [hRs] at hsec
    have hdiv_le : famPhi F (symExp hY R) / R ≤ famPhi F (symExp hY s) / s := by
      rw [div_le_div_iff₀ hR_pos hs_pos]
      have := mul_le_mul_of_nonneg_left hsec hs_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne'] at this
      linarith
    have hlt : -η < famPhi F (symExp hY s) / s := lt_of_lt_of_le hR_lt hdiv_le
    have := mul_lt_mul_of_pos_right hlt hs_pos
    rw [div_mul_cancel₀ _ hs_pos.ne'] at this
    exact this.le
  -- Step 3: Pick ε > 0 small enough and minimize f_ε(H) := famPhi F H + (ε/2) * (log S(H))^2 on PD_1!
  let L2N : ℝ := Real.log (2 * (N : ℝ))
  have h2N_ge2 : (2 : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hne
    linarith
  have hL2N_pos : 0 < L2N := Real.log_pos (by linarith)
  let ε : ℝ := min (δ / (4 * (L2N + Rmax + 1))) 1
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by linarith [hL2N_pos, hRmax_ge1])) zero_lt_one
  have hε_bound : ε * (L2N + Rmax) < δ / 2 := by
    have hle1 : ε ≤ δ / (4 * (L2N + Rmax + 1)) := min_le_left _ _
    have hdenom : 0 < L2N + Rmax + 1 := by linarith [hL2N_pos, hRmax_ge1]
    have hlt1 : (L2N + Rmax) < L2N + Rmax + 1 := by linarith
    calc ε * (L2N + Rmax)
        ≤ (δ / (4 * (L2N + Rmax + 1))) * (L2N + Rmax) :=
          mul_le_mul_of_nonneg_right hle1 (by linarith [hL2N_pos, hRmax_ge1])
      _ < (δ / (4 * (L2N + Rmax + 1))) * (L2N + Rmax + 1) :=
          mul_lt_mul_of_pos_left hlt1 (div_pos hδ (by positivity))
      _ = δ / 4 := by field_simp [hdenom.ne']
      _ < δ / 2 := by linarith
  -- Regularized functional fε(H) = famPhi F H + (ε/2) * (Real.log (S H))^2
  let fε : Matrix n n ℝ → ℝ := fun H => famPhi F H + (ε / 2) * (Real.log (S H)) ^ 2
  -- Coercivity radius Rε
  let Rε : ℝ := Real.exp (2 * CΦ / ε + L2N + 1)
  have hRε_ge : 2 * (N : ℝ) ≤ Rε := by
    have h1 : L2N ≤ 2 * CΦ / ε + L2N + 1 := by
      have : 0 ≤ 2 * CΦ / ε := div_nonneg (by linarith) hε_pos.le
      linarith
    calc 2 * (N : ℝ) = Real.exp L2N := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (2 * CΦ / ε + L2N + 1) := Real.exp_le_exp.mpr h1
  let K : Set (Matrix n n ℝ) := {H | H.PosDef ∧ H.det = 1 ∧ S H ≤ Rε}
  have h1_mem_K : (1 : Matrix n n ℝ) ∈ K := by
    refine ⟨Matrix.PosDef.one, Matrix.det_one, ?_⟩
    have hS1 : S 1 = 2 * (N : ℝ) := by
      dsimp [S]
      rw [Matrix.adjugate_one, Matrix.trace_add, Matrix.trace_one]
      ring
    rwa [hS1]
  have hS_cont : Continuous S := by
    have hS_fun : S = fun M : Matrix n n ℝ => ∑ i : n, (M i i + M.adjugate i i) := by
      funext M; simp only [S, Matrix.trace, Matrix.diag_apply, Matrix.add_apply]
    rw [hS_fun]
    have hent : ∀ r c : n, Continuous (fun M : Matrix n n ℝ => M r c) :=
      fun r c => (continuous_apply c).comp (continuous_apply r)
    refine continuous_finset_sum_kn Finset.univ _ fun i _ => (hent i i).add ?_
    have hadj : (fun M : Matrix n n ℝ => M.adjugate i i) =
        fun M => (M.updateRow i (Pi.single i (1 : ℝ))).det :=
      funext fun M => Matrix.adjugate_apply M i i
    rw [hadj]
    refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases hr : r = i
    · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
    · simp [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)
  have hK_compact : IsCompact K := by
    have hRε_pos : 0 < Rε := Real.exp_pos _
    have hclosed : IsClosed K := by
      have hK_eq : K = {H : Matrix n n ℝ | Hᵀ = H} ∩ {H : Matrix n n ℝ | H.det = 1} ∩
          {H : Matrix n n ℝ | S H ≤ Rε} ∩
          ⋂ (v : n → ℝ), {H : Matrix n n ℝ | Rε⁻¹ * dotProduct v v ≤ dotProduct v (H.mulVec v)} := by
        ext H
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, K]
        constructor
        · rintro ⟨hH_pd, hH_det, hH_S⟩
          refine ⟨⟨⟨hH_pd.isHermitian, hH_det⟩, hH_S⟩, fun v => ?_⟩
          obtain ⟨hS2, hlo, _⟩ := hS_bounds hH_pd hH_det
          have hS_pos : 0 < S H := by linarith [hS2, hN_pos]
          have hinv_le : Rε⁻¹ ≤ (S H)⁻¹ := inv_anti₀ hS_pos hH_S
          have hnn := hlo.dotProduct_mulVec_nonneg v
          simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul] at hnn
          have hvv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
          have := mul_le_mul_of_nonneg_right hinv_le hvv_nn
          linarith
        · rintro ⟨⟨⟨hH_sym, hH_det⟩, hH_S⟩, hquad⟩
          refine ⟨posDef_of_lower_bound hH_sym fun v hv => ?_, hH_det, hH_S⟩
          obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
          have h1 : 0 < v i * v i := mul_self_pos.mpr hi
          have hvv_pos : 0 < dotProduct v v :=
            lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => v j * v j)
              (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
          exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hRε_pos) hvv_pos) (hquad v)
      rw [hK_eq]
      have hc1 : IsClosed {H : Matrix n n ℝ | Hᵀ = H} :=
        isClosed_eq continuous_id.matrix_transpose continuous_id
      have hc2 : IsClosed {H : Matrix n n ℝ | H.det = 1} :=
        isClosed_eq continuous_id.matrix_det continuous_const
      have hc3 : IsClosed {H : Matrix n n ℝ | S H ≤ Rε} :=
        isClosed_le hS_cont continuous_const
      have hc4 : IsClosed (⋂ (v : n → ℝ), {H : Matrix n n ℝ | Rε⁻¹ * dotProduct v v ≤ dotProduct v (H.mulVec v)}) := by
        refine isClosed_iInter fun v => isClosed_le continuous_const ?_
        have hq : (fun M : Matrix n n ℝ => dotProduct v (M.mulVec v)) =
            fun M => ∑ i : n, v i * ∑ j : n, M i j * v j := by
          funext M; simp only [dotProduct, Matrix.mulVec]
        rw [hq]
        have hent : ∀ r c : n, Continuous (fun M : Matrix n n ℝ => M r c) :=
          fun r c => (continuous_apply c).comp (continuous_apply r)
        exact continuous_finset_sum_kn Finset.univ _ fun i _ =>
          continuous_const.mul (continuous_finset_sum_kn Finset.univ _ fun j _ =>
            (hent i j).mul continuous_const)
      exact ((hc1.inter hc2).inter hc3).inter hc4
    have hbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix n n ℝ)]
      refine ⟨Real.sqrt (N : ℝ) * Rε, fun H hH => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hB_nn : 0 ≤ Real.sqrt (N : ℝ) * Rε := mul_nonneg (Real.sqrt_nonneg _) hRε_pos.le
      have hfrob_le : frobNorm H ≤ Real.sqrt (N : ℝ) * Rε := by
        let U := hH.1.isHermitian.eigenvectorUnitary
        let d := hH.1.isHermitian.eigenvalues
        have hH_spec : H = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hH.1.isHermitian
        have hfd : frobSq H = ∑ i : n, (d i) ^ 2 := by
          rw [hH_spec, frobSq_conj_unitary, frobSq_diagonal]
        apply le_of_sq_le_sq _ hB_nn
        rw [frobNorm_sq, hfd, mul_pow, Real.sq_sqrt hN_pos.le]
        have hdi_le : ∀ i : n, d i ≤ Rε := fun i => by
          have hS_eq : S H = ∑ j : n, (d j + (d j)⁻¹) := by
            dsimp [S]
            rw [← hH_inv_eq_adj H hH.2.1]
            have hHinv : H⁻¹ = U.1 * Matrix.diagonal (fun j => (d j)⁻¹) * U.1ᵀ := posDef_inv_conj_diag hH.1
            rw [hHinv, hH_spec, ← Matrix.add_mul, ← Matrix.mul_add,
                diagonal_add_kn, Matrix.trace_mul_cycle, unitary_transpose_mul, Matrix.one_mul,
                Matrix.trace_diagonal]
          have h1 : d i ≤ d i + (d i)⁻¹ := le_add_of_nonneg_right (inv_pos.mpr (hH.1.eigenvalues_pos i)).le
          have h2 : d i + (d i)⁻¹ ≤ S H := by
            rw [hS_eq]
            exact Finset.single_le_sum (f := fun j => d j + (d j)⁻¹)
              (fun j _ => add_nonneg (hH.1.eigenvalues_pos j).le (inv_pos.mpr (hH.1.eigenvalues_pos j)).le)
              (Finset.mem_univ i)
          exact (h1.trans h2).trans hH.2.2
        calc ∑ i : n, (d i) ^ 2
            ≤ ∑ _i : n, Rε ^ 2 := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (hH.1.eigenvalues_pos i).le (hdi_le i) 2
          _ = (N : ℝ) * Rε ^ 2 := by simp [N]
      rw [Matrix.norm_le_iff hB_nn]
      intro i j
      exact (abs_entry_le_frobNorm H i j).trans hfrob_le
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  -- Continuity of fε on K
  have hfε_cont : ContinuousOn fε K := by
    have hphi_cont : ContinuousOn (famPhi F) K := by
      unfold famPhi
      refine continuousOn_finset_sum_kn Finset.univ K _ fun i _ => ?_
      have hfun : (fun H : Matrix n n ℝ => (F i).phi H) =
          fun H => (F i).wt ⟨0, hne⟩ * Real.log H.det +
            ∑ k : Fin (Fintype.card n - 1),
              ((F i).wt ⟨k.1 + 1, by omega⟩ - (F i).wt ⟨k.1, by omega⟩) *
                logGramDet H ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)) := by
        funext H; unfold RFil.phi; rw [dif_pos hne]
      show ContinuousOn (fun H : Matrix n n ℝ => (F i).phi H) K
      rw [hfun]
      have hdet : ContinuousOn (fun H : Matrix n n ℝ => Real.log H.det) K :=
        ContinuousOn.log continuous_id.matrix_det.continuousOn fun H hH => hH.1.det_pos.ne'
      refine (continuousOn_const.mul hdet).add (continuousOn_finset_sum_kn Finset.univ K _ fun k _ =>
        continuousOn_const.mul ?_)
      change ContinuousOn (fun H : Matrix n n ℝ =>
        Real.log (((orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)))ᵀ * H *
          orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))).det)) K
      refine ContinuousOn.log
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det.continuousOn
        fun H hH => ?_
      have hpd : ((orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩)))ᵀ * H *
          orthMat ((F i).sub ((F i).wt ⟨k.1 + 1, by omega⟩))).PosDef :=
        hH.1.conjTranspose_mul_mul_same (orthMat_injective _)
      exact hpd.det_pos.ne'
    have hpen_cont : ContinuousOn (fun H => (ε / 2) * (Real.log (S H)) ^ 2) K := by
      refine continuousOn_const.mul ((ContinuousOn.log hS_cont.continuousOn fun H hH => ?_).pow 2)
      linarith [(hS_bounds hH.1 hH.2.1).1, hN_pos]
    exact hphi_cont.add hpen_cont
  -- Obtain minimizer Hε ∈ K of fε
  obtain ⟨Hε, hHε_K, hHε_minK⟩ := hK_compact.exists_isMinOn ⟨1, h1_mem_K⟩ hfε_cont
  have hHε_pd : Hε.PosDef := hHε_K.1
  have hHε_det : Hε.det = 1 := hHε_K.2.1
  -- Show Hε is a GLOBAL minimizer on all of PD_1!
  have hHε_global : ∀ {H : Matrix n n ℝ}, H.PosDef → H.det = 1 → fε Hε ≤ fε H := by
    intro H hH hdet
    by_cases hS_le : S H ≤ Rε
    · exact hHε_minK ⟨hH, hdet, hS_le⟩
    · push Not at hS_le
      have hL_gt : 2 * CΦ / ε + L2N + 1 < Real.log (S H) := by
        have h1 := Real.log_lt_log (Real.exp_pos _) hS_le
        rwa [Real.log_exp] at h1
      have hL_pos : 0 < Real.log (S H) := by
        have : 0 ≤ 2 * CΦ / ε := div_nonneg (by linarith) hε_pos.le
        linarith
      have hPhi_ge : -(CΦ * Real.log (S H)) ≤ famPhi F H := (abs_le.mp (hPhi_bound hH hdet)).1
      have hf1 : fε 1 = (ε / 2) * L2N ^ 2 := by
        have hS1 : S 1 = 2 * (N : ℝ) := by
          dsimp [S]; rw [Matrix.adjugate_one, Matrix.trace_add, Matrix.trace_one]; ring
        have hPhi1 : famPhi F 1 = 0 := by unfold famPhi; simp [RFil.phi_one]
        simp [fε, hPhi1, hS1, L2N]
      have hge1 : fε 1 ≤ fε H := by
        rw [hf1]
        have hfac : (ε / 2) * (Real.log (S H)) - CΦ > (ε / 2) * L2N := by
          have : (ε / 2) * (2 * CΦ / ε + L2N + 1) - CΦ = (ε / 2) * L2N + ε / 2 := by
            field_simp [hε_pos.ne']; ring
          nlinarith
        have hgt_L2N : L2N < Real.log (S H) := by
          have : 0 ≤ 2 * CΦ / ε := div_nonneg (by linarith) hε_pos.le
          linarith
        have hcalc : (ε / 2) * L2N ^ 2 < Real.log (S H) * ((ε / 2) * Real.log (S H) - CΦ) := by
          nlinarith
        dsimp [fε]; linarith
      exact (hHε_minK h1_mem_K).trans hge1
  -- Step 4: First-order optimality at Y := famGrad F hHε_pd - μ • 1!
  let G0 : Matrix n n ℝ := famGrad F hHε_pd - μ • (1 : Matrix n n ℝ)
  have hG0_herm : G0.IsHermitian := by
    have hsum : ∀ (u : Finset (Fin r)), (∑ i ∈ u, (F i).grad hHε_pd).IsHermitian := by
      intro u; classical
      induction u using Finset.induction_on with
      | empty => simp [Matrix.isHermitian_zero]
      | insert a u ha ih => rw [Finset.sum_insert ha]; exact ((F a).grad_isHermitian hHε_pd).add ih
    exact (hsum Finset.univ).sub (isHermitian_smul_real_kn Matrix.isHermitian_one μ)
  have hG0_tr : G0.trace = 0 := by
    dsimp [G0, famGrad]
    rw [Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp_rw [RFil.grad_trace]
    have : (∑ i : Fin r, (F i).deg ⊤) = famDeg F ⊤ := rfl
    rw [this, hss.1, sub_self]
  -- Derivative of t ↦ fε (Hε^{1/2} symExp hG0_herm t Hε^{1/2}) at t = 0 is 0!
  let γ : ℝ → Matrix n n ℝ := fun t => posDefSqrt hHε_pd * symExp hG0_herm t * posDefSqrt hHε_pd
  have hγ_pd : ∀ t, (γ t).PosDef := fun t => by
    have hinj : Function.Injective (posDefSqrt hHε_pd).mulVec := by
      intro x y hxy; have := congrArg (posDefInvSqrt hHε_pd).mulVec hxy
      simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
    have hsh : (posDefSqrt hHε_pd)ᴴ = posDefSqrt hHε_pd := posDefSqrt_isHermitian hHε_pd
    have hpd := (symExp_posDef hG0_herm t).conjTranspose_mul_mul_same hinj
    rw [hsh] at hpd
    exact hpd
  have hγ_det : ∀ t, (γ t).det = 1 := fun t => by
    dsimp [γ]
    rw [Matrix.det_mul, Matrix.det_mul, symExp_det, hG0_tr, mul_zero, Real.exp_zero, mul_one,
        ← Matrix.det_mul, posDefSqrt_mul_self, hHε_det]
  have hγ0 : γ 0 = Hε := by
    dsimp [γ]; rw [symExp_zero, Matrix.mul_one, posDefSqrt_mul_self]
  have hmin0 : IsLocalMin (fun t => fε (γ t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [hγ0]
    exact hHε_global (hγ_pd t) (hγ_det t)
  -- Compute derivative of t ↦ famPhi F (γ t) at 0: (G0 * famGrad F hHε_pd).trace
  have hd_phi : HasDerivAt (fun t => famPhi F (γ t)) (G0 * famGrad F hHε_pd).trace 0 := by
    unfold famPhi
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin r => fun _ =>
      (F i).hasDerivAt_phi_symExp hHε_pd hG0_herm
    convert hsum using 1
    dsimp [famGrad]
    rw [Matrix.mul_sum, Matrix.trace_sum]
  -- Compute derivative of t ↦ S (γ t) at 0: (G0 * (Hε - Hε⁻¹)).trace
  have hd_S : HasDerivAt (fun t => S (γ t)) (G0 * (Hε - Hε⁻¹)).trace 0 := by
    have hγ_inv : ∀ t, (γ t)⁻¹ = posDefInvSqrt hHε_pd * symExp hG0_herm (-t) * posDefInvSqrt hHε_pd := fun t => by
      refine Matrix.inv_eq_right_inv ?_
      dsimp [γ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (posDefSqrt hHε_pd) (posDefInvSqrt hHε_pd), posDefSqrt_mul_invSqrt, Matrix.one_mul]
      rw [← Matrix.mul_assoc (symExp hG0_herm t) (symExp hG0_herm (-t)), ← symExp_add, add_neg_cancel,
          symExp_zero, Matrix.one_mul, posDefSqrt_mul_invSqrt]
    have hS_eq : ∀ t, S (γ t) = (symExp hG0_herm t * Hε).trace + (symExp hG0_herm (-t) * Hε⁻¹).trace := fun t => by
      dsimp [S]
      rw [← hH_inv_eq_adj (γ t) (hγ_det t), Matrix.trace_add, hγ_inv t]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp [γ]; rw [Matrix.trace_mul_cycle, posDefSqrt_mul_self, Matrix.trace_mul_comm]
      · rw [Matrix.trace_mul_cycle, posDefInvSqrt_mul_self, Matrix.trace_mul_comm]
    simp_rw [hS_eq]
    have hd1 : HasDerivAt (fun t => (symExp hG0_herm t * Hε).trace) (G0 * Hε).trace 0 := by
      have hexp : ∀ t, (symExp hG0_herm t * Hε).trace = ∑ i : n, ∑ j : n, Hε j i * symExp hG0_herm t i j := fun t => by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [hexp]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (hasDerivAt_symExp_entry hG0_herm i j 0).const_mul (Hε j i)
      convert hsum using 1
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [symExp_zero, mul_comm]
    have hd2 : HasDerivAt (fun t => (symExp hG0_herm (-t) * Hε⁻¹).trace) (-(G0 * Hε⁻¹).trace) 0 := by
      have hexp : ∀ t, (symExp hG0_herm (-t) * Hε⁻¹).trace =
          ∑ i : n, ∑ j : n, Hε⁻¹ j i * symExp hG0_herm (-t) i j := fun t => by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp_rw [hexp]
      have hbase : ∀ i j : n, HasDerivAt (fun t : ℝ => symExp hG0_herm (-t) i j) (-(G0 i j)) 0 := fun i j => by
        have hcomp := (hasDerivAt_symExp_entry hG0_herm i j (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        refine hcomp.congr_deriv ?_
        simp only [neg_zero, symExp_zero, Matrix.mul_one, mul_neg_one]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hbase i j).const_mul (Hε⁻¹ j i)
      refine hsum.congr_deriv ?_
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    convert hd1.add hd2 using 1
    rw [Matrix.mul_sub, Matrix.trace_sub]; ring
  have hS_Hε_pos : 0 < S Hε := by linarith [(hS_bounds hHε_pd hHε_det).1, hN_pos]
  have hd_pen : HasDerivAt (fun t => (ε / 2) * (Real.log (S (γ t))) ^ 2)
      (ε * Real.log (S Hε) * (S Hε)⁻¹ * (G0 * (Hε - Hε⁻¹)).trace) 0 := by
    have hlog := hd_S.log (by rw [hγ0]; exact hS_Hε_pos.ne')
    have hsq := hlog.pow 2
    have hmul := hsq.const_mul (ε / 2)
    convert hmul using 1
    rw [hγ0]; ring
  have hd_zero : (G0 * famGrad F hHε_pd).trace +
      ε * Real.log (S Hε) * (S Hε)⁻¹ * (G0 * (Hε - Hε⁻¹)).trace = 0 :=
    hmin0.hasDerivAt_eq_zero (hd_phi.add hd_pen)
  -- Since Tr(G0) = 0, Tr(G0 * famGrad F hHε_pd) = Tr(G0 * G0) = frobSq G0!
  have htr_G0_sq : (G0 * famGrad F hHε_pd).trace = frobSq G0 := by
    have h1 : famGrad F hHε_pd = G0 + μ • (1 : Matrix n n ℝ) := by dsimp [G0]; abel
    rw [h1, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, hG0_tr, mul_zero, add_zero, frobSq_eq_trace_mul G0 hG0_herm]
  -- Bound frobNorm (Hε - Hε⁻¹) ≤ S Hε!
  have hHdiff_herm : (Hε - Hε⁻¹).IsHermitian := by
    have hinv_h : Hε⁻¹.IsHermitian := by
      let hU := hHε_pd.isHermitian.eigenvectorUnitary
      have hHinv : Hε⁻¹ = hU.1 * Matrix.diagonal (fun i => (hHε_pd.isHermitian.eigenvalues i)⁻¹) * hU.1ᵀ :=
        posDef_inv_conj_diag hHε_pd
      rw [hHinv]
      change (hU.1 * Matrix.diagonal _ * hU.1ᵀ)ᵀ = _
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    exact hHε_pd.isHermitian.sub hinv_h
  have hHdiff_frob : frobNorm (Hε - Hε⁻¹) ≤ S Hε := by
    let U := hHε_pd.isHermitian.eigenvectorUnitary
    let d := hHε_pd.isHermitian.eigenvalues
    have hHε_spec : Hε = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hHε_pd.isHermitian
    have hHinv : Hε⁻¹ = U.1 * Matrix.diagonal (fun i => (d i)⁻¹) * U.1ᵀ := posDef_inv_conj_diag hHε_pd
    have hS_eq : S Hε = ∑ i : n, (d i + (d i)⁻¹) := by
      dsimp [S]
      rw [← hH_inv_eq_adj Hε hHε_det, hHinv, hHε_spec,
          ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add_kn, Matrix.trace_mul_cycle,
          unitary_transpose_mul, Matrix.one_mul, Matrix.trace_diagonal]
    have hdiff_eq : Hε - Hε⁻¹ = U.1 * Matrix.diagonal (fun i => d i - (d i)⁻¹) * U.1ᵀ := by
      rw [hHinv, hHε_spec, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub_kn]
    apply le_of_sq_le_sq _ hS_Hε_pos.le
    rw [frobNorm_sq, hdiff_eq, frobSq_conj_unitary, frobSq_diagonal, hS_eq]
    have h1 : ∑ i : n, (d i - (d i)⁻¹) ^ 2 ≤ ∑ i : n, (d i + (d i)⁻¹) ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have hpos := hHε_pd.eigenvalues_pos i
        have : (d i + (d i)⁻¹) ^ 2 - (d i - (d i)⁻¹) ^ 2 = 4 * (d i * (d i)⁻¹) := by ring
        have h4 : 0 ≤ 4 * (d i * (d i)⁻¹) := by positivity
        linarith
    have h2 : ∑ i : n, (d i + (d i)⁻¹) ^ 2 ≤ (∑ i : n, (d i + (d i)⁻¹)) ^ 2 := by
      have hnn : ∀ i : n, 0 ≤ d i + (d i)⁻¹ := fun i => by
        exact add_nonneg (hHε_pd.eigenvalues_pos i).le (inv_pos.mpr (hHε_pd.eigenvalues_pos i)).le
      have hgen : ∀ (s : Finset n), ∑ i ∈ s, (d i + (d i)⁻¹) ^ 2 ≤ (∑ i ∈ s, (d i + (d i)⁻¹)) ^ 2 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
          have hcross : 0 ≤ 2 * (d a + (d a)⁻¹) * ∑ i ∈ s, (d i + (d i)⁻¹) :=
            mul_nonneg (mul_nonneg zero_le_two (hnn a)) (Finset.sum_nonneg fun i _ => hnn i)
          linarith
      exact hgen Finset.univ
    exact h1.trans h2
  -- Hence frobNorm G0 ≤ ε * Real.log (S Hε)!
  have hG0_le : frobNorm G0 ≤ ε * Real.log (S Hε) := by
    have hL_nn : 0 ≤ Real.log (S Hε) := Real.log_nonneg (by have hN1 : (1 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hne); linarith [(hS_bounds hHε_pd hHε_det).1, hN1])
    by_cases hG0z : frobNorm G0 = 0
    · rw [hG0z]; exact mul_nonneg hε_pos.le hL_nn
    · have hG0_pos : 0 < frobNorm G0 := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm hG0z)
      have hsq : (frobNorm G0) ^ 2 ≤ ε * Real.log (S Hε) * frobNorm G0 := by
        rw [frobNorm_sq, ← htr_G0_sq]
        have heq : (G0 * famGrad F hHε_pd).trace =
            -(ε * Real.log (S Hε) * (S Hε)⁻¹ * (G0 * (Hε - Hε⁻¹)).trace) := by linarith [hd_zero]
        rw [heq]
        have habs := le_abs_self (-(ε * Real.log (S Hε) * (S Hε)⁻¹ * (G0 * (Hε - Hε⁻¹)).trace))
        rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)] at habs
        have hcs := trace_mul_le_frobNorm G0 (Hε - Hε⁻¹) hG0_herm hHdiff_herm
        calc -(ε * Real.log (S Hε) * (S Hε)⁻¹ * (G0 * (Hε - Hε⁻¹)).trace)
            ≤ ε * Real.log (S Hε) * (S Hε)⁻¹ * |(G0 * (Hε - Hε⁻¹)).trace| := habs
          _ ≤ ε * Real.log (S Hε) * (S Hε)⁻¹ * (frobNorm G0 * frobNorm (Hε - Hε⁻¹)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ ε * Real.log (S Hε) * (S Hε)⁻¹ * (frobNorm G0 * S Hε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHdiff_frob (frobNorm_nonneg _)) (by positivity)
          _ = ε * Real.log (S Hε) * frobNorm G0 := by field_simp [hS_Hε_pos.ne']
      nlinarith
  -- Step 5: Bound ε * Real.log (S Hε) < δ!
  refine ⟨Hε, hHε_pd, lt_of_le_of_lt hG0_le ?_⟩
  let U := hHε_pd.isHermitian.eigenvectorUnitary
  let d := hHε_pd.isHermitian.eigenvalues
  let Xε : Matrix n n ℝ := U.1 * Matrix.diagonal (fun i => Real.log (d i)) * U.1ᵀ
  have hXε_herm : Xε.IsHermitian := by
    change (U.1 * Matrix.diagonal (fun i => Real.log (d i)) * U.1ᵀ)ᵀ =
      U.1 * Matrix.diagonal (fun i => Real.log (d i)) * U.1ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hXε_tr : Xε.trace = 0 := by
    dsimp [Xε]
    rw [Matrix.trace_mul_cycle, unitary_transpose_mul, Matrix.one_mul, Matrix.trace_diagonal]
    have hprod : ∏ i : n, d i = 1 := by
      have := hHε_pd.isHermitian.det_eq_prod_eigenvalues
      simpa [hHε_det] using this.symm
    have hlog := Real.log_prod (s := Finset.univ) (f := d) (fun i _ => (hHε_pd.eigenvalues_pos i).ne')
    rw [hprod, Real.log_one] at hlog
    exact hlog.symm
  have hXε_exp : symExp hXε_herm 1 = Hε := by
    -- Directly show symExp hXε_herm 1 = U * diag(exp(log d_i)) * Uᵀ = Hε via uniqueness of power series or directly!
    -- Even easier: Hε and symExp hXε_herm 1 have the same PosDef? Wait: just prove symExp on U diag(c) Uᵀ!
    -- Let's prove a general lemma: symExp (U diag(c) Uᵀ) t = U diag(exp(t c)) Uᵀ!
    -- Here we can prove it inline via power series / or checking on eigenvectors U_i!
    have heig : ∀ i : n, Xε.mulVec (fun r => U.1 r i) = (Real.log (d i)) • (fun r => U.1 r i) :=
      fun i => conj_diag_mulVec_col U (fun j => Real.log (d j)) i
    have hcol : ∀ (i j : n),
        dotProduct (fun r => hXε_herm.eigenvectorUnitary.1 r j)
          ((symExp hXε_herm 1 - Hε).mulVec (fun r => U.1 r i)) = 0 := by
      intro i j
      let w : n → ℝ := fun r => hXε_herm.eigenvectorUnitary.1 r j
      let v : n → ℝ := fun r => U.1 r i
      have hw_X : Xε.mulVec w = (hXε_herm.eigenvalues j) • w := hermitian_mulVec_eigCol hXε_herm j
      have hw_exp : (symExp hXε_herm 1).mulVec w = (Real.exp (hXε_herm.eigenvalues j)) • w := by
        have h := symExp_mulVec_eigCol hXε_herm 1 j
        rw [one_mul] at h; exact h
      have hv_H : Hε.mulVec v = (d i) • v := hermitian_mulVec_eigCol hHε_pd.isHermitian i
      have hcomm : (hXε_herm.eigenvalues j - Real.log (d i)) * dotProduct w v = 0 := by
        have h1 : dotProduct w (Xε.mulVec v) = Real.log (d i) * dotProduct w v := by
          rw [heig i, dotProduct_smul, smul_eq_mul]
        have h2 : dotProduct w (Xε.mulVec v) = hXε_herm.eigenvalues j * dotProduct w v := by
          rw [dotProduct_hermitian_mulVec hXε_herm w v, hw_X, smul_dotProduct, smul_eq_mul]
        linarith
      rw [Matrix.sub_mulVec, dotProduct_sub]
      have ht1 : dotProduct w ((symExp hXε_herm 1).mulVec v) = Real.exp (hXε_herm.eigenvalues j) * dotProduct w v := by
        rw [dotProduct_hermitian_mulVec (symExp_isHermitian hXε_herm 1) w v, hw_exp, smul_dotProduct, smul_eq_mul]
      have ht2 : dotProduct w (Hε.mulVec v) = d i * dotProduct w v := by
        rw [hv_H, dotProduct_smul, smul_eq_mul]
      rw [ht1, ht2]
      rcases mul_eq_zero.mp hcomm with hev_eq | hdot0
      · have : hXε_herm.eigenvalues j = Real.log (d i) := sub_eq_zero.mp hev_eq
        rw [this, Real.exp_log (hHε_pd.eigenvalues_pos i), sub_self]
      · rw [hdot0, mul_zero, mul_zero, sub_self]
    -- Since U_X and U are both invertible, symExp hXε_herm 1 - Hε = 0!
    have hprod0 : hXε_herm.eigenvectorUnitary.1ᵀ * (symExp hXε_herm 1 - Hε) * U.1 = 0 := by
      ext j i
      have h := hcol i j
      simp only [dotProduct, Matrix.mulVec] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      rw [← h]
      trans ∑ a, ∑ b, hXε_herm.eigenvectorUnitary.1 a j * (symExp hXε_herm 1 - Hε) a b * U.1 b i
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have hsub0 : symExp hXε_herm 1 - Hε = 0 := by
      have := congrArg (fun M => hXε_herm.eigenvectorUnitary.1 * M * U.1ᵀ) hprod0
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at this
      rw [← Matrix.mul_assoc hXε_herm.eigenvectorUnitary.1 hXε_herm.eigenvectorUnitary.1ᵀ,
          unitary_mul_transpose, Matrix.one_mul, unitary_mul_transpose, Matrix.mul_one] at this
      exact this
    exact sub_eq_zero.mp hsub0
  -- Now split on frobNorm Xε ≤ Rmax vs Rmax < frobNorm Xε!
  by_cases hX_le : frobNorm Xε ≤ Rmax
  · -- Each |log (d i)| ≤ Rmax, so d i ≤ exp Rmax and (d i)⁻¹ ≤ exp Rmax, hence S Hε ≤ 2 * N * exp Rmax!
    have hS_le : S Hε ≤ 2 * (N : ℝ) * Real.exp Rmax := by
      have hHε_spec : Hε = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hHε_pd.isHermitian
      have hHinv : Hε⁻¹ = U.1 * Matrix.diagonal (fun i => (d i)⁻¹) * U.1ᵀ := posDef_inv_conj_diag hHε_pd
      have hS_eq : S Hε = ∑ i : n, (d i + (d i)⁻¹) := by
        dsimp [S]
        rw [← hH_inv_eq_adj Hε hHε_det, hHinv, hHε_spec,
            ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add_kn, Matrix.trace_mul_cycle,
            unitary_transpose_mul, Matrix.one_mul, Matrix.trace_diagonal]
      rw [hS_eq]
      have hlog_le : ∀ i : n, |Real.log (d i)| ≤ Rmax := fun i => by
        have hsq : (Real.log (d i)) ^ 2 ≤ Rmax ^ 2 := by
          calc (Real.log (d i)) ^ 2
              ≤ ∑ j : n, (Real.log (d j)) ^ 2 :=
                Finset.single_le_sum (f := fun j => (Real.log (d j)) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            _ = frobSq Xε := by
                show ∑ j : n, (Real.log (d j)) ^ 2 = frobSq (U.1 * Matrix.diagonal (fun j => Real.log (d j)) * U.1ᵀ)
                rw [frobSq_conj_unitary, frobSq_diagonal]
            _ = (frobNorm Xε) ^ 2 := (frobNorm_sq Xε).symm
            _ ≤ Rmax ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hX_le 2
        exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (by linarith [hRmax_ge1])
      calc ∑ i : n, (d i + (d i)⁻¹)
          ≤ ∑ _i : n, (2 * Real.exp Rmax) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdi_pos : 0 < d i := hHε_pd.eigenvalues_pos i
            have h1 : d i ≤ Real.exp Rmax := by
              rw [← Real.exp_log hdi_pos]
              exact Real.exp_le_exp.mpr ((abs_le.mp (hlog_le i)).2)
            have h2 : (d i)⁻¹ ≤ Real.exp Rmax := by
              rw [← Real.exp_log (inv_pos.mpr hdi_pos), Real.log_inv]
              exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hlog_le i)).1])
            linarith
        _ = 2 * (N : ℝ) * Real.exp Rmax := by simp [N]; ring
    have hlogS : Real.log (S Hε) ≤ L2N + Rmax := by
      have h1 := Real.log_le_log hS_Hε_pos hS_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    calc ε * Real.log (S Hε)
        ≤ ε * (L2N + Rmax) := mul_le_mul_of_nonneg_left hlogS hε_pos.le
      _ < δ / 2 := hε_bound
      _ < δ := by linarith
  · push Not at hX_le
    let rε := frobNorm Xε
    have hrε_pos : 0 < rε := lt_trans (by linarith [hRmax_ge1]) hX_le
    let Yε : Matrix n n ℝ := rε⁻¹ • Xε
    have hYε_herm : Yε.IsHermitian := isHermitian_smul_real_kn hXε_herm _
    have hYε_tr : Yε.trace = 0 := by simp [Yε, Matrix.trace_smul, hXε_tr]
    have hYε_fn : frobNorm Yε = 1 := by
      rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hrε_pos)]
      exact inv_mul_cancel₀ hrε_pos.ne'
    -- Show symExp hYε_herm rε = symExp hXε_herm 1 = Hε!
    have hsym_eq : symExp hYε_herm rε = Hε := by
      rw [← hXε_exp]
      -- Same eigenvector pairing argument as hXε_exp!
      have hcol : ∀ i j : n,
          dotProduct (fun r => hYε_herm.eigenvectorUnitary.1 r j)
            ((symExp hYε_herm rε - symExp hXε_herm 1).mulVec
              (fun r => hXε_herm.eigenvectorUnitary.1 r i)) = 0 := by
        intro i j
        let w : n → ℝ := fun r => hYε_herm.eigenvectorUnitary.1 r j
        let v : n → ℝ := fun r => hXε_herm.eigenvectorUnitary.1 r i
        have hw_Y : Yε.mulVec w = (hYε_herm.eigenvalues j) • w := hermitian_mulVec_eigCol hYε_herm j
        have hw_exp : (symExp hYε_herm rε).mulVec w = (Real.exp (rε * hYε_herm.eigenvalues j)) • w :=
          symExp_mulVec_eigCol hYε_herm rε j
        have hv_X : Xε.mulVec v = (hXε_herm.eigenvalues i) • v := hermitian_mulVec_eigCol hXε_herm i
        have hv_exp : (symExp hXε_herm 1).mulVec v = (Real.exp (hXε_herm.eigenvalues i)) • v := by
          have h := symExp_mulVec_eigCol hXε_herm 1 i
          rw [one_mul] at h; exact h
        have hcomm : (rε * hYε_herm.eigenvalues j - hXε_herm.eigenvalues i) * dotProduct w v = 0 := by
          have h1 : dotProduct w (Xε.mulVec v) = hXε_herm.eigenvalues i * dotProduct w v := by
            rw [hv_X, dotProduct_smul, smul_eq_mul]
          have h2 : dotProduct w (Xε.mulVec v) = rε * hYε_herm.eigenvalues j * dotProduct w v := by
            have hX_eq : Xε = rε • Yε := by simp [Yε, smul_smul, hrε_pos.ne']
            rw [hX_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                dotProduct_hermitian_mulVec hYε_herm w v, hw_Y, smul_dotProduct, smul_eq_mul]; ring
          linarith
        rw [Matrix.sub_mulVec, dotProduct_sub]
        have ht1 : dotProduct w ((symExp hYε_herm rε).mulVec v) =
            Real.exp (rε * hYε_herm.eigenvalues j) * dotProduct w v := by
          rw [dotProduct_hermitian_mulVec (symExp_isHermitian hYε_herm rε) w v, hw_exp, smul_dotProduct, smul_eq_mul]
        have ht2 : dotProduct w ((symExp hXε_herm 1).mulVec v) =
            Real.exp (hXε_herm.eigenvalues i) * dotProduct w v := by
          rw [hv_exp, dotProduct_smul, smul_eq_mul]
        rw [ht1, ht2]
        rcases mul_eq_zero.mp hcomm with hev_eq | hdot0
        · rw [sub_eq_zero.mp hev_eq, sub_self]
        · rw [hdot0, mul_zero, mul_zero, sub_self]
      have hprod0 : hYε_herm.eigenvectorUnitary.1ᵀ * (symExp hYε_herm rε - symExp hXε_herm 1) *
          hXε_herm.eigenvectorUnitary.1 = 0 := by
        ext j i
        have h := hcol i j
        simp only [dotProduct, Matrix.mulVec] at h
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
        rw [← h]
        trans ∑ a, ∑ b, hYε_herm.eigenvectorUnitary.1 a j * (symExp hYε_herm rε - symExp hXε_herm 1) a b *
            hXε_herm.eigenvectorUnitary.1 b i
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
        · refine Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hsub0 : symExp hYε_herm rε - symExp hXε_herm 1 = 0 := by
        have := congrArg (fun M => hYε_herm.eigenvectorUnitary.1 * M * hXε_herm.eigenvectorUnitary.1ᵀ) hprod0
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at this
        rw [← Matrix.mul_assoc hYε_herm.eigenvectorUnitary.1 hYε_herm.eigenvectorUnitary.1ᵀ,
            unitary_mul_transpose, Matrix.one_mul, unitary_mul_transpose, Matrix.mul_one] at this
        exact this
      exact sub_eq_zero.mp hsub0
    -- Apply hconv_unif to get famPhi F Hε ≥ -η * rε!
    have hPhi_ge : -η * rε ≤ famPhi F Hε := by
      rw [← hsym_eq]
      exact hconv_unif Yε hYε_herm hYε_tr hYε_fn rε hX_le.le
    -- Bound rε ≤ √N * Real.log (S Hε)!
    have hrε_le : rε ≤ Real.sqrt (N : ℝ) * Real.log (S Hε) := by
      have hL_nn : 0 ≤ Real.log (S Hε) := Real.log_nonneg (by have hN1 : (1 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hne); linarith [(hS_bounds hHε_pd hHε_det).1, hN1])
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hL_nn)
      rw [mul_pow, Real.sq_sqrt hN_pos.le, show rε ^ 2 = frobSq Xε from frobNorm_sq Xε]
      rw [show frobSq Xε = ∑ i : n, (Real.log (d i)) ^ 2 by
            show frobSq (U.1 * Matrix.diagonal (fun i => Real.log (d i)) * U.1ᵀ) = _
            rw [frobSq_conj_unitary, frobSq_diagonal]]
      have hlog_le : ∀ i : n, |Real.log (d i)| ≤ Real.log (S Hε) := fun i => by
        obtain ⟨_, _, _⟩ := hS_bounds hHε_pd hHε_det
        have hHε_spec : Hε = U.1 * Matrix.diagonal d * U.1ᵀ := spectral_eq_conj_diag hHε_pd.isHermitian
        have hHinv : Hε⁻¹ = U.1 * Matrix.diagonal (fun j => (d j)⁻¹) * U.1ᵀ := posDef_inv_conj_diag hHε_pd
        have hS_eq : S Hε = ∑ j : n, (d j + (d j)⁻¹) := by
          dsimp [S]
          rw [← hH_inv_eq_adj Hε hHε_det, hHinv, hHε_spec,
              ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add_kn, Matrix.trace_mul_cycle,
              unitary_transpose_mul, Matrix.one_mul, Matrix.trace_diagonal]
        have hnn_d : ∀ j : n, 0 ≤ d j + (d j)⁻¹ := fun j => by
          exact add_nonneg (hHε_pd.eigenvalues_pos j).le (inv_pos.mpr (hHε_pd.eigenvalues_pos j)).le
        have hd_le_S : d i ≤ S Hε := by
          rw [hS_eq]
          exact (le_add_of_nonneg_right (inv_pos.mpr (hHε_pd.eigenvalues_pos i)).le).trans
            (Finset.single_le_sum (f := fun j => d j + (d j)⁻¹) (fun j _ => hnn_d j) (Finset.mem_univ i))
        have hdi_le_S : (d i)⁻¹ ≤ S Hε := by
          rw [hS_eq]
          exact (le_add_of_nonneg_left (hHε_pd.eigenvalues_pos i).le).trans
            (Finset.single_le_sum (f := fun j => d j + (d j)⁻¹) (fun j _ => hnn_d j) (Finset.mem_univ i))
        rw [abs_le]
        constructor
        · have h1 := Real.log_le_log (inv_pos.mpr (hHε_pd.eigenvalues_pos i)) hdi_le_S
          rw [Real.log_inv] at h1; linarith
        · exact Real.log_le_log (hHε_pd.eigenvalues_pos i) hd_le_S
      calc ∑ i : n, (Real.log (d i)) ^ 2
          ≤ ∑ _i : n, (Real.log (S Hε)) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlog_le i) 2
        _ = (N : ℝ) * (Real.log (S Hε)) ^ 2 := by simp [N]
    -- Combine with fε Hε ≤ fε 1 = (ε/2) * L2N^2!
    have hf_le : famPhi F Hε + (ε / 2) * (Real.log (S Hε)) ^ 2 ≤ (ε / 2) * L2N ^ 2 := by
      have hf1 : fε 1 = (ε / 2) * L2N ^ 2 := by
        have hS1 : S 1 = 2 * (N : ℝ) := by
          dsimp [S]; rw [Matrix.adjugate_one, Matrix.trace_add, Matrix.trace_one]; ring
        have hPhi1 : famPhi F 1 = 0 := by unfold famPhi; simp [RFil.phi_one]
        simp [fε, hPhi1, hS1, L2N]
      rw [← hf1]
      exact hHε_minK h1_mem_K
    have hL_ge_L2N : L2N ≤ Real.log (S Hε) :=
      Real.log_le_log (by linarith) (hS_bounds hHε_pd hHε_det).1
    have hL_pos : 0 < Real.log (S Hε) := lt_of_lt_of_le hL2N_pos hL_ge_L2N
    have hineq : (ε / 2) * (Real.log (S Hε)) ^ 2 ≤ (ε / 2) * L2N ^ 2 + η * (Real.sqrt (N : ℝ) * Real.log (S Hε)) := by
      have : -η * (Real.sqrt (N : ℝ) * Real.log (S Hε)) ≤ -η * rε := by nlinarith
      linarith
    have hdiv : ε * Real.log (S Hε) ≤ ε * L2N + 2 * η * Real.sqrt (N : ℝ) := by
      have hL2N_le_L : L2N ^ 2 ≤ L2N * Real.log (S Hε) := by nlinarith
      have hcomb : (ε / 2) * (Real.log (S Hε)) ^ 2 ≤
          ((ε / 2) * L2N + η * Real.sqrt (N : ℝ)) * Real.log (S Hε) := by nlinarith
      nlinarith
    have hη_term : 2 * η * Real.sqrt (N : ℝ) = δ / 2 := by
      dsimp [η]
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      field_simp [hsq_pos.ne']
      ring
    have hεL2N : ε * L2N < δ / 2 := by
      have : ε * L2N ≤ ε * (L2N + Rmax) := mul_le_mul_of_nonneg_left (by linarith [hRmax_ge1]) hε_pos.le
      exact lt_of_le_of_lt this hε_bound
    linarith


end MainKempfNess

end KempfNess

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
