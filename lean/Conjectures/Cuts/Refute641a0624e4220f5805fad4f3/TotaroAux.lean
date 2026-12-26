import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

section MatrixAux

variable {n k : Type 0} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Frobenius squared norm of a real matrix. -/
def frobSq (A : Matrix n k ℝ) : ℝ :=
  ∑ i : n, ∑ j : k, (A i j) ^ 2

/-- Frobenius norm of a real matrix. -/
def frobNorm (A : Matrix n k ℝ) : ℝ :=
  Real.sqrt (frobSq A)

lemma frobSq_nonneg (A : Matrix n k ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg (A : Matrix n k ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq (A : Matrix n k ℝ) : (frobNorm A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_eq_trace_mul (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    frobSq A = (A * A).trace := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hji, sq]

lemma trace_mul_le_frobNorm (A B : Matrix n n ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(A * B).trace| ≤ frobNorm A * frobNorm B := by
  have htr : (A * B).trace = ∑ p : n × n, A p.1 p.2 * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : B j i = B i j := by
      have := congrFun (congrFun hB i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hji]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : n × n => |A p.1 p.2|) (fun p : n × n => |B p.1 p.2|)
  have habs : |(A * B).trace| ≤ ∑ p : n × n, |A p.1 p.2| * |B p.1 p.2| := by
    rw [htr]
    calc |∑ p : n × n, A p.1 p.2 * B p.1 p.2|
        ≤ ∑ p : n × n, |A p.1 p.2 * B p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : n × n, |A p.1 p.2| * |B p.1 p.2| := by
          refine Finset.sum_congr rfl fun p _ => abs_mul _ _
  have hsq : (|(A * B).trace|) ^ 2 ≤ frobSq A * frobSq B := by
    calc (|(A * B).trace|) ^ 2
        ≤ (∑ p : n × n, |A p.1 p.2| * |B p.1 p.2|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ p : n × n, |A p.1 p.2| ^ 2) * (∑ p : n × n, |B p.1 p.2| ^ 2) := hcs
      _ = frobSq A * frobSq B := by
          simp only [sq_abs, frobSq, Fintype.sum_prod_type]
  have hmul_nn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  apply le_of_sq_le_sq _ hmul_nn
  rw [mul_pow, frobNorm_sq, frobNorm_sq]
  exact hsq

lemma frobNorm_smul (c : ℝ) (A : Matrix n k ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm frobSq
  have h1 : (∑ i : n, ∑ j : k, ((c • A) i j) ^ 2) = c ^ 2 * (∑ i : n, ∑ j : k, (A i j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_pow]
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNorm_add_le (A B : Matrix n k ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hnn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  apply le_of_sq_le_sq _ hnn
  rw [frobNorm_sq, add_sq, frobNorm_sq, frobNorm_sq]
  have hexp : frobSq (A + B) = frobSq A + 2 * (∑ p : n × k, A p.1 p.2 * B p.1 p.2) + frobSq B := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
    have hsum : ∀ i : n, ∑ j : k, (A i j + B i j) ^ 2 =
        (∑ j : k, (A i j) ^ 2) + 2 * (∑ j : k, A i j * B i j) + (∑ j : k, (B i j) ^ 2) := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.add_apply, hsum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : n × k => A p.1 p.2) (fun p : n × k => B p.1 p.2)
  have hcross : ∑ p : n × k, A p.1 p.2 * B p.1 p.2 ≤ frobNorm A * frobNorm B := by
    by_cases hneg : ∑ p : n × k, A p.1 p.2 * B p.1 p.2 ≤ 0
    · exact hneg.trans (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
    · push Not at hneg
      apply le_of_sq_le_sq _ (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
      simpa only [frobSq, Fintype.sum_prod_type] using hcs
  linarith

lemma frobSq_conj_unitary (U : Matrix.unitaryGroup n ℝ) (D : Matrix n n ℝ) :
    frobSq (U.1 * D * U.1ᵀ) = frobSq D := by
  have htr : ∀ A : Matrix n n ℝ, frobSq A = (Aᵀ * A).trace := by
    intro A
    unfold frobSq
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  rw [htr, htr]
  have h1 : (U.1 * D * U.1ᵀ)ᵀ * (U.1 * D * U.1ᵀ) = U.1 * (Dᵀ * D) * U.1ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1ᵀ U.1, unitary_transpose_mul U, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_cycle, unitary_transpose_mul U, Matrix.one_mul]

lemma frobSq_diagonal (d : n → ℝ) : frobSq (Matrix.diagonal d) = ∑ i : n, (d i) ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma frobNorm_eq_zero_iff (A : Matrix n k ℝ) : frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : frobSq A = 0 := by
      have := congrArg (fun x => x ^ 2) h
      rw [frobNorm_sq] at this; simpa using this
    ext i j
    have hi : ∑ j' : k, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp hsq i (Finset.mem_univ i)
    have hj : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp [frobNorm, frobSq]

lemma abs_entry_le_frobNorm (A : Matrix n k ℝ) (i : n) (j : k) :
    |A i j| ≤ frobNorm A := by
  apply le_of_sq_le_sq _ (frobNorm_nonneg A)
  rw [sq_abs, frobNorm_sq]
  unfold frobSq
  have h1 : (A i j) ^ 2 ≤ ∑ j' : k, (A i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg (A i j')) (Finset.mem_univ j)
  have h2 : ∑ j' : k, (A i j') ^ 2 ≤ ∑ i' : n, ∑ j' : k, (A i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- Jacobi's formula at the identity matrix. -/
lemma hasDerivAt_det_at_one (A : ℝ → Matrix k k ℝ) (A' : Matrix k k ℝ)
    (h0 : A 0 = 1)
    (hd : ∀ i j : k, HasDerivAt (fun t => A t i j) (A' i j) 0) :
    HasDerivAt (fun t => (A t).det) A'.trace 0 := by
  have hdet_fun : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm k, (Equiv.Perm.sign σ : ℝ) * ∏ i : k, A t (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_fun]
  have hterm : ∀ σ : Equiv.Perm k,
      HasDerivAt (fun t => (Equiv.Perm.sign σ : ℝ) * ∏ i : k, A t (σ i) i)
        (if σ = 1 then A'.trace else 0) 0 := by
    intro σ
    have hprod_aux : ∀ (s : Finset k),
        HasDerivAt (fun t => ∏ i ∈ s, A t (σ i) i)
          (∑ i ∈ s, (∏ j ∈ s.erase i, A 0 (σ j) j) * A' (σ i) i) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      | @insert a s ha ih =>
        have hstep := (hd (σ a) a).mul ih
        have hfun : (fun t => ∏ i ∈ insert a s, A t (σ i) i) =
            (fun t => A t (σ a) a * ∏ i ∈ s, A t (σ i) i) := by
          funext t; exact Finset.prod_insert ha
        rw [hfun]
        convert hstep using 1
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        have hrest : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, A 0 (σ j) j) * A' (σ i) i =
            ∑ i ∈ s, A 0 (σ a) a * ((∏ j ∈ s.erase i, A 0 (σ j) j) * A' (σ i) i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : a ≠ i := fun h => ha (h ▸ hi)
          rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]
        rw [hrest, mul_comm (A' (σ a) a)]
    have hprod : HasDerivAt (fun t => ∏ i : k, A t (σ i) i)
        (∑ i : k, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) * A' (σ i) i) 0 := hprod_aux Finset.univ
    have hmul := hprod.const_mul (Equiv.Perm.sign σ : ℝ)
    convert hmul using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [if_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.coe_one, id_eq, h0, Matrix.one_apply_eq, Finset.prod_const_one, one_mul]
      rfl
    · simp only [if_neg hσ]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun i _ => ?_
      have hex : ∃ j : k, j ≠ i ∧ σ j ≠ j := by
        by_contra hall
        push Not at hall
        have hfix : ∀ j : k, j ≠ i → σ j = j := hall
        have hfix_i : σ i = i := by
          by_contra hne
          have := hfix (σ i) hne
          exact hne (σ.injective this)
        apply hσ
        ext j
        by_cases hj : j = i
        · subst hj; exact hfix_i
        · exact hfix j hj
      obtain ⟨j, hji, hσj⟩ := hex
      have hzero : ∏ j' ∈ Finset.univ.erase i, A 0 (σ j') j' = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
        rw [h0, Matrix.one_apply_ne hσj]
      rw [hzero, zero_mul]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  convert hsum using 1
  simp

/-- Continuous power-series representation of `symExp` via finite Taylor sums. -/
lemma symExp_continuous_in_mat (t : ℝ) :
    Continuous (fun p : {Y : Matrix n n ℝ // Y.IsHermitian} => symExp p.2 t) := by
  -- Use uniform convergence of finite Taylor sums on bounded balls
  rw [continuous_iff_continuousAt]
  intro p0
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  let M : ℝ := frobNorm p0.1 + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (frobNorm_nonneg _) zero_lt_one
  have hR_nn : 0 ≤ |t| * M := mul_nonneg (abs_nonneg t) hM_pos.le
  -- Pick N large enough that the Taylor remainder for exp(|t| * M) is small
  have htail : Filter.Tendsto (fun K : ℕ =>
      Real.sqrt (Fintype.card n : ℝ) * ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun K : ℕ => (|t| * M) ^ K / (K.factorial : ℝ)) Filter.atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (|t| * M)).tendsto_atTop_zero
    simpa using (h0.mul_const (Real.exp (|t| * M))).const_mul (Real.sqrt (Fintype.card n : ℝ))
  obtain ⟨K, hKall⟩ := Metric.tendsto_atTop.mp htail (ε / 3) (by linarith)
  have hK := hKall K le_rfl
  let poly : Matrix n n ℝ → Matrix n n ℝ :=
    fun Y => ∑ m ∈ Finset.range K, ((m.factorial : ℝ)⁻¹ * t ^ m) • (Y ^ m)
  have hpow_cont : ∀ m : ℕ, Continuous (fun Y : Matrix n n ℝ => Y ^ m) := by
    intro m
    induction m with
    | zero => simpa using continuous_const
    | succ m ih => simpa [pow_succ] using ih.matrix_mul continuous_id
  have hpoly_cont : Continuous poly := by
    have hsum_cont : ∀ N : ℕ, Continuous (fun Y : Matrix n n ℝ =>
        ∑ m ∈ Finset.range N, ((m.factorial : ℝ)⁻¹ * t ^ m) • (Y ^ m)) := by
      intro N
      induction N with
      | zero => simpa using continuous_const
      | succ N ih =>
        have : (fun Y : Matrix n n ℝ =>
            ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ)⁻¹ * t ^ m) • (Y ^ m)) =
            (fun Y => (∑ m ∈ Finset.range N, ((m.factorial : ℝ)⁻¹ * t ^ m) • (Y ^ m)) +
              (((N.factorial : ℝ)⁻¹ * t ^ N) • (Y ^ N))) := by
          funext Y; exact Finset.sum_range_succ _ N
        rw [this]
        exact ih.add (Continuous.smul (continuous_const (y := (N.factorial : ℝ)⁻¹ * t ^ N)) (hpow_cont N))
    exact hsum_cont K
  -- Bound difference between symExp and poly for any Hermitian Y with frobNorm Y ≤ M
  have hrem : ∀ (Y : Matrix n n ℝ) (hY : Y.IsHermitian), frobNorm Y ≤ M →
      frobNorm (symExp hY t - poly Y) ≤
        Real.sqrt (Fintype.card n : ℝ) * ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)) := by
    intro Y hY hYM
    let U := hY.eigenvectorUnitary
    let d := hY.eigenvalues
    have hpow : ∀ m : ℕ, Y ^ m = U.1 * Matrix.diagonal (fun i => (d i) ^ m) * U.1ᵀ := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
        exact (unitary_mul_transpose U).symm
      | succ m ih =>
        rw [pow_succ, ih, spectral_eq_conj_diag hY]
        have hT : (U.1 : Matrix n n ℝ)ᵀ = (U.1 : Matrix n n ℝ)ᴴ :=
          (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
        rw [hT, conj_diag_mul]; congr 2
    have hpoly_eq : poly Y =
        U.1 * Matrix.diagonal (fun i => ∑ m ∈ Finset.range K, (t * d i) ^ m / (m.factorial : ℝ)) * U.1ᵀ := by
      unfold poly
      have hterm : ∀ m ∈ Finset.range K,
          ((m.factorial : ℝ)⁻¹ * t ^ m) • (Y ^ m) =
          U.1 * Matrix.diagonal (fun i => (t * d i) ^ m / (m.factorial : ℝ)) * U.1ᵀ := by
        intro m _
        rw [hpow m, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, mul_pow, div_eq_inv_mul]
          ring
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [Finset.sum_congr rfl hterm]
      have hpull : ∀ (s : Finset ℕ) (f : ℕ → n → ℝ),
          ∑ m ∈ s, U.1 * Matrix.diagonal (f m) * U.1ᵀ =
          U.1 * Matrix.diagonal (fun i => ∑ m ∈ s, f m i) * U.1ᵀ := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          by_cases h : i = j
          · subst h; simp [Finset.sum_insert ha]
          · simp [Matrix.diagonal_apply_ne _ h]
      exact hpull _ _
    have hdiff : symExp hY t - poly Y =
        U.1 * Matrix.diagonal (fun i => Real.exp (t * d i) -
          ∑ m ∈ Finset.range K, (t * d i) ^ m / (m.factorial : ℝ)) * U.1ᵀ := by
      rw [symExp, hpoly_eq, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; simp [d]
      · simp [Matrix.diagonal_apply_ne _ h]
    have hd_bound : ∀ i : n, |d i| ≤ M := by
      intro i
      have hfd : frobSq Y = ∑ j : n, (d j) ^ 2 := by
        rw [spectral_eq_conj_diag hY, Matrix.conjTranspose_eq_transpose_of_trivial,
          frobSq_conj_unitary, frobSq_diagonal]
      have hsq : (d i) ^ 2 ≤ M ^ 2 := by
        calc (d i) ^ 2 ≤ ∑ j : n, (d j) ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i)
          _ = frobSq Y := hfd.symm
          _ = (frobNorm Y) ^ 2 := (frobNorm_sq Y).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hYM 2
      exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) hM_pos.le
    have hscalar : ∀ i : n,
        |Real.exp (t * d i) - ∑ m ∈ Finset.range K, (t * d i) ^ m / (m.factorial : ℝ)| ≤
          (|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M) := by
      intro i
      have hx : |t * d i| ≤ |t| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_bound i) (abs_nonneg t)
      have hhs : HasSum (fun m : ℕ => (t * d i) ^ m / (m.factorial : ℝ)) (Real.exp (t * d i)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (t * d i)
      have hhs_abs : HasSum (fun m : ℕ => (|t| * M) ^ m / (m.factorial : ℝ)) (Real.exp (|t| * M)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (|t| * M)
      have hrem_eq : Real.exp (t * d i) - ∑ m ∈ Finset.range K, (t * d i) ^ m / (m.factorial : ℝ) =
          ∑' m : ℕ, (t * d i) ^ (m + K) / ((m + K).factorial : ℝ) := by
        have hsh := (hasSum_nat_add_iff' K).mpr hhs
        exact hsh.tsum_eq.symm
      rw [hrem_eq]
      have hdom : ∀ m : ℕ, ‖(t * d i) ^ (m + K) / ((m + K).factorial : ℝ)‖ ≤
          (|t| * M) ^ K / (K.factorial : ℝ) * ((|t| * M) ^ m / (m.factorial : ℝ)) := by
        intro m
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((m + K).factorial : ℝ))]
        have hfac : (m.factorial : ℝ) * (K.factorial : ℝ) ≤ ((m + K).factorial : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (m + K))
            (Nat.factorial_mul_factorial_dvd_factorial_add m K)
        have hnum : |t * d i| ^ (m + K) ≤ (|t| * M) ^ K * (|t| * M) ^ m := by
          calc |t * d i| ^ (m + K)
              ≤ (|t| * M) ^ (m + K) := pow_le_pow_left₀ (abs_nonneg _) hx (m + K)
            _ = (|t| * M) ^ K * (|t| * M) ^ m := by rw [pow_add, mul_comm]
        calc |t * d i| ^ (m + K) / ((m + K).factorial : ℝ)
            ≤ ((|t| * M) ^ K * (|t| * M) ^ m) / ((m.factorial : ℝ) * (K.factorial : ℝ)) := by
              exact div_le_div₀ (by positivity) hnum (by positivity) hfac
          _ = (|t| * M) ^ K / (K.factorial : ℝ) * ((|t| * M) ^ m / (m.factorial : ℝ)) := by ring
      have hsum_dom : Summable (fun m : ℕ =>
          (|t| * M) ^ K / (K.factorial : ℝ) * ((|t| * M) ^ m / (m.factorial : ℝ))) :=
        hhs_abs.summable.mul_left _
      have hsumm : Summable (fun m : ℕ => (t * d i) ^ (m + K) / ((m + K).factorial : ℝ)) :=
        Summable.of_norm_bounded hsum_dom hdom
      have hle := norm_tsum_le_tsum_norm hsumm.norm
      have hle2 := hle.trans (Summable.tsum_le_tsum hdom hsumm.norm hsum_dom)
      rw [tsum_mul_left, hhs_abs.tsum_eq] at hle2
      simpa [Real.norm_eq_abs] using hle2
    rw [hdiff, frobNorm, frobSq_conj_unitary, frobSq_diagonal]
    have hB : 0 ≤ (|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M) := by positivity
    calc Real.sqrt (∑ i : n, (Real.exp (t * d i) - ∑ m ∈ Finset.range K, (t * d i) ^ m / (m.factorial : ℝ)) ^ 2)
        ≤ Real.sqrt (∑ _i : n, ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hscalar i) 2
      _ = Real.sqrt ((Fintype.card n : ℝ) * ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)) ^ 2) := by
          simp
      _ = Real.sqrt (Fintype.card n : ℝ) * ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]
  -- Continuity of poly at p0.1 gives δ1
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp (hpoly_cont.continuousAt (x := p0.1)) (ε / 3) (by linarith)
  -- Pick δ small enough that dist p p0 < δ implies frobNorm (p.1 - p0.1) ≤ 1 and dist p.1 p0.1 < δ1
  let cdim : ℝ := (Fintype.card n : ℝ) + 1
  have hcdim_pos : 0 < cdim := by positivity
  refine ⟨min δ1 (1 / cdim), lt_min hδ1_pos (div_pos one_pos hcdim_pos), ?_⟩
  intro p hp
  have hp1 : dist p.1 p0.1 < δ1 := lt_of_lt_of_le hp (min_le_left _ _)
  have hp2 : dist p.1 p0.1 < 1 / cdim := lt_of_lt_of_le hp (min_le_right _ _)
  have hfn_le : frobNorm (p.1 - p0.1) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [frobNorm_sq, one_pow]
    unfold frobSq
    have hent : ∀ i j : n, (p.1 i j - p0.1 i j) ^ 2 ≤ (1 / cdim) ^ 2 := fun i j => by
      have hdij : |p.1 i j - p0.1 i j| ≤ dist p.1 p0.1 := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs, Matrix.sub_apply] using Matrix.norm_entry_le_entrywise_sup_norm (p.1 - p0.1) (i := i) (j := j)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdij.trans hp2.le) 2
    calc ∑ i : n, ∑ j : n, (p.1 i j - p0.1 i j) ^ 2
        ≤ ∑ _i : n, ∑ _j : n, (1 / cdim) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (Fintype.card n : ℝ) ^ 2 / cdim ^ 2 := by
          simp [sq, div_eq_mul_inv]; ring
      _ ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hcdim_pos)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [cdim]; linarith) 2
  have hpM : frobNorm p.1 ≤ M := by
    have := frobNorm_add_le (p.1 - p0.1) p0.1
    simp only [sub_add_cancel] at this
    linarith [hfn_le]
  have hp0M : frobNorm p0.1 ≤ M := by dsimp [M]; linarith
  have hK' : Real.sqrt (Fintype.card n : ℝ) * ((|t| * M) ^ K / (K.factorial : ℝ) * Real.exp (|t| * M)) < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hM_pos] using hK
  have h1 := (hrem p.1 p.2 hpM).trans_lt hK'
  have h2 := (hrem p0.1 p0.2 hp0M).trans_lt hK'
  have h3 : dist (poly p.1) (poly p0.1) < ε / 3 := hδ1 hp1
  have hdist_le_frob : ∀ A B : Matrix n n ℝ, dist A B ≤ frobNorm (A - B) := by
    intro A B
    rw [dist_eq_norm, Matrix.norm_le_iff (frobNorm_nonneg _)]
    intro i j
    simpa [Real.norm_eq_abs, Matrix.sub_apply] using abs_entry_le_frobNorm (A - B) i j
  have htri1 := dist_triangle (symExp p.2 t) (poly p.1) (symExp p0.2 t)
  have htri2 := dist_triangle (poly p.1) (poly p0.1) (symExp p0.2 t)
  have hd1 := hdist_le_frob (symExp p.2 t) (poly p.1)
  have hd2 : dist (poly p0.1) (symExp p0.2 t) ≤ frobNorm (symExp p0.2 t - poly p0.1) := by
    rw [dist_comm]; exact hdist_le_frob (symExp p0.2 t) (poly p0.1)
  linarith

end MatrixAux

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
