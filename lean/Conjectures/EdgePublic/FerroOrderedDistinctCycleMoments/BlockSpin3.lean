import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin2

/-
Highest-weight pinching, entropy-tail bound, free-vs-periodic cube comparison,
global spin saturation, and block-magnetization concentration (Z9) for the 3D
spin-1/2 Heisenberg ferromagnet.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section PinchTail

lemma xlogx_mul {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    xlogx (c * x) = c * xlogx x + c * x * Real.log c := by
  unfold xlogx
  by_cases h0 : x = 0
  · subst h0; simp
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    rw [Real.log_mul hc.ne' hxp.ne']; ring

lemma xlogx_zero : xlogx 0 = 0 := by simp [xlogx]

lemma negEnt_smul {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hnn : ∀ i, 0 ≤ hA.eigenvalues i) (hcA : (c • A).IsHermitian) :
    negEnt (c • A) hcA = c * negEnt A hA + c * Matrix.trace A * Real.log c := by
  have hdiag : c • A = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      diagonal (fun i => c * hA.eigenvalues i) * (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
    have := matFun_smul A hA c id
    rw [matFun_id, matFun_apply_eq] at this
    exact this
  unfold negEnt
  rw [matFun_eq_of_diag (c • A) hcA (hA.eigenvectorUnitary : Matrix m m ℝ)
    (unitary_mul_transpose A hA) (transpose_mul_unitary A hA) _ hdiag xlogx,
    Matrix.trace_mul_cycle, transpose_mul_unitary, one_mul, Matrix.trace_diagonal,
    matFun_trace]
  have htr : Matrix.trace A = ∑ i, hA.eigenvalues i := by
    have := matFun_trace A hA id; rwa [matFun_id] at this
  rw [htr, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => xlogx_mul hc (hnn i)

lemma binary_entropy_le_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ Real.log 2 := by
  have hp1' : 0 < 1 - p := by linarith
  have h1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hp1'.le
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul (by norm_num) hp0.ne'] at hm1
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul (by norm_num) hp1'.ne'] at hm2
  have hc1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hc2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
    have : 1 - p ≠ 0 := hp1'.ne'
    field_simp
  linarith

private lemma matFun_pow_zero_free {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) :
    ∀ {α : Type*} [Fintype α] (B : α → Matrix m m ℝ) (hB : ∀ a, (B a).IsHermitian)
      (_horth : ∀ a b, a ≠ b → B a * B b = 0) (_hsum : ∑ a : α, B a = A),
    Matrix.trace (matFun A hA (fun x => p.eval x)) =
    ∑ a : α, Matrix.trace (matFun (B a) (hB a) (fun x => p.eval x)) := by
  intro α _ B hB horth hsum
  have hpow : ∀ k : ℕ, 1 ≤ k → A ^ k = ∑ a : α, (B a) ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hsum.symm
      | succ k =>
        rw [pow_succ, ih (by omega), ← hsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single a]
        · rw [← pow_succ]
        · intro b _ hne
          rw [pow_succ, Matrix.mul_assoc, horth a b hne.symm, mul_zero]
        · intro hn; exact (hn (mem_univ a)).elim
  have hcoeff0 : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp0
  have hmatFun_sum : ∀ {M : Matrix m m ℝ} (hM : M.IsHermitian) (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      matFun M hM (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, matFun M hM (f k) := by
    intro M hM s f; induction s using Finset.induction_on with
    | empty => simp [matFun_const]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih, matFun_add]
      congr 1; funext x; rw [Finset.sum_insert ha]
  have heval : (fun x : ℝ => p.eval x) =
      fun x => ∑ k ∈ Finset.range (p.natDegree + 1), if k = 0 then 0 else p.coeff k * x ^ k := by
    funext x; rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [hcoeff0]
    · simp [hk]
  rw [heval, hmatFun_sum, Matrix.trace_sum]
  calc ∑ k ∈ Finset.range (p.natDegree + 1),
        Matrix.trace (matFun A hA (fun x => if k = 0 then 0 else p.coeff k * x ^ k))
      = ∑ k ∈ Finset.range (p.natDegree + 1),
        ∑ a : α, Matrix.trace (matFun (B a) (hB a) (fun x => if k = 0 then 0 else p.coeff k * x ^ k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = 0
        · subst hk; simp [matFun_const]
        · simp only [hk, ite_false]
          have hmA : matFun A hA (fun x => p.coeff k * x ^ k) = p.coeff k • A ^ k := by
            rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
          have hmB : ∀ a, matFun (B a) (hB a) (fun x => p.coeff k * x ^ k) = p.coeff k • (B a) ^ k :=
            fun a => by rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
          simp_rw [hmA, hmB, Matrix.trace_smul, hpow k (by omega), Matrix.trace_sum,
            ← Finset.smul_sum]
    _ = ∑ a : α, Matrix.trace (matFun (B a) (hB a)
          (fun x => ∑ k ∈ Finset.range (p.natDegree + 1),
            if k = 0 then 0 else p.coeff k * x ^ k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [hmatFun_sum, Matrix.trace_sum]

lemma negEnt_orth_sum {m α : Type*} [Fintype m] [DecidableEq m] [Fintype α] [Nonempty m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) (hAnn : ∀ i, 0 ≤ hA.eigenvalues i) (hAtr : A.trace = 1)
    (B : α → Matrix m m ℝ) (hB : ∀ a, (B a).IsHermitian)
    (hBnn : ∀ a i, 0 ≤ (hB a).eigenvalues i) (hBtr_le : ∀ a, (B a).trace ≤ 1)
    (horth : ∀ a b, a ≠ b → B a * B b = 0) (hsum : ∑ a : α, B a = A) :
    negEnt A hA = ∑ a : α, negEnt (B a) (hB a) := by
  have hle1 : ∀ {Q : Matrix m m ℝ} (hQ : Q.IsHermitian),
      (∀ i, 0 ≤ hQ.eigenvalues i) → Q.trace ≤ 1 → ∀ i, hQ.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q hQ hnn hle i
    refine ⟨hnn i, ?_⟩
    have hs : ∑ j, hQ.eigenvalues j = Q.trace := by
      have := matFun_trace Q hQ id; rw [matFun_id] at this; exact this.symm
    calc hQ.eigenvalues i ≤ ∑ j, hQ.eigenvalues j := Finset.single_le_sum (fun j _ => hnn j) (mem_univ i)
      _ ≤ 1 := hs ▸ hle
  have hA1 : ∀ i, hA.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := hle1 hA hAnn hAtr.le
  have hB1 : ∀ a i, (hB a).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    fun a => hle1 (hB a) (hBnn a) (hBtr_le a)
  unfold negEnt
  rw [matFun_trace]
  simp_rw [matFun_trace]
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  set K : ℝ := (Fintype.card α + 1 : ℝ) * (Fintype.card m : ℝ)
  have hKpos : 0 < K := by
    have : 0 < Fintype.card m := Fintype.card_pos
    positivity
  have hcont : ContinuousOn xlogx (Set.Icc (0 : ℝ) 1) := by
    have : xlogx = fun x => x * Real.log x := rfl
    rw [this]; exact Real.continuous_mul_log.continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 xlogx hcont (ε / (2 * K)) (by positivity)
  set p₀ : Polynomial ℝ := p - Polynomial.C (p.eval 0)
  have hp₀0 : p₀.eval 0 = 0 := by simp [p₀]
  have hp₀_near : ∀ x ∈ Set.Icc (0 : ℝ) 1, |xlogx x - p₀.eval x| ≤ ε / K := by
    intro x hx
    have h1 : |p.eval x - xlogx x| < ε / (2 * K) := hp x hx
    have h2 : |p.eval 0 - xlogx 0| < ε / (2 * K) := hp 0 ⟨le_rfl, zero_le_one⟩
    rw [xlogx_zero, sub_zero] at h2
    have heq : xlogx x - p₀.eval x = (xlogx x - p.eval x) + p.eval 0 := by
      simp [p₀]; ring
    rw [heq]
    calc |(xlogx x - p.eval x) + p.eval 0| ≤ |xlogx x - p.eval x| + |p.eval 0| := abs_add_le _ _
      _ = |p.eval x - xlogx x| + |p.eval 0| := by rw [abs_sub_comm]
      _ ≤ ε / (2 * K) + ε / (2 * K) := add_le_add h1.le h2.le
      _ = ε / K := by ring
  have hpoly := matFun_pow_zero_free A hA p₀ hp₀0 B hB horth hsum
  rw [matFun_trace] at hpoly
  simp_rw [matFun_trace] at hpoly
  have hdA : |∑ i, xlogx (hA.eigenvalues i) - ∑ i, p₀.eval (hA.eigenvalues i)| ≤
      (Fintype.card m : ℝ) * (ε / K) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ => hp₀_near _ (hA1 i)).trans_eq
        (by rw [Finset.sum_const, card_univ, nsmul_eq_mul])
  have hdB : |∑ a : α, ∑ i, p₀.eval ((hB a).eigenvalues i) -
      ∑ a : α, ∑ i, xlogx ((hB a).eigenvalues i)| ≤
      (Fintype.card α : ℝ) * (Fintype.card m : ℝ) * (ε / K) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : α, |∑ i, p₀.eval ((hB a).eigenvalues i) - ∑ i, xlogx ((hB a).eigenvalues i)|
        ≤ ∑ _a : α, (Fintype.card m : ℝ) * (ε / K) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun i _ => (abs_sub_comm _ _).trans_le (hp₀_near _ (hB1 a i))).trans_eq
              (by rw [Finset.sum_const, card_univ, nsmul_eq_mul])
      _ = (Fintype.card α : ℝ) * (Fintype.card m : ℝ) * (ε / K) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]; ring
  have htri := abs_add_le
    (∑ i, xlogx (hA.eigenvalues i) - ∑ i, p₀.eval (hA.eigenvalues i))
    (∑ a : α, ∑ i, p₀.eval ((hB a).eigenvalues i) - ∑ a : α, ∑ i, xlogx ((hB a).eigenvalues i))
  have hmid : (∑ i, xlogx (hA.eigenvalues i) - ∑ i, p₀.eval (hA.eigenvalues i)) +
      (∑ a : α, ∑ i, p₀.eval ((hB a).eigenvalues i) - ∑ a : α, ∑ i, xlogx ((hB a).eigenvalues i)) =
      ∑ i, xlogx (hA.eigenvalues i) - ∑ a : α, ∑ i, xlogx ((hB a).eigenvalues i) := by
    linarith
  rw [hmid] at htri
  have hsumK : (Fintype.card m : ℝ) * (ε / K) +
      (Fintype.card α : ℝ) * (Fintype.card m : ℝ) * (ε / K) = ε := by
    have : K * (ε / K) = ε := mul_div_cancel₀ ε hKpos.ne'
    dsimp [K] at this ⊢; linarith
  linarith

lemma negEnt_iso_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B P U : Matrix m m ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAnn : ∀ i, 0 ≤ hA.eigenvalues i) (hBnn : ∀ i, 0 ≤ hB.eigenvalues i)
    (hAtr : A.trace ≤ 1) (hBtr : B.trace ≤ 1)
    (hU1 : Uᵀ * U = P) (hPA : P * A = A) (_hAP : A * P = A) (hBdef : B = U * A * Uᵀ) :
    negEnt B hB = negEnt A hA := by
  have hpow : ∀ k : ℕ, 1 ≤ k → B ^ k = U * A ^ k * Uᵀ := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hBdef
      | succ k =>
        rw [pow_succ, ih (by omega), hBdef]
        calc U * A ^ (k + 1) * Uᵀ * (U * A * Uᵀ)
            = U * A ^ (k + 1) * (Uᵀ * U) * A * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (A ^ (k + 1) * (P * A)) * Uᵀ := by rw [hU1]; simp only [Matrix.mul_assoc]
          _ = U * A ^ (k + 2) * Uᵀ := by rw [hPA, ← pow_succ]
  have htr_pow : ∀ k : ℕ, 1 ≤ k → (B ^ k).trace = (A ^ k).trace := by
    intro k hk
    rw [hpow k hk, Matrix.trace_mul_cycle, hU1]
    have hPAk : P * A ^ k = A ^ k := by
      cases k with
      | zero => omega
      | succ k => rw [pow_succ', ← Matrix.mul_assoc, hPA]
    rw [hPAk]
  have hmatFun_sum : ∀ {M : Matrix m m ℝ} (hM : M.IsHermitian) (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      matFun M hM (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, matFun M hM (f k) := by
    intro M hM s f; induction s using Finset.induction_on with
    | empty => simp [matFun_const]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih, matFun_add]
      congr 1; funext x; rw [Finset.sum_insert ha]
  have hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 →
      (matFun B hB (fun x => p.eval x)).trace = (matFun A hA (fun x => p.eval x)).trace := by
    intro p hp0
    have hc0 : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp0
    have heval : (fun x : ℝ => p.eval x) =
        fun x => ∑ k ∈ Finset.range (p.natDegree + 1), if k = 0 then 0 else p.coeff k * x ^ k := by
      funext x; rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 0
      · subst hk; simp [hc0]
      · simp [hk]
    rw [heval, hmatFun_sum, hmatFun_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [matFun_const]
    · simp only [hk, ite_false]
      have hmB : matFun B hB (fun x => p.coeff k * x ^ k) = p.coeff k • B ^ k := by
        rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
      have hmA : matFun A hA (fun x => p.coeff k * x ^ k) = p.coeff k • A ^ k := by
        rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
      rw [hmB, hmA, Matrix.trace_smul, Matrix.trace_smul, htr_pow k (by omega)]
  have hle1 : ∀ {Q : Matrix m m ℝ} (hQ : Q.IsHermitian),
      (∀ i, 0 ≤ hQ.eigenvalues i) → Q.trace ≤ 1 → ∀ i, hQ.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q hQ hnn hle i
    refine ⟨hnn i, ?_⟩
    have hs : ∑ j, hQ.eigenvalues j = Q.trace := by
      have := matFun_trace Q hQ id; rw [matFun_id] at this; exact this.symm
    exact (Finset.single_le_sum (fun j _ => hnn j) (mem_univ i)).trans (hs ▸ hle)
  unfold negEnt
  rw [matFun_trace, matFun_trace]
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  have hNpos : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hcont : ContinuousOn xlogx (Set.Icc (0 : ℝ) 1) := by
    have : xlogx = fun x => x * Real.log x := rfl
    rw [this]; exact Real.continuous_mul_log.continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 xlogx hcont
    (ε / (4 * (Fintype.card m : ℝ))) (by positivity)
  set p₀ : Polynomial ℝ := p - Polynomial.C (p.eval 0)
  have hp₀_near : ∀ x ∈ Set.Icc (0 : ℝ) 1, |xlogx x - p₀.eval x| ≤ ε / (2 * (Fintype.card m : ℝ)) := by
    intro x hx
    have h1 := (hp x hx).le
    have h2 := (hp 0 ⟨le_rfl, zero_le_one⟩).le
    rw [xlogx_zero, sub_zero] at h2
    rw [show xlogx x - p₀.eval x = (xlogx x - p.eval x) + p.eval 0 by simp [p₀]; ring]
    calc |(xlogx x - p.eval x) + p.eval 0| ≤ |p.eval x - xlogx x| + |p.eval 0| := by
          rw [abs_sub_comm (p.eval x)]; exact abs_add_le _ _
      _ ≤ ε / (4 * Fintype.card m) + ε / (4 * Fintype.card m) := add_le_add h1 h2
      _ = ε / (2 * Fintype.card m) := by ring
  have h1 := hpoly p₀ (by simp [p₀])
  rw [matFun_trace, matFun_trace] at h1
  have hd1 : |∑ i, xlogx (hB.eigenvalues i) - ∑ i, p₀.eval (hB.eigenvalues i)| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (xlogx (hB.eigenvalues i) - p₀.eval (hB.eigenvalues i))|
        ≤ ∑ _i : m, ε / (2 * Fintype.card m) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hp₀_near _ (hle1 hB hBnn hBtr i))
      _ = ε / 2 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hd2 : |∑ i, p₀.eval (hA.eigenvalues i) - ∑ i, xlogx (hA.eigenvalues i)| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (p₀.eval (hA.eigenvalues i) - xlogx (hA.eigenvalues i))|
        ≤ ∑ _i : m, ε / (2 * Fintype.card m) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact hp₀_near _ (hle1 hA hAnn hAtr i))
      _ = ε / 2 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
  have htri := abs_add_le
    (∑ i, xlogx (hB.eigenvalues i) - ∑ i, p₀.eval (hB.eigenvalues i))
    (∑ i, p₀.eval (hA.eigenvalues i) - ∑ i, xlogx (hA.eigenvalues i))
  rw [show (∑ i, xlogx (hB.eigenvalues i) - ∑ i, p₀.eval (hB.eigenvalues i)) +
      (∑ i, p₀.eval (hA.eigenvalues i) - ∑ i, xlogx (hA.eigenvalues i)) =
      ∑ i, xlogx (hB.eigenvalues i) - ∑ i, xlogx (hA.eigenvalues i) by linarith] at htri
  linarith

lemma proj_conj_psd {m : Type*} [Fintype m] [DecidableEq m]
    (ρ P : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hP : P.IsHermitian) :
    ∃ h : (P * ρ * P).IsHermitian, (∀ i, 0 ≤ h.eigenvalues i) := by
  have hρT : ρᵀ = ρ := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP
  have h : (P * ρ * P).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      hPT, hρT, Matrix.mul_assoc]
  refine ⟨h, fun i => ?_⟩
  have hpsd := matFun_posSemidef ρ hρ (f := id) hnn
  rw [matFun_id] at hpsd
  set v : m → ℝ := ⇑(h.eigenvectorBasis i)
  have hn1 : dotProduct v v = 1 := by
    have hnorm : ‖h.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [h.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    rw [dotProduct]; simpa [v, Real.norm_eq_abs, sq_abs, sq] using hnorm
  have he : dotProduct v ((P * ρ * P).mulVec v) = h.eigenvalues i := by
    rw [h.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← he]
  have hvt : v ᵥ* P = P.mulVec v := by
    funext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm,
      show ∀ a b, P a b = P b a from fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hPT b) a]
  rw [Matrix.mul_assoc P, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvt, ← Matrix.mulVec_mulVec]
  simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (P.mulVec v)

private lemma isHermitian_smul_real {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℝ) {A : Matrix m m ℝ} (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul]
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hA
  rw [hA]

private lemma smul_eig_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix m m ℝ} (hA : A.IsHermitian)
    (hnn : ∀ i, 0 ≤ hA.eigenvalues i) (hcA : (c • A).IsHermitian) :
    ∀ i, 0 ≤ hcA.eigenvalues i := by
  intro i
  have hdiag : c • A = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      diagonal (fun j => c * hA.eigenvalues j) * (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
    have := matFun_smul A hA c id
    rw [matFun_id, matFun_apply_eq] at this; exact this
  set v : m → ℝ := ⇑(hcA.eigenvectorBasis i)
  have hn1 : dotProduct v v = 1 := by
    have hnorm : ‖hcA.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hcA.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    rw [dotProduct]; simpa [v, Real.norm_eq_abs, sq_abs, sq] using hnorm
  have he : dotProduct v ((c • A).mulVec v) = hcA.eigenvalues i := by
    rw [hcA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← he, hdiag]
  set w := (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ.mulVec v
  have hvt : v ᵥ* (hA.eigenvectorUnitary : Matrix m m ℝ) = w := by
    funext j; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvt,
    ← Matrix.mulVec_mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun j _ => by
    have : 0 ≤ c * hA.eigenvalues j := mul_nonneg hc (hnn j)
    nlinarith [mul_self_nonneg (w j)]

private lemma proj_conj_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    (ρ P : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hP : P.IsHermitian) :
    (P * ρ * P).IsHermitian := by
  have hρT : ρᵀ = ρ := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    hPT, hρT, Matrix.mul_assoc]

private lemma proj_conj_eig_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (ρ P : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hP : P.IsHermitian) (hPRP : (P * ρ * P).IsHermitian) :
    ∀ i, 0 ≤ hPRP.eigenvalues i := by
  intro i
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP
  have hpsd := matFun_posSemidef ρ hρ (f := id) hnn
  rw [matFun_id] at hpsd
  set v : m → ℝ := ⇑(hPRP.eigenvectorBasis i)
  have hn1 : dotProduct v v = 1 := by
    have hnorm : ‖hPRP.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hPRP.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    rw [dotProduct]; simpa [v, Real.norm_eq_abs, sq_abs, sq] using hnorm
  have he : dotProduct v ((P * ρ * P).mulVec v) = hPRP.eigenvalues i := by
    rw [hPRP.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← he]
  have hvt : v ᵥ* P = P.mulVec v := by
    funext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm,
      show ∀ a b, P a b = P b a from fun a b => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hPT b) a]
  rw [Matrix.mul_assoc P, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvt,
    ← Matrix.mulVec_mulVec]
  exact hpsd.dotProduct_mulVec_nonneg (P.mulVec v)

private lemma matrix_sum_isHermitian {m α : Type*} [Fintype m] [DecidableEq m]
    (S : Finset α) (f : α → Matrix m m ℝ) (hf : ∀ a ∈ S, (f a).IsHermitian) :
    (∑ a ∈ S, f a).IsHermitian := by
  induction S using Finset.induction_on with
  | empty => simpa using Matrix.isHermitian_zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a S)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

private lemma matrix_sum_eig_nonneg {m α : Type*} [Fintype m] [DecidableEq m]
    (S : Finset α) (f : α → Matrix m m ℝ) (hf : ∀ a ∈ S, (f a).IsHermitian)
    (hnn : ∀ a (ha : a ∈ S) i, 0 ≤ (hf a ha).eigenvalues i)
    (hsum : (∑ a ∈ S, f a).IsHermitian) :
    ∀ i, 0 ≤ hsum.eigenvalues i := by
  intro i
  set v : m → ℝ := ⇑(hsum.eigenvectorBasis i)
  have hn1 : dotProduct v v = 1 := by
    have hnorm : ‖hsum.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hsum.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    rw [dotProduct]; simpa [v, Real.norm_eq_abs, sq_abs, sq] using hnorm
  have he : dotProduct v ((∑ a ∈ S, f a).mulVec v) = hsum.eigenvalues i := by
    rw [hsum.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← he, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun a ha => ?_
  have hps := matFun_posSemidef (f a) (hf a ha) (f := id) (hnn a ha)
  rw [matFun_id] at hps
  simpa [star_trivial] using hps.dotProduct_mulVec_nonneg v

private lemma ladder_pow_comm {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matrix (B → Bool) (B → Bool) ℝ) (hM : M * Lm B = Lm B * M) (r : ℕ) :
    (Lm B) ^ r * M = M * (Lm B) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc]

private lemma spinP_conj_ladder {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matrix (B → Bool) (B → Bool) ℝ)
    (hM_Lz : M * magMat = magMat * M) (hM_Lsq : Lsq B * M = M * Lsq B)
    (hM_Lm : M * Lm B = Lm B * M)
    (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    let U := (Real.sqrt (ladderCoeff k.val s.val))⁻¹ • ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩)
    spinP B k s * M * spinP B k s =
    U * (spinP B k ⟨0, by omega⟩ * M * spinP B k ⟨0, by omega⟩) * Uᵀ := by
  intro U
  obtain ⟨hU1, hU2⟩ := ladder_iso (B := B) k s
  have hP0 : spinP B k ⟨0, by omega⟩ * M = M * spinP B k ⟨0, by omega⟩ :=
    spinP_comm_of_comm hM_Lz hM_Lsq k ⟨0, by omega⟩
  have hU_comm : U * M = M * U := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc (Lm B) ^ s.val * spinP B k ⟨0, by omega⟩ * M
        = (Lm B) ^ s.val * (M * spinP B k ⟨0, by omega⟩) := by rw [Matrix.mul_assoc, hP0]
      _ = ((Lm B) ^ s.val * M) * spinP B k ⟨0, by omega⟩ := by rw [← Matrix.mul_assoc]
      _ = M * ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩) := by
          rw [ladder_pow_comm M hM_Lm s.val, Matrix.mul_assoc]
  have hP0_sq : spinP B k ⟨0, by omega⟩ * M = spinP B k ⟨0, by omega⟩ * M * spinP B k ⟨0, by omega⟩ := by
    calc spinP B k ⟨0, by omega⟩ * M
        = (spinP B k ⟨0, by omega⟩ * spinP B k ⟨0, by omega⟩) * M := by rw [spinP_mul_self]
      _ = spinP B k ⟨0, by omega⟩ * (spinP B k ⟨0, by omega⟩ * M) := by rw [Matrix.mul_assoc]
      _ = spinP B k ⟨0, by omega⟩ * (M * spinP B k ⟨0, by omega⟩) := by rw [hP0]
      _ = spinP B k ⟨0, by omega⟩ * M * spinP B k ⟨0, by omega⟩ := by rw [← Matrix.mul_assoc]
  calc spinP B k s * M * spinP B k s
      = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hU2]
    _ = U * (Uᵀ * (M * U)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Uᵀ * (U * M)) * Uᵀ := by rw [hU_comm]
    _ = U * ((Uᵀ * U) * M) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (spinP B k ⟨0, by omega⟩ * M) * Uᵀ := by rw [hU1]
    _ = U * (spinP B k ⟨0, by omega⟩ * M * spinP B k ⟨0, by omega⟩) * Uᵀ := by rw [← hP0_sq]

private lemma spinP_block_trace_eq {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matrix (B → Bool) (B → Bool) ℝ)
    (hM_Lz : M * magMat = magMat * M) (hM_Lsq : Lsq B * M = M * Lsq B)
    (hM_Lm : M * Lm B = Lm B * M)
    (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    (spinP B k s * M * spinP B k s).trace =
    (spinP B k ⟨0, by omega⟩ * M * spinP B k ⟨0, by omega⟩).trace := by
  rw [spinP_conj_ladder M hM_Lz hM_Lsq hM_Lm k s, Matrix.trace_mul_cycle,
    (ladder_iso (B := B) k s).1]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, spinP_mul_self]

private lemma spinP_top_pinch_ent {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : Matrix (B → Bool) (B → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : ρ.trace = 1)
    (hρ_Lz : ρ * magMat = magMat * ρ) (hρ_Lsq : Lsq B * ρ = ρ * Lsq B)
    (hρ_Lm : ρ * Lm B = Lm B * ρ) :
    let topBlk : Fin (Fintype.card B + 1) → Matrix (B → Bool) (B → Bool) ℝ :=
      fun k => (k.val + 1 : ℝ) • (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩)
    let p : Fin (Fintype.card B + 1) → ℝ := fun k => (spinQ B k * ρ).trace
    let ρtop := ∑ k : Fin (Fintype.card B + 1), topBlk k
    ∀ (htop_h : ρtop.IsHermitian),
      negEnt ρtop htop_h ≤ negEnt ρ hρ + Real.log ((Fintype.card B : ℝ) + 1) := by
  intro topBlk p ρtop htop_h
  have hP_comm : ∀ k s, spinP B k s * ρ = ρ * spinP B k s := fun k s =>
    spinP_comm_of_comm hρ_Lz hρ_Lsq k s
  have hblk_h : ∀ k (s : Fin (k.val + 1)), (spinP B k s * ρ * spinP B k s).IsHermitian :=
    fun k s => proj_conj_isHermitian ρ (spinP B k s) hρ (spinP_isHermitian k s)
  have hblk_nn : ∀ k (s : Fin (k.val + 1)) i, 0 ≤ (hblk_h k s).eigenvalues i :=
    fun k s => proj_conj_eig_nonneg ρ (spinP B k s) hρ hnn (spinP_isHermitian k s) (hblk_h k s)
  have hblk_tr_nn : ∀ k (s : Fin (k.val + 1)), 0 ≤ (spinP B k s * ρ * spinP B k s).trace := by
    intro k s
    have htr_eq : (spinP B k s * ρ * spinP B k s).trace = ∑ i, (hblk_h k s).eigenvalues i := by
      have := matFun_trace _ (hblk_h k s) id; rwa [matFun_id] at this
    rw [htr_eq]; exact Finset.sum_nonneg fun i _ => hblk_nn k s i
  have htop_blk_h : ∀ k, (topBlk k).IsHermitian :=
    fun k => isHermitian_smul_real (k.val + 1 : ℝ) (hblk_h k ⟨0, by omega⟩)
  have htop_blk_nn : ∀ k i, 0 ≤ (htop_blk_h k).eigenvalues i :=
    fun k => smul_eig_nonneg (by positivity) (hblk_h k ⟨0, by omega⟩)
      (hblk_nn k ⟨0, by omega⟩) (htop_blk_h k)
  have hp_eq : ∀ k : Fin (Fintype.card B + 1),
      p k = (k.val + 1 : ℝ) * (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩).trace := by
    intro k; dsimp only [p]
    rw [← spinQ_eq_sum_spinP k, Finset.sum_mul, Matrix.trace_sum]
    have ht : ∀ s : Fin (k.val + 1),
        (spinP B k s * ρ).trace = (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩).trace := by
      intro s
      rw [← spinP_block_trace_eq ρ hρ_Lz hρ_Lsq hρ_Lm k s, Matrix.trace_mul_cycle, spinP_mul_self]
    simp_rw [ht, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hp_nn : ∀ k, 0 ≤ p k := fun k => by
    rw [hp_eq k]; exact mul_nonneg (by positivity) (hblk_tr_nn k ⟨0, by omega⟩)
  have hp_sum : ∑ k, p k = 1 := by
    dsimp only [p]; rw [← Matrix.trace_sum, ← Finset.sum_mul, spinQ_sum, one_mul, htr]
  have htop_tr : ∀ k, (topBlk k).trace = p k := fun k => by
    simp only [topBlk, Matrix.trace_smul, smul_eq_mul, hp_eq k]
  have htop_orth : ∀ k₁ k₂ : Fin (Fintype.card B + 1), k₁ ≠ k₂ → topBlk k₁ * topBlk k₂ = 0 := by
    intro k₁ k₂ hne
    simp only [topBlk, Matrix.smul_mul, Matrix.mul_smul]
    rw [Matrix.mul_assoc (spinP B k₁ _ * ρ), ← Matrix.mul_assoc (spinP B k₁ _),
      ← Matrix.mul_assoc (spinP B k₁ _), spinP_mul_ne (Or.inl hne),
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, smul_zero, smul_zero]
  have hρtop_nn : ∀ i, 0 ≤ htop_h.eigenvalues i :=
    matrix_sum_eig_nonneg univ topBlk (fun k _ => htop_blk_h k) (fun k _ => htop_blk_nn k) htop_h
  have hρtop_tr : ρtop.trace = 1 := by
    rw [show ρtop = ∑ k, topBlk k from rfl, Matrix.trace_sum]
    simp_rw [htop_tr]; exact hp_sum
  have h1 := negEnt_orth_sum ρtop htop_h hρtop_nn hρtop_tr topBlk htop_blk_h htop_blk_nn
    (fun k => by rw [htop_tr k, ← hp_sum]; exact Finset.single_le_sum (fun j _ => hp_nn j) (mem_univ k))
    htop_orth rfl
  have h2 : ∑ k : Fin (Fintype.card B + 1), negEnt (topBlk k) (htop_blk_h k) =
      (∑ k : Fin (Fintype.card B + 1), (k.val + 1 : ℝ) *
        negEnt (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩) (hblk_h k ⟨0, by omega⟩)) +
      ∑ k : Fin (Fintype.card B + 1), p k * Real.log (k.val + 1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs := negEnt_smul (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩)
      (hblk_h k ⟨0, by omega⟩) (show (0 : ℝ) < (k.val : ℝ) + 1 by positivity)
      (hblk_nn k ⟨0, by omega⟩) (htop_blk_h k)
    rw [← hp_eq k] at hs
    exact hs
  let Bpair : (Σ k : Fin (Fintype.card B + 1), Fin (k.val + 1)) → Matrix (B → Bool) (B → Bool) ℝ :=
    fun ks => spinP B ks.1 ks.2 * ρ * spinP B ks.1 ks.2
  have hBp_sum : ∑ ks, Bpair ks = ρ := by
    rw [Fintype.sum_sigma]
    calc ∑ k, ∑ s : Fin (k.val + 1), spinP B k s * ρ * spinP B k s
        = ∑ k, ∑ s : Fin (k.val + 1), spinP B k s * ρ :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by
            rw [hP_comm, Matrix.mul_assoc, spinP_mul_self, ← hP_comm]
      _ = (∑ k, ∑ s : Fin (k.val + 1), spinP B k s) * ρ := by simp_rw [← Finset.sum_mul]
      _ = ρ := by rw [spinP_sum, one_mul]
  have hBp_orth : ∀ ks₁ ks₂, ks₁ ≠ ks₂ → Bpair ks₁ * Bpair ks₂ = 0 := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hne
    have hor : k₁ ≠ k₂ ∨ (k₁ = k₂ ∧ s₁.val ≠ s₂.val) := by
      by_cases hk : k₁ = k₂
      · subst hk; exact Or.inr ⟨rfl, fun hs => hne (by congr 1; exact Fin.ext hs)⟩
      · exact Or.inl hk
    simp only [Bpair]
    rw [Matrix.mul_assoc (spinP B k₁ s₁ * ρ), ← Matrix.mul_assoc (spinP B k₁ s₁),
      ← Matrix.mul_assoc (spinP B k₁ s₁), spinP_mul_ne hor,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  have hBp_le1 : ∀ ks, (Bpair ks).trace ≤ 1 := fun ks => by
    have hps : ∑ ks', (Bpair ks').trace = 1 := by rw [← Matrix.trace_sum, hBp_sum, htr]
    rw [← hps]
    exact Finset.single_le_sum (fun ks' _ => hblk_tr_nn ks'.1 ks'.2) (mem_univ ks)
  have h3 : negEnt ρ hρ =
      ∑ k : Fin (Fintype.card B + 1), (k.val + 1 : ℝ) *
        negEnt (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩) (hblk_h k ⟨0, by omega⟩) := by
    have hor := negEnt_orth_sum ρ hρ hnn htr Bpair
      (fun ks => hblk_h ks.1 ks.2) (fun ks => hblk_nn ks.1 ks.2) hBp_le1 hBp_orth hBp_sum
    rw [hor, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiso : ∀ s : Fin (k.val + 1),
        negEnt (spinP B k s * ρ * spinP B k s) (hblk_h k s) =
        negEnt (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩) (hblk_h k ⟨0, by omega⟩) := by
      intro s
      set U := (Real.sqrt (ladderCoeff k.val s.val))⁻¹ • ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩)
      exact negEnt_iso_eq
        (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩)
        (spinP B k s * ρ * spinP B k s)
        (spinP B k ⟨0, by omega⟩) U
        (hblk_h k ⟨0, by omega⟩) (hblk_h k s)
        (hblk_nn k ⟨0, by omega⟩) (hblk_nn k s)
        (hBp_le1 ⟨k, ⟨0, by omega⟩⟩) (hBp_le1 ⟨k, s⟩)
        (ladder_iso (B := B) k s).1
        (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, spinP_mul_self])
        (by rw [Matrix.mul_assoc, spinP_mul_self])
        (spinP_conj_ladder ρ hρ_Lz hρ_Lsq hρ_Lm k s)
    rw [Finset.sum_congr rfl fun s _ => hiso s, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; rfl
  have hlog_bd : ∑ k : Fin (Fintype.card B + 1), p k * Real.log (k.val + 1 : ℝ) ≤
      Real.log ((Fintype.card B : ℝ) + 1) := by
    calc ∑ k : Fin (Fintype.card B + 1), p k * Real.log (k.val + 1 : ℝ)
        ≤ ∑ k : Fin (Fintype.card B + 1), p k * Real.log ((Fintype.card B : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast (show k.val + 1 ≤ Fintype.card B + 1 by omega)))
            (hp_nn k)
      _ = (∑ k, p k) * Real.log ((Fintype.card B : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
      _ = Real.log ((Fintype.card B : ℝ) + 1) := by rw [hp_sum, one_mul]
  linarith

private lemma negEnt_eq_of_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    negEnt A hA = negEnt B hB := by
  subst hAB; rfl

private lemma negEnt_add_orth {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A B : Matrix m m ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAnn : ∀ i, 0 ≤ hA.eigenvalues i) (hBnn : ∀ i, 0 ≤ hB.eigenvalues i)
    (hAtr : A.trace ≤ 1) (hBtr : B.trace ≤ 1)
    (hAB : A * B = 0) (hABtr : A.trace + B.trace = 1) (hS : (A + B).IsHermitian)
    (hSnn : ∀ i, 0 ≤ hS.eigenvalues i) :
    negEnt (A + B) hS = negEnt A hA + negEnt B hB := by
  let pair : Bool → Matrix m m ℝ := fun b => match b with | true => A | false => B
  have hpair_h : ∀ b, (pair b).IsHermitian := fun b => match b with | true => hA | false => hB
  have hpair_nn : ∀ b i, 0 ≤ (hpair_h b).eigenvalues i := fun b => match b with | true => hAnn | false => hBnn
  have hpair_tr : ∀ b, (pair b).trace ≤ 1 := fun b => match b with | true => hAtr | false => hBtr
  have hBA : B * A = 0 := by
    have ht0 : (A * B)ᵀ = 0 := by rw [hAB, transpose_zero]
    rw [transpose_mul,
      show Bᵀ = B by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB,
      show Aᵀ = A by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA] at ht0
    exact ht0
  have hpair_orth : ∀ b₁ b₂, b₁ ≠ b₂ → pair b₁ * pair b₂ = 0 := fun b₁ b₂ hne => by
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact hBA
    · exact hAB
    · exact (hne rfl).elim
  have hsum : ∑ b : Bool, pair b = A + B := by rw [Fintype.sum_bool]
  have hsp := negEnt_orth_sum (A + B) hS hSnn (by rw [Matrix.trace_add]; exact hABtr)
    pair hpair_h hpair_nn hpair_tr hpair_orth hsum
  rw [hsp, Fintype.sum_bool]

/-- Highest-weight block-spin tail bound via `ρ_top` and the Gibbs variational principle. -/
theorem block_mag_tail_gibbs {B : Type*} [Fintype B] [DecidableEq B]
    (ρ H : Matrix (B → Bool) (B → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : ρ.trace = 1) (hH : H.IsHermitian)
    (hρ_Lz : ρ * magMat = magMat * ρ) (hρ_Lsq : Lsq B * ρ = ρ * Lsq B)
    (hρ_Lp : ρ * Lp B = Lp B * ρ) (hρ_Lm : ρ * Lm B = Lm B * ρ)
    (hH_Lz : H * magMat = magMat * H) (hH_Lsq : Lsq B * H = H * Lsq B)
    (hH_Lp : H * Lp B = Lp B * H) (hH_Lm : H * Lm B = Lm B * H)
    {β h η δ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hδ : 0 < δ) :
    let p : Fin (Fintype.card B + 1) → ℝ := fun k => (spinQ B k * ρ).trace
    let E : Finset (Fin (Fintype.card B + 1)) :=
      univ.filter fun k => (Fintype.card B : ℝ) * (η + δ) < (k.val : ℝ)
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    ρ.trace = 1 ∧
    ((Lsq B * ρ).trace = ∑ k, ((k.val : ℝ) * (k.val + 2) / 4) * p k) ∧
    (∑ k ∈ E, p k) * (h * (η + δ) -
      (Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace -
       Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ)) ≤
    (negEnt ρ hρ + β * (ρ * H).trace + Real.log (NormedSpace.exp ((-β) • H)).trace) /
      (Fintype.card B : ℝ) +
    (Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2) / (Fintype.card B : ℝ) := by
  intro p E
  have hP_comm_H : ∀ k s, spinP B k s * H = H * spinP B k s := fun k s =>
    spinP_comm_of_comm hH_Lz hH_Lsq k s
  have hP_sym : ∀ k s, (spinP B k s)ᵀ = spinP B k s := fun k s => by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using spinP_isHermitian (B := B) k s
  have hρH_Lz : (ρ * H) * magMat = magMat * (ρ * H) := by
    rw [Matrix.mul_assoc, hH_Lz, ← Matrix.mul_assoc, hρ_Lz, Matrix.mul_assoc]
  have hρH_Lsq : Lsq B * (ρ * H) = (ρ * H) * Lsq B := by
    rw [← Matrix.mul_assoc, hρ_Lsq, Matrix.mul_assoc, hH_Lsq, ← Matrix.mul_assoc]
  have hρH_Lm : (ρ * H) * Lm B = Lm B * (ρ * H) := by
    rw [Matrix.mul_assoc, hH_Lm, ← Matrix.mul_assoc, hρ_Lm, Matrix.mul_assoc]
  have hblk_h : ∀ k (s : Fin (k.val + 1)), (spinP B k s * ρ * spinP B k s).IsHermitian :=
    fun k s => proj_conj_isHermitian ρ (spinP B k s) hρ (spinP_isHermitian k s)
  have hblk_nn : ∀ k (s : Fin (k.val + 1)) i, 0 ≤ (hblk_h k s).eigenvalues i :=
    fun k s => proj_conj_eig_nonneg ρ (spinP B k s) hρ hnn (spinP_isHermitian k s) (hblk_h k s)
  have hblk_tr_nn : ∀ k (s : Fin (k.val + 1)), 0 ≤ (spinP B k s * ρ * spinP B k s).trace := by
    intro k s
    have htr_eq : (spinP B k s * ρ * spinP B k s).trace = ∑ i, (hblk_h k s).eigenvalues i := by
      have := matFun_trace _ (hblk_h k s) id; rwa [matFun_id] at this
    rw [htr_eq]; exact Finset.sum_nonneg fun i _ => hblk_nn k s i
  have hp_eq : ∀ k : Fin (Fintype.card B + 1),
      p k = (k.val + 1 : ℝ) * (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩).trace := by
    intro k; dsimp only [p]
    rw [← spinQ_eq_sum_spinP k, Finset.sum_mul, Matrix.trace_sum]
    have ht : ∀ s : Fin (k.val + 1),
        (spinP B k s * ρ).trace = (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩).trace := by
      intro s
      rw [← spinP_block_trace_eq ρ hρ_Lz hρ_Lsq hρ_Lm k s, Matrix.trace_mul_cycle, spinP_mul_self]
    simp_rw [ht, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hp_nn : ∀ k, 0 ≤ p k := fun k => by
    rw [hp_eq k]; exact mul_nonneg (by positivity) (hblk_tr_nn k ⟨0, by omega⟩)
  have hp_sum : ∑ k, p k = 1 := by
    dsimp only [p]; rw [← Matrix.trace_sum, ← Finset.sum_mul, spinQ_sum, one_mul, htr]
  have hLsq_tr : (Lsq B * ρ).trace = ∑ k, ((k.val : ℝ) * (k.val + 2) / 4) * p k := by
    calc (Lsq B * ρ).trace
        = ((Lsq B * ∑ k, spinQ B k) * ρ).trace := by rw [spinQ_sum, mul_one]
      _ = ∑ k, ((Lsq B * spinQ B k) * ρ).trace := by
          rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
      _ = ∑ k, ((k.val : ℝ) * (k.val + 2) / 4) * p k :=
          Finset.sum_congr rfl fun k _ => by
            rw [Lsq_mul_spinQ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨hp_nn, hp_sum, htr, hLsq_tr, ?_⟩
  let topBlk : Fin (Fintype.card B + 1) → Matrix (B → Bool) (B → Bool) ℝ :=
    fun k => (k.val + 1 : ℝ) • (spinP B k ⟨0, by omega⟩ * ρ * spinP B k ⟨0, by omega⟩)
  have htop_blk_h : ∀ k, (topBlk k).IsHermitian :=
    fun k => isHermitian_smul_real (k.val + 1 : ℝ) (hblk_h k ⟨0, by omega⟩)
  have htop_blk_nn : ∀ k i, 0 ≤ (htop_blk_h k).eigenvalues i :=
    fun k => smul_eig_nonneg (by positivity) (hblk_h k ⟨0, by omega⟩)
      (hblk_nn k ⟨0, by omega⟩) (htop_blk_h k)
  set pE : ℝ := ∑ k ∈ E, p k
  set pEc : ℝ := ∑ k ∈ Eᶜ, p k
  have hpE_add : pE + pEc = 1 := by
    have := Finset.sum_add_sum_compl E p; linarith
  have hpE_nn : 0 ≤ pE := Finset.sum_nonneg fun k _ => hp_nn k
  have hpEc_nn : 0 ≤ pEc := Finset.sum_nonneg fun k _ => hp_nn k
  have hRHS_nn : 0 ≤ (negEnt ρ hρ + β * (ρ * H).trace +
      Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ) +
      (Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2) / (Fintype.card B : ℝ) := by
    have hgv0 := gibbs_var ρ hρ hnn htr ((-β) • H) (isHermitian_smul_real (-β) hH)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hgv0
    have hl1 : 0 ≤ Real.log ((Fintype.card B : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card B)])
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact add_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _))
      (div_nonneg (add_nonneg hl1 hl2) (Nat.cast_nonneg _))
  by_cases hE0 : pE = 0
  · rw [hE0, zero_mul]; exact hRHS_nn
  have hE_pos : 0 < pE := lt_of_le_of_ne hpE_nn (Ne.symm hE0)
  have hcard_pos : (0 : ℝ) < Fintype.card B := by
    by_contra h0; push Not at h0
    have hc0 : Fintype.card B = 0 := by exact_mod_cast (le_antisymm h0 (Nat.cast_nonneg _))
    have he : E = ∅ := by
      ext k; simp only [E, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hk := k.isLt; have hk0 : k.val = 0 := by omega
      rw [hk0, hc0]; simp
    have h0' : pE = 0 := by dsimp only [pE]; rw [he, Finset.sum_empty]
    exact hE0 h0'
  let SE := ∑ k ∈ E, topBlk k
  let SEc := ∑ k ∈ Eᶜ, topBlk k
  let ρtop := ∑ k : Fin (Fintype.card B + 1), topBlk k
  have hρtop_eq : ρtop = SE + SEc := by
    have hdisj : Disjoint E Eᶜ := disjoint_compl_right
    rw [show SE + SEc = (∑ k ∈ E, topBlk k) + ∑ k ∈ Eᶜ, topBlk k from rfl,
      ← Finset.sum_union hdisj, Finset.union_compl]
  have htop_orth : ∀ k₁ k₂ : Fin (Fintype.card B + 1), k₁ ≠ k₂ → topBlk k₁ * topBlk k₂ = 0 := by
    intro k₁ k₂ hne
    simp only [topBlk, Matrix.smul_mul, Matrix.mul_smul]
    rw [Matrix.mul_assoc (spinP B k₁ _ * ρ), ← Matrix.mul_assoc (spinP B k₁ _),
      ← Matrix.mul_assoc (spinP B k₁ _), spinP_mul_ne (Or.inl hne),
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, smul_zero, smul_zero]
  have htop_sum_tr : ∀ S : Finset (Fin (Fintype.card B + 1)),
      (∑ k ∈ S, topBlk k).trace = ∑ k ∈ S, p k := fun S => by
    rw [Matrix.trace_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [topBlk, Matrix.trace_smul, smul_eq_mul, hp_eq k]
  have htop_sum_H : ∀ S : Finset (Fin (Fintype.card B + 1)),
      ((∑ k ∈ S, topBlk k) * H).trace = ∑ k ∈ S, (spinQ B k * ρ * H).trace := by
    intro S; rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← spinQ_eq_sum_spinP k, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ s : Fin (k.val + 1),
        (spinP B k s * ρ * H).trace =
        (spinP B k ⟨0, by omega⟩ * ρ * H * spinP B k ⟨0, by omega⟩).trace := by
      intro s
      rw [Matrix.mul_assoc (spinP B k ⟨0, by omega⟩) ρ H,
        ← spinP_block_trace_eq (ρ * H) hρH_Lz hρH_Lsq hρH_Lm k s,
        Matrix.mul_assoc (spinP B k s) (ρ * H) (spinP B k s),
        Matrix.trace_mul_comm (spinP B k s),
        Matrix.mul_assoc (ρ * H) (spinP B k s) (spinP B k s), spinP_mul_self,
        Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc H,
        Matrix.trace_mul_comm (H * spinP B k s) ρ]
    simp_rw [hterm, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [topBlk, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [Matrix.mul_assoc (spinP B k _ * ρ), hP_comm_H k ⟨0, by omega⟩, ← Matrix.mul_assoc]
  have htop_H_eq : (SE * H).trace + (SEc * H).trace = (ρ * H).trace := by
    rw [htop_sum_H E, htop_sum_H Eᶜ, Finset.sum_add_sum_compl E,
      ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, spinQ_sum, one_mul]
  have htop_SE_mag : (SE * ((2 * h) • magMat)).trace ≥ pE * h * (Fintype.card B : ℝ) * (η + δ) := by
    have hmag_eq : (SE * ((2 * h) • magMat)).trace = ∑ k ∈ E, h * (k.val : ℝ) * p k := by
      simp only [SE, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [topBlk, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hmag_r : spinP B k ⟨0, by omega⟩ * magMat =
          ((k.val : ℝ) / 2) • spinP B k ⟨0, by omega⟩ := by
        have ht := congrArg Matrix.transpose (magMat_mul_spinP (B := B) k ⟨0, by omega⟩)
        simp only [transpose_mul, hP_sym, magMat_symm, transpose_smul] at ht
        simpa using ht
      rw [Matrix.mul_assoc, hmag_r, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hp_eq k]
      ring
    rw [hmag_eq]
    calc ∑ k ∈ E, h * (k.val : ℝ) * p k
        ≥ ∑ k ∈ E, h * ((Fintype.card B : ℝ) * (η + δ)) * p k :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2.le hh.le) (hp_nn k)
      _ = (∑ k ∈ E, p k) * (h * ((Fintype.card B : ℝ) * (η + δ))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = pE * h * (Fintype.card B : ℝ) * (η + δ) := by ring
  have hSE_h : SE.IsHermitian := matrix_sum_isHermitian E topBlk fun k _ => htop_blk_h k
  have hSEc_h : SEc.IsHermitian := matrix_sum_isHermitian Eᶜ topBlk fun k _ => htop_blk_h k
  have hρtop_h : ρtop.IsHermitian := matrix_sum_isHermitian univ topBlk fun k _ => htop_blk_h k
  have hSE_nn : ∀ i, 0 ≤ hSE_h.eigenvalues i :=
    matrix_sum_eig_nonneg E topBlk (fun k _ => htop_blk_h k) (fun k _ => htop_blk_nn k) hSE_h
  have hSEc_nn : ∀ i, 0 ≤ hSEc_h.eigenvalues i :=
    matrix_sum_eig_nonneg Eᶜ topBlk (fun k _ => htop_blk_h k) (fun k _ => htop_blk_nn k) hSEc_h
  have hρtop_nn : ∀ i, 0 ≤ hρtop_h.eigenvalues i :=
    matrix_sum_eig_nonneg univ topBlk (fun k _ => htop_blk_h k) (fun k _ => htop_blk_nn k) hρtop_h
  have hρtop_tr : ρtop.trace = 1 := by
    rw [hρtop_eq, Matrix.trace_add, htop_sum_tr E, htop_sum_tr Eᶜ,
      Finset.sum_add_sum_compl E, hp_sum]
  have hρtop_ent : negEnt ρtop hρtop_h ≤ negEnt ρ hρ + Real.log ((Fintype.card B : ℝ) + 1) :=
    spinP_top_pinch_ent ρ hρ hnn htr hρ_Lz hρ_Lsq hρ_Lm hρtop_h
  have hSE_orth : SE * SEc = 0 := by
    simp only [SE, SEc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ?_
    exact htop_orth k₂ k₁ (fun he => (Finset.mem_compl.mp hk₁) (he.symm ▸ hk₂))
  have hρtop_split_ent : negEnt ρtop hρtop_h = negEnt SE hSE_h + negEnt SEc hSEc_h := by
    have hadd_h : (SE + SEc).IsHermitian := hρtop_eq ▸ hρtop_h
    have hadd_nn : ∀ i, 0 ≤ hadd_h.eigenvalues i := fun i => by
      have := hρtop_nn i; simp_rw [hρtop_eq] at this; exact this
    have heq : negEnt ρtop hρtop_h = negEnt (SE + SEc) hadd_h :=
      negEnt_eq_of_eq hρtop_eq hρtop_h hadd_h
    rw [heq]
    exact negEnt_add_orth SE SEc hSE_h hSEc_h hSE_nn hSEc_nn
      (by rw [htop_sum_tr E]; linarith) (by rw [htop_sum_tr Eᶜ]; linarith)
      hSE_orth (by rw [htop_sum_tr E, htop_sum_tr Eᶜ, Finset.sum_add_sum_compl E, hp_sum])
      hadd_h hadd_nn
  have hgvE : (SE * ((2 * h) • magMat - β • H)).trace ≤
      pE * Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace + negEnt SE hSE_h -
      pE * Real.log pE := by
    let ρE := pE⁻¹ • SE
    have hρE_h : ρE.IsHermitian := isHermitian_smul_real pE⁻¹ hSE_h
    have hρE_nn : ∀ i, 0 ≤ hρE_h.eigenvalues i :=
      smul_eig_nonneg (inv_nonneg.mpr hE_pos.le) hSE_h hSE_nn hρE_h
    have hρE_tr : ρE.trace = 1 := by
      rw [show ρE = pE⁻¹ • SE from rfl, Matrix.trace_smul, smul_eq_mul, htop_sum_tr E,
        inv_mul_cancel₀ hE_pos.ne']
    have hA_h : ((-β) • H + (2 * h) • magMat).IsHermitian :=
      (isHermitian_smul_real (-β) hH).add
        (isHermitian_smul_real (2 * h) (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, magMat_symm]))
    have hgv := gibbs_var ρE hρE_h hρE_nn hρE_tr ((-β) • H + (2 * h) • magMat) hA_h
    have heqA : (-β) • H + (2 * h) • magMat = (2 * h) • magMat - β • H := by
      rw [sub_eq_add_neg, add_comm, neg_smul]
    have hne := negEnt_smul SE hSE_h (inv_pos.mpr hE_pos) hSE_nn hρE_h
    rw [htop_sum_tr E, Real.log_inv] at hne
    rw [heqA] at hgv
    simp only [ρE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hgv
    have hm := mul_le_mul_of_nonneg_left hgv hE_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul] at hm
    have hm2 : pE * negEnt ρE hρE_h = negEnt SE hSE_h - pE * Real.log pE := by
      rw [hne]; field_simp; ring
    have hgvE_eq : (SE * ((2 * h) • magMat - β • H)).trace = (SE * ((-β) • H + (2 * h) • magMat)).trace := by
      rw [heqA]
    rw [← heqA] at hm
    rw [hgvE_eq]; linarith
  have hmain : pE * h * (Fintype.card B : ℝ) * (η + δ) - β * (ρ * H).trace ≤
      pE * Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace +
      pEc * Real.log (NormedSpace.exp ((-β) • H)).trace +
      negEnt ρtop hρtop_h + Real.log 2 := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htop_SE_mag
    rw [mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hgvE
    by_cases hEc0 : pEc = 0
    · have hpE1 : pE = 1 := by linarith
      have hSEc0 : SEc = 0 := by
        have hsum0 : ∑ i, hSEc_h.eigenvalues i = 0 := by
          have := matFun_trace SEc hSEc_h id; rw [matFun_id, htop_sum_tr Eᶜ] at this
          exact this.symm.trans hEc0
        have hall0' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hSEc_nn i)).mp hsum0
        have := matFun_id SEc hSEc_h; rw [matFun_apply_eq] at this
        rw [← this, show (diagonal fun i => id (hSEc_h.eigenvalues i)) = 0 by
          ext i j; simp [Matrix.diagonal_apply]; intro hij; subst hij; exact hall0' i (mem_univ i)]
        simp
      have hne_SE : negEnt ρtop hρtop_h = negEnt SE hSE_h := by
        rw [hρtop_split_ent, show negEnt SEc hSEc_h = 0 by
          unfold negEnt; rw [matFun_trace]
          have hsum0 : ∑ i, hSEc_h.eigenvalues i = 0 := by
            have := matFun_trace SEc hSEc_h id; rw [matFun_id, htop_sum_tr Eᶜ] at this
            exact this.symm.trans hEc0
          have hall0' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hSEc_nn i)).mp hsum0
          exact Finset.sum_eq_zero fun i _ => by rw [hall0' i (mem_univ i), xlogx_zero], add_zero]
      rw [hpE1, one_mul, Real.log_one, mul_zero, sub_zero] at hgvE
      have hSEH : (SE * H).trace = (ρ * H).trace := by
        rw [← htop_H_eq, hSEc0, Matrix.zero_mul, Matrix.trace_zero, add_zero]
      have hβH : β * (SE * H).trace = β * (ρ * H).trace := by rw [hSEH]
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [hpE1] at htop_SE_mag
      rw [hpE1, hEc0, one_mul, zero_mul, add_zero]
      linarith
    · have hEc_pos : 0 < pEc := lt_of_le_of_ne hpEc_nn (Ne.symm hEc0)
      have hpE_lt : pE < 1 := by linarith
      have hgvEc : -β * (SEc * H).trace ≤
          pEc * Real.log (NormedSpace.exp ((-β) • H)).trace + negEnt SEc hSEc_h -
          pEc * Real.log pEc := by
        let ρEc := pEc⁻¹ • SEc
        have hρEc_h : ρEc.IsHermitian := isHermitian_smul_real pEc⁻¹ hSEc_h
        have hρEc_nn : ∀ i, 0 ≤ hρEc_h.eigenvalues i :=
          smul_eig_nonneg (inv_nonneg.mpr hEc_pos.le) hSEc_h hSEc_nn hρEc_h
        have hρEc_tr : ρEc.trace = 1 := by
          rw [show ρEc = pEc⁻¹ • SEc from rfl, Matrix.trace_smul, smul_eq_mul, htop_sum_tr Eᶜ,
            inv_mul_cancel₀ hEc_pos.ne']
        have hgv := gibbs_var ρEc hρEc_h hρEc_nn hρEc_tr ((-β) • H) (isHermitian_smul_real (-β) hH)
        have hne := negEnt_smul SEc hSEc_h (inv_pos.mpr hEc_pos) hSEc_nn hρEc_h
        rw [htop_sum_tr Eᶜ, Real.log_inv] at hne
        simp only [ρEc, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hgv
        have hm := mul_le_mul_of_nonneg_left hgv hEc_pos.le
        have hm2 : pEc * negEnt ρEc hρEc_h = negEnt SEc hSEc_h - pEc * Real.log pEc := by
          rw [hne]; field_simp; ring
        have hlhs : pEc * (pEc⁻¹ * (-β * (SEc * H).trace)) = -β * (SEc * H).trace := by
          field_simp
        linarith
      have hbin := binary_entropy_le_log_two hE_pos hpE_lt
      rw [show 1 - pE = pEc by linarith] at hbin
      have hβH : β * (SE * H).trace + β * (SEc * H).trace = β * (ρ * H).trace := by
        rw [← mul_add, htop_H_eq]
      linarith
  have hdiv : pE * (h * (η + δ) -
      (Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace -
       Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ)) ≤
      (negEnt ρ hρ + β * (ρ * H).trace + Real.log (NormedSpace.exp ((-β) • H)).trace) /
        (Fintype.card B : ℝ) +
      (Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2) / (Fintype.card B : ℝ) := by
    have : (Fintype.card B : ℝ) * (pE * (h * (η + δ) -
        (Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace -
         Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ))) ≤
        (Fintype.card B : ℝ) * ((negEnt ρ hρ + β * (ρ * H).trace +
          Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ) +
        (Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2) / (Fintype.card B : ℝ)) := by
      have hne := hcard_pos.ne'
      have hL : (Fintype.card B : ℝ) * (pE * (h * (η + δ) -
          (Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace -
           Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ))) =
          pE * h * (Fintype.card B : ℝ) * (η + δ) -
          pE * (Real.log (NormedSpace.exp ((-β) • H + (2 * h) • magMat)).trace -
                Real.log (NormedSpace.exp ((-β) • H)).trace) := by field_simp
      have hR : (Fintype.card B : ℝ) * ((negEnt ρ hρ + β * (ρ * H).trace +
            Real.log (NormedSpace.exp ((-β) • H)).trace) / (Fintype.card B : ℝ) +
          (Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2) / (Fintype.card B : ℝ)) =
          negEnt ρ hρ + β * (ρ * H).trace + Real.log (NormedSpace.exp ((-β) • H)).trace +
          Real.log ((Fintype.card B : ℝ) + 1) + Real.log 2 := by field_simp; ring
      rw [hL, hR]
      have hpEc_eq : pEc = 1 - pE := by linarith
      rw [hpEc_eq] at hmain
      linarith
    exact le_of_mul_le_mul_left this hcard_pos
  exact hdiv

end PinchTail

end FerroODCM
end
