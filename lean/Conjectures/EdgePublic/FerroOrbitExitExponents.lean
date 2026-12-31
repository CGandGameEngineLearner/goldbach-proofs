import Mathlib

section
namespace FSM
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Mat (n : Type) := Matrix n n ℝ

def sprod (A : ℕ → Mat n) (m : ℕ) : Mat n := ((List.range m).map A).prod

lemma sprod_succ (A : ℕ → Mat n) (m : ℕ) : sprod A (m+1) = sprod A m * A m := by
  simp [sprod, List.range_succ]

lemma sprod_pair (A : ℕ → Mat n) (m : ℕ) :
    sprod A (2*m) = sprod (fun j => A (2*j) * A (2*j+1)) m := by
  induction m with
  | zero => simp [sprod]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, sprod_succ, sprod_succ, ih, sprod_succ, mul_assoc]

lemma prod_pair (f : ℕ → ℝ) (m : ℕ) :
    ∏ i ∈ Finset.range (2*m), f i = ∏ j ∈ Finset.range m, (f (2*j) * f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, mul_assoc]

lemma psd_tm (A : Mat n) : (Aᵀ * A).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self A

lemma psd_tr_pow (A : Mat n) (m : ℕ) : 0 ≤ trace ((Aᵀ * A)^m) :=
  ((psd_tm A).pow m).trace_nonneg

lemma trace_cs (A B : Mat n) :
    (trace (A * B))^2 ≤ trace (Aᵀ * A) * trace (Bᵀ * B) := by
  have h1 : trace (A * B) = ∑ p : n × n, A p.1 p.2 * B p.2 p.1 := by
    simp [trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : trace (Aᵀ * A) = ∑ p : n × n, (A p.1 p.2)^2 := by
    simp only [trace, Matrix.mul_apply, Fintype.sum_prod_type, diag_apply, transpose_apply]
    rw [Finset.sum_comm]
    simp only [sq]
  have h3 : trace (Bᵀ * B) = ∑ p : n × n, (B p.2 p.1)^2 := by
    simp only [trace, Matrix.mul_apply, Fintype.sum_prod_type, diag_apply, transpose_apply]
    simp only [sq]
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma trace_pow_comm (A B : Mat n) (m : ℕ) : trace ((A*B)^m) = trace ((B*A)^m) := by
  cases m with
  | zero => simp
  | succ m =>
    have h : ∀ m : ℕ, (A*B)^(m+1) = A * ((B*A)^m * B) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [mul_assoc]
    rw [h, trace_mul_comm, mul_assoc, ← pow_succ]

lemma sprod_alt (P Q : Mat n) (m : ℕ) :
    sprod (fun i => if i % 2 = 0 then P else Q) (2*m) = (P*Q)^m := by
  rw [sprod_pair]
  have h : (fun j => (if (2*j) % 2 = 0 then P else Q) * (if (2*j+1) % 2 = 0 then P else Q)) =
      fun _ => P*Q := by
    funext j
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [h]
  simp [sprod]

theorem holder (k : ℕ) : ∀ A : ℕ → Mat n,
    |trace (sprod A (2^(k+1)))|^(2^(k+1)) ≤
      ∏ i ∈ Finset.range (2^(k+1)), trace (((A i)ᵀ * A i)^(2^k)) := by
  induction k with
  | zero =>
    intro A
    have h : sprod A (2^(0+1)) = A 0 * A 1 := by simp [sprod, List.range_succ]
    rw [h]
    simpa [Finset.prod_range_succ] using trace_cs (A 0) (A 1)
  | succ k ih =>
    intro A
    have step : ∀ X Y : Mat n, (trace (((X*Y)ᵀ * (X*Y))^(2^k)))^2 ≤
        trace ((Xᵀ*X)^(2^(k+1))) * trace ((Yᵀ*Y)^(2^(k+1))) := by
      intro X Y
      let P := Xᵀ*X
      let Q := Y*Yᵀ
      have e1 : trace (((X*Y)ᵀ * (X*Y))^(2^k)) = trace ((P*Q)^(2^k)) := by
        rw [show (X*Y)ᵀ * (X*Y) = Yᵀ * (P * Y) by simp only [transpose_mul, P, mul_assoc],
          trace_pow_comm, mul_assoc]
      have hp : Pᵀ = P := by simp [P, transpose_mul]
      have hq : Qᵀ = Q := by simp [Q, transpose_mul]
      have h := ih (fun i => if i % 2 = 0 then P else Q)
      rw [show (2:ℕ)^(k+1) = 2*2^k by ring, sprod_alt, prod_pair] at h
      have h2 : ∀ j ∈ Finset.range (2^k),
          trace (((if (2*j) % 2 = 0 then P else Q)ᵀ * (if (2*j) % 2 = 0 then P else Q))^(2^k)) *
          trace (((if (2*j+1) % 2 = 0 then P else Q)ᵀ * (if (2*j+1) % 2 = 0 then P else Q))^(2^k)) =
          trace (P^(2^(k+1))) * trace (Q^(2^(k+1))) := by
        intro j _
        rw [ite_eq_left (by omega), ite_eq_right (by omega), hp, hq, ← sq, ← sq, ← pow_mul, ← pow_mul,
          show 2*2^k = 2^(k+1) by ring]
      rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range, pow_mul, sq_abs] at h
      have hP : 0 ≤ trace (P^(2^(k+1))) := psd_tr_pow X _
      have hQ' : trace (Q^(2^(k+1))) = trace ((Yᵀ*Y)^(2^(k+1))) := trace_pow_comm _ _ _
      have hQ : 0 ≤ trace (Q^(2^(k+1))) := by rw [hQ']; exact psd_tr_pow Y _
      rw [e1, ← hQ']
      exact le_of_pow_le_pow_left₀ (by positivity) (mul_nonneg hP hQ) h
    have h := ih (fun j => A (2*j) * A (2*j+1))
    rw [← sprod_pair, show 2*2^(k+1) = 2^(k+1+1) by ring] at h
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [← pow_mul, show 2^(k+1)*2 = 2^(k+1+1) by ring, ← Finset.prod_pow] at h'
    refine h'.trans ?_
    rw [show (2:ℕ)^(k+1+1) = 2*2^(k+1) by ring, prod_pair]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => step _ _)

lemma trace_psd_mul {P Q : Mat n} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ trace (P * Q) := by
  obtain ⟨m, w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  rw [Finset.sum_mul, trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  simpa using hQ.dotProduct_mulVec_nonneg (w i)

lemma trace_mono {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B - A).PosSemidef) (k : ℕ) : trace (A^(2^(k+1))) ≤ trace (B^(2^(k+1))) := by
  have hAt : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hBt : Bᵀ = B := by simpa using hB.isHermitian.eq
  obtain ⟨m, hm⟩ : ∃ m, 2^(k+1) = m+1 := ⟨2^(k+1)-1, by have := Nat.pos_of_ne_zero (show 2^(k+1) ≠ 0 by positivity); omega⟩
  have ha := (hA.pow (2^(k+1))).trace_nonneg
  have hb := (hB.pow (2^(k+1))).trace_nonneg
  have h1 : trace (A^(2^(k+1))) ≤ trace (A^m * B) := by
    have := trace_psd_mul (hA.pow m) h
    rw [mul_sub, trace_sub] at this
    rw [hm, pow_succ]
    linarith
  have hh := holder k (fun i => if i < m then A else B)
  have hs : sprod (fun i => if i < m then A else B) (2^(k+1)) = A^m * B := by
    rw [hm, sprod_succ, ite_eq_right (lt_irrefl m)]
    congr 1
    unfold sprod
    rw [List.map_congr_left (g := fun _ => A)]
    · simp
    · intro i hi
      exact ite_eq_left (List.mem_range.mp hi)
  have hsq : ∀ M : Mat n, (M*M)^(2^k) = M^(2^(k+1)) := by
    intro M
    rw [← sq, ← pow_mul, show 2*2^k = 2^(k+1) by ring]
  have hr : ∏ i ∈ Finset.range (2^(k+1)),
      trace (((if i < m then A else B)ᵀ * (if i < m then A else B))^(2^k)) =
      (trace (A^(2^(k+1))))^m * trace (B^(2^(k+1))) := by
    conv_lhs => rw [hm]
    rw [Finset.prod_range_succ, ite_eq_right (lt_irrefl m), hBt, hsq]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => trace (A^(2^(k+1))))]
    · simp
    · intro i hi
      rw [ite_eq_left (Finset.mem_range.mp hi), hAt, hsq]
  rw [hs, hr] at hh
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; exact hb
  have h2 := (pow_le_pow_left₀ ha (h1.trans (le_abs_self _)) (2^(k+1))).trans hh
  conv_lhs at h2 => rw [show (trace (A^(2^(k+1))))^(2^(k+1)) = (trace (A^(2^(k+1))))^(m+1) by rw [← hm]]
  rw [pow_succ] at h2
  exact le_of_mul_le_mul_left h2 (pow_pos h0 m)

lemma quad_le (R : Mat n) (x : n → ℝ) : |x ⬝ᵥ (R *ᵥ x)| ≤ ‖R‖ * (x ⬝ᵥ x) := by
  have h := Matrix.l2_opNorm_mulVec R (WithLp.toLp 2 x)
  have h2 := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (R *ᵥ x))
  have h3 : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (R *ᵥ x)) = x ⬝ᵥ (R *ᵥ x) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have h4 : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [h3] at h2
  rw [h4]
  refine h2.trans ?_
  calc _ ≤ ‖WithLp.toLp 2 x‖ * (‖R‖ * ‖WithLp.toLp 2 x‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

lemma psd_of {M : Mat n} (hs : Mᵀ = M) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · simpa [Matrix.IsHermitian] using hs
  · intro x; simpa using h x

lemma psd_quad {M : Mat n} (h : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa using h.dotProduct_mulVec_nonneg x

lemma entry_le (M : Mat n) (i : n) : M i i ≤ ‖M‖ := by
  have h := quad_le M (Pi.single i 1)
  simp at h
  exact (le_abs_self _).trans h

lemma trace_le_norm (Y : Mat n) (m : ℕ) :
    trace ((Yᵀ*Y)^m) ≤ Fintype.card n * ‖Y‖^(2*m) := by
  have hY : ‖(Yᵀ*Y)^m‖ ≤ ‖Y‖^(2*m) ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    left
    refine (norm_pow_le' _ h).trans ?_
    have : ‖Yᵀ * Y‖ = ‖Y‖*‖Y‖ := by simpa using Matrix.l2_opNorm_conjTranspose_mul_self Y
    rw [this, ← sq, ← pow_mul]
  rcases hY with h | h
  · calc trace ((Yᵀ*Y)^m) ≤ ∑ _i : n, ‖Y‖^(2*m) :=
        Finset.sum_le_sum fun i _ => (entry_le _ i).trans h
      _ = _ := by simp
  · subst h; simp

lemma nexp_le [Nonempty n] (Y : Mat n) : ‖exp Y‖ ≤ Real.exp ‖Y‖ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Y‖
  refine tsum_of_norm_bounded hs.hasSum fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le Y k) (by positivity)

/-- 迹不等式：对称化后的指数控制非对称指数。 -/
theorem key [Nonempty n] (H U V : Mat n) (hH : Hᵀ = H) (c v : ℝ) (hv : ‖V‖ ≤ v)
    (hS : (((2:ℝ) • (H + c • (1 : Mat n))) - (Uᵀ + U)).PosSemidef) :
    trace (V * exp U) ≤ v * (Real.exp c * trace (exp H)) := by
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  have hexpH : 0 < trace (exp H) := by
    have e : exp H = (exp ((1/2:ℝ) • H))ᵀ * exp ((1/2:ℝ) • H) := by
      rw [← Matrix.exp_transpose, transpose_smul, hH, ← sq, ← Matrix.exp_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    have hd : (exp H).PosDef := by
      rw [e]
      have := Matrix.PosDef.conjTranspose_mul_self (exp ((1/2:ℝ) • H))
        (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp _))
      simpa using this
    exact hd.trace_pos
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- 选 ε
  have hcont : Tendsto (fun ε : ℝ => v * (Real.exp (c+ε) * trace (exp H))) (𝓝[>] 0)
      (𝓝 (v * (Real.exp (c+0) * trace (exp H)))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto
    fun_prop
  rw [show c + 0 = c by ring] at hcont
  obtain ⟨ε, hε', hε⟩ := ((hcont.eventually_lt_const
    (show v * (Real.exp c * trace (exp H)) < v * (Real.exp c * trace (exp H)) + δ by linarith)).and
    self_mem_nhdsWithin).exists
  have hε0 : (0:ℝ) < ε := hε
  refine le_trans ?_ hε'.le
  let K : Mat n := H + (c+ε) • (1 : Mat n)
  have hKt : Kᵀ = K := by simp [K, hH]
  have htK : trace (exp K) = Real.exp (c+ε) * trace (exp H) := by
    have : exp K = exp H * exp ((c+ε) • (1 : Mat n)) := by
      apply Matrix.exp_add_of_commute
      exact (Commute.one_right H).smul_right _
    rw [this]
    have h2 : exp ((c+ε) • (1 : Mat n)) = Real.exp (c+ε) • (1 : Mat n) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, mul_smul_comm, mul_one, trace_smul, smul_eq_mul]
  let G : ℝ → Mat n := fun t => exp (t • ((2:ℝ) • K)) - exp (t • Uᵀ) * exp (t • U)
  have hG : HasDerivAt G ((2:ℝ)•K - (Uᵀ + U)) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((2:ℝ) • K) 0
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Uᵀ) 0
    have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) U 0
    have h := h1.sub (h2.mul h3)
    have e : exp ((0:ℝ) • ((2:ℝ) • K)) * ((2:ℝ) • K) -
        (exp ((0:ℝ) • Uᵀ) * Uᵀ * exp ((0:ℝ) • U) + exp ((0:ℝ) • Uᵀ) * (exp ((0:ℝ) • U) * U)) =
        (2:ℝ)•K - (Uᵀ + U) := by simp
    rw [e] at h
    exact h
  have hGsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), (G t).PosSemidef := by
    have h := (hasDerivAt_iff_isLittleO.mp hG).def (show (0:ℝ) < 2*ε by linarith)
    have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖G t - G 0 - (t-0) • ((2:ℝ)•K - (Uᵀ + U))‖ ≤ 2*ε*‖t-0‖ :=
      nhdsWithin_le_nhds h
    filter_upwards [h', self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0:ℝ) < t := ht0
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero, sub_zero, Real.norm_of_nonneg ht0'.le] at ht
    apply psd_of
    · simp only [G, transpose_sub, transpose_mul, ← Matrix.exp_transpose, transpose_smul,
        transpose_transpose, hKt]
    · intro x
      have hq := (abs_le.mp ((quad_le _ x).trans (mul_le_mul_of_nonneg_right ht
        (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun i _ => mul_self_nonneg _)))).1
      have hs := psd_quad hS x
      have e : x ⬝ᵥ ((G t - t • ((2:ℝ)•K - (Uᵀ + U))) *ᵥ x) = x ⬝ᵥ (G t *ᵥ x)
          - t * (x ⬝ᵥ (((2:ℝ) • (H + c • (1 : Mat n)) - (Uᵀ + U)) *ᵥ x) + 2*ε*(x ⬝ᵥ x)) := by
        have : (2:ℝ)•K - (Uᵀ + U) = ((2:ℝ) • (H + c • (1 : Mat n)) - (Uᵀ + U)) + (2*ε) • (1 : Mat n) := by
          simp only [K, add_smul, smul_add, smul_smul]
          abel
        rw [this, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, add_mulVec,
          dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
        simp only [smul_eq_mul]
      rw [e] at hq
      nlinarith [mul_nonneg ht0'.le hs]
  by_contra! hlt
  set b := Real.exp (c+ε) * trace (exp H) with hb
  have hbpos : 0 < b := by positivity
  set T := trace (V * exp U) with hT
  have hTpos : 0 < T := lt_of_le_of_lt (by positivity) hlt
  let D : ℝ := Fintype.card n * Real.exp ‖U‖
  have main : ∀ᶠ k : ℕ in atTop, T^(2^(k+1)) * b ≤ D * (v*b)^(2^(k+1)) := by
    have hlim : Tendsto (fun k : ℕ => (1:ℝ)/((2:ℝ)^(k+1))) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun k => by simp only [Set.mem_Ioi]; positivity⟩
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp [Function.comp, one_div, inv_pow]
    filter_upwards [hlim.eventually hGsmall, eventually_ge_atTop 1] with k hk hk1
    obtain ⟨m, hm⟩ : ∃ m, 2^(k+1) = m+1 := ⟨2^(k+1)-1, by have := Nat.pos_of_ne_zero (show 2^(k+1) ≠ 0 by positivity); omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    set N : ℕ := 2^(j+1+1) with hN
    have hNr : (2:ℝ)^(j+1+1) = N := by simp [hN]
    have hNp : (0:ℝ) < N := by rw [← hNr]; positivity
    rw [hNr] at hk
    let X : Mat n := exp ((1/(N:ℝ)) • U)
    have hXt : Xᵀ = exp ((1/(N:ℝ)) • Uᵀ) := by simp only [X, ← Matrix.exp_transpose, transpose_smul]
    have hXN : X^N = exp U := by
      simp only [X]
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hNp.ne', one_smul]
    have h := holder (j+1) (fun i => if i = 0 then V * X else X)
    have hs : ∀ m : ℕ, sprod (fun i => if i = 0 then V * X else X) (m+1) = V * X^(m+1) := by
      intro m
      induction m with
      | zero => simp [sprod]
      | succ m ih => rw [sprod_succ, ih, ite_eq_right (by omega), pow_succ X (m+1), mul_assoc]
    have ha : trace ((Xᵀ*X)^(2^(j+1))) ≤ b := by
      have h1 : (exp ((1/(N:ℝ)) • ((2:ℝ) • K))).PosSemidef := by
        have e : exp ((1/(N:ℝ)) • ((2:ℝ) • K)) =
            (exp ((1/(N:ℝ)) • K))ᵀ * exp ((1/(N:ℝ)) • K) := by
          rw [← Matrix.exp_transpose, transpose_smul, hKt, ← sq, ← Matrix.exp_nsmul]
          congr 1
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm]; norm_num
        rw [e]; exact psd_tm _
      have h2 := trace_mono (psd_tm X) h1 (by rw [hXt]; exact hk) j
      refine h2.trans (le_of_eq ?_)
      rw [← Matrix.exp_nsmul, ← htK]
      congr 2
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      have : ((2^(j+1) : ℕ):ℝ) * (1/(N:ℝ)) * 2 = 1 := by
        rw [← hNr]; push_cast; field_simp; ring
      rw [this, one_smul]
    have ha0 : 0 ≤ trace ((Xᵀ*X)^(2^(j+1))) := psd_tr_pow X _
    have hf : trace (((V*X)ᵀ*(V*X))^(2^(j+1))) ≤ D * v^N := by
      refine (trace_le_norm _ _).trans ?_
      rw [show 2*2^(j+1) = N by rw [hN]; ring]
      have hX : ‖X‖ ≤ Real.exp (‖U‖/N) := by
        refine (nexp_le _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      have h3 : ‖V*X‖ ≤ v * Real.exp (‖U‖/N) :=
        (norm_mul_le _ _).trans (mul_le_mul hv hX (norm_nonneg _) hv0)
      have h4 : (Real.exp (‖U‖/N))^N = Real.exp ‖U‖ := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hNp.ne']
      calc _ ≤ (Fintype.card n:ℝ) * (v * Real.exp (‖U‖/N))^N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 _) (by positivity)
        _ = _ := by rw [mul_pow, h4]; ring
    rw [← hN, hm, hs m, ← hm, hXN, ← hT, abs_of_pos hTpos, hm, Finset.prod_range_succ', ← hm] at h
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Finset.prod_const, Finset.card_range] at h
    have h5 : T^N ≤ b^m * (D * v^N) := h.trans
      (mul_le_mul (pow_le_pow_left₀ ha0 ha m) hf (psd_tr_pow _ _) (by positivity))
    calc T^N * b ≤ b^m * (D * v^N) * b := mul_le_mul_of_nonneg_right h5 hbpos.le
      _ = D * (v^N * b^(m+1)) := by ring
      _ = D * (v*b)^N := by rw [← hm, mul_pow v b]
  -- 矛盾
  rcases hv0.eq_or_lt with h0 | h0
  · obtain ⟨k, hk⟩ := main.exists
    rw [← h0, zero_mul, zero_pow (by positivity), mul_zero] at hk
    exact absurd hk (not_le.mpr (by positivity))
  have hvb : 0 < v*b := by positivity
  have hq : 1 < T/(v*b) := (one_lt_div hvb).mpr hlt
  have hD : Tendsto (fun k : ℕ => (T/(v*b))^(2^(k+1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨k, hk, hk2⟩ := (main.and (hD.eventually_gt_atTop (D/b))).exists
  rw [div_pow, div_lt_div_iff₀ hbpos (by positivity)] at hk2
  linarith

end FSM
end

section
namespace FSM
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Schur 检验。 -/
lemma schur {n : Type} [Fintype n] [DecidableEq n] (V : Mat n) (hV : ∀ a b, 0 ≤ V a b) (R : ℝ)
    (hR : 0 ≤ R) (h1 : ∀ a, ∑ b, V a b ≤ R) (h2 : ∀ b, ∑ a, V a b ≤ R) : ‖V‖ ≤ R := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  calc ∑ a, ((V *ᵥ x.ofLp) a)^2 ≤ ∑ a, R * ∑ b, V a b * (x.ofLp b)^2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt (V a b))
          (fun b => Real.sqrt (V a b) * x.ofLp b)
        have e1 : ∀ b, Real.sqrt (V a b) * (Real.sqrt (V a b) * x.ofLp b) = V a b * x.ofLp b := by
          intro b; rw [← mul_assoc, Real.mul_self_sqrt (hV a b)]
        have e2 : ∀ b, (Real.sqrt (V a b) * x.ofLp b)^2 = V a b * (x.ofLp b)^2 := by
          intro b; rw [mul_pow, Real.sq_sqrt (hV a b)]
        simp only [e1, e2, Real.sq_sqrt (hV a _)] at h
        refine h.trans (mul_le_mul_of_nonneg_right (h1 a) ?_)
        exact Finset.sum_nonneg fun b _ => mul_nonneg (hV a b) (sq_nonneg _)
    _ = R * ∑ b, (∑ a, V a b) * (x.ofLp b)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ R * ∑ b, R * (x.ofLp b)^2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hR
        exact mul_le_mul_of_nonneg_right (h2 b) (sq_nonneg _)
    _ = R^2 * ∑ b, (x.ofLp b)^2 := by rw [← Finset.mul_sum]; ring

section cyc
variable {X : Type}

def mix (σ : Equiv.Perm X) (m : X → Option Bool) (x : X) : Prop :=
  (∃ y, σ.SameCycle x y ∧ m y = some true) ∧ ∃ y, σ.SameCycle x y ∧ m y = some false

def fst (σ : Equiv.Perm X) (m : X → Option Bool) (x : X) : Prop :=
  ∃ j : ℕ, m ((σ^j) x) = some true ∧ ∀ i < j, m ((σ^i) x) = none

lemma fst_true {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (h : m x = some true) :
    fst σ m x := ⟨0, by simpa using h, by simp⟩

lemma fst_false {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (h : m x = some false) :
    ¬ fst σ m x := by
  rintro ⟨j, hj, hi⟩
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · simp [h] at hj
  · have := hi 0 hp
    simp [h] at this

lemma pow_app (σ : Equiv.Perm X) (j : ℕ) (x : X) : (σ^(j+1)) x = (σ^j) (σ x) := by
  rw [pow_succ, Equiv.Perm.mul_apply]

lemma fst_none {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (h : m x = none) :
    fst σ m (σ x) ↔ fst σ m x := by
  constructor
  · rintro ⟨j, hj, hi⟩
    refine ⟨j+1, by rw [pow_app]; exact hj, fun i h' => ?_⟩
    rcases i with _ | i
    · simpa using h
    · rw [pow_app]; exact hi i (by omega)
  · rintro ⟨j, hj, hi⟩
    rcases j with _ | j
    · simp [h] at hj
    · refine ⟨j, by rw [← pow_app]; exact hj, fun i h' => ?_⟩
      rw [← pow_app]; exact hi (i+1) (by omega)

lemma mix_app {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} : mix σ m (σ x) ↔ mix σ m x := by
  simp only [mix, Equiv.Perm.sameCycle_apply_left]

lemma mix_pow {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (j : ℕ) :
    mix σ m ((σ^j) x) ↔ mix σ m x := by
  simp only [mix, Equiv.Perm.sameCycle_pow_left]

variable [Fintype X] [DecidableEq X]

open Classical in
noncomputable def CA (σ : Equiv.Perm X) (m : X → Option Bool) : Finset X :=
  Finset.univ.filter fun x => mix σ m x ∧ m x = some true ∧ ¬ fst σ m (σ x)

open Classical in
noncomputable def CB (σ : Equiv.Perm X) (m : X → Option Bool) : Finset X :=
  Finset.univ.filter fun x => mix σ m x ∧ m x = some false ∧ fst σ m (σ x)

lemma mem_CA {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} :
    x ∈ CA σ m ↔ mix σ m x ∧ m x = some true ∧ ¬ fst σ m (σ x) := by simp [CA]

lemma mem_CB {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} :
    x ∈ CB σ m ↔ mix σ m x ∧ m x = some false ∧ fst σ m (σ x) := by simp [CB]

lemma exists_CB {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (hx : mix σ m x) :
    ∃ k : ℕ, (σ^k) x ∈ CB σ m := by
  by_contra! hno
  obtain ⟨y, hy, hym⟩ := hx.2
  obtain ⟨j, hj⟩ := hy.exists_nat_pow_eq
  have hall : ∀ k : ℕ, ¬ fst σ m ((σ^(k+j)) x) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add, hj]; exact fst_false hym
    | succ k ih =>
      have e : (σ^(k+1+j)) x = σ ((σ^(k+j)) x) := by
        rw [show k+1+j = (k+j)+1 by ring, pow_succ', Equiv.Perm.mul_apply]
      rw [e]
      rcases hm : m ((σ^(k+j)) x) with _ | b
      · rwa [fst_none hm]
      · cases b
        · intro hf
          exact hno (k+j) (mem_CB.mpr ⟨(mix_pow _).mpr hx, hm, hf⟩)
        · exact absurd (fst_true hm) ih
  obtain ⟨z, hz, hzm⟩ := hx.1
  have : σ.SameCycle y z := hy.symm.trans hz
  obtain ⟨k, hk⟩ := this.exists_nat_pow_eq
  apply hall k
  rw [pow_add, Equiv.Perm.mul_apply, hj, hk]
  exact fst_true hzm

lemma exists_CA {σ : Equiv.Perm X} {m : X → Option Bool} {x : X} (hx : m x = some true) (j : ℕ)
    (hj : m ((σ^j) x) = some false) : ∃ i < j, (σ^i) x ∈ CA σ m := by
  by_contra! hno
  have hmix : mix σ m x := ⟨⟨x, Equiv.Perm.SameCycle.refl _ _, hx⟩,
    ⟨_, Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _), hj⟩⟩
  have hall : ∀ i ≤ j, fst σ m ((σ^i) x) := by
    intro i
    induction i with
    | zero => intro _; simpa using fst_true hx
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases hm : m ((σ^i) x) with _ | b
      · rwa [fst_none hm]
      · cases b
        · exact absurd h (fst_false hm)
        · by_contra hf
          exact hno i (by omega) (mem_CA.mpr ⟨(mix_pow _).mpr hmix, hm, hf⟩)
  exact fst_false hj (hall j le_rfl)

open Classical in
lemma exit_count (σ : Equiv.Perm X) (m : X → Option Bool) (n : ℕ) :
    (Finset.univ.filter fun x => m x = some true ∧ ∃ j ≤ n, m ((σ^j) x) = some false).card ≤
      n * (CA σ m).card := by
  have hsub : (Finset.univ.filter fun x => m x = some true ∧ ∃ j ≤ n, m ((σ^j) x) = some false) ⊆
      (Finset.range n).biUnion fun i => (CA σ m).map (σ^i).symm.toEmbedding := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h1, j, hj, h2⟩ := hx
    obtain ⟨i, hi, h3⟩ := exists_CA h1 j h2
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨i, by omega, ?_⟩
    rw [Finset.mem_map]
    exact ⟨_, h3, by simp⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp

def T (σ : Equiv.Perm X) : Mat (X → Bool) := fun a b => if b = a ∘ σ then 1 else 0

lemma T_mul (σ ρ : Equiv.Perm X) : T σ * T ρ = T (σ * ρ) := by
  ext a b
  simp only [T, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

def pw (s : ℝ) (o : Option Bool) (u v : Bool) : ℝ :=
  if u = v then 1 else if o = some v then s else 0

def M (m : X → Option Bool) (s : ℝ) : Mat (X → Bool) := fun a b => ∏ x, pw s (m x) (a x) (b x)

lemma pw_nonneg {s : ℝ} (hs : 0 ≤ s) (o : Option Bool) (u v : Bool) : 0 ≤ pw s o u v := by
  unfold pw; split_ifs <;> simp [hs]

lemma trace_MT (N : Mat (X → Bool)) (σ : Equiv.Perm X) :
    trace (N * T σ) = ∑ b : X → Bool, N (b ∘ σ) b := by
  simp only [trace, diag_apply, Matrix.mul_apply, T]
  rw [Finset.sum_comm]
  simp

open Classical in
noncomputable def rec' (σ : Equiv.Perm X) (m : X → Option Bool) (c : X → Bool) : X → Bool :=
  fun x => if mix σ m x then decide (fst σ m x) else c x

lemma rec_weight (σ : Equiv.Perm X) (m : X → Option Bool) (c : X → Bool) (hc : c ∘ σ = c) (s : ℝ) :
    M m s (rec' σ m c ∘ σ) (rec' σ m c) = s^((CA σ m).card + (CB σ m).card) := by
  classical
  have h : ∀ x, pw s (m x) ((rec' σ m c ∘ σ) x) (rec' σ m c x) =
      (if x ∈ CA σ m then s else 1) * (if x ∈ CB σ m then s else 1) := by
    intro x
    have hcx : c (σ x) = c x := congrFun hc x
    simp only [mem_CA, mem_CB, rec', Function.comp, mix_app]
    by_cases hx : mix σ m x
    · simp only [hx, ite_true, true_and]
      rcases hm : m x with _ | b
      · simp [pw, fst_none hm]
      · cases b
        · have h1 := fst_false (σ := σ) hm
          by_cases h2 : fst σ m (σ x) <;> simp [pw, h1, h2]
        · have h1 := fst_true (σ := σ) hm
          by_cases h2 : fst σ m (σ x) <;> simp [pw, h1, h2]
    · simp [hx, pw, hcx]
  unfold M
  rw [Finset.prod_congr rfl fun x _ => h x, Finset.prod_mul_distrib, pow_add]
  simp [Finset.prod_ite_mem]

lemma cyc_lower (σ : Equiv.Perm X) (m : X → Option Bool) (s : ℝ) (hs : 2 ≤ s) :
    (∑ u : X → Bool, if u ∘ σ = u then (1:ℝ) else 0) * s^(CA σ m).card ≤ trace (M m s * T σ) := by
  classical
  have hs0 : (0:ℝ) ≤ s := by linarith
  let I : Finset (X → Bool) := Finset.univ.filter fun u => u ∘ σ = u
  have hfib : ∀ w ∈ I.image (rec' σ m), (I.filter fun c => rec' σ m c = w).card ≤ 2^(CB σ m).card := by
    intro w _
    have : (2:ℕ)^(CB σ m).card = (Finset.univ : Finset (CB σ m → Bool)).card := by simp
    rw [this]
    refine Finset.card_le_card_of_injOn (fun c y => c y.1) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro c hc c' hc' he
    simp only [I, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
    have hinv : ∀ c : X → Bool, c ∘ σ = c → ∀ (k : ℕ) x, c ((σ^k) x) = c x := by
      intro c hc k
      induction k with
      | zero => simp
      | succ k ih => intro x; rw [pow_app, ih]; exact congrFun hc x
    funext x
    by_cases hx : mix σ m x
    · obtain ⟨k, hk⟩ := exists_CB hx
      have := congrFun he ⟨_, hk⟩
      simp only at this
      rwa [hinv c hc.1, hinv c' hc'.1] at this
    · have h1 := congrFun hc.2 x
      have h2 := congrFun hc'.2 x
      simp only [rec', ite_eq_right hx] at h1 h2
      rw [h1, h2]
  have hcard := Finset.card_le_mul_card_image I (2^(CB σ m).card) hfib
  have hcard' : (I.card:ℝ) ≤ 2^(CB σ m).card * ((I.image (rec' σ m)).card:ℝ) := by exact_mod_cast hcard
  have hsum : (∑ u : X → Bool, if u ∘ σ = u then (1:ℝ) else 0) = I.card := by
    simp [I, Finset.sum_ite]
  rw [hsum, trace_MT]
  calc (I.card:ℝ) * s^(CA σ m).card
      ≤ (2^(CB σ m).card * ((I.image (rec' σ m)).card:ℝ)) * s^(CA σ m).card := by gcongr
    _ ≤ (s^(CB σ m).card * ((I.image (rec' σ m)).card:ℝ)) * s^(CA σ m).card := by gcongr
    _ = ∑ w ∈ I.image (rec' σ m), s^((CA σ m).card + (CB σ m).card) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_add]; ring
    _ = ∑ w ∈ I.image (rec' σ m), M m s (w ∘ σ) w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
        exact (rec_weight σ m c (Finset.mem_filter.mp hc).2 s).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun w _ _ => Finset.prod_nonneg fun x _ => pw_nonneg hs0 _ _ _

end cyc

section weights
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

def net (τ : I → Equiv.Perm X) {n : ℕ} (p : Fin n → I) : Equiv.Perm X :=
  (List.finRange n).foldl (fun a i => a.trans (τ (p i))) 1

theorem snoc (τ : I → Equiv.Perm X) {n : ℕ} (p : Fin n → I) (i : I) :
    net τ ((Fin.snocEquiv (fun _ : Fin (n+1) => I)) (i,p)) = τ i * net τ p := by
  simp only [net,List.finRange_succ_last,List.foldl_append,List.foldl_map,
    List.foldl_cons,List.foldl_nil,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

lemma sum_net (τ : I → Equiv.Perm X) (n : ℕ) :
    ∑ p : Fin n → I, T (net τ p) = (∑ i, T (τ i))^n := by
  induction n with
  | zero =>
    ext a b
    simp [net, T, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [snoc, ← T_mul, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, pow_succ']

noncomputable def totf (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) : ℝ :=
  ∑' n : ℕ, g^n/(n.factorial:ℝ) * (∑ p : Fin n → I, f (net τ p))

lemma tot_summable (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) :
    Summable fun n : ℕ => g^n/(n.factorial:ℝ) * (∑ p : Fin n → I, f (net τ p)) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => (|g| * Fintype.card I)^n/(n.factorial:ℝ) * ∑ σ, |f σ|)
    ((Real.summable_pow_div_factorial _).mul_right _) fun n => ?_
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast, mul_pow]
  have h : ‖∑ p : Fin n → I, f (net τ p)‖ ≤ (Fintype.card I:ℝ)^n * ∑ σ, |f σ| := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin n → I, ∑ σ, |f σ| := Finset.sum_le_sum fun p _ =>
          Finset.single_le_sum (f := fun σ => |f σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      _ = _ := by simp
  calc _ ≤ |g|^n/(n.factorial:ℝ) * ((Fintype.card I:ℝ)^n * ∑ σ, |f σ|) := by gcongr
    _ = _ := by ring

noncomputable def ww (τ : I → Equiv.Perm X) (g : ℝ) (σ : Equiv.Perm X) : ℝ :=
  totf τ g fun ρ => if ρ = σ then 1 else 0

lemma ww_nonneg (τ : I → Equiv.Perm X) {g : ℝ} (hg : 0 ≤ g) (σ : Equiv.Perm X) : 0 ≤ ww τ g σ :=
  tsum_nonneg fun n => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun p _ => by dsimp only; split_ifs <;> norm_num)

lemma tot_eq (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) :
    totf τ g f = ∑ σ, f σ * ww τ g σ := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm X))) fun σ _ =>
    (tot_summable τ g fun ρ => if ρ = σ then 1 else 0).hasSum.mul_left (f σ)
  refine Eq.trans ?_ h.tsum_eq
  refine tsum_congr fun n => ?_
  simp only [mul_left_comm (f _), ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma exp_entry (τ : I → Equiv.Perm X) (g : ℝ) (a b : X → Bool) :
    (exp (g • ∑ i, T (τ i))) a b = ∑ σ, T σ a b * ww τ g σ := by
  rw [← tot_eq]
  have h : HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • (g • ∑ i, T (τ i))^n) (exp (g • ∑ i, T (τ i))) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (g • ∑ i, T (τ i))).hasSum
  have h2 := Pi.hasSum.mp (Pi.hasSum.mp h a) b
  refine h2.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [smul_pow, ← sum_net]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  ring

lemma trace_exp (τ : I → Equiv.Perm X) (g : ℝ) (N : Mat (X → Bool)) :
    trace (N * exp (g • ∑ i, T (τ i))) = ∑ σ, trace (N * T σ) * ww τ g σ := by
  simp only [trace, diag_apply, Matrix.mul_apply, exp_entry, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

end weights
end FSM
end

section
namespace FSM
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

noncomputable def en (h : X → ℝ) (a : X → Bool) : ℝ := ∑ x, if a x then h x else 0

lemma T_transpose {σ : Equiv.Perm X} (hs : σ * σ = 1) : (T σ)ᵀ = T σ := by
  have hh : ∀ a : X → Bool, (a ∘ σ) ∘ σ = a := by
    intro a; funext x
    have : σ (σ x) = x := by rw [← Equiv.Perm.mul_apply, hs]; rfl
    simp [this]
  ext a b
  simp only [transpose_apply, T]
  congr 1
  apply propext
  constructor
  · rintro rfl; exact (hh _).symm
  · rintro rfl; exact (hh _).symm

noncomputable def tl (m : X → Option Bool) (s : ℝ) (h : X → ℝ) : Mat (X → Bool) :=
  fun a b => Real.exp (en h a) * M m s a b * (Real.exp (en h b))⁻¹

lemma row_bound (m : X → Option Bool) (s : ℝ) (hs : 2 ≤ s) (h α : X → ℝ)
    (hα : ∀ x, 0 ≤ α x)
    (hA : ∀ x, m x = some true → s * Real.exp (-h x) ≤ α x)
    (hB : ∀ x, m x = some false → s * Real.exp (h x) ≤ α x) :
    ‖tl m s h‖ ≤ Real.exp (∑ x, α x) := by
  let q : X → Bool → Bool → ℝ := fun x u v =>
    Real.exp (if u then h x else 0) * pw s (m x) u v * Real.exp (-(if v then h x else 0))
  have hs0 : (0:ℝ) ≤ s := by linarith
  have hq : ∀ x u v, 0 ≤ q x u v := fun x u v =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pw_nonneg hs0 _ _ _)) (Real.exp_pos _).le
  have hV : ∀ a b : X → Bool, tl m s h a b =
      ∏ x, q x (a x) (b x) := by
    intro a b
    simp only [tl, q, Finset.prod_mul_distrib, M, en, Real.exp_neg, Finset.prod_inv_distrib, Real.exp_sum]
  have h1 : ∀ x u, ∑ v, q x u v ≤ Real.exp (α x) := by
    intro x u
    have ha := Real.add_one_le_exp (α x)
    have h0 := hα x
    have e := Real.exp_ne_zero (h x)
    rcases hm : m x with _ | b
    · cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
    · cases b
      · have := hB x hm
        cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
      · have := hA x hm
        cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
  have h2 : ∀ x v, ∑ u, q x u v ≤ Real.exp (α x) := by
    intro x u
    have ha := Real.add_one_le_exp (α x)
    have h0 := hα x
    rcases hm : m x with _ | b
    · cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
    · cases b
      · have := hB x hm
        cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
      · have := hA x hm
        cases u <;> simp [q, pw, hm, ← Real.exp_add] <;> linarith
  refine schur _ ?_ _ (Real.exp_pos _).le ?_ ?_
  · intro a b; rw [hV]; exact Finset.prod_nonneg fun x _ => hq _ _ _
  · intro a
    simp only [hV]
    have := Finset.prod_univ_sum (fun _ : X => (Finset.univ : Finset Bool)) (fun x v => q x (a x) v)
    rw [Fintype.piFinset_univ] at this
    rw [← this, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun _ _ => hq _ _ _) (fun x _ => h1 _ _)
  · intro b
    simp only [hV]
    have := Finset.prod_univ_sum (fun _ : X => (Finset.univ : Finset Bool)) (fun x u => q x u (b x))
    rw [Fintype.piFinset_univ] at this
    rw [← this, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun _ _ => hq _ _ _) (fun x _ => h2 _ _)

lemma TmulVec (σ : Equiv.Perm X) (f : (X → Bool) → ℝ) (a : X → Bool) : (T σ *ᵥ f) a = f (a ∘ σ) := by
  simp [T, Matrix.mulVec, dotProduct]

lemma comp_inv {σ : Equiv.Perm X} (hs : σ * σ = 1) (a : X → Bool) : (a ∘ σ) ∘ σ = a := by
  funext x
  have : σ (σ x) = x := by rw [← Equiv.Perm.mul_apply, hs]; rfl
  simp [this]

lemma edge_quad {σ : Equiv.Perm X} (hs : σ * σ = 1) (h : X → ℝ) (δ : ℝ)
    (hδ : ∀ a, |en h a - en h (a ∘ σ)| ≤ δ) (f : (X → Bool) → ℝ) :
    0 ≤ (∑ a, f a * f (a ∘ σ)) - (∑ a, f a * f (a ∘ σ) * Real.exp (en h a - en h (a ∘ σ))) +
      (Real.cosh δ - 1) * ∑ a, f a ^ 2 := by
  let E : (X → Bool) ≃ (X → Bool) := ⟨fun a => a ∘ σ, fun a => a ∘ σ, comp_inv hs, comp_inv hs⟩
  have hJ : (∑ a, f a * f (a ∘ σ) * Real.exp (en h a - en h (a ∘ σ))) =
      ∑ a, f a * f (a ∘ σ) * Real.exp (-(en h a - en h (a ∘ σ))) := by
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    change f (a ∘ σ) * f ((a ∘ σ) ∘ σ) * Real.exp (en h (a ∘ σ) - en h ((a ∘ σ) ∘ σ)) = _
    rw [comp_inv hs, neg_sub]; ring
  have hN : ∑ a, f a ^ 2 = ∑ a, f (a ∘ σ)^2 := by
    rw [← E.sum_comp]; rfl
  have hpos : 0 ≤ ∑ a, (2 * (f a * f (a ∘ σ)) * (1 - Real.cosh (en h a - en h (a ∘ σ))) +
        (Real.cosh δ - 1) * (f a^2 + f (a ∘ σ)^2)) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have hc1 : Real.cosh (en h a - en h (a ∘ σ)) ≤ Real.cosh δ := by
      rw [Real.cosh_le_cosh]
      exact (hδ a).trans (le_abs_self _)
    have hc2 := Real.one_le_cosh (en h a - en h (a ∘ σ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg (f a - f (a ∘ σ))),
      mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ f a ^ 2 + f (a ∘ σ) ^ 2 by positivity)]
  have h2J : ∑ a, (2 * (f a * f (a ∘ σ)) * (1 - Real.cosh (en h a - en h (a ∘ σ))) +
        (Real.cosh δ - 1) * (f a^2 + f (a ∘ σ)^2)) =
      2 * (∑ a, f a * f (a ∘ σ)) - ((∑ a, f a * f (a ∘ σ) * Real.exp (en h a - en h (a ∘ σ))) +
        ∑ a, f a * f (a ∘ σ) * Real.exp (-(en h a - en h (a ∘ σ)))) +
      (Real.cosh δ - 1) * (∑ a, f a ^ 2 + ∑ a, f (a ∘ σ)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.cosh_eq (en h a - _)]; ring
  rw [h2J, ← hJ, ← hN] at hpos
  linarith

lemma sym_quad (τ : I → Equiv.Perm X) (hτ : ∀ i, τ i * τ i = 1) (g : ℝ) (hg : 0 ≤ g) (h : X → ℝ)
    (δ : I → ℝ) (hδ : ∀ i a, |en h a - en h (a ∘ τ i)| ≤ δ i) (U H : Mat (X → Bool))
    (hH : H = g • ∑ i, T (τ i))
    (hU : ∀ f : (X → Bool) → ℝ, ∀ a, (U *ᵥ f) a =
      g * ∑ i, Real.exp (en h a) * ((Real.exp (en h (a ∘ τ i)))⁻¹ * f (a ∘ τ i)))
    (f : (X → Bool) → ℝ) :
    0 ≤ f ⬝ᵥ (((2:ℝ) • (H + (g * ∑ i, (Real.cosh (δ i) - 1)) • (1 : Mat (X → Bool))) - (Uᵀ + U)) *ᵥ f) := by
  have eH : f ⬝ᵥ (H *ᵥ f) = g * ∑ i, ∑ a, f a * f (a ∘ τ i) := by
    simp only [hH, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    simp only [dotProduct, TmulVec]
  have eU : f ⬝ᵥ (U *ᵥ f) =
      g * ∑ i, ∑ a, f a * f (a ∘ τ i) * Real.exp (en h a - en h (a ∘ τ i)) := by
    simp only [dotProduct, hU, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Real.exp_sub]; ring
  have eUt : f ⬝ᵥ (Uᵀ *ᵥ f) = f ⬝ᵥ (U *ᵥ f) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have eN : f ⬝ᵥ f = ∑ a, f a ^ 2 := by simp [dotProduct, sq]
  have e : f ⬝ᵥ (((2:ℝ) • (H + (g * ∑ i, (Real.cosh (δ i) - 1)) • (1 : Mat (X → Bool))) - (Uᵀ + U)) *ᵥ f) =
      2 * g * ∑ i, ((∑ a, f a * f (a ∘ τ i)) -
        (∑ a, f a * f (a ∘ τ i) * Real.exp (en h a - en h (a ∘ τ i))) +
        (Real.cosh (δ i) - 1) * ∑ a, f a ^ 2) := by
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, eH, eUt, eU, eN]
    have gen : ∀ (F J K : I → ℝ) (N : ℝ), 2 * (g * ∑ i, F i + g * ∑ i, K i * N) - (g * ∑ i, J i + g * ∑ i, J i) =
        2 * g * ∑ i, (F i - J i + K i * N) := by
      intro F J K N
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [← gen, ← Finset.sum_mul]
    ring
  rw [e]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => edge_quad (hτ i) h (δ i) (hδ i) f)

lemma key_conj {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (H D D' N : Mat n)
    (h1 : D * D' = 1) (h2 : D' * D = 1) (hH : Hᵀ = H) (c v : ℝ) (hv : ‖D * N * D'‖ ≤ v)
    (hS : (((2:ℝ) • (H + c • (1 : Mat n))) - ((D * H * D')ᵀ + D * H * D')).PosSemidef) :
    trace (N * exp H) ≤ v * (Real.exp c * trace (exp H)) := by
  let u : (Mat n)ˣ := ⟨D, D', h1, h2⟩
  have hexp : exp (D * H * D') = D * exp H * D' := Matrix.exp_units_conj u H
  have htr : trace ((D * N * D') * exp (D * H * D')) = trace (N * exp H) := by
    rw [hexp, show (D * N * D') * (D * exp H * D') = D * (N * (D' * D) * exp H * D') by
      simp only [mul_assoc], h2, mul_one, trace_mul_comm, mul_assoc, h2, mul_one]
  rw [← htr]
  exact key H _ _ hH c v hv hS

noncomputable def dg (h : X → ℝ) : Mat (X → Bool) := diagonal fun a => Real.exp (en h a)
noncomputable def dg' (h : X → ℝ) : Mat (X → Bool) := diagonal fun a => (Real.exp (en h a))⁻¹

lemma dg_mul (h : X → ℝ) : dg h * dg' h = 1 := by
  simp only [dg, dg', diagonal_mul_diagonal, mul_inv_cancel₀ (Real.exp_ne_zero _), diagonal_one]
lemma dg_mul' (h : X → ℝ) : dg' h * dg h = 1 := by
  simp only [dg, dg', diagonal_mul_diagonal, inv_mul_cancel₀ (Real.exp_ne_zero _), diagonal_one]
lemma dg_tl (m : X → Option Bool) (s : ℝ) (h : X → ℝ) : dg h * M m s * dg' h = tl m s h := by
  ext a b
  simp only [dg, dg', mul_diagonal, diagonal_mul, tl]

lemma dg_vec (τ : I → Equiv.Perm X) (g : ℝ) (h : X → ℝ) (f : (X → Bool) → ℝ) (a : X → Bool) :
    ((dg h * (g • ∑ i, T (τ i)) * dg' h) *ᵥ f) a =
      g * ∑ i, Real.exp (en h a) * ((Real.exp (en h (a ∘ τ i)))⁻¹ * f (a ∘ τ i)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [dg, dg', mulVec_diagonal, smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, TmulVec]
  rw [mul_left_comm, Finset.mul_sum]

lemma S_transpose (τ : I → Equiv.Perm X) (hτ : ∀ i, τ i * τ i = 1) (g : ℝ) :
    (g • ∑ i, T (τ i))ᵀ = g • ∑ i, T (τ i) := by
  simp only [transpose_smul, transpose_sum, T_transpose (hτ _)]

theorem tilt (τ : I → Equiv.Perm X) (hτ : ∀ i, τ i * τ i = 1) (g : ℝ) (hg : 0 ≤ g)
    (m : X → Option Bool) (s : ℝ) (hs : 2 ≤ s) (h α : X → ℝ) (hα : ∀ x, 0 ≤ α x)
    (hA : ∀ x, m x = some true → s * Real.exp (-h x) ≤ α x)
    (hB : ∀ x, m x = some false → s * Real.exp (h x) ≤ α x)
    (δ : I → ℝ) (hδ : ∀ i a, |en h a - en h (a ∘ τ i)| ≤ δ i) :
    trace (M m s * exp (g • ∑ i, T (τ i))) ≤
      Real.exp (∑ x, α x + g * ∑ i, (Real.cosh (δ i) - 1)) * trace (exp (g • ∑ i, T (τ i))) := by
  rw [Real.exp_add, mul_assoc]
  refine key_conj _ (dg h) (dg' h) _ (dg_mul h) (dg_mul' h) (S_transpose τ hτ g) _ _
    (by rw [dg_tl]; exact row_bound m s hs h α hα hA hB) ?_
  apply psd_of
  · rw [transpose_sub, transpose_smul, transpose_add, S_transpose τ hτ g, transpose_smul,
      transpose_one, transpose_add, transpose_transpose, add_comm (dg h * _ * dg' h)]
  · exact sym_quad τ hτ g hg h δ hδ _ _ rfl (dg_vec τ g h)

/-- 换算次数的一阶矩。 -/
theorem conv_bound (τ : I → Equiv.Perm X) (hτ : ∀ i, τ i * τ i = 1) (g : ℝ) (hg : 0 ≤ g)
    (m : X → Option Bool) (s : ℝ) (hs : 2 ≤ s) (h α : X → ℝ) (hα : ∀ x, 0 ≤ α x)
    (hA : ∀ x, m x = some true → s * Real.exp (-h x) ≤ α x)
    (hB : ∀ x, m x = some false → s * Real.exp (h x) ≤ α x)
    (δ : I → ℝ) (hδ : ∀ i a, |en h a - en h (a ∘ τ i)| ≤ δ i)
    (f₀ : Equiv.Perm X → ℝ) (hf : ∀ σ, f₀ σ = ∑ u : X → Bool, if u ∘ σ = u then (1:ℝ) else 0) :
    Real.log s * totf τ g (fun σ => f₀ σ * (CA σ m).card) ≤
      (∑ x, α x + g * ∑ i, (Real.cosh (δ i) - 1)) * totf τ g f₀ := by
  set c := ∑ x, α x + g * ∑ i, (Real.cosh (δ i) - 1) with hc
  have hs0 : 0 < s := by linarith
  have h1 := tilt τ hτ g hg m s hs h α hα hA hB δ hδ
  have h2 : trace (exp (g • ∑ i, T (τ i))) = totf τ g f₀ := by
    have := trace_exp τ g (1 : Mat (X → Bool))
    rw [one_mul] at this
    rw [this, tot_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [one_mul, hf]
    congr 1
    simp only [trace, diag_apply, T]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    exact propext eq_comm
  rw [h2, trace_exp] at h1
  have h3 : ∀ σ, Real.exp c * (f₀ σ * (1 - c + (CA σ m).card * Real.log s)) ≤ trace (M m s * T σ) := by
    intro σ
    have hl := cyc_lower σ m s hs
    rw [← hf] at hl
    refine le_trans ?_ hl
    have hf0 : 0 ≤ f₀ σ := by
      rw [hf]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have e : s^(CA σ m).card = Real.exp c * Real.exp ((CA σ m).card * Real.log s - c) := by
      rw [← Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hs0]
      congr 1; ring
    have h4 := Real.add_one_le_exp ((CA σ m).card * Real.log s - c)
    rw [e]
    calc _ = f₀ σ * (Real.exp c * ((CA σ m).card * Real.log s - c + 1)) := by ring
      _ ≤ _ := by gcongr
  have h5 : Real.exp c * ((1-c) * totf τ g f₀ + Real.log s * totf τ g (fun σ => f₀ σ * (CA σ m).card)) ≤
      Real.exp c * totf τ g f₀ := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_right (h3 σ) (ww_nonneg τ hg σ)).trans h1)
    simp only [tot_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h6 := le_of_mul_le_mul_left h5 (Real.exp_pos c)
  linarith

end FSM
end

section
namespace FSM
open Filter Topology

lemma exp_sub_le (w : ℝ) : Real.exp w - 1 ≤ w * Real.exp w := by
  have h := Real.add_one_le_exp (-w)
  have h2 := Real.exp_pos w
  have h3 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  nlinarith

lemma cosh_sub_le (u U : ℝ) (h0 : 0 ≤ u) (hu : u ≤ U) :
    Real.cosh u - 1 ≤ u^2 * Real.exp (U^2/2) := by
  have h1 := Real.cosh_le_exp_half_sq u
  have h2 := exp_sub_le (u^2/2)
  have h3 : Real.exp (u^2/2) ≤ Real.exp (U^2/2) := Real.exp_le_exp.mpr (by gcongr)
  have h4 : u^2/2 * Real.exp (u^2/2) ≤ u^2/2 * Real.exp (U^2/2) := by gcongr
  have h5 : 0 ≤ u^2/2 * Real.exp (U^2/2) := by positivity
  linarith

lemma phase_pos (a Θ : ℝ) (h1 : 2*Real.pi/3 ≤ Θ) (h2 : Θ ≤ 4*Real.pi/3) :
    ∃ p : Fin 6, 1/2 ≤ Real.cos (a - Real.pi*(p.val:ℝ)/3) ∧
      Real.cos (a + Θ - Real.pi*(p.val:ℝ)/3) ≤ -1/2 := by
  have hpi := Real.pi_pos
  let P := a - (Real.pi - Θ)/2
  let m : ℤ := round (P*3/Real.pi)
  have hm := abs_sub_round (P*3/Real.pi)
  have hm' : |P - Real.pi*(m:ℝ)/3| ≤ Real.pi/6 := by
    have e : P - Real.pi*(m:ℝ)/3 = (P*3/Real.pi - m) * (Real.pi/3) := by field_simp
    rw [e, abs_mul, abs_of_pos (show 0 < Real.pi/3 by positivity)]
    calc _ ≤ 1/2 * (Real.pi/3) := by gcongr
      _ = _ := by ring
  have hc : ∀ u : ℝ, |u| ≤ Real.pi/3 → 1/2 ≤ Real.cos u := by
    intro u hu
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hu
  have hp0 := Int.emod_nonneg m (show (6:ℤ) ≠ 0 by norm_num)
  have hp6 := Int.emod_lt_of_pos m (show (0:ℤ) < 6 by norm_num)
  refine ⟨⟨(m % 6).toNat, by omega⟩, ?_⟩
  have hv : (((m % 6).toNat : ℕ):ℝ) = (m:ℝ) - 6 * ((m / 6 : ℤ):ℝ) := by
    have h : (((m % 6).toNat : ℕ):ℤ) = m - 6 * (m/6) := by
      rw [Int.toNat_of_nonneg hp0]; omega
    exact_mod_cast h
  simp only [hv]
  have hs := abs_le.mp hm'
  have e1 : a - Real.pi*((m:ℝ) - 6 * ((m / 6 : ℤ):ℝ))/3 =
      (a - Real.pi*(m:ℝ)/3) + ((m/6 : ℤ):ℝ) * (2*Real.pi) := by ring
  have e2 : a + Θ - Real.pi*((m:ℝ) - 6 * ((m / 6 : ℤ):ℝ))/3 =
      ((a + Θ - Real.pi*(m:ℝ)/3 - Real.pi) + Real.pi) + ((m/6 : ℤ):ℝ) * (2*Real.pi) := by ring
  rw [e1, e2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  constructor
  · apply hc
    rw [abs_le]; constructor <;> (simp only [P] at hs; linarith)
  · have := hc (a + Θ - Real.pi*(m:ℝ)/3 - Real.pi) (by
      rw [abs_le]; constructor <;> (simp only [P] at hs; linarith))
    linarith

lemma phase (a Θ : ℝ) (h1 : 2*Real.pi/3 ≤ |Θ|) (h2 : |Θ| ≤ 4*Real.pi/3) :
    ∃ p : Fin 6, 1/2 ≤ Real.cos (a - Real.pi*(p.val:ℝ)/3) ∧
      Real.cos (a + Θ - Real.pi*(p.val:ℝ)/3) ≤ -1/2 := by
  rcases abs_cases Θ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at h1 h2; exact phase_pos a Θ h1 h2
  · rw [h] at h1 h2
    obtain ⟨p, hp, hq⟩ := phase_pos a (Θ + 2*Real.pi) (by linarith) (by linarith)
    refine ⟨p, hp, ?_⟩
    rw [show a + (Θ + 2*Real.pi) - Real.pi*(p.val:ℝ)/3 = (a + Θ - Real.pi*(p.val:ℝ)/3) + 2*Real.pi by ring,
      Real.cos_add_two_pi] at hq
    exact hq

lemma dyadic (d : ℝ) (h0 : 0 < d) (h1 : d ≤ 1/2) : ∃ k : ℕ, 1/3 ≤ 2^k * d ∧ 2^k * d ≤ 2/3 := by
  classical
  have hex : ∃ k : ℕ, 1/3 ≤ 2^k * d := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1/(3*d)) (one_lt_two : (1:ℝ) < 2)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · simp; linarith
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [pow_succ]
    push_neg at this
    linarith

lemma dy_sum (N : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ k ∈ (Finset.range N).filter (fun k => (2:ℝ)^k ≤ M), (2:ℝ)^k ≤ 2*M := by
  induction N with
  | zero => simpa using hM
  | succ N ih =>
    by_cases h : (2:ℝ)^N ≤ M
    · have h1 : ∑ k ∈ (Finset.range (N+1)).filter (fun k => (2:ℝ)^k ≤ M), (2:ℝ)^k ≤
          ∑ k ∈ Finset.range (N+1), (2:ℝ)^k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      rw [geom_sum_eq (by norm_num)] at h1
      rw [pow_succ] at h1
      linarith
    · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right h]
      exact ih

lemma dy_log (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hρ : 3 ≤ ρ) :
    ∑ k ∈ (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/ρ),
      Real.log ((L:ℝ)/2^k) / ((L:ℝ)/2^k)^2 ≤ 2 * (Real.log ρ/ρ^2) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hρ0 : 0 < ρ := by linarith
  have hlog : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
  have he : Real.exp 1 ≤ ρ := by have := Real.exp_one_lt_d9; linarith
  calc _ ≤ ∑ k ∈ (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/ρ), (Real.log ρ/ρ/L) * (2:ℝ)^k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := (Finset.mem_filter.mp hk).2
        have h2 : (0:ℝ) < 2^k := by positivity
        have hr : ρ ≤ (L:ℝ)/2^k := by
          rw [le_div_iff₀ h2, mul_comm]; exact (le_div_iff₀ hρ0).mp hk'
        have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr he) (Set.mem_Ici.mpr (he.trans hr)) hr
        simp only at h
        have hr0 : 0 < (L:ℝ)/2^k := by positivity
        calc Real.log ((L:ℝ)/2^k) / ((L:ℝ)/2^k)^2 = Real.log ((L:ℝ)/2^k) / ((L:ℝ)/2^k) * (1/((L:ℝ)/2^k)) := by
              rw [sq]; field_simp
          _ ≤ Real.log ρ/ρ * (1/((L:ℝ)/2^k)) := by gcongr
          _ = _ := by field_simp
    _ = (Real.log ρ/ρ/L) * ∑ k ∈ (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/ρ), (2:ℝ)^k := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log ρ/ρ/L) * (2*(L/ρ)) := by
        gcongr
        exact dy_sum _ _ (by positivity)
    _ = _ := by field_simp

/-- 环面上的余弦波。 -/
noncomputable def cw (L q : ℕ) (φ : ℝ) (t : ZMod L) : ℝ :=
  Real.cos (2*Real.pi*q*(t.val:ℝ)/L - φ)

lemma cw_cast (L q : ℕ) [NeZero L] (φ : ℝ) (m : ℤ) :
    cw L q φ (m : ZMod L) = Real.cos (2*Real.pi*q*(m:ℝ)/L - φ) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h : ((m : ZMod L).val : ℤ) = m - L * (m / L) := by
    rw [ZMod.val_intCast, Int.emod_def]
  have h' : ((m : ZMod L).val : ℝ) = m - L * ((m / (L:ℤ) : ℤ):ℝ) := by exact_mod_cast h
  unfold cw
  rw [h', show 2*Real.pi*q*((m:ℝ) - L * ((m / (L:ℤ) : ℤ):ℝ))/L - φ =
    (2*Real.pi*q*(m:ℝ)/L - φ) - ((q * (m / (L:ℤ)) : ℤ):ℝ) * (2*Real.pi) by push_cast; field_simp; ring,
    Real.cos_sub_int_mul_two_pi]

lemma cw_add (L q : ℕ) [NeZero L] (φ : ℝ) (t : ZMod L) (z : ℤ) :
    cw L q φ (t + (z : ZMod L)) = Real.cos (2*Real.pi*q*(t.val:ℝ)/L + 2*Real.pi*q*(z:ℝ)/L - φ) := by
  have : t + (z : ZMod L) = (((t.val:ℤ) + z : ℤ) : ZMod L) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, cw_cast]
  congr 1; push_cast; ring

lemma cw_step (L q : ℕ) [NeZero L] (φ : ℝ) (t : ZMod L) :
    |cw L q φ t - cw L q φ (t+1)| ≤ 2*Real.pi*q/L := by
  have h := cw_add L q φ t 1
  push_cast at h
  rw [h]
  refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
  rw [show 2*Real.pi*q*(t.val:ℝ)/L - φ - (2*Real.pi*q*(t.val:ℝ)/L + 2*Real.pi*q*1/L - φ) =
    -(2*Real.pi*q/L) by ring, abs_neg, abs_of_nonneg]
  have := Real.pi_pos
  positivity

section torus
variable (L : ℕ)

abbrev Tor := Fin 3 → ZMod L

def tip {L : ℕ} (e : Tor L × Fin 3) : Tor L := fun i => e.1 i + if i = e.2 then 1 else 0
def tau (e : Tor L × Fin 3) : Equiv.Perm (Tor L) := Equiv.swap e.1 (tip e)

noncomputable def mk (i : Fin 3) (q : ℕ) (φ : ℝ) (x : Tor L) : Option Bool :=
  if 1/2 ≤ cw L q φ (x i) then some true else if cw L q φ (x i) ≤ -1/2 then some false else none

variable [NeZero L]

noncomputable def f0 (σ : Equiv.Perm (Tor L)) : ℝ := ∑ u : Tor L → Bool, if u ∘ σ = u then (1:ℝ) else 0

lemma f0_nonneg (σ : Equiv.Perm (Tor L)) : 0 ≤ f0 L σ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma en_swap {X : Type} [Fintype X] [DecidableEq X] (h : X → ℝ) (x y : X) (a : X → Bool) :
    |en h a - en h (a ∘ Equiv.swap x y)| ≤ |h x - h y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  have e : en h (a ∘ Equiv.swap x y) = ∑ z, if a z then h (Equiv.swap x y z) else 0 := by
    unfold en
    rw [← Equiv.sum_comp (Equiv.swap x y)]
    simp
  have e2 : en h a - en h (a ∘ Equiv.swap x y) =
      ∑ z, if a z then h z - h (Equiv.swap x y z) else 0 := by
    rw [e, en, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [e2, ← Finset.sum_subset (Finset.subset_univ {x, y}), Finset.sum_pair hxy,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  · cases a x <;> cases a y <;> simp [abs_sub_comm]
  · intro z _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]; simp

noncomputable def C4 (g : ℝ) : ℝ := 4 + 3*g*((12*Real.pi)^2 * Real.exp ((12*Real.pi)^2/2))

theorem conv_torus (g : ℝ) (hg : 0 ≤ g) (i : Fin 3) (q : ℕ) (hq : 0 < q) (φ : ℝ)
    (hr : 2 ≤ (L:ℝ)/q) :
    totf (tau L) g (fun σ => f0 L σ * (CA σ (mk L i q φ)).card) ≤
      C4 g * ((L:ℝ)^3 * (Real.log ((L:ℝ)/q)/((L:ℝ)/q)^2)) * totf (tau L) g (f0 L) := by
  set r := (L:ℝ)/q with hrdef
  have hpi := Real.pi_pos
  have hr0 : 0 < r := by linarith
  have hl2 : 1/2 ≤ Real.log r := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num) hr
    linarith
  have hlr : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  let lam := 6 * Real.log r
  have hlam : 0 < lam := by simp only [lam]; linarith
  let h : Tor L → ℝ := fun x => lam * cw L q φ (x i)
  have hexp : r * Real.exp (-(3*Real.log r)) = 1/r^2 := by
    rw [Real.exp_neg, show 3*Real.log r = Real.log r + Real.log r + Real.log r by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hr0]
    field_simp
  have hA : ∀ x, mk L i q φ x = some true → r * Real.exp (-h x) ≤ 1/r^2 := by
    intro x hx
    have h1 : 1/2 ≤ cw L q φ (x i) := by
      unfold mk at hx; split_ifs at hx with h1 <;> simp_all
    rw [← hexp]
    gcongr
    simp only [h, lam]
    nlinarith
  have hB : ∀ x, mk L i q φ x = some false → r * Real.exp (h x) ≤ 1/r^2 := by
    intro x hx
    have h1 : cw L q φ (x i) ≤ -1/2 := by
      unfold mk at hx; split_ifs at hx with h1 h2 <;> simp_all
    rw [← hexp]
    gcongr
    simp only [h, lam]
    nlinarith
  let u := 12*Real.pi*(Real.log r/r)
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have huU : u ≤ 12*Real.pi := by
    have : Real.log r/r ≤ 1 := (div_le_one hr0).mpr hlr
    simp only [u]; nlinarith
  have hδ : ∀ (e : Tor L × Fin 3) (a : Tor L → Bool), |en h a - en h (a ∘ tau L e)| ≤ u := by
    intro e a
    refine (en_swap h _ _ a).trans ?_
    simp only [h, tip, ← mul_sub, abs_mul, abs_of_pos hlam]
    have h1 : |cw L q φ (e.1 i) - cw L q φ (e.1 i + if i = e.2 then 1 else 0)| ≤ 2*Real.pi*q/L := by
      split_ifs
      · exact cw_step L q φ _
      · rw [show e.1 i + 0 = e.1 i by ring, sub_self, abs_zero]; positivity
    calc _ ≤ lam * (2*Real.pi*q/L) := by gcongr
      _ = u := by simp only [lam, u, hrdef]; field_simp; ring
  have hinv : ∀ e : Tor L × Fin 3, tau L e * tau L e = 1 := fun e => Equiv.swap_mul_self _ _
  have hmain := conv_bound (tau L) hinv g hg (mk L i q φ) r hr h (fun _ => 1/r^2)
    (fun _ => by positivity) hA hB (fun _ => u) hδ (f0 L) (fun _ => rfl)
  have hW : 0 ≤ totf (tau L) g (f0 L) := by
    rw [tot_eq]; exact Finset.sum_nonneg fun σ _ => mul_nonneg (f0_nonneg L σ) (ww_nonneg _ hg σ)
  have hcard : (Fintype.card (Tor L):ℝ) = (L:ℝ)^3 := by simp [Tor, ZMod.card]
  have hsum : (∑ _x : Tor L, 1/r^2) + g * ∑ _e : Tor L × Fin 3, (Real.cosh u - 1) ≤
      Real.log r * (C4 g * ((L:ℝ)^3 * (Real.log r/r^2))) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, hcard]
    have hc := cosh_sub_le u (12*Real.pi) hu0 huU
    have h1 : (1:ℝ) ≤ 4 * Real.log r^2 := by nlinarith
    calc _ ≤ (L:ℝ)^3 * (4 * Real.log r^2/r^2) +
          g * ((L:ℝ)^3 * ((3:ℕ):ℝ) * (u^2 * Real.exp ((12*Real.pi)^2/2))) := by gcongr
      _ = _ := by simp only [u, C4]; push_cast; field_simp
  have hl0 : 0 < Real.log r := by linarith
  refine le_of_mul_le_mul_left (hmain.trans ((mul_le_mul_of_nonneg_right hsum hW).trans (le_of_eq ?_))) hl0
  ring

/-- 盒子。 -/
def bx (R : ℝ) : Set (Fin 3 → ℤ) := {z | ∀ i, |(z i:ℝ)| < R/2}
def md (z : Fin 3 → ℤ) : Tor L := fun i => (z i : ZMod L)

lemma sep (R : ℝ) (hR : 4 ≤ R) (x y : Tor L) (h : ∀ z ∈ bx R, y ≠ x + md L z) :
    ∃ (i : Fin 3) (p : Fin 6) (k : ℕ), k < L ∧ (2:ℝ)^k ≤ L/(3*R/4) ∧
      mk L i (2^k) (Real.pi*(p.val:ℝ)/3) x = some true ∧
      mk L i (2^k) (Real.pi*(p.val:ℝ)/3) y = some false := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpi := Real.pi_pos
  let z : Fin 3 → ℤ := fun i => (y i - x i).valMinAbs
  have hy : y = x + md L z := by
    funext i
    simp [md, z]
  have hz : z ∉ bx R := fun hz => h z hz hy
  simp only [bx, Set.mem_setOf_eq, not_forall, not_lt] at hz
  obtain ⟨i, hi⟩ := hz
  have hhalf : |(z i:ℝ)| ≤ L/2 := by
    have h1 := ZMod.natAbs_valMinAbs_le (y i - x i)
    have h2 : 2 * (z i).natAbs ≤ L := by simp only [z]; omega
    have h3 : (2:ℝ) * ((z i).natAbs:ℝ) ≤ L := by exact_mod_cast h2
    rw [Nat.cast_natAbs, Int.cast_abs] at h3
    linarith
  have hz0 : 0 < |(z i:ℝ)| := by linarith
  obtain ⟨k, hk1, hk2⟩ := dyadic (|(z i:ℝ)|/L) (by positivity) (by rw [div_le_iff₀ hL]; linarith)
  have hk3 : (2:ℝ)^k * |(z i:ℝ)| ≤ 2/3*L := by
    rw [← mul_div_assoc, div_le_iff₀ hL] at hk2; exact hk2
  have hkR : (2:ℝ)^k * (3*R/4) ≤ L := by
    have : (2:ℝ)^k * (R/2) ≤ (2:ℝ)^k * |(z i:ℝ)| := by gcongr
    nlinarith
  have hkL : k < L := by
    have h1 : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2:ℝ)^k * 1 ≤ (2:ℝ)^k * (3*R/4) := by gcongr; linarith
    have : (k:ℝ) < L := by linarith
    exact_mod_cast this
  have hq : (((2^k : ℕ)):ℝ) = 2^k := by push_cast; rfl
  have hΘ : |2*Real.pi*((2^k : ℕ):ℝ)*(z i:ℝ)/L| = 2*Real.pi*(2^k*(|(z i:ℝ)|/L)) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos (show 0 < 2*Real.pi by positivity), hq,
      abs_of_pos (show (0:ℝ) < 2^k by positivity)]
    ring
  obtain ⟨p, hp1, hp2⟩ := phase (2*Real.pi*((2^k : ℕ):ℝ)*((x i).val:ℝ)/L) (2*Real.pi*((2^k : ℕ):ℝ)*(z i:ℝ)/L)
    (by rw [hΘ]; nlinarith) (by rw [hΘ]; nlinarith)
  refine ⟨i, p, k, hkL, by rw [le_div_iff₀ (by positivity)]; exact hkR, ?_, ?_⟩
  · unfold mk
    rw [ite_eq_left]; exact hp1
  · have e : cw L (2^k) (Real.pi*(p.val:ℝ)/3) (y i) ≤ -1/2 := by
      rw [show y i = x i + ((z i : ℤ) : ZMod L) from congrFun hy i, cw_add]
      exact hp2
    unfold mk
    rw [ite_eq_right (by linarith), ite_eq_left e]

def ex (R : ℝ) (n : ℕ) (σ : Equiv.Perm (Tor L)) (x : Tor L) : Prop :=
  ∃ j ≤ n, ∀ z ∈ bx R, (σ^j) x ≠ x + md L z

open Classical in
lemma ex_count (R : ℝ) (hR : 4 ≤ R) (n : ℕ) (σ : Equiv.Perm (Tor L)) :
    (∑ x, if ex L R n σ x then (1:ℝ) else 0) ≤
      ∑ i : Fin 3, ∑ p : Fin 6, ∑ k ∈ (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/(3*R/4)),
        (n:ℝ) * (CA σ (mk L i (2^k) (Real.pi*(p.val:ℝ)/3))).card := by
  let S := (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/(3*R/4))
  let G : Fin 3 × Fin 6 × ℕ → Finset (Tor L) := fun t => Finset.univ.filter fun x =>
    mk L t.1 (2^t.2.2) (Real.pi*(t.2.1.val:ℝ)/3) x = some true ∧
      ∃ j ≤ n, mk L t.1 (2^t.2.2) (Real.pi*(t.2.1.val:ℝ)/3) ((σ^j) x) = some false
  have hsub : (Finset.univ.filter fun x => ex L R n σ x) ⊆
      (Finset.univ ×ˢ (Finset.univ ×ˢ S)).biUnion G := by
    intro x hx
    obtain ⟨j, hj, hz⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i, p, k, h1, h2, h3, h4⟩ := sep L R hR x _ hz
    refine Finset.mem_biUnion.mpr ⟨(i, p, k), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter, Finset.mem_range]
      exact ⟨h1, h2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, j, hj, h4⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ t ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ S) : Finset (Fin 3 × Fin 6 × ℕ)), (G t).card ≤
      ∑ t ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ S) : Finset (Fin 3 × Fin 6 × ℕ)),
        n * (CA σ (mk L t.1 (2^t.2.2) (Real.pi*(t.2.1.val:ℝ)/3))).card :=
    Finset.sum_le_sum fun t _ => exit_count σ _ n
  have h3 := h1.trans h2
  rw [Finset.sum_product] at h3
  simp only [Finset.sum_product] at h3
  have e : (∑ x, if ex L R n σ x then (1:ℝ) else 0) = ((Finset.univ.filter fun x => ex L R n σ x).card:ℝ) := by
    simp
  rw [e]
  have h4 := (Nat.cast_le (α := ℝ)).mpr h3
  push_cast at h4
  exact h4

lemma tot_mono {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X) {g : ℝ}
    (hg : 0 ≤ g) {f f' : Equiv.Perm X → ℝ} (h : ∀ σ, f σ ≤ f' σ) : totf τ g f ≤ totf τ g f' := by
  rw [tot_eq, tot_eq]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (h σ) (ww_nonneg τ hg σ)

lemma tot_sum {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X) (g : ℝ)
    (s : Finset J) (F : J → Equiv.Perm X → ℝ) :
    totf τ g (fun σ => ∑ a ∈ s, F a σ) = ∑ a ∈ s, totf τ g (F a) := by
  simp only [tot_eq, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma tot_mul {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X) (g c : ℝ)
    (f : Equiv.Perm X → ℝ) : totf τ g (fun σ => c * f σ) = c * totf τ g f := by
  simp only [tot_eq, Finset.mul_sum, mul_assoc]

open Classical in
theorem fv_sum (g : ℝ) (hg : 0 ≤ g) (R : ℝ) (hR : 4 ≤ R) (n : ℕ) :
    ∑ x, totf (tau L) g (fun σ => f0 L σ * if ex L R n σ x then (1:ℝ) else 0) ≤
      (L:ℝ)^3 * (64 * C4 g * (n * (Real.log R/R^2)) * totf (tau L) g (f0 L)) := by
  have hpi := Real.pi_pos
  have hLp : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL : (0:ℝ) < L := by exact_mod_cast hLp
  have hC : 0 ≤ C4 g := by unfold C4; positivity
  have hW : 0 ≤ totf (tau L) g (f0 L) := by
    rw [tot_eq]; exact Finset.sum_nonneg fun σ _ => mul_nonneg (f0_nonneg L σ) (ww_nonneg _ hg σ)
  set W := totf (tau L) g (f0 L) with hWdef
  set S := (Finset.range L).filter (fun k => (2:ℝ)^k ≤ L/(3*R/4)) with hS
  rw [← tot_sum]
  have h1 : totf (tau L) g (fun σ => ∑ x, f0 L σ * if ex L R n σ x then (1:ℝ) else 0) ≤
      totf (tau L) g (fun σ => ∑ i : Fin 3, ∑ p : Fin 6, ∑ k ∈ S,
        (n:ℝ) * (f0 L σ * (CA σ (mk L i (2^k) (Real.pi*(p.val:ℝ)/3))).card)) := by
    refine tot_mono _ hg fun σ => ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (ex_count L R hR n σ) (f0_nonneg L σ)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  refine h1.trans ?_
  simp only [tot_sum, tot_mul]
  have h2 : ∀ (i : Fin 3) (p : Fin 6), ∑ k ∈ S, (n:ℝ) *
      totf (tau L) g (fun σ => f0 L σ * (CA σ (mk L i (2^k) (Real.pi*(p.val:ℝ)/3))).card) ≤
      n * (C4 g * (L:ℝ)^3 * (2 * (Real.log (3*R/4)/(3*R/4)^2)) * W) := by
    intro i p
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ k ∈ S, C4 g * (L:ℝ)^3 * (Real.log ((L:ℝ)/2^k)/((L:ℝ)/2^k)^2) * W := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_filter.mp hk).2
          have h := conv_torus L g hg i (2^k) (by positivity) (Real.pi*(p.val:ℝ)/3) (by
            push_cast
            rw [le_div_iff₀ (by positivity)]
            rw [le_div_iff₀ (by positivity)] at hk'
            have : (0:ℝ) < 2^k := by positivity
            nlinarith)
          push_cast at h
          refine h.trans (le_of_eq ?_)
          ring
      _ = C4 g * (L:ℝ)^3 * (∑ k ∈ S, Real.log ((L:ℝ)/2^k)/((L:ℝ)/2^k)^2) * W := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          gcongr
          exact dy_log L hLp (3*R/4) (by linarith)
  have hlog : Real.log (3*R/4)/(3*R/4)^2 ≤ 16/9 * (Real.log R/R^2) := by
    have h := Real.log_le_log (show 0 < 3*R/4 by linarith) (show 3*R/4 ≤ R by linarith)
    calc _ ≤ Real.log R/(3*R/4)^2 := by gcongr
      _ = _ := by field_simp; ring
  have hlogR : 0 ≤ Real.log R/R^2 := by
    have := Real.log_nonneg (show 1 ≤ R by linarith); positivity
  calc _ ≤ ∑ _i : Fin 3, ∑ _p : Fin 6, n * (C4 g * (L:ℝ)^3 * (2 * (Real.log (3*R/4)/(3*R/4)^2)) * W) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => h2 i p
    _ = 18 * (n * (C4 g * (L:ℝ)^3 * (2 * (Real.log (3*R/4)/(3*R/4)^2)) * W)) := by
        simp; ring
    _ ≤ 18 * (n * (C4 g * (L:ℝ)^3 * (2 * (16/9 * (Real.log R/R^2))) * W)) := by gcongr
    _ = _ := by ring

/-- 平移共轭。 -/
lemma net_conj {X I : Type} [Fintype X] [DecidableEq X] (τ : I → Equiv.Perm X) (ρ : Equiv.Perm X) (s : I → I)
    (h : ∀ i, τ (s i) = ρ * τ i * ρ⁻¹) {n : ℕ} (p : Fin n → I) :
    net τ (fun k => s (p k)) = ρ * net τ p * ρ⁻¹ := by
  have gen : ∀ (l : List (Fin n)) (a : Equiv.Perm X),
      l.foldl (fun a i => a.trans (τ (s (p i)))) (ρ * a * ρ⁻¹) =
        ρ * l.foldl (fun a i => a.trans (τ (p i))) a * ρ⁻¹ := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i l ih =>
      intro a
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      change τ (s (p i)) * (ρ * a * ρ⁻¹) = ρ * (τ (p i) * a) * ρ⁻¹
      rw [h]; group
  have := gen (List.finRange n) 1
  simpa [net] using this

lemma tot_conj {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X)
    (ρ : Equiv.Perm X) (s : I ≃ I)
    (h : ∀ i, τ (s i) = ρ * τ i * ρ⁻¹) (g : ℝ) (f : Equiv.Perm X → ℝ) :
    totf τ g f = totf τ g (fun σ => f (ρ * σ * ρ⁻¹)) := by
  unfold totf
  refine tsum_congr fun n => ?_
  congr 1
  rw [← (Equiv.piCongrRight fun _ : Fin n => s).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  change f (net τ (fun k => s (p k))) = f (ρ * net τ p * ρ⁻¹)
  rw [net_conj τ ρ s h p]

lemma f0_conj (ρ σ : Equiv.Perm (Tor L)) : f0 L (ρ * σ * ρ⁻¹) = f0 L σ := by
  unfold f0
  symm
  refine Fintype.sum_equiv (ρ.arrowCongr (Equiv.refl Bool)) _ _ fun u => ?_
  congr 1
  apply propext
  constructor
  · intro h
    funext x
    have := congrFun h (ρ⁻¹ x)
    simpa [Equiv.arrowCongr] using this
  · intro h
    funext x
    have := congrFun h (ρ x)
    simpa [Equiv.arrowCongr] using this

open Classical in
lemma ex_shift (g : ℝ) (R : ℝ) (n : ℕ) (x : Tor L) :
    totf (tau L) g (fun σ => f0 L σ * if ex L R n σ x then (1:ℝ) else 0) =
      totf (tau L) g (fun σ => f0 L σ * if ex L R n σ 0 then (1:ℝ) else 0) := by
  let ρ : Equiv.Perm (Tor L) := Equiv.addRight x
  let s : (Tor L × Fin 3) ≃ (Tor L × Fin 3) := ρ.prodCongr (Equiv.refl _)
  have hs : ∀ e, tau L (s e) = ρ * tau L e * ρ⁻¹ := by
    intro e
    have h1 : tip (s e) = ρ (tip e) := by
      funext i
      simp only [tip, s, ρ, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply, Pi.add_apply]
      ring
    unfold tau
    rw [h1, show (s e).1 = ρ e.1 from rfl, Equiv.swap_apply_apply]
  rw [tot_conj (tau L) ρ s hs]
  congr 1
  funext σ
  rw [f0_conj]
  congr 1
  have : ex L R n (ρ * σ * ρ⁻¹) x ↔ ex L R n σ 0 := by
    unfold ex
    refine exists_congr fun j => and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ => ?_
    have h0 : ρ⁻¹ x = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; simp [ρ]
    rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h0]
    change (σ^j) 0 + x ≠ x + md L z ↔ _
    rw [add_comm x, zero_add]
    exact not_congr (add_left_inj _)
  simp only [this]

open Classical in
/-- 有限体积的出界概率界。 -/
theorem fv (g : ℝ) (hg : 0 ≤ g) (R : ℝ) (hR : 4 ≤ R) (n : ℕ) :
    totf (tau L) g (fun σ => f0 L σ * if ex L R n σ 0 then (1:ℝ) else 0) ≤
      64 * C4 g * (n * (Real.log R/R^2)) * totf (tau L) g (f0 L) := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h := fv_sum L g hg R hR n
  simp only [ex_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hcard : (Fintype.card (Tor L):ℝ) = (L:ℝ)^3 := by simp [Tor, ZMod.card]
  rw [hcard] at h
  exact le_of_mul_le_mul_left h (by positivity)

end torus
end FSM
end

section
namespace FSM
open Function Equiv Fintype Filter Topology
variable {X C : Type}

/- 以下四条轨道计数引理取自已核验模块 Conjectures.EdgePublic.FerroCycleTiltSubextensiveCost。 -/
theorem period [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) :
    ((List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0 =
      minimalPeriod σ x := by
  let s := (List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))
  have hs : minimalPeriod σ x ∈ s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le minimalPeriod_le_card),
      decide_eq_true ⟨minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _), by
        rw [Perm.coe_pow,iterate_minimalPeriod]⟩⟩
  have hp : s.Pairwise (· ≤ ·) := (List.pairwise_lt_range.sublist
    (show s.Sublist (List.range (card X+1)) from List.filter_sublist)).imp fun h => h.le
  have step : ∀ j ∈ s, minimalPeriod σ x ≤ j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    rw [Perm.coe_pow] at h₂
    exact IsPeriodicPt.minimalPeriod_le h₁ h₂
  change s.headD 0 = _
  have he : s.headD 0 = s.head (List.ne_nil_of_mem hs) := by
    simp [List.head?_eq_some_head (List.ne_nil_of_mem hs)]
  rw [he]
  exact le_antisymm (hp.rel_head hs) (step _ (List.head_mem _))

noncomputable def orb (σ : Perm X) (x : X) : Set.range (periodicOrbit σ) :=
  ⟨_,x,rfl⟩

theorem orbEq [Fintype X] (σ : Perm X) (x y : X) :
    orb σ x = orb σ y ↔ ∃ n, (σ : X → X)^[n] x = y := by
  have hp := σ.injective.mem_periodicPts x
  constructor
  · intro e
    rw [← mem_periodicOrbit_iff hp]
    have he : periodicOrbit σ x = periodicOrbit σ y := congrArg Subtype.val e
    exact he.symm ▸ self_mem_periodicOrbit (σ.injective.mem_periodicPts y)
  · rintro ⟨n,rfl⟩
    exact Subtype.ext (periodicOrbit_apply_iterate_eq hp n).symm

theorem orbCount [Fintype X] (σ : Perm X) (q : ℕ) :
    (∏ x, (q:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      (q:ℝ) ^ (Nat.card (Set.range (periodicOrbit σ))) := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, ← Fintype.prod_fiberwise (orb σ)]
  have er : (q:ℝ) ^ card Y = ∏ _ : Y, (q:ℝ) := by simp
  rw [er]
  refine Finset.prod_congr rfl ?_
  intro y _
  obtain ⟨x,rfl⟩ : ∃ x, orb σ x = y := by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hp := σ.injective.mem_periodicPts x
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  let e : Fin (minimalPeriod σ x) → {r // orb σ r = orb σ x} :=
    fun i => ⟨(σ : X → X)^[i.val] x, ((orbEq _ _ _).mpr ⟨_,rfl⟩).symm⟩
  have hi : Injective e := fun i j h => Fin.ext
    (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h))
  have hu : Surjective e := by
    rintro ⟨r,hr⟩
    obtain ⟨i,rfl⟩ := (orbEq _ _ _).mp hr.symm
    exact ⟨⟨_,Nat.mod_lt i hn⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩
  rw [← (Equiv.ofBijective e ⟨hi,hu⟩).prod_comp]
  change (∏ i : Fin (minimalPeriod σ x),
    (q:ℝ)^((1:ℝ)/minimalPeriod σ ((σ : X → X)^[i.val] x))) = _
  simp only [minimalPeriod_apply_iterate hp,Finset.prod_const,Finset.card_univ,card_fin]
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_one]

theorem colorCount [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C] (σ : Perm X) :
    (∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      ∑ u : X → C, if u ∘ σ = u then (1:ℝ) else 0 := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  let e : (Y → C) → {u : X → C // u ∘ σ = u} := fun f =>
    ⟨f ∘ orb σ,funext fun x => congrArg f ((orbEq _ _ _).mpr ⟨1,rfl⟩).symm⟩
  have h : Surjective (orb σ) := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hi : Injective e := by
    intro f g he
    funext y
    obtain ⟨x,rfl⟩ := h y
    exact congrFun (congrArg Subtype.val he) x
  have hu : Surjective e := by
    rintro ⟨u,hu⟩
    choose r hr using h
    refine ⟨fun y => u (r y),Subtype.ext (funext fun x => ?_)⟩
    change u (r (orb σ x)) = u x
    obtain ⟨i,hi⟩ := (orbEq _ _ _).mp (hr (orb σ x)).symm
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',show ∀ z, u (σ z) = u z from congrFun hu,ih]
  have hc := Fintype.card_congr (Equiv.ofBijective e ⟨hi,hu⟩)
  rw [Fintype.card_fun,Fintype.card_subtype (fun u : X → C => u ∘ σ = u)] at hc
  rw [orbCount,Nat.card_eq_fintype_card,← Nat.cast_pow,hc,← Finset.sum_filter]
  simp

end FSM
end

section
namespace FSM
open Filter Topology MeasureTheory

lemma f0_wt (L : ℕ) [NeZero L] (σ : Equiv.Perm (Tor L))
    (dec : ∀ (x : Tor L) (j : ℕ), Decidable (0 < j ∧ (σ^j) x = x)) :
    (∏ x : Tor L, (2*Real.cosh (0*((((List.range (L^3+1)).filter
      (fun j => @decide _ (dec x j))).headD 0 : ℕ):ℝ)/2))^((1:ℝ)/(((List.range (L^3+1)).filter
      (fun j => @decide _ (dec x j))).headD 0 : ℕ))) = f0 L σ := by
  have hcard : Fintype.card (Tor L) = L^3 := by simp [Tor, ZMod.card]
  have h := colorCount (C := Bool) σ
  unfold f0
  rw [← h]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hp := period σ x
  rw [hcard] at hp
  have hd : ((List.range (L^3+1)).filter (fun j => @decide _ (dec x j))).headD 0 =
      Function.minimalPeriod σ x := by
    rw [← hp]; congr!
  simp only [hd]
  simp

lemma W_pos (L : ℕ) [NeZero L] (g : ℝ) (hg : 0 ≤ g) : 0 < totf (tau L) g (f0 L) := by
  have h := (tot_summable (tau L) g (f0 L)).le_tsum 0 fun n _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => f0_nonneg L _)
  have h1 : (0:ℝ) < f0 L 1 := by
    unfold f0
    refine Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    simp
  refine lt_of_lt_of_le ?_ h
  simpa [net] using h1

lemma bx_finite (R : ℝ) : (bx R).Finite := by
  refine Set.Finite.subset (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-⌈R⌉) ⌈R⌉).finite_toSet ?_
  intro z hz
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h := abs_lt.mp (hz i)
  have hc := Int.le_ceil R
  have h0 : 0 < R := by have := abs_nonneg (z i:ℝ); have := hz i; linarith
  constructor
  · have : (-(⌈R⌉:ℝ)) ≤ (z i:ℝ) := by linarith
    exact_mod_cast this
  · have : (z i:ℝ) ≤ (⌈R⌉:ℝ) := by linarith
    exact_mod_cast this

open Classical in
noncomputable def lift (L : ℕ) (R : ℝ) (t : Tor L) : Fin 3 → ℤ :=
  if t = 0 then 0 else if h : ∃ z ∈ bx R, t = 0 + md L z then h.choose else 0

lemma lift_spec (L : ℕ) (R : ℝ) (hR : 0 < R) (t : Tor L) (h : ∃ z ∈ bx R, t = 0 + md L z) :
    lift L R t ∈ bx R ∧ md L (lift L R t) = t := by
  classical
  unfold lift
  by_cases h0 : t = 0
  · rw [ite_eq_left h0, h0]
    refine ⟨fun i => by simpa using hR, ?_⟩
    funext i; simp [md]
  · rw [ite_eq_right h0, dite_eq_left h]
    refine ⟨h.choose_spec.1, ?_⟩
    have := h.choose_spec.2
    rw [zero_add] at this
    exact this.symm

open Classical in
theorem lim_bound (g : ℝ) (hg : 0 ≤ g) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm (Fin 3 → ℤ))
    (hπ : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hav : ∀ (B : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → (Fin 3 → ℤ)),
      Tendsto (fun l : ℕ => totf (tau (l+3)) g (fun σ => f0 (l+3) σ *
        if ∀ x ∈ B, σ (md (l+3) x) = md (l+3) (f x) then (1:ℝ) else 0) / totf (tau (l+3)) g (f0 (l+3)))
        atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal))
    (R : ℝ) (hR : 4 ≤ R) (n : ℕ) :
    (μ {ω | ∃ j ≤ n, R ≤ Real.sqrt (∑ i, (((π ω^j) 0 i : ℤ):ℝ)^2)}).toReal ≤
      64 * C4 g * (n * (Real.log R/R^2)) := by
  let Z := Fin 3 → ℤ
  have hR0 : 0 < R := by linarith
  let good : (Fin (n+1) → Z) → Prop := fun p =>
    p 0 = 0 ∧ ∃ f : Z → Z, ∀ j : Fin n, f (p j.castSucc) = p j.succ
  let P : Finset (Fin (n+1) → Z) := (Fintype.piFinset fun _ => (bx_finite R).toFinset).filter good
  let nx : (Fin (n+1) → Z) → Z → Z := fun p => if h : good p then h.2.choose else id
  have hnx : ∀ p ∈ P, ∀ j : Fin n, nx p (p j.castSucc) = p j.succ := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    simp only [nx, dite_eq_left h]
    exact h.2.choose_spec
  let B : (Fin (n+1) → Z) → Finset Z := fun p => Finset.univ.image fun j : Fin n => p j.castSucc
  let E : (Fin (n+1) → Z) → Set Ω := fun p => {ω | ∀ x ∈ B p, π ω x = nx p x}
  have hE : ∀ p ∈ P, ∀ ω ∈ E p, ∀ j : Fin (n+1), (π ω^(j:ℕ)) 0 = p j := by
    intro p hp ω hω j
    have h0 := (Finset.mem_filter.mp hp).2.1
    induction j using Fin.induction with
    | zero => simpa using h0.symm
    | succ j ih =>
      have h1 := hω (p j.castSucc) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      rw [hnx p hp] at h1
      rw [Fin.val_succ, pow_succ', Equiv.Perm.mul_apply]
      rw [Fin.val_castSucc] at ih
      rw [ih, h1]
  have hEm : ∀ p, MeasurableSet (E p) := by
    intro p
    have : E p = ⋂ x ∈ B p, {ω | π ω x = nx p x} := by ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun x _ => hπ _ _
  let S : Set Ω := ⋃ p ∈ P, E p
  have hSm : MeasurableSet S := Finset.measurableSet_biUnion _ fun p _ => hEm p
  have hsub : {ω | ∃ j ≤ n, R ≤ Real.sqrt (∑ i, (((π ω^j) 0 i : ℤ):ℝ)^2)} ⊆ Sᶜ := by
    rintro ω ⟨j, hj, hr⟩ hS
    simp only [S, Set.mem_iUnion] at hS
    obtain ⟨p, hp, hω⟩ := hS
    have h1 := hE p hp ω hω ⟨j, by omega⟩
    simp only at h1
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 ⟨j, by omega⟩
    rw [Set.Finite.mem_toFinset, ← h1] at h2
    have h3 : ∑ i, (((π ω^j) 0 i : ℤ):ℝ)^2 < R^2 := by
      have h4 : ∀ i, (((π ω^j) 0 i : ℤ):ℝ)^2 ≤ (R/2)^2 := by
        intro i
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h2 i).le 2
      have h5 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => h4 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      rw [show ((3:ℕ):ℝ) = 3 by norm_num] at h5
      nlinarith
    have h6 := (Real.sqrt_lt' hR0).mpr h3
    linarith
  have hdis : Set.PairwiseDisjoint (P : Set (Fin (n+1) → Z)) E := by
    intro p hp p' hp' hne
    refine Set.disjoint_left.mpr fun ω h h' => hne ?_
    funext j
    rw [← hE p hp ω h j, ← hE p' hp' ω h' j]
  have hμS : (μ S).toReal = ∑ p ∈ P, (μ (E p)).toReal := by
    rw [measure_biUnion_finset hdis fun p _ => hEm p, ENNReal.toReal_sum fun p _ => measure_ne_top _ _]
  have hlim := tendsto_finsetSum P fun p _ => hav (B p) (nx p)
  have hfin : ∀ l : ℕ, 1 - 64 * C4 g * (n * (Real.log R/R^2)) ≤
      ∑ p ∈ P, totf (tau (l+3)) g (fun σ => f0 (l+3) σ *
        if ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) then (1:ℝ) else 0) /
          totf (tau (l+3)) g (f0 (l+3)) := by
    intro l
    have hW := W_pos (l+3) g hg
    have hfv := fv (l+3) g hg R hR n
    have hpt : ∀ σ : Equiv.Perm (Tor (l+3)), f0 (l+3) σ ≤
        f0 (l+3) σ * (if ex (l+3) R n σ 0 then (1:ℝ) else 0) +
        ∑ p ∈ P, f0 (l+3) σ * (if ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) then (1:ℝ) else 0) := by
      intro σ
      have hf := f0_nonneg (l+3) σ
      have hnn : ∀ p ∈ P, 0 ≤ f0 (l+3) σ *
          (if ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) then (1:ℝ) else 0) := fun p _ =>
        mul_nonneg hf (by split_ifs <;> norm_num)
      by_cases hx : ex (l+3) R n σ 0
      · rw [ite_eq_left hx, mul_one]
        have := Finset.sum_nonneg hnn
        linarith
      · rw [ite_eq_right hx, mul_zero, zero_add]
        have hs : ∀ j ≤ n, ∃ z ∈ bx R, (σ^j) 0 = 0 + md (l+3) z := by
          intro j hj
          by_contra! hno
          exact hx ⟨j, hj, hno⟩
        let p : Fin (n+1) → Z := fun j => lift (l+3) R ((σ^(j:ℕ)) 0)
        have hp1 : ∀ j : Fin (n+1), p j ∈ bx R ∧ md (l+3) (p j) = (σ^(j:ℕ)) 0 := fun j =>
          lift_spec _ R hR0 _ (hs j (by omega))
        have hstep : ∀ j : Fin n, σ (md (l+3) (p j.castSucc)) = (σ^((j.succ : Fin (n+1)):ℕ)) 0 := by
          intro j
          rw [(hp1 _).2, Fin.val_succ, Fin.val_castSucc, pow_succ', Equiv.Perm.mul_apply]
        have hpP : p ∈ P := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]; exact (hp1 j).1
          · simp [p, lift]
          · refine ⟨fun z => lift (l+3) R (σ (md (l+3) z)), fun j => ?_⟩
            simp only [hstep]
            rfl
        have hc : ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          rw [hnx p hpP, hstep, (hp1 _).2]
        have h1 := Finset.single_le_sum hnn hpP
        rw [ite_eq_left hc, mul_one] at h1
        exact h1
    have h2 := tot_mono (tau (l+3)) hg hpt
    have h3 : totf (tau (l+3)) g (fun σ =>
        f0 (l+3) σ * (if ex (l+3) R n σ 0 then (1:ℝ) else 0) +
        ∑ p ∈ P, f0 (l+3) σ * (if ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) then (1:ℝ) else 0)) =
        totf (tau (l+3)) g (fun σ => f0 (l+3) σ * (if ex (l+3) R n σ 0 then (1:ℝ) else 0)) +
        ∑ p ∈ P, totf (tau (l+3)) g (fun σ => f0 (l+3) σ *
          (if ∀ x ∈ B p, σ (md (l+3) x) = md (l+3) (nx p x) then (1:ℝ) else 0)) := by
      rw [← tot_sum]
      simp only [tot_eq, add_mul, Finset.sum_add_distrib]
    rw [h3] at h2
    rw [← Finset.sum_div, le_div_iff₀ hW]
    linarith
  have h7 := ge_of_tendsto' hlim hfin
  rw [← hμS] at h7
  have h8 : (μ Sᶜ).toReal = 1 - (μ S).toReal := by
    have := probReal_compl_eq_one_sub (μ := μ) hSm
    simpa [Measure.real] using this
  have h9 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  linarith

end FSM
end

section
namespace FSM
open Filter Topology MeasureTheory

/-- 由可和的实数上界得 Borel–Cantelli。 -/
lemma bc {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    (b : ℕ → ℝ) (hb : Summable b) (h : ∀ k, (μ (A k)).toReal ≤ b k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ A k := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top hb.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k => ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A k))]
  exact ENNReal.ofReal_le_ofReal (h k)

lemma ratio_lim (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f n - c * Real.log n| ≤ ε * Real.log n + C) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop (nhds c) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨C, hC⟩ := h (η/2) (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hC.and (hlog.eventually_gt_atTop (2*C/η))).and (hlog.eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn.le
  rw [Real.dist_eq, show f n / Real.log n - c = (f n - c * Real.log n)/Real.log n by field_simp,
    abs_div, abs_of_pos h3, div_lt_iff₀ h3]
  rw [div_lt_iff₀ hη] at h2
  nlinarith

/-- 路径的确定性部分：最大值指数。 -/
lemma det1 (r : ℕ → ℝ)
    (h : ∀ q : ℕ, ∀ᶠ k : ℕ in atTop,
      (∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2-1/(q+1:ℝ))) → r j < 2^k) ∧
      ∃ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2+1/(q+1:ℝ))) + 1 ∧ 2^k ≤ r j) :
    Tendsto (fun n : ℕ => Real.log (sSup {s : ℝ | ∃ j ≤ n, r j = s})/Real.log n) atTop (nhds (1/2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hexp : ∀ t : ℝ, (2:ℝ)^t = Real.exp (Real.log 2 * t) := fun t => Real.rpow_def_of_pos (by norm_num) t
  have hexpn : ∀ k : ℕ, (2:ℝ)^k = Real.exp (Real.log 2 * k) := fun k => by
    rw [← hexp, Real.rpow_natCast]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbdd : ∀ n : ℕ, BddAbove {s : ℝ | ∃ j ≤ n, r j = s} := by
    intro n
    refine (((Finset.range (n+1)).image r).finite_toSet.subset ?_).bddAbove
    rintro s ⟨j, hj, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem r (Finset.mem_range.mpr (by omega)))
  · apply ratio_lim
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    set e := 1/((q:ℝ)+1) with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; have : (0:ℝ) ≤ q := by positivity
                           linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h q)
    refine ⟨2, ?_⟩
    filter_upwards [hlog.eventually_ge_atTop (3*(K+2)), eventually_ge_atTop 2] with n hn hn2
    have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0:ℝ) < n := by linarith
    have hK0 : (0:ℝ) ≤ K := by positivity
    set ℓ := Real.log n with hℓ
    have hexpℓ : Real.exp ℓ = n := Real.exp_log hn0
    -- 上界
    have hU : Real.log (sSup {s : ℝ | ∃ j ≤ n, r j = s}) ≤ ℓ/(2-e) + 1 ∧
        0 < sSup {s : ℝ | ∃ j ≤ n, r j = s} ∧ ℓ/(2+e) - 2 ≤ Real.log (sSup {s : ℝ | ∃ j ≤ n, r j = s}) := by
      let k := ⌊(ℓ - 1)/(Real.log 2*(2+e))⌋₊
      have hd : 0 < Real.log 2*(2+e) := by positivity
      have hd3 : Real.log 2*(2+e) ≤ 3 := by nlinarith
      have hx0 : 0 ≤ (ℓ - 1)/(Real.log 2*(2+e)) := div_nonneg (by linarith) hd.le
      have hk1 : (k:ℝ) * (Real.log 2*(2+e)) ≤ ℓ - 1 := (le_div_iff₀ hd).mp (Nat.floor_le hx0)
      have hk2 : ℓ - 1 < ((k:ℝ)+1) * (Real.log 2*(2+e)) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
      have hkK : K ≤ k := by
        apply Nat.le_floor
        rw [le_div_iff₀ hd]
        nlinarith
      obtain ⟨j, hj, hr⟩ := (hK k hkK).2
      have hjn : j ≤ n := by
        have h1 : (2:ℝ)^((k:ℝ)*(2+e)) ≤ Real.exp (ℓ - 1) := by
          rw [hexp]; apply Real.exp_le_exp.mpr; nlinarith
        have h2 : Real.exp (ℓ-1) + 1 ≤ n := by
          rw [Real.exp_sub, hexpℓ]
          have h3 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
          have h4 : (n:ℝ)/Real.exp 1 ≤ n/2 := by gcongr
          linarith
        have : (j:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have hlow : (2:ℝ)^k ≤ sSup {s : ℝ | ∃ j ≤ n, r j = s} :=
        hr.trans (le_csSup (hbdd n) ⟨j, hjn, rfl⟩)
      have hpos : 0 < sSup {s : ℝ | ∃ j ≤ n, r j = s} := lt_of_lt_of_le (by positivity) hlow
      refine ⟨?_, hpos, ?_⟩
      · let i := ⌈ℓ/(Real.log 2*(2-e))⌉₊
        have hd' : 0 < Real.log 2*(2-e) := mul_pos l2 (by linarith)
        have hi1 : ℓ ≤ i * (Real.log 2*(2-e)) := (div_le_iff₀ hd').mp (Nat.le_ceil _)
        have hℓ0 : 0 ≤ ℓ := by linarith
        have hi2 : (i:ℝ) < ℓ/(Real.log 2*(2-e)) + 1 := Nat.ceil_lt_add_one (div_nonneg hℓ0 hd'.le)
        have hiK : K ≤ i := by
          have h0 : Real.log 2*(2-e) ≤ 2 := by nlinarith
          have h1 : (K:ℝ) * (Real.log 2*(2-e)) ≤ K * 2 := by gcongr
          have h2 : (K:ℝ) * 2 ≤ ℓ := by linarith
          have : (K:ℝ) ≤ i := by
            by_contra! hc
            nlinarith
          exact_mod_cast this
        have hup : sSup {s : ℝ | ∃ j ≤ n, r j = s} ≤ 2^i := by
          have hne : {s : ℝ | ∃ j ≤ n, r j = s}.Nonempty := ⟨r 0, 0, Nat.zero_le _, rfl⟩
          apply csSup_le hne
          rintro s ⟨j, hj, rfl⟩
          refine ((hK i hiK).1 j ?_).le
          have hjn : (j:ℝ) ≤ n := by exact_mod_cast hj
          refine hjn.trans ?_
          rw [hexp, ← hexpℓ]
          apply Real.exp_le_exp.mpr; nlinarith
        have h1 := Real.log_le_log hpos hup
        rw [Real.log_pow] at h1
        have h2 : (ℓ/(Real.log 2*(2-e)) + 1) * Real.log 2 = ℓ/(2-e) + Real.log 2 := by
          have : 2-e ≠ 0 := by linarith
          field_simp
        nlinarith
      · have h1 := Real.log_le_log (by positivity) hlow
        rw [Real.log_pow] at h1
        have h2 : (ℓ-1)/(2+e) < (k+1) * Real.log 2 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        have h3 : (ℓ-1)/(2+e) ≥ ℓ/(2+e) - 1 := by
          rw [sub_div]
          have : 1/(2+e) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        linarith
    obtain ⟨h1, _, h2⟩ := hU
    have hℓ0 : 0 ≤ ℓ := by linarith
    have h3 : ℓ/(2-e) ≤ 1/2*ℓ + e*ℓ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hℓ0 he0.le, mul_nonneg (mul_nonneg hℓ0 he0.le) (sub_nonneg.mpr he1)]
    have h4 : 1/2*ℓ - e*ℓ ≤ ℓ/(2+e) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg hℓ0 he0.le, mul_nonneg (mul_nonneg hℓ0 he0.le) he0.le]
    have h5 : e*ℓ ≤ ε*ℓ := by gcongr
    rw [abs_le]; constructor <;> linarith

/-- 路径的确定性部分：首达时指数。 -/
lemma det2 (r : ℕ → ℝ)
    (h : ∀ q : ℕ, ∀ᶠ k : ℕ in atTop,
      (∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2-1/(q+1:ℝ))) → r j < 2^k) ∧
      ∃ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2+1/(q+1:ℝ))) + 1 ∧ 2^k ≤ r j) :
    Tendsto (fun R : ℕ => Real.log ((sInf {j : ℕ | (R:ℝ) ≤ r j} : ℕ):ℝ)/Real.log R) atTop (nhds 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hexp : ∀ t : ℝ, (2:ℝ)^t = Real.exp (Real.log 2 * t) := fun t => Real.rpow_def_of_pos (by norm_num) t
  have hexpn : ∀ k : ℕ, (2:ℝ)^k = Real.exp (Real.log 2 * k) := fun k => by
    rw [← hexp, Real.rpow_natCast]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  · apply ratio_lim
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    set e := 1/((q:ℝ)+1) with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; have : (0:ℝ) ≤ q := by positivity
                           linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h q)
    refine ⟨4, ?_⟩
    filter_upwards [hlog.eventually_ge_atTop (K+2), eventually_ge_atTop 2] with R hn hn2
    have hn2' : (2:ℝ) ≤ R := by exact_mod_cast hn2
    have hn0 : (0:ℝ) < R := by linarith
    have hK0 : (0:ℝ) ≤ K := by positivity
    set ℓ := Real.log R with hℓ
    have hexpℓ : Real.exp ℓ = R := Real.exp_log hn0
    have hℓ0 : 0 ≤ ℓ := by linarith
    let k := ⌈ℓ/Real.log 2⌉₊
    have hk1 : ℓ ≤ k * Real.log 2 := (div_le_iff₀ l2).mp (Nat.le_ceil _)
    have hk2 : (k:ℝ) < ℓ/Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hℓ0 l2.le)
    have hk3 : (k:ℝ) * Real.log 2 < ℓ + Real.log 2 := by
      have : (ℓ/Real.log 2 + 1) * Real.log 2 = ℓ + Real.log 2 := by field_simp
      nlinarith
    let i := ⌊ℓ/Real.log 2⌋₊
    have hi1 : (i:ℝ) * Real.log 2 ≤ ℓ := (le_div_iff₀ l2).mp (Nat.floor_le (div_nonneg hℓ0 l2.le))
    have hi2 : ℓ < ((i:ℝ)+1) * Real.log 2 := (div_lt_iff₀ l2).mp (Nat.lt_floor_add_one _)
    have hiK : K ≤ i := by
      apply Nat.le_floor
      rw [le_div_iff₀ l2]; nlinarith
    have hkK : K ≤ k := hiK.trans ((Nat.floor_le_ceil _))
    obtain ⟨j, hj, hr⟩ := (hK k hkK).2
    have hRj : (R:ℝ) ≤ r j := by
      refine le_trans ?_ hr
      rw [hexpn, ← hexpℓ]; apply Real.exp_le_exp.mpr; linarith
    have hne : {j : ℕ | (R:ℝ) ≤ r j}.Nonempty := ⟨j, hRj⟩
    set t := sInf {j : ℕ | (R:ℝ) ≤ r j} with ht
    have htj : t ≤ j := Nat.sInf_le hRj
    have htr : (R:ℝ) ≤ r t := Nat.sInf_mem hne
    have htlow : (2:ℝ)^((i:ℝ)*(2-e)) < t := by
      by_contra! hc
      have h1 := (hK i hiK).1 t hc
      have h2 : (2:ℝ)^i ≤ R := by
        rw [hexpn, ← hexpℓ]; apply Real.exp_le_exp.mpr; linarith
      linarith
    have hbig : (1:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2+e)) := Real.one_le_rpow (by norm_num) (by positivity)
    have htup : (t:ℝ) ≤ 2 * (2:ℝ)^((k:ℝ)*(2+e)) := by
      have : (t:ℝ) ≤ j := by exact_mod_cast htj
      linarith
    have ht0 : (0:ℝ) < t := lt_trans (by positivity) htlow
    have hl1 := Real.log_le_log ht0 htup
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)] at hl1
    have hl2 := Real.log_le_log (by positivity) htlow.le
    rw [Real.log_rpow (by norm_num)] at hl2
    have h5 : e*ℓ ≤ ε*ℓ := by gcongr
    have h6 := mul_le_mul_of_nonneg_right hk3.le (show 0 ≤ 2+e by linarith)
    have h7 := mul_le_mul_of_nonneg_right (show ℓ - Real.log 2 ≤ (i:ℝ) * Real.log 2 by linarith)
      (show 0 ≤ 2-e by linarith)
    have h8 : 0 ≤ e * Real.log 2 := by positivity
    have h9 : e * Real.log 2 ≤ 1 := by nlinarith
    have h10 := Real.log_two_lt_d9
    have g1 : Real.log t ≤ Real.log 2 + (2*ℓ + e*ℓ + 2*Real.log 2 + e*Real.log 2) := by
      refine hl1.trans (add_le_add_right ?_ _)
      calc _ = (k:ℝ) * Real.log 2 * (2+e) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have g2 : 2*ℓ - e*ℓ - 2*Real.log 2 + e*Real.log 2 ≤ Real.log t := by
      refine le_trans ?_ hl2
      calc _ = (ℓ - Real.log 2) * (2-e) := by ring
        _ ≤ _ := h7
        _ = _ := by ring
    rw [abs_le]; constructor <;> linarith

lemma sum1 (e C : ℝ) (he : 0 < e) : Summable fun k : ℕ => C * ((k:ℝ) * (2:ℝ)^(-(k:ℝ)*e)) := by
  apply Summable.mul_left
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2:ℝ)^(-e)) (by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine h.congr fun k => ?_
  rw [pow_one, ← Real.rpow_natCast ((2:ℝ)^(-e)), ← Real.rpow_mul (by norm_num)]
  congr 2; ring

/-- 随机部分：两侧尾界加 Borel–Cantelli。 -/
theorem prob_part {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Set Ω)
    (r : Ω → ℕ → ℝ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hU : ∀ R : ℝ, 4 ≤ R → ∀ n : ℕ, (μ {ω | ∃ j ≤ n, R ≤ r ω j}).toReal ≤ A * (n * (Real.log R/R^2)))
    (hL : ∀ R n : ℕ, 2 ≤ R → 1 ≤ n → (μ (H ∩ {ω | ∀ j ≤ n, r ω j < R})).toReal ≤ C * (R:ℝ)^2/n) :
    ∀ᵐ ω ∂μ, ω ∈ H → ∀ q : ℕ, ∀ᶠ k : ℕ in atTop,
      (∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2-1/(q+1:ℝ))) → r ω j < 2^k) ∧
      ∃ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2+1/(q+1:ℝ))) + 1 ∧ 2^k ≤ r ω j := by
  have main : ∀ q : ℕ, ∀ᵐ ω ∂μ, ω ∈ H → ∀ᶠ k : ℕ in atTop,
      (∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2-1/(q+1:ℝ))) → r ω j < 2^k) ∧
      ∃ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((k:ℝ)*(2+1/(q+1:ℝ))) + 1 ∧ 2^k ≤ r ω j := by
    intro q
    set e := 1/((q:ℝ)+1) with he
    have he0 : 0 < e := by positivity
    have hpow : ∀ k : ℕ, ((2:ℝ)^k)^2 = (2:ℝ)^((k:ℝ)*2) := fun k => by
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    have a1 := bc μ (fun k => {ω | ∃ j ≤ ⌊(2:ℝ)^(((k+2:ℕ):ℝ)*(2-e))⌋₊, (2:ℝ)^(k+2) ≤ r ω j})
      (fun k => A * (((k+2:ℕ):ℝ) * (2:ℝ)^(-((k+2:ℕ):ℝ)*e)))
      ((summable_nat_add_iff 2).mpr (sum1 e A he0)) (fun k => by
        refine (hU ((2:ℝ)^(k+2)) ?_ _).trans ?_
        · rw [pow_add]; have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
          linarith
        · refine mul_le_mul_of_nonneg_left ?_ hA
          have hf : ((⌊(2:ℝ)^(((k+2:ℕ):ℝ)*(2-e))⌋₊ : ℕ):ℝ) ≤ (2:ℝ)^(((k+2:ℕ):ℝ)*(2-e)) :=
            Nat.floor_le (by positivity)
          have hl : Real.log ((2:ℝ)^(k+2)) ≤ ((k+2:ℕ):ℝ) := by
            rw [Real.log_pow]
            have := Real.log_two_lt_d9
            have h0 : (0:ℝ) ≤ ((k+2:ℕ):ℝ) := by positivity
            nlinarith
          have hl0 : 0 ≤ Real.log ((2:ℝ)^(k+2)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
          calc _ ≤ (2:ℝ)^(((k+2:ℕ):ℝ)*(2-e)) * (((k+2:ℕ):ℝ)/((2:ℝ)^(k+2))^2) := by gcongr
            _ = ((k+2:ℕ):ℝ) * ((2:ℝ)^(((k+2:ℕ):ℝ)*(2-e)) / (2:ℝ)^(((k+2:ℕ):ℝ)*2)) := by
                rw [hpow]; ring
            _ = _ := by
                rw [← Real.rpow_sub (by norm_num)]; congr 2; ring)
    have a2 := bc μ (fun k => H ∩ {ω | ∀ j ≤ ⌈(2:ℝ)^(((k+2:ℕ):ℝ)*(2+e))⌉₊, r ω j < ((2^(k+2) : ℕ):ℝ)})
      (fun k => C * (((k+2:ℕ):ℝ) * (2:ℝ)^(-((k+2:ℕ):ℝ)*e)))
      ((summable_nat_add_iff 2).mpr (sum1 e C he0)) (fun k => by
        have hp : (0:ℝ) < (2:ℝ)^(((k+2:ℕ):ℝ)*(2+e)) := by positivity
        refine (hL (2^(k+2)) _ ?_ (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp).ne')).trans ?_
        · calc 2 = 2^1 := by norm_num
            _ ≤ 2^(k+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC
          have h1 : (1:ℝ) ≤ ((k+2:ℕ):ℝ) := by push_cast; have : (0:ℝ) ≤ k := by positivity
                                              linarith
          calc _ ≤ ((2:ℝ)^(k+2))^2 / (2:ℝ)^(((k+2:ℕ):ℝ)*(2+e)) := by
                push_cast
                gcongr
                have := Nat.le_ceil ((2:ℝ)^(((k+2:ℕ):ℝ)*(2+e)))
                push_cast at this
                exact this
            _ = 1 * (2:ℝ)^(-((k+2:ℕ):ℝ)*e) := by
                rw [hpow, ← Real.rpow_sub (by norm_num), one_mul]; congr 1; ring
            _ ≤ _ := by gcongr)
    filter_upwards [a1, a2] with ω h1 h2 hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine eventually_atTop.mpr ⟨N+2, fun k' hk' => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, k' = k+2 := ⟨k'-2, by omega⟩
    obtain ⟨h3, h4⟩ := hN k (by omega)
    constructor
    · intro j hj
      by_contra! hc
      exact h3 ⟨j, Nat.le_floor hj, hc⟩
    · by_contra! hc
      refine h4 ⟨hω, fun j hj => ?_⟩
      have hp : (0:ℝ) < (2:ℝ)^(((k+2:ℕ):ℝ)*(2+e)) := by positivity
      have h5 := hc j (((Nat.cast_le (α := ℝ)).mpr hj).trans (Nat.ceil_lt_add_one hp.le).le)
      push_cast
      exact h5
  filter_upwards [ae_all_iff.mpr main] with ω h hω q
  exact h q hω

end FSM
end

theorem Conjectures.EdgePublic.FerroOrbitExitExponents : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let press := fun β h : ℝ => fun l : ℕ =>
 Real.log (tot l β (wt h))/(V l:ℝ)-3*β/2
let mag := fun β m : ℝ => ∃ P : ℝ → ℝ,
 (∀ h, Filter.Tendsto (press β h) Filter.atTop (nhds (P h))) ∧
 (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d → |(P h-P 0)/h-m| < ε)

∀ β m : ℝ, 0 < β → mag β m →
0 < m →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (π : Ω → Equiv.Perm Z), (∀ x y, MeasurableSet {ω | π ω x = y}) →
 (∀ (B : Finset Z) (f : Z → Z), Filter.Tendsto (fun l => av l β 0
  (fun σ => if ∀ x ∈ B, σ (modL l x) = modL l (f x) then 1 else 0))
  Filter.atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)) →
let H := {ω | ∀ j : ℕ, 0 < j → (π ω^j) 0 ≠ 0}
let Xn := fun (ω : Ω) (j : ℕ) => (π ω^j) 0

0 < (μ H).toReal →
let prob := fun A : Set Ω => (μ (H ∩ A)).toReal/(μ H).toReal

let M := fun ω (n : ℕ) => sSup {r : ℝ | ∃ j ≤ n, rad (Xn ω j) = r}
let T := fun ω (R : ℕ) => sInf {j : ℕ | (R:ℝ) ≤ rad (Xn ω j)}
(∃ C : ℝ, 0 < C ∧ ∀ R n : ℕ, 2 ≤ R → 1 ≤ n →
 prob {ω | M ω n < (R:ℝ)} ≤ C*(R:ℝ)^2/n) →
prob {ω | Filter.Tendsto (fun n : ℕ => Real.log (M ω n)/Real.log n) Filter.atTop (nhds (1/2)) ∧
 Filter.Tendsto (fun R : ℕ => Real.log (T ω R)/Real.log R) Filter.atTop (nhds 2)} = 1)) := by
  classical
  intro X E V tip net len wt tot av press mag β m hβ _ _ Z modL same rad Ω inst μ prb π hπ hav H Xn hH prob M T
  rintro ⟨C, hC, hlow⟩
  have hg : 0 ≤ β/2 := by positivity
  have hwt : ∀ (l : ℕ) (σ : Equiv.Perm (X l)), wt 0 σ = FSM.f0 (l+3) σ :=
    fun l σ => FSM.f0_wt (l+3) σ _
  have htot : ∀ (l : ℕ) (f : Equiv.Perm (X l) → ℝ), tot l β f = FSM.totf (FSM.tau (l+3)) (β/2) f := by
    intro l f
    simp only [tot, FSM.totf, net, FSM.net, FSM.tau]
    congr!
  have hC4 : 0 < FSM.C4 (β/2) := by
    have := Real.pi_pos
    unfold FSM.C4; positivity
  have hmain := FSM.lim_bound (β/2) hg μ π hπ (by
    intro B f
    refine (hav B f).congr fun l => ?_
    simp only [av, htot, hwt]
    congr!
    exact funext (hwt l))
  have hM : ∀ ω n (R : ℝ), M ω n < R ↔ ∀ j ≤ n, rad (Xn ω j) < R := by
    intro ω n R
    have hfin : {r : ℝ | ∃ j ≤ n, rad (Xn ω j) = r}.Finite := by
      refine ((Finset.range (n+1)).image fun j => rad (Xn ω j)).finite_toSet.subset ?_
      rintro s ⟨j, hj, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hne : {r : ℝ | ∃ j ≤ n, rad (Xn ω j) = r}.Nonempty := ⟨_, 0, Nat.zero_le _, rfl⟩
    rw [hfin.csSup_lt_iff hne]
    constructor
    · intro h j hj; exact h _ ⟨j, hj, rfl⟩
    · rintro h s ⟨j, hj, rfl⟩; exact h j hj
  have hae := FSM.prob_part μ H (fun ω j => rad (Xn ω j)) (64 * FSM.C4 (β/2)) (C * (μ H).toReal)
    (by positivity) (by positivity) hmain (by
      intro R n hR hn
      have h := hlow R n hR hn
      simp only [prob, hM] at h
      rw [div_le_iff₀ hH] at h
      refine h.trans (le_of_eq ?_)
      ring)
  have hfull : μ (H ∩ {ω | Filter.Tendsto (fun n : ℕ => Real.log (M ω n)/Real.log n) Filter.atTop (nhds (1/2)) ∧
      Filter.Tendsto (fun R : ℕ => Real.log (T ω R)/Real.log R) Filter.atTop (nhds 2)}) = μ H := by
    apply MeasureTheory.measure_congr
    filter_upwards [hae] with ω hω
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, FSM.det1 (fun j => rad (Xn ω j)) (hω h), FSM.det2 (fun j => rad (Xn ω j)) (hω h)⟩
  simp only [prob]
  rw [hfull]
  exact div_self hH.ne'
