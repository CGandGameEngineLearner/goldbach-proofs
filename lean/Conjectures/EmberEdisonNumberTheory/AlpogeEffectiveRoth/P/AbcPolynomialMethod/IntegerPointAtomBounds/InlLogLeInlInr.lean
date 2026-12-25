import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial2

noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma logLeMul_32 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma unfoldLt_5 (hk : 1 ≤ k) : (0 : ℝ) < explicitBounds_33 k := by
  unfold explicitBounds_33; exact_mod_cast (show 0 < 4 * k by omega)

private lemma unfoldMulPosLt (hk : 1 ≤ k) : (0 : ℝ) < explicitBounds_26 n k := by
  unfold explicitBounds_26; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma logPos_40 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hJImpl : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (realInProof_60 : (q : ℝ) ≤ 2 * (explicitBounds_33 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ explicitBounds_49 k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at hJImpl; linarith
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Impl
  have hPowEqPowLePowRight_85 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hPowEqPowLePowRight_88 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hMLeIntermediateField : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have hmkImpl : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hPowEqPowLePowRight_88 hAevalGtElim]
  have hm1 : 1 ≤ m := by nlinarith
  have hJLeIsLocalRing : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have extInProof_4 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have hscImpl : (explicitBounds_33 k : ℝ) = 4 * k := by unfold explicitBounds_33; push_cast; ring
  have hPolynomialGtAlgebraMap : 0 < (explicitBounds_33 k : ℝ) * J := mul_pos (unfoldLt_5 hk) (by linarith)
  have hW : (explicitBounds_33 k : ℝ) * J ≤ J * J := by
    rw [hscImpl]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hq0Impl : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((explicitBounds_33 k : ℝ) * J) ^ 10) := Real.log_le_log hq0Impl realInProof_60
      _ = Real.log 2 + 10 * Real.log ((explicitBounds_33 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hPolynomialGtAlgebraMap.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := logLeMul_32 (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have h6Impl : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * extInProof_4
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [explicitBounds_49, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma logBound_702 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < explicitBounds_26 n k) :
    J / explicitBounds_26 n k ≤ logInProof_61 n k q J * Real.log q ∧
      (logInProof_61 n k q J : ℝ) * Real.log q ≤ J / explicitBounds_26 n k + Real.log q := by
  have h0 : 0 ≤ J / ((explicitBounds_26 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((explicitBounds_26 n k : ℝ) * Real.log q) * Real.log q = J / explicitBounds_26 n k := by
    field_simp
  unfold logInProof_61
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((explicitBounds_26 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / explicitBounds_26 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma expBound_31 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (Arithmetic.intLogHeight x) := by
  rw [Arithmetic.intLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma arithmeticEqLog_3 {U : ℤ} (h : 0 < U) : Arithmetic.intLogHeight U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [Arithmetic.intLogHeight, abs_of_pos (by linarith), max_eq_right h1]

private lemma logBound_306 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ Arithmetic.intLogHeight U := by
  rw [Arithmetic.intLogHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma arithmeticLeLog_4 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    Arithmetic.intLogHeight y ≤ i * Real.log q := by
  rw [Arithmetic.intLogHeight, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma logBound_293 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma supportLeCard_2 (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma mvPolynomialLePow (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} (hQc : 0 < AevalIdentitySubmoduleSystem)
    (hc : ∀ a, (AevalIdentitySubmoduleSystem : ℝ) * Arithmetic.intLogHeight (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / AevalIdentitySubmoduleSystem) * B ^ supportSup_4 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : Arithmetic.intLogHeight (U.coeff d) ≤ J / AevalIdentitySubmoduleSystem := by
    rw [le_div_iff₀ (by exact_mod_cast hQc)]; linarith [hc d]
  refine mul_le_mul ((expBound_31 _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ supportSup_4 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma arithmeticLeLog_8 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < explicitBounds_26 n k) {x : ℤ} {t : ℝ} (h : Arithmetic.intLogHeight x ≤ t * J) :
    Arithmetic.intLogHeight x ≤ ((logInProof_61 n k q J * ⌈(explicitBounds_26 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (logBound_702 (n := n) (k := k) (q := q) hL hJImpl hr).1
  calc Arithmetic.intLogHeight x ≤ t * J := h
    _ = ((explicitBounds_26 n k : ℝ) * t) * (J / explicitBounds_26 n k) := by field_simp
    _ ≤ (⌈(explicitBounds_26 n k : ℝ) * t⌉₊ : ℝ) * (logInProof_61 n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma mulIdentity_1399 (hk : 1 ≤ k) (x J : ℝ) :
    x / explicitBounds_33 k * (explicitBounds_33 k * J) = x * J ∧
      1 / (4 * (explicitBounds_33 k : ℝ)) * (explicitBounds_33 k * J) = J / 4 := by
  have := unfoldLt_5 hk
  constructor <;> field_simp

private lemma jLeMul_2 (hk : 1 ≤ k) {J : ℝ} (hJImpl : 0 ≤ J) : J ≤ explicitBounds_33 k * J :=
  le_mul_of_one_le_left hJImpl (by unfold explicitBounds_33; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma mulBoundInProof_406 {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hJImpl : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ explicitBounds_33 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (hJImpl.trans (jLeMul_2 hk hJImpl))

private lemma mulBoundInProof_184 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma logLeMul_25 {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (hJImpl : 0 ≤ J) (hr : (0 : ℝ) < explicitBounds_26 n k) (hη : Real.log q ≤ explicitBounds_49 k * J) :
    (logInProof_61 n k q J : ℝ) * Real.log q ≤ explicitBounds_47 n k * (explicitBounds_33 k * J) := by
  have h := (logBound_702 (n := n) (k := k) (q := q) hL hJImpl hr).2
  rw [explicitBounds_47, (mulIdentity_1399 hk _ _).1]
  linarith [show (1 / (explicitBounds_26 n k : ℝ) + explicitBounds_49 k) * J =
    J / explicitBounds_26 n k + explicitBounds_49 k * J by ring]

private lemma logLeArithmetic_3 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hLe_75 : Arithmetic.intLogHeight U ≤ J / 4) (hLogLeJ : Q' * Real.log q ≤ J) (hJImpl : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (explicitBounds_33 k : ℝ)) * (explicitBounds_33 k * J) ∧
      (Q' : ℝ) * (Arithmetic.intLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ explicitBounds_33 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have a2 := arithmeticLeLog_4 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(mulIdentity_1399 hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (Arithmetic.intLogHeight U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hLogLeJ
    _ ≤ explicitBounds_33 k * J := jLeMul_2 hk hJImpl

private lemma logLeArithmetic_4 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hLe_75 : Arithmetic.intLogHeight U ≤ J / 4) (hη : Real.log q ≤ explicitBounds_49 k * J) (hJImpl : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + explicitBounds_49 k) / explicitBounds_33 k * (explicitBounds_33 k * J) ∧
      (Q' : ℝ) * (Arithmetic.intLogHeight (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ explicitBounds_33 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mulBoundInProof_406 hk hJImpl
    (arithmeticLeLog_4 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(mulIdentity_1399 hk _ _).1]
  push_cast
  linarith [show (1 / 4 + explicitBounds_49 k) * J = J / 4 + explicitBounds_49 k * J by ring]

private lemma emodDefSubSubCancel {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma logLeArithmetic_5 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (hJImpl : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < explicitBounds_26 n k)
    (hη : Real.log q ≤ explicitBounds_49 k * J) :
    ((logInProof_61 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (explicitBounds_26 n k : ℝ) + 2 * explicitBounds_49 k) / explicitBounds_33 k * (explicitBounds_33 k * J) ∧
      (Q' : ℝ) * (Arithmetic.intLogHeight (((q : ℤ) ^ logInProof_61 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ logInProof_61 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((logInProof_61 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ explicitBounds_33 k * J := by
  obtain ⟨h1, -⟩ := logBound_293 hq hU
  have h2 := (logBound_702 (n := n) (k := k) (q := q) hL hJImpl hr).2
  refine ⟨?_, mulBoundInProof_406 hk hJImpl
    (arithmeticLeLog_4 (by omega) (emodDefSubSubCancel hU _ _ h1))⟩
  rw [(mulIdentity_1399 hk _ _).1]
  push_cast
  linarith [show (1 / (explicitBounds_26 n k : ℝ) + 2 * explicitBounds_49 k) * J =
    J / explicitBounds_26 n k + 2 * (explicitBounds_49 k * J) by ring]

private lemma logLeSupportSup {Q' AevalIdentitySubmoduleSystem q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hJImpl : 0 ≤ J)
    (hr : (0 : ℝ) < explicitBounds_26 n k)
    (hI : (logInProof_61 n k q J : ℝ) * Real.log q ≤ explicitBounds_47 n k * (explicitBounds_33 k * J))
    (realInProof_53 : (Q' : ℝ) * k ^ 2 ≤ J) (hAddBound_19 : Q' + 1 ≤ AevalIdentitySubmoduleSystem) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, Arithmetic.intLogHeight (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (toNatInProof_17 : Arithmetic.CharZeroCondition k AevalIdentitySubmoduleSystem J U)
    (hU : 0 < eval z U) :
    ((logInProof_61 n k q J * supportSup_4 (explicitBounds_20 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (supportSup_4 (explicitBounds_20 n k τ) U : ℝ) * explicitBounds_47 n k * (explicitBounds_33 k * J) ∧
      (Q' : ℝ) * (Arithmetic.intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logInProof_61 n k q J * supportSup_4 (explicitBounds_20 n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        explicitBounds_33 k * J := by
  refine ⟨mulBoundInProof_184 hI, ?_⟩
  set I := logInProof_61 n k q J
  set E := supportSup_4 (explicitBounds_20 n k τ) U
  have hq0Impl : 0 < q := by omega
  have hMulLeM : (0 : ℝ) < q := by exact_mod_cast hq0Impl
  have hQc : 0 < AevalIdentitySubmoduleSystem := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have hBBound_8 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ explicitBounds_20 n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos hMulLeM _), Real.log_pow]
    exact (expBound_31 _).trans (Real.exp_le_exp.2 (arithmeticLeLog_8 hL hJImpl hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (supportLeCard_2 U toNatInProof_17.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have hUInclusion : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((mvPolynomialLePow U z _ hB hBBound_8 hQc toNatInProof_17.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / AevalIdentitySubmoduleSystem + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / AevalIdentitySubmoduleSystem) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log hUInclusion h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := logBound_306 hq0Impl (logBound_293 hq hU).1
  rw [arithmeticEqLog_3 hU] at h5
  have h6Impl : Arithmetic.intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    arithmeticLeLog_4 hq0Impl (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have h8Impl : (Q' : ℝ) * (J / AevalIdentitySubmoduleSystem) ≤ J := by
    have hToNat : (0 : ℝ) < AevalIdentitySubmoduleSystem := by exact_mod_cast hQc
    calc (Q' : ℝ) * (J / AevalIdentitySubmoduleSystem) ≤ AevalIdentitySubmoduleSystem * (J / AevalIdentitySubmoduleSystem) := by gcongr; exact_mod_cast (by omega : Q' ≤ AevalIdentitySubmoduleSystem)
      _ = J := by field_simp
  have h9Impl : Arithmetic.intLogHeight ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / AevalIdentitySubmoduleSystem := by
    rw [sq]; linarith
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / AevalIdentitySubmoduleSystem) := mul_le_mul_of_nonneg_left h9Impl (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add realInProof_53 h8Impl
    _ ≤ explicitBounds_33 k * J := by unfold explicitBounds_33; push_cast; nlinarith

theorem inlLogLeInlInr (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {AevalIdentitySubmoduleSystem Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hJImpl : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ AevalIdentitySubmoduleSystem) (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hq : q.Prime)
    (realInProof_60 : (q : ℝ) ≤ 2 * (explicitBounds_33 k * J) ^ 10) (l : ExplicitBoundsCarrier_3 ι φ s) :
    inlLog n k q J τ z u l * Real.log q ≤ inlInr_40 n k τ u l * (explicitBounds_33 k * J) ∧
      Q' * (Arithmetic.intLogHeight (inlInr_43 n k q J z u l) - inlLog n k q J τ z u l * Real.log q) ≤
        explicitBounds_33 k * J := by
  have hk : 1 ≤ k := by omega
  have hq1Impl := hq.one_lt
  obtain ⟨hL, hη, hLogLeJ, realInProof_53, hJ0Impl⟩ := logPos_40 hk hJImpl hq1Impl realInProof_60
  have hr : (0 : ℝ) < explicitBounds_26 n k := unfoldMulPosLt hk
  have hI := logLeMul_25 (n := n) hk hL hJ0Impl.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨mulBoundInProof_184 hI,
      mulBoundInProof_406 hk hJ0Impl.le (arithmeticLeLog_8 hL hJ0Impl.le hr (hz l).1)⟩
  · refine ⟨hI, mulBoundInProof_406 hk hJ0Impl.le ?_⟩
    simp only [inlInr_43, Arithmetic.intLogHeight, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨toNatInProof_17, -, hpos, hLe_75⟩ := (hu j j.2).1 f
    fin_cases a
    · exact logLeArithmetic_3 hk hq1Impl hpos hLe_75 hLogLeJ hJ0Impl.le
    · exact logLeSupportSup hk hq1Impl hι hL hJ0Impl.le hr hI realInProof_53 hQ (fun l => (hz l).1) toNatInProof_17 hpos
    · exact logLeArithmetic_4 hk hq1Impl hpos hLe_75 hη hJ0Impl.le _
    · exact logLeArithmetic_5 hk hq1Impl hpos hJ0Impl.le hL hr hη

end ExplicitBounds.IntegerPointReduction
