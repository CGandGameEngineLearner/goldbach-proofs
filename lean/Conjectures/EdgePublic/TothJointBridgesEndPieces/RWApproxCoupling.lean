import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DelayedTail
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiClockBase
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWKernelBridge

/-!
# 1D Factorization, `rwSegMat` Approximation, and Two-Sided Clock Coupling

Proves:
- `rwSegMat_approx_kernel`: 1D Markov telescoping (`‖P1D - W1D‖₁ ≤ 8*(β/N)^2`) + torus wrap tail
  (`TothHeatLine.q_tail`) giving uniform convergence of `rwSegMat s₀ (2*d*M)` to `TothGreen.kernel`.
- `edgeProb`, `torusPrescribedTrunc`, and `two_sided_E_phi_coupling`: two-sided continuous-to-discrete
  coupling for the truncated prescribed return-graph event `E_{φ, ≤ N_ent}` via `MultiClockBase`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: 1D Factorization and `rwSegMat` Approximation to `TothGreen.kernel` -/

/-- 1D matching partner on `ZMod L`. -/
private def mate1D {L : ℕ} (par : ℕ) (a : ZMod L) : ZMod L :=
  if a.val % 2 = par then a + 1 else a - 1

/-- 1D single-matching transition matrix on `ZMod L`. -/
private def step1D {L : ℕ} (par : ℕ) (p : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun b a => if b = a then 1 - p else if b = mate1D par a then p else 0

/-- 1D single-round (`par = 0` then `par = 1`) transition matrix on `ZMod L`. -/
private def P1D {L : ℕ} [NeZero L] (p : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  step1D 1 p * step1D 0 p

/-- Wrapped continuous-time 1D heat kernel matrix on `ZMod L`. -/
private def W1D (L : ℕ) (t : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun b a => ∑' z : ℤ, if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0

/-- Tensor product of `d` 1D matrices on `Tor d L = Fin d → ZMod L`. -/
private def tensorMat {d L : ℕ} (F : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => ∏ i : Fin d, F i (y i) (x i)

private lemma tensorMat_one {d L : ℕ} :
    tensorMat (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) = 1 := by
  ext y x
  simp only [tensorMat, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i : Fin d, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma tensorMat_mul {d L : ℕ} [NeZero L]
    (F G : Fin d → Matrix (ZMod L) (ZMod L) ℝ) :
    tensorMat F * tensorMat G = tensorMat (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tensorMat]
  have h1 : ∀ z : Tor d L, (∏ i : Fin d, F i (y i) (z i)) * (∏ i : Fin d, G i (z i) (x i)) =
      ∏ i : Fin d, F i (y i) (z i) * G i (z i) (x i) := fun z => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i c => F i (y i) c * G i c (x i))).symm

private lemma rwLayerMat_eq_tensorMat {d L N : ℕ} [NeZero L] (hd : 0 < d)
    (β : ℝ) (s : Fin (numLayers d N)) :
    rwLayerMat (L := L) hd β s =
      tensorMat (Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ))
        (mdir (layerM hd s)) (step1D (mpar (layerM hd s)) (pEdge β N))) := by
  ext y x
  set m := layerM hd s with hm_def
  set j := mdir m
  set par := mpar m
  simp only [rwLayerMat, tensorMat]
  rw [← hm_def]
  by_cases hoff : ∀ i : Fin d, i ≠ j → y i = x i
  · have hprod : (∏ i : Fin d,
        Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) i (y i) (x i)) =
        step1D par (pEdge β N) (y j) (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have her : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) i (y i) (x i) = 1 := by
        apply Finset.prod_eq_one; intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [Function.update_of_ne hne, hoff i hne]
      rw [her, mul_one, Function.update_self]
    rw [hprod]
    have hyx : y = x ↔ y j = x j := by
      constructor
      · intro h; rw [h]
      · intro hj; funext i; by_cases hi : i = j
        · subst hi; exact hj
        · exact hoff i hi
    have hym : y = mate m x ↔ y j = mate1D par (x j) := by
      have hm_eq : mate m x = Function.update x j (mate1D par (x j)) := by
        funext i; unfold mate isAnchor stepT prevT mate1D
        by_cases hpar : (x j).val % 2 = par <;> simp [j, par, hpar]
      rw [hm_eq]
      constructor
      · intro h; have := congrFun h j; simpa using this
      · intro hj; funext i; by_cases hi : i = j
        · subst hi; simpa using hj
        · simp [Function.update_of_ne hi, hoff i hi]
    unfold step1D
    by_cases h1 : y = x
    · simp [h1]
    · simp only [h1, mt hyx.mpr h1, ite_false]
      by_cases h2 : y = mate m x
      · have hm2 := hym.mp h2; simp only [hm2, ite_true]; simp only [h2, ite_true]
      · simp only [mt hym.mpr h2, ite_false]; simp only [h2, ite_false]
  · push Not at hoff
    obtain ⟨i, hij, hne⟩ := hoff
    have hprod0 : (∏ k : Fin d,
        Function.update (fun _ : Fin d => (1 : Matrix (ZMod L) (ZMod L) ℝ)) j (step1D par (pEdge β N)) k (y k) (x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.update_of_ne hij, hne])
    rw [hprod0]
    have hyx : y ≠ x := fun h => hne (congrFun h i)
    have hym : y ≠ mate m x := by
      intro h
      have hi := congrFun h i
      unfold mate stepT prevT at hi
      split_ifs at hi <;> simp [j, Function.update_of_ne hij] at hi <;> exact hne hi
    simp [hyx, hym]

private lemma rwSegMat_one_round_eq_tensorMat {d L N : ℕ} [NeZero L] (hd : 0 < d)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0) :
    rwSegMat (L := L) hd β s₀ (2 * d) = tensorMat (fun _ : Fin d => P1D (L := L) (pEdge β N)) := by
  have hpref : ∀ r : ℕ, r ≤ d →
      rwSegMat (L := L) hd β s₀ (2 * r) =
        tensorMat (fun i : Fin d => if i.val < r then P1D (L := L) (pEdge β N) else 1) := by
    intro r hr
    induction r with
    | zero =>
      simp only [rwSegMat, Nat.not_lt_zero, ite_false]
      exact tensorMat_one.symm
    | succ r ih =>
      have hr_lt : r < d := by omega
      have hstep : rwSegMat (L := L) hd β s₀ (2 * (r + 1)) =
          rwLayerMat hd β (cycLayer s₀ (2 * r + 1)) *
          (rwLayerMat hd β (cycLayer s₀ (2 * r)) * rwSegMat hd β s₀ (2 * r)) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        simp only [rwSegMat]
      rw [hstep, ih (by omega), rwLayerMat_eq_tensorMat, rwLayerMat_eq_tensorMat,
        tensorMat_mul, tensorMat_mul]
      have hmod_div : ∀ k : ℕ, k < 2 * d →
          (cycLayer s₀ k).val % (2 * d) = k := by
        intro k hk
        dsimp only [cycLayer]
        have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
        rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      have hM0 : mdir (layerM hd (cycLayer s₀ (2 * r))) = ⟨r, hr_lt⟩ ∧
          mpar (layerM hd (cycLayer s₀ (2 * r))) = 0 := by
        have hv := hmod_div (2 * r) (by omega)
        constructor
        · ext; simp only [mdir, layerM, hv]; omega
        · simp only [mpar, layerM, hv]; omega
      have hM1 : mdir (layerM hd (cycLayer s₀ (2 * r + 1))) = ⟨r, hr_lt⟩ ∧
          mpar (layerM hd (cycLayer s₀ (2 * r + 1))) = 1 := by
        have hv := hmod_div (2 * r + 1) (by omega)
        constructor
        · ext; simp only [mdir, layerM, hv]; omega
        · simp only [mpar, layerM, hv]; omega
      rw [hM0.1, hM0.2, hM1.1, hM1.2]
      congr 1; funext i
      by_cases hi : i = ⟨r, hr_lt⟩
      · subst hi
        simp only [Function.update_self, Nat.lt_irrefl, ite_false, lt_add_iff_pos_right, zero_lt_one,
          ite_true, Matrix.mul_one, P1D]
      · have hval_ne : i.val ≠ r := fun h => hi (Fin.ext h)
        have hiff : i.val < r ↔ i.val < r + 1 := by omega
        simp only [Function.update_of_ne hi, Matrix.one_mul, hiff]
  have hfull := hpref d le_rfl
  convert hfull using 2; funext i; simp [i.isLt]

private lemma rwSegMat_rounds_eq_tensorMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0) (M : ℕ) :
    rwSegMat (L := L) hd β s₀ (2 * d * M) =
      tensorMat (fun _ : Fin d => (P1D (L := L) (pEdge β N)) ^ M) := by
  induction M with
  | zero =>
    simp only [Nat.mul_zero, rwSegMat, pow_zero]
    exact tensorMat_one.symm
  | succ M ih =>
    have hsplit : 2 * d * (M + 1) = 2 * d * M + 2 * d := by ring
    rw [hsplit, ← rwSegMat_add hL hd hN β s₀ (2 * d * M) (2 * d), ih]
    have hcyc_mod : (cycLayer s₀ (2 * d * M)).val % (2 * d) = 0 := by
      dsimp only [cycLayer]
      have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
      rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, Nat.mul_mod_right, zero_add, Nat.zero_mod]
    rw [rwSegMat_one_round_eq_tensorMat hd β _ hcyc_mod, tensorMat_mul]
    congr 1; funext i; rw [pow_succ']

private lemma step1D_stoch {L : ℕ} [NeZero L] (hL : Even L) (par : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b a : ZMod L, 0 ≤ step1D par p b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, step1D par p b a = 1) := by
  have hne : ∀ a : ZMod L, mate1D par a ≠ a := by
    intro a heq
    have hmod := congrArg (fun x : ZMod L => x.val % 2) heq
    unfold mate1D at hmod
    split_ifs at hmod
    · rw [zmod_add_one_val_mod_two hL] at hmod; omega
    · rw [zmod_sub_one_val_mod_two hL] at hmod; omega
  refine ⟨fun b a => by unfold step1D; split_ifs <;> linarith, fun a => ?_⟩
  have hrew : ∀ b : ZMod L, step1D par p b a =
      (if b = a then 1 - p else 0) + (if b = mate1D par a then p else 0) := by
    intro b; unfold step1D
    by_cases h1 : b = a
    · subst h1; simp [(hne b).symm]
    · simp [h1]
  simp_rw [hrew, Finset.sum_add_distrib]; simp

private lemma P1D_stoch {L : ℕ} [NeZero L] (hL : Even L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b a : ZMod L, 0 ≤ P1D (L := L) p b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, P1D (L := L) p b a = 1) := by
  have h0 := step1D_stoch hL 0 hp0 hp1
  have h1 := step1D_stoch hL 1 hp0 hp1
  refine ⟨fun b a => Finset.sum_nonneg (fun c _ => mul_nonneg (h1.1 b c) (h0.1 c a)), fun a => ?_⟩
  simp only [P1D, Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc ∑ c : ZMod L, ∑ b : ZMod L, step1D 1 p b c * step1D 0 p c a
      = ∑ c : ZMod L, (∑ b : ZMod L, step1D 1 p b c) * step1D 0 p c a := by
        apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
    _ = ∑ c : ZMod L, 1 * step1D 0 p c a := by
        apply Finset.sum_congr rfl; intro c _; rw [h1.2 c]
    _ = 1 := by simp only [one_mul]; exact h0.2 a

private lemma W1D_stoch {L : ℕ} [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    (∀ b a : ZMod L, 0 ≤ W1D L t b a) ∧
    (∀ a : ZMod L, ∑ b : ZMod L, W1D L t b a = 1) := by
  have hq_nn : ∀ z : ℤ, 0 ≤ TothHeatLine.q t z.natAbs := fun z => TothHeatLine.q_nonneg ht _
  have hq_sum : Summable (fun z : ℤ => TothHeatLine.q t z.natAbs) := summable_q_int ht
  refine ⟨fun b a => tsum_nonneg (fun z => by split_ifs; exact hq_nn z; exact le_rfl), fun a => ?_⟩
  have hsub : ∀ b : ZMod L, Summable (fun z : ℤ => if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0) :=
    fun b => hq_sum.of_nonneg_of_le (fun z => by split_ifs; exact hq_nn z; exact le_rfl)
      (fun z => by split_ifs; exact le_rfl; exact hq_nn z)
  unfold W1D
  rw [← Summable.tsum_finsetSum (fun b _ => hsub b)]
  have hpt : ∀ z : ℤ, (∑ b : ZMod L, if (z : ZMod L) = b - a then TothHeatLine.q t z.natAbs else 0) =
      TothHeatLine.q t z.natAbs := by
    intro z
    have hiff : ∀ b : ZMod L, ((z : ZMod L) = b - a) ↔ b = (z : ZMod L) + a := by
      intro b; constructor <;> intro h <;> linear_combination -h
    simp_rw [hiff]; simp
  simp_rw [hpt]
  exact tsum_q_int ht

private def qZ (t : ℝ) (z : ℤ) : ℝ := TothHeatLine.q t z.natAbs

private def qZIf (L : ℕ) (t : ℝ) (d : ZMod L) (z : ℤ) : ℝ :=
  if (z : ZMod L) = d then TothHeatLine.q t z.natAbs else 0

private lemma summable_qZ_prod {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) :=
  (summable_q_int ht₂).mul_of_nonneg (summable_q_int ht₁)
    (fun _ => TothHeatLine.q_nonneg ht₂ _) (fun _ => TothHeatLine.q_nonneg ht₁ _)

private lemma W1D_mul_step1 {L : ℕ} [NeZero L] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (b a : ZMod L) :
    (W1D L t₂ * W1D L t₁) b a =
      ∑' p : ℤ × ℤ, if ((p.1 + p.2 : ℤ) : ZMod L) = b - a then qZ t₂ p.1 * qZ t₁ p.2 else 0 := by
  simp only [Matrix.mul_apply, W1D]
  have hs1 : Summable (qZ t₁) := summable_q_int ht₁
  have hs2 : Summable (qZ t₂) := summable_q_int ht₂
  have hq1_nn : ∀ z : ℤ, 0 ≤ qZ t₁ z := fun z => TothHeatLine.q_nonneg ht₁ _
  have hq2_nn : ∀ z : ℤ, 0 ≤ qZ t₂ z := fun z => TothHeatLine.q_nonneg ht₂ _
  have hprod : Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) := summable_qZ_prod ht₁ ht₂
  have hterm : ∀ c : ZMod L,
      (∑' z₂ : ℤ, qZIf L t₂ (b - c) z₂) * (∑' z₁ : ℤ, qZIf L t₁ (c - a) z₁) =
      ∑' p : ℤ × ℤ, if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0 := by
    intro c
    have hA : Summable (qZIf L t₂ (b - c)) :=
      hs2.of_nonneg_of_le (fun _ => by unfold qZIf; split_ifs; exact hq2_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact le_rfl; exact hq2_nn _)
    have hB : Summable (qZIf L t₁ (c - a)) :=
      hs1.of_nonneg_of_le (fun _ => by unfold qZIf; split_ifs; exact hq1_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact le_rfl; exact hq1_nn _)
    have hAB : Summable (fun p : ℤ × ℤ => qZIf L t₂ (b - c) p.1 * qZIf L t₁ (c - a) p.2) :=
      hA.mul_of_nonneg hB (fun _ => by unfold qZIf; split_ifs; exact hq2_nn _; exact le_rfl)
        (fun _ => by unfold qZIf; split_ifs; exact hq1_nn _; exact le_rfl)
    rw [hA.tsum_mul_tsum hB hAB]
    apply tsum_congr; intro p; unfold qZIf qZ
    by_cases h1 : (p.1 : ZMod L) = b - c <;> by_cases h2 : (p.2 : ZMod L) = c - a <;> simp [h1, h2]
  have hterm' : ∀ c : ZMod L,
      (∑' z₂ : ℤ, if (z₂ : ZMod L) = b - c then TothHeatLine.q t₂ z₂.natAbs else 0) *
      (∑' z₁ : ℤ, if (z₁ : ZMod L) = c - a then TothHeatLine.q t₁ z₁.natAbs else 0) =
      ∑' p : ℤ × ℤ, if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0 := hterm
  simp_rw [hterm']
  have hc_sum : ∀ c : ZMod L, Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a then
        qZ t₂ p.1 * qZ t₁ p.2 else 0) := fun c =>
    hprod.of_nonneg_of_le (fun _ => by split_ifs; exact mul_nonneg (hq2_nn _) (hq1_nn _); exact le_rfl)
      (fun _ => by split_ifs; exact le_rfl; exact mul_nonneg (hq2_nn _) (hq1_nn _))
  rw [← Summable.tsum_finsetSum (fun c _ => hc_sum c)]
  apply tsum_congr; intro p
  by_cases hsum : ((p.1 + p.2 : ℤ) : ZMod L) = b - a
  · simp only [hsum, ite_true]
    have huniq : ∀ c : ZMod L, ((p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a) ↔ c = (p.2 : ZMod L) + a := by
      intro c; push_cast at hsum
      constructor
      · rintro ⟨_, h2⟩; linear_combination -h2
      · intro hc; subst hc; exact ⟨by linear_combination hsum, by ring⟩
    simp_rw [huniq]; simp
  · simp only [hsum, ite_false]
    apply Finset.sum_eq_zero; intro c _
    have hnot : ¬ ((p.1 : ZMod L) = b - c ∧ (p.2 : ZMod L) = c - a) := by
      rintro ⟨h1, h2⟩; apply hsum; push_cast; linear_combination h1 + h2
    simp [hnot]

private lemma W1D_mul {L : ℕ} [NeZero L] {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    W1D L t₂ * W1D L t₁ = W1D L (t₁ + t₂) := by
  ext b a
  rw [W1D_mul_step1 ht₁ ht₂ b a]
  unfold W1D
  have hprod : Summable (fun p : ℤ × ℤ => qZ t₂ p.1 * qZ t₁ p.2) := summable_qZ_prod ht₁ ht₂
  have hsub_prod : Summable (fun p : ℤ × ℤ =>
      if ((p.1 + p.2 : ℤ) : ZMod L) = b - a then qZ t₂ p.1 * qZ t₁ p.2 else 0) :=
    hprod.of_nonneg_of_le
      (fun _ => by split_ifs; exact mul_nonneg (TothHeatLine.q_nonneg ht₂ _) (TothHeatLine.q_nonneg ht₁ _); exact le_rfl)
      (fun _ => by split_ifs; exact le_rfl; exact mul_nonneg (TothHeatLine.q_nonneg ht₂ _) (TothHeatLine.q_nonneg ht₁ _))
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := fun p => by ext <;> [ring; rfl]
      right_inv := fun q => by ext <;> [ring; rfl] }
  have he_sum : Summable (fun q : ℤ × ℤ =>
      if (q.1 : ZMod L) = b - a then qZ t₂ (q.1 - q.2) * qZ t₁ q.2 else 0) :=
    ((Equiv.summable_iff e.symm).mpr hsub_prod).congr (fun q => by dsimp only [e]; simp)
  rw [← e.symm.tsum_eq]
  have hrew : (fun q : ℤ × ℤ =>
      if (((e.symm q).1 + (e.symm q).2 : ℤ) : ZMod L) = b - a then
        qZ t₂ (e.symm q).1 * qZ t₁ (e.symm q).2 else 0) =
      (fun q : ℤ × ℤ =>
        if (q.1 : ZMod L) = b - a then qZ t₂ (q.1 - q.2) * qZ t₁ q.2 else 0) := by
    funext q; dsimp only [e]; simp
  rw [hrew, he_sum.tsum_prod' (fun m => he_sum.comp_injective (i := fun k : ℤ => (m, k))
    (fun _ _ h => congrArg Prod.snd h))]
  apply tsum_congr; intro m
  by_cases hm : (m : ZMod L) = b - a
  · simp only [hm, ite_true]
    rw [← q_conv ht₁ ht₂ m]
    apply tsum_congr; intro k; unfold qZ; ring
  · simp [hm]

private lemma W1D_pow {L : ℕ} [NeZero L] {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) :
    (W1D L δ) ^ M = W1D L ((M : ℝ) * δ) := by
  induction M with
  | zero =>
    ext b a; simp only [pow_zero, Nat.cast_zero, zero_mul, Matrix.one_apply, W1D]
    have hq0 : ∀ z : ℤ, TothHeatLine.q 0 z.natAbs = if z = 0 then 1 else 0 := by
      intro z; unfold TothHeatLine.q
      by_cases hz : z = 0
      · subst hz; simp only [Int.natAbs_zero, mul_zero, Real.exp_zero, one_mul, ite_true]
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; simp [hk]
      · simp only [hz, ite_false, mul_zero, Real.exp_zero, one_mul]
        have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
        have hz0 : ∀ k : ℕ, (0 : ℝ) ^ (2 * k + z.natAbs) / ((k.factorial : ℝ) * ((k + z.natAbs).factorial : ℝ)) = 0 :=
          fun k => by simp [zero_pow (by omega : 2 * k + z.natAbs ≠ 0)]
        simp_rw [hz0]; exact tsum_zero
    simp_rw [hq0]
    by_cases hba : b = a
    · subst hba; simp only [ite_true]
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro z hz; simp [hz]
    · simp only [hba, ite_false]
      have hz0 : ∀ z : ℤ, (if (z : ZMod L) = b - a then (if z = 0 then (1 : ℝ) else 0) else 0) = 0 := by
        intro z; by_cases hz : z = 0
        · subst hz; simp [(sub_ne_zero.mpr hba).symm]
        · simp [hz]
      simp_rw [hz0]; exact tsum_zero.symm
  | succ M ih =>
    rw [pow_succ', ih, W1D_mul (by positivity) hδ]
    congr 1; push_cast; ring

private lemma q_ge_zero_term {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.exp (-2 * t) * t ^ m / (m.factorial : ℝ) ≤ TothHeatLine.q t m := by
  unfold TothHeatLine.q
  have hsum : Summable (fun k : ℕ => t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) := by
    have hpair : Summable (fun p : ℕ × ℕ => poissonW t p.1 * poissonW t p.2) :=
      (summable_poissonW t).mul_of_nonneg (summable_poissonW t) (poissonW_nonneg ht) (poissonW_nonneg ht)
    have h1 : Summable (fun k : ℕ => poissonW t (k + m) * poissonW t k) :=
      hpair.comp_injective (i := fun k : ℕ => (k + m, k)) (fun _ _ h => congrArg Prod.snd h)
    refine (h1.mul_left (Real.exp (2 * t))).congr (fun k => ?_)
    unfold poissonW
    have hexp : Real.exp (2 * t) * (Real.exp (-t) * Real.exp (-t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero; ring
    have hpow : t ^ (2 * k + m) = t ^ (k + m) * t ^ k := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc Real.exp (2 * t) * ((Real.exp (-t) * t ^ (k + m) / ((k + m).factorial : ℝ)) *
            (Real.exp (-t) * t ^ k / (k.factorial : ℝ)))
        = (Real.exp (2 * t) * (Real.exp (-t) * Real.exp (-t))) *
            (t ^ (k + m) * t ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) := by ring
      _ = t ^ (k + m) * t ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by rw [hexp, one_mul]
  have h0 : t ^ m / (m.factorial : ℝ) ≤
      ∑' k : ℕ, t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
    have hle := hsum.le_tsum 0 (fun k _ => by positivity)
    simpa using hle
  calc Real.exp (-2 * t) * t ^ m / (m.factorial : ℝ)
      = Real.exp (-2 * t) * (t ^ m / (m.factorial : ℝ)) := by ring
    _ ≤ Real.exp (-2 * t) * ∑' k : ℕ, t ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le

private lemma P1D_sub_W1D_l1_le {L : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) (a : ZMod L) :
    let δ : ℝ := β / (N : ℝ)
    ∑ b : ZMod L, |P1D (L := L) (pEdge β N) b a - W1D L δ b a| ≤ 8 * δ ^ 2 := by
  intro δ
  have hδpos : 0 < δ := div_pos hβ (Nat.cast_pos.mpr hN)
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  have hP := P1D_stoch hL hp0 hp1
  have hW := W1D_stoch (L := L) hδpos.le
  have htv : ∑ b : ZMod L, |P1D (L := L) (pEdge β N) b a - W1D L δ b a| =
      2 * (1 - ∑ b : ZMod L, min (P1D (L := L) (pEdge β N) b a) (W1D L δ b a)) := by
    have hpt : ∀ x y : ℝ, |x - y| = x + y - 2 * min x y := by
      intro x y; rcases le_total x y with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2 a, hW.2 a]
    ring
  rw [htv]
  have h1ne0 : (1 : ZMod L) ≠ 0 := by
    intro h
    have hv : ((1 : ℕ) : ZMod L).val = 1 % L := ZMod.val_natCast L 1
    simp only [Nat.cast_one, h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; omega
  have h2ne0 : (2 : ZMod L) ≠ 0 := by
    intro h
    have hv : ((2 : ℕ) : ZMod L).val = 2 % L := ZMod.val_natCast L 2
    simp only [Nat.cast_ofNat, h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv; omega
  have hd1 : a ≠ a + 1 := fun h => h1ne0 (by linear_combination -h)
  have hd2 : a ≠ a - 1 := fun h => h1ne0 (by linear_combination h)
  have hd3 : a + 1 ≠ a - 1 := fun h => h2ne0 (by linear_combination h)
  have h3sub : ({a, a + 1, a - 1} : Finset (ZMod L)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : min (P1D (L := L) (pEdge β N) a a) (W1D L δ a a) +
      min (P1D (L := L) (pEdge β N) (a + 1) a) (W1D L δ (a + 1) a) +
      min (P1D (L := L) (pEdge β N) (a - 1) a) (W1D L δ (a - 1) a) ≤
      ∑ b : ZMod L, min (P1D (L := L) (pEdge β N) b a) (W1D L δ b a) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg h3sub
      (fun b _ _ => le_min (hP.1 b a) (hW.1 b a))
    rw [Finset.sum_insert (by simp [hd1, hd2]), Finset.sum_insert (by simp [hd3]),
        Finset.sum_singleton] at hsub
    linarith only [hsub]
  have h1mp : 1 - pEdge β N = Real.exp (-δ) := by
    unfold pEdge; dsimp only [δ]; rw [neg_div]; ring
  have hpmp : δ * Real.exp (-2 * δ) ≤ pEdge β N * (1 - pEdge β N) := by
    rw [h1mp]
    have h1 : δ * Real.exp (-δ) ≤ 1 - Real.exp (-δ) := by
      have h2 := Real.add_one_le_exp δ
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-δ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      linarith
    have h4 : pEdge β N = 1 - Real.exp (-δ) := by unfold pEdge; dsimp only [δ]; rw [neg_div]
    rw [h4]
    calc δ * Real.exp (-2 * δ)
        = (δ * Real.exp (-δ)) * Real.exp (-δ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 - Real.exp (-δ)) * Real.exp (-δ) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hP_ge : ∀ b c : ZMod L, step1D 1 (pEdge β N) b c * step1D 0 (pEdge β N) c a ≤
      P1D (L := L) (pEdge β N) b a := by
    intro b c; unfold P1D; rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun x : ZMod L => step1D 1 (pEdge β N) b x * step1D 0 (pEdge β N) x a)
      (fun x _ => mul_nonneg ((step1D_stoch hL 1 hp0 hp1).1 b x) ((step1D_stoch hL 0 hp0 hp1).1 x a))
      (Finset.mem_univ c)
  have hPa : Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) a a := by
    have h := hP_ge a a
    unfold step1D at h; simp only [ite_true] at h
    rw [h1mp, ← Real.exp_add, show -δ + -δ = -2 * δ by ring] at h
    exact h
  have hPp : δ * Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) (a + 1) a := by
    by_cases hpar : a.val % 2 = 0
    · have h := hP_ge (a + 1) (a + 1)
      have hm0 : mate1D 0 a = a + 1 := by unfold mate1D; simp [hpar]
      unfold step1D at h; simp only [ite_true, hd1.symm, ite_false, hm0] at h
      linarith only [h, hpmp]
    · have h := hP_ge (a + 1) a
      have hm1 : mate1D 1 a = a + 1 := by
        unfold mate1D; have := Nat.mod_two_eq_zero_or_one a.val; simp [show a.val % 2 = 1 by omega]
      unfold step1D at h; simp only [ite_true, hd1.symm, ite_false, hm1] at h
      linarith only [h, hpmp]
  have hPm : δ * Real.exp (-2 * δ) ≤ P1D (L := L) (pEdge β N) (a - 1) a := by
    by_cases hpar : a.val % 2 = 0
    · have h := hP_ge (a - 1) a
      have hm1 : mate1D 1 a = a - 1 := by unfold mate1D; simp [show a.val % 2 ≠ 1 by omega]
      unfold step1D at h; simp only [ite_true, hd2.symm, ite_false, hm1] at h
      linarith only [h, hpmp]
    · have h := hP_ge (a - 1) (a - 1)
      have hm0 : mate1D 0 a = a - 1 := by unfold mate1D; simp [hpar]
      unfold step1D at h; simp only [ite_true, hd2.symm, ite_false, hm0] at h
      linarith only [h, hpmp]
  have hW_ge : ∀ (b : ZMod L) (z₀ : ℤ), (z₀ : ZMod L) = b - a →
      TothHeatLine.q δ z₀.natAbs ≤ W1D L δ b a := by
    intro b z₀ hz₀; unfold W1D
    have hsum : Summable (fun z : ℤ => if (z : ZMod L) = b - a then TothHeatLine.q δ z.natAbs else 0) :=
      (summable_q_int hδpos.le).of_nonneg_of_le
        (fun _ => by split_ifs; exact TothHeatLine.q_nonneg hδpos.le _; exact le_rfl)
        (fun _ => by split_ifs; exact le_rfl; exact TothHeatLine.q_nonneg hδpos.le _)
    have hle := hsum.le_tsum z₀ (fun _ _ => by split_ifs; exact TothHeatLine.q_nonneg hδpos.le _; exact le_rfl)
    simpa [hz₀] using hle
  have hWa : Real.exp (-2 * δ) ≤ W1D L δ a a := by
    have h1 := q_ge_zero_term hδpos.le 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1.trans (hW_ge a 0 (by simp))
  have hWp : δ * Real.exp (-2 * δ) ≤ W1D L δ (a + 1) a := by
    have h1 := q_ge_zero_term hδpos.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    exact (by linarith only [h1] : δ * Real.exp (-2 * δ) ≤ TothHeatLine.q δ 1).trans
      (hW_ge (a + 1) 1 (by simp))
  have hWm : δ * Real.exp (-2 * δ) ≤ W1D L δ (a - 1) a := by
    have h1 := q_ge_zero_term hδpos.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have hna : (-1 : ℤ).natAbs = 1 := rfl
    exact (by rw [hna]; linarith only [h1] : δ * Real.exp (-2 * δ) ≤ TothHeatLine.q δ (-1 : ℤ).natAbs).trans
      (hW_ge (a - 1) (-1) (by simp))
  have h3min : 1 - 4 * δ ^ 2 ≤
      min (P1D (L := L) (pEdge β N) a a) (W1D L δ a a) +
      min (P1D (L := L) (pEdge β N) (a + 1) a) (W1D L δ (a + 1) a) +
      min (P1D (L := L) (pEdge β N) (a - 1) a) (W1D L δ (a - 1) a) := by
    have h1 := le_min hPa hWa
    have h2 := le_min hPp hWp
    have h3 := le_min hPm hWm
    have hexp_ge : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ 1 + 2 * δ by linarith)
    nlinarith only [h1, h2, h3, hmul]
  linarith only [hsum_ge, h3min]

private lemma P1D_pow_sub_W1D_l1_le {L : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) (M : ℕ) (a : ZMod L) :
    let δ : ℝ := β / (N : ℝ)
    ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b a - W1D L ((M : ℝ) * δ) b a| ≤
      8 * (M : ℝ) * δ ^ 2 := by
  intro δ
  have hδpos : 0 < δ := div_pos hβ (Nat.cast_pos.mpr hN)
  have hP := P1D_stoch hL (pEdge_pos hβ hN).le (pEdge_lt_one (β := β) (N := N)).le
  rw [← W1D_pow hδpos.le M]
  induction M generalizing a with
  | zero => simp
  | succ M ih =>
    have hsplit : (P1D (L := L) (pEdge β N)) ^ (M + 1) - (W1D L δ) ^ (M + 1) =
        P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M) +
        (P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M := by
      simp only [pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    have hW_M := W1D_stoch (L := L) (show 0 ≤ (M : ℝ) * δ by positivity)
    rw [← W1D_pow hδpos.le M] at hW_M
    have hpt : ∀ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ (M + 1)) b a - ((W1D L δ) ^ (M + 1)) b a| ≤
        |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a| +
        |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a| := by
      intro b
      have heq := congrFun (congrFun hsplit b) a
      simp only [Matrix.sub_apply, Matrix.add_apply] at heq
      rw [heq]; exact abs_add_le _ _
    have hpart1 : ∑ b : ZMod L, |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a| ≤
        8 * (M : ℝ) * δ ^ 2 := by
      calc ∑ b : ZMod L, |∑ c : ZMod L, P1D (L := L) (pEdge β N) b c *
              (((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a)|
          ≤ ∑ b : ZMod L, ∑ c : ZMod L, P1D (L := L) (pEdge β N) b c *
              |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            apply Finset.sum_le_sum; intro b _
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => by
              rw [abs_mul, abs_of_nonneg (hP.1 b c)]))
        _ = ∑ c : ZMod L, (∑ b : ZMod L, P1D (L := L) (pEdge β N) b c) *
              |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
        _ = ∑ c : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) c a - ((W1D L δ) ^ M) c a| := by
            apply Finset.sum_congr rfl; intro c _; rw [hP.2 c, one_mul]
        _ ≤ 8 * (M : ℝ) * δ ^ 2 := ih a
    have hpart2 : ∑ b : ZMod L, |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a| ≤ 8 * δ ^ 2 := by
      calc ∑ b : ZMod L, |∑ c : ZMod L, (P1D (L := L) (pEdge β N) b c - W1D L δ b c) *
              (((W1D L δ) ^ M) c a)|
          ≤ ∑ b : ZMod L, ∑ c : ZMod L, |P1D (L := L) (pEdge β N) b c - W1D L δ b c| *
              (((W1D L δ) ^ M) c a) := by
            apply Finset.sum_le_sum; intro b _
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => by
              rw [abs_mul, abs_of_nonneg (hW_M.1 c a)]))
        _ = ∑ c : ZMod L, (∑ b : ZMod L, |P1D (L := L) (pEdge β N) b c - W1D L δ b c|) *
              (((W1D L δ) ^ M) c a) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
        _ ≤ ∑ c : ZMod L, (8 * δ ^ 2) * (((W1D L δ) ^ M) c a) :=
            Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (P1D_sub_W1D_l1_le hL hL4 hβ hN c) (hW_M.1 c a))
        _ = 8 * δ ^ 2 := by rw [← Finset.mul_sum, hW_M.2 a, mul_one]
    calc ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ (M + 1)) b a - ((W1D L δ) ^ (M + 1)) b a|
        ≤ (∑ b : ZMod L, |(P1D (L := L) (pEdge β N) * ((P1D (L := L) (pEdge β N)) ^ M - (W1D L δ) ^ M)) b a|) +
          (∑ b : ZMod L, |((P1D (L := L) (pEdge β N) - W1D L δ) * (W1D L δ) ^ M) b a|) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun b _ => hpt b)
      _ ≤ 8 * (M : ℝ) * δ ^ 2 + 8 * δ ^ 2 := add_le_add hpart1 hpart2
      _ = 8 * ((M + 1 : ℕ) : ℝ) * δ ^ 2 := by push_cast; ring

private lemma tsum_int_split (f : ℤ → ℝ) (hf : Summable f) (hf_nn : ∀ k, 0 ≤ f k) :
    (∑' k : ℤ, f k) - f 0 =
      (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  let g0 : ℤ → ℝ := fun k => if k = 0 then f k else 0
  let gP : ℤ → ℝ := fun k => if 0 < k then f k else 0
  let gN : ℤ → ℝ := fun k => if k < 0 then f k else 0
  have hdom : ∀ (P : ℤ → Prop) [DecidablePred P], Summable (fun k => if P k then f k else 0) :=
    fun P _ => hf.of_nonneg_of_le (fun k => by split_ifs; exact hf_nn k; exact le_rfl)
      (fun k => by split_ifs; exact le_rfl; exact hf_nn k)
  have hg0_s : Summable g0 := hdom (fun k => k = 0)
  have hgP_s : Summable gP := hdom (fun k => 0 < k)
  have hgN_s : Summable gN := hdom (fun k => k < 0)
  have hde : ∀ k : ℤ, f k = g0 k + gP k + gN k := by
    intro k; dsimp only [g0, gP, gN]
    rcases lt_trichotomy k 0 with h | h | h
    · simp [h, show k ≠ 0 by omega, show ¬ 0 < k by omega]
    · simp [h]
    · simp [h, show k ≠ 0 by omega, show ¬ k < 0 by omega]
  have hsum_eq : (∑' k : ℤ, f k) = (∑' k : ℤ, g0 k) + (∑' k : ℤ, gP k) + (∑' k : ℤ, gN k) := by
    have h1 : f = fun k => (g0 k + gP k) + gN k := funext hde
    conv_lhs => rw [h1]
    rw [(hg0_s.add hgP_s).tsum_add hgN_s, hg0_s.tsum_add hgP_s]
  have hg0 : (∑' k : ℤ, g0 k) = f 0 := by
    rw [tsum_eq_single (0 : ℤ)]
    · dsimp only [g0]; simp
    · intro k hk; dsimp only [g0]; simp [hk]
  have hgP : (∑' k : ℤ, gP k) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) => ((n.1 + 1 : ℕ) : ℤ))
      (fun a b h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      have hkp : 0 < k := by by_contra hle; dsimp only [gP] at hk; simp [hle] at hk
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (by omega)
      have h2 : (k.natAbs : ℤ) = k := by rw [Int.natCast_natAbs, abs_of_pos hkp]
      have heq : (((k.natAbs - 1) + 1 : ℕ) : ℤ) = k := by omega
      refine ⟨⟨k.natAbs - 1, ?_⟩, heq⟩
      rw [Function.mem_support, heq]; dsimp only [gP] at hk; simpa [hkp] using hk
    · intro n; dsimp only [gP]; simp
  have hgN : (∑' k : ℤ, gN k) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) => -((n.1 + 1 : ℕ) : ℤ))
      (fun a b h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      have hkn : k < 0 := by by_contra hle; dsimp only [gN] at hk; simp [hle] at hk
      have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (by omega)
      have h2 : (k.natAbs : ℤ) = -k := by rw [Int.natCast_natAbs, abs_of_neg hkn]
      have heq : -(((k.natAbs - 1) + 1 : ℕ) : ℤ) = k := by omega
      refine ⟨⟨k.natAbs - 1, ?_⟩, heq⟩
      rw [Function.mem_support, heq]; dsimp only [gN] at hk; simpa [hkn] using hk
    · intro n
      have hlt : -((n.1 + 1 : ℕ) : ℤ) < 0 := by omega
      dsimp only [gN]; simp only [hlt, ite_true]
  linarith only [hsum_eq, hg0, hgP, hgN]

private lemma W1D_sub_q_le {L : ℕ} [NeZero L] {t : ℝ} (ht1 : 1 ≤ t)
    (hL_tail : 4 * Real.sqrt t ≤ (L : ℝ)) (z₀ : ℤ) (hz₀ : 2 * z₀.natAbs ≤ L) :
    |W1D L t (z₀ : ZMod L) 0 - TothHeatLine.q t z₀.natAbs| ≤
      4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt t)) := by
  have htpos : 0 < t := by linarith
  have hLpos : 0 < L := NeZero.pos L
  have hL_Zne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne L)
  have hrew : W1D L t (z₀ : ZMod L) 0 = ∑' k : ℤ, TothHeatLine.q t (z₀ + k * (L : ℤ)).natAbs := by
    unfold W1D; simp only [sub_zero]
    let emb : ℤ → ℤ := fun k => z₀ + k * (L : ℤ)
    have hinj : Function.Injective emb := by
      intro a b h; dsimp only [emb] at h
      have hmul : a * (L : ℤ) = b * (L : ℤ) := by linarith
      exact mul_right_cancel₀ hL_Zne hmul
    have hran : ∀ z : ℤ, ((z : ZMod L) = (z₀ : ZMod L)) ↔ z ∈ Set.range emb := by
      intro z
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩; dsimp only [emb]; linarith
      · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; dsimp only [emb]; ring
    rw [← tsum_range (f := fun z : ℤ => TothHeatLine.q t z.natAbs) hinj,
        tsum_subtype (Set.range emb) (fun z : ℤ => TothHeatLine.q t z.natAbs)]
    apply tsum_congr; intro z
    by_cases h : z ∈ Set.range emb
    · simp [Set.indicator, h, (hran z).mpr h]
    · simp [Set.indicator, h, mt (hran z).mp h]
  rw [hrew]
  have hs_k : Summable (fun k : ℤ => TothHeatLine.q t (z₀ + k * (L : ℤ)).natAbs) :=
    (summable_q_int htpos.le).comp_injective (i := fun k : ℤ => z₀ + k * (L : ℤ)) (fun a b h => by
      have hmul : a * (L : ℤ) = b * (L : ℤ) := by linarith
      exact mul_right_cancel₀ hL_Zne hmul)
  have hq0_le : TothHeatLine.q t z₀.natAbs ≤ ∑' k : ℤ, TothHeatLine.q t (z₀ + k * (L : ℤ)).natAbs := by
    have := hs_k.le_tsum 0 (fun _ _ => TothHeatLine.q_nonneg htpos.le _)
    simpa using this
  rw [abs_of_nonneg (sub_nonneg.mpr hq0_le)]
  have hsplit : (∑' k : ℤ, TothHeatLine.q t (z₀ + k * (L : ℤ)).natAbs) - TothHeatLine.q t z₀.natAbs =
      (∑' n : ℕ, TothHeatLine.q t (z₀ + ((n + 1 : ℕ) : ℤ) * (L : ℤ)).natAbs) +
      (∑' n : ℕ, TothHeatLine.q t (z₀ + (-((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs) := by
    simpa using tsum_int_split (fun k : ℤ => TothHeatLine.q t (z₀ + k * (L : ℤ)).natAbs) hs_k
      (fun _ => TothHeatLine.q_nonneg htpos.le _)
  rw [hsplit]
  set r : ℝ := Real.exp (-(L : ℝ) / (4 * Real.sqrt t))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 2 := by
    have h1 : -(L : ℝ) / (4 * Real.sqrt t) ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hgeom : (∑' n : ℕ, Real.exp 1 * r ^ (n + 1)) ≤ 2 * Real.exp 1 * r := by
    rw [tsum_mul_left]
    have h1 : (∑' n : ℕ, r ^ (n + 1)) = r * (1 - r)⁻¹ := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)]
    rw [h1]
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc Real.exp 1 * (r * (1 - r)⁻¹) ≤ Real.exp 1 * (r * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hr_pos.le) (Real.exp_pos _).le
      _ = 2 * Real.exp 1 * r := by ring
  have hbound_branch : ∀ sign : Bool,
      (∑' n : ℕ, TothHeatLine.q t (z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs) ≤
        2 * Real.exp 1 * r := by
    intro sign
    have hs_b : Summable (fun n : ℕ =>
        TothHeatLine.q t (z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs) :=
      hs_k.comp_injective (i := fun n : ℕ => if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ))
        (fun _ _ h => by cases sign <;> simp at h <;> omega)
    have hs_g : Summable (fun n : ℕ => Real.exp 1 * r ^ (n + 1)) := by
      simp_rw [pow_succ', ← mul_assoc]
      exact (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left _
    refine (hs_b.tsum_le_tsum (fun n => ?_) hs_g).trans hgeom
    have hdist : ((n : ℝ) + 1) * ((L : ℝ) / 2) ≤
        ((z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs : ℝ) := by
      have habs_z0 : 2 * |z₀| ≤ (L : ℤ) := by
        have : (z₀.natAbs : ℤ) = |z₀| := Int.natCast_natAbs z₀
        omega
      have hLge : (n + 1 : ℤ) * (L : ℤ) ≤ 2 * |z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)| := by
        cases sign
        · simp only [Bool.false_eq_true, ite_false]
          have h1 : (n + 1 : ℤ) * (L : ℤ) - |z₀| ≤ |z₀ + -((n + 1 : ℕ) : ℤ) * (L : ℤ)| := by
            have hle : z₀ ≤ |z₀| := le_abs_self z₀
            have hneg : -((n + 1 : ℤ) * (L : ℤ)) + z₀ ≤ 0 := by nlinarith
            have habs_eq : |z₀ + -((n + 1 : ℕ) : ℤ) * (L : ℤ)| = (n + 1 : ℤ) * (L : ℤ) - z₀ := by
              rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
            linarith
          nlinarith
        · simp only [ite_true]
          have h1 : (n + 1 : ℤ) * (L : ℤ) - |z₀| ≤ |z₀ + ((n + 1 : ℕ) : ℤ) * (L : ℤ)| := by
            have hle : -|z₀| ≤ z₀ := neg_abs_le z₀
            have hpos : 0 ≤ z₀ + ((n + 1 : ℕ) : ℤ) * (L : ℤ) := by push_cast; nlinarith
            rw [abs_of_nonneg hpos]; push_cast; linarith
          nlinarith
      have hZ_na : (n + 1 : ℤ) * (L : ℤ) ≤
          2 * ((z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact hLge
      have hR : (((n + 1 : ℤ) * (L : ℤ) : ℤ) : ℝ) ≤
          ((2 * ((z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hZ_na
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] at hR
      linarith
    have ht_pow : t ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have hqt := TothHeatLine.q_tail ht1 (z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs
    have hexp_le : Real.exp (-(((z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs : ℝ)) /
          (2 * Real.sqrt t)) ≤ r ^ (n + 1) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hdiv : ((n + 1 : ℕ) : ℝ) * (-(L : ℝ) / (4 * Real.sqrt t)) =
          -(((n : ℝ) + 1) * ((L : ℝ) / 2)) / (2 * Real.sqrt t) := by push_cast; ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right (neg_le_neg hdist) (by positivity)
    calc TothHeatLine.q t (z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs
        ≤ Real.exp 1 * t ^ (-(1 : ℝ) / 2) *
            Real.exp (-(((z₀ + (if sign then ((n + 1 : ℕ) : ℤ) else -((n + 1 : ℕ) : ℤ)) * (L : ℤ)).natAbs : ℝ)) /
              (2 * Real.sqrt t)) := hqt
      _ ≤ Real.exp 1 * 1 * r ^ (n + 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (Real.exp_pos _).le) hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp 1 * r ^ (n + 1) := by ring
  have hbT := hbound_branch true
  have hbF := hbound_branch false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hbT hbF
  linarith only [hbT, hbF]

/-- Uniform approximation of `rwSegMat s₀ (2*d*M)` to `TothGreen.kernel (M * β / N)` on `Tor d L`. -/
theorem rwSegMat_approx_kernel {d L N : ℕ} [NeZero L] (hL : Even L) (hL4 : 4 ≤ L)
    (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (ht1 : 1 ≤ (M : ℝ) * (β / (N : ℝ)))
    (hL_tail : 4 * Real.sqrt ((M : ℝ) * (β / (N : ℝ))) ≤ (L : ℝ))
    (x y : Fin d → ℤ) (hxy : ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L) :
    |rwSegMat (L := L) hd β s₀ (2 * d * M) (redT (L := L) y) (redT (L := L) x) -
      TothGreen.kernel ((M : ℝ) * (β / (N : ℝ))) (fun i => y i - x i)| ≤
      (d : ℝ) * (8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 +
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((M : ℝ) * (β / (N : ℝ)))))) := by
  let δ : ℝ := β / (N : ℝ)
  let t : ℝ := (M : ℝ) * δ
  rw [rwSegMat_rounds_eq_tensorMat hL hd hN β s₀ hs₀ M]
  unfold tensorMat TothGreen.kernel
  have hP := P1D_stoch hL (pEdge_pos hβ hN).le (pEdge_lt_one (β := β) (N := N)).le
  have hPpow_stoch : ∀ k : ℕ, (∀ b a : ZMod L, 0 ≤ ((P1D (L := L) (pEdge β N)) ^ k) b a) ∧
      (∀ a : ZMod L, ∑ b : ZMod L, ((P1D (L := L) (pEdge β N)) ^ k) b a = 1) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun b a => by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun a => by simp [Matrix.one_apply]⟩
    | succ k ih =>
      refine ⟨fun b a => by
        rw [pow_succ']; exact Finset.sum_nonneg (fun c _ => mul_nonneg (hP.1 b c) (ih.1 c a)),
      fun a => by
        rw [pow_succ']; simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ c : ZMod L, ∑ b : ZMod L, P1D (L := L) (pEdge β N) b c * ((P1D (L := L) (pEdge β N)) ^ k) c a
            = ∑ c : ZMod L, (∑ b : ZMod L, P1D (L := L) (pEdge β N) b c) * ((P1D (L := L) (pEdge β N)) ^ k) c a := by
              apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
          _ = ∑ c : ZMod L, 1 * ((P1D (L := L) (pEdge β N)) ^ k) c a := by
              apply Finset.sum_congr rfl; intro c _; rw [hP.2 c]
          _ = 1 := by simp only [one_mul]; exact ih.2 a⟩
  have hPpow_le1 : ∀ b a : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b a| ≤ 1 := by
    intro b a
    rw [abs_of_nonneg ((hPpow_stoch M).1 b a)]
    calc ((P1D (L := L) (pEdge β N)) ^ M) b a
        ≤ ∑ c : ZMod L, ((P1D (L := L) (pEdge β N)) ^ M) c a :=
          Finset.single_le_sum (f := fun c => ((P1D (L := L) (pEdge β N)) ^ M) c a)
            (fun c _ => (hPpow_stoch M).1 c a) (Finset.mem_univ b)
      _ = 1 := (hPpow_stoch M).2 a
  have hq_le1 : ∀ m : ℕ, |TothHeatLine.q t m| ≤ 1 := by
    intro m
    rw [abs_of_nonneg (TothHeatLine.q_nonneg (by linarith) m)]
    exact (TothHeatLine.q_le ht1 m).trans (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
  have hW_trans : ∀ (b a : ZMod L), W1D L t b a = W1D L t (b - a) 0 := by
    intro b a; unfold W1D; simp only [sub_zero]
  have herr_i : ∀ i : Fin d,
      |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
        TothHeatLine.q t (y i - x i).natAbs| ≤
        (8 * (M : ℝ) * δ ^ 2 + 4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt t))) * 1 := by
    intro i; rw [mul_one]
    have h1 : |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
        W1D L t (redT (L := L) y i) (redT (L := L) x i)| ≤ 8 * (M : ℝ) * δ ^ 2 := by
      calc |((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i) -
              W1D L t (redT (L := L) y i) (redT (L := L) x i)|
          ≤ ∑ b : ZMod L, |((P1D (L := L) (pEdge β N)) ^ M) b (redT (L := L) x i) - W1D L t b (redT (L := L) x i)| :=
            Finset.single_le_sum (f := fun b => |((P1D (L := L) (pEdge β N)) ^ M) b (redT (L := L) x i) - W1D L t b (redT (L := L) x i)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ (redT (L := L) y i))
        _ ≤ 8 * (M : ℝ) * δ ^ 2 := P1D_pow_sub_W1D_l1_le hL hL4 hβ hN M (redT (L := L) x i)
    have h2 : |W1D L t (redT (L := L) y i) (redT (L := L) x i) - TothHeatLine.q t (y i - x i).natAbs| ≤
        4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt t)) := by
      rw [hW_trans]; dsimp only [redT]; rw [← Int.cast_sub]
      exact W1D_sub_q_le ht1 hL_tail (y i - x i) (hxy i)
    have htri := abs_sub_le
      (((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i))
      (W1D L t (redT (L := L) y i) (redT (L := L) x i))
      (TothHeatLine.q t (y i - x i).natAbs)
    linarith only [htri, h1, h2]
  have hpe := TothGreen.product_error Finset.univ
    (f := fun i : Fin d => ((P1D (L := L) (pEdge β N)) ^ M) (redT (L := L) y i) (redT (L := L) x i))
    (g := fun i : Fin d => TothHeatLine.q t (y i - x i).natAbs)
    (a := 1)
    (c := 8 * (M : ℝ) * δ ^ 2 + 4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt t)))
    zero_le_one (by positivity)
    (fun i => hPpow_le1 _ _) (fun i => hq_le1 _) herr_i
  simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at hpe
  exact hpe

/-! ## Section 2: `edgeProb` and Two-Sided Coupling for Truncated Prescribed Return Graph -/

/-- Probability of an edge-switch event under the product Bernoulli(`pEdge β N`) measure. -/
def edgeProb {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (E : EdgeCfg d L N hd → Prop) : ℝ :=
  ∑ ωe : EdgeCfg d L N hd, if E ωe then edgeMass β ωe else 0

lemma edgeMass_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ωe : EdgeCfg d L N hd) : 0 ≤ edgeMass β ωe :=
  Finset.prod_nonneg (fun e _ => by
    have h1 := (pEdge_pos hβ hN).le
    have h2 := sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le
    cases ωe e <;> simp [h1, h2])

lemma edgeProb_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (E : EdgeCfg d L N hd → Prop) : 0 ≤ edgeProb β E :=
  Finset.sum_nonneg (fun ωe _ => by split_ifs; exact edgeMass_nonneg hβ hN ωe; exact le_rfl)

lemma edgeProb_mono {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    {E₁ E₂ : EdgeCfg d L N hd → Prop} (himp : ∀ ωe, E₁ ωe → E₂ ωe) :
    edgeProb β E₁ ≤ edgeProb β E₂ :=
  Finset.sum_le_sum (fun ωe _ => by
    by_cases h1 : E₁ ωe
    · simp [h1, himp ωe h1]
    · simp only [h1, ite_false]; split_ifs; exact edgeMass_nonneg hβ hN ωe; exact le_rfl)

lemma edgeProb_union_le {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (E₁ E₂ : EdgeCfg d L N hd → Prop) :
    edgeProb β (fun ωe => E₁ ωe ∨ E₂ ωe) ≤ edgeProb β E₁ + edgeProb β E₂ := by
  unfold edgeProb; rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro ωe _
  have hnn := edgeMass_nonneg hβ hN ωe
  by_cases h1 : E₁ ωe <;> by_cases h2 : E₂ ωe <;> simp [h1, h2]
  linarith

lemma edgeProb_biUnion_le {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    {ι : Type*} (S : Finset ι) (E : ι → EdgeCfg d L N hd → Prop) :
    edgeProb β (fun ωe => ∃ i ∈ S, E i ωe) ≤ ∑ i ∈ S, edgeProb β (E i) := by
  unfold edgeProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro ωe _
  by_cases h : ∃ i ∈ S, E i ωe
  · simp only [h, ite_true]
    obtain ⟨i₀, hi₀S, hi₀⟩ := h
    calc edgeMass β ωe = if E i₀ ωe then edgeMass β ωe else 0 := by simp [hi₀]
      _ ≤ ∑ i ∈ S, if E i ωe then edgeMass β ωe else 0 :=
          Finset.single_le_sum (f := fun i => if E i ωe then edgeMass β ωe else 0)
            (fun i _ => by split_ifs; exact edgeMass_nonneg hβ hN ωe; exact le_rfl) hi₀S
  · simp only [h, ite_false]
    exact Finset.sum_nonneg (fun i _ => by split_ifs; exact edgeMass_nonneg hβ hN ωe; exact le_rfl)

/-- Finite-torus truncated prescribed return-graph event `E_{φ, ≤ N_ent}^torus`. -/
def torusPrescribedTrunc {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (N_ent : ℕ)
    (ωe : EdgeCfg d L N hd) : Prop :=
  ∃ j : ↥A₀ → ℕ, j ∈ lapTuples A₀ N_ent ∧
    ∀ a : ↥A₀, 0 < j a ∧
      ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a]) a.1 = φ₀ a.1 ∧
      ∀ k : ℕ, 0 < k → k < j a → ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a.1 ∉ T₀

/-- Two-sided continuous-to-discrete coupling for the truncated prescribed return-graph event. -/
theorem two_sided_E_phi_coupling {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A : Finset (Fin d → ℤ)) (hAT : A ⊆ T) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hφT : ∀ x ∈ A, φ x ∈ T) (N_ent : ℕ) {ε q_max : ℝ}
    (hε : 0 < ε) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let hit := fun ω (S : Finset (Fin d → ℤ)) x y j =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k, 0 < k → k < j → orbit ω k x ∉ S
    let E_cont : Set Ω := {ω | ∃ j : ↥A → ℕ, j ∈ lapTuples A N_ent ∧ ∀ a : ↥A, hit ω T a.1 (φ a.1) (j a)}
    ∃ (q L_coup : ℝ) (R_box : ℕ), 0 < q ∧ q ≤ q_max ∧ (N_ent : ℝ) * q ≤ ε / 4 ∧
      (∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_box) ∧
      max 100 ((2 * (R_box + 3) : ℕ) : ℝ) ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ}, 0 < N → N_coup ≤ (N : ℝ) →
            let T₀ : Finset (Tor d L) := T.image (redT (L := L))
            let A₀ : Finset (Tor d L) := A.image (redT (L := L))
            let φ₀ : Tor d L → Tor d L := fun u =>
              if h : ∃ x ∈ T, redT (L := L) x = u then redT (L := L) (φ (Classical.choose h)) else u
            |(μ E_cont).toReal - edgeProb (L := L) (N := N) (hd := hd) β
              (torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent)| ≤ ε / 2 := by
  intro orbit hit E_cont
  let R_init : ℕ := T.sup (fun x => Finset.univ.sup (fun i : Fin d => (x i).natAbs))
  have hT_init : ∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    intro x hx
    rw [mem_cubeZ_zero_iff]
    intro i
    have hnat : (x i).natAbs ≤ R_init :=
      (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun y => Finset.univ.sup (fun j : Fin d => (y j).natAbs)) hx)
    have hle : |x i| ≤ (R_init : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hnat
    exact abs_le.mp hle
  obtain ⟨q, L_coup, R_box, hq0, hq_le, hNq, hRinit, hLcoup, hbase⟩ :=
    exists_multi_coupling_base hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef
      N_ent R_init le_rfl hβ.le hε hq_max0 hq_max1
  have hT_box : ∀ x ∈ T, x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
    intro x hx
    rw [mem_cubeZ_zero_iff]
    intro i
    have hi := (mem_cubeZ_zero_iff.mp (hT_init x hx)) i
    have hR : (R_init : ℤ) ≤ (R_box : ℤ) := by exact_mod_cast hRinit
    exact ⟨by omega, by omega⟩
  refine ⟨q, L_coup, R_box, hq0, hq_le, hNq, hT_box, hLcoup, ?_⟩
  intro L _ hL hLge
  obtain ⟨N_coup, hNcoup1, hNbase⟩ := hbase hL hLge
  refine ⟨N_coup, hNcoup1, ?_⟩
  intro N hN hNge T₀ A₀ φ₀
  have hRL : 2 * R_box < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ L_coup := le_trans (le_max_right _ _) hLcoup
    have h2 : (2 * (R_box + 3) : ℕ) ≤ L := by exact_mod_cast h1.trans hLge
    omega
  have hinj_box : Set.InjOn (redT (L := L)) (cubeZ (0 : Fin d → ℤ) R_box : Set (Fin d → ℤ)) :=
    fun x hx y hy hxy => redT_inj_on_cubeZ hRL hx hy hxy
  have hinj_T : Set.InjOn (redT (L := L)) (T : Set (Fin d → ℤ)) :=
    fun x hx y hy hxy => hinj_box (hT_box x hx) (hT_box y hy) hxy
  have hinj_A : Set.InjOn (redT (L := L)) (A : Set (Fin d → ℤ)) :=
    fun x hx y hy hxy => hinj_T (hAT hx) (hAT hy) hxy
  have hφ₀_eq : ∀ x ∈ A, φ₀ (redT (L := L) x) = redT (L := L) (φ x) := by
    intro x hx
    dsimp only [φ₀]
    have hex : ∃ y ∈ T, redT (L := L) y = redT (L := L) x := ⟨x, hAT hx, rfl⟩
    simp only [hex, dite_true]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = x := hinj_T hch.1 (hAT hx) hch.2
    rw [heq]
  let eA : ↥A ≃ ↥A₀ :=
    { toFun := fun a => ⟨redT (L := L) a.1, Finset.mem_image_of_mem _ a.2⟩
      invFun := fun u => ⟨Classical.choose (Finset.mem_image.mp u.2),
        (Classical.choose_spec (Finset.mem_image.mp u.2)).1⟩
      left_inv := fun a => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem (redT (L := L)) a.2))
        exact hinj_A hspec.1 a.2 hspec.2
      right_inv := fun u => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
  obtain ⟨hlaw, BadAll, hBad_le, hgood⟩ := hNbase hN hNge
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
      (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
  let E_disc : EdgeCfg d L N hd → Prop := torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent
  let F_set : Set Ω := {ω | E_disc (disc ω)}
  have hF_meas : (μ F_set).toReal = edgeProb (L := L) (N := N) (hd := hd) β E_disc := by
    let S_good : Finset (EdgeCfg d L N hd) := Finset.univ.filter (fun ωe => E_disc ωe)
    have hF_eq : F_set = ⋃ ωe ∈ S_good, {ω | disc ω = ωe} := by
      ext ω; simp only [F_set, S_good, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨disc ω, h, rfl⟩
      · rintro ⟨ωe, hE, heq⟩; rw [heq]; exact hE
    have hdisj : Set.PairwiseDisjoint (S_good : Set (EdgeCfg d L N hd)) (fun ωe => {ω | disc ω = ωe}) := by
      intro ωe₁ _ ωe₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      exact hne (h1.symm.trans h2)
    rw [hF_eq, MeasureTheory.measure_biUnion_finset hdisj (fun ωe _ => (hlaw ωe).2),
      ENNReal.toReal_sum (fun ωe _ => MeasureTheory.measure_ne_top μ _)]
    have hsum_eq : ∑ ωe ∈ S_good, (μ {ω | disc ω = ωe}).toReal = ∑ ωe ∈ S_good, edgeMass β ωe :=
      Finset.sum_congr rfl (fun ωe _ => (hlaw ωe).1)
    rw [hsum_eq]
    unfold edgeProb; dsimp only [S_good]; rw [Finset.sum_filter]
  have hiff : ∀ ω, ω ∉ BadAll → (ω ∈ E_cont ↔ E_disc (disc ω)) := by
    intro ω hω
    have htrack := (hgood ω hω).1
    have hmem_T : ∀ (a : ↥A) (k : ℕ), k ≤ N_ent →
        (orbit ω k a.1 ∈ T ↔ ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) a.1) ∈ T₀) := by
      intro a k hk
      have htk := htrack a.1 (hT_init a.1 (hAT a.2)) k hk
      rw [← htk.2]
      constructor
      · intro hm; exact Finset.mem_image_of_mem _ hm
      · intro hm
        obtain ⟨y, hyT, hyred⟩ := Finset.mem_image.mp hm
        have heq : y = orbit ω k a.1 := hinj_box (hT_box y hyT) htk.1 hyred
        rwa [← heq]
    have heq_φ : ∀ (a : ↥A) (k : ℕ), k ≤ N_ent →
        (orbit ω k a.1 = φ a.1 ↔
          ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) a.1) = φ₀ (redT (L := L) a.1)) := by
      intro a k hk
      have htk := htrack a.1 (hT_init a.1 (hAT a.2)) k hk
      rw [← htk.2, hφ₀_eq a.1 a.2]
      exact ⟨fun h => congrArg _ h, fun h => hinj_box htk.1 (hT_box (φ a.1) (hφT a.1 a.2)) h⟩
    constructor
    · rintro ⟨j, hjlap, hhit⟩
      refine ⟨fun u => j (eA.symm u), ?_, ?_⟩
      · rw [mem_lapTuples] at hjlap ⊢
        refine ⟨fun u => hjlap.1 (eA.symm u), ?_⟩
        rw [Equiv.sum_comp eA.symm j]; exact hjlap.2
      · intro u
        set a := eA.symm u
        have hau : redT (L := L) a.1 = u.1 := congrArg Subtype.val (eA.apply_symm_apply u)
        have hja_le : j a ≤ N_ent := ((mem_lapTuples.mp hjlap).1 a).2
        obtain ⟨hpos, heq, hno⟩ := hhit a
        rw [← hau]
        refine ⟨hpos, (heq_φ a (j a) hja_le).mp heq, fun k hk0 hklt => ?_⟩
        exact mt (hmem_T a k (le_of_lt (lt_of_lt_of_le hklt hja_le))).mpr (hno k hk0 hklt)
    · rintro ⟨j₀, hj₀lap, hhit₀⟩
      refine ⟨fun a => j₀ (eA a), ?_, ?_⟩
      · rw [mem_lapTuples] at hj₀lap ⊢
        refine ⟨fun a => hj₀lap.1 (eA a), ?_⟩
        rw [Equiv.sum_comp eA j₀]; exact hj₀lap.2
      · intro a
        have hja_le : j₀ (eA a) ≤ N_ent := ((mem_lapTuples.mp hj₀lap).1 (eA a)).2
        obtain ⟨hpos, heq, hno⟩ := hhit₀ (eA a)
        refine ⟨hpos, (heq_φ a (j₀ (eA a)) hja_le).mpr heq, fun k hk0 hklt => ?_⟩
        exact mt (hmem_T a k (le_of_lt (lt_of_lt_of_le hklt hja_le))).mp (hno k hk0 hklt)
  have h1 : (μ E_cont).toReal ≤ (μ F_set).toReal + (μ BadAll).toReal := by
    have hsub : E_cont ⊆ F_set ∪ BadAll := by
      intro ω hω; by_cases hb : ω ∈ BadAll
      · exact Or.inr hb
      · exact Or.inl ((hiff ω hb).mp hω)
    have hm := (MeasureTheory.measure_mono (μ := μ) hsub).trans (MeasureTheory.measure_union_le (μ := μ) F_set BadAll)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hm
    rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
  have h2 : (μ F_set).toReal ≤ (μ E_cont).toReal + (μ BadAll).toReal := by
    have hsub : F_set ⊆ E_cont ∪ BadAll := by
      intro ω hω; by_cases hb : ω ∈ BadAll
      · exact Or.inr hb
      · exact Or.inl ((hiff ω hb).mpr hω)
    have hm := (MeasureTheory.measure_mono (μ := μ) hsub).trans (MeasureTheory.measure_union_le (μ := μ) E_cont BadAll)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hm
    rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
  rw [← hF_meas]
  exact abs_le.mpr ⟨by linarith only [h2, hBad_le], by linarith only [h1, hBad_le]⟩

end
end TothJBE
