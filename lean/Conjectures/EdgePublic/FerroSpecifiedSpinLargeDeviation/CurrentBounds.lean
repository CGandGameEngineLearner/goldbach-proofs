import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SpinOps
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorTrace
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.BlockGeom
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TwistBounds

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section CurrentBounds

lemma card_X_eq_V (l : ℕ) : Fintype.card (X l) = V l := by simp [X, V, ZMod.card]

lemma card_E_eq_three_V (l : ℕ) : Fintype.card (E l) = 3 * V l := by
  rw [Fintype.card_prod, card_X_eq_V, Fintype.card_fin]; ring

lemma opNorm_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    opNorm (-A) = opNorm A := by
  have h : -A = (-1 : ℂ) • A := by ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h, opNorm_smul]; simp

lemma opNorm_mul3_le {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    opNorm (A * B * C) ≤ opNorm A * opNorm B * opNorm C :=
  (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg C))

lemma qExp_smul {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    qExp ρ (c • A) = c * qExp ρ A := by
  unfold qExp; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma qExp_add {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExp ρ (A + B) = qExp ρ A + qExp ρ B := by
  unfold qExp; rw [Matrix.mul_add, Matrix.trace_add]

lemma qExp_sub {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExp ρ (A - B) = qExp ρ A - qExp ρ B := by
  unfold qExp; rw [Matrix.mul_sub, Matrix.trace_sub]

lemma qExp_sum {n ι : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (s : Finset ι)
    (f : ι → Matrix n n ℂ) : qExp ρ (∑ i ∈ s, f i) = ∑ i ∈ s, qExp ρ (f i) := by
  unfold qExp; rw [Finset.mul_sum, Matrix.trace_sum]

lemma qExpR_add {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExpR ρ (A + B) = qExpR ρ A + qExpR ρ B := by
  unfold qExpR; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

lemma qExpR_sub {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) :
    qExpR ρ (A - B) = qExpR ρ A - qExpR ρ B := by
  unfold qExpR; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

lemma qExpR_smul {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (c : ℝ) (A : Matrix n n ℂ) :
    qExpR ρ ((c : ℂ) • A) = c * qExpR ρ A := by
  unfold qExpR; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma herm_pow {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (k : ℕ) : (A ^ k)ᴴ = A ^ k := by
  have hcomm : ∀ m : ℕ, A * A ^ m = A ^ m * A := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, ← mul_assoc, ihm, mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, hA.eq, ih]
    exact hcomm k

lemma matComm_zero_right {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    matComm A 0 = 0 := by unfold matComm; simp

lemma matComm_one_right {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    matComm A 1 = 0 := by unfold matComm; simp

lemma matComm_add_right {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    matComm A (B + C) = matComm A B + matComm A C := by
  unfold matComm; rw [Matrix.mul_add, Matrix.add_mul]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma matComm_add_left {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    matComm (A + B) C = matComm A C + matComm B C := by
  unfold matComm; rw [Matrix.mul_add, Matrix.add_mul]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma matComm_sub_right {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    matComm A (B - C) = matComm A B - matComm A C := by
  unfold matComm; rw [Matrix.mul_sub, Matrix.sub_mul]; ext i j; simp only [Matrix.sub_apply]; ring

lemma matComm_smul_right {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (A B : Matrix n n ℂ) :
    matComm A (c • B) = c • matComm A B := by
  unfold matComm; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma matComm_smul_left {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (A B : Matrix n n ℂ) :
    matComm (c • A) B = c • matComm A B := by
  unfold matComm; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma matComm_sum_right {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (A : Matrix n n ℂ) (f : ι → Matrix n n ℂ) :
    matComm A (∑ i ∈ s, f i) = ∑ i ∈ s, matComm A (f i) := by
  unfold matComm; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma matComm_sum_left {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    matComm (∑ i ∈ s, f i) B = ∑ i ∈ s, matComm (f i) B := by
  unfold matComm; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma matComm_mul_right {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    matComm A (B * C) = matComm A B * C + B * matComm A C := by
  unfold matComm; rw [Matrix.sub_mul, Matrix.mul_sub]; simp only [mul_assoc]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma matComm_mul_left {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    matComm (A * B) C = A * matComm B C + matComm A C * B := by
  unfold matComm; rw [Matrix.sub_mul, Matrix.mul_sub]; simp only [mul_assoc]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma opNorm_matComm_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (U : Matrix n n ℂ) :
    opNorm (matComm H Uᴴ) = opNorm (matComm H U) := by
  have h : matComm H Uᴴ = -(matComm H U)ᴴ := by
    unfold matComm; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq]
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
  rw [h, opNorm_neg, opNorm_conjTranspose]

lemma opNorm_matComm_pow_le {l : ℕ} (H A : Mat l) (k : ℕ) :
    opNorm (matComm H (A ^ k)) ≤ (k : ℝ) * opNorm A ^ (k - 1) * opNorm (matComm H A) := by
  induction k with
  | zero => rw [pow_zero, matComm_one_right, opNorm_zero]; simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, matComm_mul_right]
      have h1 : opNorm (matComm H (A ^ (m + 1)) * A) ≤
          ((m + 1 : ℕ) : ℝ) * opNorm A ^ (m + 1) * opNorm (matComm H A) := by
        have hs := (opNorm_mul_le (matComm H (A ^ (m + 1))) A).trans
          (mul_le_mul_of_nonneg_right ih (opNorm_nonneg A))
        simp only [Nat.add_sub_cancel] at hs
        exact hs.trans_eq (by rw [pow_succ]; ring)
      have h2 : opNorm (A ^ (m + 1) * matComm H A) ≤ opNorm A ^ (m + 1) * opNorm (matComm H A) :=
        (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_pow_le A (m + 1)) (opNorm_nonneg _))
      have ha := opNorm_add_le (matComm H (A ^ (m + 1)) * A) (A ^ (m + 1) * matComm H A)
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hmul_eq : ((m + 1 + 1 : ℕ) : ℝ) * opNorm A ^ (m + 1) * opNorm (matComm H A) =
          ((m + 1 : ℕ) : ℝ) * opNorm A ^ (m + 1) * opNorm (matComm H A) +
          opNorm A ^ (m + 1) * opNorm (matComm H A) := by push_cast; ring
      rw [hsub, hmul_eq]; linarith

noncomputable def J_weighted (l : ℕ) (g : E l → ℝ) (a : Fin 3) : Mat l :=
  (((V l : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e : E l, (g e : ℂ) • J_bond l e.1 (tip e) a

lemma J_weighted_herm (l : ℕ) (g : E l → ℝ) (a : Fin 3) : (J_weighted l g a).IsHermitian := by
  unfold Matrix.IsHermitian J_weighted
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  refine congrArg₂ HSMul.hSMul (by simp) (Finset.sum_congr rfl fun e _ => ?_)
  rw [Matrix.conjTranspose_smul, (J_bond_herm l (site_ne_tip e) a).eq]; simp

lemma J_weighted_opNorm_le (l : ℕ) (g : E l → ℝ) (a : Fin 3) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ e, |g e| ≤ G) : opNorm (J_weighted l g a) ≤ (3 / 2 : ℝ) * G := by
  unfold J_weighted
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le)]
  have hsum : opNorm (∑ e : E l, (g e : ℂ) • J_bond l e.1 (tip e) a) ≤ ∑ _e : E l, (1 / 2 : ℝ) * G := by
    refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hg e) (J_bond_opNorm_le l (site_ne_tip e) a) (opNorm_nonneg _) hG).trans_eq (by ring)
  calc (V l : ℝ)⁻¹ * opNorm _ ≤ (V l : ℝ)⁻¹ * ∑ _e : E l, (1 / 2 : ℝ) * G :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le)
    _ = (3 / 2 : ℝ) * G := by
        rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul]
        push_cast; field_simp [hVpos.ne']

noncomputable def catSqrt : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | n + 2 => (1 / 2 : ℝ) * ∑ k : Fin (n + 1), catSqrt (k.val + 1) * catSqrt (n + 1 - k.val)
termination_by n => n
decreasing_by
  all_goals have := k.isLt; omega

lemma catSqrt_zero : catSqrt 0 = 0 := by conv_lhs => unfold catSqrt
lemma catSqrt_one : catSqrt 1 = 1 / 2 := by conv_lhs => unfold catSqrt

lemma catSqrt_succ_succ (n : ℕ) :
    catSqrt (n + 2) = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), catSqrt (k + 1) * catSqrt (n + 1 - k) := by
  conv_lhs => unfold catSqrt
  rw [Fin.sum_univ_eq_sum_range (fun k => catSqrt (k + 1) * catSqrt (n + 1 - k)) (n + 1)]

lemma catSqrt_nonneg (n : ℕ) : 0 ≤ catSqrt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [catSqrt_zero]
    | 1 => rw [catSqrt_one]; norm_num
    | m + 2 =>
      rw [catSqrt_succ_succ]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk => ?_)
      have hlt := Finset.mem_range.mp hk
      exact mul_nonneg (ih (k + 1) (by omega)) (ih (m + 1 - k) (by omega))

lemma sum_catSqrt_half_le (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), catSqrt n * (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
  induction N with
  | zero => simp [catSqrt_zero]
  | succ N ih =>
    let f : ℕ → ℝ := fun n => catSqrt n * (1 / 2 : ℝ) ^ n
    have hf_nn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (catSqrt_nonneg n) (pow_nonneg (by norm_num) n)
    have hsplit : ∑ n ∈ Finset.range (N + 2), f n = f 0 + f 1 + ∑ m ∈ Finset.range N, f (m + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; ring
    have hf0 : f 0 = 0 := by simp [f, catSqrt_zero]
    have hf1 : f 1 = 1 / 4 := by dsimp only [f]; rw [catSqrt_one]; norm_num
    have hterm : ∀ m ∈ Finset.range N,
        f (m + 2) = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), f (k + 1) * f (m + 1 - k) := by
      intro m _
      dsimp only [f]
      rw [catSqrt_succ_succ, mul_assoc, Finset.sum_mul]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k hk => ?_)
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1 - k) = (1 / 2 : ℝ) ^ (m + 2) := by
        rw [← pow_add]; exact congrArg ((1 / 2 : ℝ) ^ ·) (by omega)
      rw [← hpow]; ring
    let s : Finset (Σ _ : ℕ, ℕ) := (Finset.range N).sigma (fun m => Finset.range (m + 1))
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2 + 1, p.1 + 1 - p.2)
    have hφ_inj : Set.InjOn φ ↑s := by
      rintro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ h₂ heq
      have hm₁ : k₁ < m₁ + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h₁)).2
      have hm₂ : k₂ < m₂ + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp h₂)).2
      have hfst : k₁ + 1 = k₂ + 1 := congr_arg Prod.fst heq
      have hsnd : m₁ + 1 - k₁ = m₂ + 1 - k₂ := congr_arg Prod.snd heq
      have hk : k₁ = k₂ := by omega
      have hm : m₁ = m₂ := by omega
      subst hk; subst hm; rfl
    have hφ_sub : s.image φ ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨m, k⟩, hmk, rfl⟩
      have hm : m < N := Finset.mem_range.mp (Finset.mem_sigma.mp hmk).1
      have hk : k < m + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hmk).2
      have h1 : k + 1 < N + 1 := by omega
      have h2 : m + 1 - k < N + 1 := by omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
    have hdouble : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), f (k + 1) * f (m + 1 - k) ≤
        (∑ a ∈ Finset.range (N + 1), f a) * (∑ b ∈ Finset.range (N + 1), f b) := by
      have h1 := (Finset.sum_sigma (Finset.range N) (fun m => Finset.range (m + 1))
        (fun p => f (φ p).1 * f (φ p).2)).symm
      have h2 := (Finset.sum_image (f := fun q : ℕ × ℕ => f q.1 * f q.2)
        (fun p hp q hq heq => hφ_inj hp hq heq)).symm
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg hφ_sub
        (f := fun q : ℕ × ℕ => f q.1 * f q.2) fun q _ _ => mul_nonneg (hf_nn q.1) (hf_nn q.2)
      have h4 : ∑ q ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), f q.1 * f q.2 =
          (∑ a ∈ Finset.range (N + 1), f a) * (∑ b ∈ Finset.range (N + 1), f b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        exact (Finset.mul_sum _ _ _).symm
      rw [h1, h2, ← h4]; exact h3
    have hSnn : 0 ≤ ∑ a ∈ Finset.range (N + 1), f a := Finset.sum_nonneg fun a _ => hf_nn a
    have hsum_eq : ∑ m ∈ Finset.range N, f (m + 2) =
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), f (k + 1) * f (m + 1 - k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    change ∑ n ∈ Finset.range (N + 2), f n ≤ 1 / 2
    rw [hsplit, hf0, hf1, hsum_eq]
    nlinarith

lemma catSqrt_le (n : ℕ) : catSqrt n ≤ (2 : ℝ) ^ n / 2 := by
  have h1 : catSqrt n * (1 / 2 : ℝ) ^ n ≤ 1 / 2 :=
    (Finset.single_le_sum (fun k _ => mul_nonneg (catSqrt_nonneg k) (pow_nonneg (by norm_num) k))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (sum_catSqrt_half_le n)
  have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  have hc : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc catSqrt n = (catSqrt n * (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by rw [mul_assoc, hc, mul_one]
    _ ≤ (2 : ℝ) ^ n / 2 := hmul.trans_eq (by ring)

lemma catSqrt_conv (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), catSqrt k * catSqrt (m - k) =
      2 * catSqrt m - if m = 1 then 1 else 0 := by
  match m with
  | 0 => simp [catSqrt_zero]
  | 1 => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [catSqrt_zero, catSqrt_one]
  | n + 2 =>
    rw [if_neg (by omega : n + 2 ≠ 1), sub_zero, catSqrt_succ_succ,
      Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.sub_self, catSqrt_zero, mul_zero, zero_mul, add_zero,
      Nat.succ_sub_succ_eq_sub]; ring

lemma nat_mul_half_pow_le (m : ℕ) : ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 2 * (3 / 4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hrat : (((k + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast; linarith
      calc (((k + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 2)
          = ((((k + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ ((3 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hrat (pow_nonneg (by norm_num) _)
        _ ≤ (3 / 4 : ℝ) * (2 * (3 / 4 : ℝ) ^ (k + 1)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (3 / 4 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

lemma sum_nat_mul_half_pow (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 - ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

lemma sum_half_pow_le (N : ℕ) : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
  have hexact : ∀ M, ∑ n ∈ Finset.range M, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = 1 - (1 / 2 : ℝ) ^ M := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hexact N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

lemma catSqrt_mul_quarter_pow_le (n : ℕ) : catSqrt n * (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hc : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc catSqrt n * (1 / 4 : ℝ) ^ n ≤ ((2 : ℝ) ^ n / 2) * (1 / 4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (catSqrt_le n) (pow_nonneg (by norm_num) n)
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [hc, mul_one]

lemma tendsto_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (f : ι → ℕ → E) (a : ι → E) (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons x s hx ih =>
    simp_rw [Finset.sum_cons]
    exact (h x (Finset.mem_cons_self x s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

lemma opNorm_tsum_mat_le {l : ℕ} (M : ℕ → Mat l) (B : Mat l) {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ η ζ, HasSum (fun n => M n η ζ) (B η ζ))
    (hbd : ∀ N, opNorm (∑ n ∈ Finset.range N, M n) ≤ C) : opNorm B ≤ C := by
  refine opNorm_le_of_mulVec hC fun v => ?_
  have ht_e : ∀ η : Cfg l, Filter.Tendsto (fun N => (toEucCLM (∑ n ∈ Finset.range N, M n) v).ofLp η)
      Filter.atTop (nhds ((toEucCLM B v).ofLp η)) := fun η => by
    have heq : ∀ N, (toEucCLM (∑ n ∈ Finset.range N, M n) v).ofLp η =
        ∑ ζ : Cfg l, (∑ n ∈ Finset.range N, M n η ζ) * v.ofLp ζ := fun N => by
      change ((∑ n ∈ Finset.range N, M n) *ᵥ v.ofLp) η = _
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply]
    simp_rw [heq]
    exact tendsto_finset_sum_aux Finset.univ _ _ fun ζ _ => (hsum η ζ).tendsto_sum_nat.mul_const (v.ofLp ζ)
  have ht_sq : Filter.Tendsto (fun N => ‖toEucCLM (∑ n ∈ Finset.range N, M n) v‖ ^ 2)
      Filter.atTop (nhds (‖toEucCLM B v‖ ^ 2)) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    exact tendsto_finset_sum_aux Finset.univ _ _ fun η _ => ((ht_e η).norm).pow 2
  have hsq : ‖toEucCLM B v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 :=
    le_of_tendsto ht_sq (Filter.Eventually.of_forall fun N =>
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_mulVec_le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hbd N) (norm_nonneg v))) 2)
  nlinarith [norm_nonneg (toEucCLM B v), mul_nonneg hC (norm_nonneg v)]

noncomputable def sqrtSeries {l : ℕ} (A : Mat l) : Mat l :=
  fun η ζ => ∑' n : ℕ, ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ

noncomputable def sqrtComp {l : ℕ} (A : Mat l) : Mat l := 1 - sqrtSeries A

lemma sqrtSeries_term_norm_le {l : ℕ} {A : Mat l} (hAn : opNorm A ≤ 1 / 4) (n : ℕ) (η ζ : Cfg l) :
    ‖((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (catSqrt_nonneg n)]
  have h1 : ‖(A ^ n) η ζ‖ ≤ (1 / 4 : ℝ) ^ n :=
    ((norm_entry_le_opNorm (A ^ n) η ζ).trans (opNorm_pow_le A n)).trans
      (pow_le_pow_left₀ (opNorm_nonneg A) hAn n)
  exact (mul_le_mul_of_nonneg_left h1 (catSqrt_nonneg n)).trans (catSqrt_mul_quarter_pow_le n)

lemma sqrtSeries_summable {l : ℕ} {A : Mat l} (hAn : opNorm A ≤ 1 / 4) (η ζ : Cfg l) :
    Summable fun n : ℕ => ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ))
    (fun n => sqrtSeries_term_norm_le hAn n η ζ)

lemma sqrtComp_herm {l : ℕ} {A : Mat l} (hA : A.IsHermitian) (hAn : opNorm A ≤ 1 / 4) :
    (sqrtComp A).IsHermitian := by
  have hS : (sqrtSeries A).IsHermitian := by
    ext η ζ
    change star (∑' n : ℕ, ((catSqrt n : ℝ) : ℂ) * (A ^ n) ζ η) =
      ∑' n : ℕ, ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ
    rw [Complex.star_def]
    have ht1 : Filter.Tendsto (fun N => (starRingEnd ℂ) (∑ n ∈ Finset.range N, ((catSqrt n : ℝ) : ℂ) * (A ^ n) ζ η))
        Filter.atTop (nhds ((starRingEnd ℂ) (∑' n : ℕ, ((catSqrt n : ℝ) : ℂ) * (A ^ n) ζ η))) :=
      (Complex.continuous_conj.tendsto _).comp (sqrtSeries_summable hAn ζ η).hasSum.tendsto_sum_nat
    have ht2 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ)
        Filter.atTop (nhds (∑' n : ℕ, ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ)) :=
      (sqrtSeries_summable hAn η ζ).hasSum.tendsto_sum_nat
    have hfun : (fun N => (starRingEnd ℂ) (∑ n ∈ Finset.range N, ((catSqrt n : ℝ) : ℂ) * (A ^ n) ζ η)) =
        fun N => ∑ n ∈ Finset.range N, ((catSqrt n : ℝ) : ℂ) * (A ^ n) η ζ := by
      funext N; rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have h := congr_fun (congr_fun (herm_pow hA n) η) ζ
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrArg (((catSqrt n : ℝ) : ℂ) * ·) h
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 ht2
  unfold Matrix.IsHermitian sqrtComp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS.eq]

lemma sqrtComp_sq {l : ℕ} {A : Mat l} (hAn : opNorm A ≤ 1 / 4) :
    sqrtComp A * sqrtComp A = 1 - A := by
  have hS2 : sqrtSeries A * sqrtSeries A = (2 : ℂ) • sqrtSeries A - A := by
    ext η ζ
    change ∑ θ : Cfg l, (∑' a : ℕ, ((catSqrt a : ℝ) : ℂ) * (A ^ a) η θ) *
        (∑' b : ℕ, ((catSqrt b : ℝ) : ℂ) * (A ^ b) θ ζ) = ((2 : ℂ) • sqrtSeries A - A) η ζ
    have hprod : ∀ θ : Cfg l,
        (∑' a : ℕ, ((catSqrt a : ℝ) : ℂ) * (A ^ a) η θ) *
          (∑' b : ℕ, ((catSqrt b : ℝ) : ℂ) * (A ^ b) θ ζ) =
        ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1),
          (((catSqrt k : ℝ) : ℂ) * (A ^ k) η θ) * (((catSqrt (m - k) : ℝ) : ℂ) * (A ^ (m - k)) θ ζ) := fun θ => by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (sqrtSeries_summable hAn η θ).norm (sqrtSeries_summable hAn θ ζ).norm]
      exact tsum_congr fun m => Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun p : ℕ × ℕ => (((catSqrt p.1 : ℝ) : ℂ) * (A ^ p.1) η θ) *
          (((catSqrt p.2 : ℝ) : ℂ) * (A ^ p.2) θ ζ)) m
    simp_rw [hprod]
    have hsum_m : ∀ θ : Cfg l, Summable fun m : ℕ => ∑ k ∈ Finset.range (m + 1),
        (((catSqrt k : ℝ) : ℂ) * (A ^ k) η θ) * (((catSqrt (m - k) : ℝ) : ℂ) * (A ^ (m - k)) θ ζ) := fun θ => by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)) fun m => ?_
      calc ‖∑ k ∈ Finset.range (m + 1),
              (((catSqrt k : ℝ) : ℂ) * (A ^ k) η θ) * (((catSqrt (m - k) : ℝ) : ℂ) * (A ^ (m - k)) θ ζ)‖
          ≤ ∑ k ∈ Finset.range (m + 1), ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [norm_mul]
              exact (mul_le_mul (sqrtSeries_term_norm_le hAn k η θ)
                (sqrtSeries_term_norm_le hAn (m - k) θ ζ) (norm_nonneg _) (by positivity)).trans_eq
                (by rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - k)) =
                  (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (m - k)) by ring, ← pow_add, Nat.add_sub_of_le hkm]))
        _ = (1 / 4 : ℝ) * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m :=
            (mul_le_mul_of_nonneg_left (nat_mul_half_pow_le m) (by norm_num)).trans_eq (by ring)
    rw [← Summable.tsum_finsetSum fun θ _ => hsum_m θ]
    have hinner : ∀ m : ℕ, ∑ θ : Cfg l, ∑ k ∈ Finset.range (m + 1),
          (((catSqrt k : ℝ) : ℂ) * (A ^ k) η θ) * (((catSqrt (m - k) : ℝ) : ℂ) * (A ^ (m - k)) θ ζ) =
        (2 : ℂ) * (((catSqrt m : ℝ) : ℂ) * (A ^ m) η ζ) - if m = 1 then A η ζ else 0 := fun m => by
      rw [Finset.sum_comm]
      have h1 : ∑ k ∈ Finset.range (m + 1), ∑ θ : Cfg l,
            (((catSqrt k : ℝ) : ℂ) * (A ^ k) η θ) * (((catSqrt (m - k) : ℝ) : ℂ) * (A ^ (m - k)) θ ζ) =
          (∑ k ∈ Finset.range (m + 1), ((catSqrt k : ℝ) : ℂ) * ((catSqrt (m - k) : ℝ) : ℂ)) * (A ^ m) η ζ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpm : (A ^ k * A ^ (m - k)) η ζ = (A ^ m) η ζ := by rw [← pow_add, Nat.add_sub_of_le hkm]
        rw [← hpm, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ => by ring
      rw [h1]
      have hc := congr_arg Complex.ofReal (catSqrt_conv m)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] at hc
      rw [hc]
      by_cases hm1 : m = 1
      · subst hm1; simp only [↓reduceIte, pow_one, Complex.ofReal_one]; ring
      · simp only [hm1, ↓reduceIte, Complex.ofReal_zero, sub_zero]; ring
    simp_rw [hinner]
    rw [(((sqrtSeries_summable hAn η ζ).mul_left (2 : ℂ)).hasSum.sub (hasSum_ite_eq 1 (A η ζ))).tsum_eq,
      tsum_mul_left]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sqrtSeries]
  unfold sqrtComp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS2]
  ext η ζ; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma sqrtComp_opNorm_le {l : ℕ} {A : Mat l} (hAn : opNorm A ≤ 1 / 4) : opNorm (sqrtComp A) ≤ 2 := by
  have hS : opNorm (sqrtSeries A) ≤ 1 := by
    refine opNorm_tsum_mat_le (fun n => ((catSqrt n : ℝ) : ℂ) • A ^ n) (sqrtSeries A) zero_le_one
      (fun η ζ => by simpa [Matrix.smul_apply, smul_eq_mul, sqrtSeries] using (sqrtSeries_summable hAn η ζ).hasSum)
      (fun N => (opNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans (sum_half_pow_le N)))
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (catSqrt_nonneg n)]
    have hpow : opNorm (A ^ n) ≤ (1 / 4 : ℝ) ^ n :=
      (opNorm_pow_le A n).trans (pow_le_pow_left₀ (opNorm_nonneg A) hAn n)
    exact (mul_le_mul_of_nonneg_left hpow (catSqrt_nonneg n)).trans (catSqrt_mul_quarter_pow_le n)
  unfold sqrtComp
  linarith [opNorm_sub_le (1 : Mat l) (sqrtSeries A), opNorm_one_le (n := Cfg l)]

lemma hasSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasSum_zero
  | cons x s hx ih =>
    simp_rw [Finset.sum_cons]
    exact (h x (Finset.mem_cons_self x s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

lemma sqrtComp_comm_opNorm_le {l : ℕ} (H : Mat l) {A : Mat l} (hAn : opNorm A ≤ 1 / 4) :
    opNorm (matComm H (sqrtComp A)) ≤ 4 * opNorm (matComm H A) := by
  have heq : matComm H (sqrtComp A) = -matComm H (sqrtSeries A) := by
    unfold sqrtComp; rw [matComm_sub_right, matComm_one_right, zero_sub]
  rw [heq, opNorm_neg]
  refine opNorm_tsum_mat_le (fun n => matComm H (((catSqrt n : ℝ) : ℂ) • A ^ n))
    (matComm H (sqrtSeries A)) (mul_nonneg (by norm_num) (opNorm_nonneg _)) ?_ ?_
  · intro η ζ
    have hL : HasSum (fun n => (H * (((catSqrt n : ℝ) : ℂ) • A ^ n)) η ζ) ((H * sqrtSeries A) η ζ) := by
      have ht : ∀ n, (H * (((catSqrt n : ℝ) : ℂ) • A ^ n)) η ζ =
          ∑ θ : Cfg l, H η θ * (((catSqrt n : ℝ) : ℂ) * (A ^ n) θ ζ) := fun n => by
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [ht]
      exact hasSum_finset_sum Finset.univ _ _ fun θ _ => (sqrtSeries_summable hAn θ ζ).hasSum.mul_left (H η θ)
    have hR : HasSum (fun n => ((((catSqrt n : ℝ) : ℂ) • A ^ n) * H) η ζ) ((sqrtSeries A * H) η ζ) := by
      have ht : ∀ n, ((((catSqrt n : ℝ) : ℂ) • A ^ n) * H) η ζ =
          ∑ θ : Cfg l, (((catSqrt n : ℝ) : ℂ) * (A ^ n) η θ) * H θ ζ := fun n => by
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [ht]
      exact hasSum_finset_sum Finset.univ _ _ fun θ _ => (sqrtSeries_summable hAn η θ).hasSum.mul_right (H θ ζ)
    exact hL.sub hR
  · intro N
    refine (opNorm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.range N, opNorm (matComm H (((catSqrt n : ℝ) : ℂ) • A ^ n)) ≤
        (2 * opNorm (matComm H A)) * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := fun n _ => by
      rw [matComm_smul_right, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (catSqrt_nonneg n)]
      cases n with
      | zero => simp [catSqrt_zero]
      | succ m =>
        have h1 : opNorm (matComm H (A ^ (m + 1))) ≤
            ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m * opNorm (matComm H A) :=
          (opNorm_matComm_pow_le H A (m + 1)).trans (by
            simpa using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (opNorm_nonneg A) hAn m)
                (Nat.cast_nonneg (m + 1))) (opNorm_nonneg (matComm H A)))
        have hq : catSqrt (m + 1) * (1 / 4 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
          have h := catSqrt_mul_quarter_pow_le (m + 1)
          rw [pow_succ (1 / 4 : ℝ) m] at h; linarith
        calc catSqrt (m + 1) * opNorm (matComm H (A ^ (m + 1)))
            ≤ (catSqrt (m + 1) * (1 / 4 : ℝ) ^ m) * (((m + 1 : ℕ) : ℝ) * opNorm (matComm H A)) :=
              (mul_le_mul_of_nonneg_left h1 (catSqrt_nonneg _)).trans_eq (by ring)
          _ ≤ (2 * (1 / 2 : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) * opNorm (matComm H A)) :=
              mul_le_mul_of_nonneg_right hq (mul_nonneg (Nat.cast_nonneg _) (opNorm_nonneg _))
          _ = (2 * opNorm (matComm H A)) * (((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by ring
    have hsum_le : ∑ n ∈ Finset.range N, (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 := by
      cases N with
      | zero => simp
      | succ M =>
        rw [sum_nat_mul_half_pow M]
        have hnn : (0 : ℝ) ≤ ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ M :=
          mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M]) (pow_nonneg (by norm_num) M)
        linarith
    calc ∑ n ∈ Finset.range N, opNorm (matComm H (((catSqrt n : ℝ) : ℂ) • A ^ n))
        ≤ (2 * opNorm (matComm H A)) * ∑ n ∈ Finset.range N, (n : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 4 * opNorm (matComm H A) :=
          (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by norm_num) (opNorm_nonneg _))).trans_eq (by ring)

lemma kraus2_relEnt_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {τ H U B : Matrix n n ℂ} (hτ : IsDensity τ) (hH : H.IsHermitian) (β : ℝ)
    (hK_sum : Uᴴ * U + Bᴴ * B = 1) :
    let p0 : ℝ := (U * τ * Uᴴ).trace.re
    0 ≤ p0 ∧ p0 ≤ 1 ∧ (p0 = 0 → U * τ * Uᴴ = 0) ∧
    ∀ hp0 : 0 < p0,
      ∃ hτ0 : IsDensity (((p0⁻¹ : ℝ) : ℂ) • (U * τ * Uᴴ)),
        p0 * relEntGibbs hτ0.hermitian hH β ≤
          relEntGibbs hτ.hermitian hH β +
          β * qExpR τ (Uᴴ * matComm H U + Bᴴ * matComm H B) + 1 := by
  intro p0
  let K : Fin 2 → Matrix n n ℂ := fun i => if i = 0 then U else B
  have h10 : (1 : Fin 2) ≠ 0 := fun h => absurd (congr_arg Fin.val h) (by norm_num)
  have hK0 : K 0 = U := if_pos rfl
  have hK1 : K 1 = B := if_neg h10
  have hK : ∑ y : Fin 2, (K y)ᴴ * K y = 1 := by
    rw [Fin.sum_univ_two, hK0, hK1]; exact hK_sum
  have hkr := kraus_relEntGibbs_bound hτ hH β K hK
  dsimp only at hkr
  have hp_nn := hkr.1
  have hp_sum := hkr.2.1
  have hS_dens := hkr.2.2.1
  have hbound := hkr.2.2.2
  have hp0_eq : (K 0 * τ * (K 0)ᴴ).trace.re = p0 := by rw [hK0]
  have hp0_nn : 0 ≤ p0 := by rw [← hp0_eq]; exact hp_nn 0
  have hp0_le1 : p0 ≤ 1 := by
    rw [Fin.sum_univ_two, hp0_eq] at hp_sum; linarith [hp_nn 1]
  refine ⟨hp0_nn, hp0_le1, fun hp0_zero => ?_, fun hp0_pos => ?_⟩
  · have hpsd0 := hτ.psd.mul_mul_conjTranspose_same U
    have him0 : (U * τ * Uᴴ).trace.im = 0 := by
      rw [hpsd0.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by simp
    exact hpsd0.trace_eq_zero_iff.mp (Complex.ext hp0_zero him0)
  · have h0_mem : (0 : Fin 2) ∈ Finset.univ.filter (fun y : Fin 2 => 0 < (K y * τ * (K y)ᴴ).trace.re) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hp0_eq]; exact hp0_pos⟩
    have hτ0_dens : IsDensity (((p0⁻¹ : ℝ) : ℂ) • (U * τ * Uᴴ)) := by
      have h := hS_dens 0 h0_mem
      rw [hK0] at h; rw [Complex.ofReal_inv]; exact h
    refine ⟨hτ0_dens, ?_⟩
    have hE_eq : (∑ y : Fin 2, qExpR (K y * τ * (K y)ᴴ) H) - qExpR τ H =
        qExpR τ (Uᴴ * matComm H U + Bᴴ * matComm H B) := by
      have hterm : ∀ y : Fin 2, qExpR (K y * τ * (K y)ᴴ) H = qExpR τ ((K y)ᴴ * H * K y) := fun y => by
        unfold qExpR; refine congrArg Complex.re ?_
        calc (K y * τ * (K y)ᴴ * H).trace
            = ((τ * (K y)ᴴ * H) * K y).trace := by
                rw [show K y * τ * (K y)ᴴ * H = K y * (τ * (K y)ᴴ * H) by simp only [mul_assoc],
                  Matrix.trace_mul_comm]
          _ = (τ * ((K y)ᴴ * H * K y)).trace := by simp only [mul_assoc]
      rw [Fin.sum_univ_two, hterm 0, hterm 1, hK0, hK1, ← qExpR_add, ← qExpR_sub]
      refine congrArg (qExpR τ) ?_
      have hk' : (Uᴴ * U + Bᴴ * B) * H = H := by rw [hK_sum, Matrix.one_mul]
      unfold matComm; rw [Matrix.mul_sub, Matrix.mul_sub]
      have h2 : Uᴴ * (H * U) - Uᴴ * (U * H) + (Bᴴ * (H * B) - Bᴴ * (B * H)) =
          Uᴴ * H * U + Bᴴ * H * B - (Uᴴ * U + Bᴴ * B) * H := by
        rw [Matrix.add_mul]; simp only [mul_assoc]
        ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
      rw [h2, hk']
    have hSh : ∑ y ∈ Finset.univ.filter (fun y : Fin 2 => 0 < (K y * τ * (K y)ᴴ).trace.re),
        -((K y * τ * (K y)ᴴ).trace.re * Real.log (K y * τ * (K y)ᴴ).trace.re) ≤ 1 := by
      have hsub : ∑ y ∈ Finset.univ.filter (fun y : Fin 2 => 0 < (K y * τ * (K y)ᴴ).trace.re),
            -((K y * τ * (K y)ᴴ).trace.re * Real.log (K y * τ * (K y)ᴴ).trace.re) =
          ∑ y : Fin 2, -((K y * τ * (K y)ᴴ).trace.re * Real.log (K y * τ * (K y)ᴴ).trace.re) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hny => ?_
        have h0 : (K y * τ * (K y)ᴴ).trace.re = 0 :=
          le_antisymm (not_lt.mp fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hp_nn y)
        simp [h0]
      rw [hsub, Fin.sum_univ_two, hp0_eq,
        show (K 1 * τ * (K 1)ᴴ).trace.re = 1 - p0 by rw [Fin.sum_univ_two, hp0_eq] at hp_sum; linarith]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [binary_entropy_le_log_two hp0_nn hp0_le1]
    have hrel_eq : ∀ {A₁ A₂ : Matrix n n ℂ} (h1 : A₁.IsHermitian) (h2 : A₂.IsHermitian),
        A₁ = A₂ → relEntGibbs h1 hH β = relEntGibbs h2 hH β := by
      rintro A _ h1 h2 rfl; rfl
    have hsingle : p0 * relEntGibbs hτ0_dens.hermitian hH β ≤
        relEntGibbs hτ.hermitian hH β +
        β * ((∑ y : Fin 2, qExpR (K y * τ * (K y)ᴴ) H) - qExpR τ H) +
        ∑ y ∈ Finset.univ.filter (fun y : Fin 2 => 0 < (K y * τ * (K y)ᴴ).trace.re),
          -((K y * τ * (K y)ᴴ).trace.re * Real.log (K y * τ * (K y)ᴴ).trace.re) := by
      refine le_trans ?_ hbound
      refine le_trans ?_ (Finset.single_le_sum (a := (0 : Fin 2)) (fun y hy => ?_) h0_mem)
      · rw [dif_pos h0_mem]
        exact le_of_eq (congrArg₂ (· * ·) hp0_eq.symm (hrel_eq hτ0_dens.hermitian _ (by rw [hK0])))
      · rw [dif_pos hy]
        have hd : IsDensity (((((K y * τ * (K y)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (K y * τ * (K y)ᴴ)) := by
          have h := hS_dens y hy; rw [Complex.ofReal_inv]; exact h
        exact mul_nonneg (hp_nn y) (relEntGibbs_nonneg hd hH β)
    rw [hE_eq] at hsingle; linarith

lemma current_diag_elem_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {β C_D G : ℝ} (hβ : 1 ≤ β) (hCD : 0 ≤ C_D) (hG : 0 ≤ G)
    (hrel : relEntGibbs hτ.hermitian (H_R_herm l) β ≤ C_D * β * R l)
    (g : E l → ℝ) (hg : ∀ e, |g e| ≤ G) (a : Fin 3)
    (U : Mat l) (hU : opNorm U ≤ 1 / 2) (hHU : opNorm (matComm (H_R l) U) ≤ 1 / 2) :
    ‖qExp τ (Uᴴ * J_weighted l g a * U)‖ ≤ 4 * G * Real.sqrt (C_D + 10) / R l := by
  have hβpos : 0 < β := by linarith
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  set A : Mat l := Uᴴ * U
  have hA_herm : A.IsHermitian := by
    unfold Matrix.IsHermitian A; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hA_norm : opNorm A ≤ 1 / 4 :=
    (opNorm_mul_le _ _).trans (by rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg U])
  set B : Mat l := sqrtComp A
  have hB_herm : B.IsHermitian := sqrtComp_herm hA_herm hA_norm
  have hB_sq : B * B = 1 - A := sqrtComp_sq hA_norm
  have hB_norm : opNorm B ≤ 2 := sqrtComp_opNorm_le hA_norm
  have hHA_comm : opNorm (matComm (H_R l) A) ≤ opNorm (matComm (H_R l) U) := by
    dsimp only [A]; rw [matComm_mul_right]
    have h1 : opNorm (matComm (H_R l) Uᴴ * U) ≤ (1 / 2 : ℝ) * opNorm (matComm (H_R l) U) :=
      (opNorm_mul_le _ _).trans (by
        rw [opNorm_matComm_conjTranspose (H_R_herm l)]; nlinarith [opNorm_nonneg (matComm (H_R l) U)])
    have h2 : opNorm (Uᴴ * matComm (H_R l) U) ≤ (1 / 2 : ℝ) * opNorm (matComm (H_R l) U) :=
      (opNorm_mul_le _ _).trans (by
        rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg (matComm (H_R l) U)])
    linarith [opNorm_add_le (matComm (H_R l) Uᴴ * U) (Uᴴ * matComm (H_R l) U)]
  have hHB_comm : opNorm (matComm (H_R l) B) ≤ 4 * opNorm (matComm (H_R l) U) :=
    (sqrtComp_comm_opNorm_le (H_R l) hA_norm).trans (by linarith)
  have hK_sum : Uᴴ * U + Bᴴ * B = 1 := by
    rw [hB_herm.eq, hB_sq]; dsimp only [A]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  rcases kraus2_relEnt_bound hτ (H_R_herm l) β hK_sum with ⟨hp0_nn, hp0_le1, hzero_case, hpos_case⟩
  set p0 : ℝ := (U * τ * Uᴴ).trace.re
  by_cases hp0_zero : p0 = 0
  · have hmat0 : U * τ * Uᴴ = 0 := hzero_case hp0_zero
    have hq0 : qExp τ (Uᴴ * J_weighted l g a * U) = 0 := by
      unfold qExp
      calc (τ * (Uᴴ * J_weighted l g a * U)).trace
          = (U * τ * Uᴴ * J_weighted l g a).trace := by
              rw [show τ * (Uᴴ * J_weighted l g a * U) = (τ * Uᴴ * J_weighted l g a) * U by
                simp only [mul_assoc], Matrix.trace_mul_comm]; simp only [mul_assoc]
        _ = 0 := by rw [hmat0, Matrix.zero_mul, Matrix.trace_zero]
    rw [hq0, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (Real.sqrt_nonneg _)) hRpos.le
  · have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0_nn (Ne.symm hp0_zero)
    set τ0 : Mat l := ((p0⁻¹ : ℝ) : ℂ) • (U * τ * Uᴴ)
    have hτ0_ex : ∃ hτ0 : IsDensity τ0,
        p0 * relEntGibbs hτ0.hermitian (H_R_herm l) β ≤
          relEntGibbs hτ.hermitian (H_R_herm l) β +
          β * qExpR τ (Uᴴ * matComm (H_R l) U + Bᴴ * matComm (H_R l) B) + 1 :=
      hpos_case hp0_pos
    rcases hτ0_ex with ⟨hτ0_dens, hrel0_le⟩
    have hE_diff : qExpR τ (Uᴴ * matComm (H_R l) U + Bᴴ * matComm (H_R l) B) ≤
        9 * opNorm (matComm (H_R l) U) := by
      refine ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ?_
      have hn1 : opNorm (Uᴴ * matComm (H_R l) U) ≤ (1 / 2 : ℝ) * opNorm (matComm (H_R l) U) :=
        (opNorm_mul_le _ _).trans (by rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg (matComm (H_R l) U)])
      have hn2 : opNorm (Bᴴ * matComm (H_R l) B) ≤ 8 * opNorm (matComm (H_R l) U) :=
        (opNorm_mul_le _ _).trans (by
          rw [opNorm_conjTranspose]
          exact (mul_le_mul hB_norm hHB_comm (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      linarith [opNorm_add_le (Uᴴ * matComm (H_R l) U) (Bᴴ * matComm (H_R l) B),
        opNorm_nonneg (matComm (H_R l) U)]
    have hp0_rel_div : p0 * (relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β) ≤ (C_D + 10) * R l := by
      have hβE := mul_le_mul_of_nonneg_left hE_diff hβpos.le
      have hrel0 : p0 * relEntGibbs hτ0_dens.hermitian (H_R_herm l) β ≤
          C_D * β * R l + β * (9 * opNorm (matComm (H_R l) U)) + 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hrel0 hβpos.le
      have h1β : 1 / β ≤ 1 := by rw [div_le_one hβpos]; exact hβ
      have hl : p0 * relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β =
          p0 * (relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β) := by ring
      have hr : (C_D * β * R l + β * (9 * opNorm (matComm (H_R l) U)) + 1) / β =
          C_D * R l + 9 * opNorm (matComm (H_R l) U) + 1 / β := by field_simp [hβpos.ne']
      rw [hl, hr] at hdiv; linarith
    have hq_eq : qExp τ (Uᴴ * J_weighted l g a * U) = (p0 : ℂ) * (qExpR τ0 (J_weighted l g a) : ℂ) := by
      have h1 : qExp τ (Uᴴ * J_weighted l g a * U) = (p0 : ℂ) * qExp τ0 (J_weighted l g a) := by
        unfold qExp τ0
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_inv,
          ← mul_assoc (p0 : ℂ), mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp0_pos.ne'), one_mul]
        calc (τ * (Uᴴ * J_weighted l g a * U)).trace
            = ((τ * Uᴴ * J_weighted l g a) * U).trace := by simp only [mul_assoc]
          _ = (U * τ * Uᴴ * J_weighted l g a).trace := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
      rw [h1, qExp_eq_ofReal_qExpR hτ0_dens.hermitian (J_weighted_herm l g a)]
    have hJ0 : qExpR τ0 (J_weighted l g a) = (V l : ℝ)⁻¹ * ∑ e : E l, g e * qExpR τ0 (J_bond l e.1 (tip e) a) := by
      unfold J_weighted; rw [qExpR_smul, qExpR_sum]
      exact congrArg ((V l : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => qExpR_smul _ _ _)
    have hg_sq : ∑ e : E l, g e ^ 2 ≤ 3 * (V l : ℝ) * G ^ 2 := by
      calc ∑ e : E l, g e ^ 2 ≤ ∑ _e : E l, G ^ 2 := Finset.sum_le_sum fun e _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg e) 2
        _ = 3 * (V l : ℝ) * G ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul]; push_cast; ring
    have hJ_sq : ∑ e : E l, qExpR τ0 (J_bond l e.1 (tip e) a) ^ 2 ≤
        4 * (relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β) :=
      (Finset.sum_le_sum fun e _ => Finset.single_le_sum
        (f := fun c : Fin 3 => qExpR τ0 (J_bond l e.1 (tip e) c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
        (current_l2_bound l hτ0_dens hβpos)
    have hcs := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E l))
      (fun e => g e) (fun e => qExpR τ0 (J_bond l e.1 (tip e) a))).trans
      (mul_le_mul hg_sq hJ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hVpos.le) (sq_nonneg G)))
    have hsq_bd : ‖qExp τ (Uᴴ * J_weighted l g a * U)‖ ^ 2 ≤ (4 * G * Real.sqrt (C_D + 10) / R l) ^ 2 := by
      rw [hq_eq, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0_pos.le,
        Real.norm_eq_abs, mul_pow, sq_abs, hJ0, mul_pow]
      have hp0_sq : p0 ^ 2 ≤ p0 := by nlinarith [hp0_pos]
      have h1 : p0 ^ 2 * ((V l : ℝ)⁻¹ ^ 2 * (∑ e : E l, g e * qExpR τ0 (J_bond l e.1 (tip e) a)) ^ 2) ≤
          (12 * G ^ 2 / (V l : ℝ)) * (p0 * (relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β)) :=
        (mul_le_mul hp0_sq (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp0_pos.le).trans_eq (by field_simp [hVpos.ne']; ring)
      have h2 : (12 * G ^ 2 / (V l : ℝ)) * (p0 * (relEntGibbs hτ0_dens.hermitian (H_R_herm l) β / β)) ≤
          12 * G ^ 2 * (C_D + 10) / R l ^ 2 :=
        (mul_le_mul_of_nonneg_left hp0_rel_div (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg G)) hVpos.le)).trans_eq
          (by rw [V_eq_R_pow l]; field_simp [hRpos.ne'])
      have hrhs : (4 * G * Real.sqrt (C_D + 10) / R l) ^ 2 = 16 * G ^ 2 * (C_D + 10) / R l ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [hrhs]
      exact (h1.trans h2).trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg G]) (sq_nonneg _))
    have hrhs_nn : 0 ≤ 4 * G * Real.sqrt (C_D + 10) / R l :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (Real.sqrt_nonneg _)) hRpos.le
    nlinarith [norm_nonneg (qExp τ (Uᴴ * J_weighted l g a * U))]

theorem current_matrix_elem_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {β C_D C_U G : ℝ} (hβ : 1 ≤ β) (hCD : 0 ≤ C_D) (_hCU : 0 ≤ C_U) (hG : 0 ≤ G)
    (hrel : relEntGibbs hτ.hermitian (H_R_herm l) β ≤ C_D * β * R l)
    (g : E l → ℝ) (hg : ∀ e, |g e| ≤ G) (a : Fin 3)
    (U V_op : Mat l) (hU : opNorm U ≤ C_U) (hV : opNorm V_op ≤ C_U)
    (hHU : opNorm (matComm (H_R l) U) ≤ C_U) (hHV : opNorm (matComm (H_R l) V_op) ≤ C_U) :
    ‖qExp τ (Uᴴ * J_weighted l g a * V_op)‖ ≤
      64 * G * (max 1 C_U) ^ 2 * Real.sqrt (C_D + 10) / R l := by
  set M : ℝ := max 1 C_U
  have hM1 : 1 ≤ M := le_max_left 1 C_U
  have hMCU : C_U ≤ M := le_max_right 1 C_U
  have hMpos : 0 < M := by linarith
  set c : ℝ := (2 * M)⁻¹
  have hc_pos : 0 < c := by positivity
  set U' : Mat l := (c : ℂ) • U
  set V' : Mat l := (c : ℂ) • V_op
  have hsc_le : ∀ X : Mat l, opNorm X ≤ C_U → opNorm ((c : ℂ) • X) ≤ 1 / 2 := fun X hX => by
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    exact (mul_le_mul_of_nonneg_left (hX.trans hMCU) hc_pos.le).trans_eq (by dsimp only [c]; field_simp [hMpos.ne'])
  have hU' := hsc_le U hU
  have hV' := hsc_le V_op hV
  have hHU' : opNorm (matComm (H_R l) U') ≤ 1 / 2 := by rw [matComm_smul_right]; exact hsc_le _ hHU
  have hHV' : opNorm (matComm (H_R l) V') ≤ 1 / 2 := by rw [matComm_smul_right]; exact hsc_le _ hHV
  have hW_bd : ∀ z : ℂ, ‖z‖ = 1 →
      ‖qExp τ ((((1 / 2 : ℝ) : ℂ) • (U' + z • V'))ᴴ * J_weighted l g a *
        (((1 / 2 : ℝ) : ℂ) • (U' + z • V')))‖ ≤ 4 * G * Real.sqrt (C_D + 10) / R l := fun z hz => by
    refine current_diag_elem_bound l hτ hβ hCD hG hrel g hg a _ ?_ ?_
    · rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := opNorm_add_le U' (z • V'); rw [opNorm_smul z V', hz, one_mul] at h1; linarith
    · rw [matComm_smul_right ((1 / 2 : ℝ) : ℂ), matComm_add_right, matComm_smul_right z,
        opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := opNorm_add_le (matComm (H_R l) U') (z • matComm (H_R l) V')
      rw [opNorm_smul z (matComm (H_R l) V'), hz, one_mul] at h1; linarith
  set J := J_weighted l g a
  set W0 : Mat l := ((1 / 2 : ℝ) : ℂ) • (U' + (1 : ℂ) • V')
  set W1 : Mat l := ((1 / 2 : ℝ) : ℂ) • (U' + (-1 : ℂ) • V')
  set W2 : Mat l := ((1 / 2 : ℝ) : ℂ) • (U' + Complex.I • V')
  set W3 : Mat l := ((1 / 2 : ℝ) : ℂ) • (U' + (-Complex.I) • V')
  have hpol : U'ᴴ * J * V' = (W0ᴴ * J * W0 - W1ᴴ * J * W1) - Complex.I • (W2ᴴ * J * W2 - W3ᴴ * J * W3) := by
    have hexp : ∀ z : ℂ, (((1 / 2 : ℝ) : ℂ) • (U' + z • V'))ᴴ * J * (((1 / 2 : ℝ) : ℂ) • (U' + z • V')) =
        ((1 / 4 : ℝ) : ℂ) • (U'ᴴ * J * U' + z • (U'ᴴ * J * V') + (star z) • (V'ᴴ * J * U') +
          (star z * z) • (V'ᴴ * J * V')) := fun z => by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.star_def]; push_cast; ring
    dsimp only [W0, W1, W2, W3]
    rw [hexp 1, hexp (-1), hexp Complex.I, hexp (-Complex.I)]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      star_one, star_neg, Complex.star_def, Complex.conj_I]
    push_cast; linear_combination ((U'ᴴ * J * V') η ζ - (V'ᴴ * J * U') η ζ) / 2 * hI2
  have hU'V' : ‖qExp τ (U'ᴴ * J * V')‖ ≤ 16 * G * Real.sqrt (C_D + 10) / R l := by
    set Bbd : ℝ := 4 * G * Real.sqrt (C_D + 10) / R l
    rw [hpol, qExp_sub, qExp_sub, qExp_smul, qExp_sub]
    have ht1 := norm_sub_le (qExp τ (W0ᴴ * J * W0) - qExp τ (W1ᴴ * J * W1))
      (Complex.I * (qExp τ (W2ᴴ * J * W2) - qExp τ (W3ᴴ * J * W3)))
    rw [norm_mul, Complex.norm_I, one_mul] at ht1
    have h0 : ‖qExp τ (W0ᴴ * J * W0)‖ ≤ Bbd := hW_bd 1 (by simp)
    have h1 : ‖qExp τ (W1ᴴ * J * W1)‖ ≤ Bbd := hW_bd (-1) (by simp)
    have h2 : ‖qExp τ (W2ᴴ * J * W2)‖ ≤ Bbd := hW_bd Complex.I (by simp)
    have h3 : ‖qExp τ (W3ᴴ * J * W3)‖ ≤ Bbd := hW_bd (-Complex.I) (by simp)
    have h4B : ‖qExp τ (W0ᴴ * J * W0) - qExp τ (W1ᴴ * J * W1) -
        Complex.I * (qExp τ (W2ᴴ * J * W2) - qExp τ (W3ᴴ * J * W3))‖ ≤ 4 * Bbd := by
      linarith [ht1, norm_sub_le (qExp τ (W0ᴴ * J * W0)) (qExp τ (W1ᴴ * J * W1)),
        norm_sub_le (qExp τ (W2ᴴ * J * W2)) (qExp τ (W3ᴴ * J * W3)), h0, h1, h2, h3]
    exact h4B.trans_eq (by dsimp only [Bbd]; ring)
  have hscale : Uᴴ * J * V_op = (((4 * M ^ 2 : ℝ) : ℂ)) • (U'ᴴ * J * V') := by
    dsimp only [U', V']
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    have hc1 : ((4 * M ^ 2 : ℝ) : ℂ) * (c : ℂ) * (c : ℂ) = 1 := by
      dsimp only [c]; push_cast; have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
      field_simp [hMc]; ring
    rw [← mul_assoc, hc1, one_smul]
  rw [hscale, qExp_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg M))]
  exact (mul_le_mul_of_nonneg_left hU'V' (mul_nonneg (by norm_num) (sq_nonneg M))).trans_eq (by ring)

noncomputable def T_op (l : ℕ) (f : X l → ℝ) (a : Fin 3) : Mat l :=
  (((V l : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : X l, (f x : ℂ) • sigma l x a

lemma T_op_herm (l : ℕ) (f : X l → ℝ) (a : Fin 3) : (T_op l f a).IsHermitian := by
  unfold Matrix.IsHermitian T_op; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  refine congrArg₂ HSMul.hSMul (by simp) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Matrix.conjTranspose_smul, (sigma_herm l x a).eq]; simp

lemma T_op_opNorm_le (l : ℕ) (f : X l → ℝ) (a : Fin 3) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) : opNorm (T_op l f a) ≤ B := by
  unfold T_op
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le)]
  have hsum : opNorm (∑ x : X l, (f x : ℂ) • sigma l x a) ≤ ∑ _x : X l, B :=
    (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hf x) (sigma_opNorm_le l x a) (opNorm_nonneg _) hB).trans_eq (mul_one B))
  calc (V l : ℝ)⁻¹ * opNorm _ ≤ (V l : ℝ)⁻¹ * ∑ _x : X l, B :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le)
    _ = B := by rw [Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul]; field_simp [hVpos.ne']

lemma T_op_comm_T_op_opNorm_le (l : ℕ) (f g : X l → ℝ) (a c : Fin 3) {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg) :
    opNorm (matComm (T_op l f a) (T_op l g c)) ≤ 2 * Bf * Bg / (V l : ℝ) := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hcomm : matComm (T_op l f a) (T_op l g c) =
      ((((V l : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) •
        ∑ x : X l, ((f x * g x : ℝ) : ℂ) • matComm (sigma l x a) (sigma l x c) := by
    unfold T_op
    rw [matComm_smul_left, matComm_smul_right, smul_smul,
      show (((V l : ℝ)⁻¹ : ℝ) : ℂ) * (((V l : ℝ)⁻¹ : ℝ) : ℂ) = (((V l : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    refine congrArg _ ?_; rw [matComm_sum_left]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [matComm_sum_right, Finset.sum_eq_single x]
    · rw [matComm_smul_left, matComm_smul_right, smul_smul, Complex.ofReal_mul]
    · intro y _ hyx
      rw [matComm_smul_left, matComm_smul_right,
        show matComm (sigma l x a) (sigma l y c) = 0 from sub_eq_zero.mpr (sigma_comm_ne l hyx.symm a c),
        smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hcomm, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsum : opNorm (∑ x : X l, ((f x * g x : ℝ) : ℂ) • matComm (sigma l x a) (sigma l x c)) ≤
      ∑ _x : X l, 2 * Bf * Bg :=
    (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmc : opNorm (matComm (sigma l x a) (sigma l x c)) ≤ 2 := by
        unfold matComm
        have h1 : opNorm (sigma l x a * sigma l x c) ≤ 1 :=
          (opNorm_mul_le (sigma l x a) (sigma l x c)).trans
            (by nlinarith [sigma_opNorm_le l x a, sigma_opNorm_le l x c, opNorm_nonneg (sigma l x c)])
        have h2 : opNorm (sigma l x c * sigma l x a) ≤ 1 :=
          (opNorm_mul_le (sigma l x c) (sigma l x a)).trans
            (by nlinarith [sigma_opNorm_le l x a, sigma_opNorm_le l x c, opNorm_nonneg (sigma l x a)])
        linarith [opNorm_sub_le (sigma l x a * sigma l x c) (sigma l x c * sigma l x a)]
      exact (mul_le_mul (mul_le_mul (hf x) (hg x) (abs_nonneg _) hBf) hmc (opNorm_nonneg _)
        (mul_nonneg hBf hBg)).trans_eq (by ring))
  calc (V l : ℝ)⁻¹ ^ 2 * opNorm _ ≤ (V l : ℝ)⁻¹ ^ 2 * ∑ _x : X l, 2 * Bf * Bg :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 2 * Bf * Bg / (V l : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul]; field_simp [hVpos.ne']

lemma H_R_comm_T_op (l : ℕ) (f : X l → ℝ) (a : Fin 3) :
    matComm (H_R l) (T_op l f a) = (2 * Complex.I) • J_weighted l (fun e => f (tip e) - f e.1) a := by
  have hsig : ∀ x : X l, sigma l x a = (2 : ℂ) • spinOp l x a := fun x => by
    unfold spinOp; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  unfold T_op J_weighted
  rw [matComm_smul_right, matComm_sum_right, smul_comm (2 * Complex.I)]
  refine congrArg ((((V l : ℝ)⁻¹ : ℝ) : ℂ) • ·) ?_
  have hstep : ∀ x : X l, matComm (H_R l) ((f x : ℂ) • sigma l x a) =
      (2 * Complex.I) •
        ((∑ e ∈ Finset.univ.filter (fun e : E l => tip e = x), (f x : ℂ) • J_bond l e.1 (tip e) a) -
         (∑ e ∈ Finset.univ.filter (fun e : E l => e.1 = x), (f x : ℂ) • J_bond l e.1 (tip e) a)) := fun x => by
    rw [hsig x, smul_comm (f x : ℂ) (2 : ℂ), matComm_smul_right, matComm_smul_right,
      H_R_comm_spinOp, smul_sub, smul_sub]
    have hpull : ∀ s : Finset (E l),
        (2 : ℂ) • ((f x : ℂ) • (Complex.I • ∑ e ∈ s, J_bond l e.1 (tip e) a)) =
        (2 * Complex.I) • ∑ e ∈ s, (f x : ℂ) • J_bond l e.1 (tip e) a := fun s => by
      rw [smul_comm (f x : ℂ) Complex.I, smul_smul, Finset.smul_sum]
    rw [hpull, hpull, ← smul_sub]
  simp_rw [hstep]
  rw [← Finset.smul_sum]
  refine congrArg ((2 * Complex.I) • ·) ?_
  rw [Finset.sum_sub_distrib]
  have hreidx : ∀ (φ : E l → X l),
      ∑ x : X l, ∑ e ∈ Finset.univ.filter (fun e : E l => φ e = x), (f x : ℂ) • J_bond l e.1 (tip e) a =
      ∑ e : E l, (f (φ e) : ℂ) • J_bond l e.1 (tip e) a := fun φ => by
    have h1 : ∀ y : X l, ∑ e ∈ Finset.univ.filter (fun e : E l => φ e = y), (f y : ℂ) • J_bond l e.1 (tip e) a =
        ∑ e : E l, if φ e = y then (f (φ e) : ℂ) • J_bond l e.1 (tip e) a else 0 := fun y => by
      rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (φ e)]
    · rw [if_pos rfl]
    · intro y _ hne; rw [if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_univ (φ e)) h
  rw [hreidx tip, hreidx Prod.fst, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [Complex.ofReal_sub, sub_smul]

noncomputable def fCos (l : ℕ) (k : Fin 3) (x : X l) : ℝ :=
  2 * Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l)

noncomputable def fSin (l : ℕ) (k : Fin 3) (x : X l) : ℝ :=
  2 * Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l)

lemma abs_fCos_le (l : ℕ) (k : Fin 3) (x : X l) : |fCos l k x| ≤ 2 := by
  unfold fCos; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [Real.abs_cos_le_one (2 * Real.pi * ((x k).val : ℝ) / R l)]

lemma abs_fSin_le (l : ℕ) (k : Fin 3) (x : X l) : |fSin l k x| ≤ 2 := by
  unfold fSin; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [Real.abs_sin_le_one (2 * Real.pi * ((x k).val : ℝ) / R l)]

lemma tip_angle_cases (l : ℕ) (k : Fin 3) {e : E l} (hke : k = e.2) :
    let θ := 2 * Real.pi * ((e.1 k).val : ℝ) / R l
    let δ := 2 * Real.pi / R l
    (2 * Real.pi * (((tip e) k).val : ℝ) / R l = θ + δ) ∨
    (2 * Real.pi * (((tip e) k).val : ℝ) / R l = 0 ∧ θ + δ = 2 * Real.pi) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have hRpos : 0 < R l := R_pos l
  have htk : (tip e) k = e.1 k + 1 := by simp [tip, hke]
  have hz : (e.1 k).val < l + 3 := ZMod.val_lt (e.1 k)
  have hval : ((tip e) k).val = ((e.1 k).val + 1) % (l + 3) := by
    rw [htk, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3)]
  rw [hval]
  by_cases hlt : (e.1 k).val + 1 < l + 3
  · left; rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
  · right
    have heq : (e.1 k).val + 1 = l + 3 := by omega
    rw [heq, Nat.mod_self]; refine ⟨by simp, ?_⟩
    have hcast : ((e.1 k).val : ℝ) + 1 = R l := by unfold R; exact_mod_cast heq
    calc 2 * Real.pi * ((e.1 k).val : ℝ) / R l + 2 * Real.pi / R l
        = 2 * Real.pi * (((e.1 k).val : ℝ) + 1) / R l := by ring
      _ = 2 * Real.pi := by rw [hcast]; field_simp [hRpos.ne']

lemma abs_sin_half_step_le (l : ℕ) : |Real.sin (Real.pi / R l)| ≤ Real.pi / R l := by
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  have hnn : 0 ≤ Real.pi / R l := div_nonneg Real.pi_pos.le hRpos.le
  have hle : Real.pi / R l ≤ Real.pi := by rw [div_le_iff₀ hRpos]; nlinarith [Real.pi_pos]
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hle)]
  exact Real.sin_le hnn

lemma abs_fCos_diff_le (l : ℕ) (k : Fin 3) (e : E l) :
    |fCos l k (tip e) - fCos l k e.1| ≤ 4 * Real.pi / R l := by
  have hRpos : 0 < R l := R_pos l
  by_cases hke : k = e.2
  · set θ := 2 * Real.pi * ((e.1 k).val : ℝ) / R l
    set δ := 2 * Real.pi / R l
    have hcos : Real.cos (2 * Real.pi * (((tip e) k).val : ℝ) / R l) = Real.cos (θ + δ) := by
      rcases tip_angle_cases l k hke with h | ⟨h0, h2⟩
      · rw [h]
      · rw [h0, h2, Real.cos_zero, Real.cos_two_pi]
    unfold fCos; rw [hcos]
    have hdiff : 2 * Real.cos (θ + δ) - 2 * Real.cos θ =
        -4 * Real.sin (θ + Real.pi / R l) * Real.sin (Real.pi / R l) := by
      have h1 : Real.cos ((θ + δ / 2) + δ / 2) - Real.cos ((θ + δ / 2) - δ / 2) =
          -2 * Real.sin (θ + δ / 2) * Real.sin (δ / 2) := by rw [Real.cos_add, Real.cos_sub]; ring
      rw [show (θ + δ / 2) + δ / 2 = θ + δ by ring, show (θ + δ / 2) - δ / 2 = θ by ring,
        show δ / 2 = Real.pi / R l by dsimp only [δ]; ring] at h1; linarith
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
      (abs_sin_half_step_le l) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · unfold fCos; rw [show (tip e) k = e.1 k by simp [tip, hke], sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hRpos.le

lemma abs_fSin_diff_le (l : ℕ) (k : Fin 3) (e : E l) :
    |fSin l k (tip e) - fSin l k e.1| ≤ 4 * Real.pi / R l := by
  have hRpos : 0 < R l := R_pos l
  by_cases hke : k = e.2
  · set θ := 2 * Real.pi * ((e.1 k).val : ℝ) / R l
    set δ := 2 * Real.pi / R l
    have hsin : Real.sin (2 * Real.pi * (((tip e) k).val : ℝ) / R l) = Real.sin (θ + δ) := by
      rcases tip_angle_cases l k hke with h | ⟨h0, h2⟩
      · rw [h]
      · rw [h0, h2, Real.sin_zero, Real.sin_two_pi]
    unfold fSin; rw [hsin]
    have hdiff : 2 * Real.sin (θ + δ) - 2 * Real.sin θ =
        4 * Real.cos (θ + Real.pi / R l) * Real.sin (Real.pi / R l) := by
      have h1 : Real.sin ((θ + δ / 2) + δ / 2) - Real.sin ((θ + δ / 2) - δ / 2) =
          2 * Real.cos (θ + δ / 2) * Real.sin (δ / 2) := by rw [Real.sin_add, Real.sin_sub]; ring
      rw [show (θ + δ / 2) + δ / 2 = θ + δ by ring, show (θ + δ / 2) - δ / 2 = θ by ring,
        show δ / 2 = Real.pi / R l by dsimp only [δ]; ring] at h1; linarith
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num))
      (abs_sin_half_step_le l) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · unfold fSin; rw [show (tip e) k = e.1 k by simp [tip, hke], sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hRpos.le

noncomputable def C_op (l : ℕ) (k : Fin 3) (a : Fin 3) : Mat l := T_op l (fCos l k) a
noncomputable def S_op (l : ℕ) (k : Fin 3) (a : Fin 3) : Mat l := T_op l (fSin l k) a

noncomputable def B_op (l : ℕ) (b : ℝ) (k : Fin 3) (a : Fin 3) : Mat l :=
  (((2 * b)⁻¹ : ℝ) : ℂ) • ∑ c : Fin 3, ∑ d : Fin 3,
    (leviCivita a c d : ℂ) • (C_op l k c * S_op l k d + S_op l k d * C_op l k c)

noncomputable def A_helix (l : ℕ) (b : ℝ) (idx : Fin 9) (a : Fin 3) : Mat l :=
  match idx.val with
  | 0 => C_op l 0 a | 1 => C_op l 1 a | 2 => C_op l 2 a
  | 3 => S_op l 0 a | 4 => S_op l 1 a | 5 => S_op l 2 a
  | 6 => B_op l b 0 a | 7 => B_op l b 1 a | _ => B_op l b 2 a

lemma A_helix_cases {l : ℕ} {b : ℝ} {P : (Fin 3 → Mat l) → Prop}
    (hC : ∀ k, P (C_op l k)) (hS : ∀ k, P (S_op l k)) (hB : ∀ k, P (B_op l b k))
    (idx : Fin 9) : P (A_helix l b idx) := by
  fin_cases idx
  · exact hC 0
  · exact hC 1
  · exact hC 2
  · exact hS 0
  · exact hS 1
  · exact hS 2
  · exact hB 0
  · exact hB 1
  · exact hB 2

lemma sum_abs_leviCivita (a : Fin 3) : ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| = 2 := by
  fin_cases a <;> simp [Fin.sum_univ_three, leviCivita] <;> norm_num

lemma C_op_herm (l : ℕ) (k a : Fin 3) : (C_op l k a).IsHermitian := T_op_herm l (fCos l k) a
lemma S_op_herm (l : ℕ) (k a : Fin 3) : (S_op l k a).IsHermitian := T_op_herm l (fSin l k) a

lemma B_op_herm (l : ℕ) (b : ℝ) (k a : Fin 3) : (B_op l b k a).IsHermitian := by
  unfold Matrix.IsHermitian B_op
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  refine congrArg₂ HSMul.hSMul (by simp) (Finset.sum_congr rfl fun c _ => ?_)
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (C_op_herm l k c).eq, (S_op_herm l k d).eq]
  refine congrArg₂ HSMul.hSMul (by simp) (by ext η ζ; simp only [Matrix.add_apply]; ring)

lemma A_helix_herm (l : ℕ) (b : ℝ) (idx : Fin 9) (a : Fin 3) : (A_helix l b idx a).IsHermitian :=
  A_helix_cases (P := fun M => (M a).IsHermitian) (fun k => C_op_herm l k a)
    (fun k => S_op_herm l k a) (fun k => B_op_herm l b k a) idx

lemma C_op_opNorm_le (l : ℕ) (k a : Fin 3) : opNorm (C_op l k a) ≤ 2 :=
  T_op_opNorm_le l (fCos l k) a (by norm_num) (abs_fCos_le l k)

lemma S_op_opNorm_le (l : ℕ) (k a : Fin 3) : opNorm (S_op l k a) ≤ 2 :=
  T_op_opNorm_le l (fSin l k) a (by norm_num) (abs_fSin_le l k)

lemma B_op_opNorm_le (l : ℕ) {b : ℝ} (hb : 0 < b) (k a : Fin 3) : opNorm (B_op l b k a) ≤ 8 / b := by
  unfold B_op; rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : opNorm (∑ c : Fin 3, ∑ d : Fin 3,
        (leviCivita a c d : ℂ) • (C_op l k c * S_op l k d + S_op l k d * C_op l k c)) ≤ 16 := by
    refine (opNorm_sum_le _ _).trans ?_
    calc ∑ c : Fin 3, opNorm _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * 8 :=
          Finset.sum_le_sum fun c _ => (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
            rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 := (opNorm_mul_le (C_op l k c) (S_op l k d)).trans
              (mul_le_mul (C_op_opNorm_le l k c) (S_op_opNorm_le l k d) (opNorm_nonneg _) (by norm_num))
            have h2 := (opNorm_mul_le (S_op l k d) (C_op l k c)).trans
              (mul_le_mul (S_op_opNorm_le l k d) (C_op_opNorm_le l k c) (opNorm_nonneg _) (by norm_num))
            linarith [opNorm_add_le (C_op l k c * S_op l k d) (S_op l k d * C_op l k c)])
      _ = 16 := by
          rw [show ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * 8 =
            (∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d|) * 8 by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
            sum_abs_leviCivita]; norm_num
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hb.ne']; ring)

lemma A_helix_opNorm_le (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (idx : Fin 9) (a : Fin 3) :
    opNorm (A_helix l b idx a) ≤ 8 / b := by
  have h2le : (2 : ℝ) ≤ 8 / b := by rw [le_div_iff₀ hb0]; linarith
  exact A_helix_cases (P := fun M => opNorm (M a) ≤ 8 / b)
    (fun k => (C_op_opNorm_le l k a).trans h2le) (fun k => (S_op_opNorm_le l k a).trans h2le)
    (fun k => B_op_opNorm_le l hb0 k a) idx

lemma T_op_H_R_comm_opNorm_le (l : ℕ) (f : X l → ℝ) (a : Fin 3)
    (hdf : ∀ e, |f (tip e) - f e.1| ≤ 4 * Real.pi / R l) :
    opNorm (matComm (H_R l) (T_op l f a)) ≤ 48 / R l := by
  have hRpos : 0 < R l := R_pos l
  rw [H_R_comm_T_op, opNorm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hg : ∀ e, |f (tip e) - f e.1| ≤ 16 / R l := fun e =>
    (hdf e).trans (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hRpos.le)
  have hJ := J_weighted_opNorm_le l (fun e => f (tip e) - f e.1) a (div_nonneg (by norm_num) hRpos.le) hg
  have hring : 2 * ((3 / 2 : ℝ) * (16 / R l)) = 48 / R l := by ring
  linarith

lemma B_op_H_R_comm_opNorm_le (l : ℕ) {b : ℝ} (hb : 0 < b) (k a : Fin 3) :
    opNorm (matComm (H_R l) (B_op l b k a)) ≤ 384 / (b * R l) := by
  have hRpos : 0 < R l := R_pos l
  unfold B_op
  rw [matComm_smul_right, opNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), matComm_sum_right]
  have hsum : opNorm (∑ c : Fin 3, matComm (H_R l)
        (∑ d : Fin 3, (leviCivita a c d : ℂ) • (C_op l k c * S_op l k d + S_op l k d * C_op l k c))) ≤
      768 / R l := by
    refine (opNorm_sum_le _ _).trans ?_
    calc ∑ c : Fin 3, opNorm _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * (384 / R l) :=
          Finset.sum_le_sum fun c _ => by
            rw [matComm_sum_right]
            refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            rw [matComm_smul_right, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [matComm_add_right, matComm_mul_right, matComm_mul_right]
            have hC := T_op_H_R_comm_opNorm_le l (fCos l k) c (abs_fCos_diff_le l k)
            have hS := T_op_H_R_comm_opNorm_le l (fSin l k) d (abs_fSin_diff_le l k)
            have h48nn : 0 ≤ 48 / R l := div_nonneg (by norm_num) hRpos.le
            have h1 : opNorm (matComm (H_R l) (C_op l k c) * S_op l k d) ≤ 96 / R l :=
              (opNorm_mul_le _ _).trans
                ((mul_le_mul hC (S_op_opNorm_le l k d) (opNorm_nonneg _) h48nn).trans_eq (by ring))
            have h2 : opNorm (C_op l k c * matComm (H_R l) (S_op l k d)) ≤ 96 / R l :=
              (opNorm_mul_le _ _).trans
                ((mul_le_mul (C_op_opNorm_le l k c) hS (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
            have h3 : opNorm (matComm (H_R l) (S_op l k d) * C_op l k c) ≤ 96 / R l :=
              (opNorm_mul_le _ _).trans
                ((mul_le_mul hS (C_op_opNorm_le l k c) (opNorm_nonneg _) h48nn).trans_eq (by ring))
            have h4 : opNorm (S_op l k d * matComm (H_R l) (C_op l k c)) ≤ 96 / R l :=
              (opNorm_mul_le _ _).trans
                ((mul_le_mul (S_op_opNorm_le l k d) hC (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
            have h384 : 96 / R l + 96 / R l + 96 / R l + 96 / R l = 384 / R l := by ring
            linarith [opNorm_add_le (matComm (H_R l) (C_op l k c) * S_op l k d + C_op l k c * matComm (H_R l) (S_op l k d))
                (matComm (H_R l) (S_op l k d) * C_op l k c + S_op l k d * matComm (H_R l) (C_op l k c)),
              opNorm_add_le (matComm (H_R l) (C_op l k c) * S_op l k d) (C_op l k c * matComm (H_R l) (S_op l k d)),
              opNorm_add_le (matComm (H_R l) (S_op l k d) * C_op l k c) (S_op l k d * matComm (H_R l) (C_op l k c))]
      _ = 768 / R l := by
          rw [show ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * (384 / R l) =
            (∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d|) * (384 / R l) by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
            sum_abs_leviCivita]; ring
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by linarith))).trans_eq
    (by field_simp [hb.ne', hRpos.ne']; ring)

lemma A_helix_H_R_comm_opNorm_le (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (idx : Fin 9) (a : Fin 3) :
    opNorm (matComm (H_R l) (A_helix l b idx a)) ≤ 384 / (b * R l) := by
  have hRpos : 0 < R l := R_pos l
  have hle : 48 / R l ≤ 384 / (b * R l) := by rw [div_le_div_iff₀ hRpos (mul_pos hb0 hRpos)]; nlinarith
  exact A_helix_cases (P := fun M => opNorm (matComm (H_R l) (M a)) ≤ 384 / (b * R l))
    (fun k => (T_op_H_R_comm_opNorm_le l (fCos l k) a (abs_fCos_diff_le l k)).trans hle)
    (fun k => (T_op_H_R_comm_opNorm_le l (fSin l k) a (abs_fSin_diff_le l k)).trans hle)
    (fun k => B_op_H_R_comm_opNorm_le l hb0 k a) idx

lemma matComm_prod_prod_opNorm_le {l : ℕ} (X1 X2 Y1 Y2 : Mat l) {C_c : ℝ} (hCc : 0 ≤ C_c)
    (hX1 : opNorm X1 ≤ 2) (hX2 : opNorm X2 ≤ 2) (hY1 : opNorm Y1 ≤ 2) (hY2 : opNorm Y2 ≤ 2)
    (h11 : opNorm (matComm X1 Y1) ≤ C_c) (h12 : opNorm (matComm X1 Y2) ≤ C_c)
    (h21 : opNorm (matComm X2 Y1) ≤ C_c) (h22 : opNorm (matComm X2 Y2) ≤ C_c) :
    opNorm (matComm (X1 * X2) (Y1 * Y2)) ≤ 16 * C_c := by
  have hid : matComm (X1 * X2) (Y1 * Y2) =
      X1 * matComm X2 Y1 * Y2 + matComm X1 Y1 * X2 * Y2 +
      Y1 * X1 * matComm X2 Y2 + Y1 * matComm X1 Y2 * X2 := by
    unfold matComm; simp only [Matrix.sub_mul, Matrix.mul_sub, mul_assoc]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  rw [hid]
  have h1 : opNorm (X1 * matComm X2 Y1 * Y2) ≤ 4 * C_c :=
    (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hX1 h21 (opNorm_nonneg _) (by norm_num)) hY2
      (opNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : opNorm (matComm X1 Y1 * X2 * Y2) ≤ 4 * C_c :=
    (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul h11 hX2 (opNorm_nonneg _) hCc) hY2
      (opNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have h3 : opNorm (Y1 * X1 * matComm X2 Y2) ≤ 4 * C_c :=
    (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hY1 hX1 (opNorm_nonneg _) (by norm_num)) h22
      (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
  have h4 : opNorm (Y1 * matComm X1 Y2 * X2) ≤ 4 * C_c :=
    (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hY1 h12 (opNorm_nonneg _) (by norm_num)) hX2
      (opNorm_nonneg _) (by positivity)).trans_eq (by ring))
  linarith [opNorm_add_le (X1 * matComm X2 Y1 * Y2 + matComm X1 Y1 * X2 * Y2 + Y1 * X1 * matComm X2 Y2)
      (Y1 * matComm X1 Y2 * X2),
    opNorm_add_le (X1 * matComm X2 Y1 * Y2 + matComm X1 Y1 * X2 * Y2) (Y1 * X1 * matComm X2 Y2),
    opNorm_add_le (X1 * matComm X2 Y1 * Y2) (matComm X1 Y1 * X2 * Y2)]

lemma A_helix_comm_opNorm_le (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (idx : Fin 9) (a c : Fin 3) :
    opNorm (matComm (A_helix l b idx a) (A_helix l b idx c)) ≤ 512 / (b ^ 2 * (V l : ℝ)) := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have h8le : 8 / (V l : ℝ) ≤ 512 / (b ^ 2 * (V l : ℝ)) := by
    rw [div_le_div_iff₀ hVpos (mul_pos (sq_pos_of_pos hb0) hVpos)]; nlinarith [show b ^ 2 ≤ 1 by nlinarith]
  have hT2 : ∀ (f g : X l → ℝ) (p q : Fin 3), (∀ x, |f x| ≤ 2) → (∀ x, |g x| ≤ 2) →
      opNorm (matComm (T_op l f p) (T_op l g q)) ≤ 8 / (V l : ℝ) := fun f g p q hf hg =>
    (T_op_comm_T_op_opNorm_le l f g p q (by norm_num) (by norm_num) hf hg).trans_eq (by ring)
  refine A_helix_cases (P := fun M => opNorm (matComm (M a) (M c)) ≤ 512 / (b ^ 2 * (V l : ℝ)))
    (fun k => (hT2 _ _ a c (abs_fCos_le l k) (abs_fCos_le l k)).trans h8le)
    (fun k => (hT2 _ _ a c (abs_fSin_le l k) (abs_fSin_le l k)).trans h8le) (fun k => ?_) idx
  set C := C_op l k; set S := S_op l k
  have hCC : ∀ p q, opNorm (matComm (C p) (C q)) ≤ 8 / (V l : ℝ) := fun p q => hT2 _ _ p q (abs_fCos_le l k) (abs_fCos_le l k)
  have hSS : ∀ p q, opNorm (matComm (S p) (S q)) ≤ 8 / (V l : ℝ) := fun p q => hT2 _ _ p q (abs_fSin_le l k) (abs_fSin_le l k)
  have hCS : ∀ p q, opNorm (matComm (C p) (S q)) ≤ 8 / (V l : ℝ) := fun p q => hT2 _ _ p q (abs_fCos_le l k) (abs_fSin_le l k)
  have hSC : ∀ p q, opNorm (matComm (S p) (C q)) ≤ 8 / (V l : ℝ) := fun p q => hT2 _ _ p q (abs_fSin_le l k) (abs_fCos_le l k)
  have hpair : ∀ p q r s : Fin 3, opNorm (matComm (C p * S q + S q * C p) (C r * S s + S s * C r)) ≤ 512 / (V l : ℝ) := by
    intro p q r s; rw [matComm_add_left, matComm_add_right, matComm_add_right]
    have h8nn : 0 ≤ 8 / (V l : ℝ) := div_nonneg (by norm_num) hVpos.le
    have h1 : opNorm (matComm (C p * S q) (C r * S s)) ≤ 128 / (V l : ℝ) :=
      (matComm_prod_prod_opNorm_le (C p) (S q) (C r) (S s) h8nn
        (C_op_opNorm_le l k p) (S_op_opNorm_le l k q) (C_op_opNorm_le l k r) (S_op_opNorm_le l k s)
        (hCC p r) (hCS p s) (hSC q r) (hSS q s)).trans_eq (by ring)
    have h2 : opNorm (matComm (C p * S q) (S s * C r)) ≤ 128 / (V l : ℝ) :=
      (matComm_prod_prod_opNorm_le (C p) (S q) (S s) (C r) h8nn
        (C_op_opNorm_le l k p) (S_op_opNorm_le l k q) (S_op_opNorm_le l k s) (C_op_opNorm_le l k r)
        (hCS p s) (hCC p r) (hSS q s) (hSC q r)).trans_eq (by ring)
    have h3 : opNorm (matComm (S q * C p) (C r * S s)) ≤ 128 / (V l : ℝ) :=
      (matComm_prod_prod_opNorm_le (S q) (C p) (C r) (S s) h8nn
        (S_op_opNorm_le l k q) (C_op_opNorm_le l k p) (C_op_opNorm_le l k r) (S_op_opNorm_le l k s)
        (hSC q r) (hSS q s) (hCC p r) (hCS p s)).trans_eq (by ring)
    have h4 : opNorm (matComm (S q * C p) (S s * C r)) ≤ 128 / (V l : ℝ) :=
      (matComm_prod_prod_opNorm_le (S q) (C p) (S s) (C r) h8nn
        (S_op_opNorm_le l k q) (C_op_opNorm_le l k p) (S_op_opNorm_le l k s) (C_op_opNorm_le l k r)
        (hSS q s) (hSC q r) (hCS p s) (hCC p r)).trans_eq (by ring)
    have h512 : 128 / (V l : ℝ) + 128 / (V l : ℝ) + 128 / (V l : ℝ) + 128 / (V l : ℝ) = 512 / (V l : ℝ) := by ring
    linarith [opNorm_add_le (matComm (C p * S q) (C r * S s) + matComm (C p * S q) (S s * C r))
        (matComm (S q * C p) (C r * S s) + matComm (S q * C p) (S s * C r)),
      opNorm_add_le (matComm (C p * S q) (C r * S s)) (matComm (C p * S q) (S s * C r)),
      opNorm_add_le (matComm (S q * C p) (C r * S s)) (matComm (S q * C p) (S s * C r))]
  unfold B_op
  rw [matComm_smul_left, matComm_smul_right, smul_smul, opNorm_smul,
    show (((2 * b)⁻¹ : ℝ) : ℂ) * (((2 * b)⁻¹ : ℝ) : ℂ) = (((2 * b)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsum : opNorm (matComm
        (∑ p : Fin 3, ∑ q : Fin 3, (leviCivita a p q : ℂ) • (C p * S q + S q * C p))
        (∑ r : Fin 3, ∑ s : Fin 3, (leviCivita c r s : ℂ) • (C r * S s + S s * C r))) ≤ 2048 / (V l : ℝ) := by
    rw [matComm_sum_left]
    refine (opNorm_sum_le _ _).trans ?_
    calc ∑ p : Fin 3, opNorm _ ≤ ∑ p : Fin 3, ∑ q : Fin 3, |leviCivita a p q| * (1024 / (V l : ℝ)) :=
          Finset.sum_le_sum fun p _ => by
            rw [matComm_sum_left]
            refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
            rw [matComm_smul_left, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [matComm_sum_right]
            refine (opNorm_sum_le _ _).trans ?_
            calc ∑ r : Fin 3, opNorm _ ≤ ∑ r : Fin 3, ∑ s : Fin 3, |leviCivita c r s| * (512 / (V l : ℝ)) :=
                  Finset.sum_le_sum fun r _ => by
                    rw [matComm_sum_right]
                    refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                    rw [matComm_smul_right, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_left (hpair p q r s) (abs_nonneg _)
              _ = 1024 / (V l : ℝ) := by
                  rw [show ∑ r : Fin 3, ∑ s : Fin 3, |leviCivita c r s| * (512 / (V l : ℝ)) =
                    (∑ r : Fin 3, ∑ s : Fin 3, |leviCivita c r s|) * (512 / (V l : ℝ)) by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
                    sum_abs_leviCivita]; ring
      _ = 2048 / (V l : ℝ) := by
          rw [show ∑ p : Fin 3, ∑ q : Fin 3, |leviCivita a p q| * (1024 / (V l : ℝ)) =
            (∑ p : Fin 3, ∑ q : Fin 3, |leviCivita a p q|) * (1024 / (V l : ℝ)) by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
            sum_abs_leviCivita]; ring
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hb0.ne', hVpos.ne']; ring)

lemma P_sec_opNorm_le (l p : ℕ) : opNorm (P_sec l p) ≤ 1 := by
  unfold P_sec hermFunc
  refine hermFuncC_opNorm_le (L_sq_herm l) _ zero_le_one fun i => ?_
  dsimp only; split_ifs <;> simp

theorem A_helix_H_R_comm_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {β C_D b : ℝ} (hβ : 1 ≤ β) (hCD : 0 ≤ C_D) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hrel : relEntGibbs hτ.hermitian (H_R_herm l) β ≤ C_D * β * R l)
    (q : ℕ) (idx : Fin 9) (a : Fin 3) :
    ‖qExp τ (A_helix l b idx a * P_sec l q * matComm (H_R l) (A_helix l b idx a))‖ ≤
      1300000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2) := by
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  have hP_norm : opNorm (P_sec l q) ≤ 1 := P_sec_opNorm_le l q
  have hP_comm : matComm (H_R l) (P_sec l q) = 0 := sub_eq_zero.mpr (P_sec_comm_H_R l q).symm
  have hstep_T : ∀ {CU : ℝ} (hCU : 1 ≤ CU) (f : X l → ℝ) (c : Fin 3)
      (hdf : ∀ e, |f (tip e) - f e.1| ≤ 4 * Real.pi / R l) (U V_op : Mat l),
      opNorm U ≤ CU → opNorm V_op ≤ CU →
      opNorm (matComm (H_R l) U) ≤ CU → opNorm (matComm (H_R l) V_op) ≤ CU →
      ‖qExp τ (Uᴴ * matComm (H_R l) (T_op l f c) * V_op)‖ ≤
        128 * (16 / R l) * CU ^ 2 * Real.sqrt (C_D + 10) / R l := by
    intro CU hCU f c hdf U V_op hU hV hHU hHV
    have hg : ∀ e, |f (tip e) - f e.1| ≤ 16 / R l := fun e =>
      (hdf e).trans (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hRpos.le)
    rw [H_R_comm_T_op, Matrix.mul_smul, Matrix.smul_mul, qExp_smul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hmb := current_matrix_elem_bound l hτ hβ hCD (by linarith) (div_nonneg (by norm_num) hRpos.le) hrel
      _ hg c U V_op hU hV hHU hHV
    rw [max_eq_right hCU] at hmb
    exact (mul_le_mul_of_nonneg_left hmb (by norm_num)).trans_eq (by ring)
  have hT_case : ∀ (f : X l → ℝ) (hf : ∀ x, |f x| ≤ 2)
      (hdf : ∀ e, |f (tip e) - f e.1| ≤ 4 * Real.pi / R l),
      ‖qExp τ (T_op l f a * P_sec l q * matComm (H_R l) (T_op l f a))‖ ≤
        1300000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2) := by
    intro f hf hdf
    set U := P_sec l q * T_op l f a
    have hUh : Uᴴ = T_op l f a * P_sec l q := by
      dsimp only [U]; rw [Matrix.conjTranspose_mul, (T_op_herm l f a).eq, (P_sec_herm l q).eq]
    have hU : opNorm U ≤ 16 :=
      (opNorm_mul_le _ _).trans (by
        nlinarith [hP_norm, T_op_opNorm_le l f a (by norm_num) hf,
          opNorm_nonneg (P_sec l q), opNorm_nonneg (T_op l f a)])
    have hHU : opNorm (matComm (H_R l) U) ≤ 16 := by
      dsimp only [U]; rw [matComm_mul_right, hP_comm, Matrix.zero_mul, zero_add]
      have h1 := T_op_H_R_comm_opNorm_le l f a hdf
      have h48 : 48 / R l ≤ 16 := by rw [div_le_iff₀ hRpos]; linarith
      exact (opNorm_mul_le _ _).trans (by
        nlinarith [hP_norm, h1, h48, opNorm_nonneg (P_sec l q), opNorm_nonneg (matComm (H_R l) (T_op l f a))])
    have hbd := hstep_T (by norm_num : (1 : ℝ) ≤ 16) f a hdf U 1 hU
      ((opNorm_one_le (n := Cfg l)).trans (by norm_num)) hHU (by rw [matComm_one_right, opNorm_zero]; norm_num)
    rw [hUh, Matrix.mul_one] at hbd
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
    refine hbd.trans ?_
    rw [show 128 * (16 / R l) * (16 : ℝ) ^ 2 * Real.sqrt (C_D + 10) / R l =
      524288 * Real.sqrt (C_D + 10) / R l ^ 2 by field_simp [hRpos.ne']; ring]
    rw [div_le_div_iff₀ (sq_pos_of_pos hRpos) (mul_pos (pow_pos hb0 4) (sq_pos_of_pos hRpos))]
    have hcoef : 524288 * b ^ 4 ≤ 1300000000 := by linarith
    have hXnn : 0 ≤ Real.sqrt (C_D + 10) * R l ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    calc 524288 * Real.sqrt (C_D + 10) * (b ^ 4 * R l ^ 2)
        = (524288 * b ^ 4) * (Real.sqrt (C_D + 10) * R l ^ 2) := by ring
      _ ≤ 1300000000 * (Real.sqrt (C_D + 10) * R l ^ 2) := mul_le_mul_of_nonneg_right hcoef hXnn
      _ = 1300000000 * Real.sqrt (C_D + 10) * R l ^ 2 := by ring
  refine A_helix_cases (P := fun M => ‖qExp τ (M a * P_sec l q * matComm (H_R l) (M a))‖ ≤
      1300000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2))
    (fun k => hT_case (fCos l k) (abs_fCos_le l k) (abs_fCos_diff_le l k))
    (fun k => hT_case (fSin l k) (abs_fSin_le l k) (abs_fSin_diff_le l k)) (fun k => ?_) idx
  set A := B_op l b k a
  have hA_herm : A.IsHermitian := B_op_herm l b k a
  have hA_norm : opNorm A ≤ 8 / b := B_op_opNorm_le l hb0 k a
  have hHA_norm : opNorm (matComm (H_R l) A) ≤ 128 / b :=
    (B_op_H_R_comm_opNorm_le l hb0 k a).trans (by rw [div_le_div_iff₀ (mul_pos hb0 hRpos) hb0]; nlinarith)
  set CU : ℝ := 384 / b
  have hCU1 : 1 ≤ CU := by dsimp only [CU]; rw [le_div_iff₀ hb0]; linarith
  have hU0 : opNorm (P_sec l q * A) ≤ CU := by
    have h1 : opNorm (P_sec l q * A) ≤ 8 / b :=
      (opNorm_mul_le _ _).trans (by nlinarith [hP_norm, hA_norm, opNorm_nonneg (P_sec l q), opNorm_nonneg A])
    exact h1.trans (div_le_div_of_nonneg_right (by norm_num) hb0.le)
  have hHU0 : opNorm (matComm (H_R l) (P_sec l q * A)) ≤ CU := by
    rw [matComm_mul_right, hP_comm, Matrix.zero_mul, zero_add]
    have h1 : opNorm (P_sec l q * matComm (H_R l) A) ≤ 128 / b :=
      (opNorm_mul_le _ _).trans (by
        nlinarith [hP_norm, hHA_norm, opNorm_nonneg (P_sec l q), opNorm_nonneg (matComm (H_R l) A)])
    exact h1.trans (div_le_div_of_nonneg_right (by norm_num) hb0.le)
  have hTU : ∀ T : Mat l, opNorm T ≤ 2 → opNorm (matComm (H_R l) T) ≤ 16 →
      opNorm (T * P_sec l q * A) ≤ CU ∧ opNorm (matComm (H_R l) (T * P_sec l q * A)) ≤ CU := fun T hT hHT => by
    constructor
    · have h1 : opNorm (T * P_sec l q * A) ≤ 16 / b :=
        (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hT hP_norm (opNorm_nonneg _) (by norm_num))
          hA_norm (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      exact h1.trans (div_le_div_of_nonneg_right (by norm_num) hb0.le)
    · rw [matComm_mul_right, matComm_mul_right, hP_comm, Matrix.mul_zero, add_zero]
      have h1 : opNorm (matComm (H_R l) T * P_sec l q * A) ≤ 128 / b :=
        (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hHT hP_norm (opNorm_nonneg _) (by norm_num))
          hA_norm (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      have h2 : opNorm (T * P_sec l q * matComm (H_R l) A) ≤ 256 / b :=
        (opNorm_mul3_le _ _ _).trans ((mul_le_mul (mul_le_mul hT hP_norm (opNorm_nonneg _) (by norm_num))
          hHA_norm (opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      have ha := opNorm_add_le (matComm (H_R l) T * P_sec l q * A) (T * P_sec l q * matComm (H_R l) A)
      dsimp only [CU]; linarith [show 128 / b + 256 / b = 384 / b by ring]
  have h16CU : (16 : ℝ) ≤ CU := by dsimp only [CU]; rw [le_div_iff₀ hb0]; linarith
  have hHC : ∀ c : Fin 3, opNorm (matComm (H_R l) (C_op l k c)) ≤ 16 := fun c =>
    (T_op_H_R_comm_opNorm_le l (fCos l k) c (abs_fCos_diff_le l k)).trans (by rw [div_le_iff₀ hRpos]; linarith)
  have hHS : ∀ d : Fin 3, opNorm (matComm (H_R l) (S_op l k d)) ≤ 16 := fun d =>
    (T_op_H_R_comm_opNorm_le l (fSin l k) d (abs_fSin_diff_le l k)).trans (by rw [div_le_iff₀ hRpos]; linarith)
  have h1op : opNorm (1 : Mat l) ≤ CU ∧ opNorm (matComm (H_R l) (1 : Mat l)) ≤ CU :=
    ⟨by linarith [opNorm_one_le (n := Cfg l)], by rw [matComm_one_right, opNorm_zero]; linarith⟩
  set Bterm := 128 * (16 / R l) * CU ^ 2 * Real.sqrt (C_D + 10) / R l
  have hpair_bd : ∀ c d : Fin 3,
      ‖qExp τ (A * P_sec l q * matComm (H_R l) (C_op l k c * S_op l k d + S_op l k d * C_op l k c))‖ ≤ 4 * Bterm := by
    intro c d
    rw [matComm_add_right, matComm_mul_right, matComm_mul_right, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      qExp_add, qExp_add, qExp_add]
    have hU0h : (P_sec l q * A)ᴴ = A * P_sec l q := by rw [Matrix.conjTranspose_mul, hA_herm.eq, (P_sec_herm l q).eq]
    have hUCh : (C_op l k c * P_sec l q * A)ᴴ = A * P_sec l q * C_op l k c := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA_herm.eq, (P_sec_herm l q).eq, (C_op_herm l k c).eq]
      simp only [mul_assoc]
    have hUSh : (S_op l k d * P_sec l q * A)ᴴ = A * P_sec l q * S_op l k d := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA_herm.eq, (P_sec_herm l q).eq, (S_op_herm l k d).eq]
      simp only [mul_assoc]
    have ht1 : ‖qExp τ (A * P_sec l q * (matComm (H_R l) (C_op l k c) * S_op l k d))‖ ≤ Bterm := by
      rw [show A * P_sec l q * (matComm (H_R l) (C_op l k c) * S_op l k d) =
        (P_sec l q * A)ᴴ * matComm (H_R l) (T_op l (fCos l k) c) * S_op l k d by
          rw [hU0h]; unfold C_op; simp only [mul_assoc]]
      exact hstep_T hCU1 (fCos l k) c (abs_fCos_diff_le l k) _ _ hU0
        ((S_op_opNorm_le l k d).trans (by linarith)) hHU0 ((hHS d).trans h16CU)
    have ht2 : ‖qExp τ (A * P_sec l q * (C_op l k c * matComm (H_R l) (S_op l k d)))‖ ≤ Bterm := by
      rw [show A * P_sec l q * (C_op l k c * matComm (H_R l) (S_op l k d)) =
        (C_op l k c * P_sec l q * A)ᴴ * matComm (H_R l) (T_op l (fSin l k) d) * 1 by
          rw [hUCh, Matrix.mul_one]; unfold S_op; simp only [mul_assoc]]
      exact hstep_T hCU1 (fSin l k) d (abs_fSin_diff_le l k) _ 1
        (hTU _ (C_op_opNorm_le l k c) (hHC c)).1 h1op.1 (hTU _ (C_op_opNorm_le l k c) (hHC c)).2 h1op.2
    have ht3 : ‖qExp τ (A * P_sec l q * (matComm (H_R l) (S_op l k d) * C_op l k c))‖ ≤ Bterm := by
      rw [show A * P_sec l q * (matComm (H_R l) (S_op l k d) * C_op l k c) =
        (P_sec l q * A)ᴴ * matComm (H_R l) (T_op l (fSin l k) d) * C_op l k c by
          rw [hU0h]; unfold S_op; simp only [mul_assoc]]
      exact hstep_T hCU1 (fSin l k) d (abs_fSin_diff_le l k) _ _ hU0
        ((C_op_opNorm_le l k c).trans (by linarith)) hHU0 ((hHC c).trans h16CU)
    have ht4 : ‖qExp τ (A * P_sec l q * (S_op l k d * matComm (H_R l) (C_op l k c)))‖ ≤ Bterm := by
      rw [show A * P_sec l q * (S_op l k d * matComm (H_R l) (C_op l k c)) =
        (S_op l k d * P_sec l q * A)ᴴ * matComm (H_R l) (T_op l (fCos l k) c) * 1 by
          rw [hUSh, Matrix.mul_one]; unfold C_op; simp only [mul_assoc]]
      exact hstep_T hCU1 (fCos l k) c (abs_fCos_diff_le l k) _ 1
        (hTU _ (S_op_opNorm_le l k d) (hHS d)).1 h1op.1 (hTU _ (S_op_opNorm_le l k d) (hHS d)).2 h1op.2
    linarith [norm_add_le
        (qExp τ (A * P_sec l q * (matComm (H_R l) (C_op l k c) * S_op l k d)) +
          qExp τ (A * P_sec l q * (C_op l k c * matComm (H_R l) (S_op l k d))))
        (qExp τ (A * P_sec l q * (matComm (H_R l) (S_op l k d) * C_op l k c)) +
          qExp τ (A * P_sec l q * (S_op l k d * matComm (H_R l) (C_op l k c)))),
      norm_add_le (qExp τ (A * P_sec l q * (matComm (H_R l) (C_op l k c) * S_op l k d)))
        (qExp τ (A * P_sec l q * (C_op l k c * matComm (H_R l) (S_op l k d)))),
      norm_add_le (qExp τ (A * P_sec l q * (matComm (H_R l) (S_op l k d) * C_op l k c)))
        (qExp τ (A * P_sec l q * (S_op l k d * matComm (H_R l) (C_op l k c))))]
  have hq_exp : qExp τ (A * P_sec l q * matComm (H_R l) (B_op l b k a)) =
      (((2 * b)⁻¹ : ℝ) : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) *
        qExp τ (A * P_sec l q * matComm (H_R l) (C_op l k c * S_op l k d + S_op l k d * C_op l k c)) := by
    conv_lhs => unfold B_op
    rw [matComm_smul_right, matComm_sum_right, Matrix.mul_smul, Finset.mul_sum, qExp_smul, qExp_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    rw [matComm_sum_right, Finset.mul_sum, qExp_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [matComm_smul_right, Matrix.mul_smul, qExp_smul]
  change ‖qExp τ (A * P_sec l q * matComm (H_R l) (B_op l b k a))‖ ≤ _
  rw [hq_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  have hsum_bd : ‖∑ c : Fin 3, ∑ d : Fin 3, (leviCivita a c d : ℂ) *
        qExp τ (A * P_sec l q * matComm (H_R l) (C_op l k c * S_op l k d + S_op l k d * C_op l k c))‖ ≤
      8 * Bterm := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c : Fin 3, ‖_‖ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * (4 * Bterm) :=
          Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hpair_bd c d) (abs_nonneg _))
      _ = 8 * Bterm := by
          rw [show ∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d| * (4 * Bterm) =
            (∑ c : Fin 3, ∑ d : Fin 3, |leviCivita a c d|) * (4 * Bterm) by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
            sum_abs_leviCivita]; ring
  calc (2 * b)⁻¹ * ‖_‖ ≤ (2 * b)⁻¹ * (8 * Bterm) :=
        mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (by linarith))
    _ = 1207959552 * Real.sqrt (C_D + 10) / (b ^ 3 * R l ^ 2) := by
        dsimp only [Bterm, CU]; field_simp [hb0.ne', hRpos.ne']; ring
    _ ≤ 1300000000 * Real.sqrt (C_D + 10) / (b ^ 4 * R l ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos (pow_pos hb0 3) (sq_pos_of_pos hRpos))
          (mul_pos (pow_pos hb0 4) (sq_pos_of_pos hRpos))]
        have hb34 : b ^ 4 ≤ b ^ 3 := by
          have := mul_le_mul_of_nonneg_left hb1 (pow_nonneg hb0.le 3)
          linarith [show b ^ 4 = b ^ 3 * b by ring]
        have hcoef : 1207959552 * b ^ 4 ≤ 1300000000 * b ^ 3 := by linarith [pow_nonneg hb0.le 3]
        have hXnn : 0 ≤ Real.sqrt (C_D + 10) * R l ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
        calc 1207959552 * Real.sqrt (C_D + 10) * (b ^ 4 * R l ^ 2)
            = (1207959552 * b ^ 4) * (Real.sqrt (C_D + 10) * R l ^ 2) := by ring
          _ ≤ (1300000000 * b ^ 3) * (Real.sqrt (C_D + 10) * R l ^ 2) := mul_le_mul_of_nonneg_right hcoef hXnn
          _ = 1300000000 * Real.sqrt (C_D + 10) * (b ^ 3 * R l ^ 2) := by ring

end CurrentBounds

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
