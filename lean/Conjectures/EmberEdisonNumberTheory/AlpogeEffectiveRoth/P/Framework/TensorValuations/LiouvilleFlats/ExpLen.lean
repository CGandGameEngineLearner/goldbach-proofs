module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.SubNonemptyOfCardLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.Count

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open ProjectiveVarietiesCondition_2 AccSumPowTheory

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def expLen (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  sumMemSubmodule (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => equalityTensor {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem expInProof_144 (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem xLeLog_3 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem expBound_83 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem logBound_106 {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (expBound_83 hx)

private theorem expLenEqOne [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    expLen E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (sumIdentitySumApplyGt (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [equalityTensor])

theorem integralExpLen : Integral (expLen E len ρ) := Integral.sumMemSubmodule fun _ => integralInProof_2 _

theorem expLenNeZero (hE : E.Nonempty) : expLen E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := expInProof_144 (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (expLenEqOne ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem expLenLeOne (z) : |(expLen E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : expLen E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := existsSumIdentitySumApply hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [expLen, sumIdentitySumApplyGt, equalityTensor]
  split_ifs <;> simp

theorem logBound_165 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have hEImpl : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (expBound_83 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := expInProof_144 (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul hEImpl.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem TensorValuation.genEqAlgebraMap (F : TensorValuation Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (labelledTensor (expLen E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.valueNonneg_3 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.valueNonneg_14 _ _) (hlen e he).le,
    fun e' heImpl => (div_le_iff₀ (hlen e' heImpl)).1 (hmax e' heImpl), fun ρ _ => le_trans ?_ (F.isEmptyOrNonemptyFinrankBoundLe _ id ⟨e, he⟩)⟩
  rw [F.logCard_4, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (xLeLog_3 _) (F.valueNonneg_14 _ _)

theorem TensorValuation.polynomialExpLen (F : TensorValuation Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (labelledTensor (expLen E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.logBound_24 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.logCard_4, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (logBound_106 (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem logIdentityExpLen {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    MaxCondition (logIdentity en A) (tensorPower m (expLen E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := expInProof_144 (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ subInProof_124 en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have hcode := logIdentityIntegral A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => cardLeExp_4 A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sumBound_59 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, hNeInProof, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left hNeInProof).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have htermImpl : ∀ e : E, MaxCondition (equalityTensor {e.1.1, e.1.2}) (expLen E len ρ) :=
    MaxCondition.subInProof_44 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => equalityTensor {e.1.1, e.1.2}
  refine (hcode.trans (MaxCondition.integralInProof fun i => htermImpl i.1)).trans (integralInProof_11 _ (expLenEqOne ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem expBound_48 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : TensorValuation Λ), F.val (labelledTensor (B i) id) ≤ a i * F.val (labelledTensor T₁ id) + c i * F.val (labelledTensor T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        integralInProof (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          MaxConditionCondition (Real.exp (r * (j + α + β))) (R t) (tensorKroneckerProduct (tensorPower α T₁) (tensorPower β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have existsCongr : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, tensorKroneckerProduct (tensorPower (a i) T₁) (tensorPower (c i) T₂) ≠ 0 := fun i => valueNeZero_9 (valueNeZero_8 h₁.2 _) (valueNeZero_8 h₂.2 _)
  have hpowImpl : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, ProtectedCondition_2 (K * Real.exp (η / 2 * n)) (H ^ n) (tensorPower n (B i))
      (tensorPower n (tensorKroneckerProduct (tensorPower (a i) T₁) (tensorPower (c i) T₂))) := fun i => by
    have hSpanGtWithLp := IsRationalTensorRestriction.expBound_12 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (valueNeZero_8 h₁.2 _) (valueNeZero_8 h₂.2 _), F.pow, F.pow]
      exact h i F) existsCongr
    obtain ⟨m, hm, J, hJImpl, hres⟩ := ((eventually_gt_atTop 0).and hSpanGtWithLp).exists
    exact ProtectedCondition_2.valuationEqPow (h0 i) existsCongr.le hm hJImpl hres
  choose K H hK hH hpowImpl using hpowImpl
  have hH0 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have hHImpl : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => hH0 i
  have hl₁ := valueNonneg_35 T₁
  have hl₂ := valueNonneg_35 T₂
  refine ⟨∑ i, H i + expLeY T₁ + expLeY T₂, ?_⟩
  have expInProof_151 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop existsCongr)
  filter_upwards [expInProof_151.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (ProtectedCondition_2.expIntegral h₁ h₂ (H := ∑ i, H i) (fun i n => (hpowImpl i n).mono le_rfl
    (pow_le_pow_left₀ (hH0 i) (single_le_sum (fun i _ => hH0 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (powLeExp_2 hHImpl j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have filterInProof_54 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg hHImpl hα0, mul_nonneg hHImpl filterInProof_54, mul_nonneg hl₁ hj0, mul_nonneg hl₁ filterInProof_54, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end ArithmeticProofFramework
