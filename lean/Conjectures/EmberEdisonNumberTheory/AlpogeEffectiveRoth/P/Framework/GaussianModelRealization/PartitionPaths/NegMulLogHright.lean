module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace ContinuousDifferentiableCondition
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def degreeOfEqMinpoly (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (degreeOfEqMinpoly fun ω => Y ω = a)
def negMulLogInProof_2 (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section hGGIndepHspanHsize

private theorem valueNonneg_62 (p : Ω → Prop) : 0 ≤ degreeOfEqMinpoly p := by
  unfold degreeOfEqMinpoly; positivity

private theorem measureRealMonoSubmoduleLe {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : degreeOfEqMinpoly p ≤ degreeOfEqMinpoly q := by
  classical
  unfold degreeOfEqMinpoly
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem oneBound_153 (p : Ω → Prop) : degreeOfEqMinpoly p ≤ 1 := by
  unfold degreeOfEqMinpoly
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem cardStrictBound_12 (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem valuePos_22 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < degreeOfEqMinpoly p := by
  unfold degreeOfEqMinpoly
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (cardStrictBound_12 ω)
  simpa using h

private theorem valuePosLt (Y : Ω → α) (ω : Ω) : 0 < degreeOfEqMinpoly fun ω' => Y ω' = Y ω :=
  valuePos_22 (ω := ω) rfl

private theorem subIdentity_129 [Nonempty Ω] (p : Ω → Prop) : degreeOfEqMinpoly (fun ω => ¬ p ω) = 1 - degreeOfEqMinpoly p := by
  classical
  have hN := (cardStrictBound_12 (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold degreeOfEqMinpoly
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sumIdentity_27 (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a ∧ p ω) = degreeOfEqMinpoly p := by
  classical
  unfold degreeOfEqMinpoly
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sumLeOne_10 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) ≤ 1 := by
  have h := sumIdentity_27 Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ oneBound_153 _

private theorem cardEqSum_3 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, degreeOfEqMinpoly, div_mul_eq_mul_div]

private theorem cardEqAdd_10 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = degreeOfEqMinpoly p * x + degreeOfEqMinpoly (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, degreeOfEqMinpoly, degreeOfEqMinpoly,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem cardEqC [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (cardStrictBound_12 (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem cardBound_15 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem logIdentity_83 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [cardEqSum_3 Y (fun a => -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem valueEqZero_634 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [logIdentity_83]

private theorem valueEqZero_842 [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : negMulLogInProof_2 Y Z = 0 := by
  simp [negMulLogInProof_2, valueEqZero_634]

private theorem logIdentityCardBoundLe {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [logIdentity_83, logIdentity_83]
  exact cardBound_15 fun ω => neg_le_neg (Real.log_le_log (valuePosLt Z ω) (measureRealMonoSubmoduleLe fun ω' => h ω' ω))

private theorem logBound_192 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [valueEqZero_634]
  have hptImpl : ∀ ω, -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (degreeOfEqMinpoly fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (valuePosLt Y ω))
    rw [Real.log_div (hq ω).ne' (valuePosLt Y ω).ne'] at h
    linarith
  have infinitePlaceInProof_41 : (∑ ω, q (Y ω) / degreeOfEqMinpoly fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [cardEqSum_3 Y (fun a => q a / degreeOfEqMinpoly fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := cardBound_15 hptImpl
  rw [← logIdentity_83, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, cardEqC] at h
  linarith

private theorem logBound_407 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    negMulLogInProof_2 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZImpl : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := logBound_192 (fun ω => (Y ω, Z ω)) (fun x => degreeOfEqMinpoly (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (valuePosLt Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨hZImpl ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (valueNonneg_62 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sumLeOne_10 Z hZImpl)
      change ∑ a ∈ s b, degreeOfEqMinpoly (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (valueNonneg_62 _) (h1 b))
  have hsplit : ∀ ω, -Real.log (degreeOfEqMinpoly (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (degreeOfEqMinpoly fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (valuePosLt Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← logIdentity_83] at h
  rw [negMulLogInProof_2]
  linarith

private theorem binEntropyBound_8 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [valueEqZero_842, degreeOfEqMinpoly]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := valueNonneg_62 _
  have hSubMemPow : ε ≤ 1 := oneBound_153 _
  have hright : degreeOfEqMinpoly (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := subIdentity_129 _
  have h := logBound_407 Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (valuePos_22 (ω := ω) hω) hk
      · exact hright ▸ valuePos_22 (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 hSubMemPow])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hFilterIdentity_23 : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have hFilterEqBy_8 : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right hFilterIdentity_23 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right hFilterEqBy_8 (sub_nonneg.2 hSubMemPow)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [cardEqAdd_10, hright, ← hε] at h
  have differentiableOnEqExp : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem logBound_307 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simpa only [valueEqZero_634] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := logBound_192 Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [cardEqC, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end hGGIndepHspanHsize

theorem univImageLe (Y : Ω → α) (Z : Ω → β) : negMulLogInProof_2 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [logIdentity_83]
  exact logBound_407 Y Z (fun a _ => degreeOfEqMinpoly fun ω => Y ω = a) (valuePosLt Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => valueNonneg_62 _) fun _ => sumLeOne_10 Y hY
theorem binEntropyBound [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  binEntropyBound_8 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem valueNonneg_6 (p : Ω → Prop) : 0 ≤ degreeOfEqMinpoly p := valueNonneg_62 p
theorem oneBound_8 (p : Ω → Prop) : degreeOfEqMinpoly p ≤ 1 := oneBound_153 p
theorem valueNonneg_20 (Y : Ω → α) : 0 ≤ H Y := by
  rw [logIdentity_83]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (valueNonneg_6 _) (oneBound_8 _)))
    (Nat.cast_nonneg _)
theorem leAntisymmLe {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  logIdentityCardBoundLe h
theorem leAntisymmUnfoldEq {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (leAntisymmLe fun ω ω' => (h ω ω').1) (leAntisymmLe fun ω ω' => (h ω ω').2)
theorem unfoldCardCongrEq {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, degreeOfEqMinpoly (fun ω' => p (e ω')) = degreeOfEqMinpoly p := fun p => by
    unfold degreeOfEqMinpoly
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [logIdentity_83, logIdentity_83, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem logBound_3 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  logBound_307 Y fun _ => Finset.mem_univ _
theorem logIdentity_25 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = Y ω)) / Fintype.card Ω := logIdentity_83 Y
theorem logIdentity_4 [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, degreeOfEqMinpoly (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [logIdentity_83]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact cardEqC _
theorem addBound_24 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := univImageLe Y Z
  rw [negMulLogInProof_2] at this; linarith
theorem addIdentity_173 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, degreeOfEqMinpoly (fun ω => Y ω = a ∧ Z ω = b) =
    degreeOfEqMinpoly (fun ω => Y ω = a) * degreeOfEqMinpoly fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [logIdentity_83, logIdentity_83 Y, logIdentity_83 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (valuePosLt Y ω).ne' (valuePosLt Z ω).ne', neg_add]
theorem binEntropyBound_4 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := binEntropyBound_8 Y Z f s hs
end ContinuousDifferentiableCondition

end ArithmeticProofFramework
