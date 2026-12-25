module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.PutCardEquiv

@[expose] public section

open Finset
open scoped Nat BigOperators
namespace ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [DecidableEq B] {k m : ℕ}

instance : DecidablePred (AbelianVarietyMatrixPointsIntCast k : (K → A) → Prop) := fun _ => Fintype.decidableForallFintype

def uniformMordellCountSharpEqRoot (K A : Type*) [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] (k : ℕ) : Finset (K → A) :=
  {ω | AbelianVarietyMatrixPointsIntCast k ω}

theorem iffStirling {ω : K → A} : ω ∈ uniformMordellCountSharpEqRoot K A k ↔ AbelianVarietyMatrixPointsIntCast k ω := by simp [uniformMordellCountSharpEqRoot]

theorem logBound_38 (hm : m ≠ 0) : Real.log m ! ≤ m * Real.log m - m + (1 + Real.log m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h₁ : Stirling.stirlingSeq n.succ ≤ Real.exp 1 / √2 :=
    (Stirling.stirlingSeq'_antitone n.zero_le).trans_eq Stirling.stirlingSeq_one
  have h₂ := Real.log_le_log (Stirling.stirlingSeq'_pos n) h₁
  have hn : (0 : ℝ) < n.succ := Nat.cast_pos.2 n.succ_pos
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn.ne' (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_mul (by positivity) hn.ne',
    Real.log_exp] at h₂
  have h₃ := Real.log_natCast_nonneg n.succ
  linarith

theorem logBound_228 (hk : k ≠ 0) : k * Real.log k - k ≤ Real.log k ! := by
  have h₁ := Stirling.le_log_factorial_stirling hk
  have h₂ := Real.log_natCast_nonneg k
  have h₃ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith

theorem cardBound_178 (hk : Fintype.card K = m * Fintype.card A) :
    (Fintype.card K)! ≤ m ! ^ Fintype.card A * #(uniformMordellCountSharpEqRoot K A (Fintype.card K)) := by
  obtain ⟨ω, hω⟩ := existsCard hk
  have hstab : #{g : Equiv.Perm K | ω ∘ g = ω} = m ! ^ Fintype.card A := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card, ← card_univ, ← prod_const]
    refine prod_congr rfl fun a _ => ?_
    rw [Fintype.card_subtype, Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((hω a).trans hk)]
  rw [← Fintype.card_perm, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := fun g : Equiv.Perm K => ω ∘ g)
    (fun g _ => iffStirling.2 (hω.putGt g)) _ fun ω' hScIdentity_4 => ?_
  obtain ⟨σ, hσ⟩ := hω.atTopIdentity_2 (iffStirling.1 hScIdentity_4)
  rw [← hstab]
  refine (card_equiv (Equiv.mulRight σ⁻¹) fun g => ?_).le
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, funext_iff, Function.comp_apply, ← hσ]
  exact σ.forall_congr (by simp)

theorem cardLeLog_2 [Nonempty A] (hm : m ≠ 0) (hk : Fintype.card K = m * Fintype.card A) :
    Fintype.card K * Real.log (Fintype.card A) - Fintype.card A * (1 + Real.log m) ≤
      Real.log #(uniformMordellCountSharpEqRoot K A (Fintype.card K)) := by
  have hA : Fintype.card A ≠ 0 := Fintype.card_ne_zero
  obtain ⟨ω, hω⟩ := existsCard hk
  have hW : (0 : ℝ) < #(uniformMordellCountSharpEqRoot K A (Fintype.card K)) := Nat.cast_pos.2 (card_pos.2 ⟨ω, iffStirling.2 hω⟩)
  have h₁ := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 (cardBound_178 hk))
  rw [Nat.cast_mul, Real.log_mul (by positivity) hW.ne', Nat.cast_pow, Real.log_pow] at h₁
  have h₂ := logBound_228 (k := Fintype.card K) (hk ▸ mul_ne_zero hm hA)
  have h₃ := mul_le_mul_of_nonneg_left (logBound_38 hm) (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  have h₄ : (Fintype.card K : ℝ) = m * Fintype.card A := by exact_mod_cast hk
  have h₅ : Real.log (Fintype.card K) = Real.log m + Real.log (Fintype.card A) := by
    rw [h₄, Real.log_mul (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hA)]
  rw [h₅] at h₂
  rw [h₄] at h₂ ⊢
  linarith

omit [DecidableEq A] in
theorem prodIdentity_181 (c : A → B) (ω : K → A) :
    #{ω' : K → A | c ∘ ω' = c ∘ ω} = ∏ i, #{b | c b = c (ω i)} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω'
  simp [funext_iff]

theorem prodIdentity_60 (c : A → B) {ω ω' : K → A} (h : AbelianVarietyMatrixPointsIntCast k ω) (h' : AbelianVarietyMatrixPointsIntCast k ω') :
    #{η : K → A | c ∘ η = c ∘ ω'} = ∏ i, #{b | c b = c (ω i)} := by
  obtain ⟨σ, hσ⟩ := h.atTopIdentity_2 h'
  rw [prodIdentity_181, ← Equiv.prod_comp σ fun i => #{b | c b = c (ω i)}]
  simp only [hσ]

theorem cardBound_89 (c : A → B) {ω : K → A} (h : AbelianVarietyMatrixPointsIntCast k ω) :
    #(uniformMordellCountSharpEqRoot K A k) ≤ (∏ i, #{b | c b = c (ω i)}) * #((uniformMordellCountSharpEqRoot K A k).image (c ∘ ·)) := by
  refine card_le_mul_card_image _ _ fun z hz => ?_
  obtain ⟨ω', hScIdentity_4, rfl⟩ := mem_image.1 hz
  rw [← prodIdentity_60 c h (iffStirling.1 hScIdentity_4)]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem imageLeCard (c : A → B) {ω : K → A} (h : AbelianVarietyMatrixPointsIntCast k ω) :
    (∏ i, #{b | c b = c (ω i)}) * #((uniformMordellCountSharpEqRoot K A k).image (c ∘ ·)) ≤ Fintype.card A ^ Fintype.card K := by
  rw [← Fintype.card_fun, ← card_univ, card_eq_sum_card_image (fun η : K → A => c ∘ η) univ, mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset (image_subset_image (subset_univ _)))
  obtain ⟨ω', hScIdentity_4, rfl⟩ := mem_image.1 hz
  exact (prodIdentity_60 c h (iffStirling.1 hScIdentity_4)).ge

omit [DecidableEq K] in
theorem logIdentity_107 [Nonempty A] (c : A → B) {ω : K → A} (h : AbelianVarietyMatrixPointsIntCast k ω) :
    Real.log (∏ i, #{b | c b = c (ω i)} : ℕ) =
      k * (Real.log (Fintype.card A) - 𝔼 a, -Real.log (dens {b | c b = c a} : ℝ)) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpos (a : A) : (#{b | c b = c a} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simp⟩)
  have differentiableOnEqExp (a : A) : -Real.log (dens {b | c b = c a} : ℝ) =
      Real.log (Fintype.card A) - Real.log #{b | c b = c a} := by
    rw [nnratCast_dens, Real.log_div (hpos a) hA, neg_sub]
  rw [Nat.cast_prod, Real.log_prod fun i _ => hpos _, Fintype.expect_eq_sum_div_card, sum_congr rfl fun a _ => differentiableOnEqExp a,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_left_inj' hA,
    h.sumEqMatrix fun a => Real.log #{b | c b = c a}]
  field_simp
  ring

theorem logCard_11 [Nonempty A] (hm : m ≠ 0) (hk : Fintype.card K = m * Fintype.card A) (c : A → B) :
    |Real.log #((uniformMordellCountSharpEqRoot K A (Fintype.card K)).image (c ∘ ·)) -
      Fintype.card K * 𝔼 a, -Real.log (dens {b | c b = c a} : ℝ)| ≤ Fintype.card A * (1 + Real.log m) := by
  obtain ⟨ω, hω⟩ := existsCard hk
  have hW : (uniformMordellCountSharpEqRoot K A (Fintype.card K)).Nonempty := ⟨ω, iffStirling.2 hω⟩
  have hS : (0 : ℝ) < #((uniformMordellCountSharpEqRoot K A (Fintype.card K)).image (c ∘ ·)) := Nat.cast_pos.2 (card_pos.2 (hW.image _))
  have hF : (0 : ℝ) < (∏ i, #{b | c b = c (ω i)} : ℕ) :=
    Nat.cast_pos.2 (prod_pos fun i _ => card_pos.2 ⟨ω i, by simp⟩)
  have h₁ := Real.log_le_log (Nat.cast_pos.2 (card_pos.2 hW)) (Nat.cast_le (α := ℝ).2 (cardBound_89 c hω))
  have h₂ := Real.log_le_log (by rw [Nat.cast_mul]; positivity) (Nat.cast_le (α := ℝ).2 (imageLeCard c hω))
  rw [Nat.cast_mul, Real.log_mul hF.ne' hS.ne', logIdentity_107 c hω] at h₁ h₂
  rw [Nat.cast_pow, Real.log_pow] at h₂
  have h₃ := cardLeLog_2 hm hk
  have h₄ : 0 ≤ Fintype.card A * (1 + Real.log m) := by
    have := Real.log_natCast_nonneg m
    positivity
  rw [abs_le]
  constructor <;> linarith

end ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory
