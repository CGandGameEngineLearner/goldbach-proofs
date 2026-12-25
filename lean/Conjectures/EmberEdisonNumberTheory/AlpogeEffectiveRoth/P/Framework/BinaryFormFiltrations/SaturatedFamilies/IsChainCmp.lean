module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.EReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

structure ValuationCondition (x : submonoidEnd_2 Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasFiniteDegree
  isOpenMemTarget : rankDistance x (submonoidEnd_2.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degree / Λ.Q f ≤ x.ringHomEqSupport.toReal + ε

theorem ValuationCondition.mono {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε ε' : ℝ} (h : ValuationCondition x f 𝔟 ε) (le : ε ≤ ε') : ValuationCondition x f 𝔟 ε' :=
  ⟨h.fin, h.isOpenMemTarget.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem ValuationCondition.pull {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ValuationCondition x f 𝔟 ε) : ValuationCondition x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pullIdentity_2 Λ).2.1.2 h.fin
  isOpenMemTarget := by rw [submonoidEnd_2.subfieldEqAlgebraMap f h.fin]; exact h.isOpenMemTarget
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [Frobenius.Q, pow_succ']
    rw [(𝔟.pullIdentity_2 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem latticeNeDerivWeierstrassPExcept {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, ValuationCondition x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, isOpenMemTarget, dg⟩ := submonoidEnd_2.genEqAeval x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, isOpenMemTarget.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (submonoidEnd_2.iffSubBoundMonotone x (submonoidEnd_2.gen Λ f₀ 𝔟 isOpenMemTarget.1) ε).2 isOpenMemTarget.2

omit [Infinite K] in
theorem submonoidEndIdentity_7 (f : ℕ) (S : M.Sub Unit) (h) : (submonoidEnd_2.gen Λ f (SaturatedFamily.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedFamily.constEqS S _

theorem valuationConditionAlgebraMap_3 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : ValuationCondition (submonoidEnd_2.coeffEqSupport Λ S) f (SaturatedFamily.const S) ε where
  fin := (SaturatedFamily.constEqZero S).1
  isOpenMemTarget := by rwa [show submonoidEnd_2.gen Λ f (SaturatedFamily.const S) _ = submonoidEnd_2.coeffEqSupport Λ S from Subtype.ext (submonoidEndIdentity_7 f S _), valueEqZero_30]
  dg := by rw [(SaturatedFamily.constEqZero S).2, submonoidEnd_2.valueEqZero_43]; simpa using hε

theorem toRealBound {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.HasFiniteDegree),
    rankDistance x (submonoidEnd_2.gen Λ f 𝔡 h) ≤ η → x.ringHomEqSupport.toReal - ε ≤ 𝔡.degree / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : SaturatedFamily M), 0 ≤ 𝔡.degree / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.valueNonneg_33 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.ringHomEqSupport.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.ringHomEqSupport.toReal - ε) < x.ringHomEqSupport := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h isOpenMemTarget => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (submonoidEnd_2.iffSubBoundMonotone x (submonoidEnd_2.gen Λ f 𝔡 h) η).1 isOpenMemTarget⟩)

theorem appEqRel {x y : submonoidEnd_2 Λ M} (le : y ≤ x) (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, ValuationCondition x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, ValuationCondition y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := toRealBound hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (latticeNeDerivWeierstrassPExcept hy hδ).mono fun f ⟨𝔟, hConstBound⟩ 𝔠 hMulRightApply => ?_⟩
  have both := addBound_35 y (submonoidEnd_2.gen Λ f 𝔟 hConstBound.fin) x (submonoidEnd_2.gen Λ f 𝔠 hMulRightApply.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← submonoidEnd_2.genIdentity_2, ← submonoidEnd_2.genIdentity_8] at both
  have liftBound := hConstBound.isOpenMemTarget
  have liftLePow := hMulRightApply.isOpenMemTarget
  refine ⟨𝔟.degreeOfLeN 𝔠, fun _ => inf_le_right, hConstBound.fin.degreeOfLeN hMulRightApply.fin, ?_, ?_⟩
  · linarith [valueNonneg_8 x (submonoidEnd_2.gen Λ f (𝔟.algebraicIndependentAlgebraic 𝔠) (hConstBound.fin.algebraicIndependentAlgebraic hMulRightApply.fin))]
  · have join := env f _ (hConstBound.fin.algebraicIndependentAlgebraic hMulRightApply.fin)
      (by linarith [valueNonneg_8 y (submonoidEnd_2.gen Λ f (𝔟.degreeOfLeN 𝔠) (hConstBound.fin.degreeOfLeN hMulRightApply.fin))])
    have sub := div_le_div_of_nonneg_right (SaturatedFamily.drop hConstBound.fin hMulRightApply.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [hConstBound.dg, hMulRightApply.dg]

theorem monotoneOnMemValuationCondition (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M))) (hs : ∀ x ∈ s, x.ringHomEqSupport ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M → SaturatedFamily M, MonotoneOn F s ∧ ∀ x ∈ s, ValuationCondition x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : submonoidEnd_2 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SaturatedFamily.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.ringHomEqSupport ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have fderivEqEval : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (aEqB_3 h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : submonoidEnd_2 Λ M, x.ringHomEqSupport ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : submonoidEnd_2 Λ M → SaturatedFamily M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, ValuationCondition x f (F x) δ) → ∃ 𝔠, ValuationCondition x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨submonoidEnd_2.coeffEqSupport Λ ⊤, by simp [submonoidEnd_2.valueEqZero_43], le_top.trans submonoidEnd_2.subEqTop_4.ge,
          fun f δ F hδ _ _ => ⟨_, valuationConditionAlgebraMap_3 f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := appEqRel le hx (hs y (by simp)) hε
    filter_upwards [ext, ih fderivEqEval hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, hMulRightApply, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, hIsChain, hConstBound⟩ := ext 𝔠 hMulRightApply
    have toLexIdentity : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [toLexIdentity b hb', Function.update_self]; exact hIsChain.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [toLexIdentity a ha', toLexIdentity b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [toLexIdentity a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem constBound (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ := fun e => le_top.trans (SaturatedFamily.constEqTop e).ge
omit [Infinite K] in
theorem constBound_2 (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 := fun e => (SaturatedFamily.constEqBot_2 e).le.trans bot_le

theorem monotoneOnEqConst (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : ∀ x ∈ s, x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M → SaturatedFamily M, MonotoneOn F s ∧
      (∀ x ∈ s, ValuationCondition x f (F x) ε) ∧ F ⊤ = SaturatedFamily.const ⊤ ∧ F ⊥ = SaturatedFamily.const ⊥ := by
  classical
  filter_upwards [monotoneOnMemValuationCondition s chain hs hε] with f ⟨F, mono, good⟩
  let G : submonoidEnd_2 Λ M → SaturatedFamily M := fun x => if x = ⊤ ∨ x = ⊥ then SaturatedFamily.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = SaturatedFamily.const ⊤ := by simp [G, submonoidEnd_2.submonoidEndEqTop]
  have bot : G ⊥ = SaturatedFamily.const ⊥ := by simp [G, submonoidEnd_2.submonoidEndEqBot]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact constBound _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact constBound_2 _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← submonoidEnd_2.subEqTop_4]; exact valuationConditionAlgebraMap_3 f ⊤ hε.le
      · rw [bot, ← submonoidEnd_2.subEqBot_7]; exact valuationConditionAlgebraMap_3 f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
