module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.DataAt

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

structure BoxStartData (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem BoxStartData.valueNonneg_3 (h : BoxStartData k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem vleftEqRange_3 (h : BoxStartData k q ϖ) : Vleft (hat k ϖ) - Vleft k = ϖ / 2 - rangeInProof_18 k := by
  have h1 := vleftEqRange_2 k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← rangeEqVleft]
  ring

private def surjectiveIffValuation (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  inlInr_23 ξ L p.1 + hat k ϖ p.2

private def tendstoGtElimDistinct (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem vIdentity_36 (v : Bool ⊕ E) : (tendstoGtElimDistinct q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem addIdentity_465 (h : BoxStartData k q ϖ) (v : Bool ⊕ E) :
    surjectiveIffValuation ξ L k ϖ (tendstoGtElimDistinct q v) = inlInr_23 ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [surjectiveIffValuation, tendstoGtElimDistinct, hat, inlInr_23, h.right]
  · exact add_zero _

private theorem inlIdentity_63 : surjectiveIffValuation ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem evalIdentityLePolynomial (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) :
    polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) + (ϖ / 2 - rangeInProof_18 k) * logInProof_26 T (.inl false) := by
  let := mulActionElimCondition h
  have := elimCondition_6 h.ne
  have : Nonempty A := ⟨q⟩
  have chain := dataAtBound (Γ := Γ) G (evalIdentity_2 T) (inlInr_23 ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (letIInProof_14 h)
    (fun v _ => letIInProof_16 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ ⊤) ≤
        polynomialElimPos G (evalIdentity_2 T) (fun p : (Bool ⊕ E) × A => inlInr_23 ξ L p.1 + k p.2) fun p => setoidInProof T p.1 := by
      refine polynomialBoundImpLe G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [dataAt])]
    rw [polynomialEqEvalIdentity_2, ← vleftEqRange_3 hk, logEqSubmoduleCard]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) hvImpl ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hvImpl)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, setoidBound_5 h e', absurd ((h.range e).1.trans hle) (by norm_num), setoidBound_4 h hle]

private theorem integralIdentityBound_5 (hξ : ∀ e, 0 ≤ ξ e) (hk : BoxStartData k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) -
      integralIdentity (surjectiveIffValuation ξ L k ϖ) (univ.image (tendstoGtElimDistinct q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := vleftIdentity_5 (inlInr_23 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [inlInr_23, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.valueNonneg_3])
  have h1 : integralIdentity (surjectiveIffValuation ξ L k ϖ) (univ.image (tendstoGtElimDistinct q)) ≤ Vleft (inlInr_23 ξ (L + k q 1)) := integralIdentityLeVleft fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (addIdentity_465 hk v).symm⟩
  have h2 : Vleft (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (inlInr_23 ξ (L + k q 1))) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) := vleftLeIntegralIdentity fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, inlIdentity_63⟩, ⟨tendstoGtElimDistinct q v, by simp, addIdentity_465 hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [vleftEqPow_2 hH, abs_neg, abs_of_nonneg hk.valueNonneg_3] at edge
  linarith

private theorem rangeLeIntegralIdentity (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))) -
        integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) := by
  have : Nonempty A := ⟨q⟩
  have logDiscr_22 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → EuclideanPlane := Function.update (inlInr_23 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.valueNonneg_3
  have hAevalIffEval : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := vleftBound_4 base (fun a => k a + -k q) (δ := Vleft k) (hL.trans_le logDiscr_22) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, inlInr_23, hϖ, hY, hξ, hAevalIffEval, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, vleftEqRange]
      exact distBound_47 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) ≤
      Vleft fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := integralIdentityLeVleft fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, inlIdentity_63]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [addIdentity_465 hk]
      by_cases hvImpl : v = .inl true
      exacts [⟨none, by rw [hvImpl]; rfl⟩, ⟨some v, Function.update_of_ne hvImpl ..⟩]
  have h2 : Vleft (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))) := vleftLeIntegralIdentity fun i => by
    rcases i with v | a
    · by_cases hvImpl : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [inlIdentity_63, hvImpl]; simp [base]⟩
      · exact ⟨tendstoGtElimDistinct q v, by simp, (addIdentity_465 hk v).trans (Function.update_of_ne hvImpl ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [surjectiveIffValuation, hat, inlInr_23, hk.right]
      ring
  have hV := vleftNonneg k
  have hH := hL.trans_le logDiscr_22
  have e1 : Vleft k * (Y / (L + k q 1)) ^ 2 ≤ Vleft k * (Y / L) ^ 2 := by gcongr
  have e2 : Vleft k * (ϖ / (L + k q 1)) ≤ Vleft k * (ϖ / L) := by gcongr
  rw [rangeIdentity_64, PiLp.neg_apply] at top
  linarith

private theorem polynomialLeEvalIdentity (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ (L + k q 1))) + ϖ / 2 * logInProof_26 T (.inl false) +
        (rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L)) * logInProof_26 T (.inl true) ≤
      polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) := by
  let := mulActionElimCondition h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (tendstoGtElimDistinct q)
  have hS : ∀ v, tendstoGtElimDistinct q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (ElimCondition T) := fun p => if p ∈ S then setoidInProof T p.1 else ⊤
  have hκ : ∀ v, κ (tendstoGtElimDistinct q v) = setoidInProof T v := fun v => (ite_eq_left (hS v)).trans (by rw [vIdentity_36])
  have hinv : ∀ p, TellCondition Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [letIInProof_14 h _, setoidInProof_11]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => xIdentity_59 fun v => hκ v ▸ hx (tendstoGtElimDistinct q v)
  have start : polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ (L + k q 1)) (setoidInProof T) ≤ polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) κ :=
    polynomialBoundImpLe G _ fun v => .inr ⟨tendstoGtElimDistinct q v, addIdentity_465 hk v, (hκ v).le⟩
  have corner := integralIdentityLeSetoid G (surjectiveIffValuation ξ L k ϖ) (letIInProof_4 h) (evalIdentityNeZero h.ne) hinv hsep
    (letIInProof_14 h (.inl false)) (letIInProof_16 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := setoidInProof_8 κ {(.inl false, .inr 0)} (setoidInProof T (.inl false))
  have top := integralIdentityLeSetoid G (surjectiveIffValuation ξ L k ϖ) (κ := κ') (letIInProof_4 h) (evalIdentityNeZero h.ne)
    (TellCondition.setoidInProof_8 hinv (letIInProof_14 h _) _) (fun x x' hx => hsep x x' fun p => setoidBound_3 κ _ _ p (hx p))
    (letIInProof_14 h (.inl true)) (letIInProof_16 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (setoidIdentity_3 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((setoidBound_3 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := inrLe G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (κ := dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false)))
    (κ' := setoidInProof_8 κ' (univ.image fun a => (.inl true, .inl a)) (setoidInProof T (.inl true))) fun p => by
      refine sLeSetoid (sLeSetoid ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [dataAt, tendstoGtElimDistinct, setoidBound_5 h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, dataAt]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← logEqSubmoduleCard] at corner top
  rw [polynomialEqEvalIdentity]
  linarith [mul_le_mul_of_nonneg_right (integralIdentityBound_5 (fun e => (h.range e).1) hk hL.le) (logNonneg_9 T (.inl false)),
    mul_le_mul_of_nonneg_right (rangeLeIntegralIdentity h.range h.valueNonneg_42 hk hL) (logNonneg_9 T (.inl true))]

theorem polynomialBound_8 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ (L + k q 1))) + rangeInProof_18 k * logInProof_26 T (.inl false) +
        (rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L)) * logInProof_26 T (.inl true) ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) := by
  linarith [evalIdentityLePolynomial (L := L) h G hk, polynomialLeEvalIdentity h G hk hL]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
