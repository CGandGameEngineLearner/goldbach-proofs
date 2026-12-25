module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.Deduction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.DPort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ finsuppAntidiagIffDegree km σ₁ valInProof_36 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev existsSubalgebraSingle (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (D₀ finsuppAntidiagIffDegree z : ℕ) [Fact (2 ≤ z)] (P : FrameFrameNormData) (p : AddMonoidAlgebraData) (km σ₁ valInProof_36 : ℕ) {submoduleInProof_23 : Type}
    [Fintype submoduleInProof_23] (f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3) : SubmoduleFinAttributeCandData :=
  ⟨relativeInequalityAtMono h D₀ finsuppAntidiagIffDegree, submoduleInProof_23, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, valInProof_36, f⟩

def argInProof_2.optionEquivLeftEqAeval_3 {A : Type} (ε : zMod T' × zMod l ≃+ zMod T) (arg : C → A → zMod T × (Pl ⊕ U)) (φ : C → (A → F) → submoduleInProof_3)
    (t₀ : A) : argInProof_2 C A Pl U → Bool → (Option A → submoduleInProof_6 l) → submoduleInProof_3
  | .inl c, false => fun a => adjoinEqTop (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma argInProof_2.argEqInl {A : Type} [Fintype A] (ε : zMod T' × zMod l ≃+ zMod T) (arg : C → A → zMod T × (Pl ⊕ U))
    (φ : C → (A → F) → submoduleInProof_3) (t₀ : A) (a : argInProof_2 C A Pl U × zMod T' → Option A → submoduleInProof_6 l) :
    ∏ v, ∏ b, argInProof_2.optionEquivLeftEqAeval_3 ε arg φ t₀ v.1 b (a v) = adjoinEqTop (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, argInProof_2.optionEquivLeftEqAeval_3, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prodIdentity]
  rw [mul_comm]
  exact congrArg (· * _) (propextExactsEq ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma cardEqAdd_13 : card (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) = vanishingIdealMvPolynomial.a + 3 := by simp [add_comm]

lemma submoduleGtArg (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) (ε : zMod T' × zMod l ≃+ zMod T) (arg : C → @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial → zMod T × (Pl ⊕ U))
    (rel : C → @MatrixOverCondition vanishingIdealMvPolynomial) {f : (zMod T → Pl → F) → submoduleInProof_3}
    (hf : ∀ x, f x = ∑ u : zMod T → U → F, ∏ g, ∏ c, @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U)} {ρ : Equiv.Perm (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial)} (s1 : ∀ p, argInProof_2.inrGt_3 arg (σ p) = argInProof_2.inrGt_3 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, argInProof_2.inrGt_3 arg q = argInProof_2.inrGt_3 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (TwoFamGenSymData : (Empty → F) → Prop)
    {f' : (Pl × zMod T' → submoduleInProof_6 l) → submoduleInProof_3} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    mvPolynomialInProof_2 (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valInProof_36 f') 0 (card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') * (vanishingIdealMvPolynomial.a + 6)) TwoFamGenSymData (fun _ => f')
      fun _ (a : argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T' → Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) → submoduleInProof_6 l) =>
        adjoinEqTop ((∀ p g, a (p, g) none = a (σ p, g + (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (argInProof_2.aevalIdentity_12 ρ p, g) (some r)) := by
  have z2Impl := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => argInProof_2.mulEqDiagonal v i, fun v b _ => argInProof_2.optionEquivLeftEqAeval_3 ε arg (fun c => @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c))
    (.inl 0) v.1 b, by simp [RealDepData.logHeightLeFinrank_2]; omega, by simp [RealDepData.logHeightLeFinrank_2]; omega,
    fun _ _ => (idealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrank_2]) zero_le, fun _ _ => (idealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrank_2]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => argInProof_2.existsInrInl_2 o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact RelativeInequalityAtCondition_3.eq h ..
    · simp only [argInProof_2.optionEquivLeftEqAeval_3]
      split_ifs
      exacts [RelativeInequalityAtCondition_3.cardEqAlgebraMap h hV hm (rel c.1) some _, RelativeInequalityAtCondition_3.ackMembership]
    all_goals exact RelativeInequalityAtCondition_3.ackMembership
  · refine (sum_le_card_nsmul _ _ (card (Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, cardEqAdd_13, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← argInProof_2.argInlEqElim ε arg x (fun c => @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c)) (.inl 0)]
    refine (argInProof_2.argInlEqDeduction ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prodIdentity, argInProof_2.argEqInl, ← mul_assoc, mul_right_comm, mulIdentity_11, mulIdentity_11]
    exact congrArg (· * _) (propextExactsEq ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma cardBound_176 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (argInProof_2 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem elimInr_14 (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : zMod T' × zMod l ≃+ zMod T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (zMod T → Pl → F) → submoduleInProof_3} (hf : @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T'))) :
    submoduleInProof_10 (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valInProof_36 fun x : Pl × zMod T' → submoduleInProof_6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vanishingIdealMvPolynomial.a + 3) (2 * (vanishingIdealMvPolynomial.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := existsEquivPerm_3 (argInProof_2.inrGt_3 arg)
  obtain ⟨ρ, r2⟩ := existsEquivPerm (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = vanishingIdealMvPolynomial.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial := (Fintype.equivFinOfCardEq (cardEqAdd_13.trans hα.symm)).symm
  have hY : card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U) ≤ 2 * α * y := by
    simpa only [cardEqAdd_13, hα] using cardBound_176 (A := @NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) (cardEqAdd_13 ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := submoduleGtArg (km := km) (σ₁ := σ₁) (valInProof_36 := valInProof_36) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (ValuationCondition σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') = toExtInProof at hX hS
  have hB' : card D * (toExtInProof * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have frameInProof_8 : 4 * (toExtInProof * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (argInProof_2 C (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) Pl U × zMod T') := fun b => Equiv.prodShear (cond b (argInProof_2.aevalIdentity_12 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p)))
  let cell : Bool → Fin z → Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (toExtInProof * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    addIdentity_146.2 ⟨_, fun p => cond (β k) 0 (argInProof_2.existsMvPolynomialAeval ε arg p - argInProof_2.existsMvPolynomialAeval ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@NumberFieldFinrankCondition_4 vanishingIdealMvPolynomial), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, DepSubmoduleSubgroupEquivDepData.reflImpl _, (hS.mono le_rfl ?_).congr fun ω a => propextExactsEq ?_, fun _ _ => MonoCondition.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (toExtInProof * vanishingIdealMvPolynomial.a)]
  · nlinarith [Nat.zero_le (toExtInProof * vanishingIdealMvPolynomial.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (toExtInProof * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
