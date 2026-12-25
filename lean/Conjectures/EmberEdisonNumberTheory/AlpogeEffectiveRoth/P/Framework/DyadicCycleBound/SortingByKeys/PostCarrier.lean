module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Shift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def SubmoduleCondition (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → normedFieldEqNorm (fun t => c o (some t)) < B

lemma SubmoduleCondition.rangeEqD {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : SubmoduleCondition B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : PlaceCondition_4 Ψ) : SubmoduleCondition B (rangeEqD Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := existsPlace e
  rw [placeEq_2 hΨ c ho] at e ⊢
  exact h o e

lemma distBoundIdentity_12 (σ : J ≃ J) (p : J → Prop) : distBound_5 (fun s => p (σ s)) = distBound_5 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma distBoundIdentity_20 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, distBound_5 (fun a => p (g, a)) = distBound_5 p := by
  simp only [distBound_5, card_filter, Fintype.sum_prod_type]

def arithmeticActionInProof_13 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticActionImpl (valuationLeOne b s.1)

lemma distBoundEqArithmeticAction {π : ℕ} {γ : Fin b → F} (h : normedFieldEqNorm γ < B) :
    π ≤ distBound_5 fun s : Fin B × Fin π => arithmeticActionInProof_13 b s = arithmeticActionImpl γ := by
  rw [← distBoundIdentity_9]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg arithmeticActionImpl (aIdentity_2 rfl).symm⟩)

lemma injectiveArithmeticAction {γ γ' : Fin b → F} (h : arithmeticActionImpl γ = arithmeticActionImpl γ') : γ = γ' := funext (arithmeticActionIff_5.1 h).2

section
variable {ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def inlBound (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → zMod T) (c : zMod T × J → Option (Fin b) → F) :
    zMod T × J → Option (zMod T × (J ⊕ J')) :=
  addGtCard d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma noneDistinct {k : zMod T → J → Option (Fin b) → F} {c : zMod T × J → Option (Fin b) → F}
    {φ : zMod T → J → Option (J ⊕ J')} (h : ∀ g, MatrixAlgCondition (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → zMod T)
    (o : zMod T × J) (e : c o none = 1) : addGtCard d φ o ≠ none := by
  simpa [addGtCard] using (h o.1).total o.2 e

lemma inlBoundNeDistBound (h1 : ∀ k c, DistBoundArithmeticActionCondition B q k c → ValuationCondition k c) (h2 : ∀ k c, ValuationCondition k c → MatrixAlgCondition k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, SCondition e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → zMod T)
    {c : zMod T × J → Option (Fin b) → F} (hc : SubmoduleCondition B c) :
    (∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ PlaceCondition_4 (inlBound φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → inlBound φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * distBound_5 (fun s => rangeEqD (inlBound φ σ (shift e m ι) c) c (g, s) = arithmeticActionImpl γ) ≤
      ∑ j ∈ range m, distBound_5 (fun a => c (g - ι j, a) = arithmeticActionImpl γ) + m * m := by
  have g1 : ∀ g, ValuationCondition (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [distBoundIdentity_12 _ fun a => c (g, a) = arithmeticActionImpl γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, PlaceCondition_4.addGtCard fun g => (g2 g).inj, noneDistinct g2 _, fun γ g => ?_⟩
  exact (distBoundLeRange e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => distBoundIdentity_12 _ fun a => c (g - ι j, a) = arithmeticActionImpl γ))
end

abbrev PostCarrier (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem aevalIdentity_8 {c₁ : ℕ} (hM : SubalgebraCondition_6 c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (ValuationCondition : (zMod T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (zMod T × Fin B × Fin π → Option (Fin b) → F) → zMod T × Fin B × Fin π →
        Option (zMod T × PostCarrier (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : zMod T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, normedFieldEqNorm (k o) < B) → ValuationCondition (fun o => arithmeticActionImpl (k o)) ∧ PlaceCondition_4 (Ψ fun o => arithmeticActionImpl (k o)) ∧
          (∀ o, Ψ (fun o => arithmeticActionImpl (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arithmeticActionImpl (k o)) o = some (g, .inl (.inl (.inl s))) → normedFieldEqNorm (k o) = s.1) ∧
      ValuationConditionInlCondition (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) ValuationCondition Ψ := by
  obtain ⟨c, hS⟩ := dataAt hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have hJImpl : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have realInProof_60 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have w1Impl : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, ValuationCondition, φ, s1, -, s3Impl, s4Impl, cardGt⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (hJImpl ▸ realInProof_60) (hJImpl ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (hJImpl.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, hZDistinct⟩ := existsSConditionSubmodule (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := iIdentity_2 (show T / 2 + (T - T / 2) = T by omega)
  have inlGt := ((cardGt.sorted hZDistinct).addGtCard (shift e (2 ^ (T / 2)) ι₁)).aevalIdentity_5
    (((cardGt.sorted hZDistinct).addGtCard (shift e (2 ^ (T - T / 2)) ι₂)).aevalIdentity_5 ((cardGt.isLocalRingIdentity (arithmeticActionInProof_13 b)).addGtCard 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [hJImpl]; gcongr; omega), fun k k1Impl k2Impl => ?_, inlGt.mono ?_⟩
  swap
  · simp only [hJImpl, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have a4Impl := Nat.mul_le_mul_left (B * π) a1
    have ackBound_2 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 a4Impl ackBound_2 ⊢
    nlinarith
  have analyticAtInProof : SubmoduleCondition B fun o => arithmeticActionImpl (k o) := fun o _ => k2Impl o
  obtain ⟨g1, i1Impl, t1, n1⟩ := inlBoundNeDistBound s3Impl s4Impl hσ (Nat.two_pow_pos (T / 2)) ι₁ analyticAtInProof
  have l1 := analyticAtInProof.rangeEqD i1Impl
  obtain ⟨g2, i2Impl, t2, n2Impl⟩ := inlBoundNeDistBound s3Impl s4Impl hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have l2Impl := l1.rangeEqD i2Impl
  set Ψ₁ := inlBound φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => arithmeticActionImpl (k o)
  set x₁ := rangeEqD Ψ₁ fun o => arithmeticActionImpl (k o)
  set Ψ₂ := inlBound φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := rangeEqD Ψ₂ x₁
  have continuousLinearMapInProof : ∀ g, ValuationCondition (arithmeticActionInProof_13 b) fun a => x₂ (g, a) := fun g => s3Impl _ _ ⟨fun a => l2Impl (g, a), fun γ hγ => by
    have e0 : ∑ g, distBound_5 (fun a => arithmeticActionImpl (k (g, a)) = arithmeticActionImpl γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [distBoundIdentity_20 fun o => arithmeticActionImpl (k o) = arithmeticActionImpl γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← distBoundIdentity_9]
      exact (card_le_card fun o ho => by simpa using congrArg normedFieldEqNorm (injectiveArithmeticAction (mem_filter.1 ho).2)).trans (k1Impl ⟨_, hγ⟩)
    have e1 := addBound_162 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (n2Impl γ) g
    have e2 := distBoundEqArithmeticAction (π := π) hγ
    have e3Impl : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at e3Impl ⊢; omega
    rw [hJImpl]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have maxLeMaxRightMap := fun g => s4Impl _ _ (continuousLinearMapInProof g)
  refine ⟨⟨g1, g2, continuousLinearMapInProof⟩, i1Impl.aevalIdentity_5 (i2Impl.aevalIdentity_5 (PlaceCondition_4.addGtCard fun g => (maxLeMaxRightMap g).inj)), fun o => aevalIdentityNeNone (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (placeEq_2 i1Impl _ hp) none
    exact aevalIdentityNeNone (t2 p a1) fun p' hp' => noneDistinct maxLeMaxRightMap _ _ ((congrFun (placeEq_2 i2Impl _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (aevalIdentityIffBind.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (aevalIdentityIffBind.1 h)
    have := ((placeEq_2 i2Impl x₁ hp').trans (placeEq_2 i1Impl _ hp)).symm.trans ((maxLeMaxRightMap p'.1).key _ _ (latticeEqPeriodPair.1 h).1).1
    rw [injectiveArithmeticAction this, kIdentity (s.1.2.trans_le hb)]

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
