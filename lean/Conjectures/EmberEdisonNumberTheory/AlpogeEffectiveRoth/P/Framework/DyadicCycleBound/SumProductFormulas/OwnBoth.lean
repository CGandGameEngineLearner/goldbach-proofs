module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def submoduleInProof_22 [Val] (frameInProof : Frame) (i c : ℕ) (p : AddBoxData) [Fintype ι] (f : (zMod T → ι → F) → submoduleInProof_3)
    (g : (zMod T → κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zMod T → ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    ArgCondition p.s p.α L ∧ (∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ h, SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : zMod T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma ownGt {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : CompCondition φ) (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma powBoundInProof_1281 {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (zMod T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (zMod T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sumLePow_19 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (zMod T → A → F) → submoduleInProof_3}
    (hw : ∀ u, idealEqLog D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, idealEqLog D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sumLePow_2 (powBoundInProof_1281 h) hw

private lemma powBoundInProof_166 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma SubmoduleSpanCondition_3.frameGtSum_2 {frameInProof : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → submoduleInProof_3)
    (r : Z' → A → Z) (he : ∀ z y, CoeffSupportCondition 0 i (M z y)) (hn : ∀ z, ∑ y, idealEqLog frameInProof.D (M z y) ≤ 2 ^ m) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.comapAlgebraMap (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).frameGt
    (Equiv.punitProd Unit).symm

private lemma Box.monoEqSubmodule [Val] [Fintype ι] {frameInProof : Frame} {h i : ℕ} {p q : AddBoxData} {f : (zMod T → ι → F) → submoduleInProof_3}
    (H : Box frameInProof h i p f) (h0 : p.epImpl = q.epImpl) (e : p.Le q) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := e
  refine ⟨S, _, B, hS.trans e4, hB.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBoundInProof_166 e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {frameInProof : Frame} {i c c' s α a : ℕ} {p q : AddBoxData}
  {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3} {k : (zMod T → κ' → F) → submoduleInProof_3}
lemma submoduleInProof_22.mono (H : submoduleInProof_22 frameInProof i c p f g) (hc : c' ≤ c) (h0 : p.epImpl = q.epImpl) (h : p.Le q) : submoduleInProof_22 frameInProof i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := h
  exact ⟨A, _, L, r, hA.trans e4, hL.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBoundInProof_166 e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma submoduleInProof_22.subringLinearMap (H : SubmoduleCardCondition_4 s α a f g) : submoduleInProof_22 frameInProof i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, StarCastGtCondition.lift' (V := Val.aevalEqZero_2) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).filterLeB, (hs x).epImpl⟩, hr,
    fun h => (SubmoduleSpanCondition_3.reflImpl _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma submoduleInProof_22.trans (H : submoduleInProof_22 frameInProof i c p f g) (H' : submoduleInProof_22 frameInProof (i + p.epImpl) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    submoduleInProof_22 frameInProof i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have hElimIdentity_47 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have hElimIdentity_40 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, hElimIdentity_47, Sum.elim_inr]
  have hByIdentity_424 : ∀ j, CompCondition (snd · j) := by
    rintro (j | j)
    exacts [(hr j).supportEqAlgebraMap _, .existsArithmeticAbelianHeights _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.supportEqAlgebraMap _).mul (hL'.comp snd hByIdentity_424), fun x => ⟨?_, ?_⟩, fun j => ownGt (hr' j) hByIdentity_424, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (mulLePow_9 (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show CoeffSupportCondition 0 (i + (p.epImpl + q.epImpl)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).frameGtSum_2
      (fun (z : zMod T → ι → F) (u : zMod T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sumLePow_19 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [elimGt_4, hElimIdentity_47, hElimIdentity_40, mul_sum, mul_assoc]

lemma submoduleInProof_22.both (H : submoduleInProof_22 frameInProof i c p f g) (hk : ∀ x, SignTypeExactsCondition (k x)) : submoduleInProof_22 frameInProof i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have hOwnEqElim z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.supportEqAlgebraMap _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.existsArithmeticAbelianHeights _, (hr j).supportEqAlgebraMap _]
  · have comapSubmodule_3 := SubmoduleSpanCondition_3.frameGtSum_2 (c := c) (m := 0) (hR h)
      (fun (z : zMod T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).epImpl) fun z => by simpa using (hk _).filterLeB
    refine comapSubmodule_3.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [DyadicCycleBound.both, Fintype.sum_unique]
    · simp only [DyadicCycleBound.both, Fintype.sum_unique, hOwnEqElim, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma cardSubmodule_3 (𝓛 : MatrixSubmoduleSrcData) (Φ : (zMod 𝓛.T → 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F) → submoduleInProof_3) :
    SubmoduleCardCondition_4 (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1)) (𝓛.oneLeValuation Φ)
      (both (submoduleInProof_93 (J := 𝓛.ValuationSubringValuationCondition) (submoduleSubmonoidEnd := 𝓛.submoduleSubmonoidEnd) (Kv := zMod (𝓛.l + 1))) Φ) := by
  let A := (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1)
  have hA : card A = card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, adjoinEqTop (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.elimExtend (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.adjoinEqTop _, ?_, fun x => ?_⟩
  · let _ := Val.aevalEqZero_2
    have v (j : 𝓛.submonoidEnd_2 ⊕ A) : CompCondition fun x : 𝓛.submonoidEnd_2 ⊕ A → F => x j := .existsArithmeticAbelianHeights j
    exact StarCastGtCondition.detLog (submoduleInProof_27 (submoduleGt fun a : A => submoduleGt_2 (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .existsArithmeticAbelianHeights _
  · simp only [MatrixSubmoduleSrcData.oneLeValuation, both, submoduleInProof_93, prodIdentity, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def MidSubmonoidEndCondition [Val] (frameInProof : Frame) (𝓛 : MatrixSubmoduleSrcData) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (h i₁ k₁ c m i₂ r : ℕ) (p : AddBoxData) : Prop :=
  ∃ mid : (zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) → submoduleInProof_3,
    SubmoduleSpanCondition_3 frameInProof h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.oneLeValuation (submoduleInProof_98 E) z) (fun z _ _ => mid z) ∧
    (∀ x, idealEqLog frameInProof.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ CoeffSupportCondition 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.epImpl ≤ r → Box frameInProof h i p mid

theorem frameInProof_50 [Val] {frameInProof : Frame} {𝓛 : MatrixSubmoduleSrcData} {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} [Fintype κ] {g : (zMod 𝓛.T → κ → F) → submoduleInProof_3}
    {h i₁ c i₂ r : ℕ} {p q : AddBoxData} (H : submoduleInProof_22 frameInProof i₁ c p (𝓛.oneLeValuation (submoduleInProof_98 E)) g) (hg : ∀ x, SignTypeExactsCondition (g x))
    (hi : i₁ + p.epImpl ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.epImpl ≤ r → Box frameInProof h i q g) :
    MidSubmonoidEndCondition frameInProof 𝓛 E h i₁ p.epImpl c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(sumBound_2 _ _).trans (sumLePow_19 hA fun u => ?_), CoeffSupportCondition.mprInProof fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact mulLeCard.trans ((mul_le_of_le_one_right (valueNonneg _ _) (hg _).filterLeB).trans (hn _).1)
  · exact (hn _).2.mul (hg _).epImpl
  let own (x : (𝓛.submonoidEnd_2 ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.submonoidEnd_2 ⊕ A) : F := x (j.map .inl id)
  have hOwnEqElim_2 z a b u g : own (Sum.elim (algebraicIndependentAlgebraic (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.primesENNRealLeX (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).supportEqAlgebraMap _) (hL.supportEqAlgebraMap _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (SubmoduleSpanCondition_3.reflImpl _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).monoEqSubmodule (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [hOwnEqElim_2, oneIdentity_2 (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma submoduleInProof_249 {Q submoduleInProof_38 : Type} [Fintype Q] {t : ℕ} (E : (submoduleInProof_38 → F) → submoduleInProof_3) :
    SubmoduleCardCondition_4 0 0 0 (submoduleInProof_98 (T := T) (J := Q × zMod t) E)
      (submoduleInProof_98 (J := Q) fun x : zMod t × submoduleInProof_38 → F => ∏ g, E fun k => x (g, k)) := by
  convert SubmoduleCardCondition_4.comp (T := T) (g := submoduleInProof_98 (J := Q) fun x : zMod t × submoduleInProof_38 → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × zMod t) × submoduleInProof_38 → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .existsArithmeticAbelianHeights _) using 2 with x
  simp only [submoduleInProof_98, Fintype.prod_prod_type]

end
end ArithmeticProofFramework.DyadicCycleBound
