module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.SetoidMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.SideIdle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (equivRefl : I ≃ I') (eT : T ↪ T')
def equivReflToEmbedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  equivRefl.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def extendEquivRefl (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (equivReflToEmbedding equivRefl eT) y 0
lemma equivReflIdentity_8 (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : extendEquivRefl equivRefl eT y (equivReflToEmbedding equivRefl eT p) = y p :=
  (equivReflToEmbedding equivRefl eT).injective.extend_apply ..
lemma equivReflEqInl (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : extendEquivRefl equivRefl eT y (equivRefl i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  equivReflIdentity_8 equivRefl eT y (i, .inl (.inl b))
lemma equivReflEqInr_2 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : extendEquivRefl equivRefl eT y (equivRefl i, .inr u) = y (i, .inr u) :=
  equivReflIdentity_8 equivRefl eT y (i, .inr u)
lemma equivReflEqExtend (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extendEquivRefl equivRefl eT y (equivRefl i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (equivReflIdentity_8 equivRefl eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, extendEquivRefl, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [equivReflToEmbedding] at h
    exact q ⟨s, h.2⟩
lemma mapInlMapInrEq (y : I × ((Bool ⊕ T) ⊕ U) → F) : PrImpl (extendEquivRefl equivRefl eT y) = PrImpl y := by
  rw [inlIdentity_3, inlIdentity_3]
  simp only [InlIdentityInlCondition, equivRefl.surjective.forall, equivRefl.surjective.exists, equivReflEqInl, equivReflEqInr_2, equivReflEqExtend, funext_iff, extendIff,
    equivRefl.injective.eq_iff]
lemma yEqEquivRefl_2 {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, equivReflToEmbedding equivRefl eT a = p) → y p = 0) :
    y = extendEquivRefl equivRefl eT fun p => y (equivReflToEmbedding equivRefl eT p) := funext fun p => by
  by_cases q : ∃ a, equivReflToEmbedding equivRefl eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [equivReflIdentity_8]
  · rw [h p q, extendEquivRefl, Function.extend_apply' _ _ _ q]; rfl
end

variable {J submoduleSubmonoidEnd R L S T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : AddMonoidAlgebraData} {γ : ℝ}

structure MatrixSubmoduleSrcData (submoduleSubmonoidEnd R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : submoduleSubmonoidEnd ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : submoduleInProof_25 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : submoduleInProof_49 (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : MatrixSubmoduleSrcData submoduleSubmonoidEnd R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3)

def MatrixSubmoduleSrcData.equivRefl (J : Type) : J × submoduleInProof_25 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def MatrixSubmoduleSrcData.sMemEval (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (z : J × L → F) (y : (J × submoduleInProof_25 (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) : submoduleInProof_3 :=
  inlGt E.e₁ E.e₂ E.e₃ A (comapIdentity g M E.e₄ E.e₅ c (finrankIdentity_2 g M c n)) (fun p => valuationLtOne_5 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def MatrixSubmoduleSrcData.IsOpenIsConnectedCondition (z : (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, (¬ ∃ a, equivReflToEmbedding (E.equivRefl J) E.e₇ a = p) → z (.inr p) = 0) *
    E.sMemEval g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (equivReflToEmbedding (E.equivRefl J) E.e₇ p))

variable {A}
lemma submoduleCard_11 (hA : ∀ b, submoduleInProof_14 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    submoduleInProof_14 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ heightTransfer M * (n + card (submoduleInProof_23 (t + 1) L) + 1) +
      1000 * (s + card (submoduleInProof_25 (Bool ⊕ R) × BtImpl (Bool ⊕ R) (t + 1) w) + card (submoduleInProof_66 (Bool ⊕ R) k w L) + 1)))
      (E.IsOpenIsConnectedCondition g M A) := by
  rcases isEmpty_or_nonempty J with hJImpl | hJImpl
  · exact submoduleInProof_40 oneGt fun z => by simp [MatrixSubmoduleSrcData.IsOpenIsConnectedCondition, MatrixSubmoduleSrcData.sMemEval, inlGt]
  let ι := (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := submoduleGtProd fun j : J => submoduleGt_5 (κ := ι ⊕ J × submoduleInProof_23 (t + 1) L)
    (submoduleCard_5 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (equivReflToEmbedding (E.equivRefl J) E.e₇ ((j, p.1), p.2))))
  have valuationBound_20 := elimGt_8 g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := submoduleGt fun p => submoduleGt_2 (ι := ι) (.existsArithmeticAbelianHeights (.inr p)) (.existsArithmeticAbelianHeights (.inr p)) (.existsArithmeticAbelianHeights (.inr p)) fun a _ _ =>
    (¬ ∃ a, equivReflToEmbedding (E.equivRefl J) E.e₇ a = p) → a = 0
  refine submoduleInProof_27 (submoduleInProof_40 (zero.mul valuationBound_20) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma addLeCard_8 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (z) :
    CoeffSupportCondition i (i + 1) (E.IsOpenIsConnectedCondition g M A z) ∧ idealEqLog D (E.IsOpenIsConnectedCondition g M A z) ≤ 2 ^ (card J * (card (submoduleInProof_66 (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (.inlMemInr fun _ _ => (addLeCard_5 _ _ _ A hA ..).1),
    mulBoundInProof_38.trans (prodLeCard_2 fun _ => (addLeCard_5 _ _ _ A hA ..).2)⟩

lemma elimEqEquivRefl (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → submoduleInProof_3) :
    ∑ y, G y * (E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y) =
      ∑ y, G (extendEquivRefl (E.equivRefl J) E.e₇ y) * (E.sMemEval g M A c z y * PrImpl y) := by
  simp only [MatrixSubmoduleSrcData.IsOpenIsConnectedCondition, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (adjoinEqTop _), extendIdentity]
  exact sum_congr rfl fun y _ => by
    change G (extendEquivRefl _ _ y) * (E.sMemEval g M A c z (fun p => extendEquivRefl _ _ y _) * PrImpl (extendEquivRefl _ _ y)) = _
    simp only [equivReflIdentity_8, mapInlMapInrEq]

lemma yEqEquivRefl {c z y} (h : E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0) :
    ∃ y₀, y = extendEquivRefl (E.equivRefl J) E.e₇ y₀ ∧ E.sMemEval g M A c z y₀ * PrImpl y₀ ≠ 0 := by
  rw [MatrixSubmoduleSrcData.IsOpenIsConnectedCondition, mul_assoc] at h
  have e := yEqEquivRefl_2 (y := y) _ _ (prodIdentityIndep (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← mapInlMapInrEq (E.equivRefl J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma equivReflEqInr (y : (J × submoduleInProof_25 (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    extendEquivRefl (E.equivRefl J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact equivReflEqInl (E.equivRefl J) E.e₇ y (j, _) r

def encardBound_2 (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma encardBoundIdentity (y : (J × submoduleInProof_25 (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) : encardBound_2 (extendEquivRefl (E.equivRefl J) E.e₇ y) = logLeFinrank y := by
  funext b; simp only [encardBound_2, logLeFinrank, equivReflEqInr]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : SubmoduleMaskElimMaskData D i p γ A) {c : J × (Bool ⊕ submoduleSubmonoidEnd) → F} {μ : J → J}
  (hμ : InlRoleUniqGrindData c μ)
include hk hn h hμ

theorem elimIdentity_34 : FilterExpCondition_2 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y) fun _ y => encardBound_2 y := by
  obtain ⟨π, h1, h2⟩ := hμ.cardLeFactorial (g := g) (D := M) E.e₄ E.e₅ hn
  refine (flatGt (inlGtGt E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    valuationLtOne_5 g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => propextExactsEq ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [elimEqEquivRefl, encardBoundIdentity, MatrixSubmoduleSrcData.sMemEval]

theorem inlLeEncardBound (z y) (H : E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * encardBound_2 y b := by
  obtain ⟨π, h1, -⟩ := hμ.cardLeFactorial (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := yEqEquivRefl E g M H
  simp only [encardBoundIdentity, equivReflEqInr]
  exact inrLeMul_3 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem elimNeInl : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.cardLeFactorial (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := inrIdentity_11 E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := yEqEquivRefl E g M H
  exact (equivReflEqInr E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem cutOutInWeightGtInl_2 (hValuePos_30 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeightImpl (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (comapIdentity g M E.e₄ E.e₅ c (finrankIdentity_2 g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (E.IsOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * PrImpl y) := by
  obtain ⟨π, h1, -⟩ := hμ.cardLeFactorial (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((cutOutInWeightGtInl E.e₁ E.e₂ E.e₃ hk hValuePos_30 h h1 fun j => α (E.equivRefl J j)).intermediateFieldGt (fun (z : J × L → F) p =>
    valuationLtOne_5 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [ifPosDifPosEq]
      split_ifs with t
      exacts [e _ (by simp [(idealSpan_16 t).2]), rfl]
    · simp only [idealSpanIdentity_11]
      split_ifs with t
      exacts [e _ (by simp [t.2, comapIdentityIffIdealSpan, t]), rfl]
  · have e1 : wt (fun j => α (E.equivRefl J j)) = wt α := card_equiv (E.equivRefl J) (by simp)
    rw [e1]
    simp [MatrixSubmoduleSrcData.equivRefl, E.flag]
  · simp only [elimEqEquivRefl, (E.equivRefl J).surjective.forall, equivReflEqInl, MatrixSubmoduleSrcData.sMemEval]

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
