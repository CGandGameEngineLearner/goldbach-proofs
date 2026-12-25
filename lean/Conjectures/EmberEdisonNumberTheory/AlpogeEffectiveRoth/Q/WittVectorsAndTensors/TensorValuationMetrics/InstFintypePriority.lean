module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SubIsClosedIInter

@[expose] public section

namespace hPowIdentity_7
open Finset MulUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) instFintypeZMod {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def MvPolynomialInlCarrier (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma MvPolynomialInlCarrier.mono {φ : (Λ → W) → α} (h : MvPolynomialInlCarrier A φ) (hA : A ≤ A') : MvPolynomialInlCarrier A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma MvPolynomialInlCarrier.subringLinearMap [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    MvPolynomialInlCarrier A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma MvPolynomialInlCarrier.ackMembership (i : Λ) (ψ : W → α) : MvPolynomialInlCarrier 1 fun x => ψ (x i) :=
  MvPolynomialInlCarrier.subringLinearMap (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma MvPolynomialInlCarrier.starIdentity {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : MvPolynomialInlCarrier A φ) (h' : MvPolynomialInlCarrier A' ψ)
    (g : α → β → γ) : MvPolynomialInlCarrier (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, k1Impl, k2Impl⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      k2Impl x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma MvPolynomialInlCarrier.const (a : α) : MvPolynomialInlCarrier A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma MvPolynomialInlCarrier.existsArithmeticAbelianHeights (i : Λ) : MvPolynomialInlCarrier 1 fun x : Λ → W => x i := MvPolynomialInlCarrier.ackMembership i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma powBoundInProof_46 (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma addLePow_4 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := powBoundInProof_46 (z := z) (c.le_add_right c'); have := powBoundInProof_46 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma castMatrix_2 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma aLePow_3 (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def subringInProof_5 (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma subringInProof_5.coeffEqSupport (ι : Type) [Fintype ι] : subringInProof_5 z (Fintype.card ι) ι := aLePow_3 _
lemma subringInProof_5.fin : subringInProof_5 z 1 (Fin z) := by simp [subringInProof_5]
lemma subringInProof_5.inlMemInr [Fintype ι] [Fintype α] (h : subringInProof_5 z c ι) (h' : subringInProof_5 z c' α) : subringInProof_5 z (c + c') (ι × α) := by
  simpa [subringInProof_5] using castMatrix_2 h h'
lemma subringInProof_5.mprInProof [Fintype ι] [Fintype α] (h : subringInProof_5 z c ι) (h' : subringInProof_5 z c' α) :
    subringInProof_5 z (c + c' + 1) (ι ⊕ α) := by simpa [subringInProof_5] using addLePow_4 h h'
lemma subringInProof_5.mono [Fintype ι] (h : subringInProof_5 z c ι) (h' : c ≤ c') : subringInProof_5 z c' ι := le_trans h (powBoundInProof_46 h')

end
end hPowIdentity_7
