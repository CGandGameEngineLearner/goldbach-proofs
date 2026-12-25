module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.ExpNonnegHalfPos
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace WordFromColsTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix

structure submoduleAddSubmonoid (A : ArithmeticGaussianGeometry) (σ : UltrafilterFilterAtTopExpNonnegData) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.IsStepGenerated (S J)
  cardGt_2 : SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (ι J)
attribute [instance] submoduleAddSubmonoid.fin

variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace submoduleAddSubmonoid
abbrev matrixSymplecticGroup (X : submoduleAddSubmonoid A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem cardGt_14 (X Y : submoduleAddSubmonoid A σ) : SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.cardGt_2.add Y.cardGt_2
theorem cardGt_17 (X : κ → submoduleAddSubmonoid A σ) : SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using SubmoduleSubmoduleConditionCondition_2.mprInProof Finset.univ fun i => (X i).cardGt_2

@[reducible] def top (A : ArithmeticGaussianGeometry) (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) [Fintype ρ] : submoduleAddSubmonoid A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => subInProof_24, kGt σ _⟩
@[reducible] def xGtFromCols (X Y : submoduleAddSubmonoid A σ) : submoduleAddSubmonoid A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => directSumSubspace (X.S J) (Y.S J), fun J => submoduleSystemDirectSumSubmodules (X.word J) (Y.word J), cardGt_14 X Y⟩
@[reducible] def matrixGt_2 (X : κ → submoduleAddSubmonoid A σ) : submoduleAddSubmonoid A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (selImpl ℚ (Sigma.mk i)),
    fun J => submoduleSystemSub fun i => comapSubmoduleSub _ ((X i).word J), cardGt_17 X⟩

theorem matrixGtIff {X : κ → submoduleAddSubmonoid A σ} {J : ℕ} {x} :
    x ∈ ((matrixGt_2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (infIff (M := A.M.toSubmoduleSystem)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact comapSubmoduleIff_2
end submoduleAddSubmonoid

def detNeZero_2 {X : κ → submoduleAddSubmonoid A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) : (submoduleAddSubmonoid.matrixGt_2 X).matrixSymplecticGroup ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem arithmeticActionIdentity_91 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arithmeticAction A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arithmeticAction A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arithmeticActionEqSum, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem arithmeticActionIdentity_127 {X : κ → submoduleAddSubmonoid A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arithmeticAction A.M.W (detNeZero_2 t J) x = ∑ i, arithmeticAction A.M.W (t i J) fun a => x ⟨i, a⟩ := arithmeticActionIdentity_91 (fun i => t i J) x

open Classical in
def matrixInProof_241 (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expInProof_19 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem matrixIdentity_384 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixInProof_241 σ ρ φ J k j = if k = j then expInProof_19 (σ.u J) (-φ) else 0 := by
  by_cases h : k = j <;> simp [matrixInProof_241, Matrix.one_apply, h]

theorem arithmeticActionIdentity_34 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arithmeticAction A.M.W (matrixInProof_241 σ ρ φ J) x = expInProof_19 (σ.u J) (-φ) • x := by
  classical
  rw [matrixInProof_241, actIdentity, arithmeticActionEqEval]

def MatrixFilterCondition (a : ℝ) (X' : submoduleAddSubmonoid A σ) (t' : X'.matrixSymplecticGroup ρ) (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, FilterExpCondition σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arithmeticAction A.M.W (g J) x ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (arithmeticAction A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : submoduleAddSubmonoid A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ} {t'' : X''.matrixSymplecticGroup ρ} {s : Y.matrixSymplecticGroup ρ}

theorem MatrixFilterCondition.ofForall (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (x ∘ f J)) : MatrixFilterCondition 0 X' t' X t :=
  ⟨_, selGt_2 f, .of_forall fun J x hx => by simpa only [arithmeticActionIdentity_7] using h J x hx⟩

theorem MatrixFilterCondition.of_eqImpl {t t' : X.matrixSymplecticGroup ρ} (h : ∀ J, t' J = t J) : MatrixFilterCondition 0 X t' X t :=
  .ofForall (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem MatrixFilterCondition.reflImpl (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) : MatrixFilterCondition 0 X t X t := .of_eqImpl fun _ => rfl

theorem MatrixFilterCondition.mono (h : MatrixFilterCondition a X' t' X t) (le : a ≤ b) : MatrixFilterCondition b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem MatrixFilterCondition.trans' (h' : MatrixFilterCondition a X'' t'' X' t') (h : MatrixFilterCondition b X' t' X t) : MatrixFilterCondition (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.cardGt_2 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arithmeticActionIdentity, e']
  exact h _ m'

theorem MatrixFilterCondition.trans (h' : MatrixFilterCondition a X'' t'' X' t') (h : MatrixFilterCondition 0 X' t' X t) : MatrixFilterCondition a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem MatrixFilterCondition.aevalIff : MatrixFilterCondition a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrixGt_19, .of_forall fun J x _ => by simp⟩

theorem MatrixFilterCondition.add {t₁ t₂ : X'.matrixSymplecticGroup ρ} (h₁ : MatrixFilterCondition a X' t₁ X t) (h₂ : MatrixFilterCondition a X' t₂ X t) :
    MatrixFilterCondition a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arithmeticActionIdentity_5, arithmeticActionIdentity_5, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem MatrixFilterCondition.mprInProof {I : Type} (s : Finset I) {t' : I → X'.matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCondition a X' (t' i) X t) :
    MatrixFilterCondition a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MatrixFilterCondition.aevalIff
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem MatrixFilterCondition.squareAlt {t t' : X.matrixSymplecticGroup ρ} {c : ℕ → ℚ} (hc : FilterExpCondition_4 σ a c) (h : ∀ J, t' J = c J • t J) :
    MatrixFilterCondition a X t' X t := by
  refine ⟨_, add_zero a ▸ (selGt_2 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, actIdentity, actIdentity, arithmeticActionIdentity_7, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem MatrixFilterCondition.mul [Fintype ρ] (h : MatrixFilterCondition a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    MatrixFilterCondition a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJImpl x hx => ⟨(hJImpl x hx).1, by rw [arithmeticActionIdentity, arithmeticActionIdentity, (hJImpl x hx).2]⟩⟩

theorem MatrixFilterCondition.smul (h : MatrixFilterCondition a X' t' X t) (c : ℕ → ℚ) : MatrixFilterCondition a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJImpl x hx => ⟨(hJImpl x hx).1, by rw [actIdentity, actIdentity, (hJImpl x hx).2]⟩⟩

theorem MatrixFilterCondition.xGtFromCols (h' : MatrixFilterCondition a X' t' X t) (h'' : MatrixFilterCondition a X'' t'' X t) :
    MatrixFilterCondition a (X'.xGtFromCols X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrixGt_21 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := directSumSubmodulesIffInl.1 hx
  rw [arithmeticActionIdentity_6, arithmeticActionIdentity_6, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem MatrixFilterCondition.matrixGt_2 {X' : κ → submoduleAddSubmonoid A σ} {t' : ∀ i, (X' i).matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCondition a (X' i) (t' i) X t) :
    MatrixFilterCondition a (submoduleAddSubmonoid.matrixGt_2 X') (detNeZero_2 t') X t := by
  choose g n h using h
  refine ⟨_, FilterExpCondition.matrixGt_2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [arithmeticActionIdentity_127, arithmeticActionIdentity_91 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (submoduleAddSubmonoid.matrixGtIff.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (submoduleAddSubmonoid.matrixGtIff.1 hx i)).2⟩

theorem MatrixFilterCondition.fromColsGt (X Y : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCondition 0 X t (X.xGtFromCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arithmeticAction A.M.W (selImpl ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arithmeticActionEqSum, selImpl]
  rw [e, arithmeticActionIdentity_6]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem MatrixFilterCondition.fromColsGt_2 (X Y : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCondition 0 Y s (X.xGtFromCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arithmeticAction A.M.W (selImpl ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arithmeticActionEqSum, selImpl]
  rw [e, arithmeticActionIdentity_6]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem MatrixFilterCondition.mvPolynomialIdentity_12 (X : κ → submoduleAddSubmonoid A σ) (t : ∀ i, (X i).matrixSymplecticGroup ρ) (i : κ) : MatrixFilterCondition 0 (X i) (t i) (submoduleAddSubmonoid.matrixGt_2 X) (detNeZero_2 t) := by
  classical
  refine ⟨_, (selGt_2 fun J => Sigma.mk (β := fun i => (X i).ι J) i).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arithmeticAction A.M.W (selImpl ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arithmeticActionEqSum, selImpl]
    · simp [arithmeticActionEqSum, selImpl, h]
  rw [arithmeticActionIdentity_127, submoduleAddSubmonoid.matrixGtIff]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end WordFromColsTheory
end ArithmeticProofFramework
