module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.GrindRole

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
variable {J submoduleSubmonoidEnd L : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : submoduleSubmonoidEnd ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def heightTransfer (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev heightTransfer_7 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma submoduleGtIdealSpan {κ : Type} (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (hvImpl : ∀ j, CompCondition (v · j)) (hu : CompCondition u) (ψ : heightTransfer_7 D → F) : submoduleInProof_14 (8 * 2 ^ heightTransfer D) fun z => adjoinEqTop (z o =
      ψ ((FinrankIdentityCondition_2 g (idealSpan_4 fun p => z (ρ p)) D y, fun s => v z ((valuationStrictBound g D s)⁻¹ y)), idealSpan_4 (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, CompCondition f → MvPolynomialInlCarrier 1 f := fun ⟨i, φ, h⟩ => funext h ▸ MvPolynomialInlCarrier.ackMembership i φ
  have t : ∀ j, MvPolynomialInlCarrier 2 fun z : κ → F => idealSpan_4 (fun p => z (ρ p)) j := fun j => (MvPolynomialInlCarrier.existsArithmeticAbelianHeights _).starIdentity (.existsArithmeticAbelianHeights _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (powGtFinrankIdentity g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have elimPos := cardGt_11 fun s => (f s ((valuationStrictBound g D s)⁻¹ y)).starIdentity (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (elimPos.starIdentity (cardGt_11 fun s => l (hvImpl ((valuationStrictBound g D s)⁻¹ y))) Prod.mk).starIdentity
    ((t y).starIdentity ((l (hvImpl y)).starIdentity (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact submoduleSubmoduleCard_2 (((MvPolynomialInlCarrier.existsArithmeticAbelianHeights o).starIdentity view fun a b => adjoinEqTop (a = b)).mono (by simp [heightTransfer]; omega))

def heightTransfer_7.finiteDimensionalAdjoin {D : ℕ} (b : Bool) (p : heightTransfer_7 D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def heightTransfer_7.valuationLtOne_5 {D : ℕ} (b : Bool) (p : heightTransfer_7 D) : F := cond b (adjoinEqTop (p.2.1 true) * p.2.2.1) (selImpl p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → ι) (ρ' : J × L → ι)

lemma submoduleCard_14 : submoduleInProof_4 (card (Bool × J) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : Bool × J) => adjoinEqTop (finiteDimensionalAdjoin g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aevalEqZero_2
  exact submoduleInProof_40 (submoduleGt fun p : Bool × J => submoduleGtIdealSpan g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => adjoinEqTop (u.finiteDimensionalAdjoin p.1)) fun z => propextExactsEq funext_iff

lemma cardGtAddBound (hk : card J < 2 ^ n) (r : Bool × J → ι) : submoduleInProof_4 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => valuationLeOne n (addBound_2 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aevalEqZero_2
  refine submoduleInProof_40 (submoduleGt fun b => submoduleGtAddBound (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .existsArithmeticAbelianHeights _) fun _ _ => .existsArithmeticAbelianHeights _) fun z => propextExactsEq ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact kIdentity ((card_le_univ _).trans_lt hk),
    fun h => congrFun (aIdentity_2 h)⟩

def setoidMembership (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : submoduleInProof_23 (t + 1) L → F :=
  Sum.elim (comapIdentity g D e₄ e₅ c ν j) fun p => valuationLtOne_5 g D c (fun y => z (y, p.2)) p.1 j

lemma submoduleGtSetoidMembership (r : Bool → J → Fin n → ι) : submoduleInProof_4 (card (J × submoduleInProof_23 (t + 1) L) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : J × submoduleInProof_23 (t + 1) L) =>
      setoidMembership g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aevalEqZero_2
  let κ := ι ⊕ J × submoduleInProof_23 (t + 1) L
  refine submoduleInProof_40 (submoduleGt ?_) fun z => propextExactsEq funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact submoduleGtIdealSpan g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjoinEqTop (u.2.1 true ∨ u.finiteDimensionalAdjoin true)
  · refine i.cases (submoduleGtIdealSpan g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjoinEqTop (u.finiteDimensionalAdjoin b)) fun j => ?_
    exact submoduleGtIdealSpan g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => extendGt e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (extendGt e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.finiteDimensionalAdjoin b then u.2.2.2 else u.valuationLtOne_5 b
  · exact submoduleGtIdealSpan g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .existsArithmeticAbelianHeights (.inl (ρ' (y, i.2)))) (.const 0)
      (heightTransfer_7.valuationLtOne_5 i.1)

lemma elimGt_8 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × submoduleInProof_23 (t + 1) L → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (card J * (50 * 2 ^ heightTransfer D * (n + card (submoduleInProof_23 (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      setoidMembership g D e₄ e₅ (fun p => z (ρ p)) (finrankIdentity_2 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (submoduleCard_14 g D ρ).use ((cardGtAddBound hk Sum.inr).use
    ((submoduleGtSetoidMembership g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (submoduleGt_5 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine submoduleInProof_27 (submoduleInProof_40 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, pIff]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have l2Impl : 1 ≤ 2 ^ heightTransfer D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ heightTransfer D = a, card (submoduleInProof_23 (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l2Impl
    ring_nf
    omega

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
