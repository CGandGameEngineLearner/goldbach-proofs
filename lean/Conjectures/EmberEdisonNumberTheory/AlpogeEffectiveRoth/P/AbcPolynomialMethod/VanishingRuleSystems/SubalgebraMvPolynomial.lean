module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.IhAtom

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

def subalgebraMvPolynomial_2 {α : Type} : submoduleInProof_6 α → ℕ
  | .atom _ => 1
  | .sup x y => subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
  | .inf x y => subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
theorem atomSupEq {α β : Type} (f : α → β) (x : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (x.map f) = subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [CompleteRankLattice L] [CompleteRankLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem oneBound_17 (x : submoduleInProof_6 α) : 1 ≤ subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem submoduleForAllData {q : α → Prop} {x : submoduleInProof_6 α} (hx : x.ForAllDataInProof q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem addBound_200 (a a' b b' : L) : RealValuedLattice.rankDistance (a ⊔ b) (a' ⊔ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a a' b]

private theorem addBound_156 (a a' b b' : L) : RealValuedLattice.rankDistance (a ⊓ b) (a' ⊓ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a a' b]

private theorem relLeAdd_2 (a a' b b' : L) :
    |RealValuedLattice.rel a b - RealValuedLattice.rel a' b'| ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  rw [RealValuedLattice.relIdentity_2, RealValuedLattice.relIdentity_2, abs_le]
  constructor <;> linarith [RealValuedLattice.relBound_2 a a' b, RealValuedLattice.relBound_2 a' b' b, RealValuedLattice.relBound_2 a' a b',
    RealValuedLattice.relBound_2 a b b', RealValuedLattice.relNonneg a a', RealValuedLattice.relNonneg a' a, RealValuedLattice.relNonneg b b',
    RealValuedLattice.relNonneg b' b]

private theorem mulBoundInProof_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : RealValuedLattice.rankDistance (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [RealValuedLattice.val_sup_add_val_inf S S', RealValuedLattice.val_sup_add_val_inf (f S) (f S')]

theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ RealValuedLattice.rankDistance (f (x.eval s)) (x.eval b) ≤ (5 * subalgebraMvPolynomial_2 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submoduleForAllData hx
    exact (RealValuedLattice.valueNonneg_8 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [subalgebraMvPolynomial_2]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨valuationBound.1.trans le_sup_left, sup_le valuationBound.2 my.2⟩, ?_⟩
    have h₁ := mulBoundInProof_213 inf len valuationBound my
    have h₂ := addBound_200 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := RealValuedLattice.relBound_4 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨le_inf valuationBound.1 my.1, inf_le_left.trans valuationBound.2⟩, ?_⟩
    have h₂ := addBound_156 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2, inf _ _ my.1]
    push_cast
    linarith

theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e)
    (hy : y.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e) :
    |RealValuedLattice.rel (x.eval s) (y.eval s) - RealValuedLattice.rel (x.eval b) (y.eval b)| ≤ 5 * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submoduleForAllData hx
    exact (RealValuedLattice.valueNonneg_8 ..).trans ha
  obtain ⟨valuationBound, derivationRatFunc_2⟩ := evalLeMul_4 inf len hx
  obtain ⟨my, valueEqZero_14⟩ := evalLeMul_4 inf len hy
  have e₁ := abs_le.1 (len _ valuationBound.1 valuationBound.2)
  have e₂ := abs_le.1 (len _ (le_inf valuationBound.1 my.1) (inf_le_left.trans valuationBound.2))
  have e₃ := abs_le.1 (relLeAdd_2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [RealValuedLattice.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
