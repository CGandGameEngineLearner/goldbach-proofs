module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.AevalIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ToXAcc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def RowSideCondition [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) : Prop := ∃ A : IsCompactIsOpenCondition (submoduleInProof_6 l), SubmoduleElimCondition_3 D j p A ∧
  ∀ row st side, submoduleBinaryPolynomial s (A row st side) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A row st side a) ∧ idealEqLog D (A row st side a) ≤ 2 ^ (2 * s)
def SubmoduleCondition_16 [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : LogHeightCondition (submoduleInProof_6 l) H G β ld, ElimCardCardCondition D j p fl (· + q) A ∧
  ∀ st v, submoduleBinaryPolynomial s (A st v) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A st v a) ∧ idealEqLog D (A st v a) ≤ 2 ^ (2 * s)

theorem sideInProof [Val] {D j l s : ℕ} {p : AddMonoidAlgebraData} (h : arithmeticAbelianHeights_3 D j p 4 (2 ^ l) s) :
    RowSideCondition D j p l (1000 * (s + 2 ^ l)) := existsRowSide h

def ValEquivCondition {k d : ℕ} (g : Fin d → zMod k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.SrcCompatAevalIffTgtData j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → SubmoduleCondition_16 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩ l
      (K * 2 ^ l * logLeNatAbs (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem existsUnfoldAddMul (h : SubmoduleSpanCondition_8) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → zMod k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, hLdNonneg, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := FailCompTheory.cardLeSqrt_3 b
  let K := FailCompTheory.toXInProof (2 ^ k) d β ld
  have hK : 0 < K := by dsimp [K, FailCompTheory.toXInProof]; omega
  have hβpos : 0 < β := hd.trans_le hβ
  refine ⟨k, hk, d, g, β, ld, hd, hν, hβpos, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * K, b, K, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega : 0 < C + b)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * K, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  have hmodel := h C C' n hC h1 (h2 n₀ (by omega))
  have hnK : 2 * K ≤ n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (C + C') ^ 3)).trans
      (h2 (2 * K) (by omega))
  have hbound := h₁ (C + C') n (by omega) (h2 n₁ (by omega))
  let ft : Fintype (Fin k → NumberFieldLamCondition) :=
    @Pi.instFintype (Fin k) (fun _ => NumberFieldLamCondition)
      (instDecidableEqFin k) (Fin.fintype k) (fun _ => ZMod.fintype 2)
  let eq : DecidableEq (Fin k → NumberFieldLamCondition) :=
    @Fintype.decidablePiFintype (Fin k) (fun _ => NumberFieldLamCondition)
      (fun _ => ZMod.decidableEq 2) (Fin.fintype k)
  have hStep := FailCompTheory.submoduleLePow_5
    (k := k) (d := d) (β := β) (ld := ld) (b := b)
    (K := K) (C := C) (C' := C') (n := n) (J := (C + C' + b) * n) (g := g)
    (dec := fun π x => @Fintype.decidableForallFintype
      (Fin k → NumberFieldLamCondition) (fun v => (x v).2 = (x (π v)).1)
      (fun v => instDecidableEqFin _ (x v).2 (x (π v)).1) ft)
    (i2Impl := eq)
    (i3Impl := @instFintypeProd (Fin k → NumberFieldLamCondition) (Fin d) ft (Fin.fintype d))
    (i4Impl := @instDecidableEqProd (Fin k → NumberFieldLamCondition) (Fin d)
      eq (instDecidableEqFin d))
    hd hβpos hg
  obtain ⟨φ, hφ, hcompare⟩ := hStep hmodel
    (show FailCompTheory.toXInProof (2 ^ k) d β ld ≤ K from le_rfl) hC hC' hnK hbound
  refine ⟨φ, ?_⟩
  unfold ValEquivCondition SubmoduleCondition_16
  exact ⟨hφ, hcompare⟩


lemma RowSideCondition.mono [Val] {D j l s s' : ℕ} {p p' : AddMonoidAlgebraData} (h : RowSideCondition D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : RowSideCondition D j p' l s' := by
  obtain ⟨A, ⟨ψ, triImpl, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (triImpl x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨submoduleInProof_27 (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma SubmoduleCondition_16.mono [Val] {D j l s s' β ld : ℕ} {p p' : AddMonoidAlgebraData} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : SubmoduleCondition_16 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : SubmoduleCondition_16 D j p' l s' fl β ld := fun q => by
  obtain ⟨A, triImpl, hA⟩ := h q
  exact ⟨A, fun x => (triImpl x).mono h1 h2 h3 h4, fun st v => ⟨submoduleInProof_27 (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
