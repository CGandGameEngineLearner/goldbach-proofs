module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.IsSaturated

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
attribute [local instance] Val.aevalEqZero_2
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma idealMvPowerSeries.cardGtSum_4 (h : idealMvPowerSeries M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    idealMvPowerSeries (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuationLeOne _ (∑ j, f j (ν ω) fun b => ω (r j b)), normedFieldEqNorm, by simp,
    fun ω => (kIdentity (hw _ _)).symm, ?_⟩
  have rangeBiUnion := submoduleGt fun j : ι => submoduleCard_3 (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => CompCondition.existsArithmeticAbelianHeights _)
    fun u => adjoinEqTop (normedFieldEqNorm (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := submoduleInProof_4.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (submoduleGt_5 hμ (Sum.map Sum.inl id))
    (submoduleGt_13 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => normedFieldEqNorm (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) rangeBiUnion
      (submoduleGtSum (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _))
  refine submoduleInProof_40 (submoduleInProof_27 k ?_) fun x => propextExactsEq ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ kIdentity (hw _ _), aIdentity_2⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z}

lemma MonoCondition.cardGt_12 (h : MonoCondition Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : subringInProof_5 z c' ι) :
    MonoCondition Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := powBoundInProof_46 (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (castMatrix_2 (aLePow_3 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (idealMvPowerSeries.cardGtSum_4 h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (powBoundInProof_46 (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (addBound_80 le_rfl ((castMatrix_2 (castMatrix_2 (castMatrix_2 (aLePow_3 400) (addLePow_4 hι (powBoundInProof_46 (c := 0) le_rfl))) (castMatrix_2 hB le_rfl)) k').trans
      powBoundInProof_79)).trans (powBoundLe (by omega))

lemma MonoCondition.cardGt_9 (r : B → R) : MonoCondition Γ (card B * 414 + 412) fun ω b => ω (r b) := MonoCondition.productSubmodules fun b => MonoCondition.subInProof_8 (r b)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
