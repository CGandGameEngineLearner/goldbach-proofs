module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.HaCastNeZeroEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open HsNeIffTheory ArbitraryCatTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem LocalImpl.move {x : PartitionPath BinaryIndex} (hx : LocalImpl I E x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    LocalImpl I E (x.move g) := localMove hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem cardBound_173 {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupInl φ s' I j ≤ sSupInl φ s I j + c) :
    cardSSup φ s' I j L ≤ cardSSup φ s I j L + Fintype.card ρ * c := by
  rw [cardSSup, cardSSup, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem isEmptyOrNonemptyEq {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupInl φ s' I j = sSupInl φ s I j) :
    cardSSup φ s' I j L = cardSSup φ s I j L := by
  rw [cardSSup, cardSSup, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem cardIdentity_80 [Nonempty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (L : ℝ) : sSupInl φ s I j =
    cardSSup φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j) := by
  rw [cardSSup, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FlatVleftIntegralUltrafilterData F I E)

private theorem FlatVleftIntegralUltrafilterData.valueEqZero_641 [IsEmpty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : Φ.q s = 0 :=
  aEqB_28 (Φ.tendstoGtUltrafilter hs) tendsto_const_nhds (.of_forall fun _ => by simp [cardSSup])

private theorem FlatVleftIntegralUltrafilterData.addIdentity_542 {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.directSum s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.valueEqZero_641 hs, zero_add]
    refine aEqB_28 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs')) (Φ.tendstoGtUltrafilter hs')
      ((valuePos_37 #I).mono fun p hp => isEmptyOrNonemptyEq (by simp) fun _ => ?_)
    rw [← castEqInrInjectiveEq _ s (valueNeZero_123 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.valueEqZero_641 hs', add_zero]
    refine aEqB_28 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs')) (Φ.tendstoGtUltrafilter hs)
      ((valuePos_37 #I).mono fun p hp => isEmptyOrNonemptyEq (by simp) fun _ => ?_)
    rw [← castEqInlInjectiveEq _ s' (valueNeZero_123 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace FlatVleftIntegralUltrafilterData
variable (Φ : FlatVleftIntegralUltrafilterData F I E)

theorem hsCard : MatrixIsAdmissibleCondition I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' hvImpl hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.valueEqZero_641 hs').trans (Φ.valueEqZero_641 hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := mulBoundInProof_80 Φ (ePosInProof_3 hs)
  refine aLeB_16 (Φ.tendstoGtUltrafilter hs') (Φ.tendstoGtUltrafilter hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((valuePos_37 #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine cardBound_173 hc fun _ => (logBound_144 _ p q hvImpl hq (valueNeZero_123 hs) (valueNeZero_123 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem hsLeOfTendstoOfTendsto : MatrixIsAdmissibleCondition_2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := isAdmissibleInProof_3 hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendstoGtUltrafilter hsum) (Φ.tendstoGtUltrafilter hu)
    (((valuePos_37 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using cardBound_173 (c := 0) rfl fun _ =>
    (inlInrSumSumTypeLe (Φ.Φ p) s u s' (valueNeZero_123 hsum) hp.2).trans_eq (add_zero _).symm

theorem hsMove : EquivPermCondition_6 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.mapLabels (PartitionPath.move g)).IsAdmissible (LocalImpl I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine aEqB_28 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hm hs')) (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs'))
    ((valuePos_37 #I).mono fun p hp => isEmptyOrNonemptyEq rfl fun hρ => moveIdentity_21 _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (valueNeZero_123 hs), .inr (valueNeZero_123 hs')]

theorem matrixGt_4 : IsAdmissibleLocalCondition_3 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.addIdentity_542 hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := addBound_218 Φ (ePosInProof_3 hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine aLeB_16 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs')) ((Φ.tendstoGtUltrafilter hs).add (Φ.tendstoGtUltrafilter hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [valuePos_37 #I, hK, hK', tendstoGtFilter.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have hL0Impl : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := expBound_66 (Φ.Φ p) (valueNeZero_123 hs) (valueNeZero_123 hs') hp.2 (hL0Impl.trans_le hG)
  rw [cardIdentity_80 _ s _ p.1, cardIdentity_80 _ s' _ p.1] at h
  have h3 := logBound_178 hL0Impl hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [cardSSup, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem leAntisymmMatrixGt : IsAdmissibleLocalCondition_4 I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.matrixGt_4 s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.addIdentity_542 hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := addBound_218 Φ (ePosInProof_3 hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendstoGtUltrafilter hs).const_mul 2) (Φ.tendstoGtUltrafilter (isAdmissibleInProof_3 hs hs))
    (((valuePos_37 #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := univIdentity_17 (Φ.Φ p) (valueNeZero_123 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [sSupInl, sSupInl, univIdentity_21 Φ hp.1] at h
  simp only [cardSSup, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem hsMono {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : IsAdmissibleLocalCondition_5 I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact aEqB_28 (Φ.tendstoGtUltrafilter hs') (Φ.tendstoGtUltrafilter hs) ((valuePos_37 #I).mono fun p hp =>
    isEmptyOrNonemptyEq rfl fun _ => haCastNeZeroEq _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (valueNeZero_123 hs)
      (valueNeZero_123 hs') hp.2)

end FlatVleftIntegralUltrafilterData
end ArithmeticProofFramework.FlatRealization
