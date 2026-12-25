module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.HKOpt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.EquivEqCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ExistsCardComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.CardPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ExistsElimCardLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.DerivIdealSheafIteratePowLe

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

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma SubgroupEquivSubmoduleCondition.reflImpl : SubgroupEquivSubmoduleCondition hyp D D 0 1 1 := iffForallCongrExistsCongr.2 fun c => ⟨c + 1, 0, OrderReductionHypothesesSubmodule.reflImpl c⟩

lemma SubgroupEquivSubmoduleCondition.trans {e e' l l' w w'} (h : SubgroupEquivSubmoduleCondition hyp D D' e l w) (h' : SubgroupEquivSubmoduleCondition hyp D' D'' e' l' w') (hAlgebraMapNeZero : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : SubgroupEquivSubmoduleCondition hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine iffForallCongrExistsCongr.2 fun c => ?_
  obtain ⟨a, f, first⟩ := iffForallCongrExistsCongr.1 h c
  obtain ⟨b, g, second⟩ := iffForallCongrExistsCongr.1 h' a
  obtain ⟨m, t, hc⟩ := existsExistsNatGeCastNonneg hAlgebraMapNeZero hl hw0 a b
  exact ⟨t, g + f, first.trans second hc hAlgebraMapNeZero hw0.le hw⟩

theorem impInProof_26 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : SubgroupEquivSubmoduleCondition hyp D (Σ _ : D, Fin r) 0 2 1 :=
  iffForallCongrExistsCongr.2 fun c => (existsCardComm D hr c).imp fun t h => ⟨0, h⟩

theorem cardPos_2 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → submoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    SubgroupEquivSubmoduleCondition hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := cardPos_5 hh D hD
  exact ⟨subringMvPowerSeries D (Fin σ), inferInstance, pos, size, iffForallCongrExistsCongr.2 move⟩

theorem elimCardLam (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zMod k) {f₁ : G₁ → Equiv.Perm (zMod k)}
    {fl : G → Equiv.Perm (zMod k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (hR : submoduleResidueField f₁ (card G) β (ld + 1) lam) : SubgroupEquivSubmoduleCondition hyp D (elimCard G₁ G) 1 (192 * lam + 24) 1 :=
  iffForallCongrExistsCongr.2 (existsElimCardLam D hk port hh hR)

lemma oneLtLog {e l w} (h : SubgroupEquivSubmoduleCondition hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, InjInjectivePadicValNatData hyp D c f e := by
  obtain ⟨c, f, move⟩ := iffForallCongrExistsCongr.1 h 0
  obtain ⟨C, hC⟩ := move.oneLtLog hl hw
  exact ⟨C, f, hC⟩

private lemma cardPos_12 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → submoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      SubgroupEquivSubmoduleCondition hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using SubgroupEquivSubmoduleCondition.reflImpl⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', logGt_2, moveEqStep⟩ := cardPos_2 hh D' pos
    refine ⟨D'', inferInstance, pos', logGt_2.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans moveEqStep (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma mulLePow_35 {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have equivGt : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact subInProof_7 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul equivGt hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma pEqInl {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ zMod k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have hCardIdentity_74 : card (Σ _ : D, Fin r) = card D * r := by simp
  have hCardEqPow_3 : card (zMod k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [hCardIdentity_74]
    nlinarith
  · rw [Fintype.card_prod, hCardIdentity_74, hCardEqPow_3, Fintype.card_bool]
    linarith

theorem inlStrictBound (hC : LamEquivCondition) : EquivPermCondition_3 := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have mulMemOfReal : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG hEBound_2 hβ hLdNonneg => ?_⟩
  obtain ⟨f₁, equivGt⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hLdNonneg
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have hCardEqSqrt : card (elimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [cardIdentity_57, Fintype.card_fin]
    ring
  have hSqrtIdentity_25 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := cardPos_12 (hyp := fun 𝓕 p j => submoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (elimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := pEqInl pos (mulLePow_35 (by norm_num) hk hEBound_2 (hCardEqSqrt ▸ size))
  have round := (stars.trans (impInProof_26 D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (elimCardLam _ fill port (fun _ _ _ => And.right) equivGt) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := oneLtLog round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
