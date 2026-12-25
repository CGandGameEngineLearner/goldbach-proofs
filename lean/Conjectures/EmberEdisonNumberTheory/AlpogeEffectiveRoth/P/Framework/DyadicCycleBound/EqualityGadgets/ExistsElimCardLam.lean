module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.LoadState
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.EquivEqCard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma cardIdentity_57 (G₁ G : Type) [Fintype G₁] [Fintype G] : card (elimCard G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [elimCard_3]
  ring

private lemma cardGtEquivPerm {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {oneLeMulOfOneLeOfOneLe s : ℕ}
    {π' : D → Equiv.Perm X'} (h : SubmoduleFinrankBoundCondition_2 oneLeMulOfOneLeOfOneLe s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (hpmImpl : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : SubmoduleFinrankBoundCondition_2 (card H * oneLeMulOfOneLeOfOneLe) s fun q => equivPerm_3 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hCommState_2
  · have mem : ∀ u, pm q u ∈ subgroupEquiv_3 e := fun u => by
      rcases hpmImpl q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v hvImpl using fun u => addIdentity_146.1 (mem u)
    exact addIdentity_146.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [hvImpl]⟩

private lemma mulLeLam_9 {x d h c t lam : ℕ} {g y Ψ toAffinePoint_50 Φ toExtInProof : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ toExtInProof)
    (hy0 : 0 ≤ y) (hy : y ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hMulLeLam : g * toAffinePoint_50 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * toAffinePoint_50 ≤ (192 * lam + 24) * Φ + t * toExtInProof ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ toExtInProof := hy0.trans hy
  calc x * (3 * g) * toAffinePoint_50 = 3 * x * (g * toAffinePoint_50) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * toExtInProof + c * toExtInProof) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * toExtInProof) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (toExtInProof * toExtInProof) := by gcongr
    _ = (192 * lam + 24) * Φ + t * toExtInProof ^ 2 := by ring

lemma existsElimCardLam (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zMod k) {f₁ : G₁ → Equiv.Perm (zMod k)}
    {fl : G → Equiv.Perm (zMod k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (hR : submoduleResidueField f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, OrderReductionHypothesesSubmodule hyp D (elimCard G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := equivEqCard D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (zMod k), fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy injRingHom sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtIdentity⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mulLtPow (by omega))
  have hXB : card X ≤ B := by exact_mod_cast hCommState.trans sd.nodes
  have inlInProof_11 := sd.inlLeCard h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast inlInProof_11.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, elimCardEquiv, toAffinePoint_50, hpmImpl, state', hStateLift⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.addStrictBound_2 (by omega)) (contDiffAtIdentity.trans hΦ)
    sd.indexBound (sd.mulBoundInProof_59 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have hCardEqPow_3 : card (zMod k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, hCommState_2, comm⟩ := cardGtEquivPerm sym' ε elimCardEquiv hpmImpl
  refine ⟨X, _, ‹_›, _, toAffinePoint_50, by rwa [one_mul], ⟨Y, _, e, hCommState_2.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [cardIdentity_57]
  push_cast
  exact mulLeLam_9 state.valueNonneg_3 (hCardEqPow_3 ▸ hk) hCommState (by positivity) inlInProof_11 contDiffAtIdentity hc hStateLift

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
