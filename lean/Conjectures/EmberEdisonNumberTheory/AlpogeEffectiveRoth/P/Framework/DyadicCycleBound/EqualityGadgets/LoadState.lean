module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma submoduleInProof_10.mono {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ c' valuationSubringInProof_125 N' K' hPowIdentity_181 hDerivInProof Φ'} (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hc : c ≤ c')
    (hR : nR ≤ valuationSubringInProof_125) (hN : N ≤ N') (hK : K ≤ K') (hY : oneLeMulOfOneLeOfOneLe ≤ hPowIdentity_181) (hX : toExtInProof ≤ hDerivInProof) (hΦ : Φ ≤ Φ') :
    submoduleInProof_10 𝒜 c' D valuationSubringInProof_125 N' K' hPowIdentity_181 s hDerivInProof Φ' := by
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommState_2, comm⟩, state, contDiffAtIdentity⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState.trans hX, ⟨Y, _, e, hCommState_2.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    contDiffAtIdentity.trans hΦ⟩

lemma submoduleInProof_10.valueNonneg_108 {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) : 0 ≤ toExtInProof := by
  obtain ⟨X, _, _, _, _, hCommState, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) hCommState

lemma submoduleInProof_10.up {𝒜 c q nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    submoduleInProof_10 (𝒜.up q) 0 D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ := by
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtIdentity⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState, sym, state.up hK hq, contDiffAtIdentity⟩

lemma SubmoduleFinAttributeCandData.addIdentity_296 (𝒜 : SubmoduleFinAttributeCandData) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [SubmoduleFinAttributeCandData.next, Nat.add_assoc]

structure LoadNodesIndexLoadData (𝒜 : SubmoduleFinAttributeCandData) (c nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (toExtInProof : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  mapsToMemRep : c * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : toExtInProof ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb
  inlInProof_11 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof

def OrderReductionHypothesesSubmodule (hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : SubmoduleFinAttributeCandData) nR N K oneLeMulOfOneLeOfOneLe s (B : ℕ) (toExtInProof Φ : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    LoadNodesIndexLoadData 𝒜 c' nR K oneLeMulOfOneLeOfOneLe s B toExtInProof → Φ ≤ B ^ 2 → submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe (s + f) toExtInProof Φ →
    submoduleInProof_10 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * oneLeMulOfOneLeOfOneLe) s (w * toExtInProof) (l * Φ + c' * toExtInProof ^ 2)

lemma iffForallCongrExistsCongr {e l w} : SubgroupEquivSubmoduleCondition hyp D D' e l w ↔ ∀ c, ∃ c' f, OrderReductionHypothesesSubmodule hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd.load sd.mapsToMemRep sd.nodes hΦ sd.index sd.size sd.inlInProof_11
  · intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk h1 h2 h3 hΦ h4 h5 h6Impl
    exact h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk ⟨h1, h2, h3, h4, h5, h6Impl⟩ hΦ

namespace LoadNodesIndexLoadData
variable {𝒜 : SubmoduleFinAttributeCandData} {t c nR K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {toExtInProof : ℝ}

lemma addStrictBound_2 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mulLtPow (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * oneLeMulOfOneLeOfOneLe < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.mapsToMemRep

lemma indexBound (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma mulBoundInProof_59 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (powBoundLe hc)).trans h.size

lemma mulBoundInProof_178 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.inlInProof_11

lemma inlLeCard (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ toExtInProof := by
  simpa using h.mulBoundInProof_178 ht

lemma mono (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) (hs : s ≤ s') : LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe s' B toExtInProof where
  load := h.addStrictBound_2 hc
  mapsToMemRep := (h.mulLtPow hc).trans_le (subInProof_7 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.mulBoundInProof_59 (by gcongr) hc
  inlInProof_11 := h.mulBoundInProof_178 hc

end LoadNodesIndexLoadData

structure OneLeMvPolynomialLoadLoadData (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  sqrtLeAdd : l + a ≤ m
  mvPolynomialInProof_4 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  contDiffAtIdentity : a * m + b ≤ t
  inlInProof_11 : b ≤ w * t

lemma existsExistsNatGeCastNonneg {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, OneLeMvPolynomialLoadLoadData l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace OneLeMvPolynomialLoadLoadData
variable {l l' w : ℝ} {a b m t : ℕ} (h : OneLeMvPolynomialLoadLoadData l l' w a b m t)
include h

lemma cardInlLeCard (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma mulBoundInProof_243 (oneLeMulOfOneLeOfOneLe : ℕ) : b * (a * oneLeMulOfOneLeOfOneLe) ≤ t * oneLeMulOfOneLeOfOneLe := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma finsuppLeCard (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma indexBound (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.finsuppLeCard B)) _

lemma resultantIffRoots {𝒜 : SubmoduleFinAttributeCandData} {nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {toExtInProof : ℝ} (sd : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    LoadNodesIndexLoadData (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * oneLeMulOfOneLeOfOneLe) s (m * B) (w * toExtInProof) where
  load := (h.cardInlLeCard K).trans_lt sd.load
  mapsToMemRep := (h.mulBoundInProof_243 oneLeMulOfOneLeOfOneLe).trans_lt sd.mapsToMemRep
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.indexBound nR B 𝒜.z).trans sd.index
  size := sd.mulBoundInProof_59 ((Nat.le_add_left _ _).trans (h.finsuppLeCard B)) ((Nat.le_add_left _ _).trans h.load)
  inlInProof_11 := by
    have inlInProof_11 := sd.inlInProof_11
    push_cast at inlInProof_11 ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.inlInProof_11 (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * toExtInProof := mul_le_mul_of_nonneg_left inlInProof_11 hw0

lemma sqrtLePow_5 {B : ℕ} {toExtInProof Φ : ℝ} (hl : 0 ≤ l) (hClosedBallMembership : 0 ≤ toExtInProof) (hX : toExtInProof ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * toExtInProof ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * toExtInProof ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.sqrtLeAdd.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma powBoundInProof_584 {toExtInProof Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    l' * (l * Φ + a * toExtInProof ^ 2) + b * (w * toExtInProof) ^ 2 ≤ l' * l * Φ + t * toExtInProof ^ 2 := by
  have hValuationIdentity_7 : w * toExtInProof ≤ toExtInProof := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.contDiffAtIdentity
  calc l' * (l * Φ + a * toExtInProof ^ 2) + b * (w * toExtInProof) ^ 2 = l' * l * Φ + (a * l' * toExtInProof ^ 2 + b * (w * toExtInProof) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * toExtInProof ^ 2 + b * toExtInProof ^ 2) := by gcongr; exact h.mvPolynomialInProof_4
    _ = l' * l * Φ + (a * m + b) * toExtInProof ^ 2 := by ring
    _ ≤ l' * l * Φ + t * toExtInProof ^ 2 := by gcongr

end OneLeMvPolynomialLoadLoadData

lemma OrderReductionHypothesesSubmodule.reflImpl (c : ℕ) : OrderReductionHypothesesSubmodule hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma OrderReductionHypothesesSubmodule.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D' e l w c a f)
    (h' : OrderReductionHypothesesSubmodule hyp D' D'' e' l' w' a b g) (hc : OneLeMvPolynomialLoadLoadData l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : OrderReductionHypothesesSubmodule hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd hΦ H
  have hX := H.valueNonneg_108
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + g) B toExtInProof Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.resultantIffRoots sd e hw0 hw hX) (hc.sqrtLePow_5 hl hX sd.nodes hΦ) first
  rw [SubmoduleFinAttributeCandData.addIdentity_296] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.indexBound ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.finsuppLeCard B) _)) (hc.cardInlLeCard K) (hc.mulBoundInProof_243 oneLeMulOfOneLeOfOneLe)
    (mul_assoc ..).ge (hc.powBoundInProof_584 hw0 hw hX)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
