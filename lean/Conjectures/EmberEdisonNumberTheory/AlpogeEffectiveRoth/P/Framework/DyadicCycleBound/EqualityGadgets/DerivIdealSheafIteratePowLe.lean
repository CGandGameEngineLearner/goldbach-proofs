module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

structure ResetLoadData (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ResetLoadData
variable {c q C : ℕ} (h : ResetLoadData c q C)
include h

lemma derivIdealSheafIterate_pow_le : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma sqrtLePow_5 : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma qLeC : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.derivIdealSheafIterate_pow_le
  omega
lemma add_memInProof : c + 8 ≤ C := by
  have := h.reset
  have := h.qLeC
  omega
lemma powPos_8 (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.add_memInProof)

lemma cardInlLeCard (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.add_memInProof]

lemma finsuppLeCard (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.sqrtLePow_5

lemma powBoundInProof_196 {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := powBoundInProof_46 h.qLeC
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.derivIdealSheafIterate_pow_le

lemma rangePolynomialIdentityLe {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) : Γ.logHeightLeFinrank_2 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (powBoundLe hq).trans ((Nat.le_add_right _ _).trans (h.powBoundInProof_196 Γ))

end ResetLoadData

structure LoadNodesIndexLoadData_2 (𝒜 : SubmoduleFinAttributeCandData) (C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (x : ℝ) : Prop where
  hAddBound_13 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  mapsToMemRep : C ^ I * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  inlInProof_11 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace LoadNodesIndexLoadData_2
variable {𝒜 : SubmoduleFinAttributeCandData} {c q C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {x : ℝ} (hc : ResetLoadData c q C)
  (sd : LoadNodesIndexLoadData_2 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x)
include hc sd

omit sd in
lemma finiteDimensionalEqFinrank_2 (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.finsuppLeCard B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma powBoundInProof_531 : C ^ I * (c * oneLeMulOfOneLeOfOneLe) ≤ C ^ (I + 1) * oneLeMulOfOneLeOfOneLe := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.add_memInProof

lemma powBoundInProof_918 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.cardInlLeCard K)

lemma move (s' : ℕ) : LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.powPos_8 I)
    have := sd.powBoundInProof_918 hc
    omega
  mapsToMemRep := ((Nat.le_mul_of_pos_left _ (hc.powPos_8 I)).trans (powBoundInProof_531 hc)).trans_lt
    (sd.mapsToMemRep.trans_le (subInProof_7 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((finiteDimensionalEqFinrank_2 hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.logHeightLeFinrank_2 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.finsuppLeCard B) (hc.rangePolynomialIdentityLe _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.add_memInProof, by omega]
      _ ≤ 𝒜.nb := sd.size
  inlInProof_11 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.inlInProof_11
    exact ((Nat.le_add_right _ _).trans hc.add_memInProof).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma polynomialIdentity_2 : LoadNodesIndexLoadData_2 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * oneLeMulOfOneLeOfOneLe) s B (x / 2) where
  hAddBound_13 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.hAddBound_13
  load := powBoundInProof_918 (𝒜 := 𝒜) hc sd
  mapsToMemRep := (powBoundInProof_531 hc).trans_lt sd.mapsToMemRep
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.inlInProof_11
    linarith [sd.nodes]
  index := (finiteDimensionalEqFinrank_2 hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.powBoundInProof_196 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  inlInProof_11 := by
    have inlInProof_11 := sd.inlInProof_11
    push_cast at inlInProof_11 ⊢
    rw [pow_succ] at inlInProof_11
    linarith

end LoadNodesIndexLoadData_2

private lemma powBoundInProof_535 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma OrderReductionHypothesesSubmodule.inlBound {c q C e f I : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetLoadData c q C) {𝒜 : SubmoduleFinAttributeCandData} {nR N K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {x : ℝ} (ok : 𝒜.SubringLamCondition) (hy : 𝒜.OrderReductionHypotheses hyp)
    (sd : LoadNodesIndexLoadData_2 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x) (H : submoduleInProof_10 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + s' + f) x (((c + 8) * x) ^ 2)) :
    submoduleInProof_10 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * oneLeMulOfOneLeOfOneLe) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.valueNonneg_108
  have hAddBound_13 : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.hAddBound_13
  have sqrtLeAdd : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have existsMatrixFull := h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x _ ok hy hAddBound_13 (sd.move hc s') sqrtLeAdd H
  exact (existsMatrixFull.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (powBoundInProof_535 hl)

lemma OrderReductionHypothesesSubmodule.inlStrictBound {c q C e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetLoadData c q C) (I : ℕ) : ∀ (𝒜 : SubmoduleFinAttributeCandData) (nR N K oneLeMulOfOneLeOfOneLe s B k' : ℕ) (x : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp →
    k' = 𝒜.k + e * I → LoadNodesIndexLoadData_2 𝒜 C e I nR K oneLeMulOfOneLeOfOneLe s B x → submoduleInProof_10 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : RealDepData (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      submoduleInProof_10 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * oneLeMulOfOneLeOfOneLe) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.polynomialIdentity_2 hc)
      (h.inlBound hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (LoadNodesIndexLoadData_2.finiteDimensionalEqFinrank_2 hc _) ?_ le_rfl (LoadNodesIndexLoadData_2.powBoundInProof_531 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.powBoundInProof_196 _)
    · simpa only [mul_one] using LoadNodesIndexLoadData_2.finiteDimensionalEqFinrank_2 (nR := N) (I := I) (B := B) hc 1

lemma OrderReductionHypothesesSubmodule.oneLtLog {c e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, InjInjectivePadicValNatData hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ResetLoadData c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B ok hy hAddBound_13 load mapsToMemRep index size inlInProof_11 H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.inlStrictBound hl hw hc I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B _ B ok hy rfl
    ⟨hAddBound_13, load, mapsToMemRep, le_rfl, index, size, Nat.cast_le.2 inlInProof_11⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_memInProof

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
