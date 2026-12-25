module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ExistsMatrixIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

lemma detIdentityLtSum (m l : ℕ) : Nonempty (zMod m × zMod l ≃+ zMod (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (zMod m × zMod l) (zMod (m + l)) (by simp)).toAddEquiv⟩

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData}
lemma frameFlat_2 (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat 1 (1 + k.e * P.I₁) P.logCondition_3 :=
  ⟨le_rfl, by simpa [PowBoundAddBoundLamSqLeData.frameInProof] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [PowBoundAddBoundLamSqLeData.frameInProof]; rw [if_neg (by omega), if_pos b']⟩
lemma frameFlat_3 (h : IdealIndRenameBindData k k4 P) : (P.frameInProof k).Flat (P.i₁ k) (P.frameFrame k) P.logCondition_2 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold PowBoundAddBoundLamSqLeData.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [PowBoundAddBoundLamSqLeData.frameInProof]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold PowBoundAddBoundLamSqLeData.i₁; omega
    simp only [PowBoundAddBoundLamSqLeData.frameInProof]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma frameFlat_4 (r) : (P.frameInProof k).Flat (P.frameFrame k + 1) r P.h := by
  have : P.i₁ k ≤ P.frameFrame k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [PowBoundAddBoundLamSqLeData.frameInProof] <;> split_ifs <;> omega

lemma boxFrame (h : IdealIndRenameBindData k k4 P) (X : ValFrameCondition_3 k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃) (hK : 0 < k4.K) {φ}
    (hφ : ValCondition_2 (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) (h2 : card J₂ ≤ P.W₀ + P.submoduleInProof_29)
    (h3 : card Kv ≤ P.lamSubmodule k) (i) (hi : P.frameFrame k + 1 ≤ i) (hr : i + (P.powBoundCastInjective k k4).epImpl ≤ P.r k k4) :
    @Box _ _ (P.VsImpl k k4 φ) (P.frameInProof k) P.h i (P.powBoundCastInjective k k4) _ (both
      (submoduleInProof_93 (T := P.T) (J := J₁) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := zMod (P.l + 1)))
      (both (submoduleInProof_93 (J := J₂) (submoduleSubmonoidEnd := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (submoduleInProof_148 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2)) (Kv := Fin 2)))) := by
  let _ := P.VsImpl k k4 φ
  have env : FrameFlatCondition (P.VsImpl k k4 φ) (P.frameInProof k) k4.x k4.C P.T P.h (P.frameFrame k + 1) (P.r k k4) P.v₀ k4.K P.n :=
    ⟨frameFlat_4 _, h.powBoundInProof_8, h.powerSeries, h.valuePos_6, h.powBoundAddBoundLe, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.valInProof_8 a b).mono Val.inlCastAddEmb, h.mulLePow_7, h.powBoundInProof_43, h.powBoundInProof_63, h.addBound_49⟩
  have e : (P.powBoundCastInjective k k4).epImpl = 3 * P.subringInProof + 0 + (3 * P.subringInProof + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J submoduleSubmonoidEnd Kv : Type} (x : zMod P.T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F), SignTypeExactsCondition (submoduleInProof_93 x) :=
    fun x => SignTypeExactsCondition.adjoinEqTop _
  have sc : ∀ x, SignTypeExactsCondition (submoduleInProof_148 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kkImpl))) (submoduleSubmonoidEnd := Fin (P.kkImpl - 2))
    (Kv := Fin 2) x) := fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _
  have b1Impl := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.subringInProof hi (by omega) rfl h.powBoundInProof_88 h.cardBound_24 h.powBoundInProof_93 h.mulBoundInProof_31 h.mulLePow_18
    J₁ (Fin P.T ⊕ Fin P.T) (zMod (P.l + 1)) h1 (by simp) (by simp)
  have b2Impl := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0)) _ (P.T + P.T) _ P.v P.subringInProof (by omega) (by omega) rfl h.powLeLamSubmodule h.submoduleBound_12
    h.lamSubmoduleBound h.mulBoundInProof_31 h.mulLePow_18 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have b3Impl := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.subringInProof + 0) + (3 * P.subringInProof + 0)) P.W₃ P.kkImpl P.kt P.z P.lam P.v (by omega)
    (by omega) h.logLamLe_2 h.powBoundInProof_106 h.logLamLe h.logLeLam h.logBound_56 h.powBoundInProof_111 h.powBoundInProof_103 h.mulBoundInProof_30 h.lamLePow (Fin P.W₃) (Fin (2 ^ (2 * P.kkImpl)))
    (Fin (P.kkImpl - 2)) (Fin 2) (by simp) (by simp) (by have := h.topSetoidLe; simp; omega)
  exact b1Impl.both (b2Impl.both b3Impl (sp (ι := Unit)) sc ((frameFlat_4 (P.r k k4)).intermediateFieldGt (by omega) (by omega) (by
    change _ + (3 * P.subringInProof + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((frameFlat_4 (P.r k k4)).intermediateFieldGt hi (by omega) hr)

lemma framePre (h : IdealIndRenameBindData k k4 P) (L : GenElimCondition k.a k.e k.K k.n₀) (X : ValFrameCondition_3 k4.x k4.C k4.C₂) (Y : ValFrameCondition k4.e' k4.x k4.C k4.C₃)
    (hK : 0 < k4.K) {φ} (hφ : ValCondition_2 (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {V₁ : Val} {E : (P.lstLst k → F) → submoduleInProof_3}
    (v1 : V₁.SubringLamCondition P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.matrixInProof_55 ≤ 2 * (k.e * P.I₁))
    (hE : @submoduleInProof_14 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @MidSubmonoidEndCondition (P.VsImpl k k4 φ) (P.frameInProof k) (P.matrixLst k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.frameFrame k + 1) (P.r k k4) (P.p k k4) := by
  obtain ⟨ε₂⟩ := detIdentityLtSum P.T₂ P.l₂
  have matrixIdentityEqToP : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.frameFrame k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold PowBoundAddBoundLamSqLeData.frameFrame; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, w1Impl, w2Impl, -, submoduleExpSym⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.Ci P.logCondition_4 P.subringInProof_24
    (k.a * P.I₂ + 1) P.γ₂ P.hAddIdentity (v1.mono le_rfl le_rfl (by omega)) h.i1Impl (v2 ▸ h.i2Impl) h.i3Impl h.i4Impl h.powBoundInProof_12 h.powDivisibility h.mulLePow_6 h.addBound_23 h.oneBound_24
    h.powBoundInProof_48 le_rfl (lt_of_le_of_lt (by rw [cardIdentity_33, v2]; gcongr) h.powStrictBound_4)
  have s1 := submoduleExpSym P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.lstLst k) ⟨P.frameInProof k, P.logCondition_2, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.linearIndependentInProof h.oneBound_20 h.cardBound_23 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.powBoundInProof_110) h.powBoundInProof_102 h.D1 rfl ((frameFlat_3 h).intermediateFieldGt (by omega) (by omega) (by omega))
    h.powBoundInProof_98 h.smallInProof h.cardLePow_8 h.powBoundInProof_119 _ (@MonoSubmoduleLocArgData.loc V₁ (@matrixInProof_12 V₁) _ _ _ _ hE)
  clear submoduleExpSym
  revert E'
  rw [v2]
  intro E' w1Impl w2Impl s1
  let _ := P.VsImpl k k4 φ
  have ofRealIdentity : card (zMod (P.T₂ + P.l₂) × P.lstLst k) = P.cardSubmodule k := by simp [PowBoundAddBoundLamSqLeData.cardSubmodule]
  have s2 := linearIndependentGt_4 (X := zMod (P.T₂ + P.l₂) × P.lstLst k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (ofRealIdentity ▸ h.linearIndependentLePow) h.powStrictBound_6 h.powBoundInProof_109
  have s3Impl := submoduleFrame_7 (T := P.T) (Q := Fin P.W₀) s2 w1Impl h.powerSeries (by simp) h.mulLeSubmodule (by simpa using h.submoduleBound_16) h.powBoundInProof_129
    (by simpa [PowBoundAddBoundLamSqLeData.linearIndependentCond] using h.mulLePow_23)
  have subringInProof_20 : card (Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleInProof_29 × Fin (P.linearIndependentInProof true)) = P.submoduleMvPolynomial := by simp [PowBoundAddBoundLamSqLeData.submoduleMvPolynomial, PowBoundAddBoundLamSqLeData.linearIndependentInProof]
  have s4Impl := submoduleFrame_4 (frameInProof := P.frameInProof k) (T := P.T) (W := P.W₃) (k := P.kkImpl)
    (J := Fin P.W₀ × Fin (P.linearIndependentInProof false) ⊕ Fin P.submoduleInProof_29 × Fin (P.linearIndependentInProof true))
    (c := P.c + (P.mvPolynomialInProof_9 k + (P.p₂ k).S) * 2 ^ P.T) w2Impl h.D0Impl h.d1 h.d2
    (fun i hi => (Val.valInProof_8 i.zero_le (by omega)).mono Val.inrNatAddEmb)
    (le_trans (by gcongr; omega) h.d3) (subringInProof_20 ▸ h.mulLePow) ((frameFlat_3 h).intermediateFieldGt (by omega) (by omega) (by omega)) (subringInProof_20 ▸ h.valuationIdentity_8)
  rw [ofRealIdentity, Fintype.card_fin] at s3Impl
  rw [subringInProof_20] at s4Impl
  have cardGt : submoduleInProof_22 (P.frameInProof k) (P.i₁ k + j * P.k₁ k) (P.c + P.mvPolynomialInProof_9 k * 2 ^ P.T) (P.p₂ k + P.p₃) (submoduleInProof_98 (J := P.TwoNegCondition) E) _ :=
    ((submoduleInProof_22.subringLinearMap (submoduleInProof_249 E)).trans ((((s3Impl.mono (q := P.p₂ k) h.mvPolynomialBound_8 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((s4Impl.both fun _ => SignTypeExactsCondition.adjoinEqTop _).mono (q := P.p₃) (by simp [PowBoundAddBoundLamSqLeData.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have synthInstanceCheckSynthOrder : submoduleInProof_22 (P.frameInProof k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.matrixLst k ε ψ cn).oneLeValuation (submoduleInProof_98 E)) _ :=
    (submoduleInProof_22.subringLinearMap (cardSubmodule_3 (P.matrixLst k ε ψ cn) _)).trans (cardGt.both fun _ => SignTypeExactsCondition.adjoinEqTop _)
  have e3Impl : (P.pre k).epImpl = P.k₁ k := Nat.zero_add _
  have := frameInProof_50 (h := P.h) (i₂ := P.frameFrame k + 1) (r := P.r k k4) synthInstanceCheckSynthOrder (fun x => (SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).mul
    (SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _))) (by omega) fun i a b =>
    boxFrame h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, ofRealIdentity]; rfl) i a b
  rwa [e3Impl] at this

end
end ArithmeticProofFramework.DyadicCycleBound
