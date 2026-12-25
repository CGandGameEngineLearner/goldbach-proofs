module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ElimCondCondition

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

namespace mvPowerSeries_6

@[reducible] def ackMembership {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, matrixInProof_55 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma submoduleLePow_15 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) → submoduleInProof_3}
    (G : Bool → (Fin 4 × addSubgroupInProof x w → F) → submoduleInProof_3) (h : ∀ c v y, idealEqLog D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    idealEqLog D (submoduleInProof_252 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → submoduleInProof_3) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, idealEqLog D (f j) ≤ 2 ^ b) →
      idealEqLog D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (sumBound_2 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, submoduleInProof_252, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (prodBound _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => valueNonneg _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem subalgebraEmbedding [V : Val] {E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] [Fintype subalgebraInProof_5]
    {S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y} {x w N i D a σ Z s s' : ℕ} {p : AddMonoidAlgebraData} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.SrcCompatAevalIffTgtData i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.SrcCompatAevalIffTgtData i φ → S.IntermediateFieldValMaskMaskData V i)
    (Q : addMonoidAlgebra → intermediateFieldInProof_6 → ℕ → Prop) (e : Bl × Y → addSubgroupInProof x w) (hw : 0 < w) (hq : card Bl * card subalgebraInProof_5 + N ≤ w)
    (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → subalgebraInProof_5 → F, S.IsAlgebraicSubringCondition (Q none) cd → wt (S.maskSubmodule cd none) ≤ N)
    (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (triImpl : ∀ X : Fin 4 × addSubgroupInProof x w → F, (∀ t, idealEqLog D (S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      ConstVarSaturationData D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r))) : arithmeticAbelianHeights_3 D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (Bl × subalgebraInProof_5 ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (ackMembership i φ).SubringLamCondition D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (ackMembership i φ).Le V := fun _ => hφ
  have fractionRingAlgebraMap : S.IntermediateFieldValMaskMaskData (ackMembership i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have pAImpl : ∀ c v, @submoduleInProof_14 (ackMembership i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @submoduleInProof_27 (ackMembership i φ) _ _ _ _ (MaskedFourVertexModel.submoduleCard_12 (V := ackMembership i φ) fractionRingAlgebraMap hw h1 h2 h3 h4 hσ c v) hs
  have morMvPolynomialGt : ∀ b, @submoduleInProof_14 (ackMembership i φ) _ s fun X : Fin 4 × addSubgroupInProof x w → F =>
      S.matrixNeNatAbs i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := ackMembership i φ
    refine submoduleInProof_27 (submoduleGtElim_2 (MaskedFourVertexModel.submoduleGt_23 (ι := Unit ⊕ Fin 4 × addSubgroupInProof x w) fractionRingAlgebraMap (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => CompCondition.existsArithmeticAbelianHeights _) 0) (le_trans ?_ hs)
    have a1 : (card intermediateFieldInProof_6 + 1) * Z * 1 ≤ (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card intermediateFieldInProof_6 + 2) h1
    rw [Fintype.card_prod Bl subalgebraInProof_5]
    nlinarith [Nat.zero_le (card intermediateFieldInProof_6 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have hFunctionValueBound := fun c v y => @submoduleInProof_14.filterLeB (ackMembership i φ) _ _ _ _ _ _ (pAImpl c v) ok y
  have realInProof_41 := fun b y => @submoduleInProof_14.filterLeB (ackMembership i φ) _ _ _ _ _ _ (morMvPolynomialGt b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.matrixNeNatAbs i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => submoduleInProof_27 ((pAImpl c v).lift' le) hs', fun b => submoduleInProof_27 ((morMvPolynomialGt b).lift' le) hs',
    fun c v y => ⟨@submoduleInProof_14.epImpl (ackMembership i φ) _ _ _ _ _ _ (pAImpl c v) ok y, (hFunctionValueBound c v y).trans up⟩, fun b y => (realInProof_41 b y).trans up,
    fun _ _ _ _ _ _ => MaskedFourVertexModel.cIdentity_7, fun _ _ _ => MaskedFourVertexModel.inrEqZero_2 hm, fun X => ?_⟩
  have key : submoduleInProof_252 (S.ring i (Q none) q e) (fun b X => S.matrixNeNatAbs i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [MaskedFourVertexModel.elimIdentity_36 hw hm hN X, rfl]
  rw [key]
  refine triImpl X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (submoduleLePow_15 _ hFunctionValueBound X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (realInProof_41 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma sqrtBound (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * logLeNatAbs w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [logLeNatAbs, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma logBound {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have n2Impl : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have toNNRealSubmodule : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have submoduleExpSym := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have submoduleInProof_20 := Nat.mul_le_mul_right m toNNRealSubmodule
  have k1Impl := Nat.div_mul_le_self w (12 * n)
  have k2Impl := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma addBound_315 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have c3Impl := Nat.mul_le_mul_left C h2
  have ofNatCond := Nat.mul_le_mul_left C' h2
  have ofNatCond_2 := Nat.mul_le_mul_right w hC
  have dvdRflAlg := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma addBound_385 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem specHC {x C C' β n b J K : ℕ} {B : FamElimInrDepNilData (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (hJImpl : card (BsImpl J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, ValCondition_2 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, smImpl, isUnitEqMul, matrixInProof_54⟩ := existsDenCof (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (BsImpl J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hJImpl)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → BsImpl J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.encodeBound_2 enc dec).finrankEqValuationIdentity (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [MaskedFourVertexModel.encodeBound_2]
      split_ifs
      exacts [matrixInProof_54 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := sqrtBound x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ addSubgroupInProof x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨finsuppStrictBound, submoduleExpSym, κ, k1Impl, k2Impl⟩ := logBound hb hn hm hw hx
  have w1Impl : x' * m * n = x' * w := by rw [hm]; ring
  have w2Impl : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have hValuationEqMax : card (Fin (x' * m) × snocLast n) = 6 * (x' * w) := by simp [← w1Impl]; ring
  have mvPolynomialEval : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine subalgebraEmbedding (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * logLeNatAbs w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (ElimCondCondition κ) e finsuppStrictBound (by simpa using k1Impl) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [hValuationEqMax, add_mul x']; omega)
    (by rw [hValuationEqMax]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (addBound_385 hx finsuppStrictBound (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [MaskedFourVertexModel.maskSubmoduleEqMask, MaskedFourVertexModel.maskSubmoduleEqMask, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => smImpl _).trans_eq (by simp [w1Impl])
  · have h' : CharZeroCondition_4 κ none fun c => dec (cd c) := (elimInrIff_2 ..).1 (by simpa only [MaskedFourVertexModel.IsAlgebraicSubringCondition, MaskedFourVertexModel.encodeBound_2, sf] using h)
    rw [MaskedFourVertexModel.maskSubmoduleEqMask]
    refine (sum_le_sum fun c _ => isUnitEqMul (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (isRightLeMul h')).trans_eq (by ring)
  have key : ∀ t, (S.encodeBound_2 enc dec).matrixNeNatAbs i (ElimCondCondition κ t) (fun c v r => X (v, e (c, r))) = B.matrixNeNatAbs ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => existsNumberFieldFinrank n fun r => X (v, e (c, r))) t := fun t => by
    rw [MaskedFourVertexModel.encodeBoundIdentity _ hd]
    simp only [MaskedFourVertexModel.matrixNeNatAbs, FamElimInrDepNilData.matrixNeNatAbs, st, MaskedFourVertexModel.IsAlgebraicSubringCondition, sf, elimInrIff_2]
  simp only [key] at h ⊢
  have dvdRflMk : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, w1Impl]
    exact Nat.mul_le_mul_left _ w2Impl
  obtain ⟨c1, c2⟩ := addBound_315 hC hC' submoduleExpSym k2Impl dvdRflMk
  convert termSumInProof hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(existsNumberFieldFinrank n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
