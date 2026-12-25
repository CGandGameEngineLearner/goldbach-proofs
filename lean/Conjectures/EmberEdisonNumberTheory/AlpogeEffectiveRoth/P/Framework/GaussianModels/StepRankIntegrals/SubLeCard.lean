module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.BotLtStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem scalarColumnImageBound_10 (w : ρ → K) (Z U : M.Sub Unit) : columnImage w (Z ⊓ U) ≤ Z.pow ρ ⊓ columnImage w U := by
  refine le_inf ?_ (scalarColumnImageInclusion w inf_le_right)
  have h := arithmeticActionSumMemLe (Matrix.of fun j (_ : Unit) => w j) Z
  rw [nIdentity] at h
  exact (scalarColumnImageInclusion w inf_le_left).trans h

theorem cardIdentity_29 (z : M.F) : (subInProof_49 ρ z).firstMoment = Fintype.card ρ * z.firstMoment := by
  rw [L2Filtration.stepIdentity_7, L2Filtration.stepIdentity_7, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepIdentity_9, subCardEq, subEqCard_2, FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem stepBoundInProof_21 [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subInProof_98 hvImpl (fun i => z ⊞₂ y i) β).step b ≤ (subInProof_49 ρ z ⊞₂ subInProof_98 hvImpl y β).step b := by
  rw [L2Filtration.stepEqIcc]
  refine le_iInf₂ fun c hc => (stepIffSubmoduleSystem hvImpl).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [L2Filtration.stepEqIcc]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (scalarColumnImageInclusion _ split).trans ((FiniteMassSubmoduleSystem.submoduleSystemEqSub _ _).trans_le (iSup_mono fun a => ?_))
  refine (scalarColumnImageBound_10 _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (stepIffSubmoduleSystem hvImpl).1 le_rfl i

omit [Fintype κ] in
theorem mapLeMonoLe (d : LaxHom M M') (U : κ → M.Sub Unit) :
    columnSpan v (fun i => d.app Unit (U i)) ≤ d.app ρ (columnSpan v U) :=
  sBound_10 fun i => (d.map_le _ (U i)).trans ((d.app ρ).mono (scalarColumnImageBound_5 v U i))

omit [Fintype κ] in
theorem transEqLe_2 (d : LaxHom M M') (U : κ → M.Sub Unit) :
    rank (columnSpan v fun i => d.app Unit (U i)) ≤ rank (columnSpan v U) :=
  (powLePowLeftSuccLeSuccLe (mapLeMonoLe d U)).trans_eq (d.rank_app ρ _)

theorem subIdentityMonoLe_2 {ι : Type} [Fintype ι] (C : M.SubAntiAntitoneCastSuccLeSuccData) {t : Matrix ρ ι K}
    (gEqInl : ∀ N : FiniteMassSubmoduleSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.subInProof_32 ρ (S.map t) ≤ (C.subInProof_32 ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.subIdentity_49
  rw [← hφ, ← hφ]
  refine (φ.mono ((SubmoduleSystem.iffSubIffSub.2 fun j => ?_).trans_eq (SubmoduleSystem.subTheoreGt t _))).trans_eq (φ.app_map t _)
  rcases h j.castSucc with hj | hj
  · have top : subInProof_31 (C.coeffLeCard j) ι S = ⊤ := by
      rw [← top_le_iff, ← topIdentity_6 (C.coeffLeCard j) ι, iffSupLeIffAndIffLeft, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((gEqInl _).symm.trans (by rw [top]))
  · exact (leAntisymmSubIdentityEq _ t hj).le

theorem leAntisymmImageGt [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    rank (columnSpan v fun i => C.subInProof_32 Unit (U i)) = rank (columnSpan v U) := by
  refine le_antisymm (transEqLe_2 C.valueNonnegPolynomialLe U) ((C.valueNonnegPolynomialLe.rank_app ρ _).ge.trans (powLePowLeftSuccLeSuccLe ?_))
  have image : ∀ {N : FiniteMassSubmoduleSystem.{u} K} (V : κ → N.Sub Unit),
      columnSpan v V = (SubmoduleSystem.Sub.pi V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => submoduleSystemIdentity_2 (intMatrixCast K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = SubmoduleSystem.Sub.pi fun _ => c := fun c =>
    SubmoduleSystem.Sub.ext fun x => by
      rw [aevalMemSubmodule_3, submoduleSystemIff]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (subIdentityMonoLe_2 C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.valueNonnegPolynomialLe.submoduleSystemIdentity_15 U))
  · rw [← subEqTop_7, ← image]
    exact topIdentityImp hvImpl
  · rw [pow]
    exact (h j).imp subBound_5 subBound_5

theorem subLeCard_2 [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    rank (columnSpan v U) - rank (columnSpan v fun i => C.subInProof_32 Unit (U i)) ≤ Fintype.card κ * (rank A - rank B) := by
  have up : rank (columnSpan v U) - rank (columnSpan v fun _ => B) ≤ Fintype.card κ * (rank A - rank B) := by
    refine (subLeSum_2 v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (powLePowLeftSuccLeSuccLe (hA i)) _
  have keep := leAntisymmImageGt hvImpl C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : rank (columnSpan v fun _ => C.subInProof_32 Unit B) ≤ rank (columnSpan v fun i => C.subInProof_32 Unit (U i)) :=
    powLePowLeftSuccLeSuccLe (monotoneInProof_11 v fun i => (C.subInProof_32 Unit).mono (hB i))
  linarith

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
