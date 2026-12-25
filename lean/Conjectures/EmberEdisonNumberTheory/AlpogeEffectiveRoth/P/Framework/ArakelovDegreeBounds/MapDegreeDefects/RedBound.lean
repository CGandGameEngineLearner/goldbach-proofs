module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubmoduleSystem SubmoduleSystem.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem oneIdentity_8 [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem castIdentity_3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem castRingHomTransposeEq (f : κ → ι) : intMatrixCast R (matrixInProof_76 ℤ f) = matrixInProof_76 R f := matrixIdentity_112 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem transposeIdentity_2 (f : κ → ι) : intMatrixCast R (matrixInProof_76 ℤ f).transpose = (matrixInProof_76 R f).transpose := by
  rw [← castRingHomTransposeEq R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem matrixIdentity_1297 (e : ι ≃ κ) : reindexMatrix R e = matrixInProof_76 R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [reindexMatrix, matrixInProof_76, h, e.eq_symm_apply]
end Cast
private theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  rw [rationalImage, castIdentity_3, ← Sub.hIdentity]
private theorem equivIdentity_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ι → M.Sub Unit) :
    BinaryForms.piSubspace U = Finset.univ.inf fun j => (U j).comap (matrixInProof_76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem appIdentity_4 (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPure_and_localRank_eq_rank ℓ S).1
private theorem mvPolynomialNeIsHomogeneous (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appIdentity_4 ℓ S).1
private theorem stepLeN (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appIdentity_4 ℓ S).2.1
theorem subIdentity_2 : A.realize ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  EvalIdentityCastNeZeroCondition.xEqY_6 (appIdentity_4 ℓ ⊤) EvalIdentityCastNeZeroCondition.cardIdentity_5 (stepLeN ℓ ⊤) (by
    rw [(A.isPure_and_localRank_eq_rank ℓ ⊤).2, EvalIdentityCastNeZeroCondition.cardIdentity_25, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
theorem subEqBot : A.realize ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (EvalIdentityCastNeZeroCondition.xEqY_6 EvalIdentityCastNeZeroCondition.subEqZero_3 (appIdentity_4 ℓ ⊥) bot_le (by rw [(A.isPure_and_localRank_eq_rank ℓ ⊥).2, EvalIdentityCastNeZeroCondition.subEqZero_10, FiniteMassSubmoduleSystem.rank_bot])).symm
theorem comapMatrixEq (S S' : A.M.Sub ι) : A.realize ℓ (S ⊓ S') = A.realize ℓ S ⊓ A.realize ℓ S' := by
  classical
  simpa only [oneIdentity_8, comapIffValuation_4] using A.realize_inf_comap ℓ 1 S S'
theorem submoduleSystemIdentity_4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.realize ℓ (restrictedKernel t S) = A.realize ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
  rw [A.realize_inf_comap, subEqBot]
private theorem grpOverEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.realize ℓ (s.inf fun j => (S j).comap (intMatrixCast ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.realize ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subIdentity_2 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.realize_inf_comap, ih, inf_assoc, inf_comm (s.inf _)]
theorem grpOverEqSubmoduleSystem {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.realize ℓ (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.realize ℓ (S j) := by
  have h := grpOverEqInf ℓ Finset.univ (fun j => matrixInProof_76 ℤ fun i : ι => (i, j)) S
  simp only [castRingHomTransposeEq, ← productSubmodulesEqUniv] at h
  rw [h, inf_eq_right]
  exact fun x hx => aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (stepLeN ℓ (S p.2) (submoduleSystemIff.1 hx p.2)) p.1
open Classical in
theorem grpOverEqUniv (U : ι → A.M.Sub Unit) : A.realize ℓ (BinaryForms.piSubspace U) =
    Finset.univ.inf fun j => (A.realize ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := grpOverEqInf ℓ Finset.univ (fun j : ι => matrixInProof_76 ℤ fun _ : Unit => j) U
  simp only [castRingHomTransposeEq] at h
  rw [equivIdentity_4, h]
  refine inf_eq_right.2 fun x hx => aevalMemSubmodule_3.2 fun j => ?_
  have := stepLeN ℓ (U j) (comapSubmoduleIff_4.1 (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nIdentity] at this
theorem grpOverIdentity_3 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.realize ℓ (rationalImage t S) = (A.realize ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_realize_le ℓ t S)
  have h' : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by rw [← castIdentity_3, h, oneIdentity_8]
  have e : (1 - intMatrixCast ℚ t * intMatrixCast ℚ s) = intMatrixCast ℚ (1 - t * s) := by
    rw [← castIdentity_3, ← oneIdentity_8 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [rationalImage, comapSubmoduleIdentity_13 h', comapSubmoduleIdentity_13 h, A.realize_inf_comap, e, ← top_inf_eq (Sub.comap _ ⊥), submoduleSystemIdentity_4]
  exact inf_le_inf_right _ inf_le_right
theorem relEqENNReal_14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.realize ℓ S).map t) ((A.pl ℓ).T.scale ϑ ((A.realize ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  have e := EvalIdentityCastNeZeroCondition.relEqENNReal_11 t (appIdentity_4 ℓ S) (submoduleSystemIdentity_4 ℓ t S ▸ appIdentity_4 ℓ (restrictedKernel t S)) h
  rw [← submoduleSystemIdentity_4, (A.isPure_and_localRank_eq_rank ℓ S).2, (A.isPure_and_localRank_eq_rank ℓ _).2, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : rationalImage t S = ⊤) :
    A.localImageDefectENNReal ℓ (p * t) S = A.localImageDefectENNReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (intMatrixCast ℚ p).det := by
    rw [intMatrixCast, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : rationalImage (p * t) S = ⊤ := by
    rw [evalDistinctIdentity, hS]
    exact Sub.subEqTop_5 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (stepLeN ℓ _)
  unfold rationalImage at hS hS'
  rw [localImageDefectENNReal, localImageDefectENNReal, hS, hS', subIdentity_2, ← Sub.hIdentity,
    EvalIdentityCastNeZeroCondition.relIdentity_35 A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mvPolynomialNeIsHomogeneous ℓ S)) hle, EvalIdentityCastNeZeroCondition.relEqPadicValInt A ℓ hp, add_comm]

theorem localImageDefectENNReal_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t S = 0 := 
  (A.pl ℓ).T.rel_eq_zero_of_le (grpOverIdentity_3 ℓ h S).le
theorem relEqEvalDistinct (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.realize ℓ (restrictedKernel s (rationalImage t S))) ((A.realize ℓ (restrictedKernel (s * t) S)).map t) =
      A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := by
  have hXY : (A.realize ℓ S).map t ≤ A.realize ℓ (rationalImage t S) := A.map_realize_le ℓ t S
  have hK : A.realize ℓ (rationalImage t S) ⊓ Sub.comap s ⊥ ⊓ (A.realize ℓ S).map t = (A.realize ℓ S ⊓ Sub.comap (s * t) ⊥).map t := by
    rw [← Sub.comapEqV, comapSubmoduleIdentity_2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.localImageDefectENNReal ℓ (s * t) S = A.localImageDefectENNReal ℓ s (rationalImage t S) +
      (A.pl ℓ).T.rel ((A.realize ℓ (rationalImage t S)).map s) (((A.realize ℓ S).map t).map s) := by
    rw [localImageDefectENNReal, castIdentity_3, ← Sub.hIdentity, ← Sub.hIdentity]
    exact (A.pl ℓ).T.rel_add (Sub.monoIdentity s hXY) (A.map_realize_le ℓ s (rationalImage t S))
  have h₂ := (A.pl ℓ).T.relIdentity_8 s hXY
  rw [← (A.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  rw [h₁, submoduleSystemIdentity_4, submoduleSystemIdentity_4, add_assoc, ← h₂]
  rfl
theorem localImageDefectENNReal_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S ≤ A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := 
  le_self_add.trans (relEqEvalDistinct ℓ s t S).le
theorem localImageDefectENNReal_zsmul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (q • t) S = A.localImageDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  classical
  have e : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.map_mem_C t _ (mvPolynomialNeIsHomogeneous ℓ S)
  have e' : (A.realize ℓ S).map (q • t) = (A.pl ℓ).T.scale (padicValInt ℓ q) ((A.realize ℓ S).map t) := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ hC q hq, Sub.hIdentity, Matrix.smul_mul, Matrix.one_mul]
  rw [localImageDefectENNReal, e, smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (matrixLeS q t _) (A.map_realize_le ℓ t S), e', relEqENNReal_14 ℓ t S (Nat.cast_nonneg _), localImageDefectENNReal]
theorem localImageDefectENNReal_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localImageDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S' := by
  have e : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [intMatrixCast, Matrix.fromBlocks_map]
  rw [localImageDefectENNReal, e, directSumSubmodulesIdentity_6, A.realize_directSum, A.realize_directSum, directSumSubmodulesIdentity_6, MeasuredSubmoduleSystem.relIdentity_13, localImageDefectENNReal, localImageDefectENNReal]
theorem submatrixIdentity_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localImageDefectENNReal ℓ (t.submatrix f.symm e.symm) (reindexSubspace e S) = A.localImageDefectENNReal ℓ t S := by
  classical
  have he : matrixInProof_76 ℤ e * matrixInProof_76 ℤ e.symm = 1 := by ext; simp [matrixEqSubmatrix, matrixInProof_76, Matrix.one_apply, eq_comm]
  have hf : matrixInProof_76 ℤ f * matrixInProof_76 ℤ f.symm = 1 := by ext; simp [matrixEqSubmatrix, matrixInProof_76, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * matrixInProof_76 ℤ e.symm = matrixInProof_76 ℤ f.symm * t := by
    rw [matrixEqSubmatrix f.symm]
    ext; simp [matrixInProof_76, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : rationalImage (t.submatrix f.symm e.symm) (rationalImage (matrixInProof_76 ℤ e.symm) S) = rationalImage (matrixInProof_76 ℤ f.symm) (rationalImage t S) := by
    rw [← evalDistinctIdentity, hc, evalDistinctIdentity]
  have h₂ := grpOverIdentity_3 ℓ he S
  have h₃ := grpOverIdentity_3 ℓ hf (rationalImage t S)
  unfold rationalImage at h₁ h₂ h₃
  rw [localImageDefectENNReal, reindexSubspace, matrixIdentity_1297, ← castRingHomTransposeEq, h₁, h₂, h₃, Sub.hIdentity, hc, ← Sub.hIdentity, MeasuredSubmoduleSystem.relIdentity_10 _ hf,
    localImageDefectENNReal]
theorem actIdentity_5 (g : renamingGroup MixedAlphabetIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t ((A.act.hom g).app ι S) = A.localImageDefectENNReal ℓ t S := by
  rw [localImageDefectENNReal, ← (A.act.hom g).app_map, ← A.localAct_realize, ← A.localAct_realize, ← (A.localAct ℓ).map g t _ (mvPolynomialNeIsHomogeneous ℓ S),
    (A.localAct ℓ).rel g _ (mvPolynomialNeIsHomogeneous ℓ _) _ ((A.pl ℓ).T.map_mem_C t _ (mvPolynomialNeIsHomogeneous ℓ S)), localImageDefectENNReal]
theorem matrixIdentity_86 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localImageDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') := by
  have e : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, ← intMatrixCast, oneIdentity_8]
  rw [localImageDefect, e, directSumSubmodulesIdentity, A.realize_directSum, directSumSubmodulesIdentity, localJoinDefect]
  simp only [Sub.matrixEqS]
theorem toRealIdentity (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localImageDefect ℓ t S = (A.localImageDefectENNReal ℓ t S).toReal := rfl
theorem matrixDistinct {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.localImageDefectENNReal ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem eNNRealEqLog (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.localImageDefectENNReal ℓ t S).toReal = Real.log ℓ * A.localImageDefect ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), toRealIdentity]
theorem primesENNRealIdentity {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.globalImageDefect t S = (A.globalImageDefectENNReal t S).toReal := by
  rw [globalImageDefectENNReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), globalImageDefect]
  simp only [eNNRealEqLog]
theorem summableGtLog {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localImageDefect ℓ t S := by
  simpa only [eNNRealEqLog] using ENNReal.summable_toReal h
theorem primesENNRealIdentity_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (q • t) S = A.globalImageDefectENNReal t S + ENNReal.ofReal (FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)|) := by
  have hsum := (hasSum_log_mul_padicValInt q).mul_left (FiniteMassSubmoduleSystem.rank (rationalImage t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, globalImageDefectENNReal, globalImageDefectENNReal, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [localImageDefectENNReal_zsmul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem redEqTop : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  FiniteMassSubmoduleSystem.aEqB_4 le_top (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, (A.res P).mass])
theorem redEqBot : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
private theorem redBound_2 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (intMatrixCast ℚ t) ≤ S') :
    (A.red P S).map (intMatrixCast _ t) ≤ A.red P S' := (A.map_red_le_and_rel_le P t S).1.trans ((A.red P).monotone h)
theorem redEqSupportMonomial (U : ι → A.M.Sub Unit) : A.red P (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun j => A.red P (U j) := by
  classical
  rw [equivIdentity_4, equivIdentity_4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matrixEqOne_16 _ ι) fun j => ?_)
  · rw [← castRingHomTransposeEq]
    exact comapSubmoduleIff_3.1 (redBound_2 P (comapSubmoduleIff_3.2 (castRingHomTransposeEq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transposeIdentity_2]
    exact redBound_2 P (transposeIdentity_2 ℚ _ ▸ matrixLeUniv U j)
theorem redEqSubmoduleSystem {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.red P (S j) := by
  classical
  rw [productSubmodulesEqUniv fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matrixEqOne_32 _ ι J) fun j => ?_)
  · rw [← castRingHomTransposeEq, productSubmodulesEqUniv]
    exact comapSubmoduleIff_3.1 (redBound_2 P (comapSubmoduleIff_3.2 (castRingHomTransposeEq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transposeIdentity_2]
    exact redBound_2 P (transposeIdentity_2 ℚ _ ▸ matrixLeProductSubmodules S j)
theorem redBound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap (intMatrixCast ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap (intMatrixCast _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (comapSubmoduleIff_3.1 (redBound_2 P (comapSubmoduleIff_3.2 inf_le_right)))
theorem redBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localImageDefectENNReal P t S ≠ ∞) :
    RealValuedLattice.rankDistance (A.red P (rationalImage t S)) (X.map (intMatrixCast _ t) : (A.res P).M.Sub κ) +
      RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast _ t) ⊥) ≤
    RealValuedLattice.rankDistance (A.red P S) X + 2 * A.localImageDefect P t S := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P t S
  have hkerImpl : A.red P (restrictedKernel t S) ≤ A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥ := redEqBot (ι := κ) P ▸ redBound P t S ⊥
  have h₁ : RealValuedLattice.rankDistance (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) ≤ A.localImageDefect P t S := by
    rw [FiniteMassSubmoduleSystem.subIdentity_3 hle, ← FiniteMassSubmoduleSystem.relEqSub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥) =
      RealValuedLattice.rankDistance (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) := by
    have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    have e' := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast _ t) (A.red P S)
    rw [RealValuedLattice.supCommInfCommEq, FiniteMassSubmoduleSystem.subIdentity_3 hkerImpl, FiniteMassSubmoduleSystem.subIdentity_3 hle, A.rank_red, A.rank_red]
    rw [A.rank_red] at e'
    linarith
  have h₃ := FiniteMassSubmoduleSystem.subBound_17 (intMatrixCast _ t) (A.red P S) X
  have h₄ := RealValuedLattice.relBound_4 (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ)
    (X.map (intMatrixCast _ t))
  have h₅ := RealValuedLattice.relBound_4 (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥)
    (X ⊓ Sub.comap (intMatrixCast _ t) ⊥)
  linarith

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
