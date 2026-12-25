module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have hArithmeticActionIdentity_8 : ∀ z : ι → A.M.W, arithmeticAction A.M.W (reindexMatrix ℚ e) z = fun k => z (e.symm k) := fun z =>
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) (fun k i h => by simp [reindexMatrix, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [hArithmeticActionIdentity_8] using hz
  · exact fun h => ⟨_, h, by simp [hArithmeticActionIdentity_8]⟩

theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [BinaryForms.piSubspace, ← Finset.inf_univ_eq_iInf]
  refine infIff.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (submoduleSystemIffArithmeticAction.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (arithmeticActionIdentity_10 (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem elimEqX {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := reindexSubspace (Equiv.sumComm ι ι') X

theorem swapIdentity_2 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (directSumSubspace S S') = directSumSubspace S' S :=
  aEqB fun _ => by rw [iffSub]; exact and_comm

theorem swapEqSubmoduleSystem (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥) = directSumSubspace S' S ⊓ SubmoduleSystem.Sub.comap (fromCols t' t) ⊥ :=
  aEqB fun _ => by
    simp only [iffSub, iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem submoduleSystemSub_6 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) : A.IsStepGenerated (S ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
  submoduleSystemInf hS (comapSubmoduleSub t subInProof_21)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem fromBlocksInProof_3 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : StepLogCondition_2 a N) (hb : StepLogCondition_2 b N) (hc : StepLogCondition_2 c N) (he : StepLogCondition_2 e N) : StepLogCondition_2 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem matrixInProof_303 : StepLogCondition_2 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem matrixInProof_246 [DecidableEq ι] : StepLogCondition_2 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrixSmulApply {g : Matrix κ ι ℚ} {N : ℝ} (hg : StepLogCondition_2 g N) (x : ℚ) : StepLogCondition_2 (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem fromColsInProof {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : StepLogCondition_2 g N) (h : N ≤ N') : StepLogCondition_2 g N' :=
  fun k i => (hg k i).trans h

theorem valuePos_66 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : StepLogCondition_2 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ StepLogCondition_2 g x := by
  obtain ⟨q, hq₀, hNatDegreeBound⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact hNatDegreeBound.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem logBound_161 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEntropy]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem cardBound_11 (g : Matrix ι ι ℤ) : logRowSupportCost g ≤ lamBinEntropy (Fintype.card ι) := by
  classical
  rw [logRowSupportCost, lamBinEntropy, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem logBound_428 {g : Matrix κ ι ℚ} (hg : StepLogCondition_2 g 1) :
    Real.log (maxEntryNatAbs (matrixInProof_195 g)) ≤ Real.log (denMatrix g) := by
  have hd := valuePos_34 g
  have le : maxEntryNatAbs (matrixInProof_195 g) ≤ denMatrix g := Finset.sup_le fun p _ => by
    have e : ((matrixInProof_195 g p.1 p.2 : ℤ) : ℚ) = denMatrix g * g p.1 p.2 := congrFun (congrFun (matrixEqDenMatrix g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((matrixInProof_195 g p.1 p.2 : ℤ) : ℚ)| ≤ denMatrix g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (maxEntryNatAbs (matrixInProof_195 g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : ArakelovDegree A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem cardBound_107 [DecidableEq ι] (hS : A.IsStepGenerated S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : StepLogCondition_2 g 1) :
    d.rationalMapDegreeDefect S g ≤ lamBinEntropy (Fintype.card ι) := by
  have hd : (denMatrix g : ℚ) ≠ 0 := by exact_mod_cast (valuePos_34 g).ne'
  have hs' : ((denMatrix g : ℚ)⁻¹ • s) * intMatrixCast ℚ (matrixInProof_195 g) = 1 := by
    rw [matrixEqDenMatrix, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (matrixInProof_195 g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (intMatrixCast ℚ (matrixInProof_195 g)).mulVec (fun i => (z i : ℚ)) = fun k => ((matrixInProof_195 g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((denMatrix g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have hkerImpl : restrictedKernel (matrixInProof_195 g) S = ⊥ := by rw [restrictedKernel, comapSubmoduleEqBot hs', inf_bot_eq]
  have hlg : FiniteMassSubmoduleSystem.rank (M := A.M) (S.map g) = FiniteMassSubmoduleSystem.rank S := by
    rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker g S, comapSubmoduleEqBot hs, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  have := d.rationalImage (matrixInProof_195 g) S hS inj
  have := cardBound_11 (matrixInProof_195 g)
  have := mul_le_mul_of_nonneg_left (logBound_428 hg) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  rw [ArakelovDegree.rationalMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect, hkerImpl, d.degEqZero, hlg]
  linarith

theorem matrixLeCard [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) :
    d.rationalMapDegreeDefect X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  have cast : intMatrixCast ℚ (projLeftMatrix ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [projLeftMatrix, Matrix.one_apply, eq_comm]
  have hflatImpl : ∀ x : ι' → A.M.W, arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [arithmeticActionEqSum, inclRightMatrix]
  have hkerImpl : restrictedKernel (projLeftMatrix ι ι') X = directSumSubspace ⊥ (flat X) := aEqB fun x => by
    simp only [restrictedKernel, cast, iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero, hflatImpl]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, elimEqX]
  have := d.cut X hX
  have := logBound_161 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.integralIdentityIdentity_4 hX, ArakelovDegree.integralMapDegreeDefect, hkerImpl, d.directSum _ _ subInProof_21 (comapSubmoduleSub _ hX), d.degEqZero,
    ← Fintype.card_sum]
  linarith

theorem swapEqFromCols {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (swap X) (fromCols t' t) = d.rationalMapDegreeDefect X (fromCols t t') := by
  rw [← d.submatrixIdentity_6 (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) :
    d.rationalMapDegreeDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqFromCols d hX, add_comm]
  exact matrixLeCard d (subInProof_16 _ hX)

theorem fromColsEqSubmoduleSystem [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') = d.rationalMapDegreeDefect S' t' -
      d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← swapEqFromCols d (submoduleSystemDirectSumSubmodules hS hS'), swapIdentity_2, d.matrixEqSubmoduleSystem hS' hS t' t h, ← swapEqSubmoduleSystem,
    swapEqFromCols d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') _)]

theorem fromColsEqZero [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.IsStepGenerated X → d.rationalMapDegreeDefect X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.valueEqZero_62 hX (le_bot_iff.1 (comapSubmoduleIff_3.2 (by rw [comapSubmoduleEqTop]; exact le_top)))
  have := d.matrixEqSubmoduleSystem hS hS' (0 : Matrix Unit ι ℚ) 0
    ((comapSubmoduleIff_3.2 (by rw [comapSubmoduleEqTop]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (submoduleSystemDirectSumSubmodules hS hS'), zero hS, comapSubmoduleEqTop, inf_top_eq] at this
  linarith

theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqFromCols d (submoduleSystemDirectSumSubmodules hS hS'), swapIdentity_2, fromColsEqZero d hS' hS]

theorem mulEqSub_3 [DecidableEq ι] (hS : A.IsStepGenerated S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ SubmoduleSystem.Sub.comap (p * g) ⊥ ≤ SubmoduleSystem.Sub.comap (g - 1) ⊥) :
    d.rationalMapDegreeDefect S (p * g) = d.rationalMapDegreeDefect S g + d.rationalMapDegreeDefect (S.map g : A.M.Sub ι) p := by
  have hK := submoduleSystemSub_6 hS (p * g)
  rw [← d.submoduleSystemEqSub_2 hS p g, d.huSubmoduleSystemEq hK h, d.matrixEqZero_11 hK, add_zero]

theorem fromColsIdentity (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t' : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalMapDegreeDefect S' t' := by
  classical
  have := d.submoduleSystemEqSub_2 (submoduleSystemDirectSumSubmodules hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hkerImpl : directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t' ⊥) :=
    aEqB fun x => by
      simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, and_assoc]
  have hmapImpl : (directSumSubspace S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, sup_eq_right]
    exact comapSubmoduleIff_3.2 (by rw [comapSubmoduleEqTop]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hkerImpl, hmapImpl, fromColsEqZero d hS hS',
    fromColsEqZero d hS (submoduleSystemSub_6 hS' _), add_zero, zero_add] at this

theorem fromRowsIdentity_3 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rationalMapDegreeDefect S t := by
  classical
  have := d.submoduleSystemEqSub_2 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmapImpl : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = directSumSubspace (S.map t) ⊥ := aEqB fun y => by
    simp only [specIffTop, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqElim, arithmeticActionEqZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elimEqX]⟩
  have hzeroImpl : d.rationalMapDegreeDefect (S ⊓ SubmoduleSystem.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.valueEqZero_62 (submoduleSystemSub_6 hS t) <| le_bot_iff.1 <| comapSubmoduleIff_3.2 fun x hx => by
      rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionEqElim, arithmeticActionEqZero, subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzeroImpl, hmapImpl,
    fromColsEqZero_2 d (subInProof_16 t hS) subInProof_21] at this
  linarith

end FromColsCardSumTheory
end ArithmeticProofFramework
