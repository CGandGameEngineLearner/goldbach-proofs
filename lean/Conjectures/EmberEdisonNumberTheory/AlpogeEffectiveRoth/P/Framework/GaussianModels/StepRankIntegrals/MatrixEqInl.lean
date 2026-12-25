module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.FromColsISupSumTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem valueNonneg_5 (A : M.Sub ρ) : 0 ≤ rank A := CompleteRankLattice.padicValRatNonneg A
theorem powLePowLeftSuccLeSuccLe {A B : M.Sub ρ} (h : A ≤ B) : rank A ≤ rank B := strictMono_rank.monotone h

theorem infLeInfRightComapSubmodule (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    rank (M := M) (A.map t) - rank (M := M) (B.map t) ≤ rank A - rank B := by
  have := powLePowLeftSuccLeSuccLe (inf_le_inf_right (comap t ⊥) h)
  linarith [rank_eq_rank_map_add_rank_inf_ker t A, rank_eq_rank_map_add_rank_inf_ker t B]

theorem subBound_3 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : rank (M := M) (A.map t) ≤ rank A := by
  simpa only [SubmoduleSystem.Sub.subEqBot_2, FiniteMassSubmoduleSystem.rank_bot, sub_zero] using infLeInfRightComapSubmodule t (bot_le : ⊥ ≤ A)

theorem addZero [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, comapSubmoduleEqBot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem relBound_5 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    RealValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ RealValuedLattice.rel A B :=
  (sub_le_sub_left (powLePowLeftSuccLeSuccLe (leInfInfLeLeftLe t A B)) _).trans (infLeInfRightComapSubmodule t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem scalarColumnImageBound_5 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    columnImage (fun j => (v j i : K)) (U i) ≤ columnSpan v U := le_iSup (fun i => columnImage (fun j => (v j i : K)) (U i)) i

theorem sBound_10 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, columnImage (fun j => (v j i : K)) (U i) ≤ S) : columnSpan v U ≤ S := iSup_le h

theorem monotoneInProof_11 (v : Matrix ρ κ ℤ) : Monotone (columnSpan (M := M) v) :=
  fun _ _ h => iSup_mono fun i => scalarColumnImageInclusion _ (h i)

theorem leBotIffSBound (v : Matrix ρ κ ℤ) : columnSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (sBound_10 fun _ => (SubmoduleSystem.Sub.subEqBot_2 _).le)

theorem topIdentity_27 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : columnSpan v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, hvImpl⟩ := h j
  refine scalarColumnImageBound_5 v U i (scalarColumnImageIff.2 ⟨x j, hU ▸ xMemSub _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [hvImpl, e]

theorem topIdentityImp [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) : columnSpan (M := M) v ⊤ = ⊤ :=
  topIdentity_27 fun j => (hvImpl j).imp fun _ h => ⟨rfl, h⟩

theorem mulIdentity_349 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (columnSpan v U).map (intMatrixCast K p) = columnSpan (p * v) U := by
  refine ((galoisConnectionSub_2 (intMatrixCast K p)).l_iSup (f := fun i => columnImage (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [scalarColumnImageIdentity_3]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrixEqInl_2 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    columnSpan (Matrix.fromCols v v') U = columnSpan v (fun i => U (.inl i)) ⊔ columnSpan v' fun i => U (.inr i) :=
  iSup_sum

theorem matrixEqBot_8 (U : κ → M.Sub Unit) : columnSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (sBound_10 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := scalarColumnImageIff.1 hx
    exact subIff_3.2 (by funext j; simp))

theorem matrixEqMul_24 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : columnImage (fun j => q * w j) U = columnImage w U :=
  smulMemMapSmulEq hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem relBound_75 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    RealValuedLattice.rel (columnSpan v U) (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) := by
  rw [columnSpan, ← Finset.sup_univ_eq_iSup]
  exact (RealValuedLattice.relBound_42 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (RealValuedLattice.relBound _ (scalarColumnImageBound_5 v V i)).trans (relBound_5 _ _ _))

theorem subLeRel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) :=
  (sub_le_sub_left (powLePowLeftSuccLeSuccLe inf_le_right) _).trans (relBound_75 v U V)

theorem subLeSum_2 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, (rank (U i) - rank (V i)) := by
  refine (subLeRel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [RealValuedLattice.rel, inf_eq_right.2 (h i)]
  rfl

theorem matrixEqSum_8 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    rank (columnSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, rank (U j) := by
  have up := subLeSum_2 (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := subLeSum_2 (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [topIdentityImp fun j => ⟨j, fun j' => Matrix.one_apply⟩, rank_top_eq_card_mul_mass] at low
  simp only [leBotIffSBound, Pi.bot_apply, FiniteMassSubmoduleSystem.rank_bot, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FiniteMassSubmoduleSystem.mass] at low
  linarith

omit [Fintype κ'] in
theorem mulBoundInProof_94 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : columnSpan (v * q) U' ≤ columnSpan v U := by
  refine sBound_10 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := scalarColumnImageIff.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (scalarColumnImageBound_5 v U i (scalarColumnImageIff.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrixIdentity_602 (V : κ → M.Sub Unit) :
    rank (columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = rank (columnSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← mulIdentity_349]
  refine addZero (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem inlLeMatrix : rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) ≤
    rank (columnSpan (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (columnSpan (Matrix.fromBlocks v w 0 v') U).map (intMatrixCast K p) = columnSpan v' fun i => U (.inr i) := by
    rw [mulIdentity_349, Matrix.fromCols_mul_fromBlocks, matrixEqInl_2]
    simp [matrixEqBot_8]
  have ker : columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      columnSpan (Matrix.fromBlocks v w 0 v') U ⊓ comap (intMatrixCast K p) ⊥ := by
    refine le_inf ?_ (comapSubmoduleIff.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrixEqInl_2]
      exact le_sup_left
    · rw [mulIdentity_349, Matrix.fromCols_mul_fromRows]
      simp [matrixEqBot_8]
  rw [rank_eq_rank_map_add_rank_inf_ker (intMatrixCast K p) (columnSpan (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← matrixIdentity_602 (ρ' := ρ') v]
  exact add_le_add le_rfl (powLePowLeftSuccLeSuccLe ker)

theorem matrixEqInl_3 : rank (columnSpan (Matrix.fromBlocks v 0 0 v') U) =
    rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (inlLeMatrix v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrixEqInl_2, e, e', ← mulIdentity_349, ← mulIdentity_349]
  refine le_trans (le_add_of_nonneg_right (valueNonneg_5 _)) ((rank_sup_add_rank_inf _ _).trans_le ?_)
  exact add_le_add (subBound_3 _ _) (subBound_3 _ _)
end Blocks

end ArithmeticProofFramework.FromColsISupSumTheory
