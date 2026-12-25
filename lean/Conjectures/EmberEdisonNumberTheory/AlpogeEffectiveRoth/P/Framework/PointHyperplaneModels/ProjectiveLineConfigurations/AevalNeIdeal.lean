module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinRotateSlice

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace FinRotateCeilSubNatCastTheory
open BinaryForms BinaryForms.FinRotateCeilSubNatCastTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem MvPolynomialMatrixCarrier RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : ComputableIrreducibleCondition p M) {n : ℕ}

theorem stepIffLe : P.E n ≤ differentialEqAevalAeval P n 0 := fun _ hx =>
  ⟨hx, (iffEquivIdentity _ _).2 fun m => by simpa using ((stepIff P).1 hx).1 m⟩

theorem valueEqZero_675 {x : ProjectiveVarietiesCondition n → M.W} (hx : x ∈ (differentialEqAevalAeval P n (n + 1)).1) {m : ProjectiveVarietiesCondition n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (iffEquivIdentity _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (subIff_3.1 this) ()

theorem botIdentity_21 : differentialEqAevalAeval P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => subIff_3.2 <| funext fun m =>
  valueEqZero_675 P hx (by have := addEqN 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem singleMatrixMem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : ProjectiveVarietiesCondition (n + 1) → M.W} (hx : x ∈ (subInProof_63 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (subInProof_63 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := arithmeticActionIdentity_64 hinv h₀
  rw [arithmeticActionEqY_2 hg] at e
  refine ⟨y ∘ up 1, (iffEquivIdentity _ _).2 fun m => ?_, ?_⟩
  · simpa [algebraMapIdentity_54] using (iffEquivIdentity _ _).1 hy (up 1 m)
  · rw [e, arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.nonsing_inv_mul g hg.isUnit, matrixEqOne_22, arithmeticActionEqEval]

theorem addBound_161 : rank (differentialEqAevalAeval P (n + 1) (n + 2)) ≤ rank (P.E n) := by
  have ker : differentialEqAevalAeval P (n + 1) (n + 2) ⊓ comap (selImpl K (up 0)) (⊥ : M.Sub (ProjectiveVarietiesCondition n)) = ⊥ :=
    le_bot_iff.1 fun x hx => subIff_3.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact valueEqZero_675 P hx.1 hm
      · obtain ⟨m', rfl⟩ := neZeroLeLog hm
        exact congrFun (subIff_3.1 (comapSubmoduleIff_2.1 hx.2)) m'
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K (up 0 : ProjectiveVarietiesCondition n → _)), ker, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  refine powLePowLeftSuccLeSuccLe fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := selIff.1 hy
  refine (stepIff P).2 ⟨fun m => ?_, fun j a => singleMatrixMem (matrixInProof_344 j a) (matrixInProof_392 j a)
    (((stepIff P).1 hx.1).2 j a) fun _ => valueEqZero_675 P hx⟩
  have hm : m.1 0 < n + 1 := by have := addEqN 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [algebraMapIdentity_54, hm, ← sub_sub] using (iffEquivIdentity _ _).1 hx.2 (up 0 m)

def matrixGeneralLinearGroup {k : ℕ} (D : Data M k) : Data M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  pairwise_point_ne v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.pairwise_point_ne h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def aevalNeIdeal : Data M (onePoint_7 p K).card := matrixGeneralLinearGroup (dataOfPoints (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R))

theorem onePointIdentity_39 : (aevalNeIdeal P).saturatedFiltration.fiber (1, 0) = onePointData (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [onePointData, homogeneousCoords] using addIdentity_63 _ (aevalNeIdeal P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem addIdentity_535 : (aevalNeIdeal P).sumR = (p + 1) * ((p + 1) * P.c.R) := onePointEqAdd_3 (onePoint_6 p P.H) ((p + 1) * P.c.R)

theorem matrixIdentity_638 (v : Fin (onePoint_7 p K).card) :
    ∃ j, ∃ c : K, matrixInProof_408 K j 0 = c • (aevalNeIdeal P).g v 0 ∧ (aevalNeIdeal P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := yIdentity_4 (onePointInfty_5 P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [aevalNeIdeal, matrixGeneralLinearGroup]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [matrixInProof_408, toZeroMatrix, onePointEmbedding, Algebra.algebraMap_eq_smul_one]

theorem sliceMemAdd {i : ℕ} (hi : i ≤ n) {x : ProjectiveVarietiesCondition n → M.W} (hx : x ∈ (differentialEqAevalAeval P n i).1) {π}
    (hπ : AddSubmonoidFormIsHomogeneousData P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine xMembership_17 _ ((iffEquivIdentity _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := matrixIdentity_638 P v
  obtain ⟨y, -, rfl⟩ := ((stepIff P).1 hx.1).2 j 0
  refine mulAddMulAssocLe ((aevalNeIdeal P).det v) hg
    (fun r r' h => L2Filtration.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (iffEquivIdentity _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := sliceEqR (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (sliceEqSub (Equiv.swap 1 2) _ r).trans (by omega)
    have := stepEquiv P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [SubmoduleSystem.arithmeticActionIdentity_32]
    exact funext fun r => congrArg π (congrFun ((submatrixConditionMatrix j).arithmeticActionIdentity_45 (Nat.sub_le n i) y).symm r)

theorem addBound_331 {i : ℕ} (hi : i ≤ n) : rank (differentialEqAevalAeval P n i) ≤ rank (differentialEqAevalAeval P n (i + 1)) +
    rank (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := tEqPolynomial P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (sliceEqSub (finRotate 3) _ r).trans (by omega)
  refine (comapSubmoduleSupLeLe (selImpl K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1))
    (Z := piSubspace fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (powLePowLeftSuccLeSuccLe fun x hx => ⟨hx.1.1, (iffEquivIdentity _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := selIff.1 hy
    refine addIff_3.2 ⟨_, sliceMemAdd P hi hx hπ, fun r => _ - π _, (iffEquivIdentity _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (iffEquivIdentity _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := isFiniteMeasureEqStep (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (iffEquivIdentity _ _).1 (comapSubmoduleIff_2.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (iffEquivIdentity _ _).1 hx.1.2 m

theorem onePointInfty :
    IsIntegerStepWithin (onePointData (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← onePointIdentity_39, ← addIdentity_535]
  exact (aevalNeIdeal P).onePointInfty (by simp)

theorem stepBoundInProof_60 (i r : ℕ) :
    subInProof_30 P.c (P.c.R - i) ⊓ ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ)) ≤
      P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [addIdentity_535, onePointIdentity_39, onePointEqAdd_2]
  refine le_trans (inf_le_inf_left _ (L2Filtration.anti _ (le_of_eq ?_))) ((stepBoundInProof_28 P.c (onePointInfty P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (L2Filtration.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem rangeBound_12 (n : ℕ) : rank (P.E n) ≤ rank (differentialEqAevalAeval P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    subInProof_30 P.c (P.c.R - i) ⊓ ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, rank (P.E n) ≤ rank (differentialEqAevalAeval P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), rank (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using powLePowLeftSuccLeSuccLe (stepIffLe P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), addBound_331 P (n := n) (i := N) (by omega),
        rangeBound_17 (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => rank (Y i r)]
  refine Finset.sum_le_sum fun d _ => rangeBound_22 P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using stepBoundInProof_60 P i (d - i)

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.ResidueGeometry
