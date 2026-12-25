module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFamily
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
variable (𝔟 limInProof_3 : SaturatedFamily M)
theorem satAddSubCancelRight {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b (e + 1)).map (monomialRow p (e + 1))) = FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := by
  rw [ValCastSuccValSuccTheory.comapSubmoduleEq hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (ValCastSuccValSuccTheory.valueNeZero_37 hp), add_sub_cancel_right]

theorem depMemFinsupp_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (monomialRow p e) := ValCastSuccValSuccTheory.depMemFinsupp_2 𝔟.sat.mul hp

private theorem leISupSubLe (p : K × K) (e : ℕ) : (𝔟.b e).map (monomialRow p e) ≤ 𝔟.fiber p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (monomialRow p e)) e

private theorem tendstoGtAtTop_92 {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 (FiniteMassSubmoduleSystem.rank (𝔟.fiber p))) := by
  simp only [← 𝔟.satAddSubCancelRight hp]
  exact (CompleteRankLattice.tendstoGtAtTop_7 (L := M.Sub Unit) (𝔟.depMemFinsupp_2 hp)).comp (tendsto_add_atTop_nat 1)

private theorem monotoneGtAdd : Monotone fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.satAddSubCancelRight (valueNeZero_4 OnePoint.infty)]
  exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (𝔟.depMemFinsupp_2 (valueNeZero_4 _) (Nat.succ_le_succ h))

theorem tendstoGtAtTop_21 : Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) :=
  tendsto_atTop_ciSup 𝔟.monotoneGtAdd
    ⟨_, Set.forall_mem_range.2 (𝔟.monotoneGtAdd.ge_of_tendsto (𝔟.tendstoGtAtTop_92 (valueNeZero_4 OnePoint.infty)))⟩

theorem tendstoNhdsUniqueEq {p : K × K} (hp : p ≠ 0) : FiniteMassSubmoduleSystem.rank (𝔟.fiber p) = 𝔟.rank :=
  tendsto_nhds_unique (𝔟.tendstoGtAtTop_92 hp) 𝔟.tendstoGtAtTop_21

theorem matrixMatrixIdentityEq (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.fiber (c • p) = 𝔟.fiber p :=
  iSup_congr fun e => by rw [ValCastSuccValSuccTheory.powIdentity_78, SubmoduleSystem.Sub.smulMemMapSmulEq (pow_ne_zero _ hc).isUnit]

theorem iSupMonoSubmoduleSystemLe {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) (p : K × K) : 𝔟.fiber p ≤ limInProof_3.fiber p :=
  iSup_mono fun e => SubmoduleSystem.Sub.monoIdentity _ (iffIffConst.1 h e)

theorem monotoneGtMul : Monotone fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.monotoneGtAdd.ge_of_tendsto 𝔟.tendstoGtAtTop_21 e
    push_cast
    linarith

private theorem logLePow (e : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * 𝔟.rank := by
  simpa [ValCastSuccValSuccTheory.valueEqZero_77] using 𝔟.monotoneGtMul e.zero_le

theorem valueNonneg_33 : 0 ≤ 𝔟.degree := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.logLePow e)

theorem HasFiniteDegree.tendstoGtAtTop_5 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    Tendsto (fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.degree) := tendsto_atTop_ciSup 𝔟.monotoneGtMul h

private theorem HasFiniteDegree.adjoinBound {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e : ℕ) : e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ 𝔟.degree := le_ciSup h e

private theorem cBound_22 {𝔟 : SaturatedFamily M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ C) :
    𝔟.HasFiniteDegree ∧ 𝔟.degree ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem tendstoAtTopEq {𝔟 : SaturatedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (𝔟.b e))
    (high : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * ρ) : 𝔟.rank = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) := by
    simpa only [Finset.sum_range_sub fun e => FiniteMassSubmoduleSystem.rank (𝔟.b e), ValCastSuccValSuccTheory.valueEqZero_77, sub_zero] using 𝔟.tendstoGtAtTop_21.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have heImpl : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ heImpl, mul_sub, mul_inv_cancel_left₀ heImpl.ne']
    exact low e
  · exact (inv_mul_le_iff₀ heImpl).2 (high e)

theorem constEqS (S : M.Sub Unit) (p : K × K) : (const S).fiber p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => ValCastSuccValSuccTheory.univSub S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).leISupSubLe p 1).trans_eq' ?_)
  · rw [hb]
    exact (SubmoduleSystem.Sub.arithmeticActionSumMemLe _ S).trans_eq (SubmoduleSystem.Sub.nIdentity S)
  · rw [hb, SubmoduleSystem.Sub.powEqObj (s := Matrix.of fun _ _ => 1), SubmoduleSystem.Sub.nIdentity]
    ext
    simp [Matrix.mul_apply, monomialRow]

theorem constIdentity_3 (S : M.Sub Unit) : (const S).rank = FiniteMassSubmoduleSystem.rank S := by
  rw [← (const S).tendstoNhdsUniqueEq (valueNeZero_4 OnePoint.infty), constEqS]

theorem constEqZero (S : M.Sub Unit) : (const S).HasFiniteDegree ∧ (const S).degree = 0 := by
  have h := cBound_22 (𝔟 := const S) (C := 0) fun e => by
    rw [constIdentity_3, show (const S).b e = piSubspace fun _ => S from rfl, sumIdentity_7]
    simp
  exact ⟨h.1, h.2.antisymm (valueNonneg_33 _)⟩

theorem constEqTop (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := subEqTop
theorem constEqBot_2 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := subEqBot_6

section
variable [Infinite K] {𝔟 limInProof_3}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem eqSubOfAddEq (𝔟 limInProof_3 : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊔ limInProof_3.b e) =
    FiniteMassSubmoduleSystem.rank (𝔟.b e) + FiniteMassSubmoduleSystem.rank (limInProof_3.b e) - FiniteMassSubmoduleSystem.rank ((𝔟.degreeOfLeN limInProof_3).b e) :=
  eq_sub_of_add_eq (FiniteMassSubmoduleSystem.rank_sup_add_rank_inf _ _)

omit [Infinite K] in
private theorem addSubCancelRightSubmoduleSystem (𝔟 limInProof_3 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limInProof_3.b e).map (monomialRow p e)) ≤ 𝔟.rank + limInProof_3.rank - FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limInProof_3.fiber p) := by
  rw [← 𝔟.tendstoNhdsUniqueEq hp, ← limInProof_3.tendstoNhdsUniqueEq hp, ← FiniteMassSubmoduleSystem.rank_sup_add_rank_inf, add_sub_cancel_right, SubmoduleSystem.Sub.subDirectSumSubmodules]
  exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (sup_le_sup (𝔟.leISupSubLe p e) (limInProof_3.leISupSubLe p e))

theorem leInfInfLeLeftLe_2 (𝔟 limInProof_3 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.degreeOfLeN limInProof_3).rank ≤ FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limInProof_3.fiber p) := by
  rw [← tendstoNhdsUniqueEq _ hp]
  exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf (iSupMonoSubmoduleSystemLe (iffIffConst.2 fun _ => inf_le_left) p) (iSupMonoSubmoduleSystemLe (iffIffConst.2 fun _ => inf_le_right) p))

private theorem subLeSubLeft (𝔟 limInProof_3 : SaturatedFamily M) (s : OnePoint K) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limInProof_3.b e).map (monomialRow (homogeneousCoords s) e)) ≤ 𝔟.rank + limInProof_3.rank - (𝔟.degreeOfLeN limInProof_3).rank :=
  (addSubCancelRightSubmoduleSystem 𝔟 limInProof_3 (valueNeZero_4 s) e).trans (sub_le_sub_left (leInfInfLeLeftLe_2 𝔟 limInProof_3 (valueNeZero_4 s)) _)

theorem HasFiniteDegree.degreeOfLeN (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.degreeOfLeN limInProof_3).HasFiniteDegree :=
  (cBound_22 (C := 𝔟.degree + limInProof_3.degree) fun e => by
    have := ValCastSuccValSuccTheory.infiniteOnePoint (.of_forall fun s => subLeSubLeft 𝔟 limInProof_3 s e)
    rw [eqSubOfAddEq] at this
    linarith [h.adjoinBound e, h'.adjoinBound e]).1

theorem genBound_3 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (ρ C : ℝ) (logHeightLeFinrank : ∀ s e, FiniteMassSubmoduleSystem.rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (a e)) :
    (gen a h).HasFiniteDegree ∧ (gen a h).rank = ρ ∧ (gen a h).degree ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteMassSubmoduleSystem.rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank ((gen a h).b e) := fun e => (hlg e).trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (ValCastSuccValSuccTheory.famBound_2 a e))
  have hrk : (gen a h).rank = ρ := tendstoAtTopEq low (ValCastSuccValSuccTheory.famFilterUpwards h logHeightLeFinrank)
  have torsionPoints := cBound_22 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨torsionPoints.1, hrk, torsionPoints.2, ValCastSuccValSuccTheory.famBound_2 a, ValCastSuccValSuccTheory.tendstoCofinite_2 h logHeightLeFinrank hlg⟩

private theorem addIdentity_493 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    (𝔟.algebraicIndependentAlgebraic limInProof_3).HasFiniteDegree ∧ (𝔟.algebraicIndependentAlgebraic limInProof_3).rank = 𝔟.rank + limInProof_3.rank - (𝔟.degreeOfLeN limInProof_3).rank :=
  (genBound_3 (𝔟.sat.mul.submoduleEqTop limInProof_3.sat.mul) _ (𝔟.degree + limInProof_3.degree) (subLeSubLeft 𝔟 limInProof_3) fun e => by
    rw [eqSubOfAddEq]
    linarith [h.adjoinBound e, h'.adjoinBound e, (𝔟.degreeOfLeN limInProof_3).logLePow e]).imp_right And.left

theorem HasFiniteDegree.algebraicIndependentAlgebraic (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limInProof_3).HasFiniteDegree := (addIdentity_493 h h').1
theorem addIdentity_132 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limInProof_3).rank + (𝔟.degreeOfLeN limInProof_3).rank = 𝔟.rank + limInProof_3.rank :=
  eq_sub_iff_add_eq.1 (addIdentity_493 h h').2
theorem leSupLeftLeSupRightLe : 𝔟 ≤ 𝔟.algebraicIndependentAlgebraic limInProof_3 :=
  iffIffConst.2 fun e => le_sup_left.trans (ValCastSuccValSuccTheory.famBound_2 (fun e => 𝔟.b e ⊔ limInProof_3.b e) e)
theorem leSupRightLe_2 : limInProof_3 ≤ 𝔟.algebraicIndependentAlgebraic limInProof_3 :=
  iffIffConst.2 fun e => le_sup_right.trans (ValCastSuccValSuccTheory.famBound_2 (fun e => 𝔟.b e ⊔ limInProof_3.b e) e)

theorem drop (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) (T : Finset (OnePoint K)) :
    (𝔟.algebraicIndependentAlgebraic limInProof_3).degree + (𝔟.degreeOfLeN limInProof_3).degree + ∑ s ∈ T, (FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limInProof_3.fiber (homogeneousCoords s)) - (𝔟.degreeOfLeN limInProof_3).rank)
      ≤ 𝔟.degree + limInProof_3.degree := by
  obtain ⟨q, hq, zeroLocusNeEval⟩ := ValCastSuccValSuccTheory.cardIdentity_10 (M := M) T
  refine le_of_tendsto' (((h.algebraicIndependentAlgebraic h').tendstoGtAtTop_5.add
    ((h.degreeOfLeN h').tendstoGtAtTop_5.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := zeroLocusNeEval e _ rfl (𝔟.b (e + T.card) ⊔ limInProof_3.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => addSubCancelRightSubmoduleSystem 𝔟 limInProof_3 (valueNeZero_4 s) (e + T.card)
  have h₃ : FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b (e + T.card) ⊔ limInProof_3.b (e + T.card)).comap (polyMulMatrix q e (e + T.card))) ≤
      FiniteMassSubmoduleSystem.rank ((𝔟.algebraicIndependentAlgebraic limInProof_3).b e) := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (ValCastSuccValSuccTheory.comapSubmoduleBound_2 (a := fun e => 𝔟.b e ⊔ limInProof_3.b e) hq rfl)
  have h₄ := h.adjoinBound (e + T.card)
  have h₅ := h'.adjoinBound (e + T.card)
  rw [eqSubOfAddEq] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (addIdentity_493 h h').2,
    Nat.cast_add] at *
  linarith

theorem tendstoGt_2 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    Tendsto (fun s : OnePoint K => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limInProof_3.fiber (homogeneousCoords s))) cofinite (𝓝 (𝔟.degreeOfLeN limInProof_3).rank) := by
  have := ValCastSuccValSuccTheory.tendstoCofinite (c := 𝔟.degree + limInProof_3.degree) (fun s => sub_nonneg.2 (leInfInfLeLeftLe_2 𝔟 limInProof_3 (valueNeZero_4 s)))
    fun T => by linarith [drop h h' T, (𝔟.algebraicIndependentAlgebraic limInProof_3).valueNonneg_33, (𝔟.degreeOfLeN limInProof_3).valueNonneg_33]
  simpa using this.add_const (𝔟.degreeOfLeN limInProof_3).rank
end

theorem tendstoIdentity_2 [Infinite K] {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (h : 𝔟.HasFiniteDegree) :
    (𝔟.valueNonnegPolynomialLe d).HasFiniteDegree ∧ (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank ∧ (𝔟.valueNonnegPolynomialLe d).degree ≤ 𝔟.degree ∧
      Tendsto (fun s => RealValuedLattice.rankDistance ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))) cofinite (𝓝 0) := by
  have logHeightLeFinrank : ∀ s e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e) ≤ d.app Unit (𝔟.fiber (homogeneousCoords s)) := fun s e =>
    (d.map_le _ _).trans ((d.app Unit).monotone (𝔟.leISupSubLe _ e))
  have hgr : ∀ s, FiniteMassSubmoduleSystem.rank (d.app Unit (𝔟.fiber (homogeneousCoords s))) = 𝔟.rank := fun s => by rw [d.rank_app, 𝔟.tendstoNhdsUniqueEq (valueNeZero_4 s)]
  obtain ⟨fin, hrk, torsionPoints, le, lim⟩ := genBound_3 (𝔟.sat.mul.valueNonnegPolynomialLe d) 𝔟.rank 𝔟.degree
    (fun s e => (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (logHeightLeFinrank s e)).trans_eq (hgr s)) fun e => by rw [d.rank_app]; linarith [h.adjoinBound e]
  refine ⟨fin, hrk, torsionPoints, squeeze_zero (fun s => RealValuedLattice.valueNonneg_8 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.rank).const_mul 2)⟩
  have h₁ := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))
  have h₂ : FiniteMassSubmoduleSystem.rank (M := N) (⨆ e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e)) ≤
      FiniteMassSubmoduleSystem.rank (M := N) ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s) ⊓ d.app Unit (𝔟.fiber (homogeneousCoords s))) :=
    FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf (iSup_mono fun e => SubmoduleSystem.Sub.monoIdentity _ (le e)) (iSup_le (logHeightLeFinrank s)))
  rw [hgr, tendstoNhdsUniqueEq _ (valueNeZero_4 s), show (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank from hrk] at h₁
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq]
  linarith
end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
