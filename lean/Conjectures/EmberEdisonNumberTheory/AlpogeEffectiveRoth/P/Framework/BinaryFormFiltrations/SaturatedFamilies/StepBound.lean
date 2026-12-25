module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace AntiSumRangeSuccTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : Data M k)

theorem comapDistinctEqAdd (j : ℕ) : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
  rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem valueNeZero_82 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem submoduleMemSum (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    submoduleInProof_28.inlIdentity (1 + ∑ v, j v) (∏ v, rowPolynomial (D.g v) 0 ^ j v) w ∈ (D.sections (1 + ∑ v, j v)).1 := by
  refine FiniteMassSubmoduleSystem.iffIInfLeOfFinite.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine submoduleInProof_28.inlIdentityMembership (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (submoduleInProof_28.degreeLtE ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => submoduleInProof_28.natDegreeLeN (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem evalNeZero_10 : ∃ p, D.subalgebraMvPolynomial p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => ValCastSuccValSuccTheory.addNeZero_2 (valueNeZero_82 D v)).exists
  exact ⟨homogeneousCoords s, valueNeZero_4 s, hs⟩

theorem isSaturatedEqConst : D.saturatedHull 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e => (D.botIdentity_3 e).trans (SaturatedFamily.constEqBot_2 e).symm)
theorem isSaturatedEqConst_2 {e : ℕ} (he : 2 * D.sumR < e) : D.saturatedHull e = SaturatedFamily.const ⊤ :=
  SaturatedFamily.ext (funext fun e' => (D.topIdentity_5 he e').trans (SaturatedFamily.constEqTop e').symm)
theorem isSaturatedBound_2 {e e' : ℕ} (h : e ≤ e') : D.saturatedHull e ≤ D.saturatedHull e' := D.monotoneInProof_18 h

theorem isSaturatedHs (𝔟 : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + 1) ⊓ D.sections (e + 1)) ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) + (𝔟.degreeOfLeN (D.saturatedHull (e + 1))).rank := by
  obtain ⟨s, hs⟩ := evalNeZero_10 D
  have hs' : D.subalgebraMvPolynomial (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data.natDegreeNeEval] at h ⊢
    linear_combination -h)⟩
  rw [ValCastSuccValSuccTheory.comapSubmoduleEq hs.1, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, 𝔟.sat _ _ e (ValCastSuccValSuccTheory.valueNeZero_37 hs.1), D.comapSubmoduleIdentity_5 hs', add_comm,
    ← SaturatedFamily.tendstoNhdsUniqueEq _ hs.1]
  refine add_le_add le_rfl (FiniteMassSubmoduleSystem.strictMono_rank.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (SubmoduleSystem.Sub.monoIdentity _ ?_)))
  exact inf_le_inf_left _ (D.leRflMonotoneLe le_rfl)

theorem rangeIsSaturated (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) ≤
    ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedHull (j + 1)).fiber p) := by
  induction e with
  | zero => simp [ValCastSuccValSuccTheory.valueEqZero_77]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (isSaturatedHs D 𝔟 e).trans (add_le_add ih (SaturatedFamily.leInfInfLeLeftLe_2 _ _ hp))

theorem stepLeIsSaturated (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.saturatedHull (1 + ∑ v, j v)).fiber p := by
  intro x hx
  have sat := ComapEqTruncTheory.FamDegNatDegreeTruncData.inlMemInr (a := D.saturatedHullFamily (1 + ∑ v, j v)) Finset.univ fun v =>
    (ComapEqTruncTheory.FamDegNatDegreeTruncData.natDegreeNeEval (D.isSaturated_3 _) (valueNeZero_82 D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.saturatedHullFamily (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
    convert D.leRflMonotoneLe le_rfl (submoduleMemSum D j (w := x ()) (FiniteMassSubmoduleSystem.iffIInfLeOfFinite.1 hx)) using 1
    funext r
    simp [arithmeticActionEqSum, polyMulMatrix, submoduleInProof_28.inlIdentity, rowPolynomial]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.saturatedHull (1 + ∑ v, j v)).b e).map (monomialRow p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [arithmeticActionEqSum, monomialRow]

theorem stepBoundInProof_30 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.saturatedFiltration.fiber p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have subMembership : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.sumR - (∑ v, j v : ℕ) := by
      rw [Data.sumR, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => subMembership v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.saturatedFiltration.fiber p).anti le)
    change _ ≤ (D.saturatedHull (D.sectionCoeffCountAt _)).fiber p
    rw [comapDistinctEqAdd, add_comm]
    exact (iInf_mono fun v => by rw [subMembership, ← (D.int v).1]).trans (stepLeIsSaturated D j p)
  · obtain ⟨v, hvImpl⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hvImpl)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end AntiSumRangeSuccTheory
end BinaryForms
end ArithmeticProofFramework
