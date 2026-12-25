module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)

theorem iffAndSelf {N : FiniteMassSubmoduleSystem.{0} K} {𝔞 : SaturatedFamily N} {𝔟 : SaturatedFamily M} (h : ∀ e, rank (𝔞.b e) = rank (𝔟.b e)) :
    𝔞.rank = 𝔟.rank ∧ (𝔞.HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ 𝔞.degree = 𝔟.degree := by
  simp only [SaturatedFamily.HasFiniteDegree, SaturatedFamily.degree, SaturatedFamily.rank, h, and_self]

theorem tendstoGtAtTop_23 (q : ℕ) : Tendsto (fun e => rank (𝔟.b (e + q)) - rank (𝔟.b e)) atTop (𝓝 (q * 𝔟.rank)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendstoGtAtTop_21.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.rank]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def evalEqZero_34 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotoneGtTrunc (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [powerSeriesIdentity_4 q e, ← truncIdentity_4 (e' := e + 1) (by simp), ← SubmoduleSystem.Sub.hIdentity]
    exact monoIdentity _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by simp; omega)

theorem leISupOfLeNatDegreeLe (p : K[X]) (e q : ℕ) : (𝔟.b e).map (polyMulMatrix p e q) ≤ evalEqZero_34 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← truncIdentity_4 le_rfl q, ← SubmoduleSystem.Sub.hIdentity]
  exact monoIdentity _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by omega)

theorem mulIdentity_670 (q : ℕ) : rank (evalEqZero_34 𝔟 q) = q * 𝔟.rank := by
  have h := (CompleteRankLattice.tendstoGtAtTop_7 (L := M.Sub (Fin q)) (monotoneGtTrunc 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendstoGtAtTop_23 𝔟 q)
  rw [comapSubmoduleInfCommEq (comapSubmoduleEqBot_5 q e) (comapSubmoduleEqSub_3 q e) (𝔟.b (e + q)),
    (FamDegNatDegreeTruncData.polynomialMvPolynomial_16 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem truncIdentity_6 {q q' : ℕ} (h : q ≤ q') : (evalEqZero_34 𝔟 q').map (trunc K q q') = evalEqZero_34 𝔟 q := by
  simp only [evalEqZero_34, submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity, truncIdentity_3 h]

theorem powBoundInProof_388 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (evalEqZero_34 𝔟 q).map (polyMulMatrix (r * X ^ i) q n) ≤ evalEqZero_34 𝔟 n := by
  simp only [evalEqZero_34, submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity, truncEqPow r hn]
  exact iSup_le fun e => leISupOfLeNatDegreeLe 𝔟 _ e n

theorem powBoundLeReflLe (r : K[X]) (q : ℕ) : (evalEqZero_34 𝔟 q).map (polyMulMatrix r q q) ≤ evalEqZero_34 𝔟 q := by
  simpa using powBoundInProof_388 𝔟 r (i := 0) (le_refl q)

theorem comapSubmoduleIdentity_45 (q i : ℕ) : (evalEqZero_34 𝔟 (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) = evalEqZero_34 𝔟 q := by
  refine (aEqB_9 (comapSubmoduleIff.1 ?_) ?_).symm
  · simpa using powBoundInProof_388 𝔟 1 (le_refl (q + i))
  · have h := comapSubmoduleInfCommEq (comapSubmoduleEqBot_5 i q) (comapSubmoduleEqSub_3 i q) (evalEqZero_34 𝔟 (q + i))
    rw [truncIdentity_6 𝔟 (Nat.le_add_left i q), mulIdentity_670, mulIdentity_670, Nat.cast_add] at h
    rw [mulIdentity_670]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrixIdentity_708 (e : ℕ) : (symPowMatrix g e)⁻¹ = symPowMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← matrixIdentity_16, Matrix.mul_nonsing_inv g hg.isUnit, matrixEqOne_3])

theorem comapSubmoduleEqMatrix {e : ℕ} (A : M.Sub (Fin e)) : A.comap (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e) := by
  rw [comapSubmoduleIdentity_24 (matrixNeZero_2 hg e), matrixIdentity_708 hg]

theorem famGtComapSubmodule_2 : GradedFamily.IsSaturated fun e => (𝔟.b e).comap (symPowMatrix g e) := by
  simp only [comapSubmoduleEqMatrix hg]
  simpa using 𝔟.sat.algebraMapInProof_7 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def chartImpl : SaturatedFamily M := ⟨_, famGtComapSubmodule_2 𝔟 hg⟩

theorem elimIdentity_2 (q : ℕ) : 𝔟.supportMemIdeal g q = evalEqZero_34 (chartImpl 𝔟 hg) q := rfl

theorem chartIdentity_4 : (chartImpl 𝔟 hg).rank = 𝔟.rank :=
  (iffAndSelf fun e => (subInfBotEq (comapSubmoduleEqBot_2 (matrixNeZero_2 hg e)) _).symm.trans
    (congrArg rank (comapSubmoduleEqA_2 (matrixNeZero_2 hg e) _))).1

theorem mulIdentity_17 (q : ℕ) : rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := by rw [elimIdentity_2 𝔟 hg, mulIdentity_670, chartIdentity_4]

theorem comapSubmoduleIdentity_19 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixInProof_66 g q e) = (A.comap (symPowMatrix g e)).map (trunc K q e) := by
  rw [comapSubmoduleIdentity_24 (matrixNeZero_2 hg e), SubmoduleSystem.Sub.hIdentity, matrixInProof_66]

omit hg in
theorem matrixEqDet_17 (e : ℕ) : monomialRow (onePointMatrix g) e * symPowMatrix g e = g.det ^ (e - 1) • (coordImpl K 1 0 * trunc K 1 e) := by
  rw [matrixIdentity_38]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [monomialRow, onePointMatrix, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coordImpl, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem coordIdentity : (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g) := by
  rw [SaturatedFamily.supportMemIdeal, submoduleSystemEqSub]
  refine iSup_congr fun e => ?_
  rw [SubmoduleSystem.Sub.hIdentity, ← smulMemMapSmulEq (hg.isUnit.pow (e - 1)), ← matrixEqDet_17, ← SubmoduleSystem.Sub.hIdentity,
    comapSubmoduleEqA_2 (matrixNeZero_2 hg e)]

omit hg in
theorem truncLe {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (piSubspace fun _ => S).map t ≤ piSubspace fun _ => S := by
  have h : ∀ n, (piSubspace fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    aEqB fun x => (iffEquivIdentity _ x).trans aevalMemSubmodule_3.symm
  rw [h, h]
  exact arithmeticActionSumMemLe t S

theorem constIdentity (S : M.Sub Unit) (q : ℕ) : (SaturatedFamily.const S).supportMemIdeal g q = piSubspace fun _ => S := by
  refine aEqB_9 (iSup_le fun e => ?_) ?_
  · rw [← comapSubmoduleIdentity_19 hg]
    exact truncLe _ S
  · simp [sumIdentity_7, mulIdentity_17 _ hg, SaturatedFamily.constIdentity_3]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
