module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

private theorem arithmeticActionToF (q : ℕ) (x : Fin (q + 1) → M.W) : arithmeticAction M.W (coordImpl K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [arithmeticActionEqSum, coordImpl]

private theorem coordIdentity_14 (q : ℕ) : coordImpl K (q + 1) 0 = coordImpl K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coordImpl, trunc, eq_comm]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem addBound_426 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g (q + 1) X ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) + 𝔟.truncInProof g q fun i => X (i + 1) := by
  have lead : (𝔟.supportMemIdeal g (q + 1)).map (coordImpl K (q + 1) 0) = 𝔟.fiber (onePointMatrix g) := by
    rw [coordIdentity_14, ← Sub.hIdentity, 𝔟.truncIdentity hg (by omega), 𝔟.coordIdentity hg]
  have sumMemSubmodule_2 := 𝔟.addIdentity_150 hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at sumMemSubmodule_2
  rw [← sumMemSubmodule_2, truncInProof, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (coordImpl K (q + 1) 0), truncInProof, inf_assoc]
  refine add_le_add (FiniteMassSubmoduleSystem.strictMono_rank.monotone ((leInfInfLeLeftLe _ _ _).trans (inf_le_inf lead.le ?_)))
    (FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_left _ fun x hx => (iffEquivIdentity _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticActionToF]
    exact (iffEquivIdentity _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (iffEquivIdentity _ x).1 hx.1 i.succ) i
    exact arithmeticActionToF q x ▸ hx.2

theorem sumBound_128 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g q X ≤ ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [valueEqZero_173]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.addBound_426 hg q X).trans (add_le_add_right (ih _) _)

theorem mulIdentityEq_4 : FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := by
  simpa [truncInProof, subEqTop, 𝔟.mulIdentity_17 hg] using (𝔟.arithmeticActionCoordEq hg fun _ => ⊤).symm

theorem sumIdentity_382 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.truncInProof g q X = ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [valueEqZero_173]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.addIdentity_150 hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, FiniteMassSubmoduleSystem.rank_bot]
    · simp [truncInProof, h, subEqTop, 𝔟.mulIdentity_17 hg, 𝔟.mulIdentityEq_4 hg]

theorem matrixBound_138 (z : M.F) (q : ℕ) : 𝔟.matrixInProof_209 g z q ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z * q := by
  have const : ∀ (y : M.F) a, (SaturatedFamily.const (𝔟.fiber (onePointMatrix g))).stepInProof_5 g q y a =
      ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [stepInProof_5, truncInProof, constIdentity _ hg, submoduleSystemSubGt, sumIdentity_7]
  rw [← constEqMatrix_3 hg, integrableEqStep_2, integrableEqStep_2]
  refine integral_mono (integrableGtStep_11 _ g q z 0) (integrableGtStep_11 _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.sumBound_128 hg q fun i => z.step (a - i))
    (𝔟.sumIdentity_382 hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => L2Filtration.constEqTop_2 (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (L2Filtration.constEqBot_3 h)

theorem matrixBound_3 (z : M.F) : 𝔟.isIntegralToSubring g z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  refine le_of_tendsto (𝔟.tendstoGtMatrix_3 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.matrixBound_138 hg z q)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
