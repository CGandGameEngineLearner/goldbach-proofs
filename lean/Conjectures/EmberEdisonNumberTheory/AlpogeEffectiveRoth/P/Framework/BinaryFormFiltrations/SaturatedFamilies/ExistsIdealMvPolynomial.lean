module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ConstSubSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

def maximalIdealMembership (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => piSubspace fun j : Fin e => U j

theorem sumArithmeticActionLe (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (maximalIdealMembership U e).map T ≤ maximalIdealMembership U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticActionEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((iffEquivIdentity _ x).1 hx j))

theorem truncBound (hU : Monotone U) (q e : ℕ) : (maximalIdealMembership U e).map (trunc K q e) ≤ maximalIdealMembership U q :=
  sumArithmeticActionLe hU fun _ _ h => ite_eq_right h.ne

theorem matrixInProof_623 (hU : Monotone U) : (maximalIdealMembership U).FamIsSaturatedCondition := fun α β e =>
  sumArithmeticActionLe hU fun i j h => by simp [linearMulMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comapSubmoduleIdentity_78 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (maximalIdealMembership U (e + 1)).comap (linearMulMatrix α β e) = maximalIdealMembership U e := by
  refine le_antisymm ?_ (comapSubmoduleIff.1 (matrixInProof_623 hU α β e))
  refine (monotoneSetoid _ (comapSubmoduleIff.1 (truncBound hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * linearMulMatrix α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [supportMonomialEqSucc, trunc]
  rw [comapEqV]
  refine comapSubmoduleIdentity_27 (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comapSubmoduleIdentity_74 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    maximalIdealMembership U e = (maximalIdealMembership U q).comap (trunc K q e) := by
  refine le_antisymm (comapSubmoduleIff.1 (truncBound hU q e)) fun x hx => (iffEquivIdentity _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : arithmeticAction M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [arithmeticActionEqSum, trunc, Fin.val_inj]
    simpa only [coeff] using (iffEquivIdentity _ _).1 (submoduleSystemIffArithmeticAction.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (xMemSub _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def existsIdealMvPolynomial (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => (maximalIdealMembership U e).map (symPowMatrix g e)

theorem comapSubmoduleIdentity_28 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    existsIdealMvPolynomial g U e = (maximalIdealMembership U q).comap (matrixInProof_66 g q e) := by
  have unit := (matrixNeZero_2 hg e).isUnit
  rw [existsIdealMvPolynomial, comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    comapSubmoduleIdentity_74 hU hq e, comapEqV, matrixInProof_66]

theorem matrixIdentity_458 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : linearMulMatrix α β e * symPowMatrix g e = symPowMatrix g (e + 1) *
    linearMulMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [ValCastSuccValSuccTheory.addIdentity_104]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem hIdentityMatrixIdentity (hg : g.det ≠ 0) (hU : Monotone U) : (existsIdealMvPolynomial g U).FamIsSaturatedCondition := fun α β e => by
  rw [existsIdealMvPolynomial, existsIdealMvPolynomial, hIdentity, matrixIdentity_458 hg, ← hIdentity]
  exact monoIdentity _ (matrixInProof_623 hU _ _ e)

theorem comapSubmoduleIdentity_23 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (existsIdealMvPolynomial g U (e + 1)).comap (linearMulMatrix α β e) = existsIdealMvPolynomial g U e := by
  rw [← comapSubmoduleEqA_2 (matrixNeZero_2 hg e) (comap _ _), comapEqV, matrixIdentity_458 hg, ← comapEqV, existsIdealMvPolynomial,
    comapSubmoduleEqA (matrixNeZero_2 hg _), comapSubmoduleIdentity_78 hU _ (div_ne_zero h hg), existsIdealMvPolynomial]

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
