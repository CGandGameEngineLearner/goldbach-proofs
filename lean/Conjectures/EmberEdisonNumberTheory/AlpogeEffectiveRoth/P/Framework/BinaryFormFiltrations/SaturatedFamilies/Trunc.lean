module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

theorem arithmeticActionEqCastLE (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem arithmeticActionCons (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [arithmeticActionEqSum]
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def truncInProof (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g q ⊓ piSubspace fun i : Fin q => X i)

theorem valueEqZero_173 (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g 0 X = 0 := by
  rw [truncInProof, sIdentity_2 (_ ⊓ _) ⊥, FiniteMassSubmoduleSystem.rank_bot]

theorem addIdentity_212 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q X + 𝔟.rank := by
  have pre : (piSubspace fun i : Fin (q + 1) => X i) = (piSubspace fun i : Fin q => X i).comap (trunc K q (q + 1)) := by
    refine aEqB fun x => ?_
    simp only [Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, arithmeticActionEqCastLE, Fin.forall_fin_succ', Fin.val_last, h, Sub.xMemSub, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have fueterPolyaConjectureStatement := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)) (𝔟.supportMemIdeal g (q + 1))
  rw [𝔟.truncIdentity hg q.le_succ, 𝔟.mulIdentity_17 hg, 𝔟.mulIdentity_17 hg] at fueterPolyaConjectureStatement
  rw [truncInProof, truncInProof, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)), pre, comapSubmoduleIdentity_2, 𝔟.truncIdentity hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.monotoneSetoid _ bot_le)]
  push_cast at fueterPolyaConjectureStatement
  linarith

theorem addIdentity_150 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q fun i => X (i + 1) := by
  rw [truncInProof, truncInProof, ← FiniteMassSubmoduleSystem.subInfBotEq (submoduleSystemSub_5 (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.comapSubmoduleIdentity_12 hg q 1, inf_comm (Sub.comap _ _), comapSubmoduleIdentity_2, inf_comm]
  congr 2
  refine aEqB fun x => ?_
  simp only [Sub.specIffTop, iffEquivIdentity, arithmeticActionCons, Fin.forall_fin_succ, Fin.val_zero, h, Sub.subIff_3, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem addIdentity_177 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q X + n * 𝔟.rank := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.addIdentity_212 hg (h _ (by omega)), ih]; push_cast; ring

theorem addIdentity_246 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.addIdentity_150 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem arithmeticActionCoordEq (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g 1 X = FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, arithmeticAction M.W (coordImpl K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [arithmeticActionEqSum, coordImpl]
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (coordImpl K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.submoduleSystemIffArithmeticAction, co] at hx
    exact Sub.subIff_3.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.subIff_3.1 hx) ())
  rw [truncInProof, ← FiniteMassSubmoduleSystem.subInfBotEq ker, ← 𝔟.coordIdentity hg, ← comapSubmoduleIdentity_2]
  congr 3
  exact aEqB fun x => by simp [iffEquivIdentity, co]

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
