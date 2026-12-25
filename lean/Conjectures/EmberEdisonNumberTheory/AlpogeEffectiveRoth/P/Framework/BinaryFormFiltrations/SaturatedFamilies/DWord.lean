module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SupUnivEqISupSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.FinInf
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace KroneckerWordTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem singleIdentityBound_4 {U U' hGt_10 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ hGt_10 (i + j)) (e e' n : ℕ) :
    ((piSubspace fun i : Fin e => U i).rectProd (piSubspace fun j : Fin e' => U' j)).map (finInf K e e' n) ≤
      piSubspace fun r : Fin n => hGt_10 r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffAndCongrSwap.1 hx
  refine (iffEquivIdentity _ _).2 fun r => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W (finInf K e e' n) x r) = ∑ q, finInf K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [arithmeticActionEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [finInf]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(iffEquivIdentity _ _).1 (col q.2) q.1, (iffEquivIdentity _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem submoduleSystem {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 Unit (A j)) :
    SubmoduleSystem.GeneratedBy 𝒰 J (piSubspace A) := by
  rw [piSubspace, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleSystem.GeneratedBy.infGtPow _ fun j _ => (hA j).comap _

theorem natDegreeLtAdd (D : Data M k) (n : ℕ) : D.vanishingPoly.natDegree + n < n + 2 * D.sumR + 1 := by
  have deg : D.vanishingPoly.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)
  rw [← Finset.mul_sum, ← Data.sumR] at deg
  omega

theorem addEqComapSubmodule (D : Data M k) {d n m N : ℕ} (hm : m = min d (2 * D.sumR)) (hN : N = n + 2 * D.sumR) :
    D.saturatedHullFamily (d + 1) (n + 1) = (D.generatedSections (m + 1) (N + 1)).comap (polyMulMatrix D.vanishingPoly (n + 1) (N + 1)) := by
  rw [hm, hN, Data.saturatedHullFamily, Nat.add_min_add_right, add_right_comm n 1]

structure UltrafilterTendstoTendstoCharZero (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data M k) : Prop where
  prod : SubSubmoduleSystemCondition 𝒰 𝒰'
  word : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((D.z v).step a)
  submoduleSystemStep_2 : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace UltrafilterTendstoTendstoCharZero
variable {D D' D'' : Data M k} (h : UltrafilterTendstoTendstoCharZero 𝒰 𝒰' D D' D'')
include h

theorem dEqAdd : D''.sumR = D.sumR + D'.sumR := by simp only [Data.sumR, h.R, Finset.sum_add_distrib]

theorem dEqMul : D''.vanishingPoly = D.vanishingPoly * D'.vanishingPoly := by
  simp only [Data.vanishingPoly, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem singleIdentityLeD (d d' : ℕ) : ((D.sections (d + 1)).rectProd (D'.sections (d' + 1))).map (finInf K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.sections (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (monoIdentity _ (singleIdentityBound_3 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.singleIdentityIdentity_4 (submoduleSystem fun _ => h.word v _) (submoduleSystem fun _ => h.submoduleSystemStep_2 v _), hIdentity, h.g', h.g'',
    finInfEqMatrix, ← hIdentity]
  refine monoIdentity _ (singleIdentityBound_4 (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (hGt_10 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (L2Filtration.stepBoundInProof_3 ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem singleIdentityLeD_2 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.generatedSections (d + 1) (n + 1)).rectProd (D'.generatedSections (d' + 1) (n' + 1))).map (finInf K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.generatedSections (d + d' + 1) (n + n' + 1) := by
  have word := (D.submoduleSystem_2 h.word 0 (d + 1)).2
  have submoduleSystemStep_2 := (D'.submoduleSystem_2 h.submoduleSystemStep_2 0 (d' + 1)).2
  refine comapSubmoduleIff.2 (h.prod.submoduleSystemLeB (fun _ => word.map _) (fun _ => submoduleSystemStep_2.map _) fun i j => ?_)
  rw [← comapSubmoduleIff, ← h.prod.singleIdentityIdentity_4 word submoduleSystemStep_2, hIdentity,
    finInfIdentity_2 (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← hIdentity, ← pow_add]
  exact (monoIdentity _ (h.singleIdentityLeD d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem finInfLeD (d d' n n' : ℕ) :
    ((D.saturatedHullFamily (d + 1) (n + 1)).rectProd (D'.saturatedHullFamily (d' + 1) (n' + 1))).map (finInf K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.saturatedHullFamily (d + d' + 1) (n + n' + 1) := by
  have dEqAdd := h.dEqAdd
  have le : min d (2 * D.sumR) + min d' (2 * D'.sumR) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.monotoneInProof_18 le _)
  rw [addEqComapSubmodule D rfl rfl, addEqComapSubmodule D' rfl rfl,
    addEqComapSubmodule D'' (m := min d (2 * D.sumR) + min d' (2 * D'.sumR)) (N := n + 2 * D.sumR + (n' + 2 * D'.sumR)) (by omega)
      (by omega), comapSubmoduleIff, comapEqV, h.dEqMul, ← finInfIdentity_2 (natDegreeLtAdd D n) (natDegreeLtAdd D' n'), ← comapEqV]
  exact (comapSubmoduleLeSingleIdentity ..).trans (monotoneSetoid _ (comapSubmoduleIff.1 (h.singleIdentityLeD_2 (by omega) (by omega))))

theorem ringHomBound {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.saturatedHull (d + 1)).fiber p ⊓ (D'.saturatedHull (d' + 1)).fiber p ≤ (D''.saturatedHull (d + d' + 1)).fiber p := by
  rw [D.isSaturatedIdentity _ hp, D'.isSaturatedIdentity _ hp, D''.isSaturatedIdentity _ hp]
  refine le_trans ?_ (monoIdentity _ (h.finInfLeD d d' d d'))
  rw [hIdentity, finInfEqSel, ← hIdentity,
    h.prod.singleIdentityIdentity_4 (D.submoduleSystem_2 h.word _ _).1 (D'.submoduleSystem_2 h.submoduleSystemStep_2 _ _).1]
  exact fun y hy => selIff.2 ⟨fun _ => y (), iffAndCongrSwap.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem polynomialIdentity_2 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.saturatedFiltration.fiber p).step a ⊓ (D'.saturatedFiltration.fiber p).step b ≤ (D''.saturatedFiltration.fiber p).step (a + b) := by
  have bot : ∀ E : Data M k, (E.saturatedHull 0).fiber p = ⊥ := fun E => by rw [E.isSaturatedIdentity _ hp, E.botIdentity_3, SubmoduleSystem.Sub.subEqBot_2]
  simp only [Data.stepIdentity_4]
  rcases ha : D.sectionCoeffCountAt a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.sectionCoeffCountAt b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.ringHomBound hp d d').trans (SaturatedFamily.iSupMonoSubmoduleSystemLe (D''.monotoneInProof_18 ?_) p)
  have ceil := Int.ceil_add_le a b
  have dEqAdd := h.dEqAdd
  simp only [Data.sectionCoeffCountAt] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p ⊞₂ D'.saturatedFiltration.fiber p :=
  (L2Filtration.zIdentity_6 (h.polynomialIdentity_2 hp) (by
    simp only [Data.sumIdentity_3 _ hp, h.z, L2Filtration.addIdentity, Finset.sum_add_distrib, le_refl])).symm
end UltrafilterTendstoTendstoCharZero

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
