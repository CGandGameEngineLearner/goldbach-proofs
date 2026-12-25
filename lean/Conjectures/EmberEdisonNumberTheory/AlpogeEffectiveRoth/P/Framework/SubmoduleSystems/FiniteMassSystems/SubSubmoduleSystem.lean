module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R]

theorem relGt_2 (M : MeasuredSubmoduleSystem.{u} R) (c : ℝ≥0) : SubmoduleSystemRelSubRelMapData_2 M.toSubmoduleSystem fun A B => c * M.rel A B where
  relEqZero h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  hRelIdentity A B := by rw [M.rel_inf]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem eNNRealMulISupNe_2 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendstoGtAtTop_100 (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem relGt_3 (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (eNNRealMulISupNe_2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendstoGtAtTop_100 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (eNNRealMulISupNe_2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendstoGtAtTop_100 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section Matrix2g
variable {κ : Type} [Fintype κ]

theorem submoduleSystemGtRel_3 (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) :
    SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.sNeMass A B hBA) fun S T => M.rel (subInProof_58 S) (subInProof_58 T) where
  relEqZero h := M.rel_eq_zero_of_le (iffSubmoduleIffSub.2 h)
  hRelIdentity S T := by rw [subtypeSubmoduleIdentityEq_2, M.rel_inf]
  rel_add h h' := M.rel_add (iffSubmoduleIffSub.2 h) (iffSubmoduleIffSub.2 h')
  rel_map t S T := by
    rw [subtypeSubmoduleIdentityEq_3, matrixIdentity_187, comapSubmoduleIdentity_22, sup_assoc, sup_eq_right.2 (subIdentityBotLeLe T), M.rel_map]
    refine M.relIdentity_3 ?_
    rw [inf_comm (Sub.comap _ _), ← inf_assoc, inf_eq_left.2 (leTopSubIdentityLe S)]

theorem submoduleSystemGtRel_4 (M : CompleteMeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T => M.rel (subInProof_58 S) (subInProof_58 T)) h') where
  strict e := iffSubmoduleIffSub.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => subInProof_58 (S n)) (fun _ _ l => iffSubmoduleIffSub.2 (hS l)) hb
        have low : B.mvPolynomialIffEval _ ≤ X := (subIdentityBotLeLe (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.mvPolynomialIffEval _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.relBound X (leTopSubIdentityLe (S n))
        refine ⟨subInProof_67 hBA X, ?_⟩
        change (∀ n, M.rel _ (subInProof_58 _) = 0) ∧ Tendsto (fun n => M.rel (subInProof_58 _) _) _ _
        rw [xIdentity_36 low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => subInProof_58 (S n)) (fun _ _ l => iffSubmoduleIffSub.2 (hS l)) hb
        have high : X ≤ A.mvPolynomialIffEval _ := (M.strict (h₀ 0)).trans (leTopSubIdentityLe (S 0))
        have low : B.mvPolynomialIffEval _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.relBound_3 (subIdentityBotLeLe (S n)) X
        refine ⟨subInProof_67 hBA X, ?_⟩
        change (∀ n, M.rel (subInProof_58 _) _ = 0) ∧ Tendsto (fun n => M.rel _ (subInProof_58 _)) _ _
        rw [xIdentity_36 low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (subInProof_58 _) (subInProof_58 _) ≠ ∞
    rw [subIdentity_24, subIdentity_27, M.relEqCard_2]
    simpa using h
end Matrix2g

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubmoduleSystem.{u} R}
def subSubmoduleSystem_2 (N : J → SubmoduleSystem.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (SubmoduleSystem.productSubmodules N).Sub ι where
  toFun := productSubmodulesSub
  invFun := subInProof_52
  left_inv := sIdentity_10
  right_inv := aIdentity_11
  map_rel_iff' := iffSubIffSub
theorem monotoneSubmoduleSystemLe {A B : (SubmoduleSystem.productSubmodules N).Sub ι} (h : A ≤ B) (j : J) : subInProof_52 A j ≤ subInProof_52 B j :=
  (subSubmoduleSystem_2 N ι).symm.monotone h j
theorem mapInfSubmoduleSystemEq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : subInProof_52 (A ⊓ B) j = subInProof_52 A j ⊓ subInProof_52 B j :=
  congrFun ((subSubmoduleSystem_2 N ι).symm.map_inf A B) j
theorem mapSupMatrixEq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : subInProof_52 (A ⊔ B) j = subInProof_52 A j ⊔ subInProof_52 B j :=
  congrFun ((subSubmoduleSystem_2 N ι).symm.map_sup A B) j
theorem convLhsMatrixEq (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : subInProof_52 (A.map t) j = (subInProof_52 A j).map t := by
  conv_lhs => rw [← aIdentity_11 A, ← subTheoreGt, sIdentity_10]
theorem comapSubmoduleIdentity_63 (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub κ) (j : J) :
    subInProof_52 (A.comap t) j = (subInProof_52 A j).comap t := by
  conv_lhs => rw [← aIdentity_11 A, ← comapSubmoduleIdentity_9, sIdentity_10]
end Comp

variable [Fintype J]
theorem submoduleSystemGtRel (M : J → FiniteMassSubmoduleSystem.{u} R) : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    fun A B => ∑ j, (M j).rel (subInProof_52 A j) (subInProof_52 B j) where
  relEqZero h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (monotoneSubmoduleSystemLe h j)
  hRelIdentity A B := by simp only [mapInfSubmoduleSystemEq, MeasuredSubmoduleSystem.rel_inf]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (monotoneSubmoduleSystemLe h j) (monotoneSubmoduleSystemLe h' j)
  rel_map t A B := by simp only [mapSupMatrixEq, convLhsMatrixEq, comapSubmoduleIdentity_63, MeasuredSubmoduleSystem.rel_map]

private theorem neTopOfLeNeTopISupMonoNe {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendstoGtAtTop_99 {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem submoduleSystemGtRel_2 (M : J → FiniteMassSubmoduleSystem.{u} R) (h) : StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (subInProof_52 A j) (subInProof_52 B j)) h) where
  strict {_ _ A B} e := (subSubmoduleSystem_2 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => subInProof_52 (A n) j)
          (fun _ _ l => monotoneSubmoduleSystemLe (hA l) j) (neTopOfLeNeTopISupMonoNe hb j)
        refine ⟨productSubmodulesSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [sIdentity_10, h₀]
        · exact tendstoGtAtTop_99 fun j => by simpa only [sIdentity_10] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => subInProof_52 (A n) j)
          (fun _ _ l => monotoneSubmoduleSystemLe (hA l) j) (neTopOfLeNeTopISupMonoNe hb j)
        refine ⟨productSubmodulesSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [sIdentity_10, h₀]
        · exact tendstoGtAtTop_99 fun j => by simpa only [sIdentity_10] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FiniteMassSubmoduleSystem.relDistinct _ _

end Pi

end ArithmeticProofFramework.MapRelIffMapInfTheory
