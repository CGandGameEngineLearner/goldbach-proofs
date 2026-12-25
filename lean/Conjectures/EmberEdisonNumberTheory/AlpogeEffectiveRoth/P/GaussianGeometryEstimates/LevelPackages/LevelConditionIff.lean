import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ

open scoped NNReal
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section ValuationSubringSurjectiveCondition
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem topBotEqZ (top bot : B → σ) {c : B → ℤ}
    (Z : σ → submoduleInProof_63) (hc : ∀ β, c β = 0) : submoduleInProof_211 (topBot_5 top bot c) Z = Z := by
  funext α ω
  simp [submoduleInProof_211, topBot_5, hc]

private theorem topBotEqBot {top bot : B → σ} (hs : InjectiveTopCondition top bot)
    (c : B → ℤ) (Z : σ → submoduleInProof_63) (β : B) :
    submoduleInProof_211 (topBot_5 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [submoduleInProof_211, topBot_5, hs.2]

private theorem topBotIdentity_3 [DecidableEq B] {top bot : B → σ}
    (hs : InjectiveTopCondition top bot) (c : B → ℤ) (Z : σ → submoduleInProof_63) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      submoduleInProof_131 (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [submoduleInProof_131, topBotEqBot hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, submoduleInProof_211, topBot_5, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, submoduleInProof_211, topBot_5]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end ValuationSubringSurjectiveCondition

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

theorem AddBoundPowBoundLevelLamLevelData.existsSubgroupEquivTopBot (h : K.AddBoundPowBoundLevelLamLevelData) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → submoduleInProof_63} {z : σ → ℝ}
    (hs : InjectiveTopCondition top bot) (hB : Fintype.card B ≤ K.Q) (hZImpl : LocMeasureCondition_4 Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.realInProof_15) ≤ Real.exp (z (top β))) :
    ∃ g : subgroupEquiv, ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_211 (topBot_5 top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, botInProof_3, hZInProof⟩ := submoduleConditionLocMeasure
  set ε := 2 * Real.exp (-K.realInProof_15)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.realInProof_15 + (-K.realInProof_15 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.realInProof_15) * Real.exp (-K.realInProof_15 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.realInProof_15)) *
            Real.exp (-K.realInProof_15 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.realInProof_15 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      LocMeasureCondition_4 (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [topBotEqZ] using hZImpl
    | insert b s hb ih =>
      rw [topBotIdentity_3 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := botInProof_3 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := hZInProof Z _ z 0 _ hZImpl (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.powBoundInProof_37 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.realInProof_15) := Real.exp_pos _
  nlinarith [h.arithmeticOrder.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem levelConditionIff_2 {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : InjectiveTopCondition top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) :
    K.LevelCondition (submoduleInProof_211 (topBot_5 top bot c) Z) a y e i m ↔ K.LevelCondition Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botInProof_3, -⟩ :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level
      (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [topBotEqZ]
    | insert b s hb ih =>
      rw [topBotIdentity_3 hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, submoduleInProof_131]
      · have h := botInProof_3 K.level
          (submoduleInProof_211 (topBot_5 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem levelConditionIff {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : matrixInProof_2 dep → submoduleInProof_63) (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.FamElimInrDepNilData.submatrixIdentity β) = 0) :
    K.LevelCondition (G.finrankIdentity dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.LevelCondition F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.finrankIdentity dep z F =
      submoduleInProof_211 (topBot_5 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) (fun β => (β, true))
        fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.finrankIdentity, submoduleInProof_211, topBot_5]
  rw [hfr]
  refine levelConditionIff_2 _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end LevelLevelData

end ExplicitBounds.PrimeLevels
