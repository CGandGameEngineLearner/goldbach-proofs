module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms Classical
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev onePoint_2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section monotoneInProof_97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem imageIdentityMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobeniusLimit p N w s) = radius (frobeniusLimit p N z s) := by
  rw [← imageIdentity p N z s γ, sqEqSqValueNonnegEq p N w s (γ • s), hN]
  refine congrArg radius (rangeConditionOnePointEq p N _ _ _ fun v hvImpl => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hvImpl)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem onePointIdentity_21 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    radius (frobeniusLimit p (onePoint_2 K) w s) = radius (frobeniusLimit p (onePoint_2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageIdentityMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem onePointIdentity_23 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    radius (frobeniusLimit p (onePoint_2 K) w s) = radius (frobeniusLimit p (onePoint_2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageIdentityMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end monotoneInProof_97

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zModEqOnePoint_3 : onePointEmbedding 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    onePointEmbedding 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ onePointEmbedding (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem onePointIdentity_35 : onePoint_7 2 K = onePoint_2 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [onePoint_7, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint_3.1, zModEqOnePoint_3.2.1, zModEqOnePoint_3.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem onePointIdentity_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobeniusLimit 2 (onePoint_7 2 K) (onePoint_6 2 y) s = frobeniusLimit 2 (onePoint_2 K) w s := by
  rw [onePointIdentity_35]
  refine rangeConditionOnePointEq 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zModEqOnePoint_3 (K := K).1 ▸ leftInverseInvFunInjective y _, zModEqOnePoint_3 (K := K).2.1 ▸ leftInverseInvFunInjective y _, leftInverseInvFunInjective y ∞⟩

theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobeniusLimit 2 (onePoint_7 2 K) (onePoint_12 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [onePoint_12, onePointIdentity_40 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    offRangeConditionEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), injInjectiveEq 2 _ s ne]
  simp

theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobeniusLimit 2 (onePoint_2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobeniusLimit 2 (onePoint_7 2 K) (onePoint_6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, onePointIdentity_40 h₀ h₁ h]
  let c : TopIntSmulSubData M := ⟨0, 0, 0, boxEqTop 0, IsIntegerStepWithin.aevalIff⟩
  have count := finsuppEqAdd (p := 2) 0 c z ∞
  simp only [c, RadialMetricAction.valueEqZero_10, boxEqTop, valueEqZero_8, submonoidEnd.submonoidEndAevalIffEq _ _ _ c rfl, submoduleIdentity_2, submoduleIdentity_7 2 _ _ ∞, onePointElimEq,
    onePoint_13, three] at count
  simpa using count
end Two

end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
