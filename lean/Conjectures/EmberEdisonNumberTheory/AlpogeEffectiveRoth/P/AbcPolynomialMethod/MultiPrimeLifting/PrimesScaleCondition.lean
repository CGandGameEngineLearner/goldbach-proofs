import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale

open scoped NNReal
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def PrimesScaleCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n),
  ∀ P ∈ primesInProof_5 W.scale,
  SubmoduleZModSmulOnePointData (W.matrixNeZero P) (zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3) (subringMembership_3 W.scale W.subringMembershipScale_3)
    (leCeilPrimes W.naturalInProof_14 W.scale) ∧
  PrimePowerModules.ValuationSubringMvPolynomial (W.hResIdentity P) (PrimePowerModules.zetaInProof (subringMembership W.scale) W.subringMembershipScale_3) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), IsUniformLocal (fun ω α => E α ω) →
    dist (W.hResIdentity P E a) (W.matrixNeZero P E a) ≤ W.subringMembershipScale * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), IsUniformLocal (fun ω α => E α ω) →
    W.matrixNeZero P (fun α ω => β α * E α ω) a = W.matrixNeZero P E a

theorem hPMemIcc : PrimesScaleCondition_2 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := W.logInProof_11.matrixNeZero
  have topInProof_65 := (measurableSetInProof_35 P hlo hhi).2
  have hComapSubmoduleIdentity_2 := W.comapSubmodule_3 P hlo hhi
  refine ⟨?_, hComapSubmoduleIdentity_2.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [topInProof_65]
    exact sumMembership_5 _ _ (valueNonneg_19 W.logInProof_11.largeImpl) fun x hx =>
      ⟨(W.logInProof_11.mem x hx).1, (W.logInProof_11.mem x hx).2.trans logBound_17⟩
  · refine (hComapSubmoduleIdentity_2.isOpenMemTarget E a hE).trans_eq ?_
    rw [RootAckScaleLargeScaleData.subringMembershipScale]
    push_cast
    ring
  · rw [topInProof_65]
    exact (𝒥 P hlo hhi).unit E _ β hE

end ExplicitBounds
