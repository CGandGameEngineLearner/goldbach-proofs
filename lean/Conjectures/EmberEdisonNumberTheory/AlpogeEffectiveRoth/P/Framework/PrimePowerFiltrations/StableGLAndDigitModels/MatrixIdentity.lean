module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem invFunInProof_4 (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v
theorem subfieldInvFunMem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (onePointEmbedding (K := PrimeFieldClosure p) p), P (Function.invFun (onePointEmbedding p) w) := fun w hw => by
  obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_map.1 hw
  rw [invFunInProof_4]
  exact h v hvImpl
theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) (s) : fibZMod p C z s = fibZMod p C z' s := rangeConditionOnePointEq p _ _ _ _ (subfieldInvFunMem h)
theorem sumBound_10 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  simpa only [fibZMod, Finset.sum_map, invFunInProof_4] using
    matrixBound_6 p (C.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) u
theorem emptyEqZero_2 (z : OnePoint (ZMod p) → M.F) (s) : fibZMod p ∅ z s = 0 :=
  iffDistEqZeroDistIdentity.1 (le_antisymm (sumBound_5 p _ _ _) (valueNonneg _))
theorem invFunMemMapEq {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : fibZMod p C z s = z a := by
  rw [fibZMod, offRangeConditionEq p _ _ (N := {onePointEmbedding p a}) (by simpa using ha), rangeConditionInjectiveOfEq, invFunInProof_4]
  intro w hw hNeInProof
  obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_map.1 hw
  rw [invFunInProof_4]
  exact h0 v hvImpl fun e => hNeInProof (by simp [e])

variable {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ C, L2Filtration.PairingsCancelOnSteps n n' (z v))
include hn hk
theorem cardIdentityCard (s) : L2Filtration.PairingsCancelOnSteps n n' (fibZMod p C z s) := onePointLab p _ _ _ hn (subfieldInvFunMem hk)
theorem cardIdentity_13 (c : ℝ≥0) (s) : fibZMod p C (fun v => z v ⊞₂ c • n) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [fibZMod, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sumIdentity_6 p (C.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) hn (subfieldInvFunMem hk) fun _ => c
theorem matrixIdentity_174 (s) : conePairing n (fibZMod p C z s) = ∑ v ∈ C, conePairing n (z v) := by
  have h₁ := sumBound_10 C z s n
  have h₂ := sumBound_10 C z s n'
  have h₃ := (hn.sEqStep _).1 (cardIdentityCard hn hk s)
  have h₄ : ∑ v ∈ C, conePairing (z v) n + ∑ v ∈ C, conePairing (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvImpl => (hn.sEqStep _).1 (hk v hvImpl)
  simp only [matrixIdentity n]
  linarith

end ArithmeticProofFramework.ResidueGeometry
