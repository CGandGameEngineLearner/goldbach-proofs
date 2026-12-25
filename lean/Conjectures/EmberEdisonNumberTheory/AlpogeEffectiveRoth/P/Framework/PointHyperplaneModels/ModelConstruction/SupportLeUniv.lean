module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {Q : SubDegLowFlagData a}

def supportLeUniv (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (BotStepLinesCases Q B)

variable {B B' C : submoduleAddSubmonoid p} {ξ : M.F} {d : FpSpace p}
theorem epsilonSpec (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : BotStepLinesCases Q B (supportLeUniv Q B) :=
  Classical.epsilon_spec (cardNeZero Q B)

variable (hQ : Q.AtTopHQCondition)
include hQ
theorem botEqZero_5 : supportLeUniv Q ⊥ = 0 := (epsilonSpec Q ⊥).isomorphicImpl hQ .bot
theorem epsilonSpecIsomorphicEq [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : supportLeUniv Q (aevalNeIdeal d ⊔ B) = Q.F d ⊞₂ supportLeUniv Q B :=
  (epsilonSpec Q _).isomorphicImpl hQ ((epsilonSpec Q B).step hd)
theorem finiteDimensionalZModEq_2 (hd : d ≠ 0) : supportLeUniv Q (aevalNeIdeal d) = Q.F d := by
  simpa [botEqZero_5 hQ] using epsilonSpecIsomorphicEq hQ (B := ⊥) (d := d) (by simpa using hd)
theorem toLinearMapIdentity_3 (g : eventuallyFixingGL p) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] :
    a.smul g (supportLeUniv Q B) = supportLeUniv Q (B.map g.1.toLinearMap) := ((epsilonSpec Q B).map g).isomorphicImpl hQ (epsilonSpec Q _)
theorem powEqFinrank_3 (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : radius (supportLeUniv Q B) ^ 2 = sNeMass Q * finrank (ZMod p) B :=
  (epsilonSpec Q B).powEqFinrank hQ
theorem matrixBound_213 [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    conePairing ξ (supportLeUniv Q C) - t * finrank (ZMod p) C ≤ conePairing ξ (supportLeUniv Q B) - t * finrank (ZMod p) B := by
  refine submoduleFgIffFiniteDimensional (P := fun D => _ ≤ conePairing ξ (supportLeUniv Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [epsilonSpecIsomorphicEq hQ hd', finrankIdentity_9 hd']
  linarith [matrixBound ξ (Q.F d) (supportLeUniv Q D), ht d hd (dNeZero hd')]
theorem matrixEqFinrank_2 [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    conePairing (supportLeUniv Q C) (supportLeUniv Q B) = sNeMass Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (epsilonSpec Q B).finrankZModMem hQ
  have up := matrixBound_213 hQ le lines
  rw [matrixEqPow, powEqFinrank_3 hQ] at up
  rw [matrixIdentity]
  exact le_antisymm (by linarith) ((epsilonSpec Q C).finrankBound_24 fun u hu => lines u (le hu))
theorem finrankLeMatrix [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    sNeMass Q * finrank (ZMod p) C ≤ conePairing (supportLeUniv Q B) (supportLeUniv Q B') := by
  have up := matrixBound_213 hQ le' (t := 0) fun u _ hu => matrixIdentity (Q.F u) _ ▸ (epsilonSpec Q B).valueNonneg_140 hu
  rw [matrixIdentity, matrixEqFinrank_2 hQ le] at up
  linarith
theorem coordInProof_8 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hk : ∀ i, L2Filtration.PairingsCancelOnSteps n n' (Q.F (e p i))) (s : Finset ℕ) :
    L2Filtration.PairingsCancelOnSteps n n' (supportLeUniv Q (coordImpl p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coordEqBot, botEqZero_5 hQ]; exact h.iffStepAddComm.2 (evalIff_2 _ _)
  | insert i s hi ih =>
    rw [coordIdentity_6, epsilonSpecIsomorphicEq hQ (mt coordIff_2.1 hi)]
    exact h.stepInProof (hk i) ih

omit hQ in
theorem eqOrNeFix {G : PointHyperplaneModel a} (h : Q.AtTopCondition_3 G) (i : ℕ) : G.IsBalancedAt 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have existsMatrixFull := (coneInProof_4 (a.hom (subgroupZMod_5 p 1 i)) (a.rank_hom_app _ Unit)).2 h.2
  rw [← Action.smul, ← Action.smul, ← Action.smul, G.smul_F _ _ (valueNeZero_3 0), G.smul_H _ _ (eventuallyGtAtTopMono 0),
    Q.subgroupZMod_4 _ _ (valueNeZero_3 1)] at existsMatrixFull
  have form : toLinearMapOnePoint (subgroupZMod_5 p 1 i) (coordFunctional p 0) = coordFunctional p 0 := by rw [subgroupZMod_5, subgroupZMod_10, fix]
  rw [toLinearMapOnePoint] at form
  rwa [form, subgroupZMod_5, subgroupZMod_9, subgroupZMod_9, fix, Equiv.swap_apply_left] at existsMatrixFull

end ArithmeticProofFramework.ResidueGeometry.Top
