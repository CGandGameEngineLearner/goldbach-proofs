import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

private theorem depBound_30 (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏]
    (val : RelativeInequalityAt T → 𝔏) (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UltrafilterTendstoAtTopRepData.S T.dep s a).eval val ≤ (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval val := by
  cases a <;>
  · rw [G.UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20]
    exact sup_le inf_le_left inf_le_left

theorem evalLeDep (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏]
    (val : RelativeInequalityAt T → 𝔏) (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) :
    (up T s b x).eval val ≤ (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval val := by
  rw [up, submoduleInProof_6.evalIdentity_8]
  induction x with
  | atom a => exact depBound_30 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem depLeSingle (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏]
    (val : RelativeInequalityAt T → 𝔏) (β : G.FamElimInrDepNilData T.dep) :
    (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have hDepIdentity_5 (β : G.FamElimInrDepNilData T.dep) :
      (G.UltrafilterTendstoAtTopRepData.depInProof_7 T.dep s β : submoduleInProof_6 (RelativeInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.UltrafilterTendstoAtTopRepData.depInProof_7, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, submoduleInProof_6.atomIdentity]
    exact inf_le_right
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (hDepIdentity_5 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((submoduleInProof_6.submoduleIffEval_2 val).1 le_rfl).1
    · exact ((submoduleInProof_6.submoduleIffEval_2 val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem atomLeEval (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏]
    (val : RelativeInequalityAt T → 𝔏) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, submoduleInProof_6.evalIdentity_8]
  refine ⟨((submoduleInProof_6.submoduleIffEval _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← submoduleInProof_6.evalIdentity_20]
  exact ((submoduleInProof_6.submoduleIffEval _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end ExplicitBounds.DepSmallCondition
