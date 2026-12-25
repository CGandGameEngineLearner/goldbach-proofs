module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ChainClear
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.CommConstSmul

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} {A A' N N' : subringInProof_5 p m}

namespace SubfieldSubringMassModulesData
variable (h : SubfieldSubringMassModulesData m κ ζ)
include h

theorem topInProof (hA : ModulesCondition A) (hA' : ModulesCondition A') (c : IsCompl A A') : L2Filtration.IsOpposite (ζ A) (ζ A') := by
  rw [L2Filtration.IsOpposite, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, boxEqTop]

theorem comapBound (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine ((h.topInProof (.inl hA) (.inr hA') c).sEqStep _).2 ?_
  obtain ⟨e₁, e₂⟩ := botIdentity_23 c e
  rcases hN with hN | hN
  · rw [h.hMatrixEqBot N A hN hA, h.matrixEqMul_10 N A' hN hA', e₁, add_neg_cancel]
  · rw [matrixIdentity, h.matrixEqMul_10 A N hA hN, h.matrixEqTop N A' hN hA', e₂, neg_add_cancel]

theorem comapBoundHA (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N) (e : N ≤ A ∨ N ≤ A') :
    L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.comapBound hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem comapBoundHA_2 (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N) (e : A ≤ N ∨ A' ≤ N) :
    L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.comapBound hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem modHNEq (hN : ModulesCondition N) (hN' : ModulesCondition N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, boxEqTop]

theorem modHNEq_2 (hN : ModulesCondition N) (hN' : ModulesCondition N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, boxMidIdentityEq, boxEqTop]

theorem powEqBot (hN : N.FG) : radius (ζ N) ^ 2 = κ * logbToAddSubgroup N ⊥ := by
  rw [← matrixEqPow, h.hMatrixEqBot N N hN hN, inf_idem]

theorem spanGt_3 (g : stableGLModPow p m) : L2Filtration.TopComapBoundConstData (fun l => ζ (.span _ {ResidueGeometry.column g l})) fun l => ζ (hyp g l) where
  topInProof l := h.topInProof (.inl (Submodule.fg_span_singleton _)) (.inr (filterUpwardsEventuallyNeAtTop g l)) (isComplSpan g l)
  comapBound l l' := by
    have k := fun {N} => h.comapBoundHA (N := N) (Submodule.fg_span_singleton _) (filterUpwardsEventuallyNeAtTop g l) (isComplSpan g l)
    have k' := fun {N} => h.comapBoundHA_2 (N := N) (Submodule.fg_span_singleton _) (filterUpwardsEventuallyNeAtTop g l) (isComplSpan g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (filterUpwardsEventuallyNeAtTop g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (filterUpwardsEventuallyNeAtTop g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end SubfieldSubringMassModulesData

namespace SubfieldSubringFlatModulesData
variable (h : SubfieldSubringFlatModulesData m κ ζ)
include h

theorem normalGen (hN : ModulesCondition N) : SubMatrixLowRelEqCases (ζ N) :=
  let ⟨g, hg⟩ := hN.fEqCoeff
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem subInProof_2 (hN : ModulesCondition N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).rankMeasure {a} = 0 := (h.normalGen hN).subInProof_2 h0 a
end SubfieldSubringFlatModulesData

end ArithmeticProofFramework.PrimePowerModules
