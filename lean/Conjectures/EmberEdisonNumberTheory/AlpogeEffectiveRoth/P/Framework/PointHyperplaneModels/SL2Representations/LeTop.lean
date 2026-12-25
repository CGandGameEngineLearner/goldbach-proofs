module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (O : M.Sub Unit)

def idealInclusion : M.W →ₗ[K] (BinaryForms.sNeMass ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjectiveComap : Function.Surjective (idealInclusion O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem idealInclusionIff {w : M.W} : idealInclusion O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem idealInclusionEqZero_4 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Stab f O) {w : M.W} (hw : idealInclusion O w = 0) : idealInclusion O (f.1 w) = 0 :=
  idealInclusionIff.2 (hf ⟨_, idealInclusionIff.1 hw, rfl⟩)

theorem finrankBoundIffIdealInclusion {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (finrankBound ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => idealInclusion O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => idealInclusion O (x i)) ∈ (finrankBound ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ piSubspace fun _ => O).1 := by
    have h := (subgroupEquivEqApp ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [subEqTop, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => surjectiveComap O (y i)
    obtain rfl : (fun i => idealInclusion O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.addIff_3.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, idealInclusionIff.2 ((iffEquivIdentity _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem finrankBoundEqTop : finrankBound ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := surjectiveComap O (y ())
  exact finrankBoundIffIdealInclusion.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem finrankBoundIff {S T : M.Sub Unit} : finrankBound ⊤ O le_top Unit S ≤ finrankBound ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := finrankBoundIffIdealInclusion.1 (h (finrankBoundIffIdealInclusion.2 ⟨x, hx, rfl⟩))
    refine Sub.addIff_3.2 ⟨a, ha, x - a, (idealInclusionIff (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := finrankBoundIffIdealInclusion.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.addIff_3.1 (h hx)
    refine finrankBoundIffIdealInclusion.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (idealInclusionIff (w := b i)).2 hb, add_zero]

theorem finrankBoundIdentity_8 {J : Sort*} (A : J → M.Sub Unit) :
    finrankBound ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, finrankBound ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (finrankBound ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := surjectiveFinrankBound ⊤ O le_top Unit (⨆ j, finrankBound ⊤ O le_top Unit (A j))
  rw [← hT, finrankBoundIff]
  exact iSup_le fun j => finrankBoundIff.1 (hT ▸ le_iSup (fun j => finrankBound ⊤ O le_top Unit (A j)) j)

theorem finrankBoundBound_2 (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (finrankBound ⊤ O le_top Unit S) ≤ FiniteMassSubmoduleSystem.rank S := by
  rw [finrankBoundIdentity, subEqTop, inf_top_eq]
  exact sub_le_self _ (FiniteMassSubmoduleSystem.valueNonneg_5 _)

theorem subIdentity_26 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Stab f O) :
    ∃ g : (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd, ∀ w, g.1 (idealInclusion O w) = idealInclusion O (f.1 w) := by
  obtain ⟨s, hs⟩ := (idealInclusion O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surjectiveComap O))
  have key : ∀ w, (idealInclusion O ∘ₗ f.1 ∘ₗ s) (idealInclusion O w) = idealInclusion O (f.1 w) := fun w => by
    have h : idealInclusion O (s (idealInclusion O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using idealInclusionEqZero_4 hf h
  refine ⟨⟨idealInclusion O ∘ₗ f.1 ∘ₗ s, (finrankBound ⊤ O le_top _ (evalDistinctEqComapSubmodule f)).1, (finrankBound ⊤ O le_top _ (evalDistinctEqComapSubmodule f)).2, fun y => ?_⟩, key⟩
  rw [finrankBoundIffIdealInclusion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← comapSubmoduleIffInr.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := surjectiveComap O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, comapSubmoduleIffInr.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem gIdentity_6 {g g' : (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd} (h : ∀ w, g.1 (idealInclusion O w) = g'.1 (idealInclusion O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((surjectiveComap O).forall.2 h))

variable (O) in
theorem idealInclusionIdentity_25 : ∃ Φ : subalgebraSubalgebraEnd_2 O →ₐ[K] (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd,
    ∀ f w, (Φ f).1 (idealInclusion O w) = idealInclusion O (f.1.1 w) := by
  choose φ h using fun f : subalgebraSubalgebraEnd_2 O => subIdentity_26 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, gIdentity_6 fun w => h 1 w⟩, fun f g => gIdentity_6 fun w => ?_⟩, gIdentity_6 fun w => ?_,
    fun f g => gIdentity_6 fun w => ?_⟩ fun c f => gIdentity_6 fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def leTopInProof : subalgebraSubalgebraEnd_2 O →ₐ[K] (BinaryForms.sNeMass ⊤ O le_top).toSubmoduleSystem.subalgebraEnd := (idealInclusionIdentity_25 O).choose

theorem leTopEqIdealInclusion (f : subalgebraSubalgebraEnd_2 O) (w : M.W) : (leTopInProof O f).1 (idealInclusion O w) = idealInclusion O (f.1.1 w) :=
  (idealInclusionIdentity_25 O).choose_spec f w

theorem finrankBoundIdentity_11 (f : subalgebraSubalgebraEnd_2 O) (S : M.Sub Unit) :
    (finrankBound ⊤ O le_top Unit S).subInProof_3 (leTopInProof O f) = finrankBound ⊤ O le_top Unit (S.subInProof_3 f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := finrankBoundIffIdealInclusion.1 hz
    exact finrankBoundIffIdealInclusion.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (leTopEqIdealInclusion f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := finrankBoundIffIdealInclusion.1 hy
    exact ⟨_, finrankBoundIffIdealInclusion.2 ⟨x, hx, rfl⟩, funext fun i => leTopEqIdealInclusion f _⟩

theorem leTopEqFinrankBound (f : subalgebraSubalgebraEnd_2 O) : integrableGtNorm (leTopInProof O f) = finrankBound ⊤ O le_top Unit (integrableGtNorm f.1) := by
  rw [integrableGtNorm, ← finrankBoundEqTop, finrankBoundIdentity_11, integrableGtNorm]

theorem leTopEqZero {f : subalgebraSubalgebraEnd_2 O} (h : integrableGtNorm f.1 ≤ O) : leTopInProof O f = 0 :=
  gIdentity_6 fun w => (leTopEqIdealInclusion f w).trans (idealInclusionIff.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.grpOver {f : subalgebraSubalgebraEnd_2 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (leTopInProof O f) (finrankBound ⊤ O le_top Unit T) :=
  (finrankBoundIdentity_11 f T).trans_le ((finrankBound ⊤ O le_top Unit).mono h)
end ArithmeticProofFramework.ResidueGeometry
