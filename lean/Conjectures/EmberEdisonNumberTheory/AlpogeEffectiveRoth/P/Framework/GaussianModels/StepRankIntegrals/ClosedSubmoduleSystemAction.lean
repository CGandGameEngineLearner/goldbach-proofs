module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem

structure Action (T : ClosedSubmoduleSystem) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  directSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.directSum B) = (app g S).directSum (app g B)
  scale : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale t S) = T.scale t (app g S)

namespace Action
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem appEqS (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem appEqS_2 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem valuationIffComap (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_eq_zero_of_le h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_eq_zero_of_le h))⟩
theorem degreeOfLeN (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SubmoduleSystem.Sub.comapIffValuation_4] using a.inf_comap g 1 S hS S' hS'
theorem numberFieldEqOne (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [SubmoduleSystem.Sub.matrixEqBot] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem relIdentity_68 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ hSSIdentityMem S hS, a.o]
theorem relIdentity_86 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ hSSIdentityMem, a.o]
theorem appMembership (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.L_le_C ι hS
  rw [relIff (a.mem g S hC), a.relIdentity_68 g hC]
  exact (T.fin S hS).2
theorem integralIdentity (g : Γ) (hS : S ∈ T.L ι) : T.toLatticeSystem.logIndex (a.app g S) = T.toLatticeSystem.logIndex S := by
  rw [LatticeSystem.logIndex, LatticeSystem.logIndex, a.relIdentity_68 g (T.L_le_C ι hS), a.relIdentity_86 g (T.L_le_C ι hS)]
theorem appIdentity_8 (g : Γ) (t : ℝ) : a.app g (T.scale t (T.o.pow ι)) = T.scale t (T.o.pow ι) := by rw [a.scale g t _ hSSIdentityMem, a.o]
theorem appIdentity_4 (g : Γ) (h : T.IsPure S) : T.IsPure (a.app g S) ∧ T.localRank (a.app g S) = T.localRank S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.valuationIffComap g h.1 hSSIdentityMem).2 h.2.1
  · rw [← a.appIdentity_8 g t, ← a.degreeOfLeN g h.1 (T.scale_mem_C t _ hSSIdentityMem), h.2.2 t ht, a.scale g t S h.1]
  · rw [localRank, localRank, ← a.rel g S h.1 _ (T.scale_mem_C 1 _ hSSIdentityMem), a.appIdentity_8]
private theorem inrBoundLeApp (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.inrBound (a.app g S) ≤ a.app g (T.inrBound S) :=
  let ⟨p, le, _⟩ := inrBoundBound hS ho
  inrBoundBound_2 (a.mem g S hS) (a.appIdentity_4 g p).1 ((a.valuationIffComap g hS p.1).2 le)
theorem inrBound (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.inrBound S) = T.inrBound (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.valuationIffComap g hS hSSIdentityMem).2 ho
  have mem := (inrBoundBound (a.mem g S hS) ho').1.1
  have back := a.inrBoundLeApp g⁻¹ (a.mem g S hS) ho'
  rw [a.appEqS g hS, ← a.valuationIffComap g (inrBoundBound hS ho).1.1 (a.mem _ _ mem), a.appEqS_2 g mem] at back
  exact le_antisymm back (a.inrBoundLeApp g hS ho)
theorem appInProof_3 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.SubCondition_4 s S) :
    T.SubCondition_4 (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.valuationIffComap g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.appEqS_2 g hB, a.valuationIffComap g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.valuationIffComap g hB' (hs A hA)).1 ?_
  rw [a.appEqS_2 g hB]
  exact low _ ⟨A, hA, rfl⟩

def hasLineDerivAtGtAdd (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.appMembership g A.2⟩
theorem subtypeIntegralIdentityEq (g : Γ) (A B : T.L Unit) : a.hasLineDerivAtGtAdd g (A ⊓ B) = a.hasLineDerivAtGtAdd g A ⊓ a.hasLineDerivAtGtAdd g B :=
  Subtype.ext (a.degreeOfLeN g (T.L_le_C _ A.2) (T.L_le_C _ B.2))
theorem integralIdentityShiftEq (g : Γ) (A : T.L Unit) : val (a.hasLineDerivAtGtAdd g A) = val A := a.integralIdentity g A.2
theorem shiftIdentity_21 (g : Γ) (s : ℝ) (A : T.L Unit) : a.hasLineDerivAtGtAdd g (ShiftLattice.shift s A) = ShiftLattice.shift s (a.hasLineDerivAtGtAdd g A) := by
  have e : ∀ B : T.L Unit, (ShiftLattice.shift s B).1 = T.scale (-s) B.1 := fun B => by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.scale g _ _ (T.L_le_C _ A.2)).trans (e (a.hasLineDerivAtGtAdd g A)).symm))
theorem baseIdentity_5 (g : Γ) : a.hasLineDerivAtGtAdd g ShiftLattice.base = ShiftLattice.base := Subtype.ext (a.o g Unit)
theorem shiftBound_4 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.hasLineDerivAtGtAdd g n.pt ≤ ShiftLattice.shift s (a.hasLineDerivAtGtAdd g n.pt) :=
  (L2Point.chainInfEqLeft _ (a.subtypeIntegralIdentityEq g) (a.integralIdentityShiftEq g) (a.shiftIdentity_21 g) (a.baseIdentity_5 g) n).chain s hs
theorem integrableOnGtRel_8 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel (a.hasLineDerivAtGtAdd g n.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) :=
  (L2Point.chainInfEqLeft _ (a.subtypeIntegralIdentityEq g) (a.integralIdentityShiftEq g) (a.shiftIdentity_21 g) (a.baseIdentity_5 g) n).integrableOn_rel_pt_shift_base
theorem integrableOnGtRel_5 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r (a.hasLineDerivAtGtAdd g n.pt))) (Set.Ioi 0) :=
  (L2Point.chainInfEqLeft _ (a.subtypeIntegralIdentityEq g) (a.integralIdentityShiftEq g) (a.shiftIdentity_21 g) (a.baseIdentity_5 g) n).integrableOn_rel_base_shift_pt
def shiftBoundSubtype (g : Γ) (n : T.X) : T.X := ⟨a.hasLineDerivAtGtAdd g n.pt, a.shiftBound_4 g n, a.integrableOnGtRel_8 g n, a.integrableOnGtRel_5 g n⟩
theorem nIdentity_21 (n : T.X) : a.shiftBoundSubtype 1 n = n := L2Point.ext (Subtype.ext (a.one _ (T.L_le_C _ n.pt.2)))
theorem mulIdentity_475 (g h : Γ) (n : T.X) : a.shiftBoundSubtype (g * h) n = a.shiftBoundSubtype g (a.shiftBoundSubtype h n) :=
  L2Point.ext (Subtype.ext (a.mul g h _ (T.L_le_C _ n.pt.2)))
theorem isometryInProof_3 (g : Γ) : Isometry (a.shiftBoundSubtype g) :=
  L2Point.isometryInProof_7 _ (a.subtypeIntegralIdentityEq g) (a.integralIdentityShiftEq g) (a.shiftIdentity_21 g) (a.baseIdentity_5 g)
theorem baseIdentityMulActionEq (g : Γ) : a.shiftBoundSubtype g L2Point.o = L2Point.o := L2Point.ext (a.baseIdentity_5 g)
def mulActionInProof : MulAction Γ T.X where
  smul := a.shiftBoundSubtype
  one_smul := a.nIdentity_21
  mul_smul := a.mulIdentity_475
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBoundSubtype g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBoundSubtype g
      invFun := a.shiftBoundSubtype g⁻¹
      left_inv := fun n => by rw [← mulIdentity_475, inv_mul_cancel, nIdentity_21]
      right_inv := fun n => by rw [← mulIdentity_475, mul_inv_cancel, nIdentity_21]
      isometry_toFun := a.isometryInProof_3 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mulIdentity_475 g h), fun _ _ => rfl⟩
end Action

theorem subEqApp (T : ClosedSubmoduleSystem) {A : Type} (U : A → T.Sub Unit) (gen : T.toLatticeSystem.GeneralPositionImpl U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (integralIdentity : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), ValuationSubringFintyCondition v →
      T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (ψ g (α i))) = T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.scale t (U α) ∧ ∀ g, U (ψ g α') = T.scale t (U (ψ g α))) :
    ∃ a : T.Action Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, IsomTendstoInvNatNhdsZeroTheory.SymMapSymSymMapData U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (GenDirectSumSubmodulesMatrixSubCases.integralIdentityIdentity_7 T.toLatticeSystem T.toLatticeSystem U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α hvImpl => by rw [NNReal.coe_one, one_mul]; exact integralIdentity g v α hvImpl) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have hSubInProof_4 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .reflImpl gen hS
  have hSSub : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ h) S S' →
      IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ g) S' S'' → IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).sInProof h₁ h₂
  have gEqInl : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).diteEqLeft hS'
    have h₂ := (c g).diteEqLeft h₁.right
    have h := hSSub g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).isomorphicImpl h (hSubInProof_4 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).eNNRealIdentity
    mem := fun g _ _ _ hS => ((c g).diteEqLeft hS).right
    one := fun _ hS => (c 1).isomorphicEq (hSubInProof_4 hS)
    mul := fun g h _ _ _ hS =>
      (c _).isomorphicEq (hSSub g h ((c h).diteEqLeft hS) ((c g).diteEqLeft ((c h).diteEqLeft hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).idealIdentity_5 ((c g).diteEqLeft hS) ((c g).diteEqLeft hS')
    o := fun g _ _ => (c g).isomorphicEq (c g).subtypeInProof
    sup := fun g _ _ _ hS _ hS' => (c g).isomorphicEq (((c g).diteEqLeft hS).submoduleEqTop ((c g).diteEqLeft hS'))
    map := fun g _ _ _ _ t _ hS => (c g).isomorphicEq ((c g).baseMem t ((c g).diteEqLeft hS))
    inf_comap := fun g _ _ _ _ t _ hS _ hB =>
      (c g).isomorphicEq ((c g).comapSubmodule_9 (gEqInl g) t ((c g).diteEqLeft hS) ((c g).diteEqLeft hB))
    directSum := fun g _ _ _ _ _ hS _ hB => (c g).isomorphicEq (((c g).diteEqLeft hS).directSumSubmodules ((c g).diteEqLeft hB))
    scale := fun g t _ _ _ hS => (c g).isomorphicEq ((c g).subIdentity_83 t ((c g).diteEqLeft hS)) },
    fun g α => (c g).isomorphicEq ((c g).genMem α)⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
