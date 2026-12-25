module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.EvalEvalBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
open SubmoduleSystem.Sub ClosedSubmoduleSystem InfAssocFromRowsTheory
universe u

structure ClosedSubPurePureData (M : FiniteMassSubmoduleSystem.{0} ℚ) (T : ClosedSubmoduleSystem) where
  grpOver : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.IsPure (grpOver S) ∧ T.localRank (grpOver S) = FiniteMassSubmoduleSystem.rank S
  directSumSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver S).directSum (grpOver S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S ⊓ S'.comap (intMatrixCast ℚ t)) = grpOver S ⊓ (grpOver S').comap t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (grpOver S).map t ≤ grpOver (S.map (intMatrixCast ℚ t))

theorem existsAtomMapF (M : FiniteMassSubmoduleSystem.{0} ℚ) (hm : M.mass = 1) (T : ClosedSubmoduleSystem) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.inrBound (SubmoduleSystem.Sub.isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ b : ClosedSubPurePureData M T, ∀ a, b.grpOver (U a) = V a := by
  obtain ⟨f, atom, hAtomMapF, valEqInf, map_f⟩ := subIdentity_26 gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (valEqInf ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => by
    rw [map_f]
    exact sLeSubCarrier (T.map_mem_C t _ (f _ S).2.1) (monoIdentityLe t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.comap (intMatrixCast ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.comap t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.sIdentity_3 (hS.comapSubmodule_2 t hB) (le_inf (mono ι inf_le_left)
      (comapSubmoduleIff.1 ((map_le t _).trans (mono κ (comapSubmoduleIff.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := inrBoundIdentity_8 (hS.comapSubmodule_2 t hB) t
    have h₂ := inrBoundIdentity_8 hS t
    have h₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) (S ⊓ B.comap (intMatrixCast ℚ t))
    have h₄ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    have h₅ : T.localRank (T.inrBound ((f ι S).1.map t)) = FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast ℚ t) : M.Sub κ) := by
      rw [← hAtomMapF, map_f]; rfl
    have h₆ : T.localRank (T.inrBound ((f ι S).1.map t) ⊓ (f κ B).1) = FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast ℚ t) ⊓ B : M.Sub κ) := by
      rw [← hAtomMapF, valEqInf, map_f]; rfl
    rw [comapSubmoduleIdentity_2, inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq] at h₁ h₃
    rw [inrBoundIdentity_4 (T.map_mem_C t _ hS.1) (monoIdentityLe t hS.2.1) hB.1 hB.2.1, inrBoundEqS hB] at h₁
    rw [hAtomMapF] at h₂ ⊢
    linarith
  have hTopIdentity_29 : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.sIdentity_3 cardIdentity_5.1 (f ι ⊤).2.2.1 (by rw [cardIdentity_5.2, hAtomMapF, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, hAtomMapF _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.directSum B)).1 = (f ι S).1.directSum (f κ B).1
  rw [directSumSubmodulesEqComap, ← top_inf_eq (S.comap _), ← selIdentity_2 (R := ℚ), ← selIdentity_2 (R := ℚ), comap_f, comap_f, hTopIdentity_29,
    inf_assoc, ← directSumSubmodulesEqComap, directSumSubmodulesIdentity_2, inf_eq_right.2 (directSumSubmodulesBound (f ι S).2.2.1 (f κ B).2.2.1)]

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem subIdentity_2 (hm : M.mass = 1) : b.grpOver (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.sIdentity_3 cardIdentity_5.1 (b.pure ⊤).1.2.1 (by rw [cardIdentity_5.2, (b.pure ⊤).2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one])
theorem subEqBot : b.grpOver (⊥ : M.Sub ι) = ⊥ :=
  (subEqZero_3.1.sIdentity_3 (b.pure ⊥).1 bot_le (by rw [subEqZero_3.2, (b.pure ⊥).2, FiniteMassSubmoduleSystem.rank_bot])).symm
theorem comapMatrixEq (S S' : M.Sub ι) : b.grpOver (S ⊓ S') = b.grpOver S ⊓ b.grpOver S' := by
  classical
  simpa only [matrixEqOne_10, comapIffValuation_4] using b.comap 1 S S'
private theorem toLinearMapIdentity (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.grpOver (S.map (intMatrixCast ℚ t)) = T.inrBound ((b.grpOver S).map t) := by
  have hS := (b.pure S).1
  refine ((inrBoundBound (T.map_mem_C t _ hS.1) (monoIdentityLe t hS.2.1)).1.sIdentity_3 (b.pure _).1
    (inrBoundBound_2 (T.map_mem_C t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := inrBoundIdentity_8 hS t
  rw [← b.subEqBot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S]
theorem inrBoundIdentity_11 (S S' : M.Sub ι) : b.grpOver (S ⊔ S') = T.inrBound (b.grpOver S ⊔ b.grpOver S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((inrBoundBound mem (sup_le hS.2.1 hS'.2.1)).1.sIdentity_3 (b.pure _).1
    (inrBoundBound_2 mem (b.pure _).1 (b.grpOver.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := inrBoundIdentity_3 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inrBoundEqS hS, inrBoundEqS hS', inrBoundEqS (hS.degreeOfLeN hS'), ← b.comapMatrixEq, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S']
theorem relLeENNReal_2 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.grpOver S) (T.subInProof φ (b.grpOver S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.relLeENNReal_2 (b.pure S').1 hφ).trans_eq ?_
  rw [← b.comapMatrixEq, (b.pure _).2, (b.pure _).2, ← FiniteMassSubmoduleSystem.relEqSub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FiniteMassSubmoduleSystem.relDistinct _ _), M.rel_inf]

section Action
variable {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem) (a' : T.Action Γ) (g : Γ)

private theorem appIdentity_54 (hm : M.mass = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [SubmoduleSystem.Hom.appEqBot, b.subEqBot, a'.numberFieldEqOne]
  | inf _ _ e e' => rw [SubmoduleSystem.Hom.appIdentity, b.comapMatrixEq, b.comapMatrixEq, a'.degreeOfLeN g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [SubmoduleSystem.Hom.appIdentity_3, b.inrBoundIdentity_11, b.inrBoundIdentity_11,
      a'.inrBound g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := isUnitIdentity_4 t
    rw [smulMemMapSmulEq hc, SubmoduleSystem.Hom.app_map, b.toLinearMapIdentity, b.toLinearMapIdentity,
      a'.inrBound g (T.map_mem_C t _ hA.1) (monoIdentityLe t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := isUnitIdentity_4 t
    rw [comapSubmoduleIdentity_6 hc, SubmoduleSystem.Hom.app_comap, ← top_inf_eq (B.comap _),
      ← top_inf_eq (((a.hom g).app _ B).comap _), b.comap, b.comap, b.subIdentity_2 hm,
      a'.inf_comap g t _ hSSIdentityMem _ (b.pure B).1.1, a'.o, e]
end Action

theorem actIdentity_2 (hm : M.mass = 1) {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) (a' : T.Action Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  let f : M.Sub ι → SubCarrier T ι := fun S => ⟨a'.app g (b.grpOver S), (a'.appIdentity_4 g (b.pure S).1).1⟩
  let f' : M.Sub ι → SubCarrier T ι := fun S => ⟨b.grpOver ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.valuationIffComap g (b.pure A).1.1 (b.pure B).1.1).2 (b.grpOver.mono le)
  have hf' : Monotone f' := fun A B le => b.grpOver.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (s := {B | SubmoduleSystem.GeneratedBy 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (RealValuedLattice.subBound_4 hf fun A => (a'.appIdentity_4 g (b.pure A).1).2.trans (b.pure A).2)
    (RealValuedLattice.subBound_4 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.appIdentity_54 a a' g hm (h g) hB)) S)
end ClosedSubPurePureData

end ArithmeticProofFramework
