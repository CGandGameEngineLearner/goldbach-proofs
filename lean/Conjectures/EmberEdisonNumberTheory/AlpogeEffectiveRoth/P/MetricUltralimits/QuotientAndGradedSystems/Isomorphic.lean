module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.IccSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.QuotientAndGradedSystems.IdealBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {R : Type} [CommRing R]

section System
variable {M : SubmoduleSystem.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem inrIff_12 (t : Matrix κ κ M.subalgebraEnd) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - linearMapProj t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.subInProof_53 (Matrix.fromCols (-t) 1)).comap
    (selImpl R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.comapSubmoduleIff_2.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [sumIdentity_15, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submoduleIdentity_32 (hBA : B ≤ A) (t : Matrix κ κ M.subalgebraEnd) (hA : A.subInProof_34 t ≤ A) (hB : B.subInProof_34 t ≤ B) :
    ∃ g : (SubmoduleSystem.sNeMass A B hBA).subalgebraEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linearMapProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (SubmoduleSystem.sNeMass A B hBA).W :=
    Submodule.mapQ _ _ ((linearMapProj t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := inrIff_12 t B
  have mvPolynomialIffEval : B.mvPolynomialIffEval (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.subIff_7.1 hx _) (hB ⟨_, Sub.subIff_7.1 hx _, rfl⟩))
  have lift : subInProof_58 (subInProof_67 hBA X) = X ⊓ A.mvPolynomialIffEval _ := by
    rw [existsSubInjectiveEq, sup_eq_left.2 (le_inf mvPolynomialIffEval (MapRelIffMapInfTheory.subIffLe hBA))]
  refine ⟨⟨g, _, (subInProof_67 hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := AppSubTheory.idealBound_2 (hBA := hBA) y
  refine (AppSubTheory.submoduleIff_24 (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.subIff_7.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨linearMapProj t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : FiniteMassSubmoduleSystem.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev idealInclusion (x : a.1) : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.W := Submodule.Quotient.mk x

theorem idealInclusionIff {x : a.1} : idealInclusion h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem idealInclusionIff_3 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.W} :
    y ∈ (subInProof_31 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => idealInclusion h x := by
  have key : ∀ x : a.1, (fun _ => idealInclusion h x) ∈ (subInProof_31 h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (AppSubTheory.submoduleIff_24 (hBA := h) (S := subInProof_31 h Unit S) fun _ => x).trans
      ((MapRelIffMapInfTheory.maximalIdealIff_2 (T := subInProof_31 h Unit S) (x := x.1)).symm.trans ?_)
    rw [MapRelIffMapInfTheory.symmApplyEqSubEq, Sub.nIdentity, Sub.nIdentity, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => idealInclusion h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def IdealInclusionCondition (f : M.toSubmoduleSystem.subalgebraEnd) (g : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (idealInclusion h x) = idealInclusion h y

theorem existsActMatrix (f : M.toSubmoduleSystem.subalgebraEnd) (ha : a.subInProof_3 f ≤ a) (hb : b.subInProof_3 f ≤ b) : ∃ g, IdealInclusionCondition h f g := by
  have act : ∀ x : Unit → M.toSubmoduleSystem.W, linearMapProj (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [sumIdentity_15]
  obtain ⟨g, hg⟩ := submoduleIdentity_32 h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (idealInclusion h) (Subtype.ext ((act x.1).trans e)))⟩

theorem gIdentity_29 {g g' : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd} (e : ∀ x, g.1 (idealInclusion h x) = g'.1 (idealInclusion h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem algebraMapInProof_29 (r : R) : IdealInclusionCondition h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace IdealInclusionCondition
variable {h} {f f' : M.toSubmoduleSystem.subalgebraEnd} {g g' : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd}

theorem apply (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) (x : a.1) :
    g.1 (idealInclusion h x) = idealInclusion h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem isomorphicImpl (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f g') (ha : a.subInProof_3 f ≤ a) : g = g' :=
  gIdentity_29 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f' g') (ha' : a.subInProof_3 f' ≤ a) : IdealInclusionCondition h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f' g') (ha : a.subInProof_3 f ≤ a) (ha' : a.subInProof_3 f' ≤ a) :
    IdealInclusionCondition h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem subMonotoneLEq (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subInProof_31 h Unit S).subInProof_3 g = subInProof_31 h Unit (S.subInProof_3 f) := by
  have hfSImpl : S.subInProof_3 f ≤ a := ((Sub.galoisConnectionSub f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (idealInclusionIff_3 h hS).1 hz
    exact (idealInclusionIff_3 h hfSImpl).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (idealInclusionIff_3 h hfSImpl).1 hy
    exact ⟨_, (idealInclusionIff_3 h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem iffGIdentity (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) : g = 0 ↔ a.subInProof_3 f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (idealInclusionIff h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => gIdentity_29 h fun x => (hg.apply ha x).trans ((idealInclusionIff h).2 (l ⟨x.1, x.2, rfl⟩))
end IdealInclusionCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
