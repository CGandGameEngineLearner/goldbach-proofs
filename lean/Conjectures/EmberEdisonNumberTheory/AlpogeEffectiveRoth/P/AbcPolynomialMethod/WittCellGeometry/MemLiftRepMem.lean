module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.SubalgebraSubalgebraEnd

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {κ : Type} [Fintype κ]

structure FieldCharZeroCharZeroData (A : M.Sub κ) (c : ℝ) where
  N : FiniteMassSubmoduleSystem.{0} K
  rep : N.toSubmoduleSystem.W →ₗ[K] (κ → M.toSubmoduleSystem.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  subLeLift : ∀ S, rank (lift S) = c * rank (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toSubmoduleSystem.subalgebraEnd, A.subInProof_34 t ≤ A → ∃ g : N.toSubmoduleSystem.subalgebraEnd, ∀ y, rep (g.1 y) = linearMapProj t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev sq0Impl : FiniteMassSubmoduleSystem.{0} K := M.toCompleteMeasuredSubmoduleSystem.sNeMass A ⊥ bot_le (relDistinct _ _)

def subComap : (sq0Impl A).toSubmoduleSystem.W →ₗ[K] (κ → M.toSubmoduleSystem.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem submoduleEqY (y : (sq0Impl A).toSubmoduleSystem.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem injectiveSubComap : Function.Injective (subComap A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := submoduleEqY A y
  obtain ⟨x', rfl⟩ := submoduleEqY A y'
  exact congrArg _ (Subtype.ext e)

def evalIdentity_39 (S : M.Sub Unit) : (sq0Impl A).Sub Unit := CompleteMeasuredSubmoduleSystem.finrankBound bot_le (relDistinct _ _) ((S.pow κ).mvPolynomialIffEval Unit)

theorem liftIdentity_29 (S : M.Sub Unit) : CompleteMeasuredSubmoduleSystem.lift (evalIdentity_39 A S) = (S.pow κ ⊓ A).mvPolynomialIffEval Unit := by
  have bot : (⊥ : M.Sub κ).mvPolynomialIffEval Unit ≤ (S.pow κ).mvPolynomialIffEval Unit ⊓ A.mvPolynomialIffEval Unit := fun x hx =>
    ⟨Sub.subIff_7.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.subIff_7.1 hx i),
      Sub.subIff_7.2 fun i => (bot_le : ⊥ ≤ A) (Sub.subIff_7.1 hx i)⟩
  rw [evalIdentity_39, CompleteMeasuredSubmoduleSystem.liftIdentity_4, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.subIff_7, forall_and]

theorem evalIdentityIffSubComap (S : M.Sub Unit) (y : Unit → (sq0Impl A).toSubmoduleSystem.W) :
    y ∈ (evalIdentity_39 A S).1 ↔ ∀ k, (fun _ : Unit => subComap A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := submoduleEqY A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (evalIdentity_39 A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (CompleteMeasuredSubmoduleSystem.lift (evalIdentity_39 A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [liftIdentity_29, Sub.subIff_7]
  exact ⟨fun h => Sub.aevalMemSubmodule_3.1 (h ()).1, fun h _ => ⟨Sub.aevalMemSubmodule_3.2 h, x.2⟩⟩

theorem evalIdentityIdentity_30 (S : M.Sub Unit) : rank (evalIdentity_39 A S) = rank (S.pow κ ⊓ A) := by
  rw [CompleteMeasuredSubmoduleSystem.relIdentity_19, liftIdentity_29, M.relEqCard_2, rank]
  simp

theorem subComapIdentity (t : Matrix κ κ M.toSubmoduleSystem.subalgebraEnd) (ht : A.subInProof_34 t ≤ A) :
    ∃ g : (sq0Impl A).toSubmoduleSystem.subalgebraEnd, ∀ y, subComap A (g.1 y) = linearMapProj t (subComap A y) := by
  have bot : (⊥ : M.Sub κ).subInProof_34 t ≤ ⊥ := (Submodule.map_bot (linearMapProj t)).le
  obtain ⟨g, hg⟩ := submoduleIdentity_32 bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := submoduleEqY A y
  exact congrArg (subComap A) (hg x)

theorem tendstoDistinctRep (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (FieldCharZeroCharZeroData A c) :=
  ⟨{ N := (sq0Impl A).tendstoDistinct c hc
     rep := subComap A
     inj := injectiveSubComap A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := submoduleEqY A y
       exact x.2
     lift := evalIdentity_39 A
     mem_lift := evalIdentityIffSubComap A
     subLeLift S := (tendstoDistinctENNReal _ c hc _).trans (congrArg _ (evalIdentityIdentity_30 A S))
     op := subComapIdentity A }⟩
end Construction

namespace FieldCharZeroCharZeroData
variable {A : M.Sub κ} {c : ℝ} (Z : FieldCharZeroCharZeroData A c)

theorem infinitePlaceEqFinrank (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.subMatrixEq, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem liftEqCastSucc : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem gIdentity_11 {g g' : Z.N.toSubmoduleSystem.subalgebraEnd} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem liftLeDep (hc : 0 ≤ c) (S : M.Sub Unit) : rank (Z.lift S) ≤ c * (Fintype.card κ * rank S) := by
  rw [Z.subLeLift, ← subEqCard_2]
  exact mul_le_mul_of_nonneg_left (strictMono_rank.monotone inf_le_left) hc

theorem depLeLift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * rank S) ≤ rank (Z.lift S) := by
  have gEqInl : S.pow ι ≤ (S.pow κ ⊓ A).map (selImpl K f) := fun x hx => by
    refine Sub.selIff.2 ⟨Function.extend f x 0, ⟨Sub.aevalMemSubmodule_3.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.aevalMemSubmodule_3.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.subLeLift, ← subEqCard_2]
  exact mul_le_mul_of_nonneg_left ((strictMono_rank.monotone gEqInl).trans (subBound_3 _ _)) hc
end FieldCharZeroCharZeroData

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
