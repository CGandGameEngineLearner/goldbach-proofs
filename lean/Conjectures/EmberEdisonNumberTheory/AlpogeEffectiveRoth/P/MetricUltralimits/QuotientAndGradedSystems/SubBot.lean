module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.Lift2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.SubAntiAntitoneCastSuccLeSuccData)

def submoduleIdentity (Y : Fin C.n → M.Sub ι) : C.grImpl.Sub ι := CompleteMeasuredSubmoduleSystem.finrankBound C.submoduleSystemBound (relDistinct _ _) (detEqFromCols Y)

theorem liftIdentity_25 {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (submoduleIdentity C Y) = detEqFromCols Y :=
  (CompleteMeasuredSubmoduleSystem.liftIdentity_4 _).trans (by
    rw [subIdentity_29, subIdentity_29, inf_eq_left.2 (monotoneSubLe ha), sup_eq_left.2 (monotoneSubLe hb)])

theorem liftIdentity_20 (t : Matrix κ ι R) (X : C.grImpl.Sub ι) : lift C (X.map t) =
    (lift C X).map (supportLeCard _ t) ⊔ detEqFromCols fun j : Fin C.n => (C.c j.succ).pow κ :=
  (liftIdentity t X).trans (congrArg _ (subIdentity_29 _))

theorem liftIdentity_26 (t : Matrix κ ι R) (X : C.grImpl.Sub κ) : lift C (X.comap t) =
    (lift C X).comap (supportLeCard _ t) ⊓ detEqFromCols fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (liftIdentity_6 t X).trans (congrArg _ (subIdentity_29 _))

abbrev evalIdentity_12 (j : Fin C.n) : FiniteMassSubmoduleSystem.{u} R := M.relDistinctSubmoduleSystem _ _ (coeffLeCard C j)

def subInProof_163 (S : ∀ j, (evalIdentity_12 C j).Sub ι) : C.grImpl.Sub ι := submoduleIdentity C fun j => aevalEqZero_3 (S j)

theorem liftIdentity_30 (S : ∀ j, (evalIdentity_12 C j).Sub ι) : lift C (subInProof_163 C S) = detEqFromCols fun j => aevalEqZero_3 (S j) :=
  liftIdentity_25 C (fun j => leIffLeLiftIdentityLe_2 (S j)) fun j => leIffLeLiftIdentityLe (S j)

theorem homExtLiftIdentityEq (S T : ∀ j, (evalIdentity_12 C j).Sub ι) : subInProof_163 C (S ⊓ T) = subInProof_163 C S ⊓ subInProof_163 C T :=
  hom_extImpl (by simp only [infinitePlaceEqFinrank, liftIdentity_30, Pi.inf_apply, aboveIdentity_2, subGt_2])

theorem homExtLiftIdentityEq_2 (S T : ∀ j, (evalIdentity_12 C j).Sub ι) : subInProof_163 C (S ⊔ T) = subInProof_163 C S ⊔ subInProof_163 C T :=
  hom_extImpl (by simp only [liftIdentity_3, liftIdentity_30, Pi.sup_apply, aboveIdentity, leAntisymmSupLeGt])

theorem evalIdentityEqTop : subInProof_163 C (⊤ : ∀ j, (evalIdentity_12 C j).Sub ι) = ⊤ :=
  hom_extImpl (by simp only [liftEqCastSucc, liftIdentity_30, Pi.top_apply, subEqCastSucc])

theorem evalIdentityEqBot : subInProof_163 C (⊥ : ∀ j, (evalIdentity_12 C j).Sub ι) = ⊥ :=
  hom_extImpl (by simp only [liftEqSucc, liftIdentity_30, Pi.bot_apply, aboveEqLow])

theorem homExtLiftIdentityGt (t : Matrix κ ι R) (S : ∀ j, (evalIdentity_12 C j).Sub ι) :
    subInProof_163 C (fun j => (S j).map t) = (subInProof_163 C S).map t :=
  hom_extImpl (by simp only [liftIdentity_20, liftIdentity_30, subIdentity_7, leAntisymmSupLeGt, subGt_5])

theorem comapSubmoduleIdentity_57 (t : Matrix κ ι R) (S : ∀ j, (evalIdentity_12 C j).Sub κ) :
    subInProof_163 C (fun j => (S j).comap t) = (subInProof_163 C S).comap t :=
  hom_extImpl (by simp only [liftIdentity_26, liftIdentity_30, comapIdentity_8, subGt_2, comapSubmoduleIdentity_29])

theorem sumIdentity_256 (S : ∀ j, (evalIdentity_12 C j).Sub ι) : rank (subInProof_163 C S) = ∑ j, rank (S j) := by
  simp only [sumIdentity_169 C (liftIdentity_30 C S), subIdentity_47]

theorem homExtLiftIdentityGt_2 (S : M.Sub ι) : subInProof_163 C (fun j => subInProof_31 (coeffLeCard C j) ι S) = C.subInProof_32 ι S :=
  hom_extImpl (by simp only [liftIdentity_30, symmApplyEqSubEq, liftIdentity_12]; rfl)

theorem appIdentity_52 {J : Type} {P : J → SubmoduleSystem.{u} R} {N : SubmoduleSystem.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.comap t (S j)) = (ψ κ S).comap t) :
    ∃ φ : (SubmoduleSystem.productSubmodules P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (productSubmodulesSub S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (subInProof_52 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (sIdentity_10 S)⟩
  · rw [← sup, ← aIdentity_11 A, ← aIdentity_11 B, ← mapSupSubEq]; simp only [sIdentity_10]
  · dsimp only
    rw [← inf, ← aIdentity_11 A, ← aIdentity_11 B, ← mapInfSubEq]; simp only [sIdentity_10]
  · dsimp only
    rw [← subEqTop_8, sIdentity_10, top]
  · dsimp only
    rw [← subEqBot_11, sIdentity_10, bot]
  · change ψ _ (subInProof_52 (A.map t)) = (ψ _ (subInProof_52 A)).map t
    rw [← map, ← aIdentity_11 A, ← subTheoreGt]; simp only [sIdentity_10]
  · change ψ _ (subInProof_52 (A.comap t)) = (ψ _ (subInProof_52 A)).comap t
    rw [← comap, ← aIdentity_11 A, ← comapSubmoduleIdentity_9]; simp only [sIdentity_10]

theorem sumIdentity_284 {J : Type} [Fintype J] {P : J → FiniteMassSubmoduleSystem.{u} R} (A : (FiniteMassSubmoduleSystem.productSubmodules P).Sub ι) :
    rank A = ∑ j, rank (M := P j) (subInProof_52 A j) := by
  have bot : subInProof_52 (N := fun j => (P j).toSubmoduleSystem) (⊥ : (FiniteMassSubmoduleSystem.productSubmodules P).Sub ι) = ⊥ :=
    (congrArg subInProof_52 subEqBot_11.symm).trans (sIdentity_10 _)
  refine (ENNReal.toReal_sum fun j _ => relDistinct _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (subInProof_52 A j) B).toReal) (congrFun bot j)

theorem subIdentity_49 : ∃ φ : (FiniteMassSubmoduleSystem.productSubmodules fun j => M.relDistinctSubmoduleSystem _ _ (coeffLeCard C j)).toSubmoduleSystem.Hom C.grImpl.toSubmoduleSystem, SubAppCondition φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (productSubmodulesSub fun j => subInProof_31 (coeffLeCard C j) ι S) = C.subInProof_32 ι S := by
  obtain ⟨φ, hφ⟩ := appIdentity_52 (P := fun j => (evalIdentity_12 C j).toSubmoduleSystem) (N := C.grImpl.toSubmoduleSystem) (fun ι _ => subInProof_163 C)
    (fun _ _ => homExtLiftIdentityEq C) (fun _ _ => homExtLiftIdentityEq_2 C) (fun _ _ => evalIdentityEqTop C) (fun _ _ => evalIdentityEqBot C)
    (fun _ _ _ _ => homExtLiftIdentityGt C) fun _ _ _ _ => comapSubmoduleIdentity_57 C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (homExtLiftIdentityGt_2 C S)⟩
  have e : φ.app ι A = subInProof_163 C (subInProof_52 A) := (congrArg _ (aIdentity_11 A).symm).trans (hφ ι _)
  exact (congrArg rank e).trans ((sumIdentity_256 C _).trans (sumIdentity_284 A).symm)
end AppSubTheory

end ArithmeticProofFramework
