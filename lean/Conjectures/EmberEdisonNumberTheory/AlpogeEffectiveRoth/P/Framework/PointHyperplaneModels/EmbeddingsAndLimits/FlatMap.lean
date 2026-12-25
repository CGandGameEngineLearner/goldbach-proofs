module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def matrixInProof_307 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def submoduleInProof_469 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem submoduleIff_50 {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ submoduleInProof_469 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem arithmeticActionMatrix_3 (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => arithmeticAction W (matrixInProof_307 κ t) x (j, k)) = arithmeticAction (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [arithmeticActionEqSum, matrixInProof_307, Fintype.sum_prod_type, Finset.sum_apply]

theorem submoduleIdentity_145 (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    submoduleInProof_469 (B.comap (arithmeticAction (κ → W) t)) = (submoduleInProof_469 B).comap (arithmeticAction W (matrixInProof_307 κ t)) := by
  ext x
  rw [submoduleIff_50, Submodule.mem_comap, Submodule.mem_comap, submoduleIff_50, arithmeticActionMatrix_3]

theorem submoduleIdentity_170 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    submoduleInProof_469 (A.map (arithmeticAction (κ → W) t)) = (submoduleInProof_469 A).map (arithmeticAction W (matrixInProof_307 κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (arithmeticActionMatrix_3 t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (arithmeticActionMatrix_3 t x).symm⟩
end Module

namespace SubmoduleSystem
variable (M : SubmoduleSystem.{u} R) (κ : Type) [Fintype κ]

theorem submoduleGt_54 : SubmoduleBotMemInfMemBotMemData R (κ → M.W) fun ι => {A | submoduleInProof_469 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, submoduleIdentity_170]; exact M.map_mem _ hA
  aMemComap t _ hB := by
    rw [Set.mem_ofPred_eq, submoduleIdentity_145]; exact M.comap_mem _ hB

def existsSubalgebraAlgebraicIndependent : SubmoduleSystem.{u} R := subringLinearMap (κ → M.W) (fun ι => {A | submoduleInProof_469 A ∈ M.D (ι × κ)}) (submoduleGt_54 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨submoduleInProof_469 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(submoduleInProof_469 (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (submoduleInProof_469.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((submoduleInProof_469 (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((submoduleInProof_469 (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (submoduleInProof_469 (W := M.W)).le_iff_le

theorem flatIffElim {A : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem flatIff {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, flatIffElim, flat.symm_apply_apply]

theorem flat_map (t : Matrix ι' ι R) (A : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι) : flat (A.map t) = (flat A).map (matrixInProof_307 κ t) :=
  Subtype.ext (submoduleIdentity_170 (W := M.W) t A.1)

theorem flatIdentity_2 (t : Matrix ι' ι R) (B : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι') :
    flat (B.comap t) = (flat B).comap (matrixInProof_307 κ t) := Subtype.ext (submoduleIdentity_145 (W := M.W) t B.1)

def subInProof_116 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.existsSubalgebraAlgebraicIndependent κ).Sub ι := flat.symm (Sub.pi fun _ : κ => A)

theorem flatEqSub (A : M.Sub ι) : flat (subInProof_116 κ A) = Sub.pi fun _ : κ => A := flat.apply_symm_apply _

theorem iffFlatIffSub {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (subInProof_116 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  flatIff.trans Sub.submoduleSystemIff

omit [Fintype κ] [Fintype ι'] in
theorem arithmeticActionIdentity_107 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => arithmeticAction (κ → M.W) t x j k) = arithmeticAction M.W t fun i => x i k := by
  funext j
  simp [arithmeticActionEqSum, Finset.sum_apply]

theorem comapSubmoduleIdentity_64 (t : Matrix ι' ι R) (B : M.Sub ι') : subInProof_116 κ (B.comap t) = (subInProof_116 κ B).comap t :=
  Sub.ext fun x => iffFlatIffSub.trans <| Iff.symm <| iffFlatIffSub.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (arithmeticActionIdentity_107 t x k))

theorem subEq_4 (t : Matrix ι' ι R) (A : M.Sub ι) : subInProof_116 κ (A.map t) = (subInProof_116 κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.specIffTop.1 (iffFlatIffSub.1 hy k)
    exact ⟨fun i k => x k i, iffFlatIffSub.2 hx,
      funext fun j => funext fun k => congrFun ((arithmeticActionIdentity_107 t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact iffFlatIffSub.2 fun k => ⟨_, iffFlatIffSub.1 hx k, (arithmeticActionIdentity_107 t x k).symm⟩

def appToFun (M : SubmoduleSystem.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.existsSubalgebraAlgebraicIndependent κ) where
  app _ _ :=
    { toFun := subInProof_116 κ
      map_sup' A B := by rw [subInProof_116, Sub.subIdentity_10, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [subInProof_116, Sub.subIdentity_8, OrderIso.map_inf]; rfl
      map_top' := by rw [subInProof_116, Sub.subEqTop_7, OrderIso.map_top]
      map_bot' := by rw [subInProof_116, Sub.subEqBot_10, OrderIso.map_bot] }
  app_map := subEq_4
  app_comap := comapSubmoduleIdentity_64
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable (M : FiniteMassSubmoduleSystem.{u} R) (κ : Type) [Fintype κ]
open SubmoduleSystem

theorem relGt_6 : SubmoduleSystemRelSubRelMapData_2 (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) fun A B => M.rel (flat A) (flat B) where
  relEqZero h := M.rel_eq_zero_of_le (flat.monotone h)
  hRelIdentity A B := by rw [OrderIso.map_inf, M.rel_inf]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flat_map, flatIdentity_2, M.rel_map]

theorem relGt_10 :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) (fun A B => M.rel (flat A) (flat B)) (relGt_6 M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := relDistinct _ _

def existsSubalgebraAlgebraicIndependent : FiniteMassSubmoduleSystem.{u} R :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ) (fun A B => M.rel (flat A) (flat B)) (relGt_6 M κ)) (relGt_10 M κ)

variable {M κ} [Fintype ι]

theorem flatRel (A : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub ι) : rank (M := M.existsSubalgebraAlgebraicIndependent κ) A = rank (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, rank]
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
