module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ ι' κ' : Type}

theorem tIdentity_6 (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := by ext; simp
theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrixEqZero_103 : intMatrixCast R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem selIdentitySelEq (t : Matrix κ ι ℤ) : intMatrixCast R (-t) = -intMatrixCast R t := by ext; simp
theorem selIdentity_2 (f : κ → ι) : intMatrixCast R (selImpl ℤ f) = selImpl R f := mulVecLinInProof_2 (Int.castRingHom R) f
theorem mulIdentity_45 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem fromRowsIdentity_4 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intMatrixCast R (fromRows s t) = fromRows (intMatrixCast R s) (intMatrixCast R t) := fromRows_map ..
theorem matrixIdentity_406 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (fromCols s t) = fromCols (intMatrixCast R s) (intMatrixCast R t) := fromCols_map ..
theorem fromBlocksIdentity_14 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (fromBlocks s 0 0 t) = fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  rw [intMatrixCast, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem isUnitIdentity_4 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem subIdentity_33 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap s ⊥ ⊓ comap t ⊥ :=
  aEqB fun x => by simp [arithmeticActionEqElim, funext_iff]

theorem supLeLe (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (monoIdentity _ ((h i).trans (nIdentity V).ge)).trans (arithmeticActionSumMemLe _ V)

theorem matrixEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [isUnitGtElim, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem fromBlocksEqDirectSumSubmodules_2 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromBlocks v 0 0 v') (Sum.elim U U') = (isUnitGtElim v U).directSum (isUnitGtElim v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.matrixEqS (Sub.directSum _ _), e, directSumSubmodulesIdentity, algebraMapMemSubmodule_3, algebraMapMemSubmodule_3, ← matrixEqInl, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem subEqSel (U : κ → M.Sub Unit) : Sub.pi U = isUnitGtElim (selImpl R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => selImpl R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [selImpl, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [subIdentity_17, e, Sub.matrixEqS]

theorem directSumSubmodulesEqComap_5 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.directSum X' ⊓ comap (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap k ⊥).map p ⊓ (X' ⊓ comap k' ⊥).map p' := by
  refine aEqB fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [subIdentity_33, specIffTop, iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionEqZero,
    arithmeticActionIdentity_11, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure PosSubmoduleEquivTendstoLocallyData (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [finiteIndexInProof_15 : Fintype ρ]
  [keyInProof_5 : Fintype κ]
  [fromRowsInProof_3 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] PosSubmoduleEquivTendstoLocallyData.finiteIndexInProof_15 PosSubmoduleEquivTendstoLocallyData.keyInProof_5 PosSubmoduleEquivTendstoLocallyData.fromRowsInProof_3

namespace PosSubmoduleEquivTendstoLocallyData
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

def eval (d : PosSubmoduleEquivTendstoLocallyData A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (isUnitGtElim (intMatrixCast R d.v) (fun i => U (d.a i)) ⊓ comap (intMatrixCast R d.k) ⊥).map (intMatrixCast R d.p)

def gen (a : A) : PosSubmoduleEquivTendstoLocallyData A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def degreeOfLeN (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem genIdentity_9 (a : A) : (gen a).eval U = U a := by
  change (isUnitGtElim (intMatrixCast R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ comap (intMatrixCast R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (intMatrixCast R (1 : Matrix Unit Unit ℤ)) = U a
  rw [matrixEqOne_10, matrixEqZero_103, comapSubmoduleEqTop, inf_top_eq, Sub.matrixEqS, isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.matrixEqS _

theorem evalIdentity_17 (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : (d.map t).eval U = (d.eval U).map (intMatrixCast R t) := by
  rw [eval, eval, Sub.hIdentity, ← mulIdentity_45]; rfl

theorem evalIdentity_20 (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : (d.degreeOfLeN d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← directSumSubmodulesEqComap_5, ← fromBlocksEqDirectSumSubmodules_2, ← e, ← fromBlocksIdentity_14, ← fromBlocksIdentity_14, ← selIdentitySelEq,
    ← matrixIdentity_406, ← fromRowsIdentity_4, ← matrixEqZero_103, ← matrixIdentity_406]
  rfl

theorem evalEqX {M : SubmoduleSystem.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : GeneratedBy (Set.range U) ι S) : ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.subEqSubmoduleSystem
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := isUnitIdentity_4 k
  obtain ⟨c', p', hc', rfl⟩ := isUnitIdentity_4 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selImpl ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [smulMemMapSmulEq hc', comapSubmoduleIdentity_6 hc, subEqSel, ← funext ha, ← selIdentity_2 (R := ℚ)]
  rfl

theorem existsMatrixSub {M : FiniteMassSubmoduleSystem.{u} R} (U : A → M.Sub Unit) (d : PosSubmoduleEquivTendstoLocallyData A ι) : FiniteMassSubmoduleSystem.rank (M := M) (d.eval U) =
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := isUnitGtElim (intMatrixCast R d.v) fun i => U (d.a i)
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R d.k) X
  have h₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R (fromRows d.k d.p)) X
  have h₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R d.p) (X ⊓ comap (intMatrixCast R d.k) ⊥)
  rw [inf_assoc, ← subIdentity_33, ← fromRowsIdentity_4] at h₃
  rw [mulIdentity_45, mulIdentity_45, ← algebraMapMemSubmodule_3, ← algebraMapMemSubmodule_3, eval]
  linarith
end PosSubmoduleEquivTendstoLocallyData

end InfAssocFromRowsTheory
end ArithmeticProofFramework
