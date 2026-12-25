module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

structure PreorderMonotoneMonotoneShiftData (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  monotoneInProof_6 : ∀ ϑ, Monotone (sh ϑ)
  addBound_27 : ∀ ϑ sumSubtypeAddSumSubtype l, sh sumSubtypeAddSumSubtype (sh ϑ l) ≤ sh (ϑ + sumSubtypeAddSumSubtype) l ∧ sh (ϑ + sumSubtypeAddSumSubtype) l ≤ sh sumSubtypeAddSumSubtype (sh ϑ l)
  lBound : ∀ l, sh 0 l ≤ l
  lBound_2 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  valueEqZero_86 : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  matrixEqCard_3 : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  subIdentity_32 : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  matrixEqAdd_7 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  mulBoundInProof_37 : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  mulBoundInProof_36 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  addLeMatrix_3 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendstoGtAtBot : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def LatticeSystem.subInProof_45 {R : Type} [CommRing R] (N : LatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toSubmoduleSystem.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.pow_mem ι⟩).1
structure LatticeSystem.lamInProof {R : Type} [CommRing R] (N : LatticeSystem.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.subInProof_45 (-φ) ι) + N.rel (N.subInProof_45 φ ι) A) atTop (𝓝 0)

structure LatticeSystem.subsemiringDep {R : Type} [CommRing R] (N N' : LatticeSystem.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.pow_mem ι⟩ = ⟨_, N'.pow_mem ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), ValuationSubringFintyCondition t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  comapSubmodule_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.comap t
  directSumSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.directSum (e κ B).1

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

structure SubMonoMonotoneShiftData where
  N : CompleteMeasuredSubmoduleSystem.{0} ℤ
  U : T → N.toSubmoduleSystem.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure LamSubMonoShiftData where
  N : LatticeSystem.{0} ℤ
  powDvdIdeal : N.lamInProof
  U : T → N.toSubmoduleSystem.Sub Unit
  mono : Monotone U
  unitInProof : ∀ φ, U (τ.sh (-φ) τ.o) = N.subInProof_45 φ Unit
  gen : N.GeneralPositionImpl fun p : T × ℝ => U p.1 ⊔ N.subInProof_45 p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.subInProof_45 (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v (fun i => U (l i)) ⊔ N.subInProof_45 φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : ClosedSubmoduleSystem
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  unitInProof : U τ.o = C.o
  hEqInProof_6 : ∀ ϑ l, U (τ.sh ϑ l) = C.scale (-ϑ) (U l)
  gen : C.toLatticeSystem.GeneralPositionImpl fun p : T × ℝ => C.subInProof p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toLatticeSystem.logIndex (C.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
