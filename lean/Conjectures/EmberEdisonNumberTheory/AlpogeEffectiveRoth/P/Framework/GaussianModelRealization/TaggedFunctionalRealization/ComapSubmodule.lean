module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmoduleEqDirectSum

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R}
  {ι κ κ' μ ν ν' infinitePlaceInProof : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype infinitePlaceInProof]

section one
variable (ρ : PreorderSubMonotoneTagData r)

theorem relEqENNReal_7 (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, ← matrixEqUniv, ← matrixEqUniv_2, ρ.rel_eq]
  congr 2
  apply Matrix.ext
  intro k i
  change (∑ _ : Unit, (1 : ℚ) * 1) = 1
  simp

theorem relEqENNReal_3 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := relEqENNReal_7 ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, one] using h

theorem relIdentity_61 {M : MeasuredSubmoduleSystem.{0} ℚ} (X P P' : M.toSubmoduleSystem.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf, M.rel_inf]

theorem relEqElim (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (detNeZero_2 q (ρ.U ∘ a) ⊓ mvPolynomialIffEval p (ρ.K ∘ b)) (mvPolynomialIffEval p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, matrixIdentity_195, relIdentity_61]

theorem lowComapSubmodule (b₀ : infinitePlaceInProof → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).comap m = mvPolynomialIffEval (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × infinitePlaceInProof → infinitePlaceInProof)) :=
  univInf m _
end one

variable (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R)

inductive SubMatrixRelEqCases : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      SubMatrixRelEqCases (detNeZero_2 q (ρ.U ∘ a) ⊓ mvPolynomialIffEval p (ρ.K ∘ b)) (detNeZero_2 q (ρ'.U ∘ a) ⊓ mvPolynomialIffEval p (ρ'.K ∘ b))

inductive SubMatrixLowRelEqCases : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (m : Matrix μ ν ℚ) :
      SubMatrixLowRelEqCases (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem SubMatrixRelEqCases.directSumSubmodules {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : SubMatrixRelEqCases ρ ρ' X X')
    (h' : SubMatrixRelEqCases ρ ρ' Y Y') : SubMatrixRelEqCases ρ ρ' (X.directSum Y) (X'.directSum Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, fromBlocksEqDirectSumSubmodules, fromBlocksEqDirectSumSubmodules_3, directSumSubmodulesIdentity_3] using
    SubMatrixRelEqCases.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem SubMatrixRelEqCases.compElimInfAssoc {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    SubMatrixRelEqCases ρ ρ' (X ⊓ mvPolynomialIffEval p' (ρ.K ∘ b')) (X' ⊓ mvPolynomialIffEval p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, matrixIdentity_195, inf_assoc] using
    SubMatrixRelEqCases.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace SubMatrixLowRelEqCases
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem submoduleEqTop (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [directSumSubmodulesIdentity, ← sup_sup_distrib_right] using SubMatrixLowRelEqCases.mk (b₀ := b₀) (h.directSumSubmodules h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    SubMatrixLowRelEqCases ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.subDirectSumSubmodules, Sub.hIdentity, sup_assoc, sup_eq_right.2 (arithmeticActionSumMemLe t _)] using
    SubMatrixLowRelEqCases.mk (b₀ := b₀) h (t * m)

theorem comapSubmodule (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A')
    (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊓ B.comap t) (A' ⊓ B'.comap t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [comapSubmoduleEqDirectSum, comapSubmoduleEqDirectSum, lowComapSubmodule, lowComapSubmodule]
  exact .mk ((h.directSumSubmodules h').compElimInfAssoc _ _) _

theorem degreeOfLeN (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comapIffValuation_4] using hA.comapSubmodule 1 hB

theorem lowBound (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end SubMatrixLowRelEqCases

theorem SubMatrixRelEqCases.relDistinct {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (mvPolynomialIffEval p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (relEqElim ρ a b b' q p p').le)

theorem SubMatrixLowRelEqCases.relDistinct {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, lowComapSubmodule]
  exact h.relDistinct _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem SubMatrixRelEqCases.idealIdentity_5 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (mvPolynomialIffEval p' (ρ'.K ∘ b')) = c * ρ.M.rel X (mvPolynomialIffEval p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [relEqElim, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, relEqElim]

theorem SubMatrixLowRelEqCases.relIdentity_94 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, lowComapSubmodule, lowComapSubmodule]
  exact h.idealIdentity_5 hN _ _

theorem SubMatrixLowRelEqCases.idealIdentity_5 {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.submoduleEqTop hB).relIdentity_94 hN
  rw [ρ.M.rel_add hB.lowBound.1 le_sup_right, ρ'.M.rel_add hB.lowBound.2 le_sup_right, hB.relIdentity_94 hN, mul_add,
    ρ.M.relIdentity, ρ'.M.relIdentity] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.relDistinct)).1 h

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
