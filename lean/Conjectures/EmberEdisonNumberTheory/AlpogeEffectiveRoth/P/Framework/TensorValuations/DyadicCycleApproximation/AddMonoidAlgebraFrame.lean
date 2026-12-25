module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition

@[expose] public section

open Finset

namespace ArithmeticProofFramework.DyadicCycleBound
noncomputable section

abbrev matrixInProof_7 := ℕ →₀ ℤ
abbrev submoduleInProof_3 := AddMonoidAlgebra ℤ matrixInProof_7

def mono (i : ℕ) (p : SignType × ℤ) : submoduleInProof_3 := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def normEqCastGt (e : matrixInProof_7) : submoduleInProof_3 := AddMonoidAlgebra.single e 1

def supportLeUniv (e : matrixInProof_7) : ℤ := e.sum fun _ a => a
def lengthInProof (e : matrixInProof_7) : ℕ := e.sum fun _ a => a.natAbs

def idealEqLog (D : ℕ) (w : submoduleInProof_3) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((lengthInProof e : ℝ) / D)

def CoeffSupportCondition (lo hi : ℕ) (w : submoduleInProof_3) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def coeffSum (P : matrixInProof_7 → Prop) (w : submoduleInProof_3) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-supportLeUniv e) else 0
def ev (w : submoduleInProof_3) : ℚ := coeffSum (fun _ => True) w

def RangeSubmoduleCondition (H : ℕ → ℕ) (i : ℕ) (e : matrixInProof_7) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def comapBoundZeroLeOneLe (H : ℕ → ℕ) (i : ℕ) (w : submoduleInProof_3) : ℚ := coeffSum (RangeSubmoduleCondition H i) w

def CoreCondition (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def MatrixFinsuppCondition (i : ℕ) (g' g : submoduleInProof_3) : Prop :=
  ∀ P : matrixInProof_7 → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, coeffSum P (L * g') = coeffSum P (L * g)

def AddMonoidAlgebraCondition_2 (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure AddMonoidAlgebraData where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev addMonoidAlgebra := Option Bool

open Classical in
structure ConstVarSaturationData (D i : ℕ) (p : AddMonoidAlgebraData) (I : Prop) (g : addMonoidAlgebra → submoduleInProof_3) : Prop where
  epImpl : ∀ s, CoeffSupportCondition i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : AddMonoidAlgebraCondition_2 (-p.b) (ev (g (some false)))
  div : AddMonoidAlgebraCondition_2 p.ζ (ev (g (some true)))
  norm : ∀ s, idealEqLog D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  valuePos_26 : 0 < D

def Frame.Flat (frameInProof : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ frameInProof.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → frameInProof.H j = h
lemma Frame.Flat.intermediateFieldGt {frameInProof : Frame} {i i' h j j' : ℕ} (H : frameInProof.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    frameInProof.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def AddMonoidAlgebraData.SignIdentityWittVectorCondition (p : AddMonoidAlgebraData) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def idealMvPowerSeries_6 {X Y : Type} (n : ℝ) (T : X → Y → submoduleInProof_3) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → submoduleInProof_3) (B : M → Y → submoduleInProof_3), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end ArithmeticProofFramework.DyadicCycleBound
