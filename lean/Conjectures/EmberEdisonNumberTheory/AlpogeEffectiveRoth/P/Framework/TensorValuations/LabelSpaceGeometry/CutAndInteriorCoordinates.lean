module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks

abbrev weierstrassCurveSubmodule := Fin 2 × Bool
abbrev LamDenseIsDenseLamData (g : ℕ) := Fin 2 → Fin g
abbrev MeasureProdCondition (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev mvPolynomialMatrix (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def succCastSucc (s : LamDenseIsDenseLamData g) (l : weierstrassCurveSubmodule) : MeasureProdCondition g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def lastInProof (e : mvPolynomialMatrix g) : MeasureProdCondition g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def cutAndInteriorCoordinates (Q : Type) [DecidableEq Q] (z : weierstrassCurveSubmodule → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def evalIdentity_9 (g : ℕ) (Q : Type) [DecidableEq Q] (x : mvPolynomialMatrix g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def algebraMapIdentity_15 [Fintype Q] [DecidableEq Q] (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (x : mvPolynomialMatrix g → Q) : ℚ :=
  ∑ e : MeasureProdCondition g → Q, if ∀ p, e (lastInProof p) = x p then ∏ s, B s fun l => e (succCastSucc s l) else 0

def expIntegral (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : weierstrassCurveSubmodule → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def sumMemSubmodule_2 (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : weierstrassCurveSubmodule → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev GeneratorsCondition (g k : ℕ) := LamDenseIsDenseLamData g → Fin 3 → Fin (k + 1)

def elimEqMatrix [Fintype Q] [DecidableEq Q] (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition g k) : (mvPolynomialMatrix g → Fin k → Q) → ℚ :=
  algebraMapIdentity_15 fun s => expIntegral L k fun c => τ s c

def comapBoundZeroLeOneLe (g k j A A' : ℕ) : Finset (Fin j → GeneratorsCondition g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure ArithmeticCondition [Fintype Q] [DecidableEq Q] (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = cutAndInteriorCoordinates Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def withLpToLp_3 (s : LamDenseIsDenseLamData g) : EuclideanPlane := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def withLpToLp_2 (e : MeasureProdCondition g) : EuclideanPlane :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev TendstoFinsetSumCondition (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def withLpToLp {m : ℕ} (p : TendstoFinsetSumCondition m) : EuclideanPlane := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def distBound_6 (m : ℕ) (a b : Bool) : TendstoFinsetSumCondition m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : LamDenseIsDenseLamData (2 * m)) (l : weierstrassCurveSubmodule) : TendstoFinsetSumCondition m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def elimCenterInvariant {m : ℕ} (e : mvPolynomialMatrix (2 * m)) : TendstoFinsetSumCondition m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def oneLeValuation {a h : ℕ} (s : LamDenseIsDenseLamData (a * h)) : LamDenseIsDenseLamData a := fun i => (s i).divNat

def existsTop {a h : ℕ} (e : mvPolynomialMatrix (a * h)) : mvPolynomialMatrix a := (e.1, e.2.1, e.2.2.divNat)

def DistBoundDistCondition {m : ℕ} (d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (distBound_6 m a b, distBound_6 m (!a) (!b))) → d p q ≤ dist (withLpToLp p) (withLpToLp q)

def distBound_61 {m : ℕ} (d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ) : ℝ :=
  d (distBound_6 m true true) (distBound_6 m false false) + d (distBound_6 m true false) (distBound_6 m false true)

end GridTensorNetworks

end ArithmeticProofFramework
