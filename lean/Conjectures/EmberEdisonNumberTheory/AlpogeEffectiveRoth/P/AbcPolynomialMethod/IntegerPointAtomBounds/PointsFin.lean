import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.Points

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

class CardNatAbsCondition where
  sz : ℕ → ℕ
  factorialBound : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundInProof_92 : ∀ d n M, normLePow d n M ≤ arithmeticConstantTuple_2 d n M

variable [CardNatAbsCondition]

abbrev ExplicitBoundsCarrier_5 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardNatAbsCondition.sz k)) × (Fin s → Fin (k * k * CardNatAbsCondition.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def constantTupleConstantFamily (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := CardNatAbsCondition.normLePow (Fintype.card ι) n
    (DepZMODTheory.explicitBounds_40 k s)
def castLESuccLeSucc {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (constantTupleConstantFamily ι n s k + 1))
    (m : ι) : Fin (DepZMODTheory.constantTupleConstantFamily ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (CardNatAbsCondition.powBoundInProof_92 _ _ _))

section pointsFin
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure ExpVectorCondition : Prop where
  le : s ≤ k
  pos : 0 < DepZMODTheory.explicitBounds_12 k s
  count : DepZMODTheory.explicitBounds_64 k s s / CardNatAbsCondition.sz k < (DepZMODTheory.explicitBounds_12 k s / 2) ^ Fintype.card (elimInr
      (DepZMODTheory.depthInProof_3 ι κ φ n s))
  theta : 3 ≤ DepZMODTheory.explicitBounds_12 k s * CardNatAbsCondition.sz k
  normLePow : constantTupleConstantFamily ι n s k < CardNatAbsCondition.sz k
  log : (k + 1 : ℝ) * Real.log ((DepZMODTheory.arithmeticExplicitInequalities (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ DepZMODTheory.explicitBounds_16 k / k * CardNatAbsCondition.sz k
  uniformMordellCountSharpEqRoot : (k + 2) ^ s * ((1 + (constantTupleConstantFamily ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardNatAbsCondition.sz k

variable {ι κ φ s k}
def maxLex (x : ExplicitBoundsCarrier_5 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (CardNatAbsCondition.sz k : ℝ≥0)
def lexInProof (x : ExplicitBoundsCarrier_5 ι φ s k) : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℝ≥0
  | .inl l => maxLex x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxLex x l
  | _ => 1
def explicitBounds_43 (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardNatAbsCondition.sz k : ℝ)

variable (κ)
open Classical in
def submoduleArithmetic (i : Fin s) : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s
    (DepZMODTheory.constantTupleConstantFamily ι n s k))) :=
  .submoduleInProof_45 (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (DepZMODTheory.univFilter_5 κ i) (2 * DepZMODTheory.explicitBounds_12 k s)))
    ((Finset.univ : Finset (ι → Fin (constantTupleConstantFamily ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, castLESuccLeSucc g))) (DepZMODTheory.univFilter_5 κ i) (2 * DepZMODTheory.explicitBounds_12
          k s)))

open Classical in
def univFilterLex (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ DepZMODTheory.univFilter_5 κ i then lexInProof x l else 0

open Classical in
def pointsInProof_3 (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) (Pre : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)
    (DepZMODTheory.PointsImpl ι s
    (DepZMODTheory.constantTupleConstantFamily ι n s k)))) :
    SubmoduleAtomRulesData (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)) where
  z := .inr (.inl i)
  T := DepZMODTheory.univFilter_5 κ i
  θ := DepZMODTheory.explicitBounds_12 k s
  ω := univFilterLex κ x i
  γ := DepZMODTheory.explicitBounds_32 k s (i + 1) (explicitBounds_43 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := DepZMODTheory.maxInProof_20 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ submoduleArithmetic κ n i ⊓ DepZMODTheory.submoduleArithmetic_2 κ n }

def submodulePoints_2 (x : ExplicitBoundsCarrier_5 ι φ s k) : ℕ → submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)
    (DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)))
  | 0 => DepZMODTheory.submoduleArithmetic_2 κ n
  | j + 1 => if h : j < s then submodulePoints_2 x j ⊓ (pointsInProof_3 κ n x ⟨j, h⟩ (submodulePoints_2 x j)).K (.inl
      ()) else submodulePoints_2 x j

def submodulePoints (x : ExplicitBoundsCarrier_5 ι φ s k) (i : Fin s) : submoduleInProof_6 (IhCases (DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s)
    (DepZMODTheory.PointsImpl ι s
    (DepZMODTheory.constantTupleConstantFamily ι n s k))) :=
  (pointsInProof_3 κ n x i (submodulePoints_2 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def pointsFin (x : ExplicitBoundsCarrier_5 ι φ s k) : FinDecDepRulesData where
  ι := DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s
  V := DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k)
  fin := inferInstance
  dec := DepZMODTheory.priorityInProof ι κ φ s
  k := CardNatAbsCondition.sz k
  n := n
  dep := DepZMODTheory.depthInProof_3 ι κ φ n s
  τ := lexInProof x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => pointsInProof_3 κ n x i (submodulePoints_2 κ n x i)
end pointsFin

end ExplicitBounds.AtomDepTheory_2
