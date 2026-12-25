module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} [Fintype V]

def cosSin (θ : ℝ) (p : EuclideanPlane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def valueEqZero_7 (K : Set EuclideanPlane) (θ : ℝ) : ℝ := sSup (cosSin θ '' K)

def sinInProof (K : Set EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, valueEqZero_7 K θ) / 2

def rangeInProof_19 (y : V → EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, valueEqZero_7 (Set.range y) θ) / 2

def rangeInProof_18 (y : V → EuclideanPlane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, valueEqZero_7 (Set.range y) θ) / 2

end ArithmeticProofFramework.FlatRealization
