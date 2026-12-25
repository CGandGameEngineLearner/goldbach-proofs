import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_12

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Q : ℕ} {Δ : Type}

theorem eqvIndepIdentity {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (hZImpl : Loc Z) (ha : IsFixedByStabilizer Z a)
    {V : MixedSampleSpace → ℤ} (hV : Loc V) {g : mixedRenamingGroup} (hg : moveVar g Z = Z) :
    g • eqvIndep Z x a l V = eqvIndep Z x a l (moveVar g V) := by
  have loc : Loc (mvPolynomialPolynomial_2 (x ∘ Z) V) := (hZImpl.evalEqZero hV).rootSharpMordellConjecture fun ω ω' h => by
    simp only [pairVariables, mvPolynomialPolynomial_2, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [eqvIndep, eqvIndep, locIdentity_3, isometrySmulLipschitzWithEq, ha g hg, smul_comm, locIdentity g loc]
  have move : moveVar g (mvPolynomialPolynomial_2 (x ∘ Z) V) = mvPolynomialPolynomial_2 (x ∘ moveVar g Z) (moveVar g V) := rfl
  rw [move, hg]

end PrimeNeZeroCondition_12

open PrimeNeZeroCondition_12 in
theorem zModLoc : PrimeNeZeroCondition_12 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := isRatLeSqrt (ZMod (p ^ j)) hs.loc
  have submoduleMatrixEvalIdentity : IsFixedByStabilizer E₀ (eqvIndep Z x a l (lieLeNorm E₀)) :=
    (submoduleMatrix_11 (lieLeNorm E₀) _).mono fun ω ω' h => by simp only [lieLeNorm, h]
  obtain ⟨eqv, -⟩ := eqvEqY h₀ submoduleMatrixEvalIdentity
  refine ⟨locInProof_3 E₀ (eqvIndep Z x a l (lieLeNorm E₀)), eqv, fun E hE hBoundedDegreeIdentity_2 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.evalEqZero i₀.2.1) (hBoundedDegreeIdentity_2.1.evalEqZero hBoundedDegreeIdentity_2.2.1)
    (ExportDependsOnTheory.extIffHE i₀ hBoundedDegreeIdentity_2 (ExportDependsOnTheory.bothInProof h₀ hE) fun _ => rfl)
  have inlInProof_2 : moveVar g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have dualNumberModel_2 : moveVar g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← inlInProof_2, locIdentity_6 submoduleMatrixEvalIdentity, eqvIndepIdentity l hs.loc hs.fix (i₀.1.rootSharpMordellConjecture fun ω ω' h => by simp only [lieLeNorm, h]) dualNumberModel_2]
  rfl

end Arithmetic.E.DenseGeometryEstimates
