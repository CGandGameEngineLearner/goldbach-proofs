module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.StarIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open RadialMetricAction ResidueGeometry DependsOnIndATheory
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def toFunInvFun (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.isCentered E hE).smul c⟩

variable [W.IsDense] {x y : (MixedSampleSpace → Γ) → W.M.F}
theorem addIdentity_56 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (c : ℝ≥0) (hx' : IsCenteredEquivariant (shiftProj W c x)) (hy' : IsCenteredEquivariant (shiftProj W c y))
    {E E' V V' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables (pairVariables E E') (pairVariables V V'))) :
    projFixedByStabilizer (pairVariables E V) ((x E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • entropyFiltration W fun ω => V ω + V' ω)) =
      shiftProj W c x E ⊞₂ shiftProj W c y V := by
  obtain ⟨u, u', ind⟩ := indepIff.1 h
  have hF : IsCenteredEquivariant fun E : MixedSampleSpace → Γ => c • entropyFiltration W E := eqvSmulGt submoduleInProof_64 c
  have fix : ∀ {z : (MixedSampleSpace → Γ) → W.M.F} {A A' : MixedSampleSpace → Γ}, Eqv z → IsUniformLocal (pairVariables A A') →
      IsFixedByStabilizer (pairVariables A A') (z A' ⊞₂ c • entropyFiltration W fun ω => A ω + A' ω) := fun hz hA =>
    ((eqvStarIdentity hz hF.eqv).comp (uniqueApplySymmApply (toFunInvFun Γ).toEquiv)).aevalEqU hA
  have isOpenMemTarget := distBound_55 ind (submoduleInjective E E') (submoduleInjective V V') (fix hx.eqv u) (fix hy.eqv u')
    (topEqv hx hF (u.addGt id).swap) (addIdentity_17 hx.eqv c u ▸ hx'.isCentered E u.computableGt)
  rw [← addIdentity_17 hx.eqv c u, ← addIdentity_17 hy.eqv c u', (matrixConditionIffPolynomialIff _).1 (hy'.isCentered V u'.computableGt), valueEqZero_8, mul_zero] at isOpenMemTarget
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm isOpenMemTarget (sq_nonneg _)))

theorem indAllInProof_2 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (c : ℝ≥0) (hx' : IsCenteredEquivariant (shiftProj W c x)) (hy' : IsCenteredEquivariant (shiftProj W c y))
    (h : Le x y) : Le (shiftProj W c x) (shiftProj W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := isRatLeSqrt (Γ × Γ) hE.1
  have all : IsUniformLocal (pairVariables (pairVariables E fun ω => (B ω).1) (pairVariables V fun ω => (B ω).2)) :=
    equivProdProdProdComm (indepIff.2 ⟨hE, (hB :), ind.symm⟩ : IsUniformLocal (pairVariables (pairVariables E V) B))
  have existsMatrixFull : IsUniformLocal (pairVariables (pairVariables (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (pairVariables V fun ω => (B ω).2)) :=
    all.addGt id
  have hF : IsCenteredEquivariant fun E : MixedSampleSpace → Γ => c • entropyFiltration W E := eqvSmulGt submoduleInProof_64 c
  rw [← addIdentity_56 hx hy c hx' hy' all, ← addIdentity_56 hx hy c hx' hy' existsMatrixFull, addIdentity_128]
  have fixed := compDefMapAddGt (toFunInvFun Γ) (starIdentity_6 hx hF hy.eqv hF.eqv h (submoduleInProof_68.smul c)) _ _ all
  exact congrArg (projFixedByStabilizer (pairVariables E V)) fixed

end ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
