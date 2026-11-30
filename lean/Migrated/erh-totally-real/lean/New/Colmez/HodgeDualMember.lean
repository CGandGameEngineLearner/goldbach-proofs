import New.Colmez.HodgeDualTypeLattice
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-!
# The dual member of the family of CM factors

Let `Φ` be a bottom CM type and `I` a nonzero fractional ideal of `P.F`. A complex abelian
variety uniformised by the coordinate space of the conjugate type with period lattice
`typeIdealLattice P (conjType P Φ) I^∨` (`I^∨` the trace dual; for instance erh-1's
`CMFactor P (conjType P Φ) (FractionalIdeal.dual ℤ ℚ I)`) is, in the coordinates of `Φ`
rescaled by `2πi`, uniformised with period lattice the Hodge dual of `typeIdealLattice P Φ I`,
and the order acts on these coordinates through the complex conjugates of the characters of `Φ`.

This is the dual abelian variety of the member `(Φ, I)` as a second member of the same family,
with the dual period lattice named (Yuan–Zhang §2.1; node P1,
`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §5).
-/

noncomputable section
open New NumberField Module CategoryTheory AlgebraicGeometry
open scoped Classical nonZeroDivisors ComplexConjugate

namespace ERH.Colmez

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable (P : Parameters k) (Φ : P.BottomCMType)
variable {X : Over (Spec (CommRingCat.of ℂ))} [AddObj X]

/-- The uniformisation of a variety of the conjugate type, in the coordinates of the type
rescaled by `2πi`. -/
def hodgeDualUnif (u : Uniformisation X (↥(conjType P Φ).1 → ℂ)) :
    Uniformisation X (↥Φ.1 → ℂ) :=
  u.ofLinearEquiv (hodgeTwist P Φ).symm.toContinuousLinearEquiv

lemma hodgeDualUnif_expMap (u : Uniformisation X (↥(conjType P Φ).1 → ℂ)) (z : ↥Φ.1 → ℂ) :
    (hodgeDualUnif P Φ u).expMap z = u.expMap ((hodgeTwist P Φ).symm z) := rfl

/-- **The period lattice of the dual member is the Hodge dual lattice.** -/
theorem hodgeDualUnif_lattice (I : FractionalIdeal (𝓞 P.F)⁰ P.F) (hI : I ≠ 0)
    (u : Uniformisation X (↥(conjType P Φ).1 → ℂ))
    (hu : u.lattice = typeIdealLattice P (conjType P Φ) (FractionalIdeal.dual ℤ ℚ I)) :
    (hodgeDualUnif P Φ u).lattice =
      (hodgePeriodPairing ↥Φ.1).dualSubmodule (typeIdealLattice P Φ I) := by
  rw [dualSubmodule_hodgePeriodPairing_typeIdealLattice_eq_conjType P Φ I hI, ← hu]
  ext z
  change (hodgeTwist P Φ).symm z ∈ u.lattice ↔ _
  constructor
  · intro hz
    exact Submodule.mem_map.mpr ⟨_, hz, (hodgeTwist P Φ).apply_symm_apply z⟩
  · intro hz
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
    change (hodgeTwist P Φ).symm (hodgeTwist P Φ v) ∈ u.lattice
    rwa [LinearEquiv.symm_apply_apply]

/-- **The dual member carries the conjugate action.** If the order acts on the uniformisation of
the conjugate type through its characters, it acts on the coordinates of `Φ` through the complex
conjugates of the characters of `Φ`. -/
theorem hodgeDualUnif_equivariant [ModuleObj (𝓞 P.F) X]
    (u : Uniformisation X (↥(conjType P Φ).1 → ℂ))
    (hu : ∀ (b : 𝓞 P.F) (v : ↥(conjType P Φ).1 → ℂ),
      u.expMap (fun τ ↦ τ.val (b : P.F) * v τ) = b • u.expMap v)
    (b : 𝓞 P.F) (z : ↥Φ.1 → ℂ) :
    (hodgeDualUnif P Φ u).expMap (fun σ ↦ conj (σ.val (b : P.F)) * z σ) =
      b • (hodgeDualUnif P Φ u).expMap z := by
  rw [hodgeDualUnif_expMap, hodgeDualUnif_expMap, ← hu]
  congr 1
  apply (hodgeTwist P Φ).injective
  rw [LinearEquiv.apply_symm_apply]
  ext σ
  rw [hodgeTwist_apply]
  have h1 : ((conjTypeEquiv P Φ σ).val (b : P.F)) = conj (σ.val (b : P.F)) := rfl
  have h2 : (hodgeTwist P Φ).symm z (conjTypeEquiv P Φ σ) =
      (2 * Real.pi * Complex.I)⁻¹ * z σ := by
    have h := congrFun ((hodgeTwist P Φ).apply_symm_apply z) σ
    rw [hodgeTwist_apply] at h
    rw [← h]
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  rw [h1, h2]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

end ERH.Colmez
