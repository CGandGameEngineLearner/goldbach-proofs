import Lib.Weil.Construction.ThetaDictionary

/-!
# The lattice of the Weil dictionary as a period lattice

The lattice `realLattice E n` of the Weil dictionary — the image of `𝔞₀ⁿ = (E ∩ α Ô)ⁿ` in
`ℂ^(Φ × n)` — is the period lattice, in the sense of the adelic frames of
`Lib/Shimura/Uniformisation/AdelicFrames.lean`, of the scalar frame `α` and the trivial torsion
class, read through an explicit complex linear isomorphism from the real vectors `(E ⊗ ℝ)ⁿ`
(with the complex structure of the CM type) onto `ℂ^(Φ × n)`.

## Main statements

* `New.weilPeriodEquiv E n`: the isomorphism `(E ⊗ ℝ)ⁿ ≃ ℂ^(Φ × n)`, real linear and continuous;
  `New.weilPeriodEquiv_smul`: it is complex linear.
* `New.weilPeriodEquiv_toRealVectors`: it carries the vector of `γ ∈ Eⁿ` to `realImage γ`.
* `New.realLattice_eq_classLattice`: `realLattice E n` is the class lattice of the frame `α`.
-/

noncomputable section

open NumberField

namespace New

open WeilData stdLattice Space ThetaTori

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The image of the constant vector `1` in the coordinates of the Weil dictionary is a unit. -/
lemma isUnit_realImage_one : IsUnit (realImage fun _ : n ↦ (1 : E)) := by
  simp [Pi.isUnit_iff, realImage_apply, scaleIdele_fst_ne_zero]

variable (E n) in
/-- The isomorphism from the real vectors `(E ⊗ ℝ)ⁿ`, with coordinates indexed by `n` and the
infinite places, onto the space `ℂ^(Φ × n)` of the Weil dictionary: reindex and scale each
coordinate by the image of `1`. -/
def weilPeriodEquiv : Variety.RealVectors E n ≃L[ℝ] (InfinitePlace E × n → ℂ) :=
  ((LinearEquiv.curry ℝ ℂ n (InfinitePlace E)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℂ (Equiv.prodComm (InfinitePlace E) n) ≪≫ₗ
    (isUnit_realImage_one (E := E) (n := n)).unit.mulLeftLinearEquiv ℝ _).toContinuousLinearEquiv

omit [DecidableEq n] in
/-- The isomorphism `weilPeriodEquiv` in coordinates. -/
lemma weilPeriodEquiv_apply (w : Variety.RealVectors E n) (p : InfinitePlace E × n) :
    weilPeriodEquiv E n w p = realImage (fun _ : n ↦ (1 : E)) p * w p.2 p.1 := by
  obtain ⟨a, b⟩ := p
  simp [weilPeriodEquiv]

omit [DecidableEq n] in
/-- The isomorphism `weilPeriodEquiv` is complex linear. -/
lemma weilPeriodEquiv_smul (c : ℂ) (w : Variety.RealVectors E n) :
    weilPeriodEquiv E n (c • w) = c • weilPeriodEquiv E n w := by
  ext p
  simp only [weilPeriodEquiv_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq n] in
/-- The isomorphism `weilPeriodEquiv` carries the real vector of `γ ∈ Eⁿ` to `realImage γ`. -/
lemma weilPeriodEquiv_toRealVectors (γ : n → E) :
    weilPeriodEquiv E n (Variety.toRealVectors γ) = realImage γ := by
  ext p
  simp [weilPeriodEquiv_apply, Variety.toRealVectors, realImage_apply, div_eq_inv_mul]

/-- **The lattice of the Weil dictionary is a period lattice.** `realLattice E n` is the class
lattice of the scalar frame `α` and the trivial torsion class, in the coordinates
`weilPeriodEquiv`. -/
theorem realLattice_eq_classLattice :
    realLattice E n =
      Variety.classLattice (.scalar n (WeilData.α (E := E))) ⊥ (weilPeriodEquiv E n) := by
  ext x
  refine exists_congr fun γ ↦ ?_
  simp [weilPeriodEquiv, Variety.frameTorsionClass, Variety.frameCoords, mem_idealLattice,
    mem_stdLattice, ← map_inv, finiteImage, realImageHom, funext_iff, realImage_apply,
    div_eq_inv_mul]

end New
