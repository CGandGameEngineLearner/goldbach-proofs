import New.Derivatives.Vacuum.ComplexFibreHeight
import New.Derivatives.Vacuum.PhysicalCMVariety

/-!
# The geometric height of the physical CM abelian variety

`New.Parameters.cmVariety P s` is the one physical CM abelian variety over `ℂ` at the stage `s`
(the complex torus of the half-ideal lattice of `P.E s`; T7). Its geometric height is

> `ERH.cmVarietyHeight P s := New.Arakelov.complexFaltingsHeight (P.cmVariety s)`,

the Faltings height of any integral model of it over the integers of a number field. It is a real
number attached to `(P, s)` with no free parameter and no choice of a model:

* `ERH.cmVarietyHeight_eq`: for EVERY abelian scheme `A` over the integers of a number field
  `K`, with a Faltings height, and every additive isomorphism from `P.cmVariety s` to the complex
  fibre of `A` at an embedding of `K`, `faltingsHeight A = ERH.cmVarietyHeight P s`. (`HasHeight`:
  smooth with a height in some chart — no projective embedding of the integral model.) This is the
  shape in which the integral models of the physical variety are produced
  (`e : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A`).
* `ERH.cmVarietyHeight_eq_of_isGroupBaseChange`: the same for a model given by a base change
  `p : P.cmVariety s ⟶ A`.

So two producers that use two integral models of `P.cmVariety s` (the model of the vacuum
construction and the model on which a height formula is proved) are computing the same number.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **The geometric height of the physical CM abelian variety at the stage `s`**: the Faltings
height of any integral model of `P.cmVariety s` over the integers of a number field. -/
def cmVarietyHeight (P : New.Parameters k) (s : ℕ) : ℝ :=
  complexFaltingsHeight (P.cmVariety s)

/-- **Every integral model of the physical CM variety has the height `cmVarietyHeight P s`.** -/
theorem cmVarietyHeight_eq (P : New.Parameters k) (s : ℕ) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] (hA : HasHeight A)
    (e : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A) [IsAdditive e.hom] :
    faltingsHeight A = cmVarietyHeight P s :=
  (complexFaltingsHeight_eq_of_iso σ hA e).symm

/-- The same for a model given by a base change `p : P.cmVariety s ⟶ A` of group objects,
linear for the action of the integers of `P.E s`. -/
theorem cmVarietyHeight_eq_of_isGroupBaseChange (P : New.Parameters k) (s : ℕ) {K : Type}
    [Field K] [NumberField K] (σ : K →+* ℂ) {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] (hA : HasHeight A)
    {p : (Over.map (complexBase σ)).obj (P.cmVariety s) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) (complexBase σ) p) :
    faltingsHeight A = cmVarietyHeight P s :=
  (complexFaltingsHeight_eq σ hA hp.toInt).symm

/-- Two integral models of the physical CM variety have the same Faltings height. -/
theorem faltingsHeight_eq_of_iso_cmVariety (P : New.Parameters k) (s : ℕ) {K K' : Type}
    [Field K] [NumberField K] [Field K'] [NumberField K'] (σ : K →+* ℂ) (σ' : K' →+* ℂ)
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] (hA : HasHeight A)
    {B : Over (Spec (of (𝓞 K')))} [IsAbelianScheme B] (hB : HasHeight B)
    (e : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A) [IsAdditive e.hom]
    (e' : P.cmVariety s ≅ (Over.pullback (complexBase σ')).obj B) [IsAdditive e'.hom] :
    faltingsHeight A = faltingsHeight B := by
  rw [cmVarietyHeight_eq P s σ hA e, cmVarietyHeight_eq P s σ' hB e']

/-- **Every integral abelian-scheme model of the physical CM variety has a height.** Let `A` be
an abelian scheme over the integers of a number field `K`, smooth of relative dimension `d`, with
an additive isomorphism from `P.cmVariety s` to its complex fibre at an embedding of `K`. Then
`A` has a Faltings height. The projective embedding is that of `P.cmVariety s`
(`isProjEmbedding_cmVarietyBundle`); nothing is asked of the integral model, and nothing at the
other embeddings of `K`. -/
theorem hasHeight_of_iso_cmVariety (P : New.Parameters k) (s : ℕ) {K : Type} [Field K]
    [NumberField K] (σ : K →+* ℂ) {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A) [IsAdditive e.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom) : HasHeight A :=
  hasHeight_of_complexFibre_isProjEmbedding σ
    ((IsGroupBaseChange.toInt
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ))).precomp_iso e)
    (P.isProjEmbedding_cmVarietyBundle s) hsm

/-- **The height of every integral abelian-scheme model of the physical CM variety is
`cmVarietyHeight P s`**, with no hypothesis on the model beyond: abelian scheme, smooth of some
relative dimension, complex fibre additively isomorphic to `P.cmVariety s`. -/
theorem faltingsHeight_eq_cmVarietyHeight (P : New.Parameters k) (s : ℕ) {K : Type} [Field K]
    [NumberField K] (σ : K →+* ℂ) {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A) [IsAdditive e.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom) :
    faltingsHeight A = cmVarietyHeight P s :=
  cmVarietyHeight_eq P s σ (hasHeight_of_iso_cmVariety P s σ e hsm) e

end ERH
