import New.Derivatives.Vacuum.ConjugateHom
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-!
# Two fibres of one group object are conjugate

Let `X` be a group object over `U`, let `A` be a base change of `X` along `c : T ⟶ U` and `D` a
base change of `X` along `d : S ⟶ U`, and let `b : S ⟶ T` with `b ≫ c = d`. Then `D` is a base
change of `A` along `b`, by a morphism compatible with the two projections to `X`
(`exists_baseChange_factor`). For `X` over a field `L`, two embeddings `σ₀`, `σ` of `L` in `ℂ` and
an automorphism `s` of `ℂ` with `s ∘ σ₀ = σ`, this says that the complex fibre of `X` at `σ` is the
conjugate by `s` of the complex fibre at `σ₀`.

A morphism of the fibres along `d` that covers a morphism `φ` of the group objects over `U` covers
the morphism of the fibres along `c` that covers `φ` (`baseChangeHom_factor`): the conjugate of the
fibre of `φ` at `σ₀` is the fibre of `φ` at `σ`.

The first statement is `New.ModelDescent.factor_linear_base_change` with the canonical pull-back
replaced by an arbitrary base change; the proof is the same.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits New New.Variety
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- **A base change along a composite is a base change of the intermediate base change.** -/
theorem exists_baseChange_factor {S T U : Scheme.{0}} (b : S ⟶ T) (c : T ⟶ U) {d : S ⟶ U}
    (e : b ≫ c = d) {O : Type} [Ring O] {X : Over U} [AddObj X] [ModuleObj O X] {A : Over T}
    [AddObj A] [ModuleObj O A] {D : Over S} [AddObj D] [ModuleObj O D]
    {p₀ : (Over.map c).obj A ⟶ X} (h₀ : IsGroupBaseChange (R := O) c p₀)
    {p : (Over.map d).obj D ⟶ X} (hp : IsGroupBaseChange (R := O) d p) :
    ∃ j : (Over.map b).obj D ⟶ A,
      IsGroupBaseChange (R := O) b j ∧ j.left ≫ p₀.left = p.left := by
  subst d
  have hw : p.left ≫ X.hom = (D.hom ≫ b) ≫ c := p.w.trans (Category.assoc D.hom b c).symm
  let u₀ : D.left ⟶ A.left := h₀.isPullback.lift p.left (D.hom ≫ b) hw
  let u : (Over.map b).obj D ⟶ A := Over.homMk u₀ (h₀.isPullback.lift_snd _ _ _)
  have uf : u.left ≫ p₀.left = p.left := h₀.isPullback.lift_fst _ _ _
  have us : u.left ≫ A.hom = D.hom ≫ b := h₀.isPullback.lift_snd _ _ _
  let j (Y : Over S) : (Over.map c).obj ((Over.map b).obj Y) ⟶ (Over.map (b ≫ c)).obj Y :=
    Over.homMk (𝟙 _) (by simp [Over.map])
  have compare {Y : Over S} (x : Y ⟶ D) :
      h₀.pointEquiv ((Over.map b).map x ≫ u) = j Y ≫ hp.pointEquiv x := by
    ext1
    change (x.left ≫ u.left) ≫ p₀.left = 𝟙 _ ≫ x.left ≫ p.left
    rw [Category.assoc, uf, Category.id_comp]
  refine ⟨u, ⟨?_, ?_⟩, uf⟩
  · apply IsPullback.of_right (h₁₂ := p₀.left) (v₁₃ := X.hom) (h₂₂ := c) _ us h₀.isPullback
    simpa only [uf] using hp.isPullback
  · intro Y
    constructor
    · intro x y
      apply h₀.pointEquiv.injective
      rw [compare, hp.pointEquiv.map_add, comp_add, h₀.pointEquiv.map_add, compare, compare]
    · intro a x
      apply h₀.pointEquiv.injective
      rw [compare, hp.pointEquiv.map_smul, ModuleObj.comp_smul, h₀.pointEquiv.map_smul, compare]

/-- **The conjugate of the fibre of a morphism is its fibre at the conjugate embedding.** If
`f : A ⟶ B` and `fD : DA ⟶ DB` both cover `φ : X ⟶ Y`, and `jA`, `jB` are compatible with the
projections, then `fD` covers `f`. -/
theorem baseChangeHom_factor {S T U : Scheme.{0}} {b : S ⟶ T} {c : T ⟶ U} {d : S ⟶ U}
    {O : Type} [Ring O] {X Y : Over U} {A B : Over T} [AddObj B] [ModuleObj O B] [AddObj Y]
    [ModuleObj O Y] {DA DB : Over S}
    {pA : (Over.map c).obj A ⟶ X} {pB : (Over.map c).obj B ⟶ Y}
    (hB : IsGroupBaseChange (R := O) c pB)
    {qA : (Over.map d).obj DA ⟶ X} {qB : (Over.map d).obj DB ⟶ Y}
    {jA : (Over.map b).obj DA ⟶ A} {jB : (Over.map b).obj DB ⟶ B}
    (hjA : jA.left ≫ pA.left = qA.left) (hjB : jB.left ≫ pB.left = qB.left)
    {φ : X ⟶ Y} {f : A ⟶ B} {fD : DA ⟶ DB}
    (hf : f.left ≫ pB.left = pA.left ≫ φ.left) (hfD : fD.left ≫ qB.left = qA.left ≫ φ.left) :
    fD.left ≫ jB.left = jA.left ≫ f.left := by
  refine hB.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hjB, hfD, Category.assoc, hf, ← hjA, Category.assoc]
  · have h1 : jB.left ≫ B.hom = DB.hom ≫ b := Over.w jB
    have h2 : jA.left ≫ A.hom = DA.hom ≫ b := Over.w jA
    have h3 : fD.left ≫ DB.hom = DA.hom := Over.w fD
    have h4 : f.left ≫ B.hom = A.hom := Over.w f
    rw [Category.assoc, h1, ← Category.assoc, h3, Category.assoc, h4, h2]

end ERH.VacuumDescent.CubicalFibreModel
