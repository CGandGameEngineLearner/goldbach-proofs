import New.Derivatives.Vacuum.GenericHomFibre
import New.Derivatives.Vacuum.ConjugateFibre

/-!
# The fibre at an embedding of a homomorphism from the generic fibre

Let `A`, `B` be group objects over `𝓞 K`, `X` the generic fibre of `A`, and `q` a morphism from
`X` to `B` that is additive on points (`IsAdditivePush`). For complex fibres `DA`, `DB` of `A`, `B`
at an embedding `σ` (any base changes along the complex base of `σ`) there are

* the projection `ρX : DA.left ⟶ X.left` of the complex fibre to the generic fibre, and
* an additive morphism `fD : DA ⟶ DB` with `fD ≫ (DB → B) = ρX ≫ q`,

(`GenHom.exists_fibreHom`). By `GenHom.complexPush_fibrePoint`, `fD` induces
`GenHom.complexPush` on complex points. So the fibres of a homomorphism of generic fibres need
not be supplied.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory

namespace New.Arakelov.GenHom

open CartesianMonoidalCategory

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}

/-- **The fibre at an embedding of a homomorphism from the generic fibre.** -/
theorem exists_fibreHom (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsAdditivePush q) (σ : K →+* ℂ) {DA DB : Over (Spec (of ℂ))} [AddObj DA] [AddObj DB]
    [ModuleObj O DA] [ModuleObj O DB]
    {rA : (Over.map (complexBase σ)).obj DA ⟶ A}
    (hrA : IsGroupBaseChange (R := O) (complexBase σ) rA)
    {rB : (Over.map (complexBase σ)).obj DB ⟶ B}
    (hrB : IsGroupBaseChange (R := O) (complexBase σ) rB) :
    ∃ (ρX : DA.left ⟶ X.left) (fD : DA ⟶ DB),
      ρX ≫ X.hom = DA.hom ≫ Spec.map (ofHom σ) ∧ ρX ≫ p.left = rA.left ∧ IsAdditive fD ∧
      fD.left ≫ rB.left = ρX ≫ q.left := by
  obtain ⟨j, hj, hjp⟩ := exists_baseChange_factor (Spec.map (ofHom σ)) (genericBase K)
    (specMap_comp_genericBase σ) hp hrA
  have hX : j.left ≫ X.hom = DA.hom ≫ Spec.map (ofHom σ) := Over.w j
  have hqw : q.left ≫ B.hom = X.hom ≫ genericBase K := Over.w q
  have hw : (j.left ≫ q.left) ≫ B.hom = DA.hom ≫ complexBase σ := by
    rw [Category.assoc, hqw, ← Category.assoc, hX, Category.assoc, specMap_comp_genericBase]
  let fD : DA ⟶ DB := Over.homMk (hrB.isPullback.lift (j.left ≫ q.left) DA.hom hw)
    (hrB.isPullback.lift_snd _ _ _)
  have hfD : fD.left ≫ rB.left = j.left ≫ q.left := hrB.isPullback.lift_fst _ _ _
  have key {T : Over (Spec (of ℂ))} (x : T ⟶ DA) :
      hrB.pointEquiv (x ≫ fD) =
        pushPoint q (show (T.hom ≫ Spec.map (ofHom σ)) ≫ genericBase K = T.hom ≫ complexBase σ by
          rw [Category.assoc, specMap_comp_genericBase]) (hj.pointEquiv x) := by
    apply Over.OverMorphism.ext
    rw [IsGroupBaseChange.pointEquiv_apply, pushPoint_left, IsGroupBaseChange.pointEquiv_apply]
    change (x.left ≫ fD.left) ≫ rB.left = (x.left ≫ j.left) ≫ q.left
    rw [Category.assoc, hfD, Category.assoc]
  have h_universal : (fst DA DA + snd DA DA) ≫ fD = fst DA DA ≫ fD + snd DA DA ≫ fD := by
    apply hrB.pointEquiv.injective
    rw [key, hj.pointEquiv.map_add, hq, hrB.pointEquiv.map_add, key, key]
  exact ⟨j.left, fD, hX, hjp, isAdditive_of_universal h_universal, hfD⟩

end New.Arakelov.GenHom
