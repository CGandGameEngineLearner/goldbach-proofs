import Lib.CM.Colmez.GenericHomTransport
import Lib.CM.Colmez.UniformisationPeriodDatum
import Lib.CM.Colmez.HodgeDualTransport
import New.Derivatives.Vacuum.ConjugateHom

/-!
# The archimedean comparison at an embedding, from the morphisms of the complex fibres

Let `A`, `B` be group objects over `𝓞 K` and `Θ` a transport of their complex points
(`IsTangentTransport`, for instance `GenHom.complexPush` for a homomorphism from the generic
fibre). At an embedding `σ` let `DA`, `DB` be the complex fibres, with uniformisations `vA`, `vB`,
and let `fD : DA ⟶ DB` be a morphism that induces `Θ σ` on points.

* `GenHom.complexPush_fibrePoint`: for a homomorphism `q` from the generic fibre `X` of `A` to
  `B`, a morphism `fD` of the complex fibres that covers `q` induces `GenHom.complexPush` on
  points.
* `norm_mul_norm_mul_norm_eq_of_fibre_adjoint`: the archimedean comparison
  `‖t_B‖ ‖t_B'‖ ‖σ c‖ = ‖t_A‖ ‖t_A'‖ ‖σ c'‖` of one marked direction at `σ`
  (`norm_mul_norm_mul_norm_eq_of_dual_transports`) with the lifts taken from the uniformisations
  of the fibres: the only hypothesis on the lifts is that every pair of lifts of `fD`, `fD'` is
  adjoint for the Hodge pairing, which is the conclusion of
  `hodgePeriodPairing_embedding_lift_adjoint`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open scoped MonoidalCategory

namespace New.Arakelov

namespace GenHom

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsAdditivePush q)

/-- **A morphism of the complex fibres that covers a homomorphism from the generic fibre induces
its map on complex points.** Here `rX` is the projection of the complex fibre `DA` of `A` to the
generic fibre `X`. -/
theorem complexPush_fibrePoint (σ : K →+* ℂ) {DA DB : Over (Spec (of ℂ))} [AddObj DA] [AddObj DB]
    [ModuleObj O DA] [ModuleObj O DB]
    {rA : (Over.map (complexBase σ)).obj DA ⟶ A} (hrA : IsGroupBaseChange (complexBase σ) rA)
    {rB : (Over.map (complexBase σ)).obj DB ⟶ B} (hrB : IsGroupBaseChange (complexBase σ) rB)
    (rX : DA.left ⟶ X.left) (hX : rX ≫ X.hom = DA.hom ≫ Spec.map (ofHom σ))
    (hXA : rX ≫ p.left = rA.left) (fD : DA ⟶ DB) (hfD : fD.left ≫ rB.left = rX ≫ q.left)
    (x : ComplexPoint DA) :
    complexPush hp hq σ (fibrePointEquiv hrA x) = fibrePointEquiv hrB (x ≫ fD) := by
  have hx : x.left ≫ DA.hom = 𝟙 _ := Over.w x
  let t : Over.mk (Spec.map (ofHom σ)) ⟶ X := Over.homMk (x.left ≫ rX) (by
    change (x.left ≫ rX) ≫ X.hom = Spec.map (ofHom σ)
    rw [Category.assoc, hX, ← Category.assoc, hx, Category.id_comp])
  have ht : pushPoint p (specMap_comp_genericBase σ) t = fibrePointEquiv hrA x := by
    apply Over.OverMorphism.ext
    rw [pushPoint_left, fibrePointEquiv_left]
    change (x.left ≫ rX) ≫ p.left = _
    rw [Category.assoc, hXA]
  have hlift : complexLift hp σ (fibrePointEquiv hrA x) = t := by
    rw [← ht]
    exact (hp.pushAddEquiv (specMap_comp_genericBase σ)).symm_apply_apply t
  apply Over.OverMorphism.ext
  rw [complexPush_left, hlift, fibrePointEquiv_left]
  change (x.left ≫ rX) ≫ q.left = (x.left ≫ fD.left) ≫ rB.left
  rw [Category.assoc, Category.assoc, hfD]

end GenHom

variable {K : Type} [Field K] [NumberField K]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : O → Matrix ι ι (of K)}
  {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
  {Θ' : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ B') →+ (Over.mk (complexBase σ) ⟶ A')}
  {T T' : (ι → K) →ₗ[K] (ι → K)}

/-- **The archimedean comparison of one marked direction at an embedding, from the complex
fibres.** The period data are read on uniformisations of the complex fibres; the transports are
induced by morphisms `fD`, `fD'` of the fibres; every pair of lifts of `fD`, `fD'` is adjoint for
the Hodge pairing. -/
theorem norm_mul_norm_mul_norm_eq_of_fibre_adjoint
    (hΘ : IsTangentTransport zA zB Θ T) (hΘ' : IsTangentTransport zB' zA' Θ' T')
    (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA') {σ : K →+* ℂ}
    {DA DB DA' DB' : Over (Spec (of ℂ))} [AddObj DA] [AddObj DB] [AddObj DA'] [AddObj DB']
    [ModuleObj O DA] [ModuleObj O DB] [ModuleObj O DA'] [ModuleObj O DB']
    {rA : (Over.map (complexBase σ)).obj DA ⟶ A} (hrA : IsGroupBaseChange (complexBase σ) rA)
    {rB : (Over.map (complexBase σ)).obj DB ⟶ B} (hrB : IsGroupBaseChange (complexBase σ) rB)
    {rA' : (Over.map (complexBase σ)).obj DA' ⟶ A'}
    (hrA' : IsGroupBaseChange (complexBase σ) rA')
    {rB' : (Over.map (complexBase σ)).obj DB' ⟶ B'}
    (hrB' : IsGroupBaseChange (complexBase σ) rB')
    (vA : Uniformisation DA (ι → ℂ)) (vB : Uniformisation DB (ι → ℂ))
    (wA' : Uniformisation DA' (ι → ℂ)) (wB' : Uniformisation DB' (ι → ℂ))
    {ΛA ΛB ΛA' ΛB' : Submodule ℤ (ι → ℂ)} {tA tB tA' tB' : ι → ℂ} {κA κB κA' κB' : ℝ}
    (hA : IsPeriodDatumOn A zA σ ((fibrePointEquiv hrA).toAddMonoidHom.comp vA.expMap) ΛA
      (Matrix.diagonal tA) κA)
    (hB : IsPeriodDatumOn B zB σ ((fibrePointEquiv hrB).toAddMonoidHom.comp vB.expMap) ΛB
      (Matrix.diagonal tB) κB)
    (hA' : IsPeriodDatumOn A' zA' σ ((fibrePointEquiv hrA').toAddMonoidHom.comp wA'.expMap) ΛA'
      (Matrix.diagonal tA') κA')
    (hB' : IsPeriodDatumOn B' zB' σ ((fibrePointEquiv hrB').toAddMonoidHom.comp wB'.expMap) ΛB'
      (Matrix.diagonal tB') κB')
    (htB : ∀ i, tB i ≠ 0) (htA' : ∀ i, tA' i ≠ 0)
    (fD : DA ⟶ DB) [IsAdditive fD] (fD' : DB' ⟶ DA') [IsAdditive fD']
    (hfib : ∀ x : ComplexPoint DA, Θ σ (fibrePointEquiv hrA x) = fibrePointEquiv hrB (x ≫ fD))
    (hfib' : ∀ x : ComplexPoint DB',
      Θ' σ (fibrePointEquiv hrB' x) = fibrePointEquiv hrA' (x ≫ fD'))
    (hadj : ∀ S S' : (ι → ℂ) →L[ℂ] (ι → ℂ), (∀ a, vB.expMap (S a) = vA.expMap a ≫ fD) →
      (∀ w, wA'.expMap (S' w) = wB'.expMap w ≫ fD') →
      ∀ w z, ERH.Colmez.hodgePeriodPairing ι (S' w) z = ERH.Colmez.hodgePeriodPairing ι w (S z))
    {c c' : ι → K}
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' T' = Matrix.diagonal c') (i : ι) :
    ‖tB i‖ * ‖tB' i‖ * ‖σ (c i)‖ = ‖tA i‖ * ‖tA' i‖ * ‖σ (c' i)‖ := by
  obtain ⟨S, hS⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_lift fD vA vB
  obtain ⟨S', hS'⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_lift fD' wB' wA'
  refine norm_mul_norm_mul_norm_eq_of_dual_transports hΘ hΘ' hzB hzA' hA hB hA' hB' htB htA' S S'
    (fun v ↦ ?_) (fun v ↦ ?_) (hadj S S' hS hS') hc hc' i
  · change fibrePointEquiv hrB (vB.expMap (S v)) = Θ σ (fibrePointEquiv hrA (vA.expMap v))
    rw [hfib, hS]
  · change fibrePointEquiv hrA' (wA'.expMap (S' v)) = Θ' σ (fibrePointEquiv hrB' (wB'.expMap v))
    rw [hfib', hS']

end New.Arakelov
