import New.Derivatives.Vacuum.HodgeDualEveryEmbedding
import New.Derivatives.Vacuum.GenericHomFibre

/-!
# The archimedean comparison at every embedding, for homomorphisms of generic fibres

Let `A`, `B`, `A'`, `B'` be group objects over `𝓞 K`, `q` a homomorphism from the generic fibre
`X` of `A` to `B` and `q'` a homomorphism from the generic fibre `Y'` of `B'` to `A'` (for CM
abelian varieties: multiplication by `γ` between two members and between the dual members), with
tangent maps `diag c`, `diag c'` in charts. Suppose that at one embedding `σ₀` the complex fibres
are dual pairs of complex tori, the fibres `f`, `f'` of `q`, `q'` have lifts adjoint for the
Hodge pairing, and `f` is an isogeny. Let `σ = s ∘ σ₀` be another embedding, at which the fibres
carry the conjugate dual pairs `(vA, wA')`, `(vB, wB')` (`IsConjDualPair`) with diagonal period
matrices `diag tA`, … for the charts. Then

`‖tB i‖ ‖tB' i‖ ‖σ (c i)‖ = ‖tA i‖ ‖tA' i‖ ‖σ (c' i)‖`

(`norm_mul_norm_mul_norm_eq_at_embedding`): the hypothesis `harch` of
`hodgeMarkedHeight_eq_of_cm_lifts`, at every embedding, from data at one embedding.

The diagonal period data on conjugate dual pairs are produced by
`exists_diagonal_dual_periodData`. Here `ρX : DA.left ⟶ X.left` denotes the projection of a
complex fibre of `A` to the generic fibre.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

/-- A morphism of the fibres along `d` is the conjugate of a morphism of the fibres along `c`
when both have the same composite to the target, through the comparison maps `jA`, `jB`. -/
theorem conj_square_of_common_target {S T U : Scheme.{0}} {b : S ⟶ T} {c : T ⟶ U} {d : S ⟶ U}
    {O : Type} [Ring O] {Y : Over U} {A B : Over T} [AddObj B] [ModuleObj O B] [AddObj Y]
    [ModuleObj O Y] {DA DB : Over S} {pB : (Over.map c).obj B ⟶ Y}
    (hB : IsGroupBaseChange (R := O) c pB) {qB : (Over.map d).obj DB ⟶ Y}
    {jA : (Over.map b).obj DA ⟶ A} {jB : (Over.map b).obj DB ⟶ B}
    (hjB : jB.left ≫ pB.left = qB.left) {α₀ : A.left ⟶ Y.left} {f : A ⟶ B} {fD : DA ⟶ DB}
    (hf : f.left ≫ pB.left = α₀) (hfD : fD.left ≫ qB.left = jA.left ≫ α₀) :
    fD.left ≫ jB.left = jA.left ≫ f.left := by
  refine hB.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hjB, hfD, Category.assoc, hf]
  · have h1 : jB.left ≫ B.hom = DB.hom ≫ b := Over.w jB
    have h2 : jA.left ≫ A.hom = DA.hom ≫ b := Over.w jA
    have h3 : fD.left ≫ DB.hom = DA.hom := Over.w fD
    have h4 : f.left ≫ B.hom = A.hom := Over.w f
    rw [Category.assoc, h1, ← Category.assoc, h3, Category.assoc, h4, h2]

variable {K : Type} [Field K] [NumberField K]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
  {pA : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
  {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'} {q' : (Over.map (genericBase K)).obj Y' ⟶ A'}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : ℤ → Matrix ι ι (of K)} {σ₀ σ : K →+* ℂ}
  {A₀ B₀ A₀' B₀' DA DB DA' DB' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
  [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [AddObj DA] [AddObj DB] [AddObj DA'] [AddObj DB']
  [ModuleObj ℤ A₀] [ModuleObj ℤ B₀] [ModuleObj ℤ A₀'] [ModuleObj ℤ B₀'] [ModuleObj ℤ DA]
  [ModuleObj ℤ DB] [ModuleObj ℤ DA'] [ModuleObj ℤ DB']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
  {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}

/-- **The archimedean comparison of one marked direction at an embedding, from one embedding.** -/
theorem norm_mul_norm_mul_norm_eq_at_embedding
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA) (hq : IsAdditivePush q)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB') (hq' : IsAdditivePush q')
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x)
    -- the fibres at `σ₀`, with their projections to the generic fibres
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B}
    (hrB₀ : IsGroupBaseChange (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (ρX₀ : A₀.left ⟶ X.left) (hX₀ : ρX₀ ≫ X.hom = A₀.hom ≫ Spec.map (ofHom σ₀))
    (hXA₀ : ρX₀ ≫ pA.left = rA₀.left)
    (ρY₀ : B₀'.left ⟶ Y'.left) (hY₀ : ρY₀ ≫ Y'.hom = B₀'.hom ≫ Spec.map (ofHom σ₀))
    (hYB₀ : ρY₀ ≫ pB'.left = rB₀'.left)
    -- the fibres at `σ`
    {rA : (Over.map (complexBase σ)).obj DA ⟶ A} (hrA : IsGroupBaseChange (complexBase σ) rA)
    {rB : (Over.map (complexBase σ)).obj DB ⟶ B} (hrB : IsGroupBaseChange (complexBase σ) rB)
    {rA' : (Over.map (complexBase σ)).obj DA' ⟶ A'}
    (hrA' : IsGroupBaseChange (complexBase σ) rA')
    {rB' : (Over.map (complexBase σ)).obj DB' ⟶ B'}
    (hrB' : IsGroupBaseChange (complexBase σ) rB')
    (ρX : DA.left ⟶ X.left) (hX : ρX ≫ X.hom = DA.hom ≫ Spec.map (ofHom σ))
    (hXA : ρX ≫ pA.left = rA.left)
    (ρY : DB'.left ⟶ Y'.left) (hY : ρY ≫ Y'.hom = DB'.hom ≫ Spec.map (ofHom σ))
    (hYB : ρY ≫ pB'.left = rB'.left)
    -- the dual pairs at `σ₀` and the conjugate dual pairs at `σ`
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    {vA : Uniformisation DA (ι → ℂ)} {vB : Uniformisation DB (ι → ℂ)}
    {wA' : Uniformisation DA' (ι → ℂ)} {wB' : Uniformisation DB' (ι → ℂ)}
    (PA : IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K))
      s NA rA₀ rA₀' rA rA' uA uA' vA wA')
    (PB : IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K))
      s NB rB₀ rB₀' rB rB' uB uB' vB wB')
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    -- the fibres of the two homomorphisms at `σ₀`: adjoint lifts, and an isogeny
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = ρX₀ ≫ q.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = ρY₀ ≫ q'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    -- the fibres of the two homomorphisms at `σ`
    (fD : DA ⟶ DB) [IsAdditive fD] (hfD : fD.left ≫ rB.left = ρX ≫ q.left)
    (fD' : DB' ⟶ DA') [IsAdditive fD'] (hfD' : fD'.left ≫ rA'.left = ρY ≫ q'.left)
    -- diagonal period data at `σ` on the conjugate dual pairs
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
    -- the tangent maps are diagonal in the charts
    {c c' : ι → K}
    (hc : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpA hq zB hzA hzB (genDualBase_eq K)) =
      Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (GenHom.genTangentMapₗ hpB' hq' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c') (i : ι) :
    ‖tB i‖ * ‖tB' i‖ * ‖σ (c i)‖ = ‖tA i‖ * ‖tA' i‖ * ‖σ (c' i)‖ := by
  obtain ⟨jA, jA', hjA, hjA', cA, cA', ⟨DA_data⟩⟩ := PA
  obtain ⟨jB, jB', hjB, -, cB, cB', ⟨DB_data⟩⟩ := PB
  have e : specMap s.toRingHom ≫ Spec.map (ofHom σ₀) = Spec.map (ofHom σ) :=
    New.ModelDescent.spMap_comp_eq (RingHom.ext fun x ↦ hs x)
  -- the comparison maps commute with the projections to the generic fibres
  have hρX : jA.left ≫ ρX₀ = ρX := by
    refine hpA.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hXA₀, hXA]
      exact cA
    · have h2 : jA.left ≫ A₀.hom = DA.hom ≫ specMap s.toRingHom := Over.w jA
      rw [Category.assoc, hX₀, ← Category.assoc, h2, Category.assoc, e, hX]
  have hρY : jB'.left ≫ ρY₀ = ρY := by
    refine hpB'.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hYB₀, hYB]
      exact cB'
    · have h2 : jB'.left ≫ B₀'.hom = DB'.hom ≫ specMap s.toRingHom := Over.w jB'
      rw [Category.assoc, hY₀, ← Category.assoc, h2, Category.assoc, e, hY]
  -- hence the fibres at `σ` are the conjugates of the fibres at `σ₀`
  have sq : fD.left ≫ jB.left = jA.left ≫ f.left :=
    conj_square_of_common_target hrB₀ cB hf (by rw [hfD, ← hρX, Category.assoc])
  have sq' : fD'.left ≫ jA'.left = jB'.left ≫ f'.left :=
    conj_square_of_common_target hrA₀' cA' hf' (by rw [hfD', ← hρY, Category.assoc])
  refine norm_mul_norm_mul_norm_eq_of_fibre_adjoint
    (GenHom.isTangentTransport hpA hq hdivA hsmB hzA hzB)
    (GenHom.isTangentTransport hpB' hq' hdivB' hsmA' hzB' hzA') hzB hzA' hrA hrB hrA' hrB'
    vA vB wA' wB' hA hB hA' hB' htB htA' fD fD'
    (fun x ↦ GenHom.complexPush_fibrePoint hpA hq σ hrA hrB ρX hX hXA fD hfD x)
    (fun x ↦ GenHom.complexPush_fibrePoint hpB' hq' σ hrB' hrA' ρY hY hYB fD' hfD' x)
    (fun S S' hS hS' w z ↦ ?_) hc hc' i
  exact hodgePeriodPairing_conj_lift_adjoint (MA' := MA') s hjA hjB hjA' DA_data DB_data embA parA
    embA' parA' parB f f' T T' hT hT' hadj g hm hfg fD sq fD' sq' S S' hS hS' w z

end New.Arakelov
