import New.Derivatives.Vacuum.HodgeDualConjugateAdjoint
import New.Derivatives.Vacuum.ConjugateFibre
import New.Derivatives.Vacuum.CMTypeExponential

/-!
# Duality at every embedding of the field of definition, from one embedding

Let `X`, `X'` be group objects over a ring `L` (in the application abelian varieties over a number
field), `σ₀`, `σ` two homomorphisms `L → ℂ`, and `s` an automorphism of `ℂ` with `s ∘ σ₀ = σ`. Let
`A`, `A'` be the complex fibres at `σ₀` and `DA`, `DA'` the complex fibres at `σ`. Suppose that at
`σ₀` the fibres are a dual pair of complex tori: they are uniformised by `ℂ^ι` with period lattices
dual for the Hodge pairing `(Σ Im (w_i conj z_i)) / π`, and they have projective embeddings.

* `IsConjDualPair`: a pair `(v, w')` of uniformisations of the fibres at `σ` is *the conjugate
  dual pair* when it is tied to the pair at `σ₀` by a polarisation (`ConjDualData`) through the
  identification of the fibres at `σ` with the conjugates by `s` of the fibres at `σ₀`.
* `exists_conjDualPair`: for every uniformisation `v` of `DA` there is such a `w'`, and its
  period lattice is the Hodge dual of the period lattice of `v`. Nothing is assumed at `σ`.
* `hodgePeriodPairing_embedding_lift_adjoint`: if `φ : X ⟶ Y` and `φ' : Y' ⟶ X'` have fibres at
  `σ₀` whose lifts are adjoint for the Hodge pairing, and the fibre of `φ` at `σ₀` is an isogeny,
  then the lifts of the fibres at `σ` are adjoint for the conjugate dual pairs.

So the duality between a member of a CM family and its dual member, known at the embedding where
the two are constructed, holds at every embedding of the field of definition
(`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §22).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type} [CommRing L] {σ₀ σ : L →+* ℂ}

/-- The pair `(v, w')` of uniformisations of the fibres `DA`, `DA'` at `σ` is the conjugate by
`s` of the dual pair `(u, u')` of the fibres `A`, `A'` at `σ₀`. -/
def IsConjDualPair (s : ℂ ≃+* ℂ) {X X' : Over (Spec (CommRingCat.of L))}
    {A A' DA DA' : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj A'] [AddObj DA]
    [AddObj DA'] [ModuleObj ℤ A] [ModuleObj ℤ A'] [ModuleObj ℤ DA] [ModuleObj ℤ DA']
    {J : Type} (N : LineBundle A.left J)
    (pA : (Over.map (specMap σ₀)).obj A ⟶ X) (pA' : (Over.map (specMap σ₀)).obj A' ⟶ X')
    (qA : (Over.map (specMap σ)).obj DA ⟶ X) (qA' : (Over.map (specMap σ)).obj DA' ⟶ X')
    (u : Uniformisation A (ι → ℂ)) (u' : Uniformisation A' (ι → ℂ))
    (v : Uniformisation DA (ι → ℂ)) (w' : Uniformisation DA' (ι → ℂ)) : Prop :=
  ∃ (jA : (Over.map (specMap s.toRingHom)).obj DA ⟶ A)
    (jA' : (Over.map (specMap s.toRingHom)).obj DA' ⟶ A'),
    IsGroupBaseChange (R := ℤ) (specMap s.toRingHom) jA ∧
    IsGroupBaseChange (R := ℤ) (specMap s.toRingHom) jA' ∧
    jA.left ≫ pA.left = qA.left ∧ jA'.left ≫ pA'.left = qA'.left ∧
    Nonempty (ConjDualData s N jA jA' u u' v w')

section Exists

variable {X X' : Over (Spec (CommRingCat.of L))} [AddObj X] [AddObj X'] [ModuleObj ℤ X]
  [ModuleObj ℤ X'] {A A' DA DA' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  [IsAbelianScheme A'] [AddObj DA] [IsAbelianScheme DA'] [ModuleObj ℤ A] [ModuleObj ℤ A']
  [ModuleObj ℤ DA] [ModuleObj ℤ DA'] {J J' : Type} [Finite J] [Finite J']
  {N : LineBundle A.left J} {M : LineBundle A'.left J'}

/-- **The fibres at every embedding carry the conjugate dual pair.** -/
theorem exists_conjDualPair (s : ℂ ≃+* ℂ) (hs : s.toRingHom.comp σ₀ = σ)
    {pA : (Over.map (specMap σ₀)).obj A ⟶ X} (hA : IsGroupBaseChange (R := ℤ) (specMap σ₀) pA)
    {pA' : (Over.map (specMap σ₀)).obj A' ⟶ X'}
    (hA' : IsGroupBaseChange (R := ℤ) (specMap σ₀) pA')
    {qA : (Over.map (specMap σ)).obj DA ⟶ X} (hDA : IsGroupBaseChange (R := ℤ) (specMap σ) qA)
    {qA' : (Over.map (specMap σ)).obj DA' ⟶ X'}
    (hDA' : IsGroupBaseChange (R := ℤ) (specMap σ) qA')
    (u : Uniformisation A (ι → ℂ)) (u' : Uniformisation A' (ι → ℂ))
    (hu' : u'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule u.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw)
    {d : ℕ} (hd' : SmoothOfRelativeDimension d A'.hom) (v : Uniformisation DA (ι → ℂ)) :
    ∃ w' : Uniformisation DA' (ι → ℂ),
      w'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule v.lattice ∧
      IsConjDualPair s N pA pA' qA qA' u u' v w' := by
  have e : specMap s.toRingHom ≫ specMap σ₀ = specMap σ := New.ModelDescent.spMap_comp_eq hs
  obtain ⟨jA, hjA, cA⟩ := exists_baseChange_factor (specMap s.toRingHom) (specMap σ₀) e hA hDA
  obtain ⟨jA', hjA', cA'⟩ :=
    exists_baseChange_factor (specMap s.toRingHom) (specMap σ₀) e hA' hDA'
  have embD' : (conjLine M jA').IsProjEmbedding DA'.hom := emb'.of_isPullback hjA'.isPullback
  have hsm : SmoothOfRelativeDimension d DA'.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback hjA'.isPullback hd'
  obtain ⟨x'⟩ := embD'.nonempty_uniformisation hsm
  have hdim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ (Fin d → ℂ) := by
    rw [u'.finrank_eq_relativeDimension hd', Module.finrank_fin_fun]
  obtain ⟨w', hw', P⟩ := exists_conjDual s hjA hjA' u u' hu' emb par emb' par' v x' hdim
  exact ⟨w', hw', jA, jA', hjA, hjA', cA, cA', P⟩

end Exists

section Adjoint

variable {X X' Y Y' : Over (Spec (CommRingCat.of L))} [AddObj X'] [AddObj Y] [ModuleObj ℤ X']
  [ModuleObj ℤ Y] {A B A' B' DA DB DA' DB' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  [IsAbelianScheme B] [IsAbelianScheme A'] [IsAbelianScheme B'] [AddObj DA] [AddObj DB]
  [AddObj DA'] [AddObj DB'] [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  [ModuleObj ℤ DA] [ModuleObj ℤ DB] [ModuleObj ℤ DA'] [ModuleObj ℤ DB']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A.left JA}
  {NB : LineBundle B.left JB} {MA' : LineBundle A'.left JA'}

omit [DecidableEq ι] in
/-- **Adjoint lifts at one embedding are adjoint at every embedding.** -/
theorem hodgePeriodPairing_embedding_lift_adjoint (s : ℂ ≃+* ℂ)
    {pA : (Over.map (specMap σ₀)).obj A ⟶ X} {pB : (Over.map (specMap σ₀)).obj B ⟶ Y}
    (hB : IsGroupBaseChange (R := ℤ) (specMap σ₀) pB)
    {pA' : (Over.map (specMap σ₀)).obj A' ⟶ X'}
    (hA' : IsGroupBaseChange (R := ℤ) (specMap σ₀) pA')
    {pB' : (Over.map (specMap σ₀)).obj B' ⟶ Y'}
    {qA : (Over.map (specMap σ)).obj DA ⟶ X} {qB : (Over.map (specMap σ)).obj DB ⟶ Y}
    {qA' : (Over.map (specMap σ)).obj DA' ⟶ X'} {qB' : (Over.map (specMap σ)).obj DB' ⟶ Y'}
    {uA : Uniformisation A (ι → ℂ)} {uB : Uniformisation B (ι → ℂ)}
    {uA' : Uniformisation A' (ι → ℂ)} {uB' : Uniformisation B' (ι → ℂ)}
    {vA : Uniformisation DA (ι → ℂ)} {vB : Uniformisation DB (ι → ℂ)}
    {wA' : Uniformisation DA' (ι → ℂ)} {wB' : Uniformisation DB' (ι → ℂ)}
    (PA : IsConjDualPair s NA pA pA' qA qA' uA uA' vA wA')
    (PB : IsConjDualPair s NB pB pB' qB qB' uB uB' vB wB')
    (embA : NA.IsProjEmbedding A.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (φ : X ⟶ Y) (φ' : Y' ⟶ X')
    (f : A ⟶ B) [IsAdditive f] (hf : f.left ≫ pB.left = pA.left ≫ φ.left)
    (f' : B' ⟶ A') [IsAdditive f'] (hf' : f'.left ≫ pA'.left = pB'.left ≫ φ'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B ⟶ A) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A)
    (fD : DA ⟶ DB) (hfD : fD.left ≫ qB.left = qA.left ≫ φ.left)
    (fD' : DB' ⟶ DA') (hfD' : fD'.left ≫ qA'.left = qB'.left ≫ φ'.left)
    (S S' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hS : ∀ a, vB.expMap (S a) = vA.expMap a ≫ fD)
    (hS' : ∀ w, wA'.expMap (S' w) = wB'.expMap w ≫ fD') (w z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (S' w) z = ERH.Colmez.hodgePeriodPairing ι w (S z) := by
  obtain ⟨jA, jA', hjA, hjA', cA, cA', ⟨DA_data⟩⟩ := PA
  obtain ⟨jB, jB', hjB, -, cB, cB', ⟨DB_data⟩⟩ := PB
  exact hodgePeriodPairing_conj_lift_adjoint (MA' := MA') s hjA hjB hjA' DA_data DB_data embA parA
    embA' parA' parB f f' T T' hT hT' hadj g hm hfg fD (baseChangeHom_factor hB cA cB hf hfD)
    fD' (baseChangeHom_factor hA' cB' cA' hf' hfD') S S' hS hS' w z

end Adjoint

end ERH.VacuumDescent.CubicalFibreModel
