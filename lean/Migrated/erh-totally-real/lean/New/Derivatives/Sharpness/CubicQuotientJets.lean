import New.Derivatives.Sharpness.TameSquareJets
import New.Derivatives.Sharpness.TamePrincipalOffLevel

/-! # Cubic first jets on the marked wild quotient -/

noncomputable section
open AlgebraicGeometry CategoryTheory New.Variety
open scoped MonoidalCategory
namespace New.LevelPrimeJetImage

open IntegralSectionJets

/-- The cubic supplies every first jet centered at the image of the selected
fibre origin. Positive-order level bounds put the fibre in odd characteristic. -/
def DescendedLevelLine.HasCubicQuotientJets {R P : Type} [CommRing R] [IsLocalRing R]
    [CommGroup P] {n : ℕ} (S : DescendedLevelLine R P n) : Prop :=
  let k := IsLocalRing.ResidueField R
  letI := S.fiberAdd
  ((2 : k) ≠ 0 → ∀ {σ : Type} (i : Fin 3 → S.J)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ S.Q) [Mono y.left],
    LandsIn y.left ((S.M.pow 3).opens i) →
    specMap (augment σ k 1) ≫ y.left = ((0 : 𝟙_ _ ⟶ S.fiber) ≫ S.q).left →
    Function.Surjective (sectionOnJet (S.M.pow 3) i y)) ∧
  ∀ {σ : Type} (m : ℕ), 2 ≤ m → ∀ (i : Fin m → S.J)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 0))) ⟶ S.Q),
    LandsIn y.left ((S.M.pow m).opens i) → Function.Surjective (sectionOnJet (S.M.pow m) i y)

/-- The complete cubic first-jet image at the origin follows from ampleness
and the marked nonzero section in odd characteristic. -/
theorem cube_sectionOnJet_surjective_of_ample {σ k I : Type} [Field k] [IsAlgClosed k]
    {Q : Over (Spec (.of k))} [IsAbelianScheme Q] (L : LineBundle Q.left I)
    {g : ℕ} (dim : SmoothOfRelativeDimension g Q.hom) (two : (2 : k) ≠ 0)
    (par : L.picClass.ParallelogramLaw (A := Q)) (s : L.H0 k) (hs : s ≠ 0)
    (high : ∃ b : ℕ, ∀ m ≥ b, ∃ (J : Type) (_ : Finite J) (V : LineBundle Q.left J),
      V.picClass = m • L.picClass ∧ V.IsProjEmbedding Q.hom)
    (generated : ∃ (J : Type) (_ : Finite J) (V : LineBundle Q.left J),
      (L.pow 3).picClass = V.picClass ∧ V.IsLinearSystem)
    (i : Fin 3 → I) (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ Q) [Mono y.left]
    (hy : LandsIn y.left ((L.pow 3).opens i))
    (center : specMap (augment σ k 1) ≫ y.left = (0 : 𝟙_ _ ⟶ Q).left) :
    Function.Surjective (sectionOnJet (L.pow 3) i y) := by
  obtain ⟨J,_,V,cls,lin⟩ := generated
  have gen := exists_unit_section_of_generated_class (L.pow 3) V cls lin (0 : 𝟙_ _ ⟶ Q)
  have sep := separatesFirstLiftsAt_zero_cube_of_square L par s hs
    (genericallySeparatesTangents_square L dim two par high)
  have actual : ERH.GeometricSuppliers.SeparatesTangentAtZero Q (L.pow 3) :=
    tangentRatioTest_of_separatesFirstLiftsAt (L.pow 3) sep gen
  obtain ⟨v,hv⟩ := gen i (center ▸ hy.comp (specMap (augment σ k 1)))
  exact ERH.GeometricSuppliers.sectionOnJet_surjective_of_separatesTangentAtZero Q (L.pow 3) actual v i y hy center hv

/-- A generated class surjects onto the entire order-zero jet at every point,
also in characteristic two. -/
theorem sectionOnZeroJet_surjective_of_generated {σ k I J : Type} [Field k]
    {Q : Over (Spec (.of k))} (L : LineBundle Q.left I) (V : LineBundle Q.left J)
    (cls : L.picClass = V.picClass) (gen : V.IsLinearSystem) (i : I)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 0))) ⟶ Q)
    (inside : LandsIn y.left (L.opens i)) : Function.Surjective (sectionOnJet L i y) := by
  let aug := augment σ k 0
  have injective : Function.Injective aug := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
    intro a ha
    rw [a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha), ← MvPolynomial.constantCoeff_eq]
    exact hx
  have scalar (c : k) : aug (algebraMap k _ c) = c := MvPolynomial.constantCoeff_C _ c
  let o : 𝟙_ _ ⟶ Q := Over.homMk (specMap aug ≫ y.left) (by
    rw [Category.assoc,y.w]
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext scalar)
  obtain ⟨u,hu⟩ := exists_unit_section_of_generated_class L V cls gen o i (inside.comp _)
  have read : u.val i _ o.left = aug (sectionOnJet L i y u) :=
    u.prop.1.1 i (CommRingCat.ofHom aug) y.left inside
  have unit : aug (sectionOnJet L i y u) ≠ 0 := read ▸ hu
  intro x
  refine ⟨(aug x / aug (sectionOnJet L i y u)) • u, injective ?_⟩
  rw [map_smul,Algebra.smul_def,map_mul]
  rw [scalar]
  exact div_mul_cancel₀ _ unit

end New.LevelPrimeJetImage
