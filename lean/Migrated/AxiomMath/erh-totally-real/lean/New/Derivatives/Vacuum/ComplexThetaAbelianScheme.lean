import Lib.Shimura.ThetaModuli.UniversalFamily
import New.Derivatives.Vacuum.ComplexPeakCharts

/-!
# The abelian scheme of a theta torus, over any base and over the complex numbers

`New.Variety.exists_thetaFamily_of_points` builds a theta family from dense complex points of a
base embedded in `Spec (𝓞 E)`. Two of the fields of a theta family (the signature of the Lie
algebra and the separation of base points by level coordinates) need that arithmetic base. The
abelian scheme itself, its projective embedding and the uniformisation of its fibres do not: this
file states that part of the construction for any reduced, locally noetherian base, by the same
proof, and applies it to the base `Spec ℂ` and one theta torus.

## Main statements

* `New.Variety.exists_isAbelianScheme_of_points`: the abelian scheme with its action of `𝓞 E`, its
  projective embedding and the uniformisation of each fibre by the theta torus at that point.
* `New.ThetaTori.ThetaTorus.exists_abelianVariety`: for one theta torus, with no hypothesis, an
  abelian scheme over `ℂ` with a projective embedding and a uniformisation whose lattice is the
  period lattice of the torus.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  ThetaObject Obj LineBundle PointFn AddObj Variety ThetaNull Scheme ThetaTori ThetaTorus PeriodMap
  Category Over Spec IsLocalRing ProjSpace

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

/-- **The abelian scheme from dense complex points.** Let `S` be reduced and locally noetherian,
with linear systems `c ω` whose coordinates at the complex points `η i` are the theta functions of
the theta tori `x i`, under the hypotheses of `New.Variety.exists_thetaFamily_of_points` that do
not mention `Spec (𝓞 E)`; no embedding of `S` is asked. Then there is an
abelian scheme `A` over `S` with an action of `𝓞 E` and a projective embedding `N` satisfying the
class laws, of relative dimension `abelianDim E D.Index`, whose fibre at each `η i` is uniformised
by `V` with the period lattice of `x i` as lattice, the theta functions of `x i` as theta
coordinates, and an exponential map that commutes with the action of `𝓞 E`. -/
theorem Variety.exists_isAbelianScheme_of_points (j : ι → κ)
    (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {π : S ⟶ Spec R}
    {g : κ → GL D.Index (𝔸f E)} {ℓ : κ → Matrix D.Index D.Index ℂ}
    {c : D.levelTorsion → LineBundle S D.dualTorsion} {x : ∀ k : κ, ThetaTorus D (g k) (ℓ k) V}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ (i : κ) (ω : D.levelTorsion),
      (c ω).IsHomogeneousCoords (η i) fun k : D.dualTorsion ↦
        (x i).thetaCoord k ((x i).torsionLift ω))
    (hT : IsUnit (Nat.card D.dualTorsion : R))
    (h_closed : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) ↦
      ∃ Z : Set (D.dualTorsion → k), IsCutOutAt D.paddedNorm D.exponentBound
        (thetaRanks D.dualTorsion D.paddedNorm) c t Z)
    (h_index : ∀ (t : S) (s : D.dualTorsion), ∃ a : D.dualTorsion,
      IsNonvanishingIndex c t a ∧ IsNonvanishingIndex c t (-a) ∧ IsNonvanishingIndex c t (s - a)) :
    ∃ (A : Over S) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (N : LineBundle A.left D.dualTorsion),
      N.IsProjEmbedding A.hom ∧ D.HasClassLaws N.picClass ∧
      SmoothOfRelativeDimension (abelianDim E D.Index) A.hom ∧
      ∀ i : κ, ∃ u : Uniformisation ((Over.pullback (η i)).obj A) V,
        u.lattice = (x i).periodLattice ∧
        HasThetaCoords u.lattice (atGeneric u.expMap)
          (N.pull ((mapPullbackAdj (η i)).counit.app A).left)
          (x i).automorphyForm (x i).multiplier (flip (x i).thetaCoord) ∧
        ∀ (d : 𝓞 E) (z : V), u.expMap ((x i).intAction d z) = d • u.expMap z := by
  -- The proof is that of `exists_thetaFamily_of_points`, without its last two fields.
  obtain ⟨A, N, e, h_closure⟩ : ∃ (A : Over S) (N : LineBundle A.left D.dualTorsion)
      (e : ∀ i, V → (Over.mk (η i) ⟶ A)), IsFlatClosure (fun i z k ↦ (x i).thetaCoord k z) N e :=
    exists_isFlatClosure j hη hc (Nat.le_of_lt D.three_le_paddedNorm) D.isCutDegree
      (fun i ↦ (x i).thetaCoord_vector_ne_zero)
      (fun i ↦ (x i).isCutOutAt_range_thetaCoord (hx i)) h_closed
  obtain ⟨hN, h_flat, he_coords, he_fibre, h_reduced, he_sep⟩ := h_closure
  replace he_fibre (i : κ) :
      IsSeparatingFamily fun z : V ↦ (lift (e i z) (𝟙 (Over.mk (η i)))).left := he_fibre i
  have h_proper : IsProper A.hom := hN.isProper
  have hη_sep : IsSeparatingFamily fun i : κ ↦ (toUnit (Over.mk (η i))).left :=
    ⟨(inferInstance : IsReduced S), hη.of_comp⟩
  have he_pairs :
      IsSeparatingFamily fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left :=
    he_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s ↦ e s.1) hη he_sep.1
      fun s ↦ (he_fibre s.1).right
  -- The linear systems `c l` are the coordinates of sections `σ l` of `A`.
  have h_section (l : D.levelTorsion) : ∃ σ : 𝟙_ (Over S) ⟶ A,
      (∀ i : κ, toUnit (Over.mk (η i)) ≫ σ = e i ((x i).torsionLift l)) ∧ N.pull σ.left = c l :=
    hη_sep.exists_map_of_coords (hc l) hN (fun i ↦ hx i l) fun i ↦ he_coords i _
  choose σ hσ hσ_pull using h_section
  -- The group law and the action of `𝓞 E`; from here on the `e i` are homomorphisms.
  have h_zero (i : κ) : toUnit (Over.mk (η i)) ≫ σ 0 = e i 0 := by simp [hσ]
  obtain ⟨⟨add, h_add⟩, h_act⟩ :=
    exists_add_and_intAction hc hx h_index π hT hN he_coords he_pairs h_zero
  choose f hf using h_act
  obtain ⟨_, _, e, rfl, he_smul⟩ :=
    exists_isAbelianScheme j hη he_fibre he_sep h_reduced hf add (σ 0) h_add h_zero
  beta_reduce at he_coords he_fibre he_sep he_pairs hσ he_smul
  have h_class : D.HasClassLaws N.picClass :=
    hasClassLaws_picClass hc hx h_index π hT hN he_coords he_pairs he_smul
  have he_lattice (i : κ) (l : V) (hl : l ∈ (x i).periodLattice) : e i l = 0 :=
    (x i).map_eq_zero_of_mem_periodLattice hN (he_coords i) hl
  -- `e i` uniformises the fibre over `η i`, and this forces the dimension.
  have h_unif (i : κ) := exists_uniformisation_pullback_of_isSeparatingFamily (x i) hN h_class.1
    (he_coords i)
    (he_fibre i) (he_lattice i)
  have h_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom := by
    refine smoothOfRelativeDimension_of_fibres he_sep.2 fun s d h_smooth ↦ ?_
    obtain ⟨-, -, -, -, hd⟩ := h_unif s.1 d h_smooth
    exact hd
  refine ⟨A, inferInstance, inferInstance, N, hN, h_class, h_dim, fun i ↦ ?_⟩
  -- The fibre over `η i` is the base change of `A` along `η i`, so it has the same dimension.
  obtain ⟨u, hu_theta, hu_e, hu_L, -⟩ :=
    h_unif i _ ((smoothOfRelativeDimension_isStableUnderBaseChange _).1
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (η i)).isPullback h_dim)
  refine ⟨u, hu_L, hu_theta, fun d z ↦ ?_⟩
  have h_smul := (fibrePointMap (E := E) A (η i)).map_smul d (e i z)
  rw [he_smul] at h_smul
  simpa [hu_e] using h_smul

/-- **The abelian variety of a theta torus.** For a theta torus `x` there is an abelian scheme `A`
over `ℂ` with an action of `𝓞 E` and a projective embedding `N` satisfying the class laws, of
dimension `abelianDim E D.Index`, with a uniformisation by `V` whose lattice is the period lattice
of `x`, whose theta coordinates are the theta functions of `x`, and whose exponential map commutes
with the action of `𝓞 E`. The uniformised object is the base change of `A` along the identity of
`Spec ℂ`. -/
theorem ThetaTori.ThetaTorus.exists_isAbelianScheme_uniformisation {E : Type} [Field E] [CMBase E]
    {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    ∃ (A : Over (Spec (CommRingCat.of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (N : LineBundle A.left D.dualTorsion),
      N.IsProjEmbedding A.hom ∧ D.HasClassLaws N.picClass ∧
      SmoothOfRelativeDimension (abelianDim E D.Index) A.hom ∧
      ∃ u : Uniformisation ((Over.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj A) V,
        u.lattice = x.periodLattice ∧
        HasThetaCoords u.lattice (atGeneric u.expMap)
          (N.pull ((mapPullbackAdj (𝟙 (Spec (CommRingCat.of ℂ)))).counit.app A).left)
          x.automorphyForm x.multiplier (flip x.thetaCoord) ∧
        ∀ (d : 𝓞 E) (z : V), u.expMap (x.intAction d z) = d • u.expMap z := by
  have h_one : Subsingleton (Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  -- For each level point, a complex point of projective space with the theta coordinates of its
  -- lift; the bundles `c ω` are the pull-backs of the hyperplane bundle.
  have h_point (ω : D.levelTorsion) : ∃ s : Spec (CommRingCat.of ℂ) ⟶
      ProjSpace D.dualTorsion ⨯ Spec (CommRingCat.of ℂ),
      ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords s
        fun k : D.dualTorsion ↦ x.thetaCoord k (x.torsionLift ω) := by
    obtain ⟨k, hk⟩ : ∃ k : D.dualTorsion, x.thetaCoord k (x.torsionLift ω) ≠ 0 :=
      Function.ne_iff.mp (x.thetaCoord_vector_ne_zero _)
    obtain ⟨s, -, hs⟩ := ProjSpace.exists_isHomogeneousCoords (𝟙 (Spec (CommRingCat.of ℂ)))
      (v := fun k : D.dualTorsion ↦ x.thetaCoord k (x.torsionLift ω)) hk.isUnit
    exact ⟨s, hs⟩
  choose s hs using h_point
  let c (ω : D.levelTorsion) : LineBundle (Spec (CommRingCat.of ℂ)) D.dualTorsion :=
    ((hyperplaneBundle D.dualTorsion).pull prod.fst).pull (s ω)
  have hc (ω : D.levelTorsion) : (c ω).IsLinearSystem :=
    (isLinearSystem_hyperplaneBundle.pull _).pull _
  have hx (ω : D.levelTorsion) : (c ω).IsHomogeneousCoords (𝟙 (Spec (CommRingCat.of ℂ)))
      fun k : D.dualTorsion ↦ x.thetaCoord k (x.torsionLift ω) := by
    rw [IsHomogeneousCoords.pull_iff, Category.id_comp]
    exact hs ω
  have hT : IsUnit (Nat.card D.dualTorsion : (CommRingCat.of ℂ)) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  -- the peak pattern at the complex point gives the three nonvanishing indices
  have h_peak (p : Spec (CommRingCat.of ℂ)) (t : D.dualTorsion) : ∃ a : D.dualTorsion,
      IsNonvanishingIndex c p a ∧ IsNonvanishingIndex c p (-a) ∧
        IsNonvanishingIndex c p (t - a) := by
    obtain ⟨o, ho⟩ := hasPeakCharts_of_isHomogeneousCoords x hx t
    have h_index (a : D.dualTorsion) (ha : a ∈ [o, -o, t - o]) : IsNonvanishingIndex c p a :=
      fun l k hk ↦ by
        rw [Subsingleton.elim p ((𝟙 (Spec (CommRingCat.of ℂ)) :
          Spec (CommRingCat.of ℂ) ⟶ _) (closedPoint ℂ))]
        exact landsIn_iff_mem.mp (ho l k (by rwa [hk]))
    exact ⟨o, h_index o (by simp), h_index (-o) (by simp), h_index (t - o) (by simp)⟩
  obtain ⟨A, hA, hO, N, hN, h_class, h_dim, h_unif⟩ :=
    Variety.exists_isAbelianScheme_of_points (ι := Unit) (κ := Unit)
      (η := fun _ ↦ 𝟙 (Spec (CommRingCat.of ℂ))) id
      (fun p ↦ by rw [Subsingleton.elim p ((𝟙 (Spec (CommRingCat.of ℂ)) :
        Spec (CommRingCat.of ℂ) ⟶ _) (closedPoint ℂ))]; exact subset_closure ⟨(), rfl⟩)
      (π := 𝟙 (Spec (CommRingCat.of ℂ))) (x := fun _ ↦ x) hc (fun _ ↦ hx) hT
      (fun p ↦ ⟨ℂ, inferInstance, inferInstance, 𝟙 _, specializes_of_eq (Subsingleton.elim _ _),
        _, x.isCutOutAt_range_thetaCoord hx⟩) h_peak
  exact ⟨A, hA, hO, N, hN, h_class, h_dim, h_unif ()⟩

/-- **The abelian variety of a theta torus, with its uniformisation.** For a theta torus `x` there
is an abelian scheme `A` over `ℂ` with an action of `𝓞 E`, a projective embedding `N` whose class
satisfies the parallelogram law, relative dimension `abelianDim E D.Index`, and a uniformisation `u` of `A` itself by `V`: its lattice is the
period lattice of `x`, the theta functions of `x` are theta coordinates for `N` along `u.expMap`,
and `u.expMap` commutes with the action of `𝓞 E`. -/
theorem ThetaTori.ThetaTorus.exists_abelianVariety {E : Type} [Field E] [CMBase E]
    {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V) :
    ∃ (A : Over (Spec (CommRingCat.of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (N : LineBundle A.left D.dualTorsion) (u : Uniformisation A V),
      N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (abelianDim E D.Index) A.hom ∧
      u.lattice = x.periodLattice ∧
      HasThetaCoords u.lattice (atGeneric u.expMap) N x.automorphyForm x.multiplier
        (flip x.thetaCoord) ∧
      ∀ (d : 𝓞 E) (z : V), u.expMap (x.intAction d z) = d • u.expMap z := by
  obtain ⟨A, hA, hO, N, hN, h_class, h_dim, u, hu_L, hu_theta, hu_smul⟩ :=
    x.exists_isAbelianScheme_uniformisation
  -- the abelian variety is the base change of `A` along the identity of `Spec ℂ`
  have h_fibre := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (𝟙 (Spec (CommRingCat.of ℂ)))
  have h_par : Pic.ParallelogramLaw (A := (Over.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj A)
      (N.pull ((mapPullbackAdj (𝟙 (Spec (CommRingCat.of ℂ)))).counit.app A).left).picClass := by
    intro T y z
    have h := h_class.1 (h_fibre.pointEquiv y) (h_fibre.pointEquiv z)
    rw [h_fibre.atPoint_picClass_pull (y + z), h_fibre.atPoint_picClass_pull (y - z),
      h_fibre.atPoint_picClass_pull 0, h_fibre.atPoint_picClass_pull y,
      h_fibre.atPoint_picClass_pull z, map_add, map_sub, map_zero]
    exact h
  exact ⟨(Over.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj A, inferInstance, inferInstance,
    N.pull ((mapPullbackAdj (𝟙 (Spec (CommRingCat.of ℂ)))).counit.app A).left, u,
    hN.of_isPullback h_fibre.isPullback,
    h_par,
    (smoothOfRelativeDimension_isStableUnderBaseChange _).1 h_fibre.isPullback h_dim, hu_L,
    hu_theta, hu_smul⟩

end New
