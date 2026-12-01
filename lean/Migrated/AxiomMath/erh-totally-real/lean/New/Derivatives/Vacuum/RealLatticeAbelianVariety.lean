import New.Derivatives.Vacuum.ThetaTorusIdealQuotient
import New.Derivatives.Vacuum.WeilPeriodLattice
import Lib.Shimura.Uniformisation.BallModel
import New.Derivatives.Field.HalfIdeal
import New.Derivatives.Vacuum.PhysicalRankOnePEL

/-!
# Abelian varieties over `ℂ` with the lattices of the Weil dictionary

The complex torus `ℂ^(Φ × Unit) / realLattice E Unit` of the Weil dictionary is the complex torus
of a projective abelian variety over `ℂ` with an action of `𝓞 E`, and this file proves it for the
physical fields `E = P.E s` with no hypothesis, inside this tree.

The lattice is the image of a fractional ideal `I⁻¹` (`I = P.halfIdealDenom s`), which is not in
general the lattice of a frame of the theta engine of `Lib/Shimura`. The lattice `𝓞 E` is: in rank
one the standard frame with the reflection `1` is a signed frame for every CM type
(`New.Variety.isSignedFrame_one_of_unique`), so a rank-one PEL datum has a theta torus with period
lattice the image of `𝓞 E` (`New.Variety.exists_thetaTorus_one`). Its abelian variety is
`New.ThetaTori.ThetaTorus.exists_abelianVariety`, and the variety with lattice `I⁻¹` is the
quotient by the `I`-torsion, `New.ThetaTori.ThetaTorus.exists_idealQuotient`. The space of the
torus is identified with `ℂ^(Φ × Unit)` by `New.weilPeriodEquiv`, which is complex linear because
the reflection is `1`.

## Main statements

* `New.exists_abelianVariety_realLattice`: for a CM field with Weil data, a rank-one PEL datum and
  an ideal `I` whose inverse is the dictionary lattice, the abelian variety over `ℂ` with its
  projective embedding, its dimension, the action of `𝓞 E` and a uniformisation with lattice
  `realLattice E Unit`.
* `New.exists_abelianVariety_integers`: the abelian variety over `ℂ` whose lattice is the image of
  the integers of `E`, with theta coordinates along its uniformisation.
* `New.Parameters.exists_halfIdeal_abelianVariety_of_pel`: the same for `E = P.E s` and a rank-one
  PEL datum.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField Matrix ComplexOrder
  LineBundle Variety ThetaNull ThetaTori ThetaTorus PeriodMap

local notation "ℂS" => Spec (CommRingCat.of ℂ)

section RankOne

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] [Unique n]

/-- On a one-element index set the identity matrix is a reflection. -/
lemma Variety.isReflection_one_of_unique : IsReflection (1 : Matrix n n ℂ) := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, by simp [dotProduct], ?_⟩
  ext i j
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : j = default := Subsingleton.elim _ _
  simp [vecMulVec_apply]
  norm_num

omit [Unique n] in
/-- The standard frame with the reflection `1` is a signed frame. -/
lemma Variety.isSignedFrame_one_of_unique :
    IsSignedFrame (E := E) (1 : GL n (𝔸f E)) (1 : Matrix n n ℂ) := by
  refine ⟨1, ⟨1, by simp⟩, fun w ↦ ?_⟩
  have h : ((1 : Matrix n n E).map (Φ w) * if w = v₀ then (1 : Matrix n n ℂ) else 1) = 1 := by
    simp
  rw [h]
  exact Matrix.PosDef.one

/-- A theta torus of rank one with the standard frame and the reflection `1`. -/
lemma Variety.exists_thetaTorus_one (D : PEL E) [Unique D.Index] :
    ∃ (g : GL D.Index (𝔸f E)) (ℓ : Matrix D.Index D.Index ℂ)
      (_ : ThetaTorus D g ℓ (BallFibre E D.Index)), g = 1 ∧ ℓ = 1 := by
  let o : ModuliPoint E D.Index 0 :=
    { frame := 1, reflection := 1, markedPoint := Fin.elim0
      isSignedFrame := isSignedFrame_one_of_unique, isReflection := isReflection_one_of_unique }
  obtain ⟨f, hf⟩ := exists_isBallFamily (D := D) o
  exact ⟨f.frame, f.reflection 0, f.torus 0, congrArg ModuliPoint.frame hf.ballPoint_zero,
    congrArg ModuliPoint.reflection hf.ballPoint_zero⟩

end RankOne

section Weil

open WeilData stdLattice Space

variable {E : Type} [Field E] [CMBase E] [WeilData E]

omit [WeilData E] in
/-- The class of a rational vector for the standard frame vanishes exactly when its coordinates are
algebraic integers. -/
lemma Variety.frameTorsionClass_one_eq_zero {n : Type} [Fintype n] [DecidableEq n] (y : n → E) :
    frameTorsionClass (1 : GL n (𝔸f E)) y = 0 ↔ ∀ i : n, IsIntegral ℤ (y i) := by
  rw [frameTorsionClass_apply, torsionClass_eq_zero]
  simp [frameCoords]

/-- **Weil coordinates on a rank-one theta torus.** For a theta torus `x` of rank one with the
standard frame and the reflection `1` there is a complex linear isomorphism `T` from
`ℂ^(Φ × Unit)` onto the space of `x` that intertwines the multiplication by `Φ w d` on the
coordinate at `w` with the action of `d` in `𝓞 E`, and carries the image `realImage γ` of a
rational vector to its period point. -/
lemma exists_weilCoordinates (D : PEL E) [Unique D.Index]
    (x : ThetaTorus D (1 : GL D.Index (𝔸f E)) (1 : Matrix D.Index D.Index ℂ)
      (BallFibre E D.Index)) :
    ∃ T : (InfinitePlace E × Unit → ℂ) ≃L[ℂ] BallFibre E D.Index,
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        T (fun p ↦ Φ p.1 (d : E) * z p) = x.intAction d (T z)) ∧
      ∀ γ : Unit → E, T (realImage γ) = x.realEquiv (toRealVectors fun _ : D.Index ↦ γ ()) := by
  -- the complex linear isomorphism of the Weil coordinates with the space of the torus
  have hQ_I (w : RealVectors E D.Index) : x.realEquiv (Complex.I • w) = Complex.I • x.realEquiv w := by
    simpa using x.isPeriodMap w
  let e : D.Index ≃ Unit := Equiv.ofUnique D.Index Unit
  let R : RealVectors E Unit ≃ₗ[ℝ] RealVectors E D.Index :=
    LinearEquiv.funCongrLeft ℝ (InfinitePlace E → ℂ) e
  let Tr : (InfinitePlace E × Unit → ℂ) ≃ₗ[ℝ] BallFibre E D.Index :=
    (weilPeriodEquiv E Unit).symm.toLinearEquiv ≪≫ₗ R ≪≫ₗ x.realEquiv.toLinearEquiv
  have hTr (v : InfinitePlace E × Unit → ℂ) :
      Tr v = x.realEquiv (R ((weilPeriodEquiv E Unit).symm v)) := rfl
  have hW_I (v : InfinitePlace E × Unit → ℂ) :
      (weilPeriodEquiv E Unit).symm (Complex.I • v) =
        Complex.I • (weilPeriodEquiv E Unit).symm v := by
    rw [ContinuousLinearEquiv.symm_apply_eq, weilPeriodEquiv_smul,
      ContinuousLinearEquiv.apply_symm_apply]
  have hTr_I (v : InfinitePlace E × Unit → ℂ) : Tr (Complex.I • v) = Complex.I • Tr v := by
    rw [hTr, hTr, hW_I, ← hQ_I]
    rfl
  let T : (InfinitePlace E × Unit → ℂ) ≃L[ℂ] BallFibre E D.Index :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Tr, invFun := Tr.symm, map_add' := Tr.map_add, left_inv := Tr.left_inv
        right_inv := Tr.right_inv
        map_smul' := fun c v ↦ by
          rw [smul_eq_re_smul_add_im_smul c v, map_add, map_smul, map_smul, hTr_I,
            RingHom.id_apply, smul_eq_re_smul_add_im_smul c (Tr v)] }
  have hT (v : InfinitePlace E × Unit → ℂ) : T v = Tr v := rfl
  have hW_mul (d : 𝓞 E) (w : RealVectors E Unit) :
      weilPeriodEquiv E Unit (cmEmbedding (d : E) • w) =
        fun p ↦ Φ p.1 (d : E) * weilPeriodEquiv E Unit w p := by
    ext p
    simp only [weilPeriodEquiv_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    change realImage _ p * (Φ p.1 (d : E) * w p.2 p.1) = _
    ring
  have hT_mul (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) :
      T (fun p ↦ Φ p.1 (d : E) * z p) = x.intAction d (T z) := by
    obtain ⟨w, rfl⟩ := (weilPeriodEquiv E Unit).surjective z
    rw [← hW_mul, hT, hT, hTr, hTr, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    simp [PeriodMap.intAction]
    rfl
  refine ⟨T, hT_mul, fun γ ↦ ?_⟩
  rw [hT, hTr, ← weilPeriodEquiv_toRealVectors, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- **The abelian variety of the dictionary lattice.** Let `E` be a CM field with Weil data and a
base place, `D` a PEL datum of rank one, and `I` a nonzero ideal of `𝓞 E` such that the dictionary
lattice `idealLattice E Unit` is the set of `γ` with `c γ` integral for all `c` in `I`. Then there
is an abelian scheme `K` over `ℂ` with an action of `𝓞 E`, a projective embedding `M` whose class
satisfies the parallelogram law, relative dimension the number of infinite places of `E`, and a uniformisation `u` by `ℂ^(Φ × Unit)` whose
lattice is `realLattice E Unit` and for which `d` in `𝓞 E` acts on the coordinate at the place
`w` by `Φ w d`. -/
theorem exists_abelianVariety_realLattice (D : PEL E) [Unique D.Index] {I : Ideal (𝓞 E)}
    (hI : I ≠ ⊥)
    (hI_lat : ∀ γ : Unit → E, γ ∈ idealLattice E Unit ↔ ∀ c ∈ I, IsIntegral ℤ ((c : E) * γ ())) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 E) K)
      (M : LineBundle K.left (Fin 2 → D.dualTorsion))
      (u : Uniformisation K (InfinitePlace E × Unit → ℂ)),
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) K.hom ∧
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        u.expMap (fun p ↦ Φ p.1 (d : E) * z p) = d • u.expMap z) ∧
      u.lattice = realLattice E Unit := by
  obtain ⟨g, ℓ, x, rfl, rfl⟩ := exists_thetaTorus_one D
  obtain ⟨K, hK, hO, M, u₀, hM, hM_par, h_dim, hu₀_smul, hu₀_L⟩ := x.exists_idealQuotient hI
  obtain ⟨T, hT_mul, hT_image⟩ := exists_weilCoordinates D x
  refine ⟨K, hK, hO, M, u₀.ofLinearEquiv T, hM, hM_par, ?_, fun d z ↦ ?_, ?_⟩
  · have h_rank : Module.finrank ℂ (BallFibre E D.Index) = Fintype.card (InfinitePlace E) := by
      rw [← T.toLinearEquiv.finrank_eq]
      simp
    rwa [h_rank] at h_dim
  · exact (congrArg u₀.expMap (hT_mul d z)).trans (hu₀_smul d (T z))
  ext z
  rw [Uniformisation.mem_lattice_ofLinearEquiv, hu₀_L, mem_realLattice]
  have h_smul (c : 𝓞 E) (y : D.Index → E) (i : D.Index) : (c • y) i = (c : E) * y i := rfl
  constructor
  · rintro ⟨y, hy, hyz⟩
    have hy_const : y = fun _ : D.Index ↦ y default :=
      funext fun i ↦ congrArg y (Subsingleton.elim i default)
    refine ⟨fun _ ↦ y default, (hI_lat _).2 fun c hc ↦ ?_, T.injective ?_⟩
    · have h := (frameTorsionClass_one_eq_zero _).1 (hy c hc) default
      rwa [h_smul] at h
    · rw [hT_image, ← hy_const, hyz]
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨fun _ ↦ γ (), fun c hc ↦ ?_, (hT_image γ).symm⟩
    exact (frameTorsionClass_one_eq_zero _).2 fun i ↦ (hI_lat γ).1 hγ c hc

/-- **The abelian variety of the integers of a CM field.** Let `E` be a CM field with Weil data
and a base place and `D` a PEL datum of rank one. There is an abelian scheme `A` over `ℂ` with an
action of `𝓞 E`, a projective embedding `N` whose class satisfies the parallelogram law, relative
dimension the number of infinite places of `E`, and a uniformisation `u` by `ℂ^(Φ × Unit)` whose
lattice is the set of the images `realImage γ` of the integers `γ` of `E`, for which `d` in `𝓞 E`
acts on the coordinate at the place `w` by `Φ w d`, and along which the points have homogeneous
coordinates `θ k z` analytic in `z`. -/
theorem exists_abelianVariety_integers (D : PEL E) [Unique D.Index] :
    ∃ (A : Over ℂS) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (N : LineBundle A.left D.dualTorsion)
      (u : Uniformisation A (InfinitePlace E × Unit → ℂ))
      (θ : D.dualTorsion → (InfinitePlace E × Unit → ℂ) → ℂ),
      N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom ∧
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        u.expMap (fun p ↦ Φ p.1 (d : E) * z p) = d • u.expMap z) ∧
      (∀ z, z ∈ u.lattice ↔ ∃ γ : 𝓞 E, realImage (fun _ : Unit ↦ (γ : E)) = z) ∧
      (∀ (k : D.dualTorsion) (z : InfinitePlace E × Unit → ℂ), AnalyticAt ℂ (θ k) z) ∧
      ∀ z : InfinitePlace E × Unit → ℂ,
        N.IsHomogeneousCoords (u.expMap z).left fun k : D.dualTorsion ↦ θ k z := by
  obtain ⟨g, ℓ, x, rfl, rfl⟩ := exists_thetaTorus_one D
  obtain ⟨A, hA, hO, N, u₀, hN, hN_par, h_dim, hu₀_L, hu₀_theta, hu₀_smul⟩ := x.exists_abelianVariety
  obtain ⟨T, hT_mul, hT_image⟩ := exists_weilCoordinates D x
  refine ⟨A, hA, hO, N, u₀.ofLinearEquiv T, fun k z ↦ x.thetaCoord k (T z), hN, hN_par, ?_,
    fun d z ↦ ?_, fun z ↦ ?_, fun k z ↦ ?_, fun z ↦ hu₀_theta.hasFieldCoords (T z)⟩
  · have h_card : abelianDim E D.Index = Fintype.card (InfinitePlace E) := by
      simp [abelianDim]
    rwa [h_card] at h_dim
  · exact (congrArg u₀.expMap (hT_mul d z)).trans (hu₀_smul d (T z))
  · rw [Uniformisation.mem_lattice_ofLinearEquiv, hu₀_L]
    have h_const (y : D.Index → E) : y = fun _ : D.Index ↦ y default :=
      funext fun i ↦ congrArg y (Subsingleton.elim i default)
    constructor
    · intro h
      obtain ⟨y, hy, hyz⟩ := mem_classLattice.mp h
      have h_int := (frameTorsionClass_one_eq_zero y).1 (AddSubgroup.mem_bot.mp hy) default
      refine ⟨⟨y default, h_int⟩, T.injective ?_⟩
      rw [hT_image]
      exact (congrArg (fun y' ↦ x.realEquiv (toRealVectors y')) (h_const y)).symm.trans hyz
    · rintro ⟨γ, rfl⟩
      exact mem_classLattice.mpr ⟨fun _ ↦ (γ : E), AddSubgroup.mem_bot.mpr
        ((frameTorsionClass_one_eq_zero _).2 fun _ ↦ γ.isIntegral_coe),
        (hT_image fun _ : Unit ↦ (γ : E)).symm⟩
  · have h_theta : AnalyticAt ℂ (fun w ↦ x.thetaCoord k w) (T z) :=
      analyticAt_of_eventually_differentiableAt (.of_forall (hu₀_theta.mem_thetaSpace k).1)
    exact h_theta.comp ((T : (InfinitePlace E × Unit → ℂ) →L[ℂ] BallFibre E D.Index).analyticAt z)

end Weil

section Physical

open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The abelian variety of the half-ideal lattice of `P.E s`, from a PEL datum of rank one for the
physical CM type with the base place `v`. -/
theorem Parameters.exists_halfIdeal_abelianVariety_of_pel (P : Parameters k) (s : ℕ)
    (v : InfinitePlace (P.E s)) :
    letI : CMBase (P.E s) := basedWeilType v
    ∀ D : PEL (P.E s), D.rank = 1 →
      ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 (P.E s)) K)
        (M : LineBundle K.left (Fin 2 → D.dualTorsion))
        (u : Uniformisation K (InfinitePlace (P.E s) × Unit → ℂ)),
        M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
        SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) K.hom ∧
        (∀ (d : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
          u.expMap (fun p ↦ Φ p.1 (d : P.E s) * z p) = d • u.expMap z) ∧
        u.lattice = realLattice (P.E s) Unit := by
  let _ : CMBase (P.E s) := basedWeilType v
  intro D hD
  have : Unique D.Index := (hD ▸ (inferInstance : Unique (Fin 1)) : Unique (Fin D.rank))
  refine exists_abelianVariety_realLattice D (P.halfIdealDenom_ne_bot (s := s)) fun γ ↦ ?_
  have h_ne : ((P.halfIdealDenom s : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (P.halfIdealDenom_ne_bot (s := s))
  rw [Parameters.mem_idealLattice_iff_forall_mem_halfIdeal]
  constructor
  · intro h c hc
    have h1 := (FractionalIdeal.mem_inv_iff h_ne).1 (h ()) (c : P.E s)
      (FractionalIdeal.mem_coeIdeal_of_mem _ hc)
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp h1
    rw [mul_comm, ← ha]
    exact a.isIntegral_coe
  · intro h i
    refine (FractionalIdeal.mem_inv_iff h_ne).2 fun y hy ↦ ?_
    obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, h c hc⟩, mul_comm _ _⟩

end Physical

end New
