import New.Derivatives.Vacuum.ClosedSubgroupOfPoints
import New.Derivatives.Vacuum.PhysicalExponentialUniformisation
import Lib.Shimura.ArcExtension

/-!
# The uniformisation of the closed subgroup spanned by a line of points

For an abelian scheme `A` over `ℂ` with a projective embedding, an action of a commutative ring
`O` and a surjective equivariant homomorphism `E : V → A(ℂ)` with discrete kernel `Λ`, the closed
subgroup `K` of `A × A` of `New.exists_closedSubgroup_of_pair` is uniformised by `V` itself: the
exponential map is `z ↦ (E (c₀ z), E (c₁ z))` and the period lattice is the set of `z` with
`c₀ z` and `c₁ z` in `Λ`. The dimension of `K` is the dimension of `V`. The last step is the Lie
exponential of a projective abelian variety (`New.LineBundle.IsProjEmbedding.nonempty_uniformisation`)
and the comparison of a holomorphic surjection with discrete kernel with it
(`New.Uniformisation.exists_with_exponential`).

## Main statement

* `New.exists_closedSubgroup_uniformisation`.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  LineBundle PointFn AddObj Variety Scheme Category Over IsLocalRing

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {O : Type} [CommRing O] {V : Type} [FinComplexSpace V] {A : Over ℂS} [IsAbelianScheme A]
  [ModuleObj O A]

/-- **The uniformisation of the closed subgroup.** In the situation of
`New.exists_closedSubgroup_projective`, let the kernel of `E` be the discrete subgroup `Λ` of `V`
and let `c 0` act injectively on `V`. Then the closed subgroup `K` of `A ⊗ A` is an abelian scheme
of relative dimension `dim V` with a projective embedding `M`, whose class satisfies the
parallelogram law if the class of `N` does, and a uniformisation `u` by `V`:
`u.expMap z` is the point `(E (c 0 z), E (c 1 z))`, it commutes with the action of `O`, its
lattice is the set of `z` with `c 0 z` and `c 1 z` in `Λ`, and its points have the homogeneous
coordinates `θ (μ 0) (c 0 z) * θ (μ 1) (c 1 z)` for `M`. -/
theorem exists_closedSubgroup_uniformisation {ι : Type} [Finite ι] {N : LineBundle A.left ι}
    (hN : N.IsProjEmbedding A.hom) (hN_par : N.picClass.ParallelogramLaw)
    (E : V →+ ComplexPoint A) (hE : Function.Surjective E)
    (F : O →+* V →L[ℂ] V) (hF : ∀ (d : O) (z : V), E (F d z) = d • E z)
    (c : Fin 2 → O) (r : Fin 2 → Fin 2 → O) (β : Fin 2 → V →ₗ[ℂ] V)
    (hr : ∀ (i j : Fin 2) (z : V), F (r i j) z = F (c i) (β j z))
    (hrc : ∀ i : Fin 2, r i 0 * c 0 + r i 1 * c 1 = c i)
    (θ : ι → V → ℂ) (hθ : ∀ (k : ι) (z : V), AnalyticAt ℂ (θ k) z)
    (hE_coords : ∀ z : V, N.IsHomogeneousCoords (E z).left fun k : ι ↦ θ k z)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] (hΛ : ∀ z : V, E z = 0 ↔ z ∈ Λ)
    (h_inj : Function.Injective (F (c 0))) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj O K) (i : K ⟶ A ⊗ A)
      (M : LineBundle K.left (Fin 2 → ι)) (u : Uniformisation K V), IsClosedImmersion i.left ∧
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℂ V) K.hom ∧
      (∀ z : V, u.expMap z ≫ i = lift (E (F (c 0) z)) (E (F (c 1) z))) ∧
      (∀ (d : O) (z : V), u.expMap (F d z) = d • u.expMap z) ∧
      (∀ z : V, z ∈ u.lattice ↔ F (c 0) z ∈ Λ ∧ F (c 1) z ∈ Λ) ∧
      ∀ z : V, M.IsHomogeneousCoords (u.expMap z).left
        fun μ : Fin 2 → ι ↦ ∏ l : Fin 2, θ (μ l) (F (c l) z) := by
  obtain ⟨K, hK, hO, i, e, M, hi, he, he_surj, he_smul, hM, hM_par, h_coords, he_hol⟩ :=
    exists_closedSubgroup_projective hN hN_par E hE F hF c r β hr hrc θ hθ hE_coords
  have h_cancel {T : Over ℂS} {a b : T ⟶ K} (h : a ≫ i = b ≫ i) : a = b := by
    ext1
    exact (cancel_mono i.left).1 (by rw [← Over.comp_left, ← Over.comp_left, h])
  -- the kernel of `e`
  let L : Submodule ℤ V := Λ.comap ((F (c 0)).toLinearMap.restrictScalars ℤ) ⊓
    Λ.comap ((F (c 1)).toLinearMap.restrictScalars ℤ)
  have hL_mem (z : V) : z ∈ L ↔ F (c 0) z ∈ Λ ∧ F (c 1) z ∈ Λ := Iff.rfl
  have hL_discrete : DiscreteTopology L := by
    let φ : L → Λ := fun z ↦ ⟨F (c 0) z, z.2.1⟩
    have hφ : Continuous φ := by fun_prop
    exact DiscreteTopology.of_continuous_injective hφ
      fun a b h ↦ Subtype.ext (h_inj (congrArg Subtype.val h))
  have hk (z : V) : e z = 0 ↔ z ∈ L := by
    have h0 : e 0 ≫ i = lift 0 0 := by
      rw [he]
      simp
    rw [hL_mem, ← hΛ, ← hΛ]
    refine ⟨fun h ↦ ?_, fun h ↦ h_cancel ?_⟩
    · have h1 : lift (E (F (c 0) z)) (E (F (c 1) z)) = lift 0 0 := by
        rw [← he, h, ← h0, map_zero]
      exact ⟨by simpa using congr($h1 ≫ fst A A), by simpa using congr($h1 ≫ snd A A)⟩
    · rw [he, h.1, h.2, ← h0, map_zero]
  -- the dimension of `K`
  have h_dense : IsDenseFamily fun z : V ↦ (e z).left :=
    (isSeparatingFamily_atGeneric_of_surjective (O := ℂ) he_surj).2
  have h_dim : SmoothOfRelativeDimension (Module.finrank ℂ V) K.hom := by
    refine smoothOfRelativeDimension_of_fibres (η := fun _ : V ↦ 𝟙 ℂS) (y := fun z ↦ e z) h_dense
      fun _ n hn ↦ ?_
    have h_eq : K.hom = inv (pullback.fst K.hom (𝟙 ℂS)) ≫ pullback.snd K.hom (𝟙 ℂS) := by
      rw [IsIso.eq_inv_comp, pullback.condition, Category.comp_id]
    have hn' : SmoothOfRelativeDimension n K.hom :=
      (smoothOfRelativeDimension_isStableUnderBaseChange n).1
        (IsPullback.of_horiz_isIso (fst := inv (pullback.fst K.hom (𝟙 ℂS))) (g := 𝟙 ℂS)
          ⟨(Category.comp_id K.hom).symm ▸ h_eq.symm⟩) hn
    obtain ⟨u⟩ := hM.nonempty_uniformisation hn'
    obtain ⟨T, -⟩ := u.exists_linearEquiv_of_exponential e (he_hol 0) he_surj L hk
    simpa using T.toLinearEquiv.finrank_eq.symm
  obtain ⟨u₀⟩ := hM.nonempty_uniformisation h_dim
  obtain ⟨u, hu_e, hu_L⟩ := u₀.exists_with_exponential e (he_hol 0) he_surj L hk
  exact ⟨K, hK, hO, i, M, u, hi, hM, hM_par, h_dim, by simpa [hu_e] using he, by simpa [hu_e] using he_smul,
    fun z ↦ by rw [hu_L]; exact hL_mem z, by simpa [hu_e] using h_coords⟩

end New
