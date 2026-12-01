import New.Derivatives.Vacuum.CommutatorKernelConjugate
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-!
# A uniformisation of the target of an isogeny, from the kernel on the uniformising space

Let `lamD : D ⟶ D'` be an additive morphism of commutative group objects over `ℂ`, let `v`, `v'` be
uniformisations of `D`, `D'` by complex spaces `W`, `W'` of the same dimension, and let `M` be the
subgroup of `W` of the vectors whose point of `D` is killed by `lamD`. If `M` is killed into the
period lattice of `v` by a nonzero integer `n`, then the lift of `lamD` to the uniformising spaces
is a complex linear isomorphism `T : W ≃ W'` that carries `M` onto the period lattice of `v'`
(`exists_linearEquiv_of_kernel`). Consequently `D'` has a uniformisation by `W` with period lattice
`M`, whose uniformising map is that of `v` followed by `lamD` (`exists_uniformisation_of_kernel`).
In the application `M` is the dual lattice of a Riemann form
(`kernel_eq_dualLattice_conj`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A discrete subgroup of a finite-dimensional complex space contains no real line: a vector all
of whose real multiples lie in the subgroup is zero. -/
theorem eq_zero_of_forall_real_smul_mem {W : Type} [FinComplexSpace W] (L : Submodule ℤ W)
    [DiscreteTopology L] {b : W} (hb : ∀ t : ℝ, (t : ℂ) • b ∈ L) : b = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set L))
  by_contra hb0
  have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let t : ℝ := ε / (2 * ‖b‖)
  have ht : 0 < t := by positivity
  have hsmall : dist (⟨(t : ℂ) • b, hb t⟩ : L) 0 < ε := by
    rw [Subtype.dist_eq]
    change dist ((t : ℂ) • b) 0 < ε
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h_eq : t * ‖b‖ = ε / 2 := by
      simp only [t]
      field_simp
    rw [h_eq]
    exact half_lt_self hε
  have hzero : (t : ℂ) • b = 0 := congrArg Subtype.val (hball _ hsmall)
  rcases smul_eq_zero.mp hzero with h | h
  · exact ht.ne' (Complex.ofReal_eq_zero.mp h)
  · exact hb0 h

variable {D D' : Over (Spec (CommRingCat.of ℂ))} [AddObj D] [AddObj D'] {W W' : Type}
  [FinComplexSpace W] [FinComplexSpace W']

/-- **The lift of an isogeny to the uniformising spaces is an isomorphism onto the period
lattice.** If the vectors of `W` whose point is killed by `lamD` form a subgroup `M` that a nonzero
integer sends into the period lattice of `v`, and `W`, `W'` have the same dimension, then there is
a complex linear isomorphism `T : W ≃ W'` lifting `lamD` and carrying `M` onto the period lattice
of `v'`. -/
theorem exists_linearEquiv_of_kernel (lamD : D ⟶ D') [IsAdditive lamD] (v : Uniformisation D W)
    (v' : Uniformisation D' W') (M : Submodule ℤ W)
    (hker : ∀ a : W, v.expMap a ≫ lamD = 0 ↔ a ∈ M)
    {n : ℕ} (hn0 : n ≠ 0) (hn : ∀ a ∈ M, n • a ∈ v.lattice)
    (hdim : Module.finrank ℂ W = Module.finrank ℂ W') :
    ∃ T : W ≃L[ℂ] W', (∀ a, v'.expMap (T a) = v.expMap a ≫ lamD) ∧
      ∀ a, T a ∈ v'.lattice ↔ a ∈ M := by
  -- The uniformising map of `v` followed by `lamD`, as an additive map.
  let c : (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D) →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D') :=
    { toFun := fun y ↦ y ≫ lamD
      map_zero' := AddMonObj.zero_comp _
      map_add' := fun _ _ ↦ AddMonObj.add_comp _ _ _ }
  let γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D') := c.comp v.expMap
  have hγ_apply (a : W) : γ a = v.expMap a ≫ lamD := rfl
  -- It is holomorphic at `0`, so it factors through `v'` by a linear map `F`.
  have hγ : HolomorphicAt (atGeneric γ) 0 := by
    have h_fun : atGeneric γ = fun a ↦ atGeneric v.expMap a ≫ lamD.left := rfl
    rw [h_fun]
    exact (v.holomorphicAt 0).comp_hom lamD.left
  obtain ⟨F, hF⟩ := v'.universal γ hγ
  have hmem (a : W) : F a ∈ v'.lattice ↔ a ∈ M := by
    rw [v'.eq_zero_iff, hF, hγ_apply, hker]
  -- `F` is injective: its kernel is a complex line in `M`, and `n • M` is discrete.
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun a ha ↦ ?_
    have hline (t : ℝ) : (t : ℂ) • ((n : ℂ) • a) ∈ v.lattice := by
      have h1 : (t : ℂ) • a ∈ M := by
        rw [← hmem, map_smul, ha, smul_zero]
        exact zero_mem _
      have h2 := hn _ h1
      rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_comm] at h2
    have h0 := eq_zero_of_forall_real_smul_mem v.lattice hline
    exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn0)
  -- An injective linear map between spaces of the same dimension is an isomorphism.
  let T : W ≃L[ℂ] W' :=
    (LinearEquiv.ofInjectiveOfFinrankEq (F : W →ₗ[ℂ] W') hinj hdim).toContinuousLinearEquiv
  have hT (a : W) : T a = F a := rfl
  exact ⟨T, fun a ↦ by rw [hT, hF, hγ_apply], fun a ↦ by rw [hT, hmem]⟩

/-- **A uniformisation of the target of an isogeny with the kernel as period lattice.** Under the
hypotheses of `exists_linearEquiv_of_kernel`, `D'` has a uniformisation by `W` whose period lattice
is `M` and whose uniformising map is that of `v` followed by `lamD`. -/
theorem exists_uniformisation_of_kernel (lamD : D ⟶ D') [IsAdditive lamD] (v : Uniformisation D W)
    (v' : Uniformisation D' W') (M : Submodule ℤ W)
    (hker : ∀ a : W, v.expMap a ≫ lamD = 0 ↔ a ∈ M)
    {n : ℕ} (hn0 : n ≠ 0) (hn : ∀ a ∈ M, n • a ∈ v.lattice)
    (hdim : Module.finrank ℂ W = Module.finrank ℂ W') :
    ∃ w : Uniformisation D' W, w.lattice = M ∧ ∀ a, w.expMap a = v.expMap a ≫ lamD := by
  obtain ⟨T, hexp, hlat⟩ := exists_linearEquiv_of_kernel lamD v v' M hker hn0 hn hdim
  refine ⟨v'.ofLinearEquiv T, Submodule.ext fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [Uniformisation.mem_lattice_ofLinearEquiv, hlat]
  · exact hexp a

end ERH.VacuumDescent.CubicalFibreModel
