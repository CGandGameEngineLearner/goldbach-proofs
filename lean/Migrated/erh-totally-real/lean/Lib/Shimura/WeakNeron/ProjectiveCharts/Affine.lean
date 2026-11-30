import Lib.General.Geometry.ProjectiveSpace

/-! # Flat integral charts of a projective variety over a DVR fraction field

The coordinate ratios on a standard projective chart generate an integral
model of that chart. Maximizing a homogeneous coordinate in the valuation
of an extension DVR produces an integral lift of each generic point.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory New.PointFn
open scoped TensorProduct
namespace New.WeakNeron

theorem away_of_irreducible (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) : IsLocalization.Away π K := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers π) (S := K)
    (nonZeroDivisors V) (powers_le_nonZeroDivisors_of_noZeroDivisors hπ.ne_zero) ?_).mpr
    inferInstance
  intro a ha
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero ha) hπ
  exact ⟨π ^ n, ⟨n, rfl⟩, hn.dvd⟩

section Alg
variable (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {D : Type} [CommRing D] [Algebra K D] [Algebra R D] [IsScalarTower R K D]

include K in
private theorem flat_sub (B : Subalgebra R D) : Module.Flat R B := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
  rintro x ⟨c, hc⟩
  have hu : IsUnit (algebraMap R D c) := by
    rw [IsScalarTower.algebraMap_apply R K D]
    exact (IsLocalization.map_units K c).map _
  have : algebraMap R D c * (x : D) = 0 := by
    rw [← Algebra.smul_def]
    exact congrArg Subtype.val hc
  exact Subtype.ext (hu.mul_right_eq_zero.1 this)

private def gen (B : Subalgebra R D) : TensorProduct R K B →ₐ[K] D :=
  Algebra.TensorProduct.lift (Algebra.ofId K D) B.val (fun _ _ => Commute.all _ _)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem gen_injective (B : Subalgebra R D) : Function.Injective (gen R K B) := by
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in rw [injective_iff_map_eq_zero]
  intro x hx
  let _ : Algebra B (TensorProduct R K B) := Algebra.TensorProduct.rightAlgebra
  have hl : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) (TensorProduct R K B) :=
    IsLocalization.tensorRight K (nonZeroDivisors R)
  obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) x
  have e' := congrArg (gen R K B) e
  rw [map_mul, hx, zero_mul] at e'
  have hb : b = 0 := by
    apply Subtype.ext
    have : gen R K B (algebraMap B _ b) = (b : D) := by
      show gen R K B (1 ⊗ₜ b) = _
      simp [gen]
    rw [← this, ← e']; rfl
  rw [hb, map_zero] at e
  exact (IsLocalization.map_units (TensorProduct R K B) c).mul_left_eq_zero.1 e

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem gen_surjective {I : Type} (r : I → D)
    (h : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap K D) r)) :
    Function.Surjective (gen R K (Algebra.adjoin R (Set.range r))) := by
  intro d
  obtain ⟨p, rfl⟩ := h d
  refine ⟨MvPolynomial.aeval (fun i => (1 : K) ⊗ₜ (⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
    Algebra.adjoin R (Set.range r))) p, ?_⟩
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [gen, MvPolynomial.aeval_def]

theorem smooth_away {π : R} (hπ : Irreducible π) (B : Type) [CommRing B] [Algebra R B]
    [Algebra.Smooth K (TensorProduct R K B)] : Algebra.Smooth R (Localization.Away (algebraMap R B π)) := by
  have := away_of_irreducible R K hπ
  have h₁ : Algebra.Smooth R K := Algebra.Smooth.of_isLocalization_Away π
  have h₂ : Algebra.Smooth R (TensorProduct R K B) := Algebra.Smooth.comp R K _
  let _ : Algebra B (TensorProduct R K B) := Algebra.TensorProduct.rightAlgebra
  have hl : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers π)) (TensorProduct R K B) :=
    IsLocalization.tensorRight K (Submonoid.powers π)
  rw [Algebra.algebraMapSubmonoid_powers] at hl
  have : IsScalarTower R B (TensorProduct R K B) := Algebra.TensorProduct.right_isScalarTower
  exact Algebra.Smooth.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (algebraMap R B π))
    (TensorProduct R K B) (Localization.Away (algebraMap R B π))).restrictScalars R)
end Alg

/-- A projective point over a valued field has a chart on which every
normalized coordinate belongs to the valuation ring. -/
theorem exists_integral_coordinate_chart {X : Scheme.{0}} {ι V L : Type} [Finite ι]
    [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L] [IsFractionRing V L]
    {H : LineBundle X ι} (hH : H.IsLinearSystem) (a : Spec (.of L) ⟶ X) :
    ∃ i, LandsIn a (H.opens i) ∧
      ∀ j, H.transition i j (.of L) a ∈ (algebraMap V L).range := by
  obtain ⟨i₀,h₀⟩ := H.exists_landsIn a
  have : Nonempty ι := ⟨i₀⟩
  let c := fun j ↦ H.transition i₀ j (.of L) a
  have coords : H.IsHomogeneousCoords a c := hH.isHomogeneousCoords_transition h₀
  obtain ⟨i,hi⟩ := Finite.exists_max fun j ↦ ValuationRing.valuation V L (c j)
  have hn : c i ≠ 0 := by
    intro h
    have hc₀ : c i₀ = 1 := H.transition_self _ _ _ h₀
    simpa [h, hc₀] using hi i₀
  refine ⟨i,(coords.landsIn_iff_isUnit i).mpr hn.isUnit,fun j ↦ ?_⟩
  rw [coords.transition_eq_mul_inverse hn.isUnit j, Ring.inverse_eq_inv', ← div_eq_mul_inv]
  apply (ValuationRing.mem_integer_iff V L _).mp
  rw [Valuation.mem_integer_iff, map_div₀]
  exact div_le_one_of_le₀ (hi j) zero_le

/-- The flat integral charts supplied by a finite projective embedding
cover every valued point over an extension of the base DVR. -/
theorem exists_affine (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    {ι : Type} [Finite ι] {H : LineBundle X ι} (hf : H.IsProjEmbedding f) :
    ∃ (B : ι → Type) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, Algebra R (B i))
      (u : ∀ i, Spec (.of (K ⊗[R] B i)) ⟶ X),
      (∀ i, Algebra.FiniteType R (B i) ∧ Module.Flat R (B i) ∧ IsOpenImmersion (u i) ∧
        u i ≫ f = specMap (algebraMap K _)) ∧
      ∀ (V L : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        [Field L] [Algebra V L] [IsFractionRing V L] (a : Spec (.of L) ⟶ X),
        a ≫ f ≫ specMap (algebraMap R K) = specMap ((algebraMap V L).comp (algebraMap R V)) →
        ∃ (i : ι) (b : B i →ₐ[R] V) (ψ : K ⊗[R] B i →+* L), specMap ψ ≫ u i = a ∧
          ∀ x, ψ (1 ⊗ₜ[R] x) = algebraMap V L (b x) := by
  classical
  choose hU φ surj base ev using hf.exists_affine_chart
  let r (i j : ι) := φ i (MvPolynomial.X j)
  let alg (i : ι) := (φ i).comp MvPolynomial.C
  let _ (i : ι) : Algebra K Γ(X, H.opens i) := (alg i).toAlgebra
  let _ (i : ι) : Algebra R Γ(X, H.opens i) := ((alg i).comp (algebraMap R K)).toAlgebra
  have (i : ι) : IsScalarTower R K Γ(X, H.opens i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B (i : ι) := Algebra.adjoin R (Set.range (r i))
  have hgen (i : ι) : MvPolynomial.eval₂Hom (algebraMap K Γ(X, H.opens i)) (r i) = φ i := by
    ext j <;> simp [r, RingHom.algebraMap_toAlgebra, alg]
  let e (i : ι) := AlgEquiv.ofBijective (gen R K (B i))
    ⟨gen_injective R K _,gen_surjective R K (r i) ((hgen i).symm ▸ surj i)⟩
  refine ⟨fun i ↦ B i,inferInstance,inferInstance,
    fun i ↦ specMap (e i).symm.toAlgHom.toRingHom ≫ (hU i).fromSpec,fun i ↦ ⟨?_,flat_sub R K _,?_,?_⟩,?_⟩
  · exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  · have : IsIso (specMap (e i).symm.toAlgHom.toRingHom) :=
      inferInstanceAs (IsIso (Spec.map (e i).symm.toRingEquiv.toCommRingCatIso.hom))
    infer_instance
  · rw [Category.assoc, ← base i, ← Spec.map_comp]
    exact congrArg specMap (e i).symm.toAlgHom.comp_algebraMap
  · intro V L _ _ _ _ _ _ _ a ha
    obtain ⟨i,h,hi⟩ := exists_integral_coordinate_chart (V := V) hf.isLinearSystem a
    let eval := (evalSection a h).hom
    have fact : specMap eval ≫ (hU i).fromSpec = a := map_evalSection_fromSpec (hU i) h
    have h₂ : eval.comp (algebraMap R Γ(X, H.opens i)) = (algebraMap V L).comp (algebraMap R V) := by
      apply_fun specMap using fun _ _ e ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective e)
      rw [← ha, ← fact, Category.assoc, ← Category.assoc (hU i).fromSpec f, ← base i]
      simp only [specMap, ← Spec.map_comp]
      rfl
    let _ : Algebra R L := ((algebraMap V L).comp (algebraMap R V)).toAlgebra
    have : IsScalarTower R V L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let E : Γ(X, H.opens i) →ₐ[R] L := ⟨eval, fun c ↦ RingHom.congr_fun h₂ c⟩
    have hle : B i ≤ (IsScalarTower.toAlgHom R V L).range.comap E := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,rfl⟩
      have eq : eval (r i j) = H.transition i j (.of L) a := by
        change evalSection a h (φ i (MvPolynomial.X j)) = _
        rw [← ofSection_eq h, ev i h, MvPolynomial.eval₂Hom_X']
      change eval (r i j) ∈ (algebraMap V L).range
      rw [eq]
      exact hi j
    let κ := AlgEquiv.ofInjective (IsScalarTower.toAlgHom R V L) (IsFractionRing.injective V L)
    refine ⟨i, κ.symm.toAlgHom.comp ((E.comp (B i).val).codRestrict _ fun x ↦ hle x.2),
      eval.comp (e i).toAlgHom.toRingHom, ?_, fun x ↦ ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      refine Eq.trans ?_ fact
      congr 2
      ext y
      simp
    · have h₃ : ∀ y, algebraMap V L (κ.symm y) = y := fun y ↦
        congrArg Subtype.val (κ.apply_symm_apply y)
      refine Eq.trans ?_ (h₃ _).symm
      exact congrArg eval (show gen R K (B i) (1 ⊗ₜ[R] x) = x.val by simp [gen])

end New.WeakNeron
