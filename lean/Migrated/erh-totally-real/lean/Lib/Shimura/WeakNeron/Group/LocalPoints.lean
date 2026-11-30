import Lib.Shimura.WeakNeron.ProjectiveCharts.Affine
import Lib.General.Geometry.EtaleCharts
import Mathlib.RingTheory.Henselian

/-! # Lifting points of a smooth scheme over a Henselian local ring -/

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace New.WeakNeron.LocalPoints
universe u

section Lift

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

theorem isUnit_of_isUnit_map_of_ker_le_jacobson (π : B →+* C) (hπ : Function.Surjective π)
    (hj : RingHom.ker π ≤ Ideal.jacobson ⊥) {b : B} (hb : IsUnit (π b)) : IsUnit b := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  obtain ⟨a, rfl⟩ := hπ c
  have h : b * a - 1 ∈ RingHom.ker π := by simp [RingHom.mem_ker, hc]
  rw [Ideal.jacobson_bot] at hj
  have := Ring.mem_jacobson_iff.mp (hj h) (1 : B)
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

theorem isUnit_of_isUnit_map_of_henselian (I : Ideal B) [HenselianRing B I] (π : B →+* C)
    (hπ : Function.Surjective π) (hI : ∀ b, b ∈ I ↔ π b = 0) {b : B} (hb : IsUnit (π b)) :
    IsUnit b :=
  isUnit_of_isUnit_map_of_ker_le_jacobson π hπ
    (fun x hx => by
      simpa only [Ideal.jacobson_bot] using
        (HenselianRing.jac (I := I) ((hI x).mpr hx))) hb

theorem isLocalRing_of_surjective_of_henselian [IsLocalRing B] (I : Ideal B) [HenselianRing B I]
    (π : B →+* C) (hπ : Function.Surjective π) (hI : ∀ b, b ∈ I ↔ π b = 0) : IsLocalRing C := by
  have : Nontrivial C := by
    by_contra hC
    rw [not_nontrivial_iff_subsingleton] at hC
    exact not_isUnit_zero (isUnit_of_isUnit_map_of_henselian I π hπ hI (b := 0)
      (isUnit_of_subsingleton _))
  exact IsLocalRing.of_surjective' π hπ

theorem exists_algHom_lift_of_isStandardEtale [Algebra.IsStandardEtale R A] (I : Ideal B)
    [HenselianRing B I] (π : B →ₐ[R] C) (hπ : Function.Surjective π) (hI : ∀ b, b ∈ I ↔ π b = 0)
    (φ : A →ₐ[R] C) : ∃ ψ : A →ₐ[R] B, π.comp ψ = φ := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R A) := inferInstance
  have h₀ : P.P.HasMap (φ P.x) := P.hasMap.map φ
  obtain ⟨t₀, ht₀⟩ := hπ (φ P.x)
  have hu : ∀ b, IsUnit (π b) → IsUnit b := fun b hb =>
    isUnit_of_isUnit_map_of_henselian I (π : B →+* C) hπ hI hb
  obtain ⟨t, ht, htt⟩ := HenselianRing.is_henselian (I := I)
    (P.f.map (algebraMap R B)) (P.monic_f.map _) t₀
    (by rw [hI, eval_map_algebraMap, ← aeval_algHom_apply, ht₀]; exact h₀.1)
    (by
      refine IsUnit.map _ (hu _ ?_)
      rw [derivative_map, eval_map_algebraMap, ← aeval_algHom_apply, ht₀]
      exact h₀.isUnit_derivative_f)
  have hπt : π t = φ P.x := by
    rw [hI, map_sub, sub_eq_zero] at htt
    rw [htt, ht₀]
  have h₁ : P.P.HasMap t :=
    ⟨by rwa [IsRoot.def, eval_map_algebraMap] at ht,
      hu _ (by rw [← aeval_algHom_apply, hπt]; exact h₀.2)⟩
  exact ⟨(P.P.lift t h₁).comp P.equivRing.toAlgHom, P.hom_ext (by simp [hπt])⟩

theorem exists_algHom_lift_of_smooth [Algebra.Smooth R A] [IsLocalRing B] (I : Ideal B)
    [HenselianRing B I] (π : B →ₐ[R] C) (hπ : Function.Surjective π) (hI : ∀ b, b ∈ I ↔ π b = 0)
    (φ : A →ₐ[R] C) : ∃ ψ : A →ₐ[R] B, π.comp ψ = φ := by
  have : IsLocalRing C := isLocalRing_of_surjective_of_henselian I (π : B →+* C) hπ hI
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R)
    (p := (maximalIdeal C).comap φ)
  have hφf : IsUnit (φ f) := by simpa using hf
  let φ' : Localization.Away f →ₐ[R] C := IsLocalization.Away.liftAlgHom f hφf
  choose b hb using fun i : Fin n => hπ (φ' (algebraMap _ _ (MvPolynomial.X (R := R) i)))
  let χ : MvPolynomial (Fin n) R →ₐ[R] C := φ'.comp (IsScalarTower.toAlgHom R _ _)
  have hχ : π.comp (MvPolynomial.aeval b) = χ := by ext i; simp [χ, hb]
  let := (MvPolynomial.aeval (R := R) b).toAlgebra
  let := χ.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) B :=
    .of_algebraMap_eq fun r => ((MvPolynomial.aeval (R := R) b).commutes r).symm
  let π' : B →ₐ[MvPolynomial (Fin n) R] C := ⟨π, fun r => congr($hχ r)⟩
  let φ'' : Localization.Away f →ₐ[MvPolynomial (Fin n) R] C := ⟨φ', fun r => rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_isStandardEtale I π' hπ hI φ''
  refine ⟨(ψ.restrictScalars R).comp (IsScalarTower.toAlgHom R A _), AlgHom.ext fun a => ?_⟩
  exact congr($hψ (algebraMap A _ a)).trans (show φ' (algebraMap A _ a) = φ a by simp [φ'])

end Lift

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem range_subset_opens_of_isLocalRing {B : CommRingCat.{u}} [IsLocalRing B] (s : Spec B ⟶ S)
    {U : S.Opens} (h : s (closedPoint B) ∈ U) : Set.range s ⊆ U := by
  rintro _ ⟨y, rfl⟩
  exact ((specializes_closedPoint y).map s.base.hom.continuous).mem_open U.isOpen h


theorem exists_isAffineOpen_pair (x : X) {O : X.Opens} (hx : x ∈ O) :
    ∃ (U : S.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ V ≤ f ⁻¹ᵁ U ∧ V ≤ O ∧
      x ∈ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((O ⊓ f ⁻¹ᵁ U : X.Opens) : Set X) from ⟨hx, hxU⟩) (O ⊓ f ⁻¹ᵁ U).isOpen
  exact ⟨U, V, hU, hV, fun y hy => (hVle hy).2, fun y hy => (hVle hy).1, hxV⟩


theorem exists_lift_of_smooth_of_isAffineOpen [Smooth f] {U : S.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {B C : CommRingCat.{u}}
    (π : B ⟶ C) (s : Spec B ⟶ S) (x₀ : Spec C ⟶ X) (h : x₀ ≫ f = Spec.map π ≫ s)
    (hs : Set.range s ⊆ U) (hx : Set.range x₀ ⊆ V)
    (H : ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
      [Algebra R B] [Algebra R C] (π' : B →ₐ[R] C), (∀ b, π' b = π b) →
      ∀ φ : A →ₐ[R] C, ∃ ψ : A →ₐ[R] B, π'.comp ψ = φ) :
    ∃ x : Spec B ⟶ X, Spec.map π ≫ x = x₀ ∧ x ≫ f = s := by
  have hsm : (f.appLE U V hVU).hom.Smooth := HasRingHomProperty.appLE @Smooth f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  have hxV : Set.range x₀.base ⊆ Set.range hV.fromSpec.base := by rw [hV.range_fromSpec]; exact hx
  have hsU : Set.range s.base ⊆ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hs
  set a : Γ(X, V) ⟶ C := Spec.preimage (IsOpenImmersion.lift hV.fromSpec x₀ hxV) with ha_def
  set b : Γ(S, U) ⟶ B := Spec.preimage (IsOpenImmersion.lift hU.fromSpec s hsU) with hb_def
  have ha : Spec.map a ≫ hV.fromSpec = x₀ := by
    rw [ha_def, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hb : Spec.map b ≫ hU.fromSpec = s := by
    rw [hb_def, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hab : f.appLE U V hVU ≫ a = b ≫ π := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU, hb, reassoc_of% ha, h]
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  let : Algebra Γ(S, U) B := b.hom.toAlgebra
  let : Algebra Γ(S, U) C := (b ≫ π).hom.toAlgebra
  have : Algebra.Smooth Γ(S, U) Γ(X, V) := hsm
  let π' : B →ₐ[Γ(S, U)] C := { π.hom with commutes' := fun _ => rfl }
  let φ : Γ(X, V) →ₐ[Γ(S, U)] C :=
    { a.hom with commutes' := fun r => congrArg (fun k => k.hom r) hab }
  obtain ⟨ψ, hψ⟩ := H Γ(S, U) Γ(X, V) π' (fun _ => rfl) φ
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← ha]
    congr 2
    ext y
    exact congrArg (fun k => k y) hψ
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU, ← Category.assoc,
      ← Spec.map_comp, ← hb]
    congr 2
    ext r
    exact ψ.commutes r

theorem exists_lift_of_smooth_of_henselian [Smooth f] {B C : CommRingCat.{u}} [IsLocalRing B]
    (π : B ⟶ C) (hπ : Function.Surjective π) [HenselianRing B (RingHom.ker π.hom)]
    (s : Spec B ⟶ S) (x₀ : Spec C ⟶ X) (h : x₀ ≫ f = Spec.map π ≫ s) :
    ∃ x : Spec B ⟶ X, Spec.map π ≫ x = x₀ ∧ x ≫ f = s := by
  have : IsLocalRing C :=
    isLocalRing_of_surjective_of_henselian (RingHom.ker π.hom) π.hom hπ fun _ => Iff.rfl
  have : IsLocalHom π.hom := ⟨fun b hb =>
    isUnit_of_isUnit_map_of_henselian (RingHom.ker π.hom) π.hom hπ (fun _ => Iff.rfl) hb⟩
  obtain ⟨U, V, hU, hV, hVU, -, hxV⟩ :=
    exists_isAffineOpen_pair f (x₀ (closedPoint C)) (O := ⊤) trivial
  refine exists_lift_of_smooth_of_isAffineOpen f hU hV hVU π s x₀ h
    (range_subset_opens_of_isLocalRing s ?_) (range_subset_opens_of_isLocalRing x₀ hxV) ?_
  · have e : f (x₀ (closedPoint C)) = s (Spec.map π (closedPoint C)) :=
      congr($h (closedPoint C))
    rw [← Spec_closedPoint (f := π), ← e]
    exact hVU hxV
  · intro R A _ _ _ _ _ _ π' hπ' φ
    exact exists_algHom_lift_of_smooth (RingHom.ker π.hom) π'
      (fun c => (hπ c).imp fun b hb => (hπ' b).trans hb) (fun b => by rw [hπ']; rfl) φ


/-- Every residue-field point of a smooth scheme over a Henselian local base lifts. -/
theorem reducePoint_residue_surjective [Smooth f] (B : Type u) [CommRing B] [HenselianLocalRing B]
    (s : Spec (.of B) ⟶ S) :
    Function.Surjective (fun (x : {x : Spec (.of B) ⟶ X // x ≫ f = s}) =>
      (⟨Spec.map (CommRingCat.ofHom (residue B)) ≫ x.val, by simp [x.property]⟩ :
        {y : Spec (.of (ResidueField B)) ⟶ X // y ≫ f = Spec.map (CommRingCat.ofHom (residue B)) ≫ s})) := by
  rintro ⟨y, hy⟩
  have : HenselianRing B (RingHom.ker (residue B)) := by rw [ker_residue]; infer_instance
  obtain ⟨x, hx, hxf⟩ := exists_lift_of_smooth_of_henselian f (CommRingCat.ofHom (residue B))
    residue_surjective s y hy
  exact ⟨⟨x, hxf⟩, Subtype.ext hx⟩

theorem range_fst_residue {B : Type u} [CommRing B] [IsLocalRing B] (g : X ⟶ Spec (.of B)) :
    Set.range (pullback.fst g (Spec.map (CommRingCat.ofHom (residue B)))) =
      g ⁻¹' {closedPoint B} := by
  rw [Scheme.Pullback.range_fst]
  congr 1
  have key : ∀ z : Spec (.of (ResidueField B)),
      (Spec.map (CommRingCat.ofHom (residue B))).base z = closedPoint B := by
    intro z
    apply PrimeSpectrum.ext
    show Ideal.comap (residue B) z.asIdeal = maximalIdeal B
    have := z.isPrime
    rw [Ideal.eq_bot_of_prime z.asIdeal, ← RingHom.ker_eq_comap_bot, ker_residue]
  ext y
  constructor
  · rintro ⟨z, rfl⟩; exact key z
  · rintro rfl; exact ⟨⟨⊥, Ideal.isPrime_bot⟩, key _⟩



theorem isOpenImmersion_spMap_of_isDiscreteValuationRing (T K : Type) [CommRing T] [IsDomain T]
    [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] :
    IsOpenImmersion (specMap (algebraMap T K)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  have : IsLocalization.Away π K := away_of_irreducible T K hπ
  exact IsOpenImmersion.of_isLocalization π


theorem isDominant_spMap_of_isFractionRing (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : IsDominant (specMap (algebraMap R K)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R K)).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)]
    exact bot_le)⟩

end New.WeakNeron.LocalPoints
