import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Geometry.GeometricPoints
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Lifting smooth points over an absolutely integrally closed local ring -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open CategoryTheory.Limits
universe u

namespace New.Variety

open Polynomial in
theorem exists_etaleLift_to_aic {B A : Type*} {R K : Type u} [CommRing B] [CommRing A]
    [CommRing R] [Field K] [Algebra B A] [Algebra B R] [Algebra B K] [Algebra.Etale B A]
    [IsLocalRing R] [IsAbsIntegrallyClosed R] (π : R →ₐ[B] K) (hπ : Function.Surjective π) (φ : A →ₐ[B] K) :
    ∃ ψ : A →ₐ[B] R, π.comp ψ = φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨r, hr, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) (RingHom.ker φ)
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  let φ' : Localization.Away r →ₐ[B] K :=
    IsLocalization.Away.liftAlgHom r (f := φ) (Ne.isUnit hr)
  have hφ' : φ'.comp (IsScalarTower.toAlgHom B A _) = φ := by
    ext a; simp [φ']
  have hx : P.HasMap (φ' P.x) := P.hasMap.map φ'
  have hc : π.toRingHom.comp (algebraMap B R) = algebraMap B K := π.comp_algebraMap
  obtain ⟨a, ha, ha'⟩ := IsAbsIntegrallyClosed.exists_root_map_eq (f := π.toRingHom)
    (P.monic_f.map (algebraMap B R)) (x := φ' P.x) (by rw [Polynomial.eval₂_map, hc]; exact hx.1)
  replace ha' : π a = φ' P.x := ha'
  have hloc : IsLocalHom (π : R →+* K) := .of_surjective _ hπ
  have hA : P.HasMap a := by
    refine ⟨by rwa [Polynomial.aeval_def, ← Polynomial.eval_map], ?_⟩
    refine IsUnit.of_map (π : R →+* K) _ ?_
    rw [RingHom.coe_coe, ← Polynomial.aeval_algHom_apply, ha']
    exact hx.2
  refine ⟨((P.lift a hA).comp P.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom B A _), ?_⟩
  rw [← hφ', ← AlgHom.comp_assoc]
  congr 1
  exact P.hom_ext (by simp [ha'])

theorem exists_specMap_fromSpec_eq {X : Scheme.{u}} {R : CommRingCat.{u}} (g : Spec R ⟶ X)
    {V : X.Opens} (hV : IsAffineOpen V) (hg : Set.range g ⊆ V) :
    ∃ φ : Γ(X, V) ⟶ R, Spec.map φ ≫ hV.fromSpec = g := by
  have hg' : Set.range g ⊆ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec g hg')
  exact ⟨φ, by rw [hφ, IsOpenImmersion.lift_fac]⟩

/-- Smooth affine points lift through the residue map of an absolutely integrally closed
local ring. Lift the polynomial coordinates first, then the étale coordinate. -/
theorem exists_smoothLift_to_aic {B A : Type*} {R K : Type u} [CommRing B] [CommRing A]
    [CommRing R] [IsLocalRing R] [IsAbsIntegrallyClosed R] [Field K]
    [Algebra B A] [Algebra B R] [Algebra B K] [Algebra.Smooth B A]
    (π : R →ₐ[B] K) (hπ : Function.Surjective π) (φ : A →ₐ[B] K) :
    ∃ ψ : A →ₐ[B] R, π.comp ψ = φ := by
  classical
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨f, hf, n, alg, tower, std⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := B) (p := RingHom.ker φ)
  let Z := MvPolynomial (Fin n) B
  let A' := Localization.Away f
  let v : A' →ₐ[B] K := IsLocalization.Away.liftAlgHom f (f := φ) (Ne.isUnit hf)
  let vk : Z →ₐ[B] K := v.comp (IsScalarTower.toAlgHom B Z A')
  let vr : Z →ₐ[B] R := MvPolynomial.aeval (fun i ↦ (hπ (vk (MvPolynomial.X i))).choose)
  have compat : π.comp vr = vk := by
    ext i
    exact (by simpa [vr] using (hπ (vk (MvPolynomial.X i))).choose_spec)
  let : Algebra Z R := vr.toRingHom.toAlgebra
  let : Algebra Z K := vk.toRingHom.toAlgebra
  let ρ : R →ₐ[Z] K := ⟨π, fun z ↦ AlgHom.congr_fun compat z⟩
  let y : A' →ₐ[Z] K := ⟨v, fun z ↦ rfl⟩
  obtain ⟨g, hg⟩ := exists_etaleLift_to_aic ρ hπ y
  let : IsScalarTower B Z R := IsScalarTower.of_algebraMap_eq' vr.comp_algebraMap.symm
  let j := IsScalarTower.toAlgHom B A A'
  refine ⟨(g.restrictScalars B).comp j, ?_⟩
  ext x
  exact (AlgHom.congr_fun hg (j x)).trans (show v (algebraMap A A' x) = φ x by simp [v])

/-- Every residue point of a smooth scheme over an absolutely integrally closed
local ring lifts to a section with that prescribed reduction. -/
theorem exists_smoothPoint_lift {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {R K : Type u} [CommRing R] [IsLocalRing R] [IsAbsIntegrallyClosed R] [Field K]
    (π : R →+* K) (hπ : Function.Surjective π) (g : Spec (.of K) ⟶ X) (h : Spec (.of R) ⟶ S)
    (w : g ≫ f = Spec.map (CommRingCat.ofHom π) ≫ h) :
    ∃ l : Spec (.of R) ⟶ X, Spec.map (CommRingCat.ofHom π) ≫ l = g ∧ l ≫ f = h := by
  have : IsLocalHom π := .of_surjective _ hπ
  have hcl : Spec.map (CommRingCat.ofHom π) (IsLocalRing.closedPoint K) =
      IsLocalRing.closedPoint R := IsLocalRing.comap_closedPoint π
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f (g (IsLocalRing.closedPoint K)))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).isOpen
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  have hgV : g ⁻¹ᵁ V = ⊤ := (IsLocalRing.closed_point_mem_iff (R := K)).mp hxV
  have hhU : h ⁻¹ᵁ U = ⊤ := (IsLocalRing.closed_point_mem_iff (R := R)).mp (by
    have : h (Spec.map (CommRingCat.ofHom π) (IsLocalRing.closedPoint K)) ∈ U := by
      have e : f (g (IsLocalRing.closedPoint K)) =
          h (Spec.map (CommRingCat.ofHom π) (IsLocalRing.closedPoint K)) :=
        congr($w (IsLocalRing.closedPoint K))
      exact e ▸ hxU
    rw [hcl] at this
    exact this)
  obtain ⟨φ, rfl⟩ := exists_specMap_fromSpec_eq g hV (by
    rintro _ ⟨x, rfl⟩; exact (hgV.ge (Set.mem_univ x) :))
  obtain ⟨α, rfl⟩ := exists_specMap_fromSpec_eq h hU (by
    rintro _ ⟨x, rfl⟩; exact (hhU.ge (Set.mem_univ x) :))
  rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV hVU, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at w
  have hs := f.smooth_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  let : Algebra Γ(S, U) R := α.hom.toAlgebra
  let : Algebra Γ(S, U) K := (π.comp α.hom).toAlgebra
  obtain ⟨ψ, hψ⟩ := exists_smoothLift_to_aic (B := Γ(S, U)) (A := Γ(X, V))
    ⟨π, fun _ ↦ rfl⟩ hπ ⟨φ.hom, fun r ↦ congr($w r)⟩
  have e₁ : f.appLE U V hVU ≫ CommRingCat.ofHom ψ.toRingHom = α :=
    CommRingCat.hom_ext ψ.comp_algebraMap
  have e₂ : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom π = φ :=
    CommRingCat.hom_ext congr(($hψ).toRingHom)
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc, e₂]
  · rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV hVU, ← Spec.map_comp_assoc, e₁]

end New.Variety
