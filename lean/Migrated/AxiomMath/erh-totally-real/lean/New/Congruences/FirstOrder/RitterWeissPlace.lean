import New.Congruences.FirstOrder.RitterWeissInduction
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Cohomology of the induced local Tate complex

At a place with decomposition subgroup S, the kernel of the induced
differential comes from the local coefficients. Its cokernel is the integral
permutation module on the places above the base place.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra

variable {D : Type} [Group D] (S : Subgroup D) [S.FiniteIndex]

/-- Integral induction from a finite-index decomposition subgroup preserves
exactness, including at the coefficient term. -/
theorem exact_induced {A B C : Rep ℤ S} (i : A ⟶ B) (p : B ⟶ C) (h : Function.Exact i.hom p.hom) :
    Function.Exact (Rep.indMap S.subtype i).hom (Rep.indMap S.subtype p).hom := by
  let X := ShortComplex.mk i p (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext (fun x ↦ h.apply_apply_eq_zero x))
  let forgetS := forget₂ (Rep ℤ S) (ModuleCat ℤ)
  let forgetD := forget₂ (Rep ℤ D) (ModuleCat ℤ)
  have hex : X.Exact := (X.exact_map_iff_of_faithful forgetS).1
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((hex.map (Rep.indFunctor ℤ S.subtype)).map forgetD)

private abbrev permRep := Representation.ofMulAction ℤ D (D ⧸ S)
private abbrev coindTriv := Representation.coind S.subtype (Representation.trivial ℤ S ℤ)

private def placeToCoind : (permRep S).IntertwiningMap (coindTriv S) :=
  ⟨((LinearMap.pi fun t : D ↦ ((Finsupp.lapply (QuotientGroup.mk t⁻¹)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) :
      MonoidAlgebra ℤ (D ⧸ S) →ₗ[ℤ] (D → ℤ))).codRestrict _ fun z s t ↦ by
        change z.coeff (QuotientGroup.mk ((s : D) * t)⁻¹) = z.coeff (QuotientGroup.mk t⁻¹)
        rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (S.inv_mem s.property)], fun g ↦ by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      funext t
      change (Representation.ofMulAction ℤ D (D ⧸ S) g z).coeff (QuotientGroup.mk t⁻¹) =
        z.coeff (QuotientGroup.mk (t*g)⁻¹)
      rw [Representation.coeff_ofMulAction, mul_inv_rev]
      rfl⟩

private theorem placeToCoind_bijective : Function.Bijective (placeToCoind S) := by
  constructor
  · intro z y h
    apply MonoidAlgebra.coeff_injective
    ext q
    induction q using Quotient.inductionOn with
    | h t =>
      have hh := congrArg (fun x ↦ x.val t⁻¹) h
      change z.coeff (QuotientGroup.mk (t⁻¹)⁻¹) = y.coeff (QuotientGroup.mk (t⁻¹)⁻¹) at hh
      simpa using hh
  · intro f
    let k : (D ⧸ S) → ℤ := Quotient.lift (fun t : D ↦ f.val t⁻¹) <| by
      intro t u h
      let s : S := ⟨t⁻¹ * u, QuotientGroup.leftRel_apply.mp h⟩
      have he := f.property s u⁻¹
      change f.val ((t⁻¹ * u) * u⁻¹) = f.val u⁻¹ at he
      simpa using he
    let e := (MonoidAlgebra.coeffLinearEquiv (S := ℤ) (M := D ⧸ S) ℤ).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (D ⧸ S))
    refine ⟨e.symm k, ?_⟩
    apply Subtype.ext
    funext t
    change e (e.symm k) (QuotientGroup.mk t⁻¹) = _
    rw [LinearEquiv.apply_symm_apply]
    change f.val (t⁻¹)⁻¹ = f.val t
    rw [inv_inv]

/-- Inducing the trivial module gives the free permutation module on D/S.
The functions in coinduction are constant on right cosets, hence inversion
in the explicit map from the left cosets. -/
def inducedTrivialIso :
    Rep.ind S.subtype (Rep.trivial ℤ S ℤ) ≅ Rep.of (Representation.ofMulAction ℤ D (D ⧸ S)) := by
  classical
  exact (Rep.indCoindIso (Rep.trivial ℤ S ℤ)) ≪≫
    (Rep.mkIso ((placeToCoind S).ofBijective (placeToCoind_bijective S))).symm

/-- A local induced generator maps to the basis vector of the corresponding
left coset. The inverse on the group index matches the convention in IndV.mk. -/
theorem inducedTrivialIso_mk (t : D) (n : ℤ) :
    (inducedTrivialIso S).hom.hom (Representation.IndV.mk S.subtype _ t n) =
      MonoidAlgebra.single (QuotientGroup.mk t⁻¹) n := by
  classical
  apply (placeToCoind_bijective S).1
  let e := (placeToCoind S).ofBijective (placeToCoind_bijective S)
  change e.toLinearEquiv (e.toLinearEquiv.symm ((Rep.indCoindIso (Rep.trivial ℤ S ℤ)).hom.hom _)) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (Rep.indToCoind (Rep.trivial ℤ S ℤ) (Representation.IndV.mk S.subtype _ t n)).val k =
    (MonoidAlgebra.single (QuotientGroup.mk t⁻¹) n).coeff (QuotientGroup.mk k⁻¹ : D ⧸ S)
  have hiff : (QuotientGroup.rightRel S).r k t ↔
      (QuotientGroup.mk t⁻¹ : D ⧸ S) = QuotientGroup.mk k⁻¹ := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.eq, inv_inv]
  by_cases hk : (QuotientGroup.mk t⁻¹ : D ⧸ S) = QuotientGroup.mk k⁻¹ <;>
    simp [Rep.indToCoind, Representation.IndV.mk, Rep.indToCoindAux, hiff, hk]

/-- An induced local morphism as a map of integral D-modules. -/
abbrev inducedMap {A B : Rep ℤ S} (m : A ⟶ B) :
    (Rep.ind S.subtype A).ρ.asModule →ₗ[ℤ[D]] (Rep.ind S.subtype B).ρ.asModule :=
  (Rep.toModuleMonoidAlgebra.map (Rep.indMap S.subtype m)).hom

variable [Fintype S] [TopologicalSpace S] {P : Type} [AddCommGroup P]
  [TopologicalSpace P] [DiscreteTopology P] {τ : Representation ℤ S P} (p : New.Z2 τ)

theorem induced_inclusion_exact :
    Function.Exact (inducedMap S (Rep.ofHom (inclusion p))) (inducedMap S (Rep.ofHom (differential p))) :=
  exact_induced S (Rep.ofHom (inclusion p)) (Rep.ofHom (differential p)) (exact_inclusion_differential p)

theorem induced_augmentation_exact :
    Function.Exact (inducedMap S (Rep.ofHom (differential p))) (inducedMap S (Rep.ofHom (augmentation S))) :=
  exact_induced S (Rep.ofHom (differential p)) (Rep.ofHom (augmentation S)) (exact_differential_augmentation p)

omit [TopologicalSpace S] in
theorem induced_augmentation_surjective : Function.Surjective (inducedMap S (Rep.ofHom (augmentation S))) := by
  let z := Rep.ofHom (augmentation S)
  have : Epi z := (Rep.epi_iff_surjective z).2 augmentation_surjective
  exact (Rep.epi_iff_surjective ((Rep.indFunctor ℤ S.subtype).map z)).1 inferInstance

/-- The cokernel of the induced local differential is the permutation lattice
on the places D/S, over the integral global group ring. -/
def localCokernelEquiv :
    ((Rep.ind S.subtype (Rep.of (Representation.leftRegular ℤ S))).ρ.asModule ⧸
      range (inducedMap S (Rep.ofHom (differential p)))) ≃ₗ[ℤ[D]]
      (Representation.ofMulAction ℤ D (D ⧸ S)).asModule :=
  ((induced_augmentation_exact S p).linearEquivOfSurjective (induced_augmentation_surjective S)).trans
    (Rep.toModuleMonoidAlgebra.mapIso (inducedTrivialIso S)).toLinearEquiv

/-- The image of a generator of the induced regular module in the place
quotient, in the coordinates of its decomposition orbit. -/
theorem localCokernelEquiv_mk (t : D) (z : MonoidAlgebra ℤ S) :
    localCokernelEquiv S p (Submodule.Quotient.mk (Representation.IndV.mk S.subtype
      (Representation.leftRegular ℤ S) t z)) =
        MonoidAlgebra.single (QuotientGroup.mk t⁻¹) (augmentation S z) := by
  change (inducedTrivialIso S).hom.hom ((Rep.indMap S.subtype (Rep.ofHom (augmentation S))).hom
    (Representation.IndV.mk S.subtype _ t z)) = _
  have h : (Rep.indMap S.subtype (Rep.ofHom (augmentation S))).hom (Representation.IndV.mk S.subtype _ t z) =
      Representation.IndV.mk S.subtype _ t (augmentation S z) := by
    simp [Rep.indMap, Representation.IndV.mk]
  rw [h, inducedTrivialIso_mk]

/-- Augmentation on a permutation module, sending each place to one. -/
def placeDegree (D X : Type) [Group D] [MulAction D X] :
    (Representation.ofMulAction ℤ D X).IntertwiningMap (Representation.trivial ℤ D ℤ) :=
  ⟨(Finsupp.lsum ℤ (fun _ : X ↦ LinearMap.id)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap,
   fun g ↦ by
     apply LinearMap.ext
     intro z
     induction z using MonoidAlgebra.induction_linear with
     | zero => simp
     | add _ _ hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
     | single i n => simp⟩

theorem placeDegree_single (X : Type) [MulAction D X] (x : X) (n : ℤ) :
    placeDegree D X (MonoidAlgebra.single x n) = n := by simp [placeDegree]

omit [S.FiniteIndex] [Fintype S] [TopologicalSpace S] in
/-- A map supplied by induction–restriction adjunction on a simple tensor. -/
theorem inductionLift_mk {A : Rep ℤ S} {C : Rep ℤ D}
    (v : A ⟶ Rep.res S.subtype C) (t : D) (x : A) :
    (((Rep.indResAdjunction ℤ S.subtype).homEquiv A C).symm v).hom
      (Representation.IndV.mk S.subtype A.ρ t x) =
      C.ρ t⁻¹ (v.hom x) := by
  let f := ((Rep.indResAdjunction ℤ S.subtype).homEquiv A C).symm v
  have h1 : f.hom (Representation.IndV.mk S.subtype A.ρ 1 x) = v.hom x :=
    congrArg (fun g : A ⟶ Rep.res S.subtype C ↦ g.hom x)
      (((Rep.indResAdjunction ℤ S.subtype).homEquiv A C).apply_symm_apply v)
  have hact := Rep.hom_comm_apply f t⁻¹ (Representation.IndV.mk S.subtype A.ρ 1 x)
  change f.hom (Representation.ind S.subtype A.ρ t⁻¹ (Representation.IndV.mk S.subtype A.ρ 1 x)) = _ at hact
  simpa only [Representation.ind_mk, inv_inv, one_mul, h1] using hact

end New.OddPart.RitterWeiss.Tate
