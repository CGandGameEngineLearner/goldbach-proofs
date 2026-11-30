import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantSections
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Flat base change for the finite gluing diagram of a line bundle -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

namespace New.WeakNeron.TorsionPolarization.SectionCharts
open CubePerf

variable {R S : Type} [CommRing R] [CommRing S] {X X' : Scheme} {ι : Type}

/-- The coordinate ring of an open endowed with its specified scalar action. -/
@[nolint unusedArguments]
def Fn (_ : X ⟶ Spec (.of R)) (U : X.Opens) := ↑Γ(X,U)

instance (f : X ⟶ Spec (.of R)) (U : X.Opens) : CommRing (Fn f U) :=
  inferInstanceAs (CommRing Γ(X,U))
instance (f : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R (Fn f U) :=
  (cst f U).toAlgebra

variable (f : X ⟶ Spec (.of R)) (L : LineBundle X ι)

/-- The difference of the two transition-weighted restrictions on each double overlap. -/
def diff : (∀ i, Fn f (L.opens i)) →ₗ[R] (∀ p : ι × ι, Fn f (L.opens p.1 ⊓ L.opens p.2)) where
  toFun x p := rs X inf_le_left (x p.1) - (transUnit L p.1 p.2).val * rs X inf_le_right (x p.2)
  map_add' x y := by
    funext p
    change rs X _ (_ + _) - _ * rs X _ (_ + _) = _ + _
    rw [map_add, map_add, mul_add]
    dsimp
    ring
  map_smul' r x := by
    funext p
    change rs X _ (cst f _ r * _) - _ * rs X _ (cst f _ r * _) = cst f _ r * (_ - _)
    rw [map_mul, map_mul, rs_cst, rs_cst]
    ring

/-- Sections as the kernel of the gluing equations. -/
def kerEquivSec : LinearMap.ker (diff f L) ≃ Sec L where
  toFun x := ⟨x.val, fun i j ↦ sub_eq_zero.mp (congrFun x.prop (i,j))⟩
  invFun s := ⟨s.f, funext fun p ↦ sub_eq_zero.mpr (s.compat p.1 p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Pullback
variable [Algebra R S] {f} {f' : X' ⟶ Spec (.of S)} {π : X' ⟶ X}

local instance groundAlgebra (V : X'.Opens) : Algebra R (Fn f' V) :=
  ((cst f' V).comp (algebraMap R S)).toAlgebra

local instance groundTower (V : X'.Opens) : IsScalarTower R S (Fn f' V) :=
  IsScalarTower.of_algebraMap_eq' rfl


/-- The pullback of functions on an actual trivializing open. -/
def app (h : IsPullback π f' f (specMap (algebraMap R S))) (U : X.Opens) : Fn f U →ₗ[R] Fn f' (π ⁻¹ᵁ U) where
  toFun := (π.app U).hom
  map_add' _ _ := map_add _ _ _
  map_smul' r a := by
    change (π.app U).hom (cst f U r * (show Γ(X,U) from a)) = cst f' _ (algebraMap R S r) * _
    rw [map_mul, app_cst h.w]

variable (h : IsPullback π f' f (specMap (algebraMap R S)))

/-- On an affine open this map realizes extension by the base algebra. -/
theorem baseChange_app {U : X.Opens} (hU : IsAffineOpen U) : IsBaseChange S (app h U) := by
  let : Algebra (Fn f U) (Fn f' (π ⁻¹ᵁ U)) := (π.app U).hom.toAlgebra
  have : IsScalarTower R (Fn f U) (Fn f' (π ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (app_cst h.w U r).symm
  have po := (isIso_pushoutSection_iff h (US := ⊤) (UT := ⊤) (UX := U) (UY := π ⁻¹ᵁ U)
    le_top le_top (by simp)).1 (isIso_pushoutSection_of_isAffineOpen h _ _ _
      (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have po' : IsPushout ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top)
      (CommRingCat.ofHom (algebraMap R S)) (π.app U)
      ((Scheme.ΓSpecIso (.of S)).inv ≫ f'.appLE ⊤ (π ⁻¹ᵁ U) le_top) := by
    refine po.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
      (by simp) ?_ (by simp [Scheme.Hom.appLE_eq_app]) (by simp)
    rw [← Scheme.ΓSpecIso_naturality]
    congr 1
  have alg : Algebra.IsPushout R S (Fn f U) (Fn f' (π ⁻¹ᵁ U)) :=
    CommRingCat.isPushout_iff_isPushout.mp po'.flip
  exact alg.out

private theorem app_diff (x : ∀ i, Fn f (L.opens i)) (i j : ι) :
    app h (L.opens i ⊓ L.opens j) (diff f L x (i,j)) =
      diff f' (L.pull π) (fun a ↦ app h (L.opens a) (x a)) (i,j) := by
  change (π.app _).hom (_ - _ * _) = _ - _ * _
  rw [map_sub, map_mul, pullRestriction, pullRestriction, pullTransition]
  rfl

private def kerApp : LinearMap.ker (diff f L) →ₗ[R] LinearMap.ker (diff f' (L.pull π)) where
  toFun x := ⟨fun i ↦ app h _ (x.val i), funext fun p ↦ by
    rw [← app_diff L h, show diff f L x.val (p.1,p.2) = 0 from congrFun x.prop p, map_zero]
    rfl⟩
  map_add' x y := Subtype.ext <| funext fun i ↦ (app h _).map_add (x.val i) (y.val i)
  map_smul' r x := Subtype.ext <| funext fun i ↦ (app h _).map_smul r (x.val i)

private theorem baseChange_ker [Finite ι] [X.IsSeparated] [Module.Flat R S]
    (ha : ∀ i, IsAffineOpen (L.opens i)) : IsBaseChange S (kerApp L h) := by
  let P := LinearMap.pi fun i ↦ app h (L.opens i) ∘ₗ LinearMap.proj i
  let Q := LinearMap.pi fun p : ι × ι ↦ app h (L.opens p.1 ⊓ L.opens p.2) ∘ₗ LinearMap.proj p
  apply IsBaseChange.of_left_exact S (kerApp L h) P Q
    (f := (LinearMap.ker (diff f L)).subtype) (g := diff f L)
    (f' := (LinearMap.ker (diff f' (L.pull π))).subtype) (g' := diff f' (L.pull π))
  · rfl
  · exact LinearMap.ext fun x ↦ funext fun p ↦ app_diff L h x p.1 p.2
  · exact IsBaseChange.pi _ fun i ↦ baseChange_app h (ha i)
  · exact IsBaseChange.pi _ fun p ↦ baseChange_app h ((ha p.1).inf (ha p.2))
  · exact LinearMap.exact_subtype_ker_map _
  · exact Submodule.subtype_injective _
  · exact LinearMap.exact_subtype_ker_map _
  · exact Submodule.subtype_injective _

end Pullback
section Basis

attribute [local instance] groundAlgebra groundTower

variable {k : Type} [Field k] {Y : Scheme} [Y.IsSeparated] {ι : Type} [Finite ι]
    (f : Y ⟶ Spec (.of k)) (L : LineBundle Y ι)

private def component {A : Type} [CommRing A] {W : Scheme}
    (t : W ⟶ Spec (.of A)) (N : LineBundle W ι) (i : ι) :
    LinearMap.ker (diff t N) →ₗ[A] Fn t (N.opens i) :=
  (LinearMap.proj i).comp (LinearMap.ker (diff t N)).subtype

/-- A finite section basis over a field remains a basis over every algebra, including
non-Noetherian and nonreduced algebras. The opens of the given trivialization are affine. -/
def universalSectionBasis_of_basis {n : ℕ} (b : Module.Basis (Fin n) k (LinearMap.ker (diff f L)))
    (ha : ∀ i, IsAffineOpen (L.opens i)) : UniversalSectionBasis f L where
  rank := n
  basisSection j := kerEquivSec f L (b j)
  coord := by
    intro A _ g W π t cart s
    let := g.toAlgebra
    have h := baseChange_ker L cart ha
    let b' := h.basis b
    let u := (kerEquivSec t (L.pull π)).symm s
    have eq_iff (c : Fin n → A) :
        (∀ i, s.f i = ∑ j, cst t (π ⁻¹ᵁ L.opens i) (c j) *
          (π.app (L.opens i)).hom ((kerEquivSec f L (b j)).f i)) ↔ u = b'.equivFun.symm c := by
      rw [Module.Basis.equivFun_symm_apply]
      constructor
      · intro H
        refine Subtype.ext <| funext fun i ↦ ?_
        change component t (L.pull π) i u = component t (L.pull π) i _
        rw [map_sum]
        simp only [map_smul, b', IsBaseChange.basis_apply]
        exact H i
      · intro H i
        have e := congrArg (component t (L.pull π) i) H
        rw [map_sum] at e
        simp only [map_smul, b', IsBaseChange.basis_apply] at e
        exact e
    refine ⟨b'.equivFun u, (eq_iff _).2 (b'.equivFun.symm_apply_apply _).symm, fun c hc ↦ ?_⟩
    exact b'.equivFun.symm_apply_eq.mp ((eq_iff c).1 hc).symm

end Basis

end New.WeakNeron.TorsionPolarization.SectionCharts
