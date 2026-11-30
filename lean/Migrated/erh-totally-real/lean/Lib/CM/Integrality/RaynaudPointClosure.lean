import Lib.CM.Integrality.RaynaudAugmentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The scheme-theoretic closure of a selected finite family of generic points

Inside a finite ambient scheme over a valuation ring, the scheme-theoretic
closure of a finite set of labelled generic points has coordinate algebra
equal to the image of restriction to those points. This description constructs
its degree, flatness, augmentation and scalar action without a principal
generator for the level ideal.
-/

noncomputable section

namespace New.Raynaud

variable {K : Type*} [Field K] (O : ValuationSubring K) {A : Type*} [CommRing A] [Algebra O A]
  {F : Type*} (pt : F ↪ (A →ₐ[O] K))

/-- Restrict integral functions to the selected generic points. -/
abbrev pointClosure := (AlgHom.pi (pt : F → A →ₐ[O] K)).range

/-- The closed immersion is defined by the full ideal of functions vanishing
at the labelled points. -/
theorem pointClosure_ker :
    RingHom.ker (AlgHom.pi (pt : F → A →ₐ[O] K)).rangeRestrict =
      ⨅ x : F, RingHom.ker (pt x) := by
  ext a
  simp only [Submodule.mem_iInf, RingHom.mem_ker, Subtype.ext_iff, funext_iff]
  rfl

instance [Module.Finite O A] : Module.Finite O (pointClosure O pt) :=
  Module.Finite.of_surjective (AlgHom.pi pt).rangeRestrict.toLinearMap (AlgHom.rangeRestrict_surjective (AlgHom.pi pt))

instance : Module.Flat O (pointClosure O pt) := by
  apply Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
  apply Submodule.isTorsionFree_iff_torsion_eq_bot.mp
  infer_instance

/-- The selected points still distinguish functions in the image. -/
def closurePoint : F ↪ (pointClosure O pt →ₐ[O] K) where
  toFun x := (Pi.evalAlgHom O (fun _ : F ↦ K) x).comp (pointClosure O pt).val
  inj' := by
    intro x y eq
    apply pt.injective
    ext a
    exact AlgHom.congr_fun eq ((AlgHom.pi pt).rangeRestrict a)

private theorem closurePoint_separates (a : pointClosure O pt) (ha : a ≠ 0) :
    ∃ x, closurePoint O pt x a ≠ 0 := by
  by_contra! h
  exact ha (Subtype.ext (funext h))

/-- The closure has the expected rank and split generic fibre, even when the
ambient scheme has other generic points. -/
theorem pointClosure_generic [Fintype F] [Nonempty F] [Module.Finite O A] :
    Module.finrank O (pointClosure O pt) = Fintype.card F ∧
    IsBaseChange K (pointClosure O pt).val.toLinearMap := by
  have rank := finrank_eq_card_of_separates O (closurePoint O pt) (closurePoint_separates O pt)
  exact ⟨rank, isBaseChange_eval_points O (closurePoint O pt) rank⟩

variable [Field F]

/-- An ambient scalar endomorphism permuting the generic labels restricts to
an integral endomorphism of the closure. -/
def closureScalar (u : Fˣ) (f : A →ₐ[O] A)
    (hf : ∀ x a, pt x (f a) = pt (u * x) a) :
    pointClosure O pt →ₐ[O] pointClosure O pt where
  toFun a := ⟨fun x ↦ a.val (u * x), by
    obtain ⟨z, hz⟩ := a.property
    refine ⟨f z, funext fun x ↦ ?_⟩
    exact (hf x z).trans (congrFun hz (u * x))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- A finite algebra over a valuation ring has integral values at any
generic point. In particular its restriction at zero is an integral
augmentation of the closure. -/
def closureAugmentation [Module.Finite O A] : pointClosure O pt →ₐ[O] O where
  toFun a := ⟨a.val 0, by
    have h := Algebra.IsIntegral.isIntegral (R := O) a
    have hh : IsIntegral O (a.val 0) := h.map (closurePoint O pt 0)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
    exact hz ▸ z.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Primitive characters on the scheme-theoretic closure of these labels in
the ambient finite scheme. The augmentation and scalar pullbacks are built
from the given ambient morphisms. -/
theorem exists_pointClosure_generator [Fintype F] [Module.Finite O A] (μ : Fˣ → A →ₐ[O] A)
    (compat : ∀ u x a, pt x (μ u a) = pt (u * x) a) (χ : MulChar F O) :
    ∃ (v : pointClosure O pt) (l : pointClosure O pt →ₗ[O] O), l v = 1 ∧ ∀ y,
      (closureAugmentation O pt y = 0 ∧ ∀ u : Fˣ, closureScalar O pt u (μ u) (compat u) y = χ u • y) ↔
        y = l y • v :=
  exists_integral_eigen_generator O (closurePoint O pt) (closurePoint_separates O pt)
    (closureAugmentation O pt) (fun _ ↦ rfl) (fun u ↦ closureScalar O pt u (μ u) (compat u))
    (fun _ _ _ ↦ rfl) χ

end New.Raynaud
