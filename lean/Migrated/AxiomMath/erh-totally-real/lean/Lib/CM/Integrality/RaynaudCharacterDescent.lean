import Lib.CM.Integrality.RaynaudAugmentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Integral augmented characters with geometrically split torsion

The character has values in the coefficient ring. The points used to read the
coordinate algebra may first exist over an extension of its fraction field.
The geometric kernel of the simultaneous character equations has dimension one.
Flat base change and splitting of the image of the equations over the valuation
ring give a basis and retraction on the original lattice.
-/

noncomputable section

namespace New.Raynaud

open Module LinearMap TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

private theorem flat_of_torsionFree (M : Type*) [AddCommGroup M] [Module R M]
    [IsTorsionFree R M] : Module.Flat R M :=
  Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)

/-- A system of integral linear equations over a valuation ring whose geometric
kernel is one-dimensional has a primitive solution spanning its integral kernel. -/
theorem exists_primitive_of_geometric_kernel {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [IsTorsionFree R M] [AddCommGroup N] [Module R N] [IsTorsionFree R N]
    (f : M →ₗ[R] N) (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K]
    (rank : finrank K (ker (f.baseChange K)) = 1) :
    ∃ (v : M) (l : M →ₗ[R] R), l v = 1 ∧ ∀ y, f y = 0 ↔ y = l y • v := by
  let := ValuationRing.isLocalRing R
  have := flat_of_torsionFree (R := R) (range f)
  let := Module.free_of_flat_of_isLocalRing (R := R) (P := range f)
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let proj : M →ₗ[R] ker f := (LinearMap.id - s.comp f.rangeRestrict).codRestrict _ fun y ↦ by
    change f (y - s (f.rangeRestrict y)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict y))).symm
  have fixed (y : ker f) : proj y = y := by
    apply Subtype.ext
    change (y : M) - s (f.rangeRestrict y) = y
    have hz : f.rangeRestrict y = 0 := Subtype.ext y.property
    rw [hz, map_zero, sub_zero]
  have := Module.Finite.of_surjective proj (fun y ↦ ⟨y.val, fixed y⟩)
  have := flat_of_torsionFree (R := R) (ker f)
  let := Module.free_of_flat_of_isLocalRing (R := R) (P := ker f)
  have : IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective R K)
  have := flat_of_torsionFree (R := R) K
  have dim : finrank R (ker f) = 1 := by
    rw [← Module.finrank_baseChange (R := K)]
    exact (tensorKerEquiv K K f).finrank_eq.trans rank
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one dim
  let v := e 1
  let l := e.symm.toLinearMap.comp proj
  refine ⟨v.val, l, ?_, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · change e.symm (proj v.val) = 1
    rw [fixed]; exact e.symm_apply_apply _
  · let z : ker f := ⟨y, hy⟩
    change z.val = (e.symm (proj z.val)) • (e 1).val
    rw [fixed]
    exact congrArg Subtype.val (by simp [← map_smul] : z = e.symm z • e 1)
  · rw [hy, map_smul, v.property, smul_zero]

variable {F C K : Type*} [Field F] [Fintype F] [CommRing C] [Algebra R C]
  [Module.Finite R C] [Module.Flat R C] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- The character generator and its integral retraction descend even if the
geometric prime-torsion points are not rational over the coefficient field. -/
theorem exists_descended_character_generator (pt : F ↪ (C →ₐ[R] K))
    (rank : finrank R C = Fintype.card F) (ε : C →ₐ[R] R)
    (origin : ∀ y, pt 0 y = algebraMap R K (ε y)) (act : Fˣ → C →ₐ[R] C)
    (action : ∀ u x y, pt x (act u y) = pt (u * x) y) (χ : MulChar F R) :
    ∃ (v : C) (l : C →ₗ[R] R), l v = 1 ∧ ∀ y,
      (ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y) ↔ y = l y • v := by
  classical
  let := ValuationRing.isLocalRing R
  let test : Option Fˣ → C →ₗ[R] C
    | none => (Algebra.linearMap R C).comp ε.toLinearMap
    | some u => (act u).toLinearMap - χ u • LinearMap.id
  let f := LinearMap.pi test
  have integral (y : C) : f y = 0 ↔ ε y = 0 ∧ ∀ u : Fˣ, act u y = χ u • y := by
    constructor
    · intro h
      refine ⟨?_, fun u ↦ sub_eq_zero.mp (congrFun h (some u))⟩
      have e : algebraMap R C (ε y) = 0 := congrFun h none
      simpa using congrArg ε e
    · rintro ⟨h, he⟩
      funext i
      cases i with
      | none => exact (congrArg (algebraMap R C) h).trans (map_zero _)
      | some u => exact sub_eq_zero.mpr (he u)
  let h := isBaseChange_eval_points R pt rank
  let e := h.equiv
  let prod := TensorProduct.piRight R K K (fun _ : Option Fˣ ↦ C)
  let D : Option Fˣ → F → (F → K) →ₗ[K] K
    | none, _ => proj 0
    | some u, x => proj (u * x) - algebraMap R K (χ u) • proj x
  have read (z : K ⊗[R] C) (i : Option Fˣ) (x : F) :
      e (prod (f.baseChange K z) i) x = D i x (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      cases i with
      | none =>
        change r * pt x (algebraMap R C (ε y)) = r * pt 0 y
        rw [AlgHom.commutes, origin]
      | some u =>
        change r * pt x (act u y - χ u • y) = r * pt (u * x) y - algebraMap R K (χ u) * (r * pt x y)
        rw [map_sub, map_smul, action, Algebra.smul_def]
        ring
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply, ha, hb]
  let ψ := χ.ringHomComp (algebraMap R K)
  have zeroTest (z : K ⊗[R] C) : f.baseChange K z = 0 ↔
      e z 0 = 0 ∧ ∀ (u : Fˣ) x, e z (u * x) = ψ u * e z x := by
    constructor
    · intro hz
      have vanish i x : D i x (e z) = 0 := by rw [← read, hz]; simp
      exact ⟨vanish none 0, fun u x ↦ sub_eq_zero.mp (vanish (some u) x)⟩
    · rintro ⟨hz, hu⟩
      apply prod.injective
      funext i
      apply e.injective
      ext x
      rw [read, map_zero]
      cases i with
      | none => exact hz
      | some u => exact sub_eq_zero.mpr (hu u x)
  let w := e.symm (ψ : F → K)
  have hw : f.baseChange K w = 0 := by
    apply (zeroTest _).mpr
    simp [w, ψ.map_zero, map_mul]
  have dim : finrank K (ker (f.baseChange K)) = 1 := by
    apply finrank_eq_one_iff'.mpr
    refine ⟨⟨w, hw⟩, ?_, fun z ↦ ?_⟩
    · intro eq
      have eq' := congrArg (fun a : ker (f.baseChange K) ↦ e a.val 1) eq
      simp [w] at eq'
    · obtain ⟨hz, hu⟩ := (zeroTest z.val).mp z.property
      refine ⟨e z.val 1, Subtype.ext (e.injective ?_)⟩
      change e ((e z.val 1) • w) = e z.val
      rw [map_smul, LinearEquiv.apply_symm_apply]
      funext x
      obtain rfl | hx := eq_or_ne x 0
      · simp [hz, ψ.map_zero]
      · simpa [mul_comm] using (hu (Units.mk0 x hx) 1).symm
  obtain ⟨v, l, hv, hy⟩ := exists_primitive_of_geometric_kernel f K dim
  exact ⟨v, l, hv, fun y ↦ (integral y).symm.trans (hy y)⟩

end New.Raynaud
