import Lib.GroupScheme.Raynaud.PeriodTorsion
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # The rational periods of a torus with a CM order action

Lift the ambient endomorphisms through the universal exponential. Their
action preserves the period lattice, so its rational span is a module over
the CM field. In relative rank one this identifies the periods with a
fractional ideal for the actual action.
-/

noncomputable section

namespace New.Uniformisation

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField Module
open scoped nonZeroDivisors

variable {R E V : Type} [CommRing R] [ValuativeArc R] [Field E]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 E) A]
  [FinComplexSpace V] (u : Uniformisation A V)

private theorem exists_lift_scalar (a : 𝓞 E) :
    ∃ f : V →L[ℂ] V, ∀ x, u.expMap (f x) = a • u.expMap x := by
  simpa using u.universal ((IsAddMonHom.addMonoidHom (a • 𝟙 A) _).comp u.expMap)
    (by simpa only [atGeneric_eq] using! (u.immersive 0).1.comp_hom _)

private def liftScalar (a : 𝓞 E) := (u.exists_lift_scalar a).choose

@[simp] private theorem exp_liftScalar (a : 𝓞 E) (x : V) :
    u.expMap (u.liftScalar a x) = a • u.expMap x := (u.exists_lift_scalar a).choose_spec x

/-- The unique analytic lift of the order action to the universal cover. -/
def orderLift : 𝓞 E →+* (V →L[ℂ] V) where
  toFun := u.liftScalar
  map_one' := u.linear_ext fun x ↦ by simp
  map_mul' a b := u.linear_ext fun x ↦ by
    simp only [mul_apply_eq_comp, exp_liftScalar, mul_smul]
  map_zero' := u.linear_ext fun x ↦ by simp
  map_add' a b := u.linear_ext fun x ↦ by
    simp only [add_apply, map_add, exp_liftScalar, add_smul]

@[simp] theorem exp_orderLift (a : 𝓞 E) (x : V) : u.expMap (u.orderLift a x) = a • u.expMap x :=
  (u.exists_lift_scalar a).choose_spec x

local instance : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)

abbrev rationalPeriods := Submodule.span ℚ (u.lattice : Set V)

theorem orderLift_mem (a : 𝓞 E) {x : V} (hx : x ∈ u.rationalPeriods) :
    u.orderLift a x ∈ u.rationalPeriods := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    apply Submodule.subset_span
    exact (u.eq_zero_iff _).mpr (by rw [exp_orderLift, (u.eq_zero_iff _).mp hz, smul_zero])
  | zero => simp
  | add x y hx hy h₁ h₂ => simpa using Submodule.add_mem _ h₁ h₂
  | smul q x hx h =>
    simpa only [map_rat_smul] using Submodule.smul_mem u.rationalPeriods q h

/-- The order acts on the rational period space through its analytic lifts. -/
def rationalOrderAction : 𝓞 E →+* Module.End ℚ u.rationalPeriods where
  toFun a := ((u.orderLift a).toLinearMap.toAddMonoidHom.toRatLinearMap.domRestrict u.rationalPeriods).codRestrict _
    fun x ↦ u.orderLift_mem a x.property
  map_one' := by ext x; change (u.orderLift (1 : 𝓞 E)) _ = _; simp
  map_zero' := by ext x; change (u.orderLift (0 : 𝓞 E)) _ = _; simp
  map_mul' a b := by ext x; change u.orderLift (a * b) _ = _; rw [map_mul]; rfl
  map_add' a b := by ext x; change u.orderLift (a + b) _ = _; rw [map_add]; rfl

/-- The order action on a rational vector space extends to the number field.
A nonzero integer of the order divides its rational norm, which already
acts invertibly on the vector space. -/
theorem localized_order_id [NumberField E] {W : Type} [AddCommGroup W] [Module ℚ W] [Module (𝓞 E) W] :
    IsLocalizedModule (𝓞 E)⁰ (LinearMap.id (R := 𝓞 E) (M := W)) := by
  refine ⟨fun a ↦ ?_, fun x ↦ ⟨⟨x, 1⟩, by simp⟩, fun h ↦ ⟨1, by simpa using h⟩⟩
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 E, b * a.val = (Ideal.span {a.val}).absNorm :=
    Ideal.mem_span_singleton'.mp (Ideal.span {a.val}).absNorm_mem
  let n := (Ideal.span {a.val}).absNorm
  have hn : n ≠ 0 := by simp [n]
  have unit : IsUnit (algebraMap (𝓞 E) (Module.End (𝓞 E) W) (n : 𝓞 E)) := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective fun x : W ↦ (n : 𝓞 E) • x
    simp only [Nat.cast_smul_eq_nsmul (𝓞 E), ← Nat.cast_smul_eq_nsmul ℚ]
    exact MulAction.bijective₀ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)
  have fac : IsUnit (algebraMap (𝓞 E) (Module.End (𝓞 E) W) ((a : 𝓞 E) * b)) := by
    rwa [mul_comm, hb]
  rw [map_mul, (Algebra.commute_algebraMap_left _ _).isUnit_mul_iff] at fac
  exact fac.1

/-- When the period lattice has the absolute degree of the acting order,
the ideal-torsion points form a single copy of the residue module. The
fractional ideal used for this calculation is intrinsic to the order action. -/
theorem nonempty_idealTorsionEquiv [NumberField E] (rank : finrank ℤ u.lattice = finrank ℚ E)
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    Nonempty (Submodule.torsionBySet (𝓞 E) (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) I
      ≃ₗ[𝓞 E] 𝓞 E ⧸ I) := by
  let U := u.rationalPeriods
  let : Module (𝓞 E) U := Module.compHom U (u.rationalOrderAction (E := E))
  let f := LinearMap.id (R := 𝓞 E) (M := U)
  have : IsLocalizedModule (𝓞 E)⁰ f := localized_order_id
  let : Module E U := IsLocalizedModule.module (A := E) (𝓞 E)⁰ f
  have : IsScalarTower (𝓞 E) E U := IsLocalizedModule.isScalarTower_module (𝓞 E)⁰ f
  have hdim : finrank ℚ U = finrank ℚ E :=
    (Submodule.finrank_span_eq_finrank ℚ u.lattice).trans rank
  have dim : finrank E U = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := ℚ) (M := E))
    rw [finrank_mul_finrank, mul_one, hdim]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one dim
  let g : U →ₗ[𝓞 E] (𝟙_ _ ⟶ A) :=
    { u.expMap.comp u.rationalPeriods.subtype.toAddMonoidHom with
      map_smul' := fun a x ↦ u.exp_orderLift a x.val }
  let j := g.comp (e.restrictScalars (𝓞 E)).toLinearMap
  let read : j.ker →ₗ[ℤ] u.lattice :=
    (((u.rationalPeriods.subtype.restrictScalars ℤ).comp
      ((e.toAddEquiv.toIntLinearEquiv.toLinearMap).comp (j.ker.subtype.restrictScalars ℤ)))).codRestrict _
      fun x ↦ (u.eq_zero_iff _).mpr x.property
  have hinj : Function.Injective read := fun x y eq ↦ by
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun v : u.lattice ↦ (v : V)) eq
  have : Module.Finite ℤ j.ker := Module.Finite.of_injective read hinj
  have : Module.Finite (𝓞 E) j.ker := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) _
  let L : FractionalIdeal (𝓞 E)⁰ E := ⟨j.ker, FractionalIdeal.isFractional_of_fg
    (Module.Finite.iff_fg.mp inferInstance)⟩
  have : Nontrivial u.lattice := nontrivial_of_finrank_pos (R := ℤ) (rank ▸ finrank_pos)
  obtain ⟨z, hz⟩ := exists_ne (0 : u.lattice)
  let t : U := ⟨z.val, Submodule.subset_span z.property⟩
  have nz : L ≠ 0 := by
    intro he
    have h : e.symm t ∈ L := (show j (e.symm t) = 0 from by
      change u.expMap ((e (e.symm t)).val) = 0
      rw [e.apply_symm_apply]
      exact (u.eq_zero_iff _).mp z.property)
    rw [he, FractionalIdeal.mem_zero_iff, map_eq_zero_iff _ e.symm.injective] at h
    exact hz (Subtype.ext (congrArg (fun v : U ↦ (v : V)) h))
  refine ⟨Raynaud.periodTorsionEquiv I hI L nz j rfl fun y hy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := u.surjective y
  let n := I.absNorm
  have hn : n ≠ 0 := by simpa [n] using hI
  have hl : n • z ∈ u.lattice := (u.eq_zero_iff _).mpr (by
    rw [map_nsmul]
    simpa only [Nat.cast_smul_eq_nsmul] using
      (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨(n : 𝓞 E), I.absNorm_mem⟩)
  have hu : z ∈ u.rationalPeriods := by
    have ht := Submodule.smul_mem u.rationalPeriods (n : ℚ)⁻¹ (Submodule.subset_span hl)
    simpa only [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)] using ht
  exact ⟨e.symm ⟨z, hu⟩, by change u.expMap ((e (e.symm _)).val) = _; rw [e.apply_symm_apply]⟩

end New.Uniformisation
