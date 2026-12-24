import Conjectures.CenterManuscripts.PlaneHighDecision.Patching
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Algebra.Field.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Perfect

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

theorem chart_eval (u : M) (p : K[X]) : aeval u p ∈ chart K u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (chart K u).add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (chart K u).mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a, rfl⟩))
      ((chart K u).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _)

noncomputable def chartEquiv (u : M) (hu : Transcendental K u) : K[X] ≃+* chart K u := by
  let g := (aeval (R := K) u).toRingHom
  let h : K[X] →+* chart K u := g.codRestrict (chart K u) (chart_eval u)
  apply RingEquiv.ofBijective h
  constructor
  · intro p q he
    exact (transcendental_iff_injective.mp hu) (congrArg Subtype.val he)
  · have hr : chart K u ≤ g.range := by
      apply Subring.closure_le.mpr
      rintro x (rfl | ⟨k, rfl⟩)
      · exact ⟨X, aeval_X _⟩
      · exact ⟨C k, aeval_C _ _⟩
    intro a
    obtain ⟨p, hp⟩ := hr a.prop
    exact ⟨p, Subtype.ext hp⟩

namespace CubicData

variable (C : CubicData K M)

theorem finite_over (D : Type*) [Field D] [Algebra D M]
    (hd : ∀ p : K[X], ∃ a : D, algebraMap D M a = aeval C.u p) :
    FiniteDimensional D M := by
  let f : D × D →ₗ[D] M :=
    { toFun := fun x => x.1 • (1 : M) + x.2 • C.w
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro a x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_assoc, RingHom.id_apply] }
  apply FiniteDimensional.of_surjective f
  intro z
  obtain ⟨p, q, d, h, he⟩ := C.repr z
  obtain ⟨a, ha⟩ := hd p
  obtain ⟨b, hb⟩ := hd q
  obtain ⟨e, hv⟩ := hd d
  refine ⟨(a / e, b / e), ?_⟩
  change (a / e) • (1 : M) + (b / e) • C.w = z
  rw [Algebra.smul_def, Algebra.smul_def, map_div₀, map_div₀, ha, hb, hv, he]
  ring

theorem notField : ¬IsField C.integers := by
  let A := chart K C.u
  have hf : Function.Injective (algebraMap A C.integers) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : C.integers => (x : M)) hab)
  intro h
  have hn := isField_of_isIntegral_of_isField hf h
  exact Polynomial.not_isField K ((chartEquiv _ C.tr).toMulEquiv.isField_congr.mpr hn)

include C in
theorem obstruction [CharZero M] {t z w : M} (ht : t ≠ 0)
    (hz : overlap K t z) (hw : overlap K t w) :
    ¬ independentClasses (chart K t) (chart K t⁻¹) K z w := by
  let A := chart K C.u
  let D := FractionRing A
  have hi : Function.Injective (algebraMap A M) := Subtype.val_injective
  let g : D →+* M := IsFractionRing.lift hi
  let : Algebra D M := g.toAlgebra
  have : IsScalarTower A D M := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hi a).symm
  have : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (chartEquiv _ C.tr) (chartEquiv _ C.tr).surjective
  have : FiniteDimensional D M := C.finite_over D fun p =>
    ⟨algebraMap A D ⟨_, chart_eval C.u p⟩, IsFractionRing.lift_algebraMap hi _⟩
  have : IsFractionRing C.integers M := integralClosure.isFractionRing_of_finite_extension D M
  have : IsDedekindDomain C.integers := integralClosure.isDedekindDomain A D M
  exact C.no_pair C.notField ht hz hw

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux
