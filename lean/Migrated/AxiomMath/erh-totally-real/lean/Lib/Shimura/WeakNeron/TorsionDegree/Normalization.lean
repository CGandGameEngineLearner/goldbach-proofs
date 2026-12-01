import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableClosure

/-! # Finite normalization of an affine algebra over a perfect field

Noether normalization reduces to a polynomial base. In positive characteristic a
power of Frobenius embeds the integral closure semilinearly into the normalization
in the maximal separable subextension. This permits a single conductor denominator
for functions on the affine cone.
-/

noncomputable section
namespace New.WeakNeron.TorsionDegree

theorem finite_of_semilinear_injective {R S N M : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [AddCommGroup N] [Module R N] [AddCommGroup M] [Module S M] [Module.Finite S M]
    (φ : R →+* S) (hφ : φ.Finite) (f : N →ₛₗ[φ] M) (hf : Function.Injective f) :
    Module.Finite R N := by
  let := φ.toAlgebra
  let : Module R M := Module.compHom M φ
  have : IsScalarTower R S M := ⟨fun r s m => mul_smul (φ r) s m⟩
  have : Module.Finite R S := hφ
  have : Module.Finite R M := Module.Finite.trans S M
  let g : N →ₗ[R] M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x => f.map_smulₛₗ r x }
  exact Module.Finite.of_injective g hf

theorem finite_iterateFrobenius (k P : Type*) [Field k] [PerfectField k] [CommRing P]
    [Algebra k P] [Algebra.FiniteType k P] (p : ℕ) [ExpChar k p] [ExpChar P p] (e : ℕ) :
    (iterateFrobenius P p e).Finite := by
  refine RingHom.IsIntegral.to_finite ?_ ?_
  · intro x
    refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C x,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (expChar_ne_zero k p)), ?_⟩
    simp [iterateFrobenius_def]
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k P) ?_
    have h : (iterateFrobenius P p e).comp (algebraMap k P) =
        (algebraMap k P).comp (iterateFrobenius k p e) := by
      ext x
      simp [iterateFrobenius_def]
    rw [h]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (.of_surjective _ (bijective_iterateFrobenius k p e).2)

theorem finite_integralClosure_of_isIntegrallyClosed (k P K F : Type*) [Field k] [PerfectField k]
    [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Algebra k P] [Algebra.FiniteType k P]
    [Field K] [Algebra P K] [IsFractionRing P K] [Field F] [Algebra K F] [Algebra P F]
    [IsScalarTower P K F] [FiniteDimensional K F] : Module.Finite P (integralClosure P F) := by
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : ExpChar P p := expChar_of_injective_algebraMap (algebraMap k P).injective p
  have : ExpChar K p := expChar_of_injective_algebraMap (IsFractionRing.injective P K) p
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  let E := separableClosure K F
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap K E).injective p
  have : Module.Finite P (integralClosure P E) := IsIntegralClosure.finite P K E _
  have : IsScalarTower P E F := .of_algebraMap_eq' rfl
  let e := IsPurelyInseparable.exponent E F
  have hE : ∀ z : F, z ^ p ^ e ∈ E := fun z => by
    obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' E p z
    exact hy ▸ y.2
  let f : integralClosure P F →ₛₗ[iterateFrobenius P p e] integralClosure P E :=
    { toFun := fun z => ⟨⟨z.1 ^ p ^ e, hE _⟩,
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom P E F) Subtype.val_injective).mp
          (IsIntegral.pow z.2 _)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (add_pow_expChar_pow _ _ _ _))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (by
        change (r • x.1) ^ p ^ e = (r ^ p ^ e) • x.1 ^ p ^ e
        rw [smul_pow])) }
  refine finite_of_semilinear_injective _ (finite_iterateFrobenius k P p e) f fun x y h => ?_
  have h1 : x.1 ^ p ^ e = y.1 ^ p ^ e := congrArg (fun w : integralClosure P E => (w.1.1 : F)) h
  exact Subtype.ext ((iterateFrobenius F p e).injective h1)

theorem finite_integralClosure_of_perfectField (k B F L : Type*) [Field k] [PerfectField k]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] [Field F] [Algebra B F]
    [IsFractionRing B F] [Field L] [Algebra F L] [Algebra B L] [IsScalarTower B F L]
    [FiniteDimensional F L] : Module.Finite B (integralClosure B L) := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k B
  let P := MvPolynomial (Fin s) k
  let : Algebra P B := g.toRingHom.toAlgebra
  have : Module.Finite P B := hfin
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : Algebra P F := ((algebraMap B F).comp (algebraMap P B)).toAlgebra
  have : IsScalarTower P B F := .of_algebraMap_eq' rfl
  let : Algebra P L := ((algebraMap B L).comp (algebraMap P B)).toAlgebra
  have : IsScalarTower P B L := .of_algebraMap_eq' rfl
  have : IsScalarTower P F L := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply B F L _
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective B F).comp hinj)
  let K := FractionRing P
  let : Algebra K F := FractionRing.liftAlgebra P F
  have : FiniteDimensional K F := Module.Finite.of_isLocalization P B (nonZeroDivisors P)
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq' rfl
  have : IsScalarTower P K L := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K F L, ← IsScalarTower.algebraMap_apply P K F,
      ← IsScalarTower.algebraMap_apply P F L]
  have : FiniteDimensional K L := Module.Finite.trans F L
  have := finite_integralClosure_of_isIntegrallyClosed k P K L
  have equality : (integralClosure B L).restrictScalars P = integralClosure P L := by
    ext x
    exact ⟨fun h ↦ isIntegral_trans x h, fun h ↦ IsIntegral.tower_top h⟩
  have h : Module.Finite P ((integralClosure B L).restrictScalars P) := equality ▸ ‹_›
  have : Module.Finite P (integralClosure B L) := h
  exact Module.Finite.of_restrictScalars_finite P B _


/-- A fixed nonzero denominator clears every element integral over an affine
domain inside its own fraction field. -/
theorem exists_normalization_denominator (k R K : Type) [Field k] [PerfectField k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    ∃ d : R, d ≠ 0 ∧ ∀ x : K, IsIntegral R x → ∃ y : R, algebraMap R K y = algebraMap R K d * x := by
  have := finite_integralClosure_of_perfectField k R K K
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R := R) (M := integralClosure R K)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i ↦ (b i : K))
  refine ⟨d, nonZeroDivisors.ne_zero d.2, fun x hx ↦ ?_⟩
  suffices all : ∀ z : integralClosure R K, ∃ y : R, algebraMap R K y = algebraMap R K d * (z : K) from all ⟨x,hx⟩
  intro z
  have hz : z ∈ Submodule.span R (Set.range b) := hb ▸ Submodule.mem_top
  change ∃ y : R, algebraMap R K y = algebraMap R K d * (z : K)
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨u,hu⟩ := hd i
    exact ⟨u,by simpa only [Algebra.smul_def] using hu⟩
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb => obtain ⟨u,hu⟩ := ha; obtain ⟨v,hv⟩ := hb; exact ⟨u+v,by simp [hu,hv,mul_add]⟩
  | smul c a _ ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨c*u,by rw [map_mul,hu,Subalgebra.coe_smul,Algebra.smul_def]; ring⟩

end New.WeakNeron.TorsionDegree
