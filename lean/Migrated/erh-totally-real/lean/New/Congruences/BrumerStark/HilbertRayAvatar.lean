import Lib.ClassField.Places.ValuationSubrings
import DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.RayCharacterGaloisRealization
import DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.NarrowModulusPrimePowers

/-! # The narrow ray class on arithmetic Frobenius

Dasgupta–Kakde's stabilized Hilbert points use characters of the ideal ray class
group. Restrict the absolute Galois action to its ray class field and invert the
Artin isomorphism there. This gives the same ray class for every Frobenius lift
and kills the full inertia group outside the conductor.
-/

open NumberField New DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField Topology

namespace ERH.DKRibet

theorem locallyConstant_finite_restriction
    {F L : Type} [Field F] [NumberField F] [Algebra F Ω] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Normal F L] [Algebra L Ω] [IsScalarTower F L Ω] :
    IsLocallyConstant (AlgEquiv.restrictNormalHom L : Gal(Ω/F) →* (L ≃ₐ[F] L)) := by
  let b := Module.finBasis F L
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ev : ∀ᶠ h : Gal(Ω/F) in 𝓝 g, ∀ i, h (algebraMap L Ω (b i)) = g (algebraMap L Ω (b i)) :=
    Filter.eventually_all.mpr fun i ↦ (isLocallyConstant_smul (Γ := Gal(Ω/F)) (algebraMap L Ω (b i))).eventually_eq g
  filter_upwards [ev] with h hh
  have eq : (h.restrictNormal L).toLinearEquiv.toLinearMap = (g.restrictNormal L).toLinearEquiv.toLinearMap := by
    apply b.ext
    intro i
    apply (algebraMap L Ω).injective
    exact (AlgHom.restrictNormal_commutes h.toAlgHom L _).trans ((hh i).trans
      (AlgHom.restrictNormal_commutes g.toAlgHom L _).symm)
  exact AlgEquiv.ext fun x ↦ LinearMap.congr_fun eq x

/-- The Galois projection to the narrow ray group, normalized on all arithmetic
Frobenius lifts at each prime not dividing the modulus. -/
theorem exists_hilbert_ray_projection (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    ∃ π : Gal(Ω/F) →* RayIdealClass F n hn, Function.Surjective π ∧ IsLocallyConstant π ∧
      ∀ v : FinPlace F, ¬v.asIdeal ∣ n → ∀ A : ClosurePlace, IsPlaceOver A v →
        (∀ g ∈ inertiaGroup Gal(Ω/F) A, π g = 1) ∧
        ∀ g : Gal(Ω/F), IsFrob A v.q g → rayIdealClass F n hn v.asIdeal = some (π g) := by
  classical
  obtain ⟨R⟩ := ClassFieldTheory.rayClassField_reciprocity F (narrowIdealModulus F n hn)
  let L := R.extension
  let emb : L →ₐ[F] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := emb.toRingHom.toAlgebra
  let _ : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' emb.comp_algebraMap.symm
  let res : Gal(Ω/F) →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  let π := R.artinEquiv.symm.toMonoidHom.comp res
  refine ⟨π, R.artinEquiv.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω),
    (locallyConstant_finite_restriction (F := F) (L := L)).comp _, ?_⟩
  intro v hv A hA
  have hoff := mt (narrowModulus_support_iff F n hn v).mp (fun h ↦ hv (Ideal.dvd_iff_le.mpr h))
  obtain ⟨w, hw, hbelow⟩ : ∃ w : FinPlace L, IsPlaceOver A w ∧ w.below F = v := hA.exists_above
  have below : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg (·.asIdeal) hbelow.symm⟩
  have hi := (unramifiedIffInertiaBot v w below).mp
    (R.unramifiedOutsideModulus.1 v hoff w.asIdeal w.isPrime below)
  have residue (g : Gal(Ω/F)) (q : ℕ) (hg : IsFrob A q g) (x : 𝓞 L) :
      res g • x - x ^ q ∈ w.asIdeal := by
    apply (hw _).mp
    change A.valuation (algebraMap L Ω ((res g) (x : L) - (x : L) ^ q)) < 1
    have commute : algebraMap L Ω ((res g) (x : L)) = g (algebraMap L Ω (x : L)) :=
      AlgHom.restrictNormal_commutes g.toAlgHom L _
    rw [map_sub, map_pow, commute]
    exact hg.2 _ (A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A x⟩)
  constructor
  · intro g hg
    have mem : res g ∈ w.asIdeal.inertia (L ≃ₐ[F] L) := fun x ↦ by simpa using residue g 1 hg x
    rw [hi, Subgroup.mem_bot] at mem
    exact (congrArg R.artinEquiv.symm mem).trans R.artinEquiv.symm.map_one
  · intro g hg
    have hq : Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) = v.q := by
      rw [← below.over, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hf : IsArithFrobAt (𝓞 F) (res g) w.asIdeal := fun x ↦ by
      change (res g • x - x ^ Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F))) ∈ w.asIdeal
      rw [hq]
      exact residue g v.q hg x
    have eq := hf.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 F) (L ≃ₐ[F] L) w.asIdeal)
    rw [hi, Subgroup.mem_bot, mul_inv_eq_one] at eq
    rw [rayIdealClass_of_finitePrime F n hn v hoff]
    apply congrArg some
    apply R.artinEquiv.injective
    exact (R.artin_frobenius v hoff w below).trans (eq.symm.trans (R.artinEquiv.apply_symm_apply _).symm)

variable {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥}

/-- The p-adic or complex avatar of the actual narrow ray character. All
characters at this modulus use the same Artin isomorphism. -/
noncomputable def hilbertRayAvatar {K : Type*} [Monoid K] (η : RayIdealClass F n hn →* K) :
    Gal(Ω/F) →* Kˣ :=
  η.toHomUnits.comp (exists_hilbert_ray_projection F n hn).choose

theorem locallyConstant_hilbertRayAvatar {K : Type*} [Monoid K] (η : RayIdealClass F n hn →* K) :
    IsLocallyConstant (hilbertRayAvatar η) :=
  (exists_hilbert_ray_projection F n hn).choose_spec.2.1.comp η.toHomUnits

theorem hilbertRayAvatar_at_frobenius {K : Type*} [Monoid K] (η : RayIdealClass F n hn →* K)
    {v : FinPlace F} (hv : ¬v.asIdeal ∣ n) {A : ClosurePlace} (hA : IsPlaceOver A v)
    {g : Gal(Ω/F)} (hg : IsFrob A v.q g) :
    (rayIdealClass F n hn v.asIdeal).map η = some (hilbertRayAvatar η g : K) := by
  rw [((exists_hilbert_ray_projection F n hn).choose_spec.2.2 v hv A hA).2 g hg]
  rfl

theorem hilbertRayAvatar_on_inertia {K : Type*} [Monoid K] (η : RayIdealClass F n hn →* K)
    {v : FinPlace F} (hv : ¬v.asIdeal ∣ n) {A : ClosurePlace} (hA : IsPlaceOver A v)
    {g : Gal(Ω/F)} (hg : g ∈ inertiaGroup Gal(Ω/F) A) : hilbertRayAvatar η g = 1 := by
  change η.toHomUnits ((exists_hilbert_ray_projection F n hn).choose g) = 1
  rw [((exists_hilbert_ray_projection F n hn).choose_spec.2.2 v hv A hA).1 g hg, map_one]

end ERH.DKRibet
