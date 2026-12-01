import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A lattice cut out by local conditions, after a finite projective extension of scalars

Let `R` be a domain with fraction field `K`, `R'` an `R`-algebra that is a finitely generated
projective `R`-module, and `K'` a field containing `K` and `R'` in which every element has a
multiple by a nonzero element of `R` in `R'` (`K' = K · R'`). Let `g j ∈ R` and `G j` matrices
over `K`, and consider the conditions

* on `c ∈ K^ι`: for all `j`, `k`, some `g j ^ n * (G j c) k` lies in `R`;
* on `c' ∈ K'^ι`: for all `j`, `k`, some `g j ^ n * (G j c') k` lies in `R'`.

Then every `c'` satisfying the second condition is an `R'`-linear combination of the images of
vectors `c` satisfying the first (`New.mem_span_map_of_forall_exists_pow_mul`). The proof takes
coordinates `x = ∑ φ m x • e m` of `R'` over `R` (`New.exists_projective_coordinates`): the
vectors `c m = φ m (a c') / a` satisfy the first condition and `c' = ∑ e m • c m`.

This is the algebra behind "the Lie lattice of the base change of a group scheme along
`𝓞 K ⟶ 𝓞 K'` is the `𝓞 K'`-span of the Lie lattice".
-/

namespace New

open Module

/-- Coordinates of a finitely generated projective module: `x = ∑ φ m x • e m`. -/
theorem exists_projective_coordinates (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (e : Fin n → M) (φ : Fin n → M →ₗ[R] R), ∀ x : M, x = ∑ m, φ m x • e m := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun m ↦ f (Pi.single m 1), fun m ↦ LinearMap.proj m ∘ₗ s, fun x ↦ ?_⟩
  have h1 : f (s x) = x := congrArg (fun l : M →ₗ[R] M ↦ l x) hs
  have h2 : s x = ∑ m, s x m • (Pi.single m 1 : Fin n → R) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← h1, h2]
  simp [map_sum]

variable {R R' K K' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [Field K] [Field K']
  [Algebra R K] [IsFractionRing R K] [Algebra R R'] [Algebra R' K'] [Algebra K K'] [Algebra R K']
  [IsScalarTower R R' K'] [IsScalarTower R K K'] [Module.Finite R R'] [Module.Projective R R']
  [IsLocalization (Algebra.algebraMapSubmonoid R' (nonZeroDivisors R)) K']

/-- **Local conditions after a finite projective extension of scalars.** A vector of `K'^ι`
all of whose transforms `G j c'` have, coordinate by coordinate, a multiple by a power of `g j`
in `R'`, is an `R'`-linear combination of images of vectors of `K^ι` all of whose transforms
`G j c` have a multiple by a power of `g j` in `R`. -/
theorem mem_span_map_of_forall_exists_pow_mul (hinj : Function.Injective (algebraMap R' K'))
    {ι : Type*} [Fintype ι] {J : Type*} {κ : J → Type*} (g : J → R) (G : ∀ j, Matrix (κ j) ι K)
    (L : Set (ι → K))
    (hL : ∀ c : ι → K, (∀ j k, ∃ (n : ℕ) (a : R),
      algebraMap R K (g j) ^ n * (G j).mulVec c k = algebraMap R K a) → c ∈ L)
    (c' : ι → K')
    (hc' : ∀ j k, ∃ (n : ℕ) (a : R'), algebraMap R K' (g j) ^ n *
      ((G j).map (algebraMap K K')).mulVec c' k = algebraMap R' K' a) :
    c' ∈ Submodule.span R' ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' L) := by
  classical
  obtain ⟨N, e, φ, hφ⟩ := exists_projective_coordinates R R'
  -- a common denominator of the coordinates of `c'`
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid R' (nonZeroDivisors R)) c'
  obtain ⟨a, ha, hab⟩ := b.2
  choose v hv using hb
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hRK' (r : R) : algebraMap R K' r = algebraMap K K' (algebraMap R K r) :=
    IsScalarTower.algebraMap_apply R K K' r
  have hRR' (r : R) : algebraMap R K' r = algebraMap R' K' (algebraMap R R' r) :=
    IsScalarTower.algebraMap_apply R R' K' r
  have haK : algebraMap R K a ≠ 0 := fun h0 ↦ ha0 (hK (h0.trans (map_zero _).symm))
  have haK' : algebraMap R K' a ≠ 0 := by
    rw [hRK']
    exact fun h0 ↦ haK ((algebraMap K K').injective (h0.trans (map_zero _).symm))
  have hv' (i : ι) : algebraMap R' K' (v i) = algebraMap R K' a * c' i := by
    rw [hv i, hRR', hab, Algebra.smul_def]
  -- the vectors `c m`
  let c : Fin N → ι → K := fun m i ↦ (algebraMap R K a)⁻¹ * algebraMap R K (φ m (v i))
  have hc_mem (m : Fin N) : c m ∈ L := by
    refine hL _ fun j k ↦ ?_
    obtain ⟨n, y, hy⟩ := hc' j k
    obtain ⟨b₂, hb₂⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      (fun i ↦ G j k i)
    choose r hr using hb₂
    have hb₂0 : algebraMap R K (b₂ : R) ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero b₂.2 (hK (h0.trans (map_zero _).symm))
    have hr' (i : ι) : algebraMap R K (r i) = algebraMap R K (b₂ : R) * G j k i := by
      rw [hr i, Algebra.smul_def]
    refine ⟨n, φ m y, ?_⟩
    -- an identity in `R'`, checked in `K'`
    have hR' : g j ^ n • ∑ i, r i • v i = (a * (b₂ : R)) • y := by
      apply hinj
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← hRR', ← hRR', map_sum, ← hy,
        map_pow, map_mul]
      simp only [Algebra.smul_def, map_mul, ← hRR', hv', hRK' (r _), hr', Matrix.mulVec,
        dotProduct, Matrix.map_apply, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hRK' a, hRK' (g j), hRK' (b₂ : R)]
      ring
    have hφR := congrArg (φ m) hR'
    rw [map_smul, map_smul, map_sum] at hφR
    simp only [map_smul, smul_eq_mul] at hφR
    apply mul_left_cancel₀ (mul_ne_zero haK hb₂0)
    have h1 : algebraMap R K a * algebraMap R K (b₂ : R) *
        (algebraMap R K (g j) ^ n * (G j).mulVec (c m) k) =
        algebraMap R K (g j ^ n * ∑ i, r i * φ m (v i)) := by
      simp only [Matrix.mulVec, dotProduct, c, map_mul, map_pow, map_sum, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rw [h1, hφR, map_mul, map_mul]
  -- `c'` is the combination of the `c m` with coefficients `e m`
  have hsum : c' = ∑ m, e m • (algebraMap K K' ∘ c m) := by
    funext i
    have h2 := congrArg (algebraMap R' K') (hφ (v i))
    rw [map_sum, hv'] at h2
    simp only [Algebra.smul_def, map_mul, ← hRR'] at h2
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Function.comp_apply]
    simp only [c, Algebra.smul_def, map_mul, map_inv₀, ← hRK']
    apply mul_left_cancel₀ haK'
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp
  rw [hsum]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c m, hc_mem m, rfl⟩)

end New
