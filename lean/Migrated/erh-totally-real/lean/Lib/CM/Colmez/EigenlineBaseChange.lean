import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The coordinate lines of a lattice commute with a projective extension of the ring

Let `R ⊆ K` and `R' ⊆ K'` be rings in fields, `K ⊆ K'`, `R ⊆ R'`, with `R'` projective as an
`R`-module (for example the rings of integers of two number fields). Let `𝓛` be an
`R`-submodule of `ι → K` with a common denominator (`d • 𝓛 ⊆ ι → R`), and `𝓛'` the `R'`-span of
its image in `ι → K'`. Then the line of `𝓛'` in the coordinate direction `i` is the `R'`-span of
the line of `𝓛` in that direction:

> if `y • e_i ∈ 𝓛'` then `y` lies in the `R'`-span of `{c | c • e_i ∈ 𝓛}`
> (`New.mem_span_of_single_mem_span`).

Proof. Write `y e_i = ∑ b_j l_j` with `b_j ∈ R'`, `l_j ∈ 𝓛`, and let `s : R' → R' →₀ R` be
`R`-linear coordinates of the projective module `R'` (`x = ∑_p s(x)(p) p`). For every `p` the
vector `v_p = ∑_j s(b_j)(p) l_j` lies in `𝓛`, and `d v_p` has `k`-th coordinate
`s(∑_j (d l_j k) b_j)(p) = s(d y δ_{ik})(p)`; so `v_p = c_p e_i` with `d c_p = s(d y)(p)`, and
`d y = ∑_p s(d y)(p) p = d ∑_p c_p p`.

Also here: a finitely generated submodule of `ι → K` has a common denominator
(`New.exists_denominator_of_fg`).
-/

namespace New

open Finset

variable {R R' K K' : Type*} [CommRing R] [CommRing R'] [Field K] [Field K']
  [Algebra R K] [Algebra R R'] [Algebra R' K'] [Algebra K K'] [Algebra R K']
  [IsScalarTower R K K'] [IsScalarTower R R' K'] {ι : Type*}

/-- **The coordinate lines of a lattice commute with a projective extension of the ring.** -/
theorem mem_span_of_single_mem_span [DecidableEq ι] [Module.Projective R R']
    (hR' : Function.Injective (algebraMap R' K')) (𝓛 : Submodule R (ι → K)) {d : R}
    (hd0 : algebraMap R K d ≠ 0)
    (hd : ∀ l ∈ 𝓛, ∀ k, ∃ r : R, algebraMap R K r = algebraMap R K d * l k) {i : ι} {y : K'}
    (hy : Pi.single i y ∈ Submodule.span R' ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' 𝓛)) :
    y ∈ Submodule.span R' (algebraMap K K' '' {c : K | Pi.single i c ∈ 𝓛}) := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := R')).1 inferInstance
  have hs' (x : R') : ((s x).sum fun p a ↦ a • p) = x := by
    have h := LinearMap.congr_fun hs x
    simpa [Finsupp.linearCombination_apply] using h
  obtain ⟨n, b, g, hg⟩ := Submodule.mem_span_set'.1 hy
  choose l hl𝓛 hl using fun j ↦ (g j).2
  choose r hr using fun j k ↦ hd (l j) (hl𝓛 j) k
  have hd0' : algebraMap R K' d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K K']
    exact (map_ne_zero _).2 hd0
  -- the coordinates of `d y e_i` in `R'`
  let Bk : ι → R' := fun k ↦ ∑ j, r j k • b j
  have hBk (k : ι) : algebraMap R' K' (Bk k) = algebraMap R K' d * (Pi.single i y : ι → K') k := by
    have h1 := congrFun hg k
    rw [← h1, Finset.sum_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : (g j : ι → K') k = algebraMap K K' (l j k) := (congrFun (hl j) k).symm
    rw [Pi.smul_apply, h2, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply R R' K', IsScalarTower.algebraMap_apply R K K', hr j k,
      map_mul, ← IsScalarTower.algebraMap_apply R K K']
    ring
  have hBk0 (k : ι) (hk : k ≠ i) : Bk k = 0 := by
    apply hR'
    rw [hBk k, Pi.single_eq_of_ne hk, mul_zero, map_zero]
  -- the vectors `v_p` of `𝓛`
  let v : R' → ι → K := fun p ↦ ∑ j, s (b j) p • l j
  have hv (p : R') : v p ∈ 𝓛 := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hl𝓛 j)
  have hvk (p : R') (k : ι) : algebraMap R K d * v p k = algebraMap R K (s (Bk k) p) := by
    have h1 : s (Bk k) p = ∑ j, r j k * s (b j) p := by
      simp only [Bk, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    rw [h1, map_sum]
    simp only [v, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hr j k]
    ring
  have hv_single (p : R') : v p = Pi.single i (v p i) := by
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk]
      have h1 := hvk p k
      rw [hBk0 k hk, map_zero, Finsupp.zero_apply, map_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left hd0
  have hc (p : R') : v p i ∈ {c : K | Pi.single i c ∈ 𝓛} := by
    change Pi.single i (v p i) ∈ 𝓛
    rw [← hv_single p]
    exact hv p
  -- `d y = d ∑_p c_p p`
  have hy_eq : y = ∑ p ∈ (s (Bk i)).support, algebraMap R' K' p * algebraMap K K' (v p i) := by
    apply mul_left_cancel₀ hd0'
    have h1 := hBk i
    rw [Pi.single_eq_same] at h1
    rw [← h1, Finset.mul_sum]
    conv_lhs => rw [← hs' (Bk i)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R R' K',
      IsScalarTower.algebraMap_apply R K K', ← hvk p i, map_mul,
      ← IsScalarTower.algebraMap_apply R K K']
    ring
  rw [hy_eq]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hc p, rfl⟩)

/-- **A finitely generated submodule of `ι → K` has a common denominator.** -/
theorem exists_denominator_of_fg [IsDomain R] [IsFractionRing R K] [Finite ι]
    (𝓛 : Submodule R (ι → K)) (h : 𝓛.FG) :
    ∃ d : R, algebraMap R K d ≠ 0 ∧
      ∀ l ∈ 𝓛, ∀ k, ∃ r : R, algebraMap R K r = algebraMap R K d * l k := by
  obtain ⟨T, rfl⟩ := h
  obtain ⟨⟨d, hdm⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun x : T × ι ↦ (x.1 : ι → K) x.2)
  refine ⟨d, (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hdm),
    fun l hl ↦ ?_⟩
  refine Submodule.span_induction (p := fun l _ ↦ ∀ k, ∃ r : R,
    algebraMap R K r = algebraMap R K d * l k) ?_ ?_ ?_ ?_ hl
  · intro x hx k
    obtain ⟨r, hr⟩ := hd (⟨x, hx⟩, k)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  · exact fun k ↦ ⟨0, by simp⟩
  · intro x x' _ _ hx hx' k
    obtain ⟨r, hr⟩ := hx k
    obtain ⟨r', hr'⟩ := hx' k
    exact ⟨r + r', by rw [map_add, hr, hr', Pi.add_apply, mul_add]⟩
  · intro a x _ hx k
    obtain ⟨r, hr⟩ := hx k
    exact ⟨a * r, by rw [map_mul, hr, Pi.smul_apply, Algebra.smul_def]; ring⟩

end New
