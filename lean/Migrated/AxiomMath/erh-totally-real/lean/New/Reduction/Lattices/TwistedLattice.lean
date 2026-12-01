import Lib.General.LinearAlgebra.GramDeterminant
import New.Reduction.Lattices.Colength
import New.Reduction.Lattices.Heights

/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.
* PR `#1401` (`global-volume-consumer-audit.md` §§2–4): `New.TwistedLattice.indexLe_of_modelField_extension`,
  `New.TwistedLattice.dvrLength_extension_invariant`,
  `New.TwistedLattice.indexLe_card_mul_of_dvrLength_extension` (model-field sufficient source &
  CRT DVR-length extension invariance `K₀ ≤ L_field`),
  `New.TwistedLattice.SignedIndexLe` & `New.TwistedLattice.covolume_add_signedGauge_index_nonneg`
  (Proposition 4.2 signed-gauge repair via rational clearing integer `T` cancelling `±2 n log T`),
  `New.TwistedLattice.minimal_consumer_bound_of_charge` /
  `New.TwistedLattice.minimal_consumer_bound_of_signedGauge` (exact minimal determinant consumer
  eq. (2) with no extra factor `2` on `b_volume`), and
  `New.TwistedLattice.isAlgebraic_coord_of_indexLe` / `New.exists_finite_symmetric_twist_table`.
* PR `#1426` (`physical-column-gauge-covariance.md` §§1–4, §6): `New.column_identity_of_common_scalar`,
  `New.scalar_transformation_rule`, `New.TwistedLattice.scaleLift` & transport lemmas
  (`scaleLift_indexLe_iff`, `scaleLift_covolumeLe_iff`, `scaleLift_auxiliary_mem`,
  `scaleLift_volume`, `scaleLift_volume_ratio`), `New.TwistedLattice.IndexLe.smul_of_integral`,
  `New.TwistedLattice.CovolumeLe.smul_pow_mean`, `New.common_scalar_ne_zero_of_span_and_injective`,
  and `New.twistDependent_proportionality_counterexample`.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev integers : ValuationSubring ℂ := (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- Let `ι` consist of the prime `l = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_l`. If `x`
divides `l ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ l ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

/-- The square matrix `u` over `𝒪_ι` carries the family `y` into `M` with loss `a`: the combinations
`∑ u_ik y_k` lie in `M`, and the valuation of `det u` at `ι` is at most `a`. -/
structure Carries {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ι.integers W]
    (u : Matrix S S ι.integers) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ l ^ (-a)`: the valuation of `det u` at `ι ∣ l` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

/-- Let `ι` consist of a prime `l` and an isomorphism `ℂ ≃ ℚ̄_l`, and let `𝒪_ι = ι.integers` be the
ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y` into `M` with loss `a` and `u'`
carries `y'` into `M` with loss `a'`, then the block diagonal matrix with blocks `u` and `u'`
carries the union of the two families into `M` with loss `a + a'`. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {u' : Matrix S' S' ι.integers}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.prime.prop.pos), MulMemClass.coe_mul,
      map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

/-- **Adjugate clearing (PR `#1401` `global-volume-consumer-audit.md` §4):**
if an integral matrix `u : Matrix S S ι.integers` carries `y` into `M`, then its integral adjugate
clears every individual vector: `u.det • y k ∈ M` for every `k : S`. -/
lemma Carries.det_smul_mem {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ι.integers W] {M : Submodule ι.integers W}
    {u : Matrix S S ι.integers} {y : S → W} {a : ℝ} (hu : ι.Carries u y M a) (k : S) :
    u.det • y k ∈ M := by
  have h_sum : ∑ i : S, u.adjugate k i • (∑ j : S, u i j • y j) = u.det • y k := by
    calc ∑ i : S, u.adjugate k i • (∑ j : S, u i j • y j)
        = ∑ j : S, (∑ i : S, u.adjugate k i * u i j) • y j := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = ∑ j : S, (u.adjugate * u) k j • y j := by
          simp only [Matrix.mul_apply]
      _ = ∑ j : S, (if k = j then u.det else 0) • y j := by
          simp only [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero]
      _ = u.det • y k := by simp
  rw [← h_sum]
  exact Submodule.sum_mem M fun i _ ↦ M.smul_mem (u.adjugate k i) (hu.sum_smul_mem i)

/-- **Uniform coordinate valuation bound via integral adjugate (PR `#1401`
`global-volume-consumer-audit.md` §4):**
if `u` carries `y` into `M` with loss `a` and a `ℂ`-linear functional `φ : W →ₗ[ℂ] ℂ` maps `M` into
`ι.integers`, then `‖ι.iso (φ (y k))‖ ≤ ι.prime ^ a` for every `k : S`. -/
lemma Carries.norm_coord_le {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S]
    [AddCommGroup W] [Module ℂ W] {M : Submodule ι.integers W}
    {u : Matrix S S ι.integers} {y : S → W} {a : ℝ} (hu : ι.Carries u y M a)
    (φ : W →ₗ[ℂ] ℂ) (hφ : ∀ w ∈ M, ‖ι.iso (φ w)‖ ≤ 1) (k : S) :
    ‖ι.iso (φ (y k))‖ ≤ ((ι.prime : ℕ) : ℝ) ^ a := by
  have h_det_mem : (u.det : ℂ) • y k ∈ M := hu.det_smul_mem k
  have h_le1 : ‖ι.iso (u.det : ℂ)‖ * ‖ι.iso (φ (y k))‖ ≤ 1 := by
    have h1 := hφ _ h_det_mem
    rwa [map_smul, smul_eq_mul, map_mul, norm_mul] at h1
  have hp_pos : (0 : ℝ) < (ι.prime : ℕ) := Nat.cast_pos.2 ι.prime.prop.pos
  have h_rpow_pos : (0 : ℝ) < ((ι.prime : ℕ) : ℝ) ^ (-a) := Real.rpow_pos_of_pos hp_pos (-a)
  have h_mul : ((ι.prime : ℕ) : ℝ) ^ (-a) * ‖ι.iso (φ (y k))‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu.le_norm_det (norm_nonneg _)).trans h_le1
  calc ‖ι.iso (φ (y k))‖
      = ((ι.prime : ℕ) : ℝ) ^ a * (((ι.prime : ℕ) : ℝ) ^ (-a) * ‖ι.iso (φ (y k))‖) := by
        rw [← mul_assoc, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ ((ι.prime : ℕ) : ℝ) ^ a * 1 :=
        mul_le_mul_of_nonneg_left h_mul (Real.rpow_nonneg hp_pos.le a)
    _ = ((ι.prime : ℕ) : ℝ) ^ a := mul_one _

end PrimePadicIso

/-- The automorphism `σ'` of `ℂ`, with `σ' z = conj (σ (conj z))`. -/
abbrev conjAut (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut

/-- A twisted lattice on `V`, with twists `ξ : T` and trivial twist `1`: linear maps `Θ_ξ` to inner
product spaces, in each of them a module of vectors integral at `ι`, such that, if `ξ` is allowed at
the prime of `ι`, products of vectors integral at `ῑ` with vectors integral at `ι` are integral at
`ι`, and coordinates for the trivial twist in which the inner product has a rational matrix. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- The inner product space for the twist `ξ`. -/
  Space : T → Type
  [normedAddCommGroup (ξ : T) : NormedAddCommGroup (Space ξ)]
  [innerProductSpace (ξ : T) : InnerProductSpace ℂ (Space ξ)]
  /-- The map `Θ_ξ`. -/
  lift (ξ : T) : V →ₗ[ℂ] Space ξ
  /-- The twist `ξ` is allowed at the prime `l`. -/
  IsAllowed : ℕ → T → Prop
  /-- The vectors for the twist `ξ` that are integral at `ι`. -/
  lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.integers (Space ξ)
  /-- For `ξ` allowed at the prime of `ι`, the product of a vector integral at `ῑ` and a vector
  integral at `ι` is integral at `ι`. -/
  norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) :
    ∀ φ ∈ lattice ξ ι.conj, ∀ φ' ∈ lattice ξ ι, ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1
  /-- The set of coordinates on the space for the trivial twist. -/
  Coord : Type
  [fintypeCoord : Fintype Coord]
  /-- The coordinates of a vector. -/
  coord : Space 1 →ₗ[ℂ] Coord → ℂ
  /-- The rational matrix of the inner product in these coordinates. -/
  gramMatrix : Matrix Coord Coord ℚ
  /-- The matrix defines an inner product on all coordinate vectors. -/
  posDef_gramMatrix : (gramMatrix.map (↑) : Matrix Coord Coord ℂ).PosDef
  /-- The inner product is the one induced from coordinate vectors. -/
  inner_eq (φ φ' : Space 1) : ⟪φ, φ'⟫_ℂ = star (coord φ) ⬝ᵥ gramMatrix.map (↑) *ᵥ coord φ'

namespace TwistedLattice

attribute [instance] normedAddCommGroup innerProductSpace fintypeCoord

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- The vectors of `V` that are integral at `ι ∣ l`: those `y` for which `Θ_ξ y` is integral at `ι`
for every twist `ξ` allowed at `l`. -/
def integralVectors (ι : PrimePadicIso) : Submodule ι.integers V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.integers)

lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- **Index over a number field (`sec:lattices`, roadmap §3.3).** The family `y` has index at most
`δ`: there exist a number field `F ⊆ ℂ` and numbers `e v ≥ 0` at the finite places of `F` with
`∑ ⟨e⟩_l log l ≤ δ` over every finite set of primes, such that for every `ι ∣ l` some matrix over
`𝒪_ι` carries the family into the vectors integral at `ι` with loss `e (ι.placeBelow F)`. The
matrix does not depend on the twist. -/
def IndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (e : FinPlace F → ℝ),
    (∀ v : FinPlace F, 0 ≤ e v) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove F l e * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso, ∃ u : Matrix S S ι.integers,
      ι.Carries u y (L.integralVectors ι) (e (ι.placeBelow F))

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨F, hF, e, he_nonneg, he_sum, hu⟩ := hy
  exact ⟨F, hF, e, he_nonneg, fun U hU ↦ (he_sum U hU).trans hδ, hu⟩

/-- Let `L` be a twisted lattice on `V`. The index does not depend on the numbering of the family:
if `y ∘ f` has index at most `δ` for a bijection `f`, then so has `y`. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨F, hF, e, he_nonneg, he_sum, h_carries⟩ := hy
  refine ⟨F, hF, e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Abstract-number-field colength criterion for `IndexLe`: works for ANY abstract number field `k`
equipped with a complex embedding `emb : k →+* ℂ` (transporting onto `emb.toRatAlgHom.fieldRange ⊆ ℂ`
while preserving `avgOverPrimesAbove`). -/
lemma indexLe_of_colengthDvd_of_emb {k : Type} [Field k] [NumberField k] (emb : k →+* ℂ) {n : ℕ}
    {y : Fin n → V} {δ : ℝ} {e : FinPlace k → ℝ}
    (he_nonneg : ∀ v : FinPlace k, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove k l e * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e (ι.placeBelowEmb emb) ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  let F : IntermediateField ℚ ℂ := emb.toRatAlgHom.fieldRange
  let eqv : k ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField emb.toRatAlgHom
  have : NumberField F := { to_finiteDimensional := eqv.toLinearEquiv.finiteDimensional }
  let eF : FinPlace F → ℝ := fun w ↦ e (FinPlace.comap eqv.toRingHom w)
  refine ⟨F, inferInstance, eF, fun w ↦ he_nonneg _, fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · have h_avg (l : ℕ) : avgOverPrimesAbove F l eF = avgOverPrimesAbove k l e :=
      avgOverPrimesAbove_comap eqv.toRingHom l e
    simpa only [h_avg] using he_sum U hU
  · obtain ⟨j, M, hj, hy, h_colength⟩ := h_local ι
    obtain ⟨u, hu_dvd, hu_mem⟩ := h_colength n y hy
    have h_pl : eF (ι.placeBelow F) = e (ι.placeBelowEmb emb) := by
      dsimp only [eF]
      congr 1
      rw [PrimePadicIso.placeBelow, PrimePadicIso.placeBelowEmb, ← placeOfEmb_comp]
      rfl
    set l : ℕ := (ι.prime : ℕ)
    refine ⟨u, ?_, hu_mem⟩
    rw [h_pl]
    calc (l : ℝ) ^ (-e (ι.placeBelowEmb emb)) ≤ (l : ℝ) ^ (-(j : ℝ)) :=
          rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)
      _ = ((l : ℝ) ^ j)⁻¹ := by rw [rpow_neg l.cast_nonneg, rpow_natCast]
      _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu_dvd

/-- **Model-field sufficient source & coefficient-field extension invariance (PR `#1401`
`global-volume-consumer-audit.md` §2).**
Fix a model number field `K₀ ⊆ ℂ` carrying a nonnegative normalized index profile
`e : FinPlace K₀ → ℝ` (`∑_{l ∈ U} avgOverPrimesAbove K₀ l e * log l ≤ δ` over every finite set of
primes `U`, e.g., `λ_w = length_{O_w}(M_w / S_w) / e_w` for `w ∣ N`).
For ANY finite extension `L_field / K₀` (`K₀ ≤ L_field` in `IntermediateField ℚ ℂ`, `[NumberField L_field]`):
1. Pulling `e` back to `L_field` (`e_L v := e (FinPlace.comap (inclusion hK₀L) v)`) preserves the
   normalized prime mean identically (`avgOverPrimesAbove L_field l e_L = avgOverPrimesAbove K₀ l e`).
2. If a finite family `y : Fin n → V` lies at every `ι` in an `𝒪_ι`-module `M` whose colength into
   `L.integralVectors ι` divides `l ^ j` with `j ≤ e_L (ι.placeBelow L_field)`, then
   `L.IndexLe y δ` with **zero loss from extending `K₀ → L_field`** and no dependence on `[L_field : ℚ]`. -/
lemma indexLe_of_modelField_extension (K₀ L_field : IntermediateField ℚ ℂ) [NumberField K₀]
    [NumberField L_field] (hK₀L : K₀ ≤ L_field) {n : ℕ} {y : Fin n → V} {δ : ℝ}
    {e : FinPlace K₀ → ℝ} (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove K₀ l e * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom (ι.placeBelow L_field)) ∧
      (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  let eL : FinPlace L_field → ℝ :=
    fun v ↦ e (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom v)
  refine indexLe_of_colengthDvd_of_emb L_field.val.toRingHom (e := eL)
    (fun _ ↦ he_nonneg _) (fun U hU ↦ ?_) (fun ι ↦ h_local ι)
  have h_avg (l : ℕ) : avgOverPrimesAbove L_field l eL = avgOverPrimesAbove K₀ l e :=
    avgOverPrimesAbove_comap (IntermediateField.inclusion hK₀L).toRingHom l e
  simpa only [h_avg] using he_sum U hU

/-- Place-indexed colength criterion over any number field `F ⊆ ℂ` (roadmap §3.3 & §3.5): if
`e : FinPlace F → ℝ` is nonnegative with `∑ ⟨e⟩_l log l ≤ δ` over every finite set of primes, and
at each `ι` the family `y` lies in an `𝒪_ι`-module `M` of colength dividing `l ^ j` with
`j ≤ e (ι.placeBelow F)`, then `L.IndexLe y δ`. Wired directly through
`indexLe_of_modelField_extension`. -/
lemma indexLe_of_colengthDvd_over (F : IntermediateField ℚ ℂ) [NumberField F] {n : ℕ}
    {y : Fin n → V} {δ : ℝ} {e : FinPlace F → ℝ}
    (he_nonneg : ∀ v : FinPlace F, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove F l e * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e (ι.placeBelow F) ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ :=
  indexLe_of_modelField_extension F F le_rfl he_nonneg he_sum fun ι ↦ by
    simpa only [PrimePadicIso.comap_placeBelow] using h_local ι

/-- Let `L` be a twisted lattice on `V`, and let `e l ≥ 0` with `∑ e l log l ≤ δ` over every finite
set of primes. Suppose that for every prime `l` and every `ι ∣ l` (so `l = ι.prime`) the family `y`
lies in an `𝒪_ι`-module `M` all of whose finite families are taken into the vectors integral at `ι`
by matrices with determinant dividing `l ^ j` (`New.ColengthDvd`), where `j ≤ e l`. Then `y` has
index at most `δ` (`IndexLe`). -/
lemma indexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ} {e : ℕ → ℝ}
    (he_nonneg : ∀ l : ℕ, 0 ≤ e l)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e ι.prime ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  let f : FinPlace (⊥ : IntermediateField ℚ ℂ) → ℝ :=
    fun v ↦ e (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)))
  refine indexLe_of_colengthDvd_over (⊥ : IntermediateField ℚ ℂ) (e := f) (fun _ ↦ he_nonneg _)
    (fun U hU ↦ ?_) (fun ι ↦ ?_)
  · have h_avg (l : ℕ) (hl : l.Prime) :
        avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l f = e l := by
      have h_congr :
          avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l f =
            avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l (fun _ ↦ e l) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        dsimp only [f]
        rw [absNorm_comap_of_mem_finPlacesAbove hl hv]
      rw [h_congr, avgOverPrimesAbove_const _ hl]
    rw [sum_congr rfl fun l hl ↦ by rw [h_avg l (hU l hl)]]
    exact he_sum U hU
  · have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    have h_eq : f (ι.placeBelow ⊥) = e ι.prime := by
      dsimp only [f]
      rw [PrimePadicIso.placeBelow, absNorm_comap_placeOfEmb]
    rw [h_eq]
    exact h_local ι

/-- Let `L` be a twisted lattice on `V`. If two families have index at most `δ` and `δ'`, then their
union `Sum.elim y y'` has index at most `δ + δ'`. -/
lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  -- Pass to the compositum `F₁ ⊔ F₂`, add the pulled-back place exponents, and put the two matrices
  -- in diagonal blocks.
  obtain ⟨F₁, hF₁, e₁, he₁_nonneg, he₁_sum, h_carries₁⟩ := hy
  obtain ⟨F₂, hF₂, e₂, he₂_nonneg, he₂_sum, h_carries₂⟩ := hy'
  let F : IntermediateField ℚ ℂ := F₁ ⊔ F₂
  have : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₁ F₂ }
  let e₁' : FinPlace F → ℝ :=
    fun w ↦ e₁ (FinPlace.comap (IntermediateField.inclusion le_sup_left).toRingHom w)
  let e₂' : FinPlace F → ℝ :=
    fun w ↦ e₂ (FinPlace.comap (IntermediateField.inclusion le_sup_right).toRingHom w)
  refine ⟨F, inferInstance, e₁' + e₂', fun w ↦ add_nonneg (he₁_nonneg _) (he₂_nonneg _),
    fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simp only [avgOverPrimesAbove_add, e₁', e₂', avgOverPrimesAbove_comap, add_mul, sum_add_distrib]
    exact add_le_add (he₁_sum U hU) (he₂_sum U hU)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries₁ ι, h_carries₂ ι
    have h1 : e₁' (ι.placeBelow F) = e₁ (ι.placeBelow F₁) :=
      congrArg e₁ (ι.comap_placeBelow (le_sup_left : F₁ ≤ F))
    have h2 : e₂' (ι.placeBelow F) = e₂ (ι.placeBelow F₂) :=
      congrArg e₂ (ι.comap_placeBelow (le_sup_right : F₂ ≤ F))
    refine ⟨fromBlocks u 0 0 u', ?_⟩
    rw [Pi.add_apply, h1, h2]
    exact hu.fromBlocks hu'

/-- Let `t` be a finite set of indices, and suppose that for each `s ∈ t` every finite family in the
set `A s ⊆ V` has index at most `δ`. Then a finite family `y` with all its members in the union of
these sets has index at most `#t δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
    exact ⟨⊥, inferInstance, 0, fun _ ↦ le_rfl,
      fun U _ ↦ by simp [avgOverPrimesAbove], fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    -- Split the family into the members of `A s` and the rest.
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

/-- **Finite translate-set index over any extension `L_field / K₀` of a model field (PR `#1401`
`global-volume-consumer-audit.md` §2):**
for a finite translate set `J : Finset κ` and model-field normalized index profile
`e : FinPlace K₀ → ℝ` (`∑_{l ∈ U} avgOverPrimesAbove K₀ l e * log l ≤ δ`), any finite family
`y : S → V` lying in `⋃ s ∈ J, A s` where each `A s` has local colengths bounded by the pulled-back
profile on `L_field ≥ K₀` satisfies `L.IndexLe y (#J * δ)`, with zero loss from `K₀ ≤ L_field`. -/
lemma indexLe_card_mul_of_modelField_extension (K₀ L_field : IntermediateField ℚ ℂ) [NumberField K₀]
    [NumberField L_field] (hK₀L : K₀ ≤ L_field) {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V}
    (J : Finset κ) {e : FinPlace K₀ → ℝ} (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove K₀ l e * log l ≤ δ)
    (hA : ∀ s ∈ J, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) →
      ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
        j ≤ e (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom (ι.placeBelow L_field)) ∧
        (∀ i : Fin n, z i ∈ M) ∧ ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j))
    (hy : ∀ i : S, ∃ s ∈ J, y i ∈ A s) :
    L.IndexLe y (#J * δ) :=
  indexLe_card_mul J (fun s hs _ _ hz ↦
    indexLe_of_modelField_extension K₀ L_field hK₀L he_nonneg he_sum (hA s hs _ _ hz)) hy

/-- **CRT DVR-length normalization identity (PR `#1401` `global-volume-consumer-audit.md` §2):**
for any number field `K`, any prime `N`, and local DVR lengths `ℓ : FinPlace K → ℝ`, the
embedding-weighted average `avgOverPrimesAbove K N (fun w ↦ ℓ w / e_w)` cancels the ramification
index `e_w = w.asIdeal.ramificationIdx ℤ` identically, matching
`log[M : S] / [K : ℚ] = ∑_{w ∣ N} (f_w / [K : ℚ]) * ℓ_w * log N`. -/
lemma avgOverPrimesAbove_div_ramificationIdx (K : Type) [Field K] [NumberField K] (N : ℕ)
    (ℓ : FinPlace K → ℝ) :
    avgOverPrimesAbove K N (fun w ↦ ℓ w / (w.asIdeal.ramificationIdx ℤ : ℝ)) * log N =
      (∑ w ∈ finPlacesAbove K N, (w.asIdeal.inertiaDeg ℤ : ℝ) / finrank ℚ K * ℓ w) * log N := by
  congr 1
  unfold avgOverPrimesAbove
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have he_ne : (w.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (w.asIdeal.ramificationIdx_pos ℤ).ne'
  simp only [FinPlace.localDeg, Nat.cast_mul]
  field_simp [he_ne]

/-- **Extension invariance of CRT normalized DVR-length index (PR `#1401`
`global-volume-consumer-audit.md` §2):**
under any finite extension `L_field / K₀` (`K₀ ≤ L_field` in `IntermediateField ℚ ℂ`), scaling the
local DVR length at `v ∣ w` by the relative ramification index `e_v / e_w` preserves the normalized
CRT index `∑_{w ∣ N} (f_w / [K : ℚ]) * ℓ_w * log N` identically:
`log[M_L : S_L] / [L_field : ℚ] = log[M : S] / [K₀ : ℚ]`. -/
lemma dvrLength_extension_invariant (K₀ L_field : IntermediateField ℚ ℂ) [NumberField K₀]
    [NumberField L_field] (hK₀L : K₀ ≤ L_field) (N : ℕ) (ℓ : FinPlace K₀ → ℝ) :
    let ℓ_L : FinPlace L_field → ℝ := fun v ↦
      (v.asIdeal.ramificationIdx ℤ : ℝ) /
        ((FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom v).asIdeal.ramificationIdx ℤ : ℝ) *
        ℓ (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom v)
    (∑ v ∈ finPlacesAbove L_field N, (v.asIdeal.inertiaDeg ℤ : ℝ) / finrank ℚ L_field * ℓ_L v) *
        log N =
      (∑ w ∈ finPlacesAbove K₀ N, (w.asIdeal.inertiaDeg ℤ : ℝ) / finrank ℚ K₀ * ℓ w) * log N := by
  intro ℓ_L
  rw [← avgOverPrimesAbove_div_ramificationIdx L_field N ℓ_L,
    ← avgOverPrimesAbove_div_ramificationIdx K₀ N ℓ]
  congr 1
  have h_eq : (fun v : FinPlace L_field ↦ ℓ_L v / (v.asIdeal.ramificationIdx ℤ : ℝ)) =
      fun v ↦ ℓ (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom v) /
        ((FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom v).asIdeal.ramificationIdx ℤ : ℝ) := by
    funext v
    have he_ne : (v.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (v.asIdeal.ramificationIdx_pos ℤ).ne'
    dsimp only [ℓ_L]
    field_simp [he_ne]
  rw [h_eq]
  exact avgOverPrimesAbove_comap (IntermediateField.inclusion hK₀L).toRingHom N
    (fun w ↦ ℓ w / (w.asIdeal.ramificationIdx ℤ : ℝ))

/-- **Model-field DVR-length sufficient-source index bound over any extension `L_field / K₀`
(PR `#1401` `global-volume-consumer-audit.md` §2):**
for a prime `N`, a model field `K₀ ⊆ L_field`, nonnegative local DVR lengths `ℓ : FinPlace K₀ → ℝ`
with `(∑ w ∈ finPlacesAbove K₀ N, (f_w / [K₀ : ℚ]) * ℓ w) * log N ≤ δ`, and a finite translate set
`J`: if over `L_field` every finite family in `A s` (`s ∈ J`) has colength dividing `N ^ j` with
`j ≤ ℓ (comap v) / e_{comap v}` above `N` and `j = 0` away from `N`, then `L.IndexLe y (#J * δ)`. -/
lemma indexLe_card_mul_of_dvrLength_extension (K₀ L_field : IntermediateField ℚ ℂ) [NumberField K₀]
    [NumberField L_field] (hK₀L : K₀ ≤ L_field) {N : ℕ} (hN : N.Prime) {y : S → V} {δ : ℝ}
    (hδ_nn : 0 ≤ δ) {κ : Type} {A : κ → Set V} (J : Finset κ) {ℓ : FinPlace K₀ → ℝ}
    (hℓ_nn : ∀ w : FinPlace K₀, 0 ≤ ℓ w)
    (hℓ_sum : (∑ w ∈ finPlacesAbove K₀ N, (w.asIdeal.inertiaDeg ℤ : ℝ) / finrank ℚ K₀ * ℓ w) *
      log N ≤ δ)
    (hA : ∀ s ∈ J, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) →
      ∀ ι : PrimePadicIso,
        ((ι.prime : ℕ) = N → ∃ (j : ℕ) (M : Submodule ι.integers V),
          j ≤ ℓ (FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom (ι.placeBelow L_field)) /
            ((FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom
              (ι.placeBelow L_field)).asIdeal.ramificationIdx ℤ : ℝ) ∧
          (∀ i : Fin n, z i ∈ M) ∧ ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) ∧
        ((ι.prime : ℕ) ≠ N → ∀ i : Fin n, z i ∈ L.integralVectors ι))
    (hy : ∀ i : S, ∃ s ∈ J, y i ∈ A s) :
    L.IndexLe y (#J * δ) := by
  classical
  let e : FinPlace K₀ → ℝ := fun w ↦
    if Ideal.absNorm (w.asIdeal.comap (algebraMap ℤ _)) = N then
      ℓ w / (w.asIdeal.ramificationIdx ℤ : ℝ)
    else 0
  have he_nn (w : FinPlace K₀) : 0 ≤ e w := by
    dsimp only [e]
    split_ifs
    · exact div_nonneg (hℓ_nn w) (Nat.cast_nonneg _)
    · exact le_rfl
  refine indexLe_card_mul_of_modelField_extension K₀ L_field hK₀L J (e := e) he_nn (fun U hU ↦ ?_)
    (fun s hs n z hz ι ↦ ?_) hy
  · have h_avg_eq (l : ℕ) (hl : l ∈ U) :
        avgOverPrimesAbove K₀ l e * log l =
          if l = N then
            (∑ w ∈ finPlacesAbove K₀ N, (w.asIdeal.inertiaDeg ℤ : ℝ) / finrank ℚ K₀ * ℓ w) * log N
          else 0 := by
      by_cases h_eq : l = N
      · subst h_eq
        rw [ite_eq_left rfl, ← avgOverPrimesAbove_div_ramificationIdx K₀ l ℓ]
        congr 1
        unfold avgOverPrimesAbove
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have h_abs := absNorm_comap_of_mem_finPlacesAbove hN hw
        dsimp only [e]
        rw [h_abs, ite_eq_left rfl]
      · rw [ite_eq_right h_eq]
        have h_z : avgOverPrimesAbove K₀ l e = 0 := by
          unfold avgOverPrimesAbove
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have h_abs := absNorm_comap_of_mem_finPlacesAbove (hU l hl) hw
          dsimp only [e]
          rw [h_abs, ite_eq_right h_eq, mul_zero]
        rw [h_z, zero_mul]
    rw [Finset.sum_congr rfl h_avg_eq, Finset.sum_ite_eq' U N]
    split_ifs
    · exact hℓ_sum
    · exact hδ_nn
  · have h_abs : Ideal.absNorm ((FinPlace.comap (IntermediateField.inclusion hK₀L).toRingHom
        (ι.placeBelow L_field)).asIdeal.comap (algebraMap ℤ _)) = ι.prime := by
      have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      rw [PrimePadicIso.comap_placeBelow]
      exact absNorm_comap_placeOfEmb (ι.emb K₀)
    by_cases h_eq : (ι.prime : ℕ) = N
    · obtain ⟨j, M, hj, hzM, hcol⟩ := (hA s hs n z hz ι).1 h_eq
      refine ⟨j, M, ?_, hzM, hcol⟩
      dsimp only [e]
      rwa [h_abs, ite_eq_left h_eq]
    · refine ⟨0, L.integralVectors ι, ?_, (hA s hs n z hz ι).2 h_eq, .of_le le_rfl⟩
      simpa using he_nn _

/-- **Algebraicity of twisted coordinates from a finite all-twist index certificate (PR `#1401`
`global-volume-consumer-audit.md` §4, paragraph 3):**
if `L.IndexLe y δ` holds, `ξ` is allowed at a comparison prime `l`, and `φ : L.Space ξ →ₗ[ℂ] ℂ`
maps `L.lattice ξ ι` into `ι.integers` at every reading `ι ∣ l`, then every coordinate
`φ (L.lift ξ (y k))` is algebraic over `ℚ` (via integral adjugate clearing + all-readings
boundedness `HeightLe.isAlgebraic_of_placeBelow_le`). -/
theorem isAlgebraic_coord_of_indexLe {y : S → V} {δ : ℝ} (hδ : L.IndexLe y δ)
    {l : ℕ} [hl : Fact l.Prime] {ξ : T} (hξ : L.IsAllowed l ξ)
    (φ : L.Space ξ →ₗ[ℂ] ℂ)
    (hφ : ∀ (ι : ℂ ≃+* PadicAlgCl l) (w : L.Space ξ),
      w ∈ L.lattice ξ ⟨⟨l, hl.out⟩, ι⟩ → ‖ι (φ w)‖ ≤ 1)
    (k : S) :
    IsAlgebraic ℚ (φ (L.lift ξ (y k))) := by
  obtain ⟨F, hF, e, -, -, h_carries⟩ := hδ
  refine HeightLe.isAlgebraic_of_placeBelow_le (F := F) (h := fun v ↦ e v * Real.log l) l fun ι ↦ ?_
  let ι' : PrimePadicIso := ⟨⟨l, hl.out⟩, ι⟩
  obtain ⟨u, hu⟩ := h_carries ι'
  have h_bound := hu.norm_coord_le (φ.comp (L.lift ξ))
    (fun w hw ↦ hφ ι (L.lift ξ w) (mem_integralVectors.1 hw ξ hξ)) k
  have h_rpow : ((l : ℝ) ^ e (ι'.placeBelow F)) = exp (e (ι'.placeBelow F) * Real.log l) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.2 hl.out.pos), mul_comm]
  exact h_bound.trans_eq h_rpow

/-- **Finite symmetric twist selection at denominator primes (PR `#1401`
`global-volume-consumer-audit.md` §4, paragraph 2):**
given a number field `F ⊆ ℂ`, a finite set `S_primes` of denominator primes, an involution
`sym : T → T` preserving `L.IsAllowed`, a combined score `score : T → PrimePadicIso → ℝ` factoring
through `ι.placeBelow F`, and thresholds `thresh : FinPlace F → ℝ` (which may vary across places
over the same prime): if every `ι` with `ι.prime ∈ S_primes` has an allowed twist `ξ` meeting
`score ξ ι ≤ thresh (ι.placeBelow F)`, then there is ONE finite symmetric table `tbl : Finset T`
(`∀ ξ ∈ tbl, sym ξ ∈ tbl`) such that for every `ι` with `ι.prime ∈ S_primes`, minimizing `score · ι`
over the nonempty set `{ξ ∈ tbl | L.IsAllowed ι.prime ξ}` still meets `thresh (ι.placeBelow F)`. -/
theorem exists_finite_symmetric_twist_table (F : IntermediateField ℚ ℂ) [NumberField F]
    (S_primes : Finset ℕ) (hS_prime : ∀ l ∈ S_primes, l.Prime)
    (sym : T → T) (hsym_invol : ∀ ξ, sym (sym ξ) = ξ)
    (score : T → PrimePadicIso → ℝ)
    (hscore_F : ∀ ξ ι₁ ι₂, ι₁.placeBelow F = ι₂.placeBelow F → score ξ ι₁ = score ξ ι₂)
    (thresh : FinPlace F → ℝ)
    (h_exist : ∀ ι : PrimePadicIso, (ι.prime : ℕ) ∈ S_primes →
      ∃ ξ : T, L.IsAllowed ι.prime ξ ∧ score ξ ι ≤ thresh (ι.placeBelow F)) :
    ∃ tbl : Finset T,
      (∀ ξ ∈ tbl, sym ξ ∈ tbl) ∧
      ∀ ι : PrimePadicIso, (ι.prime : ℕ) ∈ S_primes →
        ∃ ξ ∈ tbl, L.IsAllowed ι.prime ξ ∧
          (∀ ξ' ∈ tbl, L.IsAllowed ι.prime ξ' → score ξ ι ≤ score ξ' ι) ∧
          score ξ ι ≤ thresh (ι.placeBelow F) := by
  classical
  -- For every prime `l ∈ S_primes` and every finite place `v ∈ finPlacesAbove F l`, pick a witness
  -- twist `ξ_v` if `v` is realized as `ι.placeBelow F` for some `ι ∣ l`.
  let P_all : Finset (FinPlace F) := S_primes.biUnion fun l ↦ finPlacesAbove F l
  let pick (v : FinPlace F) : Finset T :=
    if h : ∃ (ι : PrimePadicIso), (ι.prime : ℕ) ∈ S_primes ∧ ι.placeBelow F = v then
      let ξ := (h_exist h.choose h.choose_spec.1).choose
      {ξ, sym ξ}
    else ∅
  let tbl : Finset T := P_all.biUnion pick
  refine ⟨tbl, fun ξ hξ ↦ ?_, fun ι hιS ↦ ?_⟩
  · obtain ⟨v, hvP, hv_mem⟩ := Finset.mem_biUnion.1 hξ
    refine Finset.mem_biUnion.2 ⟨v, hvP, ?_⟩
    dsimp only [pick] at hv_mem ⊢
    split_ifs at hv_mem ⊢ with h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem ⊢
      rcases hv_mem with rfl | rfl
      · exact .inr rfl
      · exact .inl (hsym_invol _)
    · exact (Finset.notMem_empty _ hv_mem).elim
  · have h_v_mem : ι.placeBelow F ∈ P_all := by
      refine Finset.mem_biUnion.2 ⟨ι.prime, hιS, ?_⟩
      rw [mem_finPlacesAbove_iff (hS_prime ι.prime hιS)]
      have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      exact natCast_mem_placeOfEmb (σ := (ι.emb F).toRingHom)
    have h_ex_v : ∃ ι' : PrimePadicIso, (ι'.prime : ℕ) ∈ S_primes ∧
        ι'.placeBelow F = ι.placeBelow F := ⟨ι, hιS, rfl⟩
    let ι₀ : PrimePadicIso := h_ex_v.choose
    have hι₀_S : (ι₀.prime : ℕ) ∈ S_primes := h_ex_v.choose_spec.1
    have hι₀_pl : ι₀.placeBelow F = ι.placeBelow F := h_ex_v.choose_spec.2
    have h_prime_eq : (ι₀.prime : ℕ) = (ι.prime : ℕ) := by
      have : Fact (ι₀.prime : ℕ).Prime := ⟨ι₀.prime.prop⟩
      have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      have h1 := absNorm_comap_placeOfEmb (ι₀.emb F)
      have h2 := absNorm_comap_placeOfEmb (ι.emb F)
      change Ideal.absNorm ((ι₀.placeBelow F).asIdeal.comap (algebraMap ℤ _)) = ι₀.prime at h1
      change Ideal.absNorm ((ι.placeBelow F).asIdeal.comap (algebraMap ℤ _)) = ι.prime at h2
      rw [← h1, hι₀_pl, h2]
    let ξ₀ : T := (h_exist ι₀ hι₀_S).choose
    have hξ₀_spec := (h_exist ι₀ hι₀_S).choose_spec
    have hξ₀_tbl : ξ₀ ∈ tbl := by
      refine Finset.mem_biUnion.2 ⟨ι.placeBelow F, h_v_mem, ?_⟩
      dsimp only [pick]
      rw [dite_eq_left h_ex_v]
      exact Finset.mem_insert_self _ _
    have hξ₀_all : L.IsAllowed ι.prime ξ₀ := by rw [← h_prime_eq]; exact hξ₀_spec.1
    have hξ₀_score : score ξ₀ ι ≤ thresh (ι.placeBelow F) := by
      rw [← hscore_F ξ₀ ι₀ ι hι₀_pl, ← hι₀_pl]
      exact hξ₀_spec.2
    let cand : Finset T := tbl.filter fun ξ' ↦ L.IsAllowed ι.prime ξ'
    have hcand_ne : cand.Nonempty := ⟨ξ₀, Finset.mem_filter.2 ⟨hξ₀_tbl, hξ₀_all⟩⟩
    obtain ⟨ξ, hξ_mem, hξ_min⟩ := Finset.exists_min_image cand (fun ξ' ↦ score ξ' ι) hcand_ne
    obtain ⟨hξ_tbl, hξ_all⟩ := Finset.mem_filter.1 hξ_mem
    refine ⟨ξ, hξ_tbl, hξ_all, fun ξ' hξ'_tbl hξ'_all ↦
      hξ_min ξ' (Finset.mem_filter.2 ⟨hξ'_tbl, hξ'_all⟩), ?_⟩
    exact (hξ_min ξ₀ (Finset.mem_filter.2 ⟨hξ₀_tbl, hξ₀_all⟩)).trans hξ₀_score

/-- **Integral content scaling preserves `IndexLe` (PR `#1426` `physical-column-gauge-covariance.md`
§4):** if a scalar `c_S : ℂ` is integral at every `ι : PrimePadicIso` (`‖ι.iso c_S‖ ≤ 1`), then
scaling a family `y` by `c_S` incurs zero index penalty (`L.IndexLe y δ → L.IndexLe (c_S • y) δ`). -/
lemma IndexLe.smul_of_integral {y : S → V} {δ : ℝ} (hy : L.IndexLe y δ) {c_S : ℂ}
    (hc_int : ∀ ι : PrimePadicIso, ‖ι.iso c_S‖ ≤ 1) :
    L.IndexLe (fun i : S ↦ c_S • y i) δ := by
  obtain ⟨F, hF, e, he_nn, he_sum, h_carries⟩ := hy
  refine ⟨F, hF, e, he_nn, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  have hc_mem : c_S ∈ ι.integers := by
    change ‖ι.place.ιₚ c_S‖ ≤ 1
    rw [ι.norm_place]
    exact hc_int ι
  refine ⟨u, hu.le_norm_det, fun i ↦ ?_⟩
  have h_eq : ∑ k : S, u i k • (c_S • y k) = (⟨c_S, hc_mem⟩ : ι.integers) • ∑ k : S, u i k • y k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (u i k : ℂ) • (c_S • y k) = c_S • ((u i k : ℂ) • y k)
    rw [smul_smul, smul_smul, mul_comm]
  rw [h_eq]
  exact (L.integralVectors ι).smul_mem ⟨c_S, hc_mem⟩ (hu.sum_smul_mem i)

/-- **Signed-gauge index bound (PR `#1401` `global-volume-consumer-audit.md` §4, Proposition 4.2).**
A family `y : Fin n → V` has residual index `δ'`, signed local gauge shift `ϖ : FinPlace F → ℝ`
supported on a finite set `S_primes` of primes, and signed gauge charge
`Δ_ϖ ≥ ∑ l ∈ S_primes, avgOverPrimesAbove F l ϖ * log l`: for every `ι ∣ l` there exist a scalar
`ϖ_ι : ℂ` with `‖ι.iso ϖ_ι‖ = l ^ (-ϖ (ι.placeBelow F))` and an integral matrix
`u' : Matrix (Fin n) (Fin n) ι.integers` carrying `ϖ_ι • y` into `L.integralVectors ι` with
loss `e' (ι.placeBelow F)` (where `e' ≥ 0` has prime-sum at most `δ'`).
Note that `ϖ v` may be negative; Proposition 4.2 clears all negative shifts by a single rational
integer `T`, whose `± 2 n log T` contributions cancel between covolume and index. -/
def SignedIndexLe {n : ℕ} (y : Fin n → V) (δ' Δ_ϖ : ℝ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
    (S_primes : Finset ℕ) (_ : ∀ l ∈ S_primes, l.Prime)
    (e' ϖ : FinPlace F → ℝ),
    (∀ v : FinPlace F, 0 ≤ e' v) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, avgOverPrimesAbove F l e' * log l ≤ δ') ∧
    (∀ v : FinPlace F, Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)) ∉ S_primes → ϖ v = 0) ∧
    ∑ l ∈ S_primes, avgOverPrimesAbove F l ϖ * log l ≤ Δ_ϖ ∧
    ∀ ι : PrimePadicIso, ∃ (ϖ_ι : ℂ) (u' : Matrix (Fin n) (Fin n) ι.integers),
      ‖ι.iso ϖ_ι‖ = ((ι.prime : ℕ) : ℝ) ^ (-ϖ (ι.placeBelow F)) ∧
      ι.Carries u' (fun k ↦ ϖ_ι • y k) (L.integralVectors ι) (e' (ι.placeBelow F))

/-- Every ordinary `IndexLe y δ` is a `SignedIndexLe y δ 0` (trivial gauge shift `ϖ = 0`). -/
lemma IndexLe.toSignedIndexLe {n : ℕ} {y : Fin n → V} {δ : ℝ} (hy : L.IndexLe y δ) :
    L.SignedIndexLe y δ 0 := by
  obtain ⟨F, hF, e, he_nn, he_sum, hu⟩ := hy
  refine ⟨F, hF, ∅, by simp, e, 0, he_nn, he_sum, fun _ _ ↦ rfl, by simp, fun ι ↦ ?_⟩
  obtain ⟨u, h_car⟩ := hu ι
  exact ⟨1, u, by simp, by simpa using h_car⟩

end Index

section FormGram

variable {I S S' : Type} [Fintype I] (G : Matrix I I ℂ) (v : S → I → ℂ) (w : S' → I → ℂ)

/-- The upper left block of the Gram matrix of the union of `v` and `w` is the Gram matrix
of `v`. -/
lemma toBlocks₁₁_formGram_sumElim : (formGram G (Sum.elim v w)).toBlocks₁₁ = formGram G v := rfl

/-- The lower right block of the Gram matrix of the union of `v` and `w` is the Gram matrix
of `w`. -/
lemma toBlocks₂₂_formGram_sumElim : (formGram G (Sum.elim v w)).toBlocks₂₂ = formGram G w := rfl

end FormGram

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

/-- The coordinates of `σ Θ₁ y`: those of `Θ₁ y`, with `σ` applied to each of them. -/
def conjCoord (σ : ℂ ≃+* ℂ) (y : V) : L.Coord → ℂ := σ ∘ L.coord (L.lift 1 y)

/-- The number `‖Θ₁ y‖_σ² = ⟨σ Θ₁ y, σ Θ₁ y⟩`, with the product given by the rational matrix
`L.gramMatrix` on coordinate vectors. -/
def normSqAt (y : V) (σ : ℂ ≃+* ℂ) : ℝ :=
  (star (L.conjCoord σ y) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ y).re

/-- The family `y` has covolume at most `c` (in mean over complex embeddings of a number field
`F ⊆ ℂ`, matching R9 / Stage-2 averaged Colmez): there exist a number field `F ⊆ ℂ` and
`a : (F →ₐ[ℚ] ℂ) → ℝ` with `avgOverComplexEmbs F a ≤ c` such that for every automorphism `σ` of `ℂ`,
the determinant of the products `⟨σ Θ₁ y_i, σ Θ₁ y_k⟩` has absolute value at most `exp (a (σ|_F))`. -/
def CovolumeLe (y : S → V) (c : ℝ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ),
    avgOverComplexEmbs F a ≤ c ∧
    ∀ σ : ℂ ≃+* ℂ, ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖ ≤
      exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)

variable {L}

/-- Since the Gram matrix `L.gramMatrix` is rational, `σ ⟪Θ₁ v, Θ₁ w⟫ = ⟨σ' Θ₁ v, σ Θ₁ w⟩`, where
`Θ₁ = L.lift 1` and `σ' = conjAut σ`, with `σ' z = conj (σ (conj z))`; the right side pairs the
coordinate vectors `L.conjCoord` by the Gram matrix. -/
lemma map_inner_lift_one (σ : ℂ ≃+* ℂ) (v w : V) :
    σ ⟪L.lift 1 v, L.lift 1 w⟫_ℂ =
      star (L.conjCoord (conjAut σ) v) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ w := by
  simp [conjCoord, inner_eq, dotProduct, mulVec]

/-- **Gram determinants, conjugates (mean over embeddings).** If `y` has covolume at most `c`
(`CovolumeLe`), then `Gram(1) = det ⟨Θ₁ y_i, Θ₁ y_k⟩` admits a number field `F' ⊆ ℂ` and embedding
bounds `a' : (F' →ₐ[ℚ] ℂ) → ℝ` with `avgOverComplexEmbs F' a' ≤ c` and `‖σ Gram(1)‖ ≤ exp (a' (σ|_F'))`
for every automorphism `σ` of `ℂ`. -/
lemma CovolumeLe.exists_mean_norm_map_det_gram_le {y : S → V} {c : ℝ} (hy : L.CovolumeLe y c) :
    ∃ (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (a' : (F' →ₐ[ℚ] ℂ) → ℝ),
      avgOverComplexEmbs F' a' ≤ c ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤
        exp (a' (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom) := by
  obtain ⟨F, hF, a, ha_mean, ha⟩ := hy
  let F' : IntermediateField ℚ ℂ := conjClosure F
  let aF' : (F' →ₐ[ℚ] ℂ) → ℝ := fun φ ↦ a (φ.comp (IntermediateField.inclusion (le_conjClosure F)))
  let a' : (F' →ₐ[ℚ] ℂ) → ℝ := fun φ ↦
    (aF' (complexConjRatEquiv.toAlgHom.comp (φ.comp (conjClosureEquiv F).toAlgHom)) + aF' φ) / 2
  refine ⟨F', inferInstance, a', ?_, fun σ ↦ ?_⟩
  · have h_avg : avgOverComplexEmbs F' aF' = avgOverComplexEmbs F a :=
      avgOverComplexEmbs_comap (le_conjClosure F) a
    have h_conj : avgOverComplexEmbs F'
        (fun φ ↦ aF' (complexConjRatEquiv.toAlgHom.comp (φ.comp (conjClosureEquiv F).toAlgHom))) =
        avgOverComplexEmbs F' aF' :=
      avgOverComplexEmbs_conjClosure F aF'
    let aF'_conj : (F' →ₐ[ℚ] ℂ) → ℝ :=
      fun ψ ↦ aF' (complexConjRatEquiv.toAlgHom.comp (ψ.comp (conjClosureEquiv F).toAlgHom))
    have h_eq : a' = fun φ ↦ (2 : ℝ)⁻¹ * (aF'_conj + aF') φ :=
      funext fun φ ↦ by simp only [a', aF'_conj, Pi.add_apply, div_eq_inv_mul]
    rw [h_eq, avgOverComplexEmbs_const_mul, avgOverComplexEmbs_add, h_conj, h_avg]
    linarith
  · let G : Matrix L.Coord L.Coord ℂ := L.gramMatrix.map (↑)
    let v : S → L.Coord → ℂ := L.conjCoord (conjAut σ) ∘ y
    let w : S → L.Coord → ℂ := L.conjCoord σ ∘ y
    have h_pair :
        σ (gram ℂ (L.lift 1 ∘ y)).det = (of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det := by
      rw [σ.map_det]
      exact congrArg det (Matrix.ext fun i k ↦ map_inner_lift_one σ (y i) (y k))
    have h_conj_emb :
        ((conjAut σ).toRingHom.comp F.val.toRingHom).toRatAlgHom =
          (complexConjRatEquiv.toAlgHom.comp
            (((σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom).comp (conjClosureEquiv F).toAlgHom)).comp
            (IntermediateField.inclusion (le_conjClosure F)) :=
      AlgHom.ext fun x ↦ by
        change star (σ (star (x : ℂ))) = star (σ (star (x : ℂ)))
        rfl
    have h_id_emb :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom =
          ((σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom).comp
            (IntermediateField.inclusion (le_conjClosure F)) :=
      AlgHom.ext fun _ ↦ rfl
    refine le_of_sq_le_sq ?_ (exp_nonneg _)
    rw [h_pair]
    calc _ ≤ ‖(formGram G v).det‖ * ‖(formGram G w).det‖ :=
          norm_det_pairing_sq_le L.posDef_gramMatrix.posSemidef v w
      _ ≤ exp (a ((conjAut σ).toRingHom.comp F.val.toRingHom).toRatAlgHom) *
            exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) :=
          mul_le_mul (ha (conjAut σ)) (ha σ) (norm_nonneg _) (exp_nonneg _)
      _ = exp (a' (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom) ^ 2 := by
          rw [← exp_add, ← exp_nat_mul]
          congr 1
          simp only [a', aF', ← h_conj_emb, ← h_id_emb]
          ring

/-- **Hadamard's inequality with per-vector embedding-mean bounds over any abstract number field
`k`:** given `emb : k →+* ℂ` and per-vector archimedean bounds `a : Fin n → (k →ₐ[ℚ] ℂ) → ℝ` with
`∑ i, avgOverComplexEmbs k (a i) ≤ c` and `‖Θ₁ z_i‖_σ² ≤ exp (a i (σ ∘ emb))`, the family `z` has
covolume at most `c`. -/
lemma covolumeLe_of_sum_mean_normSqAt_le_of_emb {k : Type} [Field k] [NumberField k]
    (emb : k →+* ℂ) {n : ℕ} {z : Fin n → V} {c : ℝ} {a : Fin n → (k →ₐ[ℚ] ℂ) → ℝ}
    (ha_sum : ∑ i : Fin n, avgOverComplexEmbsOf k (a i) ≤ c)
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ),
      L.normSqAt (z i) σ ≤ exp (a i (σ.toRingHom.comp emb).toRatAlgHom)) :
    L.CovolumeLe z c := by
  let F : IntermediateField ℚ ℂ := emb.toRatAlgHom.fieldRange
  let eqv : k ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField emb.toRatAlgHom
  have : NumberField F := { to_finiteDimensional := eqv.toLinearEquiv.finiteDimensional }
  let aF : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ ∑ i : Fin n, a i (ψ.comp eqv.toAlgHom)
  refine ⟨F, inferInstance, aF, ?_, fun σ ↦ ?_⟩
  · have h_avg : avgOverComplexEmbs F aF = ∑ i : Fin n, avgOverComplexEmbsOf k (a i) := by
      rw [avgOverComplexEmbs_eq_of,
        show avgOverComplexEmbsOf F aF =
            ∑ i : Fin n, avgOverComplexEmbsOf F (fun ψ ↦ a i (ψ.comp eqv.toAlgHom)) from
          avgOverComplexEmbsOf_sum F Finset.univ (fun i ψ ↦ a i (ψ.comp eqv.toAlgHom))]
      exact Finset.sum_congr rfl fun i _ ↦ avgOverComplexEmbsOf_comap_hom eqv.toAlgHom (a i)
    exact h_avg.le.trans ha_sum
  · have h_comp : (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp eqv.toAlgHom =
        (σ.toRingHom.comp emb).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    calc ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ z)).det‖
        ≤ ∏ i : Fin n, ‖formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ z) i i‖ :=
          hadamard_det_inequality (posSemidef_formGram L.posDef_gramMatrix.posSemidef _)
      _ ≤ ∏ i : Fin n, exp (a i (σ.toRingHom.comp emb).toRatAlgHom) := by
          gcongr with i
          simpa [formGram, normSqAt, Complex.re_eq_norm.mpr
            (L.posDef_gramMatrix.posSemidef.dotProduct_mulVec_nonneg (L.conjCoord σ (z i)))]
            using hz i σ
      _ = exp (aF (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
          simp only [aF, h_comp, Real.exp_sum]

/-- Hadamard's inequality in mean over embeddings of a number field `F ⊆ ℂ` (Stage-2 averaged
Colmez / R9): if `‖Θ₁ z_i‖_σ² ≤ exp (a (σ|_F))` for all `i` and `σ`, with
`avgOverComplexEmbs F a ≤ h`, then `z_1, …, z_n` has covolume at most `n h`. -/
lemma covolumeLe_of_mean_normSqAt_le (F : IntermediateField ℚ ℂ) [NumberField F] {n : ℕ}
    {z : Fin n → V} {h : ℝ} {a : (F →ₐ[ℚ] ℂ) → ℝ}
    (ha_mean : avgOverComplexEmbs F a ≤ h)
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ),
      L.normSqAt (z i) σ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) :
    L.CovolumeLe z (n * h) :=
  covolumeLe_of_sum_mean_normSqAt_le_of_emb F.val.toRingHom (a := fun _ ↦ a)
    (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← avgOverComplexEmbs_eq_of] using mul_le_mul_of_nonneg_left ha_mean n.cast_nonneg) hz

/-- Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1` for the trivial twist. For an
automorphism `σ` of `ℂ`, apply `σ` to the coordinates of `Θ₁ v` and pair the results by the rational
Gram matrix: `L.normSqAt v σ = ‖Θ₁ v‖_σ²` is the product of such a vector with itself. If
`‖Θ₁ z_i‖_σ² ≤ exp h` for all `i` and `σ`, then `z_1, …, z_n` has covolume at most `n h`. This is
Hadamard's inequality. -/
lemma covolumeLe_of_normSqAt_le {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe z (n * h) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  exact covolumeLe_of_mean_normSqAt_le ⊥ (a := fun _ ↦ h) (avgOverComplexEmbs_const ⊥ h).le hz

/-- **Fischer's inequality for general `CovolumeLe` families over arbitrary number fields:**
if `y` has covolume at most `c` and `z` has covolume at most `c'` (each in mean over embeddings of
its own number field `F₁, F₂ ⊆ ℂ`), then `Sum.elim y z` has covolume at most `c + c'` (on the
compositum `F₁ ⊔ F₂`). -/
lemma CovolumeLe.sumElim_of_covolumeLe {S' : Type} [Fintype S'] [DecidableEq S']
    {y : S → V} {z : S' → V} {c c' : ℝ} (hy : L.CovolumeLe y c) (hz : L.CovolumeLe z c') :
    L.CovolumeLe (Sum.elim y z) (c + c') := by
  obtain ⟨F₁, hF₁, a₁, ha₁_mean, ha₁⟩ := hy
  obtain ⟨F₂, hF₂, a₂, ha₂_mean, ha₂⟩ := hz
  let F : IntermediateField ℚ ℂ := F₁ ⊔ F₂
  have : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₁ F₂ }
  let a₁' : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a₁ (ψ.comp (IntermediateField.inclusion le_sup_left))
  let a₂' : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a₂ (ψ.comp (IntermediateField.inclusion le_sup_right))
  refine ⟨F, inferInstance, a₁' + a₂', ?_, fun σ ↦ ?_⟩
  · rw [avgOverComplexEmbs_add]
    dsimp only [a₁', a₂']
    rw [avgOverComplexEmbs_comap le_sup_left a₁, avgOverComplexEmbs_comap le_sup_right a₂]
    exact add_le_add ha₁_mean ha₂_mean
  · rw [Sum.comp_elim]
    set M : Matrix (S ⊕ S') (S ⊕ S') ℂ :=
      formGram (L.gramMatrix.map (↑)) (Sum.elim (L.conjCoord σ ∘ y) (L.conjCoord σ ∘ z))
    calc ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ :=
          fischer_det_inequality (posSemidef_formGram L.posDef_gramMatrix.posSemidef _)
      _ ≤ exp (a₁ (σ.toRingHom.comp F₁.val.toRingHom).toRatAlgHom) *
            exp (a₂ (σ.toRingHom.comp F₂.val.toRingHom).toRatAlgHom) :=
          mul_le_mul (ha₁ σ) (ha₂ σ) (norm_nonneg _) (exp_nonneg _)
      _ = exp ((a₁' + a₂') (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
          rw [← Real.exp_add, Pi.add_apply]; rfl

/-- **Gram determinants, adjoining vectors.** If `y` has covolume at most `c` (`CovolumeLe`), and
`L.normSqAt (z i) σ ≤ exp h` for all `i` and `σ`, then the family `y` together with `z_1, …, z_n`
has covolume at most `c + n h`. This is Fischer's inequality together with Hadamard's. -/
lemma CovolumeLe.sumElim {y : S → V} {n : ℕ} {z : Fin n → V} {c h : ℝ} (hy : L.CovolumeLe y c)
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe (Sum.elim y z) (c + n * h) :=
  hy.sumElim_of_covolumeLe (covolumeLe_of_normSqAt_le hz)

/-- **Content-scalar & arithmetic-multiplier covolume charge (PR `#1426`
`physical-column-gauge-covariance.md` §4 eqs. (7)–(8)):**
for any scalar `c_S : ℂ`, exponent `D_X : ℕ`, number field `F_S ⊆ ℂ`, and embedding-mean bound
`avgOverComplexEmbs F_S a_S ≤ δ_S` with `∀ σ : ℂ ≃+* ℂ, ‖σ c_S‖ ≤ exp (a_S (σ|_F_S))`, scaling
`y : Fin n → V` by `c_S ^ D_X` shifts its logarithmic covolume bound `c` by `n * (2 * D_X * δ_S)`
(for algebraic section content `S = c_S S₀`, `2 * D_X * δ(S)` per column; for rational multiplier
`c' = N ^ t_N * T₀` with `D_X = 1`, `2 * t_N * log N + 2 * log T₀` per column). -/
lemma CovolumeLe.smul_pow_mean {n : ℕ} {y : Fin n → V} {c : ℝ} (hy : L.CovolumeLe y c)
    (F_S : IntermediateField ℚ ℂ) [NumberField F_S] {c_S : ℂ} (D_X : ℕ)
    {a_S : (F_S →ₐ[ℚ] ℂ) → ℝ} {δ_S : ℝ}
    (ha_S_mean : avgOverComplexEmbs F_S a_S ≤ δ_S)
    (hc_S : ∀ σ : ℂ ≃+* ℂ, ‖σ c_S‖ ≤ exp (a_S (σ.toRingHom.comp F_S.val.toRingHom).toRatAlgHom)) :
    L.CovolumeLe (fun i : Fin n ↦ (c_S ^ D_X) • y i) (c + n * (2 * D_X * δ_S)) := by
  obtain ⟨F, hF, a, ha_mean, ha⟩ := hy
  let K : IntermediateField ℚ ℂ := F ⊔ F_S
  have : NumberField K := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F F_S }
  let a' : (K →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a (ψ.comp (IntermediateField.inclusion le_sup_left))
  let a_S' : (K →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a_S (ψ.comp (IntermediateField.inclusion le_sup_right))
  let a_tot : (K →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a' ψ + (2 * (n : ℝ) * D_X) * a_S' ψ
  refine ⟨K, inferInstance, a_tot, ?_, fun σ ↦ ?_⟩
  · have h_eq : a_tot = a' + fun ψ ↦ (2 * (n : ℝ) * D_X) * a_S' ψ := rfl
    rw [h_eq, avgOverComplexEmbs_add, avgOverComplexEmbs_const_mul,
      show avgOverComplexEmbs K a' = avgOverComplexEmbs F a from avgOverComplexEmbs_comap le_sup_left a,
      show avgOverComplexEmbs K a_S' = avgOverComplexEmbs F_S a_S from
        avgOverComplexEmbs_comap le_sup_right a_S]
    have h1 := mul_le_mul_of_nonneg_left ha_S_mean (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * D_X)
    linarith
  · have h_coord (i : Fin n) :
        L.conjCoord σ ((c_S ^ D_X) • y i) = (σ (c_S ^ D_X)) • L.conjCoord σ (y i) := by
      ext j
      simp [conjCoord]
    have h_gram :
        formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ fun i : Fin n ↦ (c_S ^ D_X) • y i) =
          (star (σ (c_S ^ D_X)) * σ (c_S ^ D_X)) •
            formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y) := by
      ext i k
      simp only [formGram, Function.comp_apply, h_coord, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
      ring
    have h_norm_pow : ‖star (σ (c_S ^ D_X)) * σ (c_S ^ D_X)‖ ^ n = ‖σ c_S‖ ^ (2 * n * D_X) := by
      rw [norm_mul, norm_star, map_pow, norm_pow, ← pow_add, ← pow_mul]
      congr 1
      ring
    have h_emb_S : a_S' (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom =
        a_S (σ.toRingHom.comp F_S.val.toRingHom).toRatAlgHom := rfl
    have h_emb_F : a' (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom =
        a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom := rfl
    have h_le_cS : ‖σ c_S‖ ^ (2 * n * D_X) ≤
        exp ((2 * (n : ℝ) * D_X) * a_S' (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hc_S σ) (2 * n * D_X)
      rw [← Real.exp_nat_mul] at h1
      rw [h_emb_S]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
    rw [h_gram, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, h_norm_pow]
    calc ‖σ c_S‖ ^ (2 * n * D_X) * ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖
        ≤ exp ((2 * (n : ℝ) * D_X) * a_S' (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom) *
            exp (a' (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom) := by
          rw [h_emb_F]
          exact mul_le_mul h_le_cS (ha σ) (norm_nonneg _) (exp_nonneg _)
      _ = exp (a_tot (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom) := by
          rw [← Real.exp_add, add_comm]

/-- **Scaling covolume by `T⁻¹` (PR `#1401` `global-volume-consumer-audit.md` §4, Prop. 4.2):**
for any positive integer `T : ℕ` (`T ≠ 0`), rescaling `y : Fin n → V` to `T⁻¹ • y` reduces its
logarithmic covolume bound `c` by `2 * n * Real.log T`. Wired directly through
`CovolumeLe.smul_pow_mean`. -/
lemma CovolumeLe.smul_inv_natCast {n : ℕ} {y : Fin n → V} {c : ℝ} (hy : L.CovolumeLe y c)
    {T : ℕ} (hT : T ≠ 0) :
    L.CovolumeLe (fun i : Fin n ↦ ((T : ℂ)⁻¹) • y i) (c - 2 * n * Real.log T) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
  have h := hy.smul_pow_mean (⊥ : IntermediateField ℚ ℂ) (c_S := ((T : ℂ)⁻¹)) 1
    (a_S := fun _ ↦ -Real.log T) (δ_S := -Real.log T) (avgOverComplexEmbs_const ⊥ _).le fun σ ↦ by
      rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, Real.exp_neg, Real.exp_log hT_pos]
  have h_eq : c + n * (2 * (1 : ℕ) * (-Real.log T)) = c - 2 * n * Real.log T := by push_cast; ring
  rw [h_eq] at h
  simpa only [pow_one] using h

end Covolume

section Twist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

/-- The number `Z(ξ) = det (Θ_ξ* Θ_ξ)`, the Gram determinant of the images of an orthonormal basis
of `V`. -/
def volume (ξ : T) : ℂ := (L.lift ξ).normDet ^ 2

variable {L}

/-- If the space `L.Space ξ` for `ξ` has finite dimension, the volume `Z(ξ) = L.volume ξ` is the
determinant of `Θ_ξ* Θ_ξ` on `V`, where `Θ_ξ = L.lift ξ`. -/
lemma volume_eq_det_adjoint_comp (ξ : T) [Module.Finite ℂ (L.Space ξ)] :
    L.volume ξ = ((L.lift ξ).adjoint ∘ₗ L.lift ξ).det := by
  simp [volume, ← LinearMap.normDet_sq]

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  simp [volume, LinearMap.normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.2 h_inj]

section

omit [Module.Finite ℂ V]

/-- **Gram determinants, valuations.** Let `L` be a twisted lattice on `V` with maps
`Θ_ξ = L.lift ξ`. Let `ι` consist of a prime `l` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `l`. If `u` takes the vectors `Θ_ξ w_i` to vectors integral at
`ι` and `u'` takes them to vectors integral at `ῑ`, then
`‖ι (conj (det u') · Gram(ξ) · det u)‖ ≤ 1`, where `Gram(ξ) = det ⟨Θ_ξ w_i, Θ_ξ w_k⟩`. -/
lemma norm_det_mul_det_gram_le_one {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {w : S → V} {u u' : Matrix S S ℂ}
    (hu : ∀ i : S, ∑ k : S, u i k • L.lift ξ (w k) ∈ L.lattice ξ ι)
    (hu' : ∀ i : S, ∑ k : S, u' i k • L.lift ξ (w k) ∈ L.lattice ξ ι.conj) :
    ‖ι.conj.iso u'.det‖ * ‖ι.iso (gram ℂ (L.lift ξ ∘ w)).det‖ * ‖ι.iso u.det‖ ≤ 1 := by
  rw [ι.conj_snd_apply]
  exact norm_det_mul_det_gram_mul_det_le_one ι.iso.toRingHom fun i k ↦
    L.norm_inner_le_one ι hξ _ (hu' i) _ (hu k)

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`, let `ι ∣ l`, and let the twist `ξ` be
allowed at `l`. Let `u` take `y` into `L.integralVectors ι`, and let the vectors `γ Θ_ξ z_i` be
integral at `ι`. Then a matrix `v` with `det v = det u · γ ^ n'` takes
`Θ_ξ y_1, …, Θ_ξ y_n, Θ_ξ z_1, …, Θ_ξ z_n'` to vectors integral at `ι`. -/
lemma exists_matrix_elim_mem_lattice {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {u : Matrix (Fin n) (Fin n) ι.integers}
    (hu : ∀ i : Fin n, ∑ k : Fin n, u i k • y k ∈ L.integralVectors ι) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι) :
    ∃ v : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℂ,
      v.det = u.det * γ ^ n' ∧
      ∀ i : Fin n ⊕ Fin n',
        ∑ k : Fin n ⊕ Fin n', v i k • L.lift ξ (Sum.elim y z k) ∈ L.lattice ξ ι := by
  -- Take the block diagonal matrix with blocks `u` and `γ`.
  have hu_coe : (u.map (↑) : Matrix (Fin n) (Fin n) ℂ).det = u.det :=
    (ι.integers.subtype.map_det u).symm
  refine ⟨fromBlocks (u.map (↑)) 0 0 (γ • 1), by simp [hu_coe], ?_⟩
  rintro (i | i)
  · have h_lift : L.lift ξ (∑ k : Fin n, u i k • y k) ∈ L.lattice ξ ι :=
      mem_integralVectors.1 (hu i) ξ hξ
    simpa [← ValuationSubring.algebraMap_apply] using h_lift
  · simpa [Matrix.one_apply] using hz i

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `l = ι.prime`, so that
`‖ι x‖ = ‖ι.iso x‖` is the `l`-adic absolute value of `x` under `ι.iso : ℂ ≃ ℚ̄_l`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `l`, let `u` carry `y` into the vectors integral at `ι` with
loss `a` and `u'` carry `y` into those integral at `ῑ` with loss `a'`, and let the vectors
`γ Θ_ξ z_i` be integral both at `ι` and at `ῑ`. Then `‖ι (|γ| ^ (2 n') Gram(ξ))‖ ≤ l ^ (a + a')`,
where `Gram(ξ)` is the Gram determinant of the images of `y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. -/
lemma norm_pow_mul_det_gram_le {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a a' : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.integers} {u' : Matrix (Fin n) (Fin n) ι.conj.integers}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.conj.Carries u' y (L.integralVectors ι.conj) a') {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp ((a + a') * log ι.prime) := by
  obtain ⟨v, hv_det, hv_mem⟩ := exists_matrix_elim_mem_lattice hξ hu.sum_smul_mem hz
  obtain ⟨v', hv'_det, hv'_mem⟩ :=
    exists_matrix_elim_mem_lattice (ι := ι.conj) hξ hu'.sum_smul_mem hz'
  set Gram : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_int : ‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 :=
    norm_det_mul_det_gram_le_one hξ hv_mem hv'_mem
  set β : ℝ := a * log ι.prime with hβ
  set β' : ℝ := a' * log ι.prime with hβ'
  have h_exp : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_neg, mul_comm, hβ]
  have h_exp' : exp (-β') = ((ι.prime : ℕ) : ℝ) ^ (-a') := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_neg, mul_comm, hβ']
  have hu_det : exp (-β) ≤ ‖ι.iso (u.det : ℂ)‖ := h_exp.trans_le hu.le_norm_det
  have hu'_det : exp (-β') ≤ ‖ι.conj.iso (u'.det : ℂ)‖ := h_exp'.trans_le hu'.le_norm_det
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
        simp [← Complex.conj_mul', mul_pow, mul_right_comm]
    _ = exp (β + β') *
          (exp (-β') * ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ exp (β + β') * (‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖) := by
        simp only [hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (β + β') := mul_le_of_le_one_right (exp_nonneg _) h_int
    _ = exp ((a + a') * log ι.prime) := by rw [add_mul, hβ, hβ']

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `y` have index at most `δ` over a
number field, let `ξ_ι = θ ι` be allowed at the prime of `ι`, and let the vectors `γ_ι Θ_{ξ_ι} z_i`
be integral both at `ι` and at `ῑ`, where `ῑ z = ι z̄`. Let `Gram(ξ)` be the Gram determinant of
the images of `y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. Then the family
`x_ι = |γ_ι| ^ (2 n') Gram(ξ_ι)` has height at most `2 δ` (`New.HeightLe`). -/
lemma heightLe_pow_mul_det_gram {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj) :
    HeightLe (2 * δ) fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det := by
  obtain ⟨F, hF, e, -, he_sum, h_carries⟩ := hδ
  -- Pass to `F' = conjClosure F = F ⊔ F̄` so that complex conjugation permutes the places above `l`
  -- preserving `avgOverPrimesAbove`.
  let F' : IntermediateField ℚ ℂ := conjClosure F
  let e' : FinPlace F' → ℝ :=
    fun v ↦ e (FinPlace.comap (IntermediateField.inclusion (le_conjClosure F)).toRingHom v)
  let logE : FinPlace F' → ℝ := fun v ↦
    (e' v + e' (conjClosurePlace F v)) * log (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)))
  refine .of_le_over F' (e := logE) (fun U hU ↦ ?_) fun ι ↦ ?_
  · have h_avg (l : ℕ) (hl : l.Prime) :
        avgOverPrimesAbove F' l logE = 2 * (avgOverPrimesAbove F l e * log l) := by
      have h_eq_fn : avgOverPrimesAbove F' l logE =
          avgOverPrimesAbove F' l (fun v ↦ (e' v + e' (conjClosurePlace F v)) * log l) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        dsimp only [logE]
        rw [absNorm_comap_of_mem_finPlacesAbove hl hv]
      rw [h_eq_fn,
        show (fun v ↦ (e' v + e' (conjClosurePlace F v)) * log l) =
          fun v ↦ log l * (e' v + e' (conjClosurePlace F v)) by funext v; ring,
        avgOverPrimesAbove_const_mul,
        show (fun v ↦ e' v + e' (conjClosurePlace F v)) =
          e' + fun v ↦ e' (conjClosurePlace F v) from rfl,
        avgOverPrimesAbove_add, avgOverPrimesAbove_conjClosurePlace,
        show avgOverPrimesAbove F' l e' = avgOverPrimesAbove F l e from
          avgOverPrimesAbove_comap (IntermediateField.inclusion (le_conjClosure F)).toRingHom l e]
      ring
    rw [sum_congr rfl fun l hl ↦ h_avg l (hU l hl), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (he_sum U hU) zero_le_two
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.conj
    have h_log : logE (ι.placeBelow F') =
        (e (ι.placeBelow F) + e (ι.conj.placeBelow F)) * log ι.prime := by
      have h_p : Ideal.absNorm ((ι.placeBelow F').asIdeal.comap (algebraMap ℤ _)) = ι.prime :=
        absNorm_comap_placeOfEmb (ι.emb F')
      have h1 : e' (ι.placeBelow F') = e (ι.placeBelow F) :=
        congrArg e (ι.comap_placeBelow (le_conjClosure F))
      have h2 : e' (conjClosurePlace F (ι.placeBelow F')) = e (ι.conj.placeBelow F) := by
        rw [← ι.placeBelow_conj F]
        exact congrArg e (ι.conj.comap_placeBelow (le_conjClosure F))
      dsimp only [logE]
      rw [h1, h2, h_p]
    rw [h_log]
    exact norm_pow_mul_det_gram_le (hθ ι) hu hu' (hz ι) (hz' ι)

end

/-- **Signed-gauge determinant inequality (PR `#1401` `global-volume-consumer-audit.md` §4,
Proposition 4.2):**
Given `L.CovolumeLe y c` and a **signed** local gauge index bound `L.SignedIndexLe y δ' Δ_ϖ`
(where the local shifts `ϖ v` may be negative), clears all negative shifts simultaneously by one
positive rational integer `T`, applies the determinant product formula to `y / T` with integral
correction matrices `(T * ϖ_ι) • u'`, and cancels `-2 * n * log T` from the covolume against
`+2 * n * log T` from the index to yield
`0 ≤ c + 2 * δ' + 2 * n * Δ_ϖ + c_short + n' * b_denom + b_volume`. -/
theorem covolume_add_signedGauge_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ' Δ_ϖ b_volume c_short b_denom : ℝ} (hc : L.CovolumeLe y c)
    (hδ : L.SignedIndexLe y δ' Δ_ϖ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_cov : L.CovolumeLe z c_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ' + 2 * n * Δ_ϖ + c_short + n' * b_denom + b_volume := by
  classical
  obtain ⟨F, hF, S_primes, hS_prime, e', ϖ, he'_nn, he'_sum, hϖ_supp, hΔ_ϖ, h_carries⟩ := hδ
  -- For each prime `l ∈ S_primes`, choose a clearing exponent `k_l : ℕ` so `0 ≤ ϖ v + k_l` for
  -- every `v ∣ l`, and set `T = ∏ l ∈ S_primes, l ^ k_l`.
  let kExp (l : ℕ) : ℕ :=
    if l ∈ S_primes then ∑ v ∈ finPlacesAbove F l, ⌈max (-ϖ v) 0⌉₊ else 0
  have hk_ge {l : ℕ} (hl : l ∈ S_primes) {v : FinPlace F} (hv : v ∈ finPlacesAbove F l) :
      0 ≤ ϖ v + (kExp l : ℝ) := by
    have h_le : -ϖ v ≤ (⌈max (-ϖ v) 0⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have h_sum_le : (⌈max (-ϖ v) 0⌉₊ : ℝ) ≤ (kExp l : ℝ) := by
      simp only [kExp, ite_eq_left hl, Nat.cast_sum]
      exact Finset.single_le_sum (fun _ _ ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)) hv
    linarith
  let T_nat : ℕ := ∏ l ∈ S_primes, l ^ kExp l
  have hT_pos : 0 < T_nat :=
    Finset.prod_pos fun l hl ↦ pow_pos (hS_prime l hl).pos _
  have hT_ne : T_nat ≠ 0 := hT_pos.ne'
  have hT_log : Real.log (T_nat : ℝ) = ∑ l ∈ S_primes, (kExp l : ℝ) * Real.log l := by
    rw [Nat.cast_prod, Real.log_prod fun l hl ↦ by
      exact_mod_cast (pow_pos (hS_prime l hl).pos _).ne']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hT_norm (ι : PrimePadicIso) :
      ‖ι.iso (T_nat : ℂ)‖ = ((ι.prime : ℕ) : ℝ) ^ (-(kExp ι.prime : ℝ)) := by
    have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    have h_factor (l : ℕ) (hl : l ∈ S_primes) :
        ‖ι.iso ((l : ℂ) ^ kExp l)‖ =
          if l = (ι.prime : ℕ) then ((ι.prime : ℕ) : ℝ) ^ (-(kExp ι.prime : ℝ)) else 1 := by
      rw [map_pow, norm_pow, ← ι.norm_place]
      by_cases h_eq : l = (ι.prime : ℕ)
      · subst h_eq
        rw [ite_eq_left rfl, map_natCast, norm_p_eq_inv, inv_pow,
          Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
      · rw [ite_eq_right h_eq]
        have hcop : (ι.prime : ℕ).Coprime l :=
          (Nat.coprime_primes ι.prime.prop (hS_prime l hl)).2 (Ne.symm h_eq)
        have h1 : ‖ι.place.ιₚ (l : ℂ)‖ = 1 := by
          simpa using hcop.norm_natCast_eq_one ℂ_[ι.prime]
        rw [h1, one_pow]
    rw [Nat.cast_prod, map_prod, norm_prod]
    have h_prod_eq :
        ∏ l ∈ S_primes, ‖ι.iso ((l ^ kExp l : ℕ) : ℂ)‖ =
          ∏ l ∈ S_primes,
            if l = (ι.prime : ℕ) then ((ι.prime : ℕ) : ℝ) ^ (-(kExp ι.prime : ℝ)) else 1 :=
      Finset.prod_congr rfl fun l hl ↦ by rw [Nat.cast_pow]; exact h_factor l hl
    rw [h_prod_eq]
    by_cases h_mem : (ι.prime : ℕ) ∈ S_primes
    · rw [Finset.prod_ite_eq' S_primes (ι.prime : ℕ), ite_eq_left h_mem]
    · rw [Finset.prod_ite_eq' S_primes (ι.prime : ℕ), ite_eq_right h_mem]
      simp [kExp, ite_eq_right h_mem]
  -- Rescale `y` to `y_T = T⁻¹ • y`, which stays linearly independent alongside `z`.
  let y_T : Fin n → V := fun i ↦ ((T_nat : ℂ)⁻¹) • y i
  have h_indep_T : LinearIndependent ℂ (Sum.elim y_T z) := by
    have h_eq : Sum.elim y_T z =
        fun x : Fin n ⊕ Fin n' ↦ (Sum.elim (fun _ ↦ (T_nat : ℂ)⁻¹) (fun _ ↦ (1 : ℂ)) x) •
          Sum.elim y z x := by
      ext (i | i) <;> simp [y_T]
    rw [h_eq]
    refine h_indep.units_smul fun x ↦ Units.mk0 _ ?_
    cases x
    · exact inv_ne_zero (Nat.cast_ne_zero.2 hT_ne)
    · exact one_ne_zero
  have hc_T : L.CovolumeLe y_T (c - 2 * n * Real.log T_nat) := hc.smul_inv_natCast hT_ne
  -- Build `L.IndexLe y_T (δ' + n * Δ_ϖ + n * log T_nat)` using the cleared integral matrices.
  let shift (v : FinPlace F) : ℝ :=
    ϖ v + (kExp (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _))) : ℝ)
  have h_shift_nn (v : FinPlace F) : 0 ≤ shift v := by
    let I : Ideal ℤ := v.asIdeal.comap (algebraMap ℤ _)
    set l := Ideal.absNorm I with hl_def
    by_cases hl : l ∈ S_primes
    · have hv_mem : v ∈ finPlacesAbove F l := by
        rw [mem_finPlacesAbove_iff (hS_prime l hl)]
        have h_under : I = Ideal.span {(l : ℤ)} := by
          obtain ⟨q, hq_prime, hq_eq⟩ : ∃ q : ℕ, q.Prime ∧ I = Ideal.span {(q : ℤ)} := by
            have h_nz : I ≠ ⊥ := fun hbot ↦ by
              have : l = 0 := by rw [hl_def, hbot]; simp
              exact (hS_prime l hl).ne_zero this
            obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal I
            have hq_nz : q ≠ 0 := fun h0 ↦ h_nz (by rw [hq, h0]; simp)
            have hq_nat_p : q.natAbs.Prime := by
              have h_pr : I.IsPrime := inferInstance
              rw [hq, Ideal.span_singleton_prime hq_nz] at h_pr
              exact Int.prime_iff_natAbs_prime.1 h_pr
            refine ⟨q.natAbs, hq_nat_p, ?_⟩
            rw [hq, Ideal.span_singleton_eq_span_singleton]
            exact Int.associated_natAbs q
          have hlq : l = q := by
            rw [hl_def, hq_eq, Ideal.absNorm_span_singleton, Algebra.norm_self]
            simp
          rwa [hlq]
        have h_mem_comap : (l : ℤ) ∈ I := by
          rw [h_under]; exact Ideal.mem_span_singleton_self _
        simpa [I, Ideal.mem_comap] using h_mem_comap
      exact hk_ge hl hv_mem
    · change 0 ≤ ϖ v + (kExp l : ℝ)
      rw [hϖ_supp v hl]
      simp [kExp, ite_eq_right hl]
  let e_T (v : FinPlace F) : ℝ := e' v + n * shift v
  have hδ_T : L.IndexLe y_T (δ' + n * Δ_ϖ + n * Real.log T_nat) := by
    refine ⟨F, hF, e_T, fun v ↦ add_nonneg (he'_nn v) (mul_nonneg (Nat.cast_nonneg n) (h_shift_nn v)),
      fun U hU ↦ ?_, fun ι ↦ ?_⟩
    · have h_avg_split (l : ℕ) :
          avgOverPrimesAbove F l e_T = avgOverPrimesAbove F l e' + n * avgOverPrimesAbove F l shift := by
        change avgOverPrimesAbove F l (e' + fun v ↦ (n : ℝ) * shift v) = _
        rw [avgOverPrimesAbove_add, avgOverPrimesAbove_const_mul]
      simp_rw [h_avg_split, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have h_shift_sum :
          ∑ l ∈ U, avgOverPrimesAbove F l shift * Real.log l ≤ Δ_ϖ + Real.log T_nat := by
        have h_zero_off (l : ℕ) (hlU : l ∈ U) (hlS : l ∉ S_primes) :
            avgOverPrimesAbove F l shift * Real.log l = 0 := by
          have h_z : avgOverPrimesAbove F l shift = 0 := by
            unfold avgOverPrimesAbove
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            have h_abs : Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)) = l :=
              absNorm_comap_of_mem_finPlacesAbove (hU l hlU) hv
            have h_s0 : shift v = 0 := by
              change ϖ v + (kExp (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _))) : ℝ) = 0
              rw [hϖ_supp v (h_abs.symm ▸ hlS), h_abs]
              simp [kExp, ite_eq_right hlS]
            rw [h_s0, mul_zero]
          rw [h_z, zero_mul]
        have h_nn (l : ℕ) (hl : l ∈ S_primes) : 0 ≤ avgOverPrimesAbove F l shift * Real.log l :=
          mul_nonneg (avgOverPrimesAbove_nonneg F l h_shift_nn)
            (Real.log_nonneg (mod_cast (hS_prime l hl).one_le))
        calc ∑ l ∈ U, avgOverPrimesAbove F l shift * Real.log l
            = ∑ l ∈ U ∩ S_primes, avgOverPrimesAbove F l shift * Real.log l := by
              rw [← Finset.sum_subset Finset.inter_subset_left]
              intro l hlU hl_not
              exact h_zero_off l hlU fun hlS ↦ hl_not (Finset.mem_inter.2 ⟨hlU, hlS⟩)
          _ ≤ ∑ l ∈ S_primes, avgOverPrimesAbove F l shift * Real.log l :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun l hl _ ↦ h_nn l hl
          _ = ∑ l ∈ S_primes, avgOverPrimesAbove F l ϖ * Real.log l +
                ∑ l ∈ S_primes, (kExp l : ℝ) * Real.log l := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have h_eq_fn : avgOverPrimesAbove F l shift =
                  avgOverPrimesAbove F l ϖ + (kExp l : ℝ) := by
                have h_const : avgOverPrimesAbove F l
                    (fun v ↦ (kExp (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _))) : ℝ)) =
                    (kExp l : ℝ) := by
                  have h_congr : avgOverPrimesAbove F l
                      (fun v ↦ (kExp (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _))) : ℝ)) =
                      avgOverPrimesAbove F l (fun _ ↦ (kExp l : ℝ)) := by
                    unfold avgOverPrimesAbove
                    refine Finset.sum_congr rfl fun v hv ↦ ?_
                    dsimp only
                    rw [absNorm_comap_of_mem_finPlacesAbove (hS_prime l hl) hv]
                  rw [h_congr, avgOverPrimesAbove_const F (hS_prime l hl)]
                rw [show shift = ϖ + fun v ↦ (kExp (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _))) : ℝ)
                  from rfl, avgOverPrimesAbove_add, h_const]
              rw [h_eq_fn, add_mul]
          _ ≤ Δ_ϖ + Real.log T_nat := by rw [← hT_log]; exact add_le_add hΔ_ϖ le_rfl
      have h1 := he'_sum U hU
      have h2 := mul_le_mul_of_nonneg_left h_shift_sum (Nat.cast_nonneg n)
      linarith
    · obtain ⟨ϖ_ι, u', hϖ_norm, hu'_car⟩ := h_carries ι
      have h_abs : Ideal.absNorm ((ι.placeBelow F).asIdeal.comap (algebraMap ℤ _)) = ι.prime :=
        absNorm_comap_placeOfEmb (ι.emb F)
      have h_cT_norm : ‖ι.iso ((T_nat : ℂ) * ϖ_ι)‖ =
          ((ι.prime : ℕ) : ℝ) ^ (-shift (ι.placeBelow F)) := by
        rw [map_mul, norm_mul, hT_norm ι, hϖ_norm, ← Real.rpow_add (mod_cast ι.prime.prop.pos)]
        congr 1
        simp only [shift, h_abs]
        ring
      have h_cT_mem : ((T_nat : ℂ) * ϖ_ι) ∈ ι.integers := by
        change ‖ι.place.ιₚ ((T_nat : ℂ) * ϖ_ι)‖ ≤ 1
        rw [ι.norm_place, h_cT_norm]
        exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast ι.prime.prop.one_le)
          (neg_nonpos.2 (h_shift_nn _))
      let c_T : ι.integers := ⟨(T_nat : ℂ) * ϖ_ι, h_cT_mem⟩
      refine ⟨c_T • u', ?_, fun i ↦ ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, MulMemClass.coe_mul, map_mul, norm_mul,
          SubmonoidClass.coe_pow, map_pow, norm_pow, show (c_T : ℂ) = (T_nat : ℂ) * ϖ_ι from rfl,
          h_cT_norm, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          show e_T (ι.placeBelow F) = e' (ι.placeBelow F) + n * shift (ι.placeBelow F) from rfl,
          neg_add, Real.rpow_add (mod_cast ι.prime.prop.pos),
          mul_comm (((ι.prime : ℕ) : ℝ) ^ (-e' (ι.placeBelow F)))]
        have h_exp_eq : -shift (ι.placeBelow F) * (n : ℝ) = -(n * shift (ι.placeBelow F)) := by ring
        rw [h_exp_eq]
        exact mul_le_mul_of_nonneg_left hu'_car.le_norm_det (by positivity)
      · have h_sum : ∑ k : Fin n, (c_T • u') i k • y_T k =
            ∑ k : Fin n, u' i k • (ϖ_ι • y k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ((T_nat : ℂ) * ϖ_ι * (u' i k : ℂ)) • (((T_nat : ℂ)⁻¹) • y k) =
            (u' i k : ℂ) • (ϖ_ι • y k)
          rw [smul_smul, smul_smul]
          congr 1
          have hT_c : (T_nat : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hT_ne
          field_simp [hT_c]
        rw [h_sum]
        exact hu'_car.sum_smul_mem i
  -- Now run the determinant product formula on `(y_T, z)` and cancel `± 2 * n * log T_nat`!
  let Gram (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y_T z)).det
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (gram ℂ (Sum.elim y_T z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_factor (ι : PrimePadicIso) : Gram 1 = ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) *
      ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' * (L.volume 1 / L.volume (θ ι)) := by
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    have hZ_ne : L.volume (θ ι) ≠ 0 := volume_ne_zero (h_inj (θ ι))
    simp [h_gram, field]
  have h_index : HeightLe (2 * (δ' + n * Δ_ϖ + n * Real.log T_nat))
      fun ι ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) :=
    heightLe_pow_mul_det_gram hδ_T hθ (fun ι i ↦ hz_int i ι (θ ι) (hθ ι))
      fun ι i ↦ hz_int i ι.conj (θ ι) (hθ ι)
  have h_height : HeightLe (2 * (δ' + n * Δ_ϖ + n * Real.log T_nat) + n' * b_denom + b_volume)
      fun _ ↦ Gram 1 := by
    simpa only [← h_factor, Pi.mul_def, Pi.pow_def] using (h_index.mul (hγ.pow n')).mul hZ
  have h_ne : Gram 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep_T.map_injOn _ (h_inj 1).injOn)
  obtain ⟨F', hF', a', ha'_mean, ha'⟩ :=
    (hc_T.sumElim_of_covolumeLe hz_cov).exists_mean_norm_map_det_gram_le
  linarith [h_height.neg_le_of_mean_norm_map_le F' h_ne ha' ha'_mean]

/-- **A twist for each prime (general `CovolumeLe` completing basis):** weakens the uniform
pointwise `L.normSqAt (z i) σ ≤ exp b_short` bound on the completing family `z` to an arbitrary
mean-over-embeddings covolume bound `L.CovolumeLe z c_short`, yielding
`0 ≤ c + 2 * δ + c_short + n' * b_denom + b_volume`. Wired directly through Proposition 4.2
(`covolume_add_signedGauge_index_nonneg`). -/
theorem covolume_add_index_nonneg_of_covolumeLe {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume c_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_cov : L.CovolumeLe z c_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + c_short + n' * b_denom + b_volume := by
  simpa using covolume_add_signedGauge_index_nonneg h_inj h_indep h_card hθ hc
    hδ.toSignedIndexLe hγ_ne hz_int hz_cov hγ hZ

/-- **Minimal global determinant consumer inequality (PR `#1401` `global-volume-consumer-audit.md`
§3 eq. (2) & §4 Proposition 4.2 — pure charge reduction):**
From `0 ≤ n * (hmain - mR + H_A) + 2 * δ + 2 * n * Δ_ϖ + q * (b_short + b_denom) + d * (b_volume - hmain)`
with `d = n + q`, `n > 0`, `θ = n / d`, and `0 ≤ hmain`, dropping `-(d - n) * hmain ≤ 0` yields
`mR ≤ H_A + 2 * Δ_ϖ + b_volume / θ + (1 - θ) * (b_short + b_denom) / θ + 2 * (δ / d) / θ`
with **no extra factor `2` on `b_volume`**. -/
lemma minimal_consumer_bound_of_charge {n q d : ℕ} (hn : 0 < n) (hd : d = n + q)
    {hmain mR H_A δ Δ_ϖ b_short b_denom b_volume : ℝ} (hhmain : 0 ≤ hmain)
    (h_charge : 0 ≤ n * (hmain - mR + H_A) + 2 * δ + 2 * n * Δ_ϖ +
      q * (b_short + b_denom) + d * (b_volume - hmain)) :
    let θ : ℝ := (n : ℝ) / d
    mR ≤ H_A + 2 * Δ_ϖ + b_volume / θ + (1 - θ) * (b_short + b_denom) / θ +
      2 * (δ / d) / θ := by
  intro θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd_eq : (d : ℝ) = n + q := mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hθ_ne : θ ≠ 0 := div_ne_zero hn_pos.ne' hd_pos.ne'
  have h_drop : (n : ℝ) * hmain - d * hmain ≤ 0 := by
    have : (n : ℝ) * hmain - d * hmain = -(q * hmain) := by rw [hd_eq]; ring
    rw [this]
    have : 0 ≤ (q : ℝ) * hmain := mul_nonneg (Nat.cast_nonneg q) hhmain
    linarith
  have h_nmR : (n : ℝ) * mR ≤ n * (H_A + 2 * Δ_ϖ) + d * b_volume +
      q * (b_short + b_denom) + 2 * δ := by linarith
  have h_rhs_eq :
      n * (H_A + 2 * Δ_ϖ + b_volume / θ + (1 - θ) * (b_short + b_denom) / θ + 2 * (δ / d) / θ) =
        n * (H_A + 2 * Δ_ϖ) + d * b_volume + q * (b_short + b_denom) + 2 * δ := by
    have h1 : 1 - θ = (q : ℝ) / d := by
      dsimp only [θ]
      rw [hd_eq]
      field_simp [hd_pos.ne']
      ring
    rw [h1]
    dsimp only [θ]
    field_simp [hn_pos.ne', hd_pos.ne']
  exact le_of_mul_le_mul_left (h_nmR.trans_eq h_rhs_eq.symm) hn_pos

/-- **Signed-gauge minimal global determinant consumer (PR `#1401` `global-volume-consumer-audit.md`
§3 eqs. (1)–(2) & §4 Proposition 4.2):**
Combines `covolume_add_signedGauge_index_nonneg` with `minimal_consumer_bound_of_charge` for
`n` selected columns with `c_ov ≤ n * (hmain - mR + H_A)`, `δ' ≤ M_src * E`,
`M_src ≤ B1 * d * log (1 + 2 * b ^ 2)`, signed gauge charge `Δ_ϖ`, and `0 ≤ hmain`, proving
`mR ≤ H_A + 2 * Δ_ϖ + b_volume / θ + (1 - θ) * (b_short + b_denom) / θ + 2 * B1 * log (1 + 2 * b ^ 2) * E / θ`. -/
theorem minimal_consumer_bound_of_signedGauge {n q : ℕ} {y : Fin n → V} {z : Fin q → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + q) (hn : 0 < n)
    {θ_tw : PrimePadicIso → T} (hθ_tw : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ_tw ι))
    {hmain mR H_A M_src B1 b E Δ_ϖ b_volume b_short b_denom : ℝ}
    (hhmain : 0 ≤ hmain) (hE : 0 ≤ E)
    (hc : L.CovolumeLe y (n * (hmain - mR + H_A)))
    (hδ : L.SignedIndexLe y (M_src * E) Δ_ϖ)
    (hM : M_src ≤ B1 * finrank ℂ V * log (1 + 2 * b ^ 2))
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin q) (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin q) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ_tw ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe (finrank ℂ V * (b_volume - hmain))
      fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ_tw ι)) :
    let θ : ℝ := (n : ℝ) / finrank ℂ V
    mR ≤ H_A + 2 * Δ_ϖ + b_volume / θ + (1 - θ) * (b_short + b_denom) / θ +
      2 * B1 * log (1 + 2 * b ^ 2) * E / θ := by
  intro θ
  have hd_pos : (0 : ℝ) < finrank ℂ V := by
    have : (finrank ℂ V : ℝ) = n + q := mod_cast h_card
    linarith [show (0 : ℝ) < n from Nat.cast_pos.2 hn, show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  have hθ_pos : 0 < θ := div_pos (Nat.cast_pos.2 hn) hd_pos
  have h_charge := covolume_add_signedGauge_index_nonneg h_inj h_indep h_card hθ_tw hc hδ hγ_ne
    hz_int (covolumeLe_of_normSqAt_le hz_short) hγ hZ
  have h_charge' :
      0 ≤ n * (hmain - mR + H_A) + 2 * (M_src * E) + 2 * n * Δ_ϖ +
        q * (b_short + b_denom) + finrank ℂ V * (b_volume - hmain) := by linarith
  have h_min := minimal_consumer_bound_of_charge hn h_card hhmain h_charge'
  dsimp only at h_min
  have h_div : M_src * E / finrank ℂ V ≤ B1 * log (1 + 2 * b ^ 2) * E := by
    rw [div_le_iff₀ hd_pos]
    calc M_src * E ≤ (B1 * finrank ℂ V * log (1 + 2 * b ^ 2)) * E :=
          mul_le_mul_of_nonneg_right hM hE
      _ = B1 * log (1 + 2 * b ^ 2) * E * finrank ℂ V := by ring
  have h_term : 2 * (M_src * E / finrank ℂ V) / θ ≤ 2 * B1 * log (1 + 2 * b ^ 2) * E / θ := by
    rw [show 2 * B1 * log (1 + 2 * b ^ 2) * E / θ = 2 * (B1 * log (1 + 2 * b ^ 2) * E) / θ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_div zero_le_two) hθ_pos.le
  dsimp only [θ] at h_term ⊢
  linarith

/-- **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`, all
injective. Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the
prime of `ι`. Suppose that
* `y` has covolume at most `c` and index at most `δ`;
* `γ(ξ) ≠ 0`, and `γ(ξ) Θ_ξ z_i` is integral at all `ι ∣ l` for `ξ` allowed at `l`;
* `⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ exp b_short` for all automorphisms `σ` of `ℂ`;
* the families `|γ(ξ_ι)| ^ (-2)` and `Z(1) / Z(ξ_ι)` have height at most `b_denom` and `b_volume`
  respectively.

Then `c + 2 δ + n' (b_short + b_denom) + b_volume ≥ 0`. -/
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  have h := covolume_add_index_nonneg_of_covolumeLe h_inj h_indep h_card hθ hc hδ hγ_ne hz_int
    (covolumeLe_of_normSqAt_le hz_short) hγ hZ
  linarith

end Twist

end TwistedLattice

open scoped Pointwise in
/-- **Auxiliary-prime all-reading Minkowski scalar & same-column clearing contract (R13
`auxiliary-upper-assembly.md` §4 eqs. (13)–(15)).**
Let `D` be a totally real number field (specifically `D = maximalRealSubfield (galoisClosureC F)`),
`ς₀ : NumberField.InfinitePlace D`, `P` a rational prime (allowed to ramify in `D`),
`b : FinPlace D → ℝ` a profile of positive upper gains above `P`, `E_err : ℝ` the explicit upper
error (`E_*` of eq. (9)), `U` a finite-dimensional complex vector space, and `M` an
`embValRing`-submodule of `U` (integral source forms at a fixed `P`-adic reading). Then:
1. There is ONE nonzero global scalar `c : D` (independent of the reading) satisfying
   * **archimedean saving (eq. (13)):**
     `∀ σ : ℂ ≃+* ℂ, 2 * Real.log ‖σ (ς₀.embedding c)‖ ≤ -2 * avgOverPrimesAbove D P b * Real.log P + Real.log |(NumberField.discr D : ℝ)| / Module.finrank ℚ D`,
   * **integrality off `P`:** `∀ l ≠ P, ‖ιₚ (ς₀.embedding c)‖ ≤ 1`,
   * **`P`-adic valuation at every reading `v ∣ P` (eq. (14)):**
     `‖ιₚ (ς₀.embedding c)‖ ≤ (P : ℝ) ^ (b (primeBelow ς₀ (p := P)) + 1)`.
2. At every `P`-adic reading `[PadicPlace P]`, setting `k := ⌈E_err + 1⌉₊` and
   `S := (P : embValRing) ^ k • M`, we have:
   * **same-column finite-index cost (eq. (15)):**
     `ColengthDvd M S ((P : embValRing) ^ (k * Module.finrank ℂ U))` (paying at most
     `dim U * ⌈E_err + 1⌉₊ * log P`), and
   * **literal integrality after clearing:**
     `‖ιₚ (ς₀.embedding c)‖ * ‖ιₚ ((P : ℂ) ^ k)‖ * (P : ℝ) ^ (E_err - b (primeBelow ς₀ (p := P))) ≤ 1`
     (so multiplying any output of valuation `≥ b_v - E_err` by `c` and restricting to `S` gives
     valuation `≥ 0` at every reading simultaneously). -/
theorem exists_auxPrime_scalar_and_colengthDvd
    {D : Type} [Field D] [NumberField D] [NumberField.IsTotallyReal D]
    (ς₀ : NumberField.InfinitePlace D) {P : ℕ} [hP : Fact P.Prime]
    (b : FinPlace D → ℝ) (E_err : ℝ) :
    ∃ c : D, c ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, 2 * Real.log ‖σ (ς₀.embedding c)‖ ≤
        -2 * avgOverPrimesAbove D P b * Real.log P +
          Real.log |(NumberField.discr D : ℝ)| / Module.finrank ℚ D) ∧
      (∀ (l : ℕ) [Fact l.Prime] [PadicPlace l], l ≠ P → ‖ιₚ (ς₀.embedding c)‖ ≤ 1) ∧
      ∀ [PadicPlace P],
        ‖ιₚ (ς₀.embedding c)‖ ≤ (P : ℝ) ^ (b (primeBelow ς₀ (p := P)) + 1) ∧
        ‖ιₚ (ς₀.embedding c)‖ * ‖ιₚ ((P : ℂ) ^ ⌈E_err + 1⌉₊)‖ *
          (P : ℝ) ^ (E_err - b (primeBelow ς₀ (p := P))) ≤ 1 ∧
        ∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
          (M : Submodule ((NormedField.valuation (K := ℂ_[P])).comap ιₚ).valuationSubring U),
          ColengthDvd M
            ((P : ((NormedField.valuation (K := ℂ_[P])).comap ιₚ).valuationSubring) ^ ⌈E_err + 1⌉₊ • M)
            ((P : ((NormedField.valuation (K := ℂ_[P])).comap ιₚ).valuationSubring) ^
              (⌈E_err + 1⌉₊ * Module.finrank ℂ U)) := by
  obtain ⟨c, hc_ne, hc_fin, hc_arch⟩ :=
    exists_invGainFactor_real ς₀ {P} (by simp [hP.out]) b
  refine ⟨c, hc_ne, fun σ ↦ ?_, fun l _ _ hne ↦ ?_, ?_⟩
  · have h := hc_arch σ
    simp only [Finset.sum_singleton] at h
    have h2 : 2 * (Real.log |(NumberField.discr D : ℝ)| / (2 * Module.finrank ℚ D)) =
        Real.log |(NumberField.discr D : ℝ)| / Module.finrank ℚ D := by ring
    linarith
  · simpa [hne] using hc_fin l
  · intro _
    have hP_bound : ‖ιₚ (ς₀.embedding c)‖ ≤ (P : ℝ) ^ (b (primeBelow ς₀ (p := P)) + 1) := by
      simpa using hc_fin P
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 hP.out.pos
    have hP_ge_one : (1 : ℝ) ≤ (P : ℝ) := mod_cast hP.out.one_le
    refine ⟨hP_bound, ?_, fun M ↦ ?_⟩
    · have h_norm_pow : ‖ιₚ ((P : ℂ) ^ ⌈E_err + 1⌉₊)‖ = (P : ℝ) ^ (-(⌈E_err + 1⌉₊ : ℝ)) := by
        rw [map_pow, map_natCast, norm_pow, norm_p_eq_inv, inv_pow, Real.rpow_neg hP_pos.le,
          Real.rpow_natCast]
      have h_ceil : E_err + 1 ≤ (⌈E_err + 1⌉₊ : ℝ) := Nat.le_ceil _
      calc ‖ιₚ (ς₀.embedding c)‖ * ‖ιₚ ((P : ℂ) ^ ⌈E_err + 1⌉₊)‖ *
              (P : ℝ) ^ (E_err - b (primeBelow ς₀ (p := P)))
          ≤ (P : ℝ) ^ (b (primeBelow ς₀ (p := P)) + 1) * (P : ℝ) ^ (-(⌈E_err + 1⌉₊ : ℝ)) *
              (P : ℝ) ^ (E_err - b (primeBelow ς₀ (p := P))) := by
            rw [h_norm_pow]
            gcongr
        _ = (P : ℝ) ^ (E_err + 1 - (⌈E_err + 1⌉₊ : ℝ)) := by
            rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
            congr 1
            ring
        _ ≤ (P : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge_one (by linarith)
        _ = 1 := Real.rpow_zero _
    · have hcol := ColengthDvd.smul_of_finrank (K := ℂ) M
        ((P : ((NormedField.valuation (K := ℂ_[P])).comap ιₚ).valuationSubring) ^ ⌈E_err + 1⌉₊)
      rwa [← pow_mul] at hcol

/-! ## Gauge covariance of actual columns & lower-lattice transport (PR `#1426`) -/

section GaugeCovariance

open Finset Module LinearMap

/-! ### §3: Exact transport of `TwistedLattice` under common lower-chain rescaling -/

namespace TwistedLattice

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- **Common lower-chain rescaling `T'_ξ = lam • T_ξ` (PR `#1426`
`physical-column-gauge-covariance.md` §3):**
scales every lift map `L.lift ξ` by a common nonzero complex scalar `lam` (independent of `ξ`, not
required to be algebraic), keeping all terminal spaces, gauges, and coordinates unchanged. -/
def scaleLift (lam : ℂ) : TwistedLattice V T where
  Space := L.Space
  lift ξ := lam • L.lift ξ
  IsAllowed := L.IsAllowed
  lattice := L.lattice
  norm_inner_le_one := L.norm_inner_le_one
  Coord := L.Coord
  coord := L.coord
  gramMatrix := L.gramMatrix
  posDef_gramMatrix := L.posDef_gramMatrix
  inner_eq := L.inner_eq

/-- Under `T'_ξ = lam • T_ξ`, `Λ'_ι = lam⁻¹ Λ_ι`. -/
lemma mem_scaleLift_integralVectors {lam : ℂ} {ι : PrimePadicIso} {y : V} :
    y ∈ (L.scaleLift lam).integralVectors ι ↔ lam • y ∈ L.integralVectors ι := by
  simp [scaleLift, mem_integralVectors, map_smul]

/-- **Index transport (PR `#1426` §3):** under `T'_ξ = lam • T_ξ` (`lam ≠ 0`), transporting `y` to
`lam⁻¹ • y` preserves `IndexLe` identically via the exact same integral correcting matrices `u`. -/
lemma scaleLift_indexLe_iff {S : Type} [Fintype S] [DecidableEq S] {lam : ℂ} (hlam : lam ≠ 0)
    {y : S → V} {δ : ℝ} :
    (L.scaleLift lam).IndexLe (fun i ↦ lam⁻¹ • y i) δ ↔ L.IndexLe y δ := by
  have h_carries (ι : PrimePadicIso) (u : Matrix S S ι.integers) (a : ℝ) :
      ι.Carries u (fun i ↦ lam⁻¹ • y i) ((L.scaleLift lam).integralVectors ι) a ↔
        ι.Carries u y (L.integralVectors ι) a := by
    refine ⟨fun hu ↦ ⟨hu.le_norm_det, fun i ↦ ?_⟩, fun hu ↦ ⟨hu.le_norm_det, fun i ↦ ?_⟩⟩
    · have h1 := (L.mem_scaleLift_integralVectors (lam := lam)).1 (hu.sum_smul_mem i)
      have h_eq : lam • ∑ k : S, u i k • (lam⁻¹ • y k) = ∑ k : S, u i k • y k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change lam • ((u i k : ℂ) • (lam⁻¹ • y k)) = (u i k : ℂ) • y k
        rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hlam, one_mul]
      rwa [h_eq] at h1
    · rw [L.mem_scaleLift_integralVectors]
      have h_eq : lam • ∑ k : S, u i k • (lam⁻¹ • y k) = ∑ k : S, u i k • y k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change lam • ((u i k : ℂ) • (lam⁻¹ • y k)) = (u i k : ℂ) • y k
        rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hlam, one_mul]
      rw [h_eq]
      exact hu.sum_smul_mem i
  simp only [IndexLe, h_carries]

/-- Under `T'_ξ = lam • T_ξ` (`lam ≠ 0`), evaluating `T'_ξ` on `lam⁻¹ • v` recovers `T_ξ v`
identically. -/
lemma scaleLift_lift_inv_smul {lam : ℂ} (hlam : lam ≠ 0) (ξ : T) (v : V) :
    (L.scaleLift lam).lift ξ (lam⁻¹ • v) = L.lift ξ v := by
  change lam • L.lift ξ (lam⁻¹ • v) = L.lift ξ v
  rw [map_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- **Terminal vector & archimedean transport (PR `#1426` §3):**
`T'_1 (lam⁻¹ • v) = T_1 v` identically before applying any `σ : ℂ ≃+* ℂ`, so `conjCoord`,
`normSqAt`, and `CovolumeLe` are preserved verbatim for every `lam ≠ 0` (even transcendental). -/
lemma scaleLift_conjCoord {lam : ℂ} (hlam : lam ≠ 0) (σ : ℂ ≃+* ℂ) (v : V) :
    (L.scaleLift lam).conjCoord σ (lam⁻¹ • v) = L.conjCoord σ v := by
  simp only [conjCoord, L.scaleLift_lift_inv_smul hlam]
  rfl

lemma scaleLift_normSqAt {lam : ℂ} (hlam : lam ≠ 0) (v : V) (σ : ℂ ≃+* ℂ) :
    (L.scaleLift lam).normSqAt (lam⁻¹ • v) σ = L.normSqAt v σ := by
  rw [normSqAt, normSqAt, L.scaleLift_conjCoord hlam]
  rfl

lemma scaleLift_covolumeLe_iff {S : Type} [Fintype S] [DecidableEq S] {lam : ℂ} (hlam : lam ≠ 0)
    {y : S → V} {c : ℝ} :
    (L.scaleLift lam).CovolumeLe (fun i ↦ lam⁻¹ • y i) c ↔ L.CovolumeLe y c := by
  have h_comp (σ : ℂ ≃+* ℂ) :
      ((L.scaleLift lam).conjCoord σ ∘ fun i ↦ lam⁻¹ • y i) = L.conjCoord σ ∘ y :=
    funext fun i ↦ L.scaleLift_conjCoord hlam σ (y i)
  simp only [CovolumeLe, h_comp]
  rfl

/-- Complementary auxiliary vectors transported by `lam⁻¹ • z` keep the exact same twisting scalars
`γ ξ` (PR `#1426` §3). -/
lemma scaleLift_auxiliary_mem {lam : ℂ} (hlam : lam ≠ 0) {ξ : T} {ι : PrimePadicIso} {γ : ℂ} {z : V} :
    γ • (L.scaleLift lam).lift ξ (lam⁻¹ • z) ∈ (L.scaleLift lam).lattice ξ ι ↔
      γ • L.lift ξ z ∈ L.lattice ξ ι := by
  rw [L.scaleLift_lift_inv_smul hlam]
  rfl

/-- **Volume & Gram ratio invariance (PR `#1426` §3):**
`Z'(ξ) = |lam| ^ (2 * dim V) * Z(ξ)`, so `Z'(1) / Z'(ξ) = Z(1) / Z(ξ)` identically for `lam ≠ 0`. -/
lemma scaleLift_volume {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] [One T] (L : TwistedLattice V T) (lam : ℂ) (ξ : T) :
    (L.scaleLift lam).volume ξ = (‖lam‖ : ℂ) ^ (2 * finrank ℂ V) * L.volume ξ := by
  have h_normDet : ((L.scaleLift lam).lift ξ).normDet = ‖lam‖ ^ finrank ℂ V * (L.lift ξ).normDet := by
    change (lam • L.lift ξ).normDet = _
    rw [LinearMap.normDet_smul]
  rw [volume, volume, h_normDet]
  push_cast
  ring

lemma scaleLift_volume_ratio {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] [One T] (L : TwistedLattice V T) {lam : ℂ} (hlam : lam ≠ 0) (ξ : T) :
    (L.scaleLift lam).volume 1 / (L.scaleLift lam).volume ξ = L.volume 1 / L.volume ξ := by
  rw [L.scaleLift_volume, L.scaleLift_volume]
  have hne : ((‖lam‖ : ℂ) ^ (2 * finrank ℂ V)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hlam))
  exact mul_div_mul_left _ _ hne

end TwistedLattice

/-! ### §§1–2 & §6: Common-period column identity, scalar transformation rule & obstructions -/

/-- **Normalization-independent column identity (PR `#1426` `physical-column-gauge-covariance.md`
§1 eqs. (1)–(4)):**
From the common-scalar physical identity `T_ξ ∘ P_map = H • Q ξ` (`H ≠ 0` independent of `ξ`, NOT
required to be algebraic), the gluing identity `A_glue ξ = r • Q ξ`, and first-block equivariance
`T_ξ ∘ e_proj = e_end ξ ∘ T_ξ` and `T_ξ ∘ ρ s = R ξ s ∘ T_ξ`, the column maps
`Y s := |G| • (e_proj ∘ ρ s ∘ ((r / H) • P_map))` satisfy
`T_ξ ∘ (c_ar • Y s) = c_ar • (|G| • (e_end ξ ∘ R ξ s ∘ A_glue ξ))` for every twist `ξ`,
translate `s`, and arithmetic multiplier `c_ar`, with `H` cancelling identically over `ℂ`, while
preserving `(c_ar • Y s).range = (e_proj ∘ ρ s ∘ P_map).range` whenever `c_ar ≠ 0`, `r ≠ 0`, and
`Fintype.card G ≠ 0`. -/
theorem column_identity_of_common_scalar {U V T G : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [Fintype G] {W : T → Type*}
    [∀ ξ, AddCommGroup (W ξ)] [∀ ξ, Module ℂ (W ξ)]
    (T_lift : ∀ ξ : T, V →ₗ[ℂ] W ξ) (P_map : U →ₗ[ℂ] V)
    (Q A_glue : ∀ ξ : T, U →ₗ[ℂ] W ξ)
    (ρ : G → V →ₗ[ℂ] V) (R : ∀ ξ : T, G → W ξ →ₗ[ℂ] W ξ)
    (e_proj : V →ₗ[ℂ] V) (e_end : ∀ ξ : T, W ξ →ₗ[ℂ] W ξ)
    (h_eq_e : ∀ ξ : T, T_lift ξ ∘ₗ e_proj = e_end ξ ∘ₗ T_lift ξ)
    (h_eq_ρ : ∀ (ξ : T) (s : G), T_lift ξ ∘ₗ ρ s = R ξ s ∘ₗ T_lift ξ)
    {H r : ℂ} (hH : H ≠ 0)
    (h_common : ∀ ξ : T, T_lift ξ ∘ₗ P_map = H • Q ξ)
    (h_glue : ∀ ξ : T, A_glue ξ = r • Q ξ) (c_ar : ℂ) :
    let Y : G → U →ₗ[ℂ] V := fun s ↦ (Fintype.card G : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ ((r / H) • P_map))
    let F_col : ∀ ξ : T, G → U →ₗ[ℂ] W ξ :=
      fun ξ s ↦ (Fintype.card G : ℂ) • (e_end ξ ∘ₗ R ξ s ∘ₗ A_glue ξ)
    (∀ (ξ : T) (s : G), T_lift ξ ∘ₗ (c_ar • Y s) = c_ar • F_col ξ s) ∧
    (c_ar ≠ 0 → r ≠ 0 → Fintype.card G ≠ 0 →
      ∀ s : G, LinearMap.range (c_ar • Y s) = LinearMap.range (e_proj ∘ₗ ρ s ∘ₗ P_map)) := by
  intro Y F_col
  refine ⟨fun ξ s ↦ ?_, fun hc hr hG s ↦ ?_⟩
  · ext u
    have h_e := LinearMap.congr_fun (h_eq_e ξ)
    have h_r := LinearMap.congr_fun (h_eq_ρ ξ s)
    have h_c := LinearMap.congr_fun (h_common ξ) u
    have h_g := LinearMap.congr_fun (h_glue ξ) u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h_e h_r h_c h_g
    simp only [Y, F_col, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, h_e, h_r, h_c, h_g,
      smul_smul]
    congr 1
    field_simp [hH]
  · set c_tot : ℂ := c_ar * (Fintype.card G : ℂ) * (r / H)
    have h_ne : c_tot ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc (Nat.cast_ne_zero.2 hG)) (div_ne_zero hr hH)
    have h_eq : c_ar • Y s = c_tot • (e_proj ∘ₗ ρ s ∘ₗ P_map) := by
      ext u
      simp only [Y, c_tot, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
        mul_assoc]
    rw [h_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨c_tot • u, by simp⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨c_tot⁻¹ • u, by simp [smul_smul, inv_mul_cancel₀ h_ne]⟩

/-- **Complete scalar transformation rule (PR `#1426` `physical-column-gauge-covariance.md`
§2 eqs. (5)–(6)):**
Under simultaneous convention rescalings `P' = η • P_map`, `T'_ξ = lam • T_lift ξ`,
`Q'_ξ = α • Q ξ`, `r' = β • r` (all nonzero and independent of `ξ`):
1. `H' := lam * η * α⁻¹ * H ≠ 0` satisfies `T'_ξ ∘ P' = H' • Q'_ξ`;
2. `Y'_s = (β * α * lam⁻¹) • Y_s`;
3. `T'_ξ ∘ Y'_s = (β * α) • (T_lift ξ ∘ Y_s)` (independent of `η`, `lam`, and `H`). -/
theorem scalar_transformation_rule {U V T G : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [Fintype G] {W : T → Type*}
    [∀ ξ, AddCommGroup (W ξ)] [∀ ξ, Module ℂ (W ξ)]
    (T_lift : ∀ ξ : T, V →ₗ[ℂ] W ξ) (P_map : U →ₗ[ℂ] V) (Q : ∀ ξ : T, U →ₗ[ℂ] W ξ)
    (ρ : G → V →ₗ[ℂ] V) (e_proj : V →ₗ[ℂ] V)
    {H r η lam α β : ℂ} (hH : H ≠ 0) (hη : η ≠ 0) (hlam : lam ≠ 0) (hα : α ≠ 0)
    (h_common : ∀ ξ : T, T_lift ξ ∘ₗ P_map = H • Q ξ) :
    let H' : ℂ := lam * η * α⁻¹ * H
    let Y : G → U →ₗ[ℂ] V := fun s ↦ (Fintype.card G : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ ((r / H) • P_map))
    let Y' : G → U →ₗ[ℂ] V :=
      fun s ↦ (Fintype.card G : ℂ) • (e_proj ∘ₗ ρ s ∘ₗ (((β * r) / H') • (η • P_map)))
    H' ≠ 0 ∧
    (∀ ξ : T, (lam • T_lift ξ) ∘ₗ (η • P_map) = H' • (α • Q ξ)) ∧
    (∀ s : G, Y' s = (β * α * lam⁻¹) • Y s) ∧
    (∀ (ξ : T) (s : G), (lam • T_lift ξ) ∘ₗ Y' s = (β * α) • (T_lift ξ ∘ₗ Y s)) := by
  intro H' Y Y'
  have hH' : H' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hlam hη) (inv_ne_zero hα)) hH
  have hY' (s : G) : Y' s = (β * α * lam⁻¹) • Y s := by
    ext u
    simp only [Y, Y', LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    dsimp only [H']
    field_simp [hH, hη, hlam, hα]
  refine ⟨hH', fun ξ ↦ ?_, hY', fun ξ s ↦ ?_⟩
  · ext u
    have hc := LinearMap.congr_fun (h_common ξ) u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hc, smul_smul]
    congr 1
    dsimp only [H']
    field_simp [hα]
  · rw [hY' s]
    ext u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    field_simp [hlam]

/-- **Nonvanishing of the common scalar `H` from nonzero spanning translate and `T_1` injectivity
(PR `#1426` `physical-column-gauge-covariance.md` §6, paragraph 2):**
if `T₁ (P_map u) = H • Q₁ u` for all `u`, `T₁` is injective, and some projected translate
`(e_proj ∘ ρ s ∘ P_map) u` is nonzero, then `H ≠ 0` (requiring no equivariance hypotheses). -/
lemma common_scalar_ne_zero_of_span_and_injective {U V W G : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T₁ : V →ₗ[ℂ] W) (P_map : U →ₗ[ℂ] V) (Q₁ : U → W)
    (ρ : G → V →ₗ[ℂ] V) (e_proj : V →ₗ[ℂ] V)
    {H : ℂ} (h_common : ∀ u : U, T₁ (P_map u) = H • Q₁ u)
    (h_inj : Function.Injective T₁)
    (h_span : ∃ (s : G) (u : U), (e_proj ∘ₗ ρ s ∘ₗ P_map) u ≠ 0) :
    H ≠ 0 := by
  rintro rfl
  obtain ⟨s, u, hne⟩ := h_span
  have hP0 : P_map u = 0 := h_inj (by simpa only [zero_smul, map_zero] using h_common u)
  exact hne (by simp [hP0])

/-- **Counterexample showing twist-dependent proportionality `H_j` is insufficient (PR `#1426`
`physical-column-gauge-covariance.md` §6, paragraph 3):**
for any prime `p` and `[PadicPlace p]`, on `V = ℂ` with twists `j : ℕ`, period `P = id`, upper
maps `Q j = id`, and lower maps `T j = p ^ (-j) • id`: every twist `j` has an individual nonzero
proportionality constant `H j = p ^ (-j)` (`T j ∘ P = H j • Q j`), yet NO nonzero vector
`v : ℂ` is `p`-adically integral under every `T j`. -/
theorem twistDependent_proportionality_counterexample {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] :
    let T_lift : ℕ → ℂ →ₗ[ℂ] ℂ := fun j ↦ ((p : ℂ) ^ (-(j : ℤ))) • LinearMap.id
    let H : ℕ → ℂ := fun j ↦ (p : ℂ) ^ (-(j : ℤ))
    (∀ j : ℕ, H j ≠ 0 ∧ T_lift j ∘ₗ LinearMap.id = H j • LinearMap.id) ∧
    ∀ v : ℂ, (∀ j : ℕ, ‖ιₚ (T_lift j v)‖ ≤ 1) → v = 0 := by
  intro T_lift H
  refine ⟨fun j ↦ ⟨zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero), by ext; simp [T_lift, H]⟩,
    fun v hv ↦ ?_⟩
  by_contra hv_ne
  have h_pos : 0 < ‖ιₚ v‖ := norm_pos_iff.2 ((map_ne_zero ιₚ).2 hv_ne)
  obtain ⟨j, hj⟩ := exists_nat_gt (‖ιₚ v‖⁻¹)
  have hj_pow : ‖ιₚ v‖⁻¹ < (p : ℝ) ^ j :=
    hj.trans (mod_cast Nat.lt_pow_self hp.out.one_lt)
  have h_le : ‖ιₚ (T_lift j v)‖ ≤ 1 := hv j
  have h_eq : ‖ιₚ (T_lift j v)‖ = (p : ℝ) ^ j * ‖ιₚ v‖ := by
    simp only [T_lift, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_mul, norm_mul,
      _root_.zpow_neg, zpow_natCast, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
      norm_p_eq_inv, inv_pow, inv_inv]
  rw [h_eq] at h_le
  have h_gt1 : 1 < (p : ℝ) ^ j * ‖ιₚ v‖ := (inv_lt_iff_one_lt_mul₀ h_pos).1 hj_pow
  linarith

end GaugeCovariance

end New

end
