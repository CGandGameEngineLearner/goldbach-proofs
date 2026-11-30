import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import New.Spanning.Unfolding.Packing

/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

section AmplitudeBounds

open Fintype NumberField

namespace New.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- Each coordinate of the product of the local Bessel functions is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselFn (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E → 𝔰.G₁ ↦ S.besselFn side y i := by
  fun_prop [besselFn]

/-- The kernel `y ↦ W(y) ⊗ W(γ⁻¹ y)^*` is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselKernel : Continuous (S.besselKernel side γ) := by fun_prop [besselKernel]

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [eNorm_eq_nnNorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnNorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.eNorm_integral_le_lintegral_eNorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end New.Filling

end AmplitudeBounds

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/

section UnipotentCovolume

namespace New.Filling

open NumberField MeasureTheory Matrix Complex Finset RealPlace Sum ENNReal Function Fintype
open scoped Pointwise

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod in
/-- Additivity of an entry in the row of e_a, for x and u in the Bessel unipotent group of G₁. Let
the column j be e*_a or free for the row (`IsFreeEntry`: e_b or e*_b with b > a, or a column of the
middle block). If the free entries of u vanish in the rows e_b with b > a and in the row e_b with
j = e*_b, and the entries of u at (e_b, e*_b), b > a, are real, then the (e_a, j) entry of x·u is
the sum of those of u and x. -/
lemma besselU_mul_apply_eq_add {𝔰 : Shape} (x u : (𝔰.middleGram (1 : ℂ)).besselU) {a : Fin 𝔰.ϱ}
    {j : 𝔰.BesselIndex} (hj : j = eStar a ∨ IsFreeEntry (a, j))
    (h_im : ∀ b : Fin 𝔰.ϱ, a < b →
      ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) (eStar b)).im = 0)
    (h_zero : ∀ (b : Fin 𝔰.ϱ) (k : 𝔰.BesselIndex), a < b ∨ j = eStar b → IsFreeEntry (b, k) →
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) k = 0) :
    (↑(x * u) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j =
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j := by
  set X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑x with hX
  set U' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑u with hU'
  -- It suffices that ((X − 1)(U' − 1))(e_a, j) = 0, and this holds term by term.
  suffices h_prod : ((X - 1) * (U' - 1)) (inl a) j = 0 by
    have h_ne : inl a ≠ j := by grind [IsFreeEntry]
    simpa [hX, hU', Matrix.one_apply, h_ne, sub_eq_iff_eq_add', mul_sub, sub_mul] using h_prod
  -- Outside the columns e*_d, the rows of U' that matter below are those of 1.
  have h_row (k l : 𝔰.BesselIndex) (hk : ∀ b, k = inl b → a < b ∨ j = eStar b)
      (hl : ∀ d, l ≠ eStar d) : U' k l = if k = l then 1 else 0 := by
    have h_low (hkl : BesselIndex.level l ≤ BesselIndex.level k) :
        U' k l = if k = l then 1 else 0 := mem_besselU.1 u.2 k l hkl
    rcases k with b | i | b <;> rcases l with b' | i' | b' <;>
      simp only [BesselIndex.level, elim_inl, elim_inr] at h_low <;>
      grind [IsFreeEntry]
  refine sum_eq_zero fun k _ ↦ mul_eq_zero.2 ?_
  by_cases hk : BesselIndex.level k ≤ BesselIndex.level (inl a : 𝔰.BesselIndex)
  · exact .inl (sub_eq_zero.2 (mem_besselU.1 x.2 _ k hk))
  -- Here k has higher level than e_a, and we show that U'(k, j) is the entry of 1.
  refine .inr (sub_eq_zero.2 ?_)
  have hk_row (b : Fin 𝔰.ϱ) (hb : k = inl b) : a < b ∨ j = eStar b :=
    .inl (by simpa [hb, BesselIndex.level] using hk)
  by_cases! hj_star : ∀ d, j ≠ eStar d
  · exact h_row k j hk_row hj_star
  obtain ⟨c, rfl⟩ := hj_star
  -- In the column e*_c use U' · (J U'ᴴ J) = 1.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  have h_inv : U' * (J * U'ᴴ * J) = 1 := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self u.1]
    exact u.1.1.mul_inv
  have h_unitary : ∑ d, U' k (inl d) * starRingEnd ℂ (U' (inl c) (eStar d)) + U' k (eStar c) =
      if k = eStar c then 1 else 0 := by
    simpa [Matrix.one_apply, J, Shape.Form.splitGram, h_row (inl c), Matrix.mul_apply] using
      congrFun₂ h_inv k (eStar c)
  have h_col (d : Fin 𝔰.ϱ) : U' k (inl d) = if k = inl d then 1 else 0 :=
    h_row k _ hk_row (by simp)
  rcases k with d | i | d
  · -- For c ≠ d one of the two entries is free, hence zero; for c = d the entry is real.
    have h_skew : starRingEnd ℂ (U' (inl c) (eStar d)) + U' (inl d) (eStar c) = 0 := by
      simpa [h_col] using h_unitary
    have had : a < d := by simpa [BesselIndex.level] using hk
    suffices U' (inl d) (eStar c) = 0 by simpa
    grind [conj_eq_iff_im, IsFreeEntry]
  · simpa [h_col] using h_unitary
  · simpa [h_col, Matrix.one_apply] using h_unitary

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The `h_β`-twisted
basis matrix `classBasis c` of the lattice of the class `c` is block-diagonal with
`diagonal (β ^ (ϱ - b))` on `e_b`, `M` on the middle block, and `diagonal (β ^ -(ϱ - b))` on `e*_b`,
where `genIndex (det M) = N ^ (-f)`. -/
lemma exists_classBasis_eq_fromBlocks {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} (c : S.Classes) :
    ∃ M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex (𝔸f E),
      (classBasis c).val =
        fromBlocks (diagonal fun b : Fin 𝔰.ϱ ↦ (S.defectIdele ^ (𝔰.ϱ - b.val)).val) 0 0
          (fromBlocks M 0 0
            (diagonal fun b : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - b.val))⁻¹).val)) ∧
      genIndex M.det = 1 / S.N ^ numInfPlaces E := by
  have h_d : S.defectDiag.val =
      fromBlocks (diagonal fun b : Fin 𝔰.ϱ ↦ (S.defectIdele ^ (𝔰.ϱ - b.val)).val) 0 0
        (fromBlocks 1 0 0
          (diagonal fun b : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - b.val))⁻¹).val)) := by
    apply Matrix.ext; intro p q
    rcases p with a | (a | a) | a <;> rcases q with b | (b | b) | b <;>
      simp [defectDiag, diagGL, diagonal_apply, Matrix.one_apply]
  have h_cb : (classBasis c).val =
      (toBesselH 𝔰 (S.N : 𝔸f E) c.out).val.val * S.defectDiag.val *
        (besselLatticeBasis 𝔰 S.piN).val := by
    simp [classBasis, latticeBasis, Matrix.mul_assoc]
  use ?_, by
    rw [h_cb, h_d]
    simp [Matrix.fromBlocks_multiply, toBesselH, besselLatticeBasis]
    rfl
  -- det M is the determinant of the unitary representative of c over the conjugate of `S.piN`.
  have h_unitary : genIndex c.out.val.val.det = 1 := by
    have h_sq : genIndex c.out.val.val.det ^ 2 = 1 := by
      simpa [← sq] using congrArg (fun A ↦ genIndex (det A)) c.out.2
    exact (pow_eq_one_iff_of_nonneg (genIndex_pos c.out.val.det).le two_ne_zero).1 h_sq
  have h_norm : genIndex (S.piN : 𝔸f E) = S.N ^ numInfPlaces E := by
    have h_sq : genIndex (S.piN * star S.piN.val : 𝔸f E) = genIndex (S.N : 𝔸f E) :=
      congrArg genIndex S.piN_mul_star
    simpa [genIndex_natCast, ← sq, (genIndex_pos S.piN).le] using h_sq
  simp [h_unitary, h_norm]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `γ` lie in
`S.classUnipotent c`, the rational unipotent elements that the representative of the class `c`
conjugates into the principal congruence subgroup of level `S.M`. Then the row of γ − 1 at e_a,
divided by `S.M` and scaled by `β ^ -(ϱ - a)`, has integral coordinates in `classBasis c`. -/
lemma classUnipotent_sub_one_div_M_row_integral {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
    ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
      (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
        (classBasis c).val) j ∈ Ô E := by
  -- Conjugation by the basis turns γ into `S.translateByClassReps c c γ`, which lies in
  -- `S.principalLevel`.
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c γ
  have h_conj : finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) *
      (classBasis c).val = (classBasis c).val * S.ideleM⁻¹ • (k - 1) := by
    simp [k, coe_translateByClassReps, Matrix.map_sub, -Nat.cast_mul, sub_mul, mul_assoc, mul_sub]
    rfl
  have h_level : S.translateByClassReps c c γ ∈ S.principalLevel := γ.2.2
  have h_int : (S.ideleM⁻¹ • (k - 1)) (inl a) j ∈ Ô E :=
    (S.principalLevel_eq_unitaryLevel.le h_level).2 _ j
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← mul_apply_eq_vecMul, h_conj]
  have h_row : ((classBasis c).val * S.ideleM⁻¹ • (k - 1)) (inl a) j =
      (S.defectIdele ^ (𝔰.ϱ - a.val)).val * (S.ideleM⁻¹ • (k - 1)) (inl a) j := by
    rw [h_basis, Matrix.mul_apply]
    simp [Matrix.diagonal_apply]
  rw [h_row, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  exact h_int

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section FreeBlock

variable {R : Type*} [CommRing R] {𝔰 : Shape} {b : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
  {M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R}

open scoped Classical in
/-- If `b` is block-diagonal with inverse diagonal blocks `d, d'` on the hyperbolic blocks and `M`
on the middle block, then its square block on the free columns (`IsFreeEntry`) of row `e_a` has
determinant `b.det` (which equals `M.det`). -/
lemma det_toSquareBlockProp_isFreeEntry {d d' : Fin 𝔰.ϱ → R} (hd : ∀ b : Fin 𝔰.ϱ, d b * d' b = 1)
    (hb : b = fromBlocks (diagonal d) 0 0 (fromBlocks M 0 0 (diagonal d'))) (a : Fin 𝔰.ϱ) :
    (b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j)).det = b.det := by
  have h_rest_diag : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)) =
      diagonal (fun j : {j : 𝔰.BesselIndex // ¬IsFreeEntry (a, j)} ↦ b j j) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with i | (i | i) | i <;> rcases j with j | (j | j) | j <;>
      simp [toSquareBlockProp, hb, diagonal_apply] at hi hj ⊢
  have h_rest_det : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)).det = 1 := by
    rw [h_rest_diag, det_diagonal]
    let e : {j : 𝔰.BesselIndex // ¬IsFreeEntry (a, j)} ≃
        {k : Fin 𝔰.ϱ // k ≤ a} ⊕ {k : Fin 𝔰.ϱ // k ≤ a} :=
      { toFun := fun ⟨j, hj⟩ ↦ match j with
          | .inl k => .inl ⟨k, by grind⟩
          | .inr (.inl _) => False.elim (by grind)
          | .inr (.inr k) => .inr ⟨k, by grind⟩
        invFun := fun s ↦ match s with
          | .inl ⟨k, hk⟩ => ⟨.inl k, by grind⟩
          | .inr ⟨k, hk⟩ => ⟨.inr (.inr k), by grind⟩
        left_inv := fun ⟨j, hj⟩ ↦ by rcases j with k | (k | k) | k <;> simp at hj ⊢
        right_inv := fun s ↦ by rcases s with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rfl }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun ⟨k, hk⟩ _ ↦ ?_
    simp [e, hb, hd k]
  have h_triangular : ∀ i, ¬IsFreeEntry (a, i) → ∀ j, IsFreeEntry (a, j) → b i j = 0 := by
    intro i hi j hj
    rcases i with i | (i | i) | i <;> rcases j with j | (j | j) | j <;>
      simp [hb, diagonal_apply] at hi hj ⊢ <;> omega
  rw [b.twoBlockTriangular_det (fun j ↦ IsFreeEntry (a, j)) h_triangular, h_rest_det, mul_one]

open scoped Classical in
/-- If `b` is block-diagonal with diagonal hyperbolic blocks and `M` on the middle block, then the
entries of `l ᵥ* b` in the free columns (`IsFreeEntry`) of row `e_a` depend only on the entries of
`l` in these columns. -/
lemma transpose_toSquareBlockProp_mulVec {d d' : Fin 𝔰.ϱ → R}
    (hb : b = fromBlocks (diagonal d) 0 0 (fromBlocks M 0 0 (diagonal d')))
    (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → R) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j))ᵀ *ᵥ l ∘ Subtype.val) j =
      (l ᵥ* b) j := by
  refine sum_of_injective _ Subtype.val_injective _ _ ?_ fun k ↦ mul_comm _ (l k)
  intro k hk
  rcases k with k | (k | k) | k <;> rcases j with ⟨j | (j | j) | j, hj⟩ <;>
    simp [hb, diagonal_apply] at hk hj ⊢
  · rintro rfl; exact absurd hj (not_lt.2 hk)
  · rintro rfl; exact absurd hj (not_lt.2 hk)

end FreeBlock

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The embedding of `S.classUnipotent c` into the real unipotent group 𝖴_∞, the product over the
infinite places of the Bessel unipotent group of G₁. -/
noncomputable def classUnipotentToInf (c : S.Classes) :
    S.classUnipotent c →* InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU :=
  .mk' (fun γ v ↦ ⟨S.ratToInf γ v, γ.2.1.ratToInf_mem_agreeWithOneOn v⟩) (by aesop)

lemma coe_classUnipotentToInf_apply {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E) :
    (classUnipotentToInf c γ v : 𝔰.G₁) = S.ratToInf γ v := rfl

lemma classUnipotentToInf_injective (c : S.Classes) : Injective (classUnipotentToInf c) := by
  intro _
  simp [funext_iff, coe_classUnipotentToInf_apply, ← SetLike.coe_eq_coe, GeneralLinearGroup.ext_iff,
    (RingHom.injective _).eq_iff]

/-- The free entries (`IsFreeEntry`) of the row e_a of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def freeRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) : ℂ :=
  (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j

/-- The imaginary parts of the entry at (e_a, e*_a) of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def imRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (v : InfinitePlace E) : ℝ :=
  ((u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)).im

/-- The coordinates of a point `u` of the real unipotent group 𝖴_∞, grouped by rows: for each row
e_a, its free entries (`freeRowCoords`) and the imaginary parts of its entry at e*_a
(`imRowCoords`), at all infinite places. -/
def rowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    (∀ a : Fin 𝔰.ϱ, {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) ×
      (Fin 𝔰.ϱ → InfinitePlace E → ℝ) :=
  (freeRowCoords u, imRowCoords u)

omit [CMType E] in
open scoped Classical in
/-- The map `rowCoords` sends a point of the real unipotent group 𝖴_∞ to the free entries of its
rows e_a and the imaginary parts (real numbers) of its entries at (e_a, e*_a), at all infinite
places of `E`. It carries the product over the infinite places of the Haar measure `besselHaar` to
Lebesgue measure on these coordinates. -/
lemma measurePreserving_rowCoords [NumberField E] :
    MeasurePreserving (rowCoords (E := E) (𝔰 := 𝔰)) (.pi fun _ ↦ 𝔰.besselHaar)
      (volume.prod volume) := by
  -- Use `measurePreserving_freeEntries_besselHaar` at each place, then regroup the coordinates by
  -- rows instead of places.
  exact ((((measurePreserving_sigma
    (.symm (.subtypeProdEquivSigmaSubtype fun a j ↦ IsFreeEntry (𝔰 := 𝔰) (a, j)))).comp
      measurePreserving_flip).prod measurePreserving_flip).comp
        (measurePreserving_arrowProdEquivProdArrow ..)).comp
    (measurePreserving_pi _ _ fun _ : InfinitePlace E ↦ measurePreserving_freeEntries_besselHaar)

/-- Unfolding. Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The
cutoff `S.classCutoff c` is a measurable function G_∞ → [0, ∞], on tuples `y` of points of `G₁` at
the infinite places, whose left translates under the congruence group `S.classUnipotent c` of
rational unipotent elements add up to `1`. Let `B` be a measurable subset of the real unipotent
group 𝖴_∞ that meets each coset `u Γ` of the image `Γ` of `S.classUnipotent c` under
`classUnipotentToInf c` in exactly one point. Then the integral over 𝖴_∞ of
`u ↦ S.classCutoff c (u y)` is the measure of `B`, both for the product of the Haar measures
`𝔰.besselHaar`. -/
lemma lintegral_classCutoff_eq_measure [LocallyUnramifiedCM E] [S.IsAdmissible] (c : S.Classes)
    (y : InfinitePlace E → 𝔰.G₁)
    {B : Set (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)} (hB_meas : MeasurableSet B)
    (hB_unique : ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
      ∃! γ : (classUnipotentToInf c).range, u * γ ∈ B) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      Measure.pi (fun _ ↦ 𝔰.besselHaar) B := by
  let Γ : Subgroup (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    (classUnipotentToInf c).range
  -- The inverse of `B` is a fundamental domain for the left translations by `Γ`.
  have h_fund : IsFundamentalDomain Γ B⁻¹ (.pi fun _ ↦ 𝔰.besselHaar) :=
    .mk' hB_meas.inv.nullMeasurableSet fun u ↦
      ((Equiv.inv Γ).existsUnique_congr fun γ ↦ by simp [Subgroup.smul_def]).1 (hB_unique u⁻¹)
  have h_sum (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
      ∑' γ : Γ, S.classCutoff c (fun v ↦ (γ • u) v * y v) = 1 := by
    rw [← ((classUnipotentToInf c).ofInjective (classUnipotentToInf_injective c)).tsum_eq,
      ← tsum_classCutoff_eq_one c fun v ↦ u v * y v]
    exact tsum_congr fun γ ↦ congrArg (S.classCutoff c) (funext fun v ↦ mul_assoc ..)
  have : Countable Γ := (classUnipotentToInf c).rangeRestrict_surjective.countable
  have : MeasurableConstSMul Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    ⟨fun γ ↦ measurable_const_mul γ.val⟩
  have : SMulInvariantMeasure Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
      (.pi fun _ ↦ 𝔰.besselHaar) :=
    ⟨fun γ s _ ↦ measure_preimage_mul _ γ.val s⟩
  -- The translates of the cutoff add up to 1, and the measure is inversion invariant.
  rw [h_fund.lintegral_eq_tsum'', ← lintegral_tsum (by fun_prop), lintegral_congr h_sum]
  simp

/-- Let `γ ∈ S.classUnipotent c`. If, at an infinite place `v`, right multiplication by `γ` adds the
(e_a, e*_a) entry of `γ` to that of every unipotent `x`, then the (e_a, e*_a) entry of `γ` divided
by the level `S.M` is skew: the complex conjugation `star` of the CM field `E` changes its sign. -/
lemma star_inv_mul_apply_eStar_eq_neg {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E)
    (a : Fin 𝔰.ϱ)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    star ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) =
      -((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  -- Take x = γ⁻¹ = J γᴴ J.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := classUnipotentToInf c γ v
  have h_inv : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      Y (inl a) (eStar a) + (J * Yᴴ * J) (inl a) (eStar a) := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self]
    simpa using h_add (classUnipotentToInf c γ v)⁻¹
  apply (Φ v).injective
  simpa [Matrix.mul_apply, J, Y, coe_classUnipotentToInf_apply, basisScale, Complex.ext_iff,
    self_eq_neg, ← two_mul, Nat.Prime.ne_zero, -ofReal_div] using h_inv

/-- For admissible `S` and `γ ∈ S.classUnipotent c`, the (e_a, e*_a) entry of `γ` divided by `S.M`
is divisible by `β ^ (2 * (ϱ - a))` in `Ô E`. -/
lemma isIntegral_inv_mul_apply_eStar {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) :
    ((S.defectIdele ^ (2 * (𝔰.ϱ - a.val)))⁻¹ : (𝔸f E)ˣ).val *
      algebraMap E (𝔸f E)
        ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) ∈ Ô E := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  have h_int := classUnipotent_sub_one_div_M_row_integral γ a (eStar a)
  have h_vec :
      (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
        (classBasis c).val) (eStar a) =
        algebraMap E (𝔸f E)
          ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) *
          ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val := by
    rw [h_basis]
    simp [vecMul, dotProduct, eStar, finAdeleMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h_vec] at h_int
  have h_pow : ((S.defectIdele ^ (2 * (𝔰.ϱ - a.val)))⁻¹ : (𝔸f E)ˣ).val =
      ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
        ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val := by
    rw [← Units.val_mul, ← mul_inv, ← pow_add, two_mul]
  rw [h_pow]
  simpa [mul_assoc, mul_comm] using h_int

open scoped Classical in
/-- The volume of the fundamental domain for the free entries (`IsFreeEntry`) of the row e_a, of
which there are 2(ϱ − 1 − a) + k + 1, is `(∏ v, S.M ^ 2 / S.frameScaleSq v a) / volÔ E` to that
power. Here `S.basisScale v j` is the scale of the basis vector `j` at the place `v`,
`S.frameScaleSq v a` is the square of the scale of e_a, `S.M` is the level, and `volÔ E` is
2^r₂/√|disc E|, with r₂ the number of complex places. -/
lemma prod_norm_basisScale_sq_div_eq (S : Filling E 𝔰) (a : Fin 𝔰.ϱ) :
    (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
        (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
        (1 / (S.N : ℝ) ^ numInfPlaces E) /
        volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
  -- `↓` splits the product and the count over the three blocks before they are simplified.
  simp [div_pow, prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Fintype.card_subtype, card_filter, basisScale, ↓prod_sum_type,
    ← prod_subtype _ mem_filter_univ, ↓sum_sum_type, prod_filter, filter_lt_eq_Ioi, mul_pow,
    pow_right_comm _ _ 2, prod_ite]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

/-- The number `S.unipotentCovolume` is the product, over the rows e_a, of the covolumes of the
lattice of free entries and of the lattice of imaginary parts at e*_a. -/
lemma unipotentCovolume_eq_prod (S : Filling E 𝔰) :
    S.unipotentCovolume =
      (∏ a : Fin 𝔰.ϱ,
          ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
            (a.rev + (𝔰.k + 1) + a.rev : ℕ) *
            S.defectNorm ^ ((𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev))) *
        ∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
          √√|NumberField.discr E| * S.defectNorm ^ (𝔰.ϱ - a.val)) := by
  have h_exponent (k : ℕ) (a : Fin 𝔰.ϱ) :
      k + 2 * (𝔰.ϱ - a) = a.rev + (k + 1) + a.rev + 1 := by grind
  have h_def_exp :
      (∑ a : Fin 𝔰.ϱ, (𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev)) +
        ∑ a : Fin 𝔰.ϱ, (𝔰.ϱ - a.val) = S.frameScaleDefectExp := by
    rw [frameScaleDefectExp, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, zero_mul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.val_castSucc, h_exponent 𝔰.k a]
    ring
  have h_def_prod :
      (∏ a : Fin 𝔰.ϱ, S.defectNorm ^ ((𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev))) *
        (∏ a : Fin 𝔰.ϱ, S.defectNorm ^ (𝔰.ϱ - a.val)) = S.defectNorm ^ S.frameScaleDefectExp := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, h_def_exp]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm, h_def_prod,
    unipotentCovolume, mul_div_right_comm]
  congr 1
  rw [← sum_range_reflect, sum_range, frameScaleProd, prod_comm, Fin.prod_univ_castSucc]
  simp [div_pow, pow_mul', prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Finset.sum_add_distrib, mul_pow, abs_div, pow_right_comm _ _ 2,
    pow_succ _ (_ + _), prod_pow_eq_pow_sum, h_exponent]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

lemma inl_ne_coe_isFreeEntry (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    inl a ≠ j.val := by grind

lemma coe_isFreeEntry_ne_eStar (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    j.val ≠ eStar a := by grind

omit [CMType E] in
lemma rowCoords_one : rowCoords (1 : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) = 0 := by
  simp [rowCoords, freeRowCoords, imRowCoords, Prod.ext_iff, funext_iff, inl_ne_coe_isFreeEntry]

omit [CMType E] in
lemma rowCoords_injective : Injective (rowCoords (E := E) (𝔰 := 𝔰)) := by
  intro u u' h_eq
  obtain ⟨h_free, h_im⟩ := Prod.ext_iff.1 h_eq
  exact funext fun v ↦ injective_freeEntries_besselU (Prod.ext
    (funext fun ⟨(a, j), hj⟩ ↦ congrFun₂ (congrFun h_free a) ⟨j, hj⟩ v)
    (funext fun a ↦ congrFun₂ h_im a v))

omit [CMType E] in
/-- If the free entries (`freeRowCoords`) and the imaginary parts of the (e_d, e*_d) entry
(`imRowCoords`) of `u` vanish in every row e_d with d > a, then the free entries of `x * u` in the
row e_a are the sum of those of `u` and of `x`. -/
lemma rowCoords_mul_fst (x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
    {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
    (h_free : ∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) :
    freeRowCoords (x * u) a = freeRowCoords u a + freeRowCoords x a := by
  funext j v
  refine besselU_mul_apply_eq_add (x v) (u v) (.inr j.2) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  -- If the free column `j` is e*_d, then d > a.
  grind

omit [CMType E] in
/-- If the free entries of `u` vanish in the rows e_d with d ≥ a and the imaginary parts at
(e_d, e*_d) vanish for d > a, then at each place right multiplication by `u` adds the (e_a, e*_a)
entry of `u` to that of `x`. -/
lemma mul_apply_eStar_of_rowCoords {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU}
    {a : Fin 𝔰.ϱ} (h_free : ∀ d : Fin 𝔰.ϱ, a ≤ d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) (v : InfinitePlace E)
    (x : (𝔰.middleGram (1 : ℂ)).besselU) :
    (↑(x * u v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) := by
  refine besselU_mul_apply_eq_add x (u v) (.inl rfl) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  simpa [le_iff_lt_or_eq] using hd

section Lattices

/-! In this section `c` is a class and e_a is a row; `S` is admissible unless this is omitted. -/

open scoped Classical

lemma isUnit_det_freeBlock_aux (c : S.Classes) (a : Fin 𝔰.ϱ) :
    IsUnit ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ.det := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [det_transpose, det_toSquareBlockProp_isFreeEntry (fun b ↦ by simp [← mul_pow]) h_basis]
  exact (isUnit_iff_isUnit_det _).1 (classBasis c).isUnit

/-- The transpose of the square block of the lattice basis `classBasis c` on the free columns
(`IsFreeEntry`) of the row e_a, scaled by `β ^ -(ϱ - a)`, as an invertible matrix. -/
noncomputable def freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    GL {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} (𝔸f E) :=
  diagGL (fun _ : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} ↦ (S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹) *
    .mk'' ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ
      (isUnit_det_freeBlock_aux c a)

lemma freeBlock_mulVec (c : S.Classes) (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → 𝔸f E)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((freeBlock c a).val *ᵥ l ∘ Subtype.val) j =
      ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val * (l ᵥ* (classBasis c).val) j := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [freeBlock, Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.val_mk'',
    show (diagGL (fun _ : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} ↦
      (S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹)).val =
      diagonal (fun _ ↦ ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val) from rfl,
    mulVec_diagonal, transpose_toSquareBlockProp_mulVec h_basis a l j]

lemma card_isFreeEntry (a : Fin 𝔰.ϱ) :
    Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} = a.rev + (𝔰.k + 1) + a.rev := by
  simp [Fintype.card_subtype, card_filter, ↓sum_sum_type, filter_lt_eq_Ioi, Fin.val_rev, Shape.k]
  omega

lemma genIndex_det_freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    genIndex (freeBlock c a).val.det =
      S.defectNorm⁻¹ ^ ((𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev)) *
        (1 / S.N ^ numInfPlaces E) := by
  obtain ⟨M, h_basis, h_index⟩ := exists_classBasis_eq_fromBlocks c
  have h_det_b : (classBasis c).val.det = M.det := by
    rw [h_basis, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_diagonal, det_diagonal,
      mul_left_comm, ← Finset.prod_mul_distrib]
    simp [← mul_pow]
  have h_det : (freeBlock c a).val.det =
      ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val ^
          Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} * M.det := by
    rw [freeBlock, Units.val_mul, det_mul,
      show (diagGL (fun _ : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} ↦
        (S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹)).val =
        diagonal (fun _ ↦ ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val) from rfl,
      det_diagonal, Finset.prod_const, Finset.card_univ, GeneralLinearGroup.val_mk'', det_transpose,
      det_toSquareBlockProp_isFreeEntry (fun b ↦ by simp [← mul_pow]) h_basis, h_det_b]
  have h_inv_def : genIndex S.defectIdele⁻¹.val = S.defectNorm⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
  have h_inv_gen : genIndex ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val =
      S.defectNorm⁻¹ ^ (𝔰.ϱ - a.val) := by
    rw [show ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ) = S.defectIdele⁻¹ ^ (𝔰.ϱ - a.val) from
      inv_pow _ _, Units.val_pow_eq_pow_val, map_pow, h_inv_def]
  rw [h_det, map_mul, map_pow, h_inv_gen, ← pow_mul, card_isFreeEntry, h_index]

variable (S) in
/-- For each `a`, the scales `S.M / S.basisScale v (inl a) * S.basisScale v j` are nonzero for all
infinite places `v` and all `j` with `IsFreeEntry (a, j)`. Here `inl a` indexes the basis vector
e_a. So this family of scales is a unit. -/
lemma isUnit_basisScale_ratio (a : Fin 𝔰.ϱ) :
    IsUnit fun (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) ↦
      (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j := by
  simp [Nat.Prime.ne_zero, Pi.isUnit_iff]

/-- The lattice of free entries of the row e_a for the class `c`: the vectors with entries
`S.M / S.basisScale v e_a * S.basisScale v j * Φ v (x j)`, for the rational vectors `x` on the free
columns `j` such that `freeBlock c a *ᵥ x` is integral. Here `S.basisScale v j` is the scale of the
basis vector `j` at the infinite place `v`, and `Φ v` is the chosen complex embedding at `v`. -/
noncomputable def freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    AddSubmonoid ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) :=
  (Variety.classLattice (freeBlock c a)⁻¹ ⊥
    (ContinuousLinearEquiv.smulLeft (isUnit_basisScale_ratio S a).unit)).toAddSubmonoid

/-- Let `S` be a filling of shape `𝔰` over the CM field `E` containing a primitive 5040th root of
unity, with `S` admissible. For `c` in `S.Classes`, the lattice `freeLattice c a` of free entries of
the row e_a has a measurable strict fundamental domain. -/
lemma exists_fundamental_domain_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    ∃ F : Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ),
      MeasurableSet F ∧
      volume.real F =
        ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ) *
          S.defectNorm ^ ((𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev)) ∧
      ∀ x : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ,
        ∃! l : freeLattice c a, l.val + x ∈ F := by
  obtain ⟨F, hF_meas, hF_vol, hF_fund⟩ :=
    exists_fundamental_domain_classLattice _ (isUnit_basisScale_ratio S a) (freeBlock c a)
  refine ⟨F, hF_meas, ?_, hF_fund⟩
  rw [hF_vol, genIndex_det_freeBlock, ← prod_norm_basisScale_sq_div_eq S a]
  rw [inv_pow]
  field_simp [S.defectNorm_pos.ne', volÔ_ne_zero (E := E), Nat.Prime.ne_zero]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The free entries
(`IsFreeEntry`) of the row e_a of the real image of any `γ ∈ S.classUnipotent c` lie in
`freeLattice c a`, the lattice of rescaled rational vectors `x` on the free columns with
`freeBlock c a *ᵥ x` integral. -/
lemma rowCoords_fst_mem_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c) :
    freeRowCoords (classUnipotentToInf c γ) a ∈ freeLattice c a := by
  let row : 𝔰.BesselIndex → 𝔸f E :=
    finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a)
  have h_int (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
      ((freeBlock c a).val *ᵥ row ∘ Subtype.val) j ∈ Ô E := by
    simpa only [freeBlock_mulVec] using classUnipotent_sub_one_div_M_row_integral γ a j
  refine ⟨_, torsionClass_eq_zero.2 h_int, ?_⟩
  have hM : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
  simp [funext_iff, mul_assoc, freeRowCoords, coe_classUnipotentToInf_apply,
    inl_ne_coe_isFreeEntry, field, -Nat.cast_mul]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Fix a class `c` and
a row e_a; its free columns (`IsFreeEntry`) are e_b and e*_b with b > a and the middle block. Let
`l` lie in `freeLattice c a`: its entries are the rescaled complex embeddings of a rational vector
`x` on the free columns with `freeBlock c a *ᵥ x` integral. Then `l` is the vector of free entries
in the row e_a of the real image of some `γ ∈ S.classUnipotent c`, for which all coordinates
`rowCoords` vanish in the rows e_d with d > a. -/
lemma exists_rowCoords_fst_eq [LocallyUnramifiedCM E] (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ}
    (hl : l ∈ freeLattice c a) :
    ∃ γ : S.classUnipotent c,
      freeRowCoords (classUnipotentToInf c γ) a = l ∧
      (∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords (classUnipotentToInf c γ) d = 0) ∧
      ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨x, hx, hxl⟩ := hl
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← extend_comp Subtype.val_injective x 0] at hx hxl
  -- `x`, extended by zero off the free positions, has `β ^ -(ϱ - a)`-scaled integral coordinates.
  have hx_int :
      ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val •
        (algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val) ∈
      intVectors (Ô E) 𝔰.BesselIndex := by
    intro j
    by_cases hj : IsFreeEntry (a, j)
    · rw [Pi.smul_apply, smul_eq_mul, ← freeBlock_mulVec c a _ ⟨j, hj⟩]
      exact torsionClass_eq_zero.1 hx _
    · have h_zero : (algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val) j = 0 := by
        have h_ext : extend Subtype.val x 0 j = 0 := extend_val_apply' (g := x) hj
        rcases j with b | (b | b) | b
        · simp [h_basis, vecMul, dotProduct, diagonal_apply, h_ext]
        · exact False.elim (hj (by simp [IsFreeEntry]))
        · exact False.elim (hj (by simp [IsFreeEntry]))
        · simp [h_basis, vecMul, dotProduct, diagonal_apply, h_ext]
      simp [h_zero]
  -- In the rows e_d, γ differs from 1 only in the row e_a and the column e*_a.
  obtain ⟨γ, hγ⟩ :=
    exists_eichler_classUnipotent c a (fun _ hj ↦ extend_val_apply' (g := x) hj) hx_int 0 (by simp)
  refine ⟨γ, ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · simp [funext_iff, mul_assoc, ← hxl, freeRowCoords, coe_classUnipotentToInf_apply, basisScale,
      field, inl_ne_coe_isFreeEntry, coe_isFreeEntry_ne_eStar, hγ]
  · have h_col (j : {j : 𝔰.BesselIndex // IsFreeEntry (d, j)}) : j.val ≠ eStar a := by grind
    simp [funext_iff, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ,
      h_col, hd.ne']
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd.ne']

/-- The `h_β`-twisted skew fractional lattice at row `a`: rescaled imaginary parts of skew elements
`s ∈ E` divisible by `S.defectIdele ^ (2 * (ϱ - a))` in `Ô E` (requires no `defectIdele_mem_Ô`). -/
def imSkewLatticeDefect (S : Filling E 𝔰) (a : Fin 𝔰.ϱ) : AddSubgroup (InfinitePlace E → ℝ) where
  carrier := {l | ∃ s : E, star s = -s ∧
    ((S.defectIdele ^ (2 * (𝔰.ϱ - a.val)))⁻¹ : (𝔸f E)ˣ).val * algebraMap E (𝔸f E) s ∈ Ô E ∧
    (fun v : InfinitePlace E ↦ S.M / S.frameScaleSq v a * (Φ v s).im) = l}
  zero_mem' := ⟨0, by simp, by simp, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨s₁, hs₁, h₁, rfl⟩ ⟨s₂, hs₂, h₂, rfl⟩
    refine ⟨s₁ + s₂, by simp [hs₁, hs₂, add_comm], ?_, by ext; simp [mul_add]⟩
    simpa [mul_add] using add_mem h₁ h₂
  neg_mem' := by
    rintro _ ⟨s, hs, h, rfl⟩
    refine ⟨-s, by simp [hs], ?_, by ext; simp⟩
    simpa using neg_mem h

/-- The `h_β`-twisted skew fractional lattice `S.imSkewLatticeDefect a` has a measurable strict
fundamental domain of volume `(∏ v, |S.M / S.frameScaleSq v a|) * √√|discr E| * S.defectNorm ^ (ϱ - a)`.
Works for arbitrary fractional `S.defectIdele` (integral, inverse-integral, or mixed). -/
lemma exists_fundamental_domain_imSkewLatticeDefect [LocallyUnramifiedCM E] (a : Fin 𝔰.ϱ) :
    ∃ F' : Set (InfinitePlace E → ℝ),
      MeasurableSet F' ∧
      volume.real F' = (∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
        √√|NumberField.discr E| * S.defectNorm ^ (𝔰.ϱ - a.val) ∧
      ∀ x : InfinitePlace E → ℝ, ∃! l : S.imSkewLatticeDefect a, l.val + x ∈ F' := by
  let t : InfinitePlace E → ℝ := fun v ↦ S.M / S.frameScaleSq v a
  have ht : ∀ v : InfinitePlace E, t v ≠ 0 := by simp [t, Nat.Prime.ne_zero]
  obtain ⟨F₀, hF₀_meas, hF₀_vol, hF₀_fund⟩ := exists_fundamental_domain_im_skew t ht
  let r : ℕ := 𝔰.ϱ - a.val
  let N : ℕ := S.defectDenCard ^ (2 * r)
  have hN_pos : 0 < N := pow_pos S.defectDenCard_pos (2 * r)
  have hN_ne_E : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  let uN : (𝔸f E)ˣ := principalIdele (Units.mk0 (N : E) hN_ne_E)
  let u : (𝔸f E)ˣ := uN * S.defectIdele ^ (2 * r)
  have hu_mem : u.val ∈ Ô E := by
    have h_eq : u.val = (((S.defectDenCard : ℕ) : 𝔸f E) * S.defectIdele.val) ^ (2 * r) := by
      change algebraMap E (𝔸f E) (N : E) * (S.defectIdele ^ (2 * r)).val = _
      rw [map_natCast, Units.val_pow_eq_pow_val, mul_pow]
      simp [N]
    rw [h_eq]
    exact pow_mem S.defectDenCard_mul_defectIdele_mem_Ô (2 * r)
  have hu_star : star u = u := by
    have huN_star : star uN = uN := Units.ext (by
      change star (algebraMap E (𝔸f E) (N : E)) = algebraMap E (𝔸f E) (N : E)
      simp)
    rw [star_mul, star_pow, S.star_defectIdele, huN_star, mul_comm]
  have hu_inv_star : star u⁻¹.val = u⁻¹.val := by
    simpa using congrArg Units.val (show star u⁻¹ = u⁻¹ by rw [star_inv, hu_star])
  have h_gen_uN : genIndex uN.val = (N : ℝ) ^ (2 * numInfPlaces E) := by
    rw [genIndex_eq_inv_finIdeleAbs uN, finIdeleAbs_principalIdele]
    have hnorm : Algebra.norm ℚ (N : E) = (N : ℚ) ^ Module.finrank ℚ E := by
      simpa using Algebra.norm_algebraMap (R := ℚ) (S := E) (N : ℚ)
    simp only [Units.val_mk0, hnorm, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) N), finrank_eq_two_mul_card_infinitePlace]
    push_cast
    rw [inv_inv]
  -- Rescale `S.imSkewLatticeDefect a` by `N` into `L₁ ≤ L₀ = imSkewLattice t`.
  let L₀ : AddSubgroup (InfinitePlace E → ℝ) := imSkewLattice t
  let L₁ : AddSubgroup (InfinitePlace E → ℝ) :=
    { carrier := {l | ∃ s : 𝓞 E, star s = -s ∧
        u⁻¹.val * algebraMap E (𝔸f E) s.val ∈ Ô E ∧
        (fun v : InfinitePlace E ↦ t v * (Φ v s.val).im) = l}
      zero_mem' := ⟨0, by simp, by simp, by ext; simp⟩
      add_mem' := by
        rintro _ _ ⟨s₁, hs₁, h₁, rfl⟩ ⟨s₂, hs₂, h₂, rfl⟩
        refine ⟨s₁ + s₂, by simp [hs₁, hs₂, add_comm], ?_, by ext; simp [mul_add]⟩
        simpa [mul_add] using add_mem h₁ h₂
      neg_mem' := by
        rintro _ ⟨s, hs, h, rfl⟩
        refine ⟨-s, by simp [hs], ?_, by ext; simp⟩
        simpa using neg_mem h }
  have hL₁_iff (l : InfinitePlace E → ℝ) :
      l ∈ S.imSkewLatticeDefect a ↔ (N : ℝ) • l ∈ L₁ := by
    constructor
    · rintro ⟨s, hs, hβ, rfl⟩
      have h_mul_mem : u⁻¹.val * algebraMap E (𝔸f E) ((N : E) * s) ∈ Ô E := by
        have h_eq : u⁻¹.val * algebraMap E (𝔸f E) ((N : E) * s) =
            ((S.defectIdele ^ (2 * r))⁻¹ : (𝔸f E)ˣ).val * algebraMap E (𝔸f E) s := by
          have hu_inv : u⁻¹ = (S.defectIdele ^ (2 * r))⁻¹ * uN⁻¹ := _root_.mul_inv_rev _ _
          have huN_cancel : uN⁻¹.val * algebraMap E (𝔸f E) (N : E) = 1 :=
            uN.inv_mul
          rw [hu_inv, Units.val_mul, map_mul, mul_assoc, ← mul_assoc uN⁻¹.val, huN_cancel, one_mul]
        rwa [h_eq]
      have h_int : IsIntegral ℤ ((N : E) * s) := by
        rw [← algebraMap_mem_Ô]
        have h1 := mul_mem hu_mem h_mul_mem
        rwa [← mul_assoc, u.mul_inv, one_mul] at h1
      refine ⟨⟨(N : E) * s, h_int⟩, RingOfIntegers.ext (by
          change star ((N : E) * s) = -((N : E) * s)
          rw [star_mul', star_natCast, hs, mul_neg]), h_mul_mem, ?_⟩
      ext v
      change t v * (Φ v ((N : E) * s)).im = (N : ℝ) * (t v * (Φ v s).im)
      rw [map_mul, map_natCast, ← Complex.ofReal_natCast, Complex.im_ofReal_mul]
      ring
    · rintro ⟨s, hs, hu_s, h_eq⟩
      refine ⟨(N : E)⁻¹ * s.val, ?_, ?_, ?_⟩
      · have h_star_s : star s.val = -s.val := by
          rw [← coe_star_ringOfIntegers, hs]
          rfl
        rw [star_mul', star_inv₀, star_natCast, h_star_s, mul_neg]
      · have h_val : ((S.defectIdele ^ (2 * r))⁻¹ : (𝔸f E)ˣ).val *
            algebraMap E (𝔸f E) ((N : E)⁻¹ * s.val) = u⁻¹.val * algebraMap E (𝔸f E) s.val := by
          have hu_inv : u⁻¹ = (S.defectIdele ^ (2 * r))⁻¹ * uN⁻¹ := _root_.mul_inv_rev _ _
          have huN_inv : algebraMap E (𝔸f E) (N : E)⁻¹ = uN⁻¹.val := by
            change algebraMap E (𝔸f E) ((Units.mk0 (N : E) hN_ne_E)⁻¹).val = _
            rfl
          rw [hu_inv, Units.val_mul, map_mul, huN_inv, mul_assoc]
        rwa [h_val]
      · ext v
        have hv := congrFun h_eq v
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast] at hv ⊢
        have h_im : ((N : ℂ)⁻¹ * Φ v s.val).im = (N : ℝ)⁻¹ * (Φ v s.val).im := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
        rw [h_im]
        have hv' : (N : ℝ) * l v = t v * (Φ v s.val).im := hv.symm
        calc t v * ((N : ℝ)⁻¹ * (Φ v s.val).im)
            = (N : ℝ)⁻¹ * (t v * (Φ v s.val).im) := by ring
          _ = (N : ℝ)⁻¹ * ((N : ℝ) * l v) := by rw [← hv']
          _ = l v := inv_mul_cancel_left₀ hN_real_pos.ne' (l v)
  have hL₁_le : L₁ ≤ L₀ := by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs, rfl⟩
  let J : AddSubgroup (𝓞 E) :=
    { carrier := {s : 𝓞 E | u⁻¹.val * algebraMap E (𝔸f E) s.val ∈ Ô E}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ ↦ by simpa [mul_add] using add_mem h₁ h₂
      neg_mem' := fun {s} h ↦ by
        change u⁻¹.val * algebraMap E (𝔸f E) (-s).val ∈ Ô E
        simpa using neg_mem (show u⁻¹.val * algebraMap E (𝔸f E) s.val ∈ Ô E from h) }
  let A : AddSubgroup (𝓞 (maximalRealSubfield E)) :=
    J.comap (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)).toAddMonoidHom
  -- Step 1: `J.index = genIndex u.val = N^(2f) * S.defectNorm ^ (2 * r)`.
  let I : Ideal (Ô E) := Ideal.span {(⟨u.val, hu_mem⟩ : Ô E)}
  have h_mem_I (z : Ô E) : z ∈ I ↔ u⁻¹.val * z.val ∈ Ô E := by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      have h_val : z.val = u.val * w.val := congrArg Subtype.val hw
      rw [h_val, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact w.2
    · intro h
      refine ⟨⟨u⁻¹.val * z.val, h⟩, Subtype.ext ?_⟩
      change z.val = u.val * (u⁻¹.val * z.val)
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let f : 𝓞 E →+ Ô E ⧸ I :=
    (Ideal.Quotient.mk I).toAddMonoidHom.comp
      { toFun := fun s ↦ ⟨algebraMap E (𝔸f E) s.val, algebraMap_mem_Ô.2 s.2⟩
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp }
  have hf_ker : f.ker = J := by
    ext s
    simp [f, J, AddMonoidHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, h_mem_I]
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    let U : Set (𝔸f E) := {y : 𝔸f E | u⁻¹.val * (y - z.val) ∈ Ô E}
    have hU_open : IsOpen U := isOpen_Ô.preimage (by fun_prop)
    have hU_ne : U.Nonempty := ⟨z.val, by simp [U]⟩
    obtain ⟨_, hx, ⟨x, rfl⟩⟩ := denseRange_algebraMap_finAdele.inter_open_nonempty U hU_open hU_ne
    have hx_sub : algebraMap E (𝔸f E) x - z.val ∈ Ô E := by
      have h := mul_mem hu_mem hx
      rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h
    have hx_int : IsIntegral ℤ x :=
      algebraMap_mem_Ô.1 (by simpa using add_mem hx_sub z.2)
    refine ⟨⟨x, hx_int⟩, ?_⟩
    change Ideal.Quotient.mk I ⟨algebraMap E (𝔸f E) x, _⟩ = Ideal.Quotient.mk I z
    rw [Ideal.Quotient.eq, h_mem_I]
    exact hx
  have hJ_index : (J.index : ℝ) = (N : ℝ) ^ (2 * numInfPlaces E) * S.defectNorm ^ (2 * r) := by
    have h_card : Nat.card (𝓞 E ⧸ J) = Nat.card (Ô E ⧸ I) := by
      rw [← hf_ker]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [AddSubgroup.index, h_card, ← genIndex_eq_card isOpen_Ô isCompact_Ô hu_mem u.isUnit]
    change genIndex (uN.val * (S.defectIdele ^ (2 * r)).val) = _
    rw [map_mul, h_gen_uN, Units.val_pow_eq_pow_val, map_pow]
  -- Step 2 & Step 3: Split `𝓞 E ≃+ 𝓞 E⁺ × S₀` via `c₀ + star c₀ = 1` and equate `S₁.index = A.index`
  -- via the adelic skew unit `w ∈ (Ô E)ˣ` acting on `Ô E ⧸ I` (requiring only `LocallyUnramifiedCM E`).
  let S₀ : AddSubgroup (𝓞 E) :=
    { carrier := {s : 𝓞 E | star s = -s}
      zero_mem' := by simp
      add_mem' := fun {s₁ s₂} h₁ h₂ ↦ by
        change star (s₁ + s₂) = -(s₁ + s₂)
        rw [star_add, show star s₁ = -s₁ from h₁, show star s₂ = -s₂ from h₂, neg_add]
      neg_mem' := fun {s} h ↦ by
        change star (-s) = - -s
        rw [star_neg, show star s = -s from h] }
  let S₁ : AddSubgroup S₀ := J.comap S₀.subtype
  have h_real (x : 𝓞 E) :
      star x = x ↔ ∃ a₀ : 𝓞 (maximalRealSubfield E), algebraMap _ (𝓞 E) a₀ = x :=
    IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) x
  have hJ_star {s : 𝓞 E} (hs : s ∈ J) : star s ∈ J := by
    change u⁻¹.val * algebraMap E (𝔸f E) (star s).val ∈ Ô E
    rw [coe_star_ringOfIntegers, ← star_algebraMap_finAdele, ← hu_inv_star, ← star_mul']
    exact star_mem_Ô hs
  have hJ_mul (z : 𝓞 E) {s : 𝓞 E} (hs : s ∈ J) : z * s ∈ J := by
    change u⁻¹.val * algebraMap E (𝔸f E) (z * s).val ∈ Ô E
    rw [show (z * s).val = z.val * s.val from rfl, map_mul, mul_left_comm]
    exact mul_mem (algebraMap_mem_Ô.2 z.2) hs
  obtain ⟨c₀, hc₀⟩ := LocallyUnramifiedCM.exists_trace_one_integer (E := E)
  have hS₁_eq_A : S₁.index = A.index := by
    have hI_star {z : Ô E} (hz : z ∈ I) : star z ∈ I := by
      rw [h_mem_I] at hz ⊢
      change u⁻¹.val * star z.val ∈ Ô E
      rw [← hu_inv_star, ← star_mul']
      exact star_mem_Ô hz
    let starQ : Ô E ⧸ I → Ô E ⧸ I := fun q ↦
      Quotient.liftOn' q (fun z : Ô E ↦ Ideal.Quotient.mk I (star z)) fun z₁ z₂ h ↦ by
        have hmem : z₁ - z₂ ∈ I := (Submodule.quotientRel_def _).1 h
        have hs : star z₁ - star z₂ ∈ I := by
          simpa [star_sub] using hI_star hmem
        exact Ideal.Quotient.eq.2 hs
    have hstarQ_mk (z : Ô E) : starQ (Ideal.Quotient.mk I z) = Ideal.Quotient.mk I (star z) := rfl
    have hstarQ_f (s : 𝓞 E) : starQ (f s) = f (star s) := by
      change Ideal.Quotient.mk I (star ⟨algebraMap E (𝔸f E) s.val, algebraMap_mem_Ô.2 s.2⟩) =
        Ideal.Quotient.mk I ⟨algebraMap E (𝔸f E) (star s).val, algebraMap_mem_Ô.2 (star s).2⟩
      congr 1
      apply Subtype.ext
      change star (algebraMap E (𝔸f E) s.val) = algebraMap E (𝔸f E) (star s).val
      rw [star_algebraMap_finAdele, coe_star_ringOfIntegers]
    have hstarQ_mul (x : Ô E) (q : Ô E ⧸ I) :
        starQ (Ideal.Quotient.mk I x * q) = Ideal.Quotient.mk I (star x) * starQ q := by
      refine Quotient.inductionOn' q fun z ↦ ?_
      change Ideal.Quotient.mk I (star (x * z)) =
        Ideal.Quotient.mk I (star x) * Ideal.Quotient.mk I (star z)
      rw [star_mul', map_mul]
    let QReal : Set (Ô E ⧸ I) := {q | starQ q = q}
    let QSkew : Set (Ô E ⧸ I) := {q | starQ q = -q}
    let fR : 𝓞 (maximalRealSubfield E) →+ Ô E ⧸ I :=
      f.comp (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)).toAddMonoidHom
    have hfR_ker : fR.ker = A := by
      ext a₀
      simp [fR, A, AddMonoidHom.mem_ker, ← AddMonoidHom.mem_ker (f := f), hf_ker]
    have hfR_range : Set.range fR = QReal := by
      ext q
      constructor
      · rintro ⟨a₀, rfl⟩
        change starQ (f (algebraMap _ (𝓞 E) a₀)) = f (algebraMap _ (𝓞 E) a₀)
        rw [hstarQ_f, (h_real _).2 ⟨a₀, rfl⟩]
      · intro hq
        obtain ⟨s, rfl⟩ := hf_surj q
        have h_diff_J : s - star s ∈ J := by
          rw [← hf_ker, AddMonoidHom.mem_ker, map_sub, ← hstarQ_f, hq, sub_self]
        obtain ⟨a₀, ha₀⟩ := (h_real (c₀ * s + star (c₀ * s))).1 (by simp [add_comm])
        refine ⟨a₀, ?_⟩
        change f (algebraMap _ (𝓞 E) a₀) = f s
        rw [ha₀, ← sub_eq_zero, ← map_sub]
        have h_eq_sub : c₀ * s + star (c₀ * s) - s = -(star c₀ * (s - star s)) := by
          rw [star_mul']
          linear_combination s * hc₀
        rw [h_eq_sub]
        exact (AddMonoidHom.mem_ker (f := f)).1 (hf_ker.symm ▸ neg_mem (hJ_mul (star c₀) h_diff_J))
    let fS : S₀ →+ Ô E ⧸ I := f.comp S₀.subtype
    have hfS_ker : fS.ker = S₁ := by
      ext b
      simp [fS, S₁, AddMonoidHom.mem_ker, ← AddMonoidHom.mem_ker (f := f), hf_ker,
        AddSubgroup.mem_addSubgroupOf]
    have hfS_range : Set.range fS = QSkew := by
      ext q
      constructor
      · rintro ⟨⟨b, hb⟩, rfl⟩
        change starQ (f b) = -(f b)
        rw [hstarQ_f, hb, map_neg]
      · intro hq
        obtain ⟨s, rfl⟩ := hf_surj q
        have h_sum_J : s + star s ∈ J := by
          rw [← hf_ker, AddMonoidHom.mem_ker, map_add, ← hstarQ_f, hq, add_neg_cancel]
        let b : S₀ := ⟨star c₀ * s - c₀ * star s, by
          change star (star c₀ * s - c₀ * star s) = -(star c₀ * s - c₀ * star s)
          simp only [star_sub, star_mul', star_star]; ring⟩
        refine ⟨b, ?_⟩
        change f b.val = f s
        rw [← sub_eq_zero, ← map_sub]
        have h_eq_sub : b.val - s = -(c₀ * (s + star s)) := by
          change star c₀ * s - c₀ * star s - s = -(c₀ * (s + star s))
          linear_combination s * hc₀
        rw [h_eq_sub]
        exact (AddMonoidHom.mem_ker (f := f)).1 (hf_ker.symm ▸ neg_mem (hJ_mul c₀ h_sum_J))
    obtain ⟨y, hy⟩ := LocallyUnramifiedCM.exists_isUnit_sub_star_Ô (E := E)
    let w : (Ô E)ˣ := hy.unit
    have hw_star : star w.val = -w.val := by
      have hw_val : w.val = y - star y := rfl
      rw [hw_val, star_sub, star_star, neg_sub]
    have hw_inv_star : star w⁻¹.val = -w⁻¹.val := by
      have h1 : star w = -w := Units.ext hw_star
      exact congrArg Units.val (show star w⁻¹ = -w⁻¹ by rw [star_inv, h1, _root_.inv_neg])
    let eQ : QReal ≃ QSkew :=
      { toFun := fun ⟨q, hq⟩ ↦ ⟨Ideal.Quotient.mk I w.val * q, by
          change starQ (Ideal.Quotient.mk I w.val * q) = -(Ideal.Quotient.mk I w.val * q)
          rw [hstarQ_mul, hw_star, map_neg, hq, neg_mul]⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨Ideal.Quotient.mk I w⁻¹.val * q, by
          change starQ (Ideal.Quotient.mk I w⁻¹.val * q) = Ideal.Quotient.mk I w⁻¹.val * q
          rw [hstarQ_mul, hw_inv_star, map_neg, hq, neg_mul_neg]⟩
        left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul])
        right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_assoc, ← map_mul, w.mul_inv, map_one, one_mul]) }
    have hcard_R : Nat.card (𝓞 (maximalRealSubfield E) ⧸ A) = Nat.card QReal := by
      rw [← hfR_ker, ← hfR_range]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange fR).toEquiv
    have hcard_S : Nat.card (S₀ ⧸ S₁) = Nat.card QSkew := by
      rw [← hfS_ker, ← hfS_range]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange fS).toEquiv
    rw [AddSubgroup.index, AddSubgroup.index, hcard_S, hcard_R]
    exact Nat.card_congr eQ.symm
  have hA_sq : J.index = A.index ^ 2 := by
    have h_to_real (s : 𝓞 E) :
        ∃ a₀ : 𝓞 (maximalRealSubfield E), algebraMap _ (𝓞 E) a₀ = s + star s :=
      (h_real _).1 (by simp [add_comm])
    choose a_of ha_of using h_to_real
    let φ : 𝓞 (maximalRealSubfield E) × S₀ ≃+ 𝓞 E :=
      { toFun := fun p ↦ c₀ * algebraMap _ (𝓞 E) p.1 + p.2.val
        invFun := fun s ↦ (a_of s, ⟨star c₀ * s - c₀ * star s, by
          change star (star c₀ * s - c₀ * star s) = -(star c₀ * s - c₀ * star s)
          simp only [star_sub, star_mul', star_star]; ring⟩)
        left_inv := fun ⟨a₀, ⟨b, hb⟩⟩ ↦ by
          have ha_star : star (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a₀) =
              algebraMap _ (𝓞 E) a₀ := (h_real _).2 ⟨a₀, rfl⟩
          apply Prod.ext
          · apply FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield E)) (𝓞 E)
            rw [ha_of, star_add, star_mul', ha_star, hb]
            calc c₀ * algebraMap _ (𝓞 E) a₀ + b + (star c₀ * algebraMap _ (𝓞 E) a₀ + -b)
                = (c₀ + star c₀) * algebraMap _ (𝓞 E) a₀ := by ring
              _ = algebraMap _ (𝓞 E) a₀ := by rw [hc₀, one_mul]
          · apply Subtype.ext
            dsimp only
            rw [star_add, star_mul', ha_star, hb]
            calc star c₀ * (c₀ * algebraMap _ (𝓞 E) a₀ + b) -
                  c₀ * (star c₀ * algebraMap _ (𝓞 E) a₀ + -b)
                = (c₀ + star c₀) * b := by ring
              _ = b := by rw [hc₀, one_mul]
        right_inv := fun s ↦ by
          dsimp only
          rw [ha_of]
          calc c₀ * (s + star s) + (star c₀ * s - c₀ * star s)
              = (c₀ + star c₀) * s := by ring
            _ = s := by rw [hc₀, one_mul]
        map_add' := fun _ _ ↦ by simp [mul_add]; ring }
    have h_comap : J.comap φ.toAddMonoidHom = A.prod S₁ := by
      ext ⟨a₀, ⟨b, hb⟩⟩
      simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_prod]
      constructor
      · intro hs
        have hs' : star (φ (a₀, ⟨b, hb⟩)) ∈ J := hJ_star hs
        have h1 : a_of (φ (a₀, ⟨b, hb⟩)) = a₀ := congrArg Prod.fst (φ.left_inv (a₀, ⟨b, hb⟩))
        have h2 : star c₀ * φ (a₀, ⟨b, hb⟩) - c₀ * star (φ (a₀, ⟨b, hb⟩)) = b :=
          congrArg (fun p ↦ p.2.val) (φ.left_inv (a₀, ⟨b, hb⟩))
        constructor
        · change algebraMap _ (𝓞 E) a₀ ∈ J
          rw [← h1, ha_of]
          exact add_mem hs hs'
        · change b ∈ J
          rw [← h2]
          exact sub_mem (hJ_mul (star c₀) hs) (hJ_mul c₀ hs')
      · rintro ⟨ha, hb_mem⟩
        exact add_mem (hJ_mul c₀ ha) hb_mem
    have h_eq_idx : J.index = (A.prod S₁).index := by
      rw [← h_comap, AddSubgroup.index_comap_of_surjective _ φ.surjective]
    rw [h_eq_idx, AddSubgroup.index_prod, hS₁_eq_A, sq]
  have hA_index : (A.index : ℝ) = (N : ℝ) ^ numInfPlaces E * S.defectNorm ^ r := by
    have h_sq : (A.index : ℝ) ^ 2 = ((N : ℝ) ^ numInfPlaces E * S.defectNorm ^ r) ^ 2 := by
      rw [← Nat.cast_pow, ← hA_sq, hJ_index, mul_pow, ← pow_mul, ← pow_mul, mul_comm (numInfPlaces E) 2,
        mul_comm r 2]
    exact (sq_eq_sq₀ (Nat.cast_nonneg _) (by positivity [S.defectNorm_pos])).1 h_sq
  -- Step 3: `(L₁.addSubgroupOf L₀).index = S₁.index = A.index`.
  have hL_index : (L₁.addSubgroupOf L₀).index = A.index := by
    let ψ : S₀ →+ L₀ :=
      { toFun := fun s ↦ ⟨fun v ↦ t v * (Φ v s.val.val).im, ⟨s.val, s.2, rfl⟩⟩
        map_zero' := by ext v; simp
        map_add' := fun s₁ s₂ ↦ by ext v; simp [mul_add] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, ⟨s, hs, rfl⟩⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    have h_comap : (L₁.addSubgroupOf L₀).comap ψ = S₁ := by
      ext ⟨s, hs⟩
      simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      constructor
      · rintro ⟨s', hs', hs'_int, h_eq⟩
        have h_s_eq : s' = s := by
          have h_im_eq : ∀ v : InfinitePlace E, (Φ v s'.val).im = (Φ v s.val).im :=
            fun v ↦ mul_left_cancel₀ (ht v) (congrFun h_eq v)
          have h_re_zero (x : 𝓞 E) (hx : star x = -x) (v : InfinitePlace E) :
              (Φ v x.val).re = 0 := by
            have h1 : (starRingEnd ℂ) (Φ v x.val) = -Φ v x.val := by
              simpa using congrArg (fun z : 𝓞 E ↦ Φ v z.val) hx
            have h2 := congrArg Complex.re h1
            simp only [Complex.conj_re, Complex.neg_re] at h2
            linarith
          have h_c : Φ Classical.ofNonempty s'.val = Φ Classical.ofNonempty s.val :=
            Complex.ext (by rw [h_re_zero _ hs', h_re_zero _ hs]) (h_im_eq _)
          exact Subtype.ext ((Φ Classical.ofNonempty).injective h_c)
        exact h_s_eq ▸ hs'_int
      · intro hs_int
        exact ⟨s, hs, hs_int, rfl⟩
    rw [← hS₁_eq_A, ← h_comap, AddSubgroup.index_comap_of_surjective _ hψ_surj]
  -- Step 4: Build a fundamental domain `F''` for `L₁`, then scale by `N⁻¹` to get `F'` for
  -- `S.imSkewLatticeDefect a` (exact cancellation of `N ^ f`).
  have h_idx_pos : 0 < (L₁.addSubgroupOf L₀).index := by
    rw [hL_index]
    have h_pos : (0 : ℝ) < (A.index : ℝ) := by rw [hA_index]; positivity [S.defectNorm_pos]
    exact_mod_cast h_pos
  have : Finite (L₀ ⧸ L₁.addSubgroupOf L₀) := Nat.finite_of_card_ne_zero (by
    rw [← AddSubgroup.index]; exact h_idx_pos.ne')
  let _ : Fintype (L₀ ⧸ L₁.addSubgroupOf L₀) := Fintype.ofFinite _
  let F'' : Set (InfinitePlace E → ℝ) :=
    ⋃ q : L₀ ⧸ L₁.addSubgroupOf L₀, (q.out.val + ·) '' F₀
  have h_disj : Pairwise fun q₁ q₂ : L₀ ⧸ L₁.addSubgroupOf L₀ ↦
      Disjoint ((q₁.out.val + ·) '' F₀) ((q₂.out.val + ·) '' F₀) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h_eq⟩
    have h_diff : (q₂.out - q₁.out : L₀).val + y₂ = y₁ := by
      ext v
      have hv := congrFun h_eq v
      simp only [AddSubgroup.coe_sub, Pi.add_apply, Pi.sub_apply] at hv ⊢
      linarith
    have h_uniq := (hF₀_fund y₂).unique
      (show (⟨(q₂.out - q₁.out).val, (q₂.out - q₁.out).2⟩ : L₀).val + y₂ ∈ F₀ by rwa [h_diff])
      (show (0 : L₀).val + y₂ ∈ F₀ by simpa using hy₂)
    have h_eq_out : q₂.out = q₁.out := sub_eq_zero.1 (Subtype.ext (congrArg Subtype.val h_uniq))
    exact hne (by rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂, h_eq_out])
  have hF''_meas : MeasurableSet F'' :=
    MeasurableSet.iUnion fun q ↦ (measurableEmbedding_addLeft _).measurableSet_image.2 hF₀_meas
  have hF''_vol : volume.real F'' =
      ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) * √√|NumberField.discr E|) *
        ((N : ℝ) ^ numInfPlaces E * S.defectNorm ^ r) := by
    have h_vol : volume F'' = (Fintype.card (L₀ ⧸ L₁.addSubgroupOf L₀) : ENNReal) * volume F₀ := by
      rw [measure_iUnion h_disj fun q ↦ (measurableEmbedding_addLeft _).measurableSet_image.2 hF₀_meas]
      simp only [Set.image_add_left, measure_preimage_add, tsum_fintype, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [Measure.real, h_vol, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real,
      hF₀_vol, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, hL_index, hA_index]
    ring
  have hF''_fund (y : InfinitePlace E → ℝ) : ∃! l : L₁, l.val + y ∈ F'' := by
    obtain ⟨l₀, hl₀_mem, hl₀_uniq⟩ := hF₀_fund y
    let q : L₀ ⧸ L₁.addSubgroupOf L₀ := QuotientAddGroup.mk (-l₀)
    have h_sub_mem : l₀ + q.out ∈ L₁.addSubgroupOf L₀ := by
      have h_eq : QuotientAddGroup.mk q.out = QuotientAddGroup.mk (-l₀) := QuotientAddGroup.out_eq' q
      rw [QuotientAddGroup.eq] at h_eq
      have h_neg := neg_mem h_eq
      rw [neg_add, neg_neg, neg_neg, add_comm] at h_neg
      exact h_neg
    refine ⟨⟨(l₀ + q.out).val, h_sub_mem⟩, ?_, ?_⟩
    · exact Set.mem_iUnion.2 ⟨q, l₀.val + y, hl₀_mem, by simp; abel⟩
    · rintro ⟨l₁, hl₁⟩ hl₁_mem
      obtain ⟨q', z, hz, h_eq⟩ := Set.mem_iUnion.1 hl₁_mem
      have hl₀' : (⟨l₁ - q'.out.val, sub_mem (hL₁_le hl₁) q'.out.2⟩ : L₀).val + y ∈ F₀ := by
        convert hz using 1
        ext v
        have hv := congrFun h_eq v
        simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢
        linarith
      have h_l_eq : l₁ - q'.out.val = l₀.val := congrArg Subtype.val (hl₀_uniq _ hl₀')
      have hq' : q' = q := by
        rw [← QuotientAddGroup.out_eq' q']
        apply QuotientAddGroup.eq.2
        change (-q'.out + -l₀ : L₀) ∈ L₁.addSubgroupOf L₀
        have : (-q'.out + -l₀ : L₀).val = -l₁ := by
          ext v
          have hv := congrFun h_l_eq v
          simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
            Pi.sub_apply] at hv ⊢
          linarith
        change (-q'.out + -l₀ : L₀).val ∈ L₁
        rw [this]
        exact neg_mem hl₁
      subst hq'
      exact Subtype.ext (by
        ext v
        have hv := congrFun h_l_eq v
        simp only [AddSubgroup.coe_add, Pi.add_apply, Pi.sub_apply] at hv ⊢
        linarith)
  let F' : Set (InfinitePlace E → ℝ) := ((N : ℝ)⁻¹ • ·) '' F''
  have hF'_eq : F' = (N : ℝ)⁻¹ • F'' := rfl
  refine ⟨F', (Homeomorph.smulOfNeZero (N : ℝ)⁻¹ (inv_ne_zero hN_real_pos.ne')).measurableEmbedding.measurableSet_image.2 hF''_meas,
    ?_, fun x ↦ ?_⟩
  · rw [Measure.real, hF'_eq, Measure.addHaar_smul, ENNReal.toReal_mul, ← Measure.real, hF''_vol,
      Module.finrank_pi, ENNReal.toReal_ofReal (by positivity),
      abs_of_pos (pow_pos (inv_pos.2 hN_real_pos) _)]
    have h_ne : (N : ℝ) ^ numInfPlaces E ≠ 0 := pow_ne_zero _ hN_real_pos.ne'
    change ((N : ℝ)⁻¹ ^ numInfPlaces E) * _ = _
    dsimp only [r]
    rw [inv_pow]
    field_simp [h_ne]
  · obtain ⟨⟨l₁, hl₁⟩, hl₁_mem, hl₁_uniq⟩ := hF''_fund ((N : ℝ) • x)
    have hl_mem : (N : ℝ)⁻¹ • l₁ ∈ S.imSkewLatticeDefect a := by
      rw [hL₁_iff, smul_inv_smul₀ hN_real_pos.ne']
      exact hl₁
    refine ⟨⟨(N : ℝ)⁻¹ • l₁, hl_mem⟩, ?_, ?_⟩
    · refine ⟨l₁ + (N : ℝ) • x, hl₁_mem, ?_⟩
      dsimp only
      rw [smul_add, inv_smul_smul₀ hN_real_pos.ne']
    · rintro ⟨l, hl⟩ ⟨y, hy, h_eq⟩
      have hNl : (N : ℝ) • l ∈ L₁ := (hL₁_iff l).1 hl
      have hNl_mem : (N : ℝ) • l + (N : ℝ) • x ∈ F'' := by
        have h_y : y = (N : ℝ) • (l + x) := by
          rw [← h_eq, smul_inv_smul₀ hN_real_pos.ne']
        rwa [← smul_add, ← h_y]
      have h_uniq : (N : ℝ) • l = l₁ := congrArg Subtype.val (hl₁_uniq ⟨(N : ℝ) • l, hNl⟩ hNl_mem)
      exact Subtype.ext (by
        calc l = (N : ℝ)⁻¹ • ((N : ℝ) • l) := (inv_smul_smul₀ hN_real_pos.ne' l).symm
          _ = (N : ℝ)⁻¹ • l₁ := by rw [h_uniq])

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Suppose that at the
place `v`, right multiplication by the image `classUnipotentToInf c γ v` of `γ ∈ S.classUnipotent c`
adds its (e_a, e*_a) entry to that of every `x` in `besselU`. Then the imaginary parts of this entry
of `classUnipotentToInf c γ` at all places lie in `S.imSkewLatticeDefect a`. -/
lemma rowCoords_snd_mem_imSkewLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c)
    (v : InfinitePlace E)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    imRowCoords (classUnipotentToInf c γ) a ∈ S.imSkewLatticeDefect a := by
  have h_div := isIntegral_inv_mul_apply_eStar γ a
  refine ⟨(S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a),
    star_inv_mul_apply_eStar_eq_neg γ v a h_add, h_div, ?_⟩
  have hM : (S.M : ℝ) ≠ 0 := by simp [Nat.Prime.ne_zero]
  simp [pow_mul', funext_iff, imRowCoords, coe_classUnipotentToInf_apply, basisScale, field,
    -Nat.cast_mul, -ofReal_div]

/-- Fix a class `c` and a row e_a. Let `l` lie in `S.imSkewLatticeDefect a`. Then `l` is the vector
of imaginary parts at (e_a, e*_a) of the real image of some `γ ∈ S.classUnipotent c` whose other
coordinates `rowCoords` vanish. -/
lemma exists_rowCoords_snd_eq [LocallyUnramifiedCM E] (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : InfinitePlace E → ℝ} (hl : l ∈ S.imSkewLatticeDefect a) :
    ∃ γ : S.classUnipotent c,
      imRowCoords (classUnipotentToInf c γ) a = l ∧
      freeRowCoords (classUnipotentToInf c γ) = 0 ∧
      ∀ d : Fin 𝔰.ϱ, d ≠ a → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨s, hs, hs_div, hsl⟩ := hl
  obtain ⟨γ, hγ⟩ :=
    exists_eichler_classUnipotent c a (l := 0) (by simp) (by simp)
      ⟨s, by rw [skewAdjoint.mem_iff, hs]⟩ hs_div
  refine ⟨γ, ?_, ?_, fun d hd ↦ ?_⟩
  · simp [pow_mul', funext_iff, mul_assoc, ← hsl, imRowCoords, coe_classUnipotentToInf_apply,
      basisScale, field, hγ, -ofReal_div]
  · funext d j v
    by_cases hd : d = a
    · subst hd
      simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry,
        coe_isFreeEntry_ne_eStar, hγ]
    · simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ, hd]
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd]

end Lattices

open scoped Classical in
/-- Let `S` be admissible and `c` a class, with finite adelic representative h_c. The group
`S.classUnipotent c` consists of the rational unipotent `γ` with h_c⁻¹ γ h_c in the principal
congruence subgroup of level `S.M`; let `Γ` be its image in the real unipotent group 𝖴_∞. In the
basis e₁, …, e_ϱ, middle block, e*₁, …, e*_ϱ, the map `rowCoords` sends a point of 𝖴_∞ to the free
entries of each row e_a and the imaginary parts of the entries at (e_a, e*_a), at all infinite
places. There are measurable sets `F a` and `F' a` such that each coset `u Γ` has exactly one point
with coordinates in the box over them. The product of the volumes of all `F a` and `F' a` is the
explicit number `S.unipotentCovolume`, which does not depend on `c`. -/
lemma exists_box_existsUnique_rowCoords_mem [LocallyUnramifiedCM E]
    (c : S.Classes) :
    ∃ (F : ∀ a : Fin 𝔰.ϱ, Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
      (F' : Fin 𝔰.ϱ → Set (InfinitePlace E → ℝ)),
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F a)) ∧
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F' a)) ∧
      (∏ a : Fin 𝔰.ϱ, volume.real (F a)) * ∏ a : Fin 𝔰.ϱ, volume.real (F' a) = S.unipotentCovolume ∧
      ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        ∃! γ : (classUnipotentToInf c).range,
          rowCoords (u * γ.val) ∈ Set.univ.pi F ×ˢ Set.univ.pi F' := by
  -- The group translates the coordinates by explicit lattices, in a triangular way. So
  -- `existsUnique_mul_mem_box` applies to fundamental domains of these lattices.
  choose F hF_meas hF_vol hF_fund using exists_fundamental_domain_freeLattice c
  choose F' hF'_meas hF'_vol hF'_fund using exists_fundamental_domain_imSkewLatticeDefect (S := S)
  refine ⟨F, F', hF_meas, hF'_meas, ?_, fun u ↦ ?_⟩
  · simp only [hF_vol, hF'_vol, unipotentCovolume_eq_prod]
  -- The coordinates as one family: `inl a` for the free entries of the row e_a, `inr a` for the
  -- imaginary parts. The type names the additive group in which each coordinate lies.
  let coord (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) : ∀ i : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (Sum.elim (fun a ↦ .of ({j // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
        (fun _ ↦ .of (InfinitePlace E → ℝ)) i : AddGrpCat) :=
    Sum.rec (freeRowCoords u) (imRowCoords u)
  have h_coord_inj : coord.Injective := fun _ _ h ↦
    rowCoords_injective (Prod.ext (funext (congrFun h <| inl ·)) (funext (congrFun h <| inr ·)))
  have h_coord_one_inl (d : Fin 𝔰.ϱ) : coord 1 (inl d) = 0 :=
    congrFun (congrArg Prod.fst rowCoords_one) d
  have h_coord_one_inr (d : Fin 𝔰.ϱ) : coord 1 (inr d) = 0 :=
    congrFun (congrArg Prod.snd rowCoords_one) d
  -- The last rows come first; in one row the free entries come before the imaginary part.
  let deg : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → ℕ := Sum.elim (fun a ↦ 2 * a.rev) fun a ↦ 2 * a.rev + 1
  -- What the vanishing of the coordinates of lower degree means, row by row.
  have h_low_inl {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inl a) → coord x i = coord 1 i) :
      (∀ d, a < d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  have h_low_inr {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inr a) → coord x i = coord 1 i) :
      (∀ d, a ≤ d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  refine (existsUnique_congr fun _ ↦ Sum.forall).1
    (existsUnique_mul_mem_box deg coord h_coord_inj (classUnipotentToInf c).range
      (Sum.rec (freeLattice c) fun a ↦ (S.imSkewLatticeDefect a).toAddSubmonoid)
      (Sum.rec F F') (Sum.rec hF_fund hF'_fund) ?attained ?in_lattice ?translates u)
  case translates =>
    rintro γ (a | a) h_low x
    · obtain ⟨h_free, h_im⟩ := h_low_inl h_low
      exact rowCoords_mul_fst x h_free h_im
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact funext fun v ↦ congrArg im (mul_apply_eStar_of_rowCoords h_free h_im v (x v))
  case in_lattice =>
    rintro ⟨_, γ, rfl⟩ (a | a) h_low
    · exact rowCoords_fst_mem_freeLattice c a γ
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact rowCoords_snd_mem_imSkewLattice c a γ Classical.ofNonempty
        (mul_apply_eStar_of_rowCoords h_free h_im _)
  case attained =>
    rintro (a | a) l hl
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_fst_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne h_deg
      · exact (h_free d (by grind)).trans (h_coord_one_inl d).symm
      · exact (h_im d (by grind)).trans (h_coord_one_inr d).symm
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_snd_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne -
      · exact (congrFun h_free d).trans (h_coord_one_inl d).symm
      · exact (h_im d fun hd ↦ h_ne (congrArg inr hd)).trans (h_coord_one_inr d).symm

end Coordinates

/-- Let `E` satisfy `LocallyUnramifiedCM E` and let `S` be admissible. For every class `c`
and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real
unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number
`S.unipotentCovolume`, which depends neither on `c` nor on `y`.

A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in
place of Tate's self-dual measures. -/
lemma lintegral_classCutoff_eq_unipotentCovolume {E : Type} [Field E] [CMType E]
    [LocallyUnramifiedCM E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes) [S.IsAdmissible]
    (y : InfinitePlace E → 𝔰.G₁) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      .ofReal S.unipotentCovolume := by
  classical
  -- The integral is the measure of a box that meets each coset of `S.classUnipotent c` once.
  obtain ⟨F, F', hF_meas, hF'_meas, h_vol, h_unique⟩ := exists_box_existsUnique_rowCoords_mem c
  have h_box : MeasurableSet (Set.univ.pi F ×ˢ Set.univ.pi F') :=
    (MeasurableSet.univ_pi hF_meas).prod (.univ_pi hF'_meas)
  have h_real : ((∏ a, volume (F a)) * ∏ a, volume (F' a)).toReal = S.unipotentCovolume := by
    simp [← h_vol, measureReal_def]
  rw [lintegral_classCutoff_eq_measure c y (measurePreserving_rowCoords.measurable h_box) h_unique,
    measurePreserving_rowCoords.measure_preimage h_box.nullMeasurableSet, Measure.prod_prod,
    volume_pi_pi, volume_pi_pi, ← h_real, ofReal_toReal]
  -- An infinite measure would have real value 0, but `S.unipotentCovolume` is positive.
  exact fun h_top ↦ S.unipotentCovolume_pos.ne (by simpa [h_top] using h_real)

end New.Filling

end UnipotentCovolume
