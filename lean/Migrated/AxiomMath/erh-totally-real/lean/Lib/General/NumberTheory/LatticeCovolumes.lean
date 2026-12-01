import Lib.Adelic.Reduction.MinkowskiTheorems
import Lib.Shimura.Uniformisation.AdelicFrames

/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, assuming
  `New.HasUnitSubStar E`.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

section LatticeComplement

open Matrix Fintype AddSubgroup Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

/-! ### Indices under a linear map and divisibility -/

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in
/-- If `P` maps `D` into `K` and `K'` lies in `P M + K`, then the index of `K` in `K'` divides the
index of `D` in `M` (indices in the sense of `New.submoduleIndex`). -/
lemma Filling.submoduleIndex_dvd_of_le (hD : D ≤ K.comap P) (hK' : K' ≤ M.map P ⊔ K) :
    submoduleIndex K K' ∣ submoduleIndex D M := by
  -- The index of `K` in `K'` divides the index of `K` in `M.map P ⊔ K`, which is the index of
  -- `K.comap P` in `M`; that divides the index of `D ≤ K.comap P` in `M`.
  calc submoduleIndex K K'
    _ ∣ submoduleIndex K (M.map P ⊔ K) := by
      rw [submoduleIndex, ← relIndex_addSubgroupOf (toAddSubgroup_mono hK')]
      exact relIndex_dvd_index_of_normal _ _
    _ ∣ (AddSubgroup.comap (P : (τ → A) →+ σ → A) K.toAddSubgroup).relIndex M.toAddSubgroup := by
      simp [submoduleIndex, sup_toAddSubgroup, map_toAddSubgroup, ← relIndex_comap]
    _ ∣ submoduleIndex D M := relIndex_dvd_of_le_left _ (toAddSubgroup_mono hD)

lemma ne_zero_and_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : a ≠ 0 ∧ a ≤ b :=
  ⟨ne_zero_of_dvd_ne_zero hb hab, Nat.le_of_dvd hb.pos hab⟩

/-! ### Orthogonal complements over a commutative ring -/

omit [DecidableEq π] in
/-- If `P * Q = 1`, `P * n = 0` and `l * n = 1`, then the matrix with row blocks `P` and
`l - l * Q * P` is a left inverse of the matrix with column blocks `Q` and `n`. -/
lemma fromRows_mul_fromCols_eq_one {P : Matrix σ π A} {Q : Matrix π σ A} {n : Matrix π τ A}
    {l : Matrix τ π A} (hPQ : P * Q = 1) (hPn : P * n = 0) (hln : l * n = 1) :
    fromRows P (l - l * Q * P) * fromCols Q n = 1 := by
  simp [← fromBlocks_one, hPQ, hPn, hln, Matrix.mul_assoc, sub_eq_add_neg, Matrix.add_mul]

/-- Let `J` be hermitian and invertible, and let `F` and `n` be left invertible, with the columns of
`F` orthogonal to those of `n` for `J` and as many columns in all as `J` has rows. Then a vector
orthogonal to the columns of `n` is a combination of the columns of `F`. -/
lemma exists_mulVec_eq_of_orthogonal [Fintype τ] [StarRing A] {J : GL π A} {F : Matrix π σ A}
    {n : Matrix π τ A} (h_herm : J.valᴴ = J.val) (hF : HasLeftInv F) (hn : HasLeftInv n)
    (hFn : Fᴴ * J.val * n = 0) (hπ : card π = card σ + card τ) {v : π → A}
    (hv : nᴴ *ᵥ J.val *ᵥ v = 0) :
    ∃ w : σ → A, F *ᵥ w = v := by
  -- With `r * F = 1`, `P = Fᴴ * J` and `Q = J⁻¹ * rᴴ`, the square matrix `B = (Q | n)` has a left,
  -- hence two-sided, inverse `B'` with upper block `P`.
  obtain ⟨r, hrF⟩ := hF
  obtain ⟨l, hln⟩ := hn
  let P : Matrix σ π A := Fᴴ * J.val
  let Q : Matrix π σ A := J⁻¹.val * rᴴ
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrF
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_right : B * B' = 1 := (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2
    (fromRows_mul_fromCols_eq_one hPQ hFn hln)
  -- Apply the adjoint of `h_right` for `J` to `v`: the terms through `nᴴ * J` vanish.
  have h_apply : (J⁻¹.val * (B * B')ᴴ * J.val) *ᵥ v = v := by simp [h_right]
  refine ⟨Qᴴ *ᵥ J.val *ᵥ v, ?_⟩
  simpa [← mulVec_mulVec, B, B', P, Q, h_herm, hv, Matrix.mul_assoc, fromCols_mul_fromRows,
    Matrix.mul_add, add_mulVec, neg_mulVec, sub_eq_add_neg] using h_apply

variable [Fintype τ]

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ad : IsAdelicRing R] {l : Matrix τ π A}

include ad

/-! ### Determinants, saturation and orthogonal complements -/

/-- Replacing the form `H` by `Jᴴ * H * J` multiplies the generalised index of its determinant by
the square of that of `det J` (`genIndex` is the inverse Haar modulus on units, `0` elsewhere). -/
lemma genIndex_det_conj [PolishSpace A] :
    genIndex (Jᴴ * H * J).det = genIndex H.det * genIndex J.det ^ 2 := by
  simp [field]

/-- If `n` and `l` are integral and inverse to each other, the Gram matrix `nᴴ * H * n` of `H` in
the basis `n` has a determinant of the same generalised index as `det H`. -/
lemma genIndex_det_conj_of_isIntMatrix [PolishSpace A] (hn : IsIntMatrix R n) (hl : IsIntMatrix R l)
    (hln : l * n = 1) (hnl : n * l = 1) :
    genIndex H.det = genIndex (nᴴ * H * n).det := by
  -- `n * nᴴ` is integral with the integral inverse `lᴴ * l`, so its determinant has `genIndex = 1`.
  have h_inv : lᴴ * l * (n * nᴴ) = 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc l n, hln, ← conjTranspose_mul, hnl]
  obtain ⟨u, hu, hu_eq⟩ : ∃ u ∈ intGL π R, u.val = n * nᴴ := isPrimitiveMatrix_iff.1
    ⟨hn.mul hn.conjTranspose, lᴴ * l, hl.conjTranspose.mul hl, h_inv⟩
  have h_det : (nᴴ * H * n).det = u.1.det * H.det := by
    rw [← det_comm' hnl hln, ← Matrix.mul_assoc, ← hu_eq, det_mul]
  simp [h_det, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- A left invertible matrix whose columns fall into two blocks becomes primitive after
multiplication by a block upper triangular matrix with invertible diagonal blocks. -/
lemma exists_isPrimitiveMatrix_mul_fromBlocks (m : Matrix π (σ ⊕ τ) A) (hm : HasLeftInv m) :
    ∃ᵉ (a : GL σ A) (e : GL τ A) (z : Matrix σ τ A),
      IsPrimitiveMatrix R (m * fromBlocks a.val z 0 e.val) := by
  -- Some `b`, block triangular for the weight 0 on `σ` and 1 on `τ`, makes `m * b` primitive.
  obtain ⟨b, hb_tri, hb_prim⟩ := ad.isValuationPair.exists_isPrimitiveMatrix_mul hm (0 ⊕ᵥ 1)
  have h_lower : b.1.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ hb_tri zero_lt_one
  have h_blocks : fromBlocks b.1.toBlocks₁₁ b.1.toBlocks₁₂ 0 b.1.toBlocks₂₂ = b.1 := by
    rw [← h_lower, fromBlocks_toBlocks]
  -- The diagonal blocks of an invertible block triangular matrix are invertible.
  obtain ⟨h₁, h₂⟩ : IsUnit b.1.toBlocks₁₁ ∧ IsUnit b.1.toBlocks₂₂ := by
    rw [← isUnit_fromBlocks_zero₂₁ (B := b.1.toBlocks₁₂), h_blocks]
    exact b.isUnit
  exact ⟨h₁.unit, h₂.unit, b.1.toBlocks₁₂, by simpa [h_blocks]⟩

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- For an adelic pair `R ⊆ A` and a left invertible matrix `m` over `A`, there is an invertible
`a` whose columns span `{y | m y integral}` over `R`, with `m * a` primitive over `R`. -/
lemma exists_preimageLattice_eq_colLattice (hm : HasLeftInv m) :
    ∃ a : GL σ A, preimageLattice R m = colLattice R a.val ∧ IsPrimitiveMatrix R (m * a.val) := by
  -- Some invertible `a` makes `m * a` integral with an integral left inverse `l`.
  obtain ⟨a, -, h_int, l, hl_int, hl⟩ := ad.isValuationPair.exists_isPrimitiveMatrix_mul hm
  refine ⟨a, le_antisymm ?_ (colLattice_le h_int.transpose), h_int, l, hl_int, hl⟩
  -- Conversely, if `m v` is integral then `v = a (l m v)`, as `l * m` is inverse to `a`.
  intro v (hv : m *ᵥ v ∈ intVectors R π)
  have h_inv : a.val * (l * m) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, hl])
  exact ⟨l *ᵥ m *ᵥ v, hl_int.mulVec hv, by simp [h_inv]⟩

omit [DecidableEq π] ad in
/-- If the Gram matrix of the columns `(F | p)` for the form `J`, with `c` added on the diagonal of
the `p` block, has a determinant of nonzero generalised index (that is, a unit determinant), then
`F` has a left inverse over `A`. -/
lemma hasLeftInv_of_genIndex_det_ne_zero [DecidableEq ρ] {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    {p : Matrix π ρ A} {c : Aˣ}
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (h_det : genIndex N.det ≠ 0) : HasLeftInv F := by
  refine ⟨toRows₁ (N⁻¹ * (fromCols F p)ᴴ * J), ?_⟩
  let e : Matrix (σ ⊕ ρ) σ A := fromRows (1 : Matrix σ σ A) (0 : Matrix ρ σ A)
  -- The first block column of `N` is `(F | p)ᴴ * J * F`.
  have h_col : N * e = (fromCols F p)ᴴ * J * F := by
    simp [e, hN, Matrix.add_mul, Matrix.mul_assoc, fromCols_mul_fromRows, fromBlocks_mul_fromRows]
  have h_cancel : N⁻¹ * ((fromCols F p)ᴴ * J * F) = e := by
    rw [← h_col, N.nonsing_inv_mul_cancel_left e (genIndex.apply_ne_zero_iff.1 h_det)]
  -- the definition of `toRows₁` has to unfold, hence `using!`
  simpa [e, ← Matrix.mul_assoc, -fromRows_mul] using! congrArg toRows₁ h_cancel

omit [Fintype π] [DecidableEq π] in
/-- If `F` is integral and the columns of the invertible `a` span `{y | F y integral}`, the index of
`R^σ` in this lattice is the inverse of the generalised index of `det a`. -/
lemma submoduleIndex_intVectors_mul_genIndex_det [PolishSpace A] {a : GL σ A} (hF : IsIntMatrix R F)
    (h_sat : preimageLattice R F = colLattice R a.val) :
    submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.val.det = 1 := by
  have h_le : intVectors R σ ≤ colLattice R a.1 :=
    le_of_le_of_eq (fun v hv ↦ hF.mulVec hv) h_sat
  have h_one : submoduleIndex (colLattice R a.1) (intVectors R σ) = 1 :=
    relIndex_eq_one.2 (toAddSubgroup_mono h_le)
  have h_quot :
      1 / (submoduleIndex (intVectors R σ) (preimageLattice R F) : ℝ) = genIndex a.1.det := by
    simpa [h_one, h_sat] using submoduleIndex_colLattice_div (R := R) (M := a)
  -- the index is nonzero because `genIndex (det a)` is
  have h_pos : 0 < genIndex a.1.det := by simpa using genIndex_pos a.det
  grind

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] ad in
/-- Let `P = (F * a)ᴴ * u` with `u` hermitian and `P * Q = 1`, and let `N` be the Gram matrix of the
columns `(F | p)` for `u` with `c` added on the diagonal of the `p` block. Then the displayed
matrix, one plus a product of a block column and a block row, is `N` between two block triangular
matrices. -/
lemma one_add_fromRows_mul_fromCols_eq [DecidableEq ρ] {u : GL π A} {a : GL σ A}
    {Q : Matrix π σ A} {p : Matrix π ρ A} {c : Aˣ} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    (h_herm : u.1ᴴ = u.1) (hPQ : (F * a.1)ᴴ * u.1 * Q = 1)
    (hN : N = (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)) :
    1 + fromRows ((F * a.1)ᴴ * u.1) (pᴴ * u.1 * (1 - Q * ((F * a.1)ᴴ * u.1))) *
        fromCols (u⁻¹.1 * ((F * a.1)ᴴ * u.1)ᴴ - Q) (c⁻¹ • p) =
      fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) := by
  -- Write both sides as block matrices and compare the four blocks.
  set P : Matrix σ π A := (F * a.1)ᴴ * u.1
  set C : Matrix ρ σ A := -pᴴ * u.1 * Q * a.1ᴴ
  have hN_blocks : N = fromBlocks (Fᴴ * u.1 * F) (Fᴴ * u.1 * p) (pᴴ * u.1 * F)
      (pᴴ * u.1 * p + c • 1) := by
    simp [hN, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromBlocks_add]
  have hPu : u⁻¹.1 * Pᴴ = F * a.1 := by simp [P, h_herm, ← Matrix.mul_assoc]
  have h₁₁ : 1 + P * (u⁻¹.1 * Pᴴ - Q) = a.1ᴴ * (Fᴴ * u.1 * F) * a.1 := by
    rw [hPu, Matrix.mul_sub, hPQ]
    simp [P, Matrix.mul_assoc]
  have h₂₁ : pᴴ * u.1 * (1 - Q * P) * (u⁻¹.1 * Pᴴ - Q) =
      (C * (Fᴴ * u.1 * F) + pᴴ * u.1 * F) * a.1 := by
    have hQ : (1 - Q * P) * Q = 0 := by simp [Matrix.sub_mul, Matrix.mul_assoc, hPQ]
    rw [Matrix.mul_sub, Matrix.mul_assoc _ (1 - Q * P) Q, hQ, hPu]
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_neg_add]
  have h₂₂ : 1 + pᴴ * u.1 * (1 - Q * P) * (c⁻¹ • p) =
      (C * (Fᴴ * u.1 * p) + (pᴴ * u.1 * p + c • 1)) * (c⁻¹ • (1 : Matrix ρ ρ A)) := by
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg, add_assoc,
      add_comm, add_left_comm]
  rw [hN_blocks, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply,
    fromBlocks_multiply, h₁₁, h₂₂, h₂₁]
  simp [P, Matrix.mul_assoc]

variable [PolishSpace A]

/-- Jacobi's identity between the discriminants of a lattice and of its orthogonal complement. Let
`J` be unimodular hermitian, `F` integral and left invertible over `A`, and `n` primitive, with the
columns of `F` orthogonal to those of `n` and as many columns in all as `J` has rows. Take the Gram
matrix of the columns `(F | p)` and add the unit `c` on the diagonal of the `p` block. The
generalised index of its determinant is the product of the generalised index of the determinant on
`n` of the form `J + c⁻¹ J p pᴴ J`, of the square of the index of `R^σ` in `{y | F y integral}`,
and of `genIndex c ^ card ρ`. -/
lemma genIndex_det_orthogonal_mul_submoduleIndex_sq [DecidableEq ρ] {J : Matrix π π A}
    {F : Matrix π σ A} {n : Matrix π τ A} (hJ : IsUnimodular R J) (hF : IsIntMatrix R F)
    (hF_inv : HasLeftInv F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ) :
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1)).det := by
  -- Saturate `F` to a primitive `F * a` with left inverse `r`. With `P = (F * a)ᴴ * J` and
  -- `Q = J⁻¹ * rᴴ`, the integral matrix `B = (Q | n)` has an integral inverse `B'`. Compute the
  -- determinant of one matrix `H` twice: in the basis `B`, and by
  -- `det (1 + X * Y) = det (1 + Y * X)`.
  obtain ⟨a, h_sat, hFa, r, hr, hrFa⟩ := exists_preimageLattice_eq_colLattice (R := R) hF_inv
  obtain ⟨hn_int, l, hl, hln⟩ := hn
  obtain ⟨h_herm, u, hu, rfl⟩ := hJ
  let N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A :=
    (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)
  let P : Matrix σ π A := (F * a.1)ᴴ * u.1
  let Q : Matrix π σ A := u⁻¹.1 * rᴴ
  have hP : IsIntMatrix R P := hFa.conjTranspose.mul hu.isIntMatrix
  have hQ : IsIntMatrix R Q := hu.isIntMatrix_inv.mul hr.conjTranspose
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrFa
  have hPn : P * n = 0 := by simpa [P, Matrix.mul_assoc] using congrArg (a.1ᴴ * ·) hFn
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_left : B' * B = 1 := fromRows_mul_fromCols_eq_one hPQ hPn hln
  have h_right : B * B' = 1 :=
    (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2 h_left
  have hB : IsIntMatrix R B := fun i ↦ Sum.rec (hQ i) (hn_int i)
  have hB' : IsIntMatrix R B' := Sum.rec hP (hl.sub ((hl.mul hQ).mul hP))
  let X : Matrix π (σ ⊕ ρ) A := fromCols (u⁻¹.1 * Pᴴ - Q) (c⁻¹ • p)
  let Y : Matrix (σ ⊕ ρ) π A := fromRows P (pᴴ * u.1 * (1 - Q * P))
  let H : Matrix π π A := u.1 * (1 + X * Y)
  -- In the basis `B`, `H` is block triangular with diagonal blocks `1` and the form on `n`.
  have h_tri : (Bᴴ * H * B).det = (nᴴ * (u.1 + c⁻¹ • (u.1 * p * pᴴ * u.1)) * n).det := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
    simp [B, H, X, Y, hPQ, hPn, ← conjTranspose_mul, Units.smul_def, Matrix.mul_add, sub_eq_add_neg,
      Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.add_mul]
  -- `1 + Y * X` is `N` up to two block triangular factors, of determinants `det aᴴ` and
  -- `det a * c⁻¹ ^ card ρ`.
  have h_swap :
      1 + Y * X = fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) :=
    one_add_fromRows_mul_fromCols_eq h_herm hPQ rfl
  have h_factor : genIndex H.det =
      genIndex N.det * genIndex a.1.det ^ 2 * genIndex c⁻¹.1 ^ card ρ := by
    rw [det_mul, det_one_add_mul_comm, h_swap]
    simp [Units.smul_def, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]
    ring
  -- Equate the two computations of `genIndex H.det` and cancel the factors of `a` and of `c`.
  calc _ = genIndex N.det *
        (submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.1.det) ^ 2 *
          (genIndex c.1 * genIndex c⁻¹.1) ^ card ρ := by
        rw [← h_tri, ← genIndex_det_conj_of_isIntMatrix hB hB' h_left h_right, h_factor]
        ring
    _ = genIndex N.det := by
        rw [submoduleIndex_intVectors_mul_genIndex_det hF h_sat, ← map_mul]
        simp

/-- Jacobi's identity, over `R ⊂ A` modelled on `Ô ⊂ 𝔸_f` (`IsAdelic R`). Let `J` be unimodular
hermitian, `F` integral and `n` primitive, with `Fᴴ J n = 0` and `card π = card σ + card τ`; let `N`
be `(F | p)ᴴ J (F | p)` plus the unit `c` on the diagonal of the `p` block, and let `F` be left
invertible or `genIndex N.det ≠ 0`, where `genIndex a` is the inverse of the Haar-measure scaling
factor of multiplication by `a` (`0` for a non-unit). Then (a) every `u` with `nᴴ J u = 0` equals
`F v` for some `v` over `A`, and (b) `genIndex N.det` is the product of
`genIndex det (nᴴ (J + c⁻¹ J p pᴴ J) n)`, the square of the index of `R^σ` in `{y | F y integral}`,
and `genIndex c ^ card ρ`. -/
lemma Filling.jacobi_perp_discriminant [DecidableEq ρ] {J : Matrix π π A} {F : Matrix π σ A}
    {n : Matrix π τ A} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A} (hJ : IsUnimodular R J)
    (hF : IsIntMatrix R F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ)
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (hFN : HasLeftInv F ∨ genIndex N.det ≠ 0) :
    -- (a)
    (∀ u : π → A, nᴴ *ᵥ J *ᵥ u = 0 → ∃ v : σ → A, F *ᵥ v = u) ∧
    -- (b)
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex N.det := by
  have hF_inv : HasLeftInv F := hFN.elim id (hasLeftInv_of_genIndex_det_ne_zero hN)
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨h_herm, J, -, rfl⟩ := hJ
    obtain ⟨-, l, -, hln⟩ := hn
    exact exists_mulVec_eq_of_orthogonal h_herm hF_inv ⟨l, hln⟩ hFn hπ hu
  · simpa only [hN] using genIndex_det_orthogonal_mul_submoduleIndex_sq hJ hF hF_inv hn hFn hπ p c

end LatticeComplement

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

section Quotient

open Matrix Fintype Sum

variable {A : Type*} {π σ μ : Type} [CommRing A] [StarRing A] {R : Subring A} [Fintype π]
  [Fintype σ] [Fintype μ] [DecidableEq π] [DecidableEq σ] [DecidableEq μ]

omit [DecidableEq π] in
/-- Orthogonality for a hermitian form `J` is symmetric. -/
lemma orthogonal_symm {J : Matrix π π A} (hJ : Jᴴ = J) {ρ ρ' : Type} {x : Matrix π ρ A}
    {y : Matrix π ρ' A} (h : xᴴ * J * y = 0) : yᴴ * J * x = 0 := by
  rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hJ, ← Matrix.mul_assoc, h]

variable (R) in
/-- Let `Λ = R ^ π` carry the form `J`, and let the columns of `ι` be a basis of `Λ ∩ I` for an
isotropic space `I`. The columns of `B` represent a basis of the lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, and
`q` gives the coordinates of the class of a vector of `I^⊥` in this basis. -/
structure IsQuotientBasis (J : Matrix π π A) (ι : Matrix π σ A) (B : Matrix π μ A)
    (q : Matrix μ π A) : Prop where
  /-- The representatives lie in `Λ`. -/
  isIntMatrix_basis : IsIntMatrix R B
  /-- A vector of `Λ` has integral coordinates. -/
  isIntMatrix_coord : IsIntMatrix R q
  /-- The vectors of `I` have the class zero. -/
  coord_mul_isotropic : q * ι = 0
  /-- The coordinates of the columns of `B` are the unit vectors. -/
  coord_mul_basis : q * B = 1
  /-- The representatives lie in `I^⊥`. -/
  basis_orthogonal : ιᴴ * J * B = 0
  /-- A vector of `I^⊥` differs from the representative of its class by a vector of `I`, with
  coefficients that depend integrally on the vector. -/
  exists_eq_add : ∃ l : Matrix σ π A, IsIntMatrix R l ∧
    ∀ {ρ : Type} {x : Matrix π ρ A}, ιᴴ * J * x = 0 → x = ι * (l * x) + B * (q * x)

namespace IsQuotientBasis

variable {J : Matrix π π A} {ι : Matrix π σ A} {B : Matrix π μ A} {q : Matrix μ π A}
  {ρ ρ' : Type} {x : Matrix π ρ A} {y : Matrix π ρ' A}

omit [DecidableEq π] [DecidableEq σ] in
/-- The product of two vectors of `I^⊥` depends only on the class of the second. -/
lemma mul_basis_mul_coord (h : IsQuotientBasis R J ι B q) (hx : xᴴ * J * ι = 0)
    (hy : ιᴴ * J * y = 0) : xᴴ * J * B * (q * y) = xᴴ * J * y := by
  obtain ⟨l, -, hl⟩ := h.exists_eq_add
  conv_rhs => rw [hl hy]
  rw [Matrix.mul_add, ← Matrix.mul_assoc _ ι, hx, Matrix.zero_mul, zero_add, Matrix.mul_assoc _ B]

omit [DecidableEq π] [DecidableEq σ] in
/-- The form `Bᴴ J B` on the quotient is induced by `J`: on the coordinates of the classes of two
vectors of `I^⊥` it takes the value of `J` on the vectors themselves, for hermitian `J`. -/
lemma gram_coord (h : IsQuotientBasis R J ι B q) (hJ : Jᴴ = J) (hx : ιᴴ * J * x = 0)
    (hy : ιᴴ * J * y = 0) : (q * x)ᴴ * (Bᴴ * J * B) * (q * y) = xᴴ * J * y := by
  have h_swap {τ τ' : Type} (s : Matrix π τ A) (t : Matrix π τ' A) :
      (sᴴ * J * t)ᴴ = tᴴ * J * s := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ, Matrix.mul_assoc]
  have hy' : yᴴ * J * ι = 0 := orthogonal_symm hJ hy
  have hB : Bᴴ * J * ι = 0 := orthogonal_symm hJ h.basis_orthogonal
  -- Replace the class of `y` by `y`, transpose, and then replace the class of `x` by `x`.
  calc (q * x)ᴴ * (Bᴴ * J * B) * (q * y)
    _ = (q * x)ᴴ * (Bᴴ * J * y) := by rw [Matrix.mul_assoc, h.mul_basis_mul_coord hB hy]
    _ = (yᴴ * J * B * (q * x))ᴴ := by
      rw [conjTranspose_mul (yᴴ * J * B), h_swap y B]
    _ = (yᴴ * J * x)ᴴ := by rw [h.mul_basis_mul_coord hy' hx]
    _ = xᴴ * J * y := h_swap y x

omit [DecidableEq σ] in
/-- Let `Λ = R^π` carry the form `J`, let the columns of `ι` be a basis of `Λ ∩ I` for an isotropic
space `I`, and let `B` represent a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` (`IsQuotientBasis`). If `R` is
stable under `star` and `J` is unimodular over `R` (hermitian and in GL(R)), then so is the Gram
matrix `Bᴴ J B`. -/
lemma isUnimodular [IsStarStable R] (h : IsQuotientBasis R J ι B q) (hJ : IsUnimodular R J) :
    IsUnimodular R (Bᴴ * J * B) := by
  -- The columns of `D = J⁻¹ qᴴ` are integral, orthogonal to `I` and dual to those of `B`.
  have hJ_int : IsIntMatrix R J := hJ.isIntMatrix
  obtain ⟨h_herm, U, hU, rfl⟩ := hJ
  let D := U⁻¹.val * qᴴ
  have h_products {τ : Type} (s : Matrix π τ A) : sᴴ * U.val * D = (q * s)ᴴ := by
    simp [D, Matrix.mul_assoc]
  have h_dual : ιᴴ * U.val * D = 0 := by rw [h_products, h.coord_mul_isotropic, conjTranspose_zero]
  have h_inv : Bᴴ * U.val * B * (q * D) = 1 := by
    rw [h.mul_basis_mul_coord (orthogonal_symm h_herm h.basis_orthogonal) h_dual, h_products,
      h.coord_mul_basis, conjTranspose_one]
  refine ⟨by simp [h_herm, Matrix.mul_assoc], isPrimitiveMatrix_iff.1 ⟨?_, q * D, ?_, ?_⟩⟩
  · exact (h.isIntMatrix_basis.conjTranspose.mul hJ_int).mul h.isIntMatrix_basis
  · exact h.isIntMatrix_coord.mul
      (IsIntMatrix.mul (mem_intGL.1 hU).2 h.isIntMatrix_coord.conjTranspose)
  · exact mul_eq_one_comm.1 h_inv

end IsQuotientBasis

/-- Let `R` be an adelic ring (`IsAdelicRing R`) and `Λ = R ^ π` unimodular for `J`. Let the columns
of `ι₀` span an isotropic space `I`, and let those of `(ι₀ | y)` be a basis of `I^⊥`: they have a
left inverse, are orthogonal to `I` and are as many as the rank of `I^⊥`. Then for some invertible
`a` the columns of `ι₀ a` lie in `Λ`, and the quotient `(Λ ∩ I^⊥)/(Λ ∩ I)` has a basis `B` with
coordinates `q`. -/
lemma exists_isQuotientBasis [TopologicalSpace A] [IsAdelicRing R] {J : Matrix π π A}
    (hJ : IsUnimodular R J) {ι₀ : Matrix π σ A}
    {y : Matrix π μ A} (h_inv : HasLeftInv (fromCols ι₀ y)) (h_orth : ι₀ᴴ * J * fromCols ι₀ y = 0)
    (h_card : card π = card (σ ⊕ μ) + card σ) :
    ∃ (a : GL σ A) (B : Matrix π μ A) (q : Matrix μ π A),
      IsIntMatrix R (ι₀ * a.val) ∧ IsQuotientBasis R J (ι₀ * a.val) B q := by
  -- A block triangular change of basis makes `(ι₀ | y)` a basis `(ι | B)` of `Λ ∩ I^⊥`.
  obtain ⟨a, e, z, h_int, l, hl_int, hl⟩ :=
    exists_isPrimitiveMatrix_mul_fromBlocks (R := R) _ h_inv
  have h_orth' : (ι₀ * a.val)ᴴ * J * (fromCols ι₀ y * fromBlocks a.val z 0 e.val) = 0 := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc a.valᴴ, Matrix.mul_assoc a.valᴴ,
      h_orth, Matrix.mul_zero, Matrix.zero_mul]
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero] at h_int hl h_orth'
  have hι_int : IsIntMatrix R (ι₀ * a.val) := fun i k ↦ h_int i (inl k)
  have hB_int : IsIntMatrix R (ι₀ * z + y * e.val) := fun i k ↦ h_int i (inr k)
  refine ⟨a, ι₀ * z + y * e.val, l.toRows₂, hι_int, ?_⟩
  generalize ι₀ * a.val = ι, ι₀ * z + y * e.val = B at hB_int hl h_orth' ⊢
  -- The row blocks of the left inverse `l` give the coordinates with respect to `ι` and `B`.
  have h_blocks : fromBlocks (l.toRows₁ * ι) (l.toRows₁ * B) (l.toRows₂ * ι) (l.toRows₂ * B) =
      fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, fromRows_toRows, hl, fromBlocks_one]
  obtain ⟨h_left, -, h_zero, h_one⟩ := fromBlocks_inj.1 h_blocks
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at h_orth'
  obtain ⟨h_isotropic, hB_orth⟩ : ιᴴ * J * ι = 0 ∧ ιᴴ * J * B = 0 := h_orth'
  -- The columns of `(ι | B)` span all of `I^⊥`, as they are orthogonal to `ι` and left invertible.
  have h_decomp {ρ : Type} {x : Matrix π ρ A} (hx : ιᴴ * J * x = 0) :
      x = ι * (l.toRows₁ * x) + B * (l.toRows₂ * x) := by
    obtain ⟨h_herm, U, -, rfl⟩ := hJ
    have h_cols : (fromCols ι B)ᴴ * U.val * ι = 0 :=
      orthogonal_symm h_herm (by rw [mul_fromCols, h_isotropic, hB_orth, fromCols_zero])
    have h_col (k : ρ) : ιᴴ *ᵥ U.val *ᵥ x.col k = 0 := by
      rw [mulVec_mulVec]
      exact funext fun i : σ ↦ congrFun₂ hx i k
    have h_span (k : ρ) : ∃ w : σ ⊕ μ → A, fromCols ι B *ᵥ w = x.col k :=
      exists_mulVec_eq_of_orthogonal h_herm ⟨l, hl⟩ ⟨l.toRows₁, h_left⟩ h_cols h_card (h_col k)
    choose w hw using h_span
    have h_eq : fromCols ι B * (of w)ᵀ = x := ext_col hw
    -- As `l` is a left inverse of `(ι | B)`, the coefficients `w` of `x` are given by `l * x`.
    have h_coeff : (of w)ᵀ = l * x := by rw [← h_eq, ← Matrix.mul_assoc, hl, Matrix.one_mul]
    calc x = fromCols ι B * (l * x) := by rw [← h_coeff, h_eq]
      _ = ι * (l.toRows₁ * x) + B * (l.toRows₂ * x) := by
        rw [← fromCols_mul_fromRows, ← fromRows_mul, fromRows_toRows]
  exact {
    isIntMatrix_basis := hB_int
    isIntMatrix_coord := fun i k ↦ hl_int (inr i) k
    coord_mul_isotropic := h_zero
    coord_mul_basis := h_one
    basis_orthogonal := hB_orth
    exists_eq_add := ⟨l.toRows₁, fun i k ↦ hl_int (inl i) k, h_decomp⟩ }

end Quotient

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

section FundamentalDomains

open NumberField MeasureTheory Matrix Finset Variety ZSpan MeasurableEquiv mixedEmbedding

variable {E n : Type _} [Field E] [CMType E] [Fintype n]

/-- Let `t` be a unit of `(E ⊗ ℝ)ⁿ` and `F` a strict fundamental domain of the lattice of the
`t * y`, `y ∈ Eⁿ` whose class `frameTorsionClass m⁻¹ y`, the class of `m y` in `(𝔸_f/Ô)ⁿ`
(`AdelicTorsion E n`), is trivial. Then for all `z` and every class `w` exactly one `y ∈ Eⁿ` of
class `w` has `t * y + z ∈ F`. -/
lemma existsUnique_mul_toRealVectors_add_mem [DecidableEq n] {t : RealVectors E n} (ht : IsUnit t)
    {m : GL n (𝔸f E)} {F : Set (RealVectors E n)}
    (h_fund : ∀ x : RealVectors E n,
      ∃! l : classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft ht.unit), l.val + x ∈ F)
    (z : RealVectors E n) (w : AdelicTorsion E n) :
    ∃! y : n → E, t * toRealVectors y + z ∈ F ∧ frameTorsionClass m⁻¹ y = w := by
  have h_mem {v : RealVectors E n} :
      v ∈ classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft ht.unit) ↔
        ∃ y : n → E, frameTorsionClass m⁻¹ y = 0 ∧ t * toRealVectors y = v := by
    simp [mem_classLattice]
  -- Write `w` as the class of `y₀`; then `y ↦ t * (y - y₀)` maps the solutions to the lattice.
  obtain ⟨y₀, rfl⟩ := frameTorsionClass_surjective (g := m⁻¹) w
  obtain ⟨⟨l, hl⟩, hlF, hl_eq⟩ := h_fund (t * toRealVectors y₀ + z)
  obtain ⟨y, hy, rfl⟩ := h_mem.1 hl
  refine ⟨y + y₀, ⟨by simpa [mul_add, add_assoc] using hlF, by simp [hy]⟩, ?_⟩
  rintro y' ⟨hy'F, hy'⟩
  have hy'_shift : t * toRealVectors (y' - y₀) + (t * toRealVectors y₀ + z) ∈ F := by
    simpa [mul_sub, ← add_assoc] using hy'F
  have h_eq : t * toRealVectors (y' - y₀) = t * toRealVectors y :=
    congrArg Subtype.val (hl_eq ⟨_, h_mem.2 ⟨y' - y₀, by simp [hy'], rfl⟩⟩ hy'_shift)
  exact sub_eq_iff_eq_add.1 (toRealVectors_injective (ht.mul_left_cancel h_eq))

/-- Let `t ∈ (E ⊗ ℝ)ⁿ` (here `RealVectors E n`) and the finite adelic matrix `m` be invertible. The
vectors `(t j v * Φ v (x j))`, for `x ∈ Eⁿ` with `m x` integral (`Φ` is the CM type), form the group
`classLattice m⁻¹ ⊥ _` (`⊥`: the class of `m x` in `(𝔸_f/Ô)ⁿ` is to be zero; the last argument is
multiplication by `t`). It has a measurable strict fundamental domain `F` of volume
`(∏ w, ‖∏ j, t j w‖ ^ 2) / genIndex (det m) / volÔ E ^ n`, where `genIndex` is the inverse Haar
modulus and `volÔ E = 2 ^ r₂ / √|disc E|`. -/
lemma exists_fundamental_domain_classLattice [DecidableEq n] (t : RealVectors E n) (ht : IsUnit t)
    (m : GL n (𝔸f E)) :
    ∃ F : Set (RealVectors E n),
      MeasurableSet F ∧
      -- (a) the volume of `F`
      volume.real F =
        (∏ w : InfinitePlace E, ‖∏ j : n, t j w‖ ^ 2) / genIndex m.val.det /
          volÔ E ^ Fintype.card n ∧
      -- (b) `F` is a fundamental domain of the lattice
      ∀ x : RealVectors E n, ∃! l : classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft ht.unit),
        l.val + x ∈ F := by
  -- Let `F` be the box of a `ℤ`-basis of the lattice and `a` the adelic matrix `(diag t, m)`. For
  -- each adelic `x` exactly one `ξ ∈ Eⁿ` has `a (ξ + x) ∈ F × Ôⁿ`, so unfolding over `𝔸ⁿ / Eⁿ`
  -- gives `vol (F × Ôⁿ) = |det a|`.
  let L : Submodule ℤ (RealVectors E n) := classLattice m⁻¹ ⊥ (.smulLeft ht.unit)
  obtain ⟨F, h_meas, h_fund⟩ : ∃ F, MeasurableSet F ∧ ∀ x, ∃! l : L, l.1 + x ∈ F := by
    let b : Module.Basis _ ℝ (RealVectors E n) := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
    have h_span := exist_unique_vadd_mem_fundamentalDomain b
    rw [Module.Basis.ofZLatticeBasis_span] at h_span
    exact ⟨fundamentalDomain b, fundamentalDomain_measurableSet b, h_span⟩
  refine ⟨F, h_meas, ?_, h_fund⟩
  let a : GL n (𝔸 E) :=
    mkAdelicGL (fun w ↦ (diagGL fun j ↦ (ht.apply j).unit).map (Pi.evalRingHom _ w), m)
  -- `S = F × Ôⁿ`, as a set of adelic vectors
  let S : Set (n → 𝔸 E) :=
    arrowProdEquivProdArrow _ _ n ⁻¹' F ×ˢ Set.univ.pi fun _ ↦ (Ô E : Set (𝔸f E))
  have hS : MeasurableSet S :=
    (arrowProdEquivProdArrow ..).measurable (h_meas.prod (.univ_pi fun _ ↦ isOpen_Ô.measurableSet))
  have h_count (x : n → 𝔸 E) : {ξ : n → E | a.val *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard = 1 := by
    -- Translate by the infinite part of `a x`; the class to meet is minus that of its finite part.
    let z : RealVectors E n := fun i ↦ t i * (x i).1
    let w : AdelicTorsion E n := torsionClass (-fun i : n ↦ ∑ j : n, m i j * (x j).2)
    let q : (n → E) → (n → 𝔸 E) := fun ξ ↦ a.val *ᵥ (toAdele ∘ ξ + x)
    -- the infinite part of `a (ξ + x)`
    have h_inf (ξ : n → E) : (fun i : n ↦ (q ξ i).1) = t * toRealVectors ξ + z := by
      ext
      simp [q, a, z, diagonal, mulVec_eq_sum, mul_add, sum_add_distrib, ← prod_mk_sum]
    -- the finite part of `a (ξ + x)` is integral iff `ξ` has the class `w`
    have h_fin (ξ : n → E) : (∀ i : n, (q ξ i).2 ∈ Ô E) ↔ frameTorsionClass m⁻¹ ξ = w := by
      rw [show frameTorsionClass m⁻¹ ξ = torsionClass (m.val *ᵥ (algebraMap E (𝔸f E) ∘ ξ)) from rfl,
        torsionClass_eq_iff]
      simp [q, a, mulVec_eq_sum, mul_add, mul_comm, Algebra.smul_def, sum_add_distrib,
        ← prod_mk_sum]
    have h_mem (ξ : n → E) :
        q ξ ∈ S ↔ t * toRealVectors ξ + z ∈ F ∧ frameTorsionClass m⁻¹ ξ = w := by
      simp [← h_inf, ← h_fin, S, arrowProdEquivProdArrow]
    rw [Set.encard_eq_one, Set.singleton_iff_unique_mem]
    simpa [q, h_mem] using existsUnique_mul_toRealVectors_add_mem ht h_fund z w
  -- `lintegral_encard_rat_points`: `|det a⁻¹| * vol S` is the mean of this count over `𝔸ⁿ / Eⁿ`
  have h_vol : ENNReal.ofReal (ideleAbs a⁻¹.det) * volume S = 1 := by
    rw [lintegral_encard_rat_points a⁻¹ hS]
    simp [h_count]
  -- `vol S = vol F * volÔ ^ n`
  have h_real : volume.real F * volÔ E ^ Fintype.card n = ideleAbs a.det := by
    have h_volS : (volume S).toReal = volume.real F * volÔ E ^ Fintype.card n := by
      rw [(volume_measurePreserving_arrowProdEquivProdArrow ..).measure_preimage_equiv]
      simp [volume_pi_pi, Measure.volume_eq_prod, Measure.real]
    have h_inv : (ideleAbs a.det)⁻¹ * (volume S).toReal = 1 := by
      simpa using congrArg ENNReal.toReal h_vol
    simpa [h_volS] using (inv_eq_of_mul_eq_one_right h_inv).symm
  rw [← GeneralLinearGroup.val_det_apply, genIndex_eq_inv_finIdeleAbs m.det]
  simpa [a, field, Core.ideleAbs_det_mkAdelicGL] using h_real

/-- Let `c` be injective coordinates on a group `G`, with values in additive groups `V i` and
graded by `deg`, and let `F i` be strict fundamental domains of submonoids `L i` of `V i`. Let `Γ`
be a subgroup that acts on the coordinates from the right in a triangular way: every point of `L i`
is coordinate `i` of some `γ ∈ Γ` whose other coordinates of degree `≤ deg i` are those of `1`
(`h_onto`); if the coordinates of `γ ∈ Γ` of degree `< deg i` are those of `1`, then `c γ i ∈ L i`
(`h_mem`) and right multiplication by `γ` adds `c γ i` on the left to coordinate `i` (`h_transl`).
Then for every `x` exactly one `γ ∈ Γ` has `c (x γ)` in the box over the `F i`. -/
lemma Filling.existsUnique_mul_mem_box {G ι : Type*} [Group G] [Fintype ι] {V : ι → Type*}
    [∀ i : ι, AddGroup (V i)] (deg : ι → ℕ) (c : G → ∀ i : ι, V i) (h_inj : c.Injective)
    (Γ : Subgroup G) (L : ∀ i : ι, AddSubmonoid (V i)) (F : ∀ i : ι, Set (V i))
    (hF : ∀ (i : ι) (v : V i), ∃! l : L i, l.val + v ∈ F i)
    (h_onto : ∀ i : ι, ∀ l ∈ L i, ∃ γ : Γ, c γ i = l ∧ ∀ j ≠ i, deg j ≤ deg i → c γ j = c 1 j)
    (h_mem : ∀ (γ : Γ) (i : ι), (∀ j : ι, deg j < deg i → c γ j = c 1 j) → c γ i ∈ L i)
    (h_transl : ∀ (γ : Γ) (i : ι),
      (∀ j : ι, deg j < deg i → c γ j = c 1 j) → ∀ x : G, c (x * γ) i = c γ i + c x i)
    (x : G) :
    ∃! γ : Γ, c (x * γ) ∈ Set.univ.pi F := by
  classical
  have h_one (i : ι) : c 1 i = 0 := by simpa using h_transl 1 i (fun _ _ ↦ rfl) 1
  -- Existence: move the coordinates into their domains in the order of increasing degree.
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, ∀ i ∈ univ, c (x * γ) i ∈ F i := by
    refine univ.induction_on_max_value deg (by simp) fun a s ha h_max ⟨γ, hγ⟩ ↦ ?_
    obtain ⟨l, hl⟩ := (hF a (c (x * γ) a)).exists
    obtain ⟨δ, hδ, hδ_zero⟩ := h_onto a l l.property
    refine ⟨γ * δ, fun i hi ↦ ?_⟩
    -- `δ` shifts coordinate `a` by `l` and leaves the coordinates treated before unchanged
    have h_deg : deg i ≤ deg a := by grind
    have h_low (j : ι) (hj : deg j < deg i) : c δ j = c 1 j :=
      hδ_zero j (ne_of_apply_ne deg (hj.trans_le h_deg).ne) (hj.trans_le h_deg).le
    have h_shift : c (x * γ * δ) i = c δ i + c (x * γ) i := h_transl δ i h_low (x * γ)
    rw [Subgroup.coe_mul, ← mul_assoc, h_shift]
    obtain rfl | hi_s := mem_insert.1 hi
    · rwa [hδ]
    · rw [hδ_zero i (ne_of_mem_of_not_mem hi_s ha) (h_max i hi_s), h_one, zero_add]
      exact hγ i hi_s
  refine ⟨γ, by simpa using hγ, fun γ' hγ' ↦ ?_⟩
  -- Uniqueness: if `x * γ` and `x * γ * δ` are both in the box, the coordinates of `δ` vanish, by
  -- induction on the degree.
  obtain ⟨δ, rfl⟩ := mul_left_surjective γ γ'
  have h_coord (i : ι) : c δ i = c 1 i := by
    induction i using (measure deg).wf.induction with | _ i ih => ?_
    have h_box : c δ i + c (x * γ) i ∈ F i := by
      simpa [← h_transl δ i ih (x * γ), mul_assoc] using hγ' i
    have h_zero : (⟨c δ i, h_mem δ i ih⟩ : L i) = 0 :=
      (hF i (c (x * γ) i)).unique h_box (by simpa using hγ i)
    simpa [h_one] using h_zero
  simpa using h_inj (funext h_coord)

/-- The group of the vectors `(t v * Im Φ_v(s))_v`, for integers `s` of the CM field `E` with
`star s = -s`; here `Φ` is the CM type. -/
noncomputable def Filling.imSkewLattice (t : InfinitePlace E → ℝ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjoint (𝓞 E)).map
    (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (Φ v s.val).im)
      (by simp [funext_iff, mul_add]))

/-- A vector lies in `imSkewLattice t` iff it is `(t v * Im Φ_v(s))_v` for an integer `s` of `E`
with `star s = -s`. -/
lemma Filling.mem_imSkewLattice {t l : InfinitePlace E → ℝ} :
    l ∈ imSkewLattice t ↔
      ∃ s : 𝓞 E, star s = -s ∧ (fun v : InfinitePlace E ↦ t v * (Φ v s.val).im) = l :=
  Iff.rfl

/-- If `ι : 𝓞 E` is a unit with `star ι = -ι` and all `Φ_v(ι)` are imaginary, the group
`imSkewLattice t` consists of the vectors `(t v * Im Φ_v(ι) * Re Φ_v(a))_v`, `a` an integer of the
maximal real subfield. -/
lemma Filling.mem_imSkewLattice_iff_exists_real {t : InfinitePlace E → ℝ} {ι : 𝓞 E}
    (hι_unit : IsUnit ι) (hι_star : star ι = -ι)
    (h_re : ∀ v : InfinitePlace E, (Φ v ι.val).re = 0)
    (l : InfinitePlace E → ℝ) :
    l ∈ imSkewLattice t ↔ ∃ a : 𝓞 (maximalRealSubfield E),
      (fun v : InfinitePlace E ↦ t v * ((Φ v ι.val).im * (Φ v a.val.val).re)) = l := by
  -- substitute `s = ι * a`; then `star s = -s` says that `a` is fixed by complex conjugation
  have h_skew (a : 𝓞 E) : star (ι * a) = -(ι * a) ↔ star a = a := by
    simp [hι_star, hι_unit.ne_zero]
  have h_val (a : 𝓞 E) : (fun v : InfinitePlace E ↦ t v * (Φ v (ι * a).val).im) =
      fun v ↦ t v * ((Φ v ι.val).im * (Φ v a.val).re) := by simp [h_re]
  -- the integers `a` of `E` with `star a = a` are the integers of the real subfield
  have h_real (a : 𝓞 E) :
      star a = a ↔ ∃ a₀ : 𝓞 (maximalRealSubfield E), algebraMap _ (𝓞 E) a₀ = a :=
    IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) a
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, rfl⟩ : ι ∣ s := hι_unit.dvd
    obtain ⟨a₀, rfl⟩ := (h_real a).1 ((h_skew a).1 hs)
    exact ⟨a₀, (h_val (algebraMap _ (𝓞 E) a₀)).symm⟩
  · rintro ⟨a₀, rfl⟩
    exact ⟨_, (h_skew _).2 ((h_real _).2 ⟨a₀, rfl⟩), h_val (algebraMap _ (𝓞 E) a₀)⟩

/-- Given any nonzero skew integer `ι ∈ 𝓞 E` (`star ι = -ι`), the integral ideal
`I = {x : 𝓞 E⁺ | ∃ s : 𝓞 E, star s = -s ∧ (x : E) = (s : E) * (ι : E)}` of `𝓞 E⁺`. -/
private def skewProductIdeal (ι : 𝓞 E) : Ideal (𝓞 (maximalRealSubfield E)) where
  carrier := {x : 𝓞 (maximalRealSubfield E) |
    ∃ s : 𝓞 E, star s = -s ∧ ((x : maximalRealSubfield E) : E) = (s : E) * (ι : E)}
  add_mem' := by
    rintro a b ⟨sa, hsa, ha⟩ ⟨sb, hsb, hb⟩
    refine ⟨sa + sb, by rw [star_add, hsa, hsb, neg_add], ?_⟩
    push_cast
    rw [ha, hb, add_mul]
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨s, hs, hx⟩
    let cE : 𝓞 E := algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) c
    have hc_star : star cE = cE :=
      (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) cE).2 ⟨c, rfl⟩
    refine ⟨cE * s, by rw [star_mul', hc_star, hs, mul_neg], ?_⟩
    change (((c * x : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E) : E) = _
    push_cast
    rw [hx]
    change ((c : maximalRealSubfield E) : E) * ((s : E) * (ι : E)) =
      ((c : maximalRealSubfield E) : E) * (s : E) * (ι : E)
    ring

private lemma sq_skewProductIdeal_eq_span [LocallyUnramifiedCM E]
    (ι : 𝓞 E) (hι_ne : ι ≠ 0) (hι_star : star ι = -ι)
    (d₀ : 𝓞 (maximalRealSubfield E))
    (hd₀_val : ((d₀ : maximalRealSubfield E) : E) = -(ι.val * ι.val)) :
    skewProductIdeal ι ^ 2 = Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) := by
  classical
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    have hval : -(ι.val * ι.val) = 0 := by
      have := congrArg (fun z : 𝓞 (maximalRealSubfield E) ↦ ((z : maximalRealSubfield E) : E)) h0
      simpa [hd₀_val] using this
    exact hι_ne (Subtype.ext (mul_self_eq_zero.1 (neg_eq_zero.1 hval)))
  have hle : skewProductIdeal ι ^ 2 ≤ Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) := by
    rw [sq, Ideal.mul_le]
    rintro a ⟨sa, hsa, ha⟩ b ⟨sb, hsb, hb⟩
    rw [Ideal.mem_span_singleton]
    have hsab_star : star (-(sa * sb)) = -(sa * sb) := by
      rw [star_neg, star_mul', hsa, hsb, neg_mul_neg]
    obtain ⟨q, hq⟩ := (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) (-(sa * sb))).1
      hsab_star
    refine ⟨q, ?_⟩
    apply RingOfIntegers.coe_injective
    apply Subtype.ext
    change (((a * b : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E) : E) =
      (((d₀ * q : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E) : E)
    push_cast
    have hq_val : ((q : maximalRealSubfield E) : E) = -(sa.val * sb.val) := congrArg Subtype.val hq
    rw [ha, hb, hd₀_val, hq_val]
    ring
  have hge : Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) ≤ skewProductIdeal ι ^ 2 := by
    have hI_ne : skewProductIdeal ι ≠ ⊥ := by
      have hmem : d₀ ∈ skewProductIdeal ι := ⟨-ι, by simp [hι_star], by simp [hd₀_val]⟩
      intro hbot
      rw [hbot, Submodule.mem_bot] at hmem
      exact hd₀_ne hmem
    have hI2_ne : skewProductIdeal ι ^ 2 ≠ ⊥ := pow_ne_zero 2 hI_ne
    have hspan_ne : Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hd₀_ne
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI2_ne hspan_ne,
      Multiset.le_iff_count]
    intro P
    by_cases hP_mem : P ∈ UniqueFactorizationMonoid.normalizedFactors (skewProductIdeal ι ^ 2)
    · have hP_prime : Prime P :=
        UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
      have hP_ne_bot : P ≠ ⊥ := hP_prime.ne_zero
      have hP_isPrime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne_bot).1 hP_prime
      let p : IsDedekindDomain.HeightOneSpectrum (𝓞 (maximalRealSubfield E)) :=
        ⟨P, hP_isPrime, hP_ne_bot⟩
      obtain ⟨w, hw⟩ := FinPlace.comap_surjective (K := maximalRealSubfield E) (L := E)
        (algebraMap (maximalRealSubfield E) E) p
      obtain ⟨y, hy⟩ := LocallyUnramifiedCM.exists_sub_star_notMem w
      let s : 𝓞 E := y - star y
      have hs_star : star s = -s := by rw [star_sub, star_star, neg_sub]
      have hs_notMem : s ∉ w.asIdeal := hy
      have hx_star : star (s * ι) = s * ι := by rw [star_mul', hs_star, hι_star, neg_mul_neg]
      obtain ⟨x, hx_eq⟩ := (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) (s * ι)).1 hx_star
      have hx_val : ((x : maximalRealSubfield E) : E) = s.val * ι.val := congrArg Subtype.val hx_eq
      have hx_mem : x ∈ skewProductIdeal ι := ⟨s, hs_star, hx_val⟩
      have hx2_mem : x * x ∈ skewProductIdeal ι ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul hx_mem hx_mem
      have hu_star : star (-(s * s)) = -(s * s) := by rw [star_neg, star_mul', hs_star, neg_mul_neg]
      obtain ⟨u, hu_eq⟩ :=
        (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) (-(s * s))).1 hu_star
      have hu_val : ((u : maximalRealSubfield E) : E) = -(s.val * s.val) := congrArg Subtype.val hu_eq
      have hx2_eq : x * x = u * d₀ := by
        apply RingOfIntegers.coe_injective
        apply Subtype.ext
        change (((x * x : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E) : E) =
          (((u * d₀ : 𝓞 (maximalRealSubfield E)) : maximalRealSubfield E) : E)
        push_cast
        rw [hx_val, hu_val, hd₀_val]
        ring
      have hu_notMem : u ∉ P := by
        intro huP
        have hu_w : algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) u ∈ w.asIdeal := by
          have hcomap : w.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)) = P := by
            have := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw
            simpa [FinPlace.comap] using this
          rwa [← hcomap, Ideal.mem_comap] at huP
        rw [hu_eq, Ideal.neg_mem_iff] at hu_w
        rcases w.isPrime.mem_or_mem hu_w with h | h <;> exact hs_notMem h
      have hdvd_ud : skewProductIdeal ι ^ 2 ∣ Ideal.span ({u * d₀} : Set (𝓞 (maximalRealSubfield E))) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hx2_eq]
        exact hx2_mem
      have hu_ne : u ≠ 0 := fun h0 ↦ hu_notMem (by simp [h0])
      have hud_ne : Ideal.span ({u * d₀} : Set (𝓞 (maximalRealSubfield E))) ≠ ⊥ := by
        simpa [Ideal.span_singleton_eq_bot] using mul_ne_zero hu_ne hd₀_ne
      have hcnt_le :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI2_ne hud_ne).1 hdvd_ud
      have hcnt1 := Multiset.le_iff_count.1 hcnt_le P
      have hmul_span : Ideal.span ({u * d₀} : Set (𝓞 (maximalRealSubfield E))) =
          Ideal.span {u} * Ideal.span {d₀} := (Ideal.span_singleton_mul_span_singleton u d₀).symm
      have hspan_u_ne : Ideal.span ({u} : Set (𝓞 (maximalRealSubfield E))) ≠ ⊥ := by
        simpa [Ideal.span_singleton_eq_bot] using hu_ne
      have hcnt_u : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span ({u} : Set (𝓞 (maximalRealSubfield E))))) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem_u
        have hdvd_u : P ∣ Ideal.span ({u} : Set (𝓞 (maximalRealSubfield E))) :=
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_u
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd_u
        exact hu_notMem hdvd_u
      have hfac_mul : UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span ({u} : Set (𝓞 (maximalRealSubfield E))) * Ideal.span {d₀}) =
          UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u}) +
            UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d₀}) :=
        UniqueFactorizationMonoid.normalizedFactors_mul hspan_u_ne hspan_ne
      rw [hmul_span, hfac_mul, Multiset.count_add, hcnt_u, zero_add] at hcnt1
      exact hcnt1
    · rw [Multiset.count_eq_zero.2 hP_mem]
      exact Nat.zero_le _
  exact le_antisymm hle hge

/-- Let the CM field `E` satisfy `New.LocallyUnramifiedCM E` and let all `t v` be nonzero. Then the
group `imSkewLattice t` of rescaled imaginary parts of the integers `s` of `E` with `star s = -s`
has a measurable strict fundamental domain, whose volume is `∏ |t v| * √√|disc E|`. -/
lemma Filling.exists_fundamental_domain_im_skew [LocallyUnramifiedCM E] (t : InfinitePlace E → ℝ)
    (ht : ∀ v : InfinitePlace E, t v ≠ 0) :
    ∃ F : Set (InfinitePlace E → ℝ),
      MeasurableSet F ∧
      -- (a) the volume of `F`
      volume.real F = (∏ v : InfinitePlace E, |t v|) * √√|NumberField.discr E| ∧
      -- (b) `F` is a fundamental domain of the lattice
      ∀ x : InfinitePlace E → ℝ, ∃! l : imSkewLattice t, l.val + x ∈ F := by
  classical
  let w₀ : FinPlace E := Classical.arbitrary _
  obtain ⟨y₀, hy₀⟩ := LocallyUnramifiedCM.exists_sub_star_notMem w₀
  let ι : 𝓞 E := y₀ - star y₀
  have hι_ne : ι ≠ 0 := fun h0 ↦ hy₀ (by simp [ι, h0])
  have hι_star : star ι = -ι := by rw [star_sub, star_star, neg_sub]
  have h_re (v : InfinitePlace E) : (Φ v ι.val).re = 0 := by
    have h1 : starRingEnd ℂ (Φ v ι.val) = -Φ v ι.val := by
      simpa using congrArg (fun z : 𝓞 E ↦ Φ v z.val) hι_star
    have h2 := congrArg Complex.re h1
    simp only [Complex.conj_re, Complex.neg_re] at h2
    linarith
  have h_im_ne (v : InfinitePlace E) : (Φ v ι.val).im ≠ 0 := fun h_zero ↦ by
    have h0 : Φ v ι.val = 0 := Complex.ext (h_re v) h_zero
    exact hι_ne (Subtype.ext ((map_eq_zero_iff (Φ v) (Φ v).injective).1 h0))
  have hd₀_star : star (-(ι * ι)) = -(ι * ι) := by
    rw [star_neg, star_mul', hι_star, neg_mul_neg]
  obtain ⟨d₀, hd₀_eq⟩ :=
    (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) (-(ι * ι))).1 hd₀_star
  have hd₀_val : ((d₀ : maximalRealSubfield E) : E) = -(ι.val * ι.val) :=
    congrArg Subtype.val hd₀_eq
  have hI_sq : skewProductIdeal ι ^ 2 = Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) :=
    sq_skewProductIdeal_eq_span ι hι_ne hι_star d₀ hd₀_val
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by
    have hval : -(ι.val * ι.val) = 0 := by
      have := congrArg (fun z : 𝓞 (maximalRealSubfield E) ↦ ((z : maximalRealSubfield E) : E)) h0
      simpa [hd₀_val] using this
    exact hι_ne (Subtype.ext (mul_self_eq_zero.1 (neg_eq_zero.1 hval)))
  have hI_ne : skewProductIdeal ι ≠ ⊥ := fun hbot ↦ by
    have h0 : Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E))) = ⊥ := by
      rw [← hI_sq, hbot]; simp
    exact hd₀_ne (Ideal.span_singleton_eq_bot.1 h0)
  have h_absNorm_I : (Ideal.absNorm (skewProductIdeal ι) : ℝ) =
      ∏ v : InfinitePlace E, |(Φ v ι.val).im| := by
    have h_abs (v : InfinitePlace E) : |(Φ v ι.val).im| = ‖Φ v ι.val‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, h_re v]
      simp [Real.sqrt_mul_self_eq_abs]
    have h_norm_d₀ : |(Algebra.norm ℤ d₀ : ℝ)| =
        (∏ v : InfinitePlace E, |(Φ v ι.val).im|) ^ 2 := by
      have hprod := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (d₀ : maximalRealSubfield E))
      have h_lhs : ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ (d₀ : maximalRealSubfield E))‖ =
          |(Algebra.norm ℤ d₀ : ℝ)| := by
        rw [← Algebra.coe_norm_int d₀]
        simp [Complex.norm_intCast]
      rw [h_lhs, norm_prod] at hprod
      rw [hprod]
      let eReal : InfinitePlace (maximalRealSubfield E) ≃ (maximalRealSubfield E →+* ℂ) :=
        { toFun := InfinitePlace.embedding
          invFun := InfinitePlace.mk
          left_inv := fun w ↦ InfinitePlace.mk_embedding w
          right_inv := fun φ ↦ InfinitePlace.embedding_mk_eq_of_isReal
            (NumberField.IsTotallyReal.complexEmbedding_isReal φ) }
      let eEmb : InfinitePlace E ≃ (maximalRealSubfield E →ₐ[ℚ] ℂ) :=
        ((IsCMField.equivInfinitePlace E).trans eReal).trans (RingHom.equivRatAlgHom _ _)
      have heEmb_apply (v : InfinitePlace E) (a : maximalRealSubfield E) :
          eEmb v a = Φ v (a : E) := by
        let φ : maximalRealSubfield E →+* ℂ := (Φ v).comp (algebraMap (maximalRealSubfield E) E)
        have h_below : IsCMField.equivInfinitePlace E v = InfinitePlace.mk φ := by
          simp [φ, ← InfinitePlace.comap_mk, mk_Φ]
        have h_emb : (IsCMField.equivInfinitePlace E v).embedding = φ := by
          rw [h_below, InfinitePlace.embedding_mk_eq_of_isReal
            (NumberField.IsTotallyReal.complexEmbedding_isReal φ)]
        exact RingHom.congr_fun h_emb a
      rw [← Fintype.prod_equiv eEmb (fun v ↦ ‖eEmb v (d₀ : maximalRealSubfield E)‖)
        (fun b : maximalRealSubfield E →ₐ[ℚ] ℂ ↦ ‖b (d₀ : maximalRealSubfield E)‖) (fun _ ↦ rfl)]
      simp_rw [← Finset.prod_pow, h_abs]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [heEmb_apply v, hd₀_val, map_neg, norm_neg, map_mul, norm_mul, sq]
    have h_absNorm_sq : (Ideal.absNorm (skewProductIdeal ι) : ℝ) ^ 2 =
        |(Algebra.norm ℤ d₀ : ℝ)| := by
      have h1 : Ideal.absNorm (skewProductIdeal ι) ^ 2 =
          Ideal.absNorm (Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E)))) := by
        rw [← map_pow, hI_sq]
      have h2 : Ideal.absNorm (Ideal.span ({d₀} : Set (𝓞 (maximalRealSubfield E)))) =
          (Algebra.norm ℤ d₀).natAbs := Ideal.absNorm_span_singleton d₀
      rw [← Nat.cast_pow, h1, h2]
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs]
    have h_eq_sq : (Ideal.absNorm (skewProductIdeal ι) : ℝ) ^ 2 =
        (∏ v : InfinitePlace E, |(Φ v ι.val).im|) ^ 2 := h_absNorm_sq.trans h_norm_d₀
    have h1_nonneg : 0 ≤ (Ideal.absNorm (skewProductIdeal ι) : ℝ) := Nat.cast_nonneg _
    have h2_nonneg : 0 ≤ ∏ v : InfinitePlace E, |(Φ v ι.val).im| :=
      Finset.prod_nonneg fun v _ ↦ abs_nonneg _
    nlinarith [sq_nonneg ((Ideal.absNorm (skewProductIdeal ι) : ℝ) -
      ∏ v : InfinitePlace E, |(Φ v ι.val).im|)]
  let J : FractionalIdeal (nonZeroDivisors (𝓞 (maximalRealSubfield E))) (maximalRealSubfield E) :=
    skewProductIdeal ι
  have hJ_ne : J ≠ 0 := by
    simpa [J, FractionalIdeal.coeIdeal_eq_zero] using hI_ne
  let Ju : (FractionalIdeal (nonZeroDivisors (𝓞 (maximalRealSubfield E))) (maximalRealSubfield E))ˣ :=
    Units.mk0 J hJ_ne
  obtain ⟨f, hf_meas, hf⟩ := exists_mixedEquiv_maximalRealSubfield (E := E)
  have h_det : (diagonal fun v ↦ -(t v / (Φ v ι.val).im)).toLin'.det ≠ 0 := by
    simp [Finset.prod_eq_zero_iff, ht, h_im_ne]
  let scale := (diagonal fun v ↦ -(t v / (Φ v ι.val).im)).toLin'.equivOfDetNeZero h_det
  let b : Module.Basis _ ℝ (InfinitePlace E → ℝ) :=
    ((fractionalIdealLatticeBasis (maximalRealSubfield E) Ju).map f).map scale
  refine ⟨fundamentalDomain b, fundamentalDomain_measurableSet b, ?_, fun x ↦ ?_⟩
  · let F₀ := fundamentalDomain (fractionalIdealLatticeBasis (maximalRealSubfield E) Ju)
    have h_image : fundamentalDomain b = (scale : (InfinitePlace E → ℝ) →ₗ[ℝ] _) '' (f '' F₀) := by
      rw [LinearEquiv.coe_coe, map_fundamentalDomain, map_fundamentalDomain]
    have h_abs_det : |LinearMap.det (scale : (InfinitePlace E → ℝ) →ₗ[ℝ] _)| =
        (∏ v : InfinitePlace E, |t v|) / (∏ v : InfinitePlace E, |(Φ v ι.val).im|) := by
      simp [scale, Finset.abs_prod, abs_div, Finset.prod_div_distrib]
    have h_pres : volume (f '' F₀) = volume F₀ := by
      rw [map_fundamentalDomain,
        ← hf_meas.measure_preimage (fundamentalDomain_measurableSet _).nullMeasurableSet,
        ← map_fundamentalDomain, f.injective.preimage_image]
    have h_vol : volume.real (fundamentalDomain b) =
        ((∏ v : InfinitePlace E, |t v|) / (∏ v : InfinitePlace E, |(Φ v ι.val).im|)) *
          volume.real F₀ := by
      rw [h_image, Measure.real, volume.addHaar_image_linearMap, h_pres, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), h_abs_det, Measure.real]
    have h_vol_F₀ : volume.real F₀ =
        (Ideal.absNorm (skewProductIdeal ι) : ℝ) * √|(NumberField.discr (maximalRealSubfield E) : ℝ)| := by
      rw [Measure.real, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        volume_fundamentalDomain_latticeBasis]
      have h_cx : InfinitePlace.nrComplexPlaces (maximalRealSubfield E) = 0 :=
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (maximalRealSubfield E)
      have h_norm_J : (Ju.val.absNorm : ℝ) = (Ideal.absNorm (skewProductIdeal ι) : ℝ) := by
        simp [Ju, J, FractionalIdeal.coeIdeal_absNorm]
      rw [h_cx, pow_zero, one_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by rw [h_norm_J]; positivity), h_norm_J]
      congr 1
      rw [ENNReal.coe_toReal]
      exact ((Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (NNReal.coe_nonneg _)).2
        (by rw [← NNReal.coe_pow, NNReal.sq_sqrt]; simp [Int.norm_eq_abs])).symm
    have h_prod_pos : (∏ v : InfinitePlace E, |(Φ v ι.val).im|) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro v _
      exact abs_ne_zero.2 (h_im_ne v)
    have hsqrt : √|(NumberField.discr (maximalRealSubfield E) : ℝ)| =
        √√|(NumberField.discr E : ℝ)| := by
      symm
      rw [← Int.cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq (E := E)]
      push_cast
      rw [Real.sqrt_sq_eq_abs]
    rw [h_vol, h_vol_F₀, h_absNorm_I, hsqrt]
    field_simp [h_prod_pos]
  · have h_scale_apply (w : InfinitePlace E → ℝ) (v : InfinitePlace E) :
        scale w v = -(t v / (Φ v ι.val).im) * w v := by
      simp [scale, Matrix.mulVec_diagonal]
    have h_lattice (l : InfinitePlace E → ℝ) :
        l ∈ Submodule.span ℤ (Set.range b) ↔ l ∈ imSkewLattice t := by
      have h_span_J : ∀ v : mixedEmbedding.mixedSpace (maximalRealSubfield E),
          v ∈ Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis (maximalRealSubfield E) Ju)) ↔
            ∃ a ∈ (Ju : FractionalIdeal (nonZeroDivisors (𝓞 (maximalRealSubfield E))) (maximalRealSubfield E)),
              mixedEmbedding (maximalRealSubfield E) a = v :=
        fun v ↦ mem_span_fractionalIdealLatticeBasis (maximalRealSubfield E) Ju
      have h_b_iff : l ∈ Submodule.span ℤ (Set.range b) ↔
          ∃ a ∈ (Ju : FractionalIdeal (nonZeroDivisors (𝓞 (maximalRealSubfield E))) (maximalRealSubfield E)),
            scale (f (mixedEmbedding (maximalRealSubfield E) a)) = l := by
        have h_map : Submodule.span ℤ (Set.range b) =
            (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis (maximalRealSubfield E) Ju))).map
              ((scale.toLinearMap.comp f.toLinearMap).restrictScalars ℤ) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        rw [h_map, Submodule.mem_map]
        constructor
        · rintro ⟨v0, hv0, rfl⟩
          obtain ⟨a, haJ, rfl⟩ := (h_span_J v0).1 hv0
          exact ⟨a, haJ, rfl⟩
        · rintro ⟨a, haJ, rfl⟩
          exact ⟨mixedEmbedding (maximalRealSubfield E) a, (h_span_J _).2 ⟨a, haJ, rfl⟩, rfl⟩
      rw [h_b_iff]
      constructor
      · rintro ⟨a, haJ, rfl⟩
        obtain ⟨x, hxI, rfl⟩ : ∃ x ∈ skewProductIdeal ι, (x : maximalRealSubfield E) = a := by
          simpa [Ju, J, FractionalIdeal.mem_coeIdeal] using haJ
        obtain ⟨s, hs_star, hx_eq⟩ := hxI
        refine ⟨s, hs_star, ?_⟩
        ext v
        have h_mul_im : (Φ v ((x : maximalRealSubfield E) : E)).re =
            -(Φ v s.val).im * (Φ v ι.val).im := by
          have hs_re : (Φ v s.val).re = 0 := by
            have h1 : starRingEnd ℂ (Φ v s.val) = -Φ v s.val := by
              simpa using congrArg (fun z : 𝓞 E ↦ Φ v z.val) hs_star
            have h2 := congrArg Complex.re h1
            simp only [Complex.conj_re, Complex.neg_re] at h2
            linarith
          rw [hx_eq, map_mul, Complex.mul_re, hs_re, h_re v]
          ring
        change t v * (Φ v s.val).im =
          scale (f (mixedEmbedding (maximalRealSubfield E) (x : maximalRealSubfield E))) v
        rw [h_scale_apply, hf]
        change t v * (Φ v s.val).im =
          -(t v / (Φ v ι.val).im) * (Φ v ((x : maximalRealSubfield E) : E)).re
        rw [h_mul_im]
        field_simp [h_im_ne v]
      · rintro ⟨s, hs_star, rfl⟩
        have hx_star : star (s * ι) = s * ι := by rw [star_mul', hs_star, hι_star, neg_mul_neg]
        obtain ⟨x, hx_eq⟩ := (IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) (s * ι)).1 hx_star
        have hx_val : ((x : maximalRealSubfield E) : E) = s.val * ι.val := congrArg Subtype.val hx_eq
        have hxI : x ∈ skewProductIdeal ι := ⟨s, hs_star, hx_val⟩
        have hxJ : (x : maximalRealSubfield E) ∈
            (Ju : FractionalIdeal (nonZeroDivisors (𝓞 (maximalRealSubfield E))) (maximalRealSubfield E)) :=
          (FractionalIdeal.mem_coeIdeal _).2 ⟨x, hxI, rfl⟩
        refine ⟨(x : maximalRealSubfield E), hxJ, ?_⟩
        ext v
        have h_mul_im : (Φ v ((x : maximalRealSubfield E) : E)).re =
            -(Φ v s.val).im * (Φ v ι.val).im := by
          have hs_re : (Φ v s.val).re = 0 := by
            have h1 : starRingEnd ℂ (Φ v s.val) = -Φ v s.val := by
              simpa using congrArg (fun z : 𝓞 E ↦ Φ v z.val) hs_star
            have h2 := congrArg Complex.re h1
            simp only [Complex.conj_re, Complex.neg_re] at h2
            linarith
          rw [hx_val, map_mul, Complex.mul_re, hs_re, h_re v]
          ring
        rw [h_scale_apply, hf]
        change -(t v / (Φ v ι.val).im) * (Φ v ((x : maximalRealSubfield E) : E)).re =
          t v * (Φ v s.val).im
        rw [h_mul_im]
        field_simp [h_im_ne v]
    exact (Equiv.subtypeEquivRight h_lattice).existsUnique_congr_right.1
      (exist_unique_vadd_mem_fundamentalDomain b x)

/-- Any CM field with at least two infinite places has root discriminant at least `2` (hence
`New.volÔ E ≤ 1`), by Minkowski's Euclidean-ball bound applied to `𝓞 E`. -/
lemma two_le_rootDiscr_of_two_le_numInfPlaces {E : Type} [Field E] [CMType E]
    (hf : 2 ≤ Core.numInfPlaces E) : 2 ≤ rootDiscr E := by
  by_contra h_lt
  push Not at h_lt
  set f : ℕ := Core.numInfPlaces E with hf_def
  have hf_pos : 0 < f := by lia
  have h_fac_le : ∀ m : ℕ, 2 ≤ m → ((4 : ℝ) / 3) ^ m * (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have h_bern : (2 : ℝ) ≤ (1 + (k : ℝ)⁻¹) ^ k := by
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ (k : ℝ)⁻¹ by linarith [inv_nonneg.2 hk_pos.le]) k
        rwa [mul_inv_cancel₀ hk_pos.ne', one_add_one_eq_two] at h1
      have h_ratio : 2 * (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
        have h_eq : (1 + (k : ℝ)⁻¹) ^ k * (k : ℝ) ^ k = ((k + 1 : ℕ) : ℝ) ^ k := by
          rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ hk_pos.ne', Nat.cast_add, Nat.cast_one]
        nlinarith [pow_pos hk_pos k]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      nlinarith [ih, h_ratio, pow_pos (show (0 : ℝ) < (k + 1 : ℕ) by positivity) k]
  let R : ℝ := Real.sqrt f
  have hR_pos : 0 < R := Real.sqrt_pos.2 (Nat.cast_pos.2 hf_pos)
  let rU : (𝔸 E)ˣ :=
    { val := (fun _ ↦ (R : ℂ), 1)
      inv := (fun _ ↦ ((R : ℂ)⁻¹), 1)
      val_inv := Prod.ext (funext fun _ ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hR_pos.ne'))
        (mul_one 1)
      inv_val := Prod.ext (funext fun _ ↦ inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hR_pos.ne'))
        (mul_one 1) }
  let y : GL Unit (𝔸 E) := diagGL fun _ : Unit ↦ rU
  have h_det : (2 / Real.pi * rootDiscr E) ^ (Core.numInfPlaces E * Fintype.card Unit) *
      ((Core.numInfPlaces E * Fintype.card Unit).factorial : ℝ) < ideleAbs y.det := by
    have hy_det : y.det = rU := Units.ext (by simp [y, diagGL])
    have h_idele : ideleAbs rU = (f : ℝ) ^ f := by
      rw [ideleAbs_apply, show (rU : 𝔸 E).1 = fun _ ↦ (R : ℂ) from rfl,
        show (rU : 𝔸 E).2 = 1 from rfl]
      simp [R, Core.numInfPlaces, hf_def]
    rw [hy_det, h_idele, Fintype.card_unit, mul_one, ← hf_def]
    have h_base : 2 / Real.pi * rootDiscr E < 4 / 3 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrd : 0 < rootDiscr E := rootDiscr_pos E
      have h1 : 2 / Real.pi < 2 / 3 := by gcongr
      nlinarith
    have h_pow : (2 / Real.pi * rootDiscr E) ^ f < (4 / 3) ^ f :=
      pow_lt_pow_left₀ h_base (by positivity [rootDiscr_pos E, Real.pi_pos]) hf_pos.ne'
    have h_fac_pos : (0 : ℝ) < (f.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos f)
    exact (mul_lt_mul_of_pos_right h_pow h_fac_pos).trans_le (h_fac_le f hf)
  obtain ⟨ξ, hξ_lat, hξ_len, hξ_ne⟩ := Core.exists_ne_zero_frameLength_lt_one y h_det
  have hx_ne : ξ () ≠ 0 := fun h ↦ hξ_ne (funext fun () ↦ h)
  have h_inv_eq : (y⁻¹.val *ᵥ toAdele ∘ ξ) () = rU⁻¹.val * toAdele (ξ ()) := by
    simp [y, diagGL, mulVec_diagonal, ← map_inv]
  have hx_int : IsIntegral ℤ (ξ ()) := by
    have h_mem := hξ_lat ()
    rw [h_inv_eq] at h_mem
    have h_fin : (algebraMap E (𝔸f E)) (ξ ()) ∈ Ô E := by
      simpa [rU, toAdele] using h_mem
    exact algebraMap_mem_Ô.1 h_fin
  have h_sum_lt : ∑ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 < (f : ℝ) := by
    have h_sq : Core.frameLength y ξ ^ 2 < 1 := by
      have h_nn : 0 ≤ Core.frameLength y ξ := by
        unfold Core.frameLength
        exact norm_nonneg _
      nlinarith
    have h_fl : Core.frameLength y ξ ^ 2 = (∑ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2) / (f : ℝ) := by
      have hrU_inv : ((rU⁻¹ : (𝔸 E)ˣ) : 𝔸 E).1 = fun _ ↦ (R : ℂ)⁻¹ := rfl
      unfold Core.frameLength
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fintype.sum_prod_type_right]
      simp_rw [Fintype.sum_unique, h_inv_eq]
      simp [hrU_inv, R, toAdele, mul_pow, Real.sq_sqrt (Nat.cast_nonneg f),
        ← Finset.mul_sum, div_eq_inv_mul]
    rw [h_fl, div_lt_one (Nat.cast_pos.2 hf_pos)] at h_sq
    exact h_sq
  have h_prod_lt : ∏ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 < 1 := by
    have h_sum_w : ∑ _ : InfinitePlace E, (f : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hf_pos.ne')
    have h_amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : InfinitePlace E ↦ (f : ℝ)⁻¹) (fun v : InfinitePlace E ↦ ‖Φ v (ξ ())‖ ^ 2)
      (fun _ _ ↦ by positivity) h_sum_w (fun _ _ ↦ sq_nonneg _)
    have h_rhs : ∑ v : InfinitePlace E, (f : ℝ)⁻¹ * ‖Φ v (ξ ())‖ ^ 2 < 1 := by
      rw [← Finset.mul_sum, ← div_eq_inv_mul, div_lt_one (Nat.cast_pos.2 hf_pos)]
      exact h_sum_lt
    have h_lt_one : ∏ v : InfinitePlace E, (‖Φ v (ξ ())‖ ^ 2) ^ (f : ℝ)⁻¹ < 1 :=
      h_amgm.trans_lt h_rhs
    have h_pow_lt : (∏ v : InfinitePlace E, (‖Φ v (ξ ())‖ ^ 2) ^ (f : ℝ)⁻¹) ^ f < 1 ^ f :=
      pow_lt_pow_left₀ h_lt_one (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        hf_pos.ne'
    have h_eq : (∏ v : InfinitePlace E, (‖Φ v (ξ ())‖ ^ 2) ^ (f : ℝ)⁻¹) ^ f =
        ∏ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hf_pos.ne'), Real.rpow_one]
    simpa [h_eq] using h_pow_lt
  have h_norm_ge : 1 ≤ ∏ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 := by
    let xO : 𝓞 E := ⟨ξ (), hx_int⟩
    have hxO_ne : xO ≠ 0 := fun h ↦ hx_ne (congrArg Subtype.val h)
    have h_nz : Algebra.norm ℤ xO ≠ 0 := (Algebra.norm_ne_zero_iff (S := 𝓞 E)).2 hxO_ne
    have h_one : (1 : ℝ) ≤ |(Algebra.norm ℤ xO : ℝ)| := by
      exact_mod_cast Int.one_le_abs h_nz
    rwa [← Rat.cast_intCast, Algebra.coe_norm_int, abs_norm_eq_prod_norm_sq] at h_one
  linarith

/-- Any CM field satisfying `New.LocallyUnramifiedCM E` has at least two infinite places (`E⁺ ≠ ℚ`,
since `E / E⁺` is unramified everywhere so `E⁺ = ℚ` would force `|discr E| = 1`, contradicting
Minkowski's bound). -/
lemma LocallyUnramifiedCM.two_le_numInfPlaces {E : Type} [Field E] [CMType E]
    [LocallyUnramifiedCM E] : 2 ≤ Core.numInfPlaces E := by
  by_contra h_lt
  have h_pos : 0 < Core.numInfPlaces E := Fintype.card_pos
  have h_eq1 : Core.numInfPlaces E = 1 := by omega
  have h_rank_E : Module.finrank ℚ E = 2 := by
    rw [finrank_eq_two_mul_card_infinitePlace E, h_eq1, mul_one]
  have h_rank_F : Module.finrank ℚ (maximalRealSubfield E) = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
    have h2 : Module.finrank (maximalRealSubfield E) E = 2 :=
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E
    rw [h2, h_rank_E] at hmul
    omega
  have h_abs_F : |NumberField.discr (maximalRealSubfield E)| = 1 := by
    have h_bij : Function.Bijective (Algebra.ofId ℚ (maximalRealSubfield E)) := by
      have hinj : Function.Injective (Algebra.ofId ℚ (maximalRealSubfield E)).toLinearMap :=
        (Algebra.ofId ℚ (maximalRealSubfield E)).injective
      have hsurj : Function.Surjective (Algebra.ofId ℚ (maximalRealSubfield E)).toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_self, h_rank_F])).1 hinj
      exact ⟨hinj, hsurj⟩
    have h_equiv : ℚ ≃ₐ[ℚ] maximalRealSubfield E :=
      AlgEquiv.ofBijective (Algebra.ofId ℚ (maximalRealSubfield E)) h_bij
    have he : 𝓞 ℚ ≃ₐ[ℤ] 𝓞 (maximalRealSubfield E) :=
      { RingOfIntegers.mapAlgEquiv h_equiv with
        commutes' := fun r ↦ by
          apply RingOfIntegers.coe_injective
          simp [map_intCast] }
    have h_discr_eq : NumberField.discr (maximalRealSubfield E) = NumberField.discr ℚ := by
      rw [NumberField.discr, NumberField.discr]
      let bQ := NumberField.RingOfIntegers.basis ℚ
      let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) ≃
          Module.Free.ChooseBasisIndex ℤ (𝓞 (maximalRealSubfield E)) :=
        Fintype.equivOfCardEq (by
          rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
            NumberField.RingOfIntegers.rank, NumberField.RingOfIntegers.rank,
            Module.finrank_self, h_rank_F])
      let bF := (bQ.map he.toLinearEquiv).reindex eIdx
      have h_bF : Algebra.discr ℤ (NumberField.RingOfIntegers.basis (maximalRealSubfield E)) =
          Algebra.discr ℤ bF :=
        Algebra.discr_eq_discr (𝓞 (maximalRealSubfield E))
          (NumberField.RingOfIntegers.basis (maximalRealSubfield E)) bF
      rw [h_bF]
      have h_reidx : Algebra.discr ℤ bF = Algebra.discr ℤ (bQ.map he.toLinearEquiv) := by
        dsimp only [bF]
        rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
      rw [h_reidx]
      have h_mat : Algebra.traceMatrix ℤ (bQ.map he.toLinearEquiv) = Algebra.traceMatrix ℤ bQ := by
        ext i j
        simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Module.Basis.map_apply,
          AlgEquiv.toLinearEquiv_apply, ← map_mul]
        exact Algebra.trace_eq_of_algEquiv he (bQ i * bQ j)
      simp only [Algebra.discr, h_mat]
      rfl
    rw [h_discr_eq, NumberField.discr_rat]
    norm_num
  have h_abs_E : |NumberField.discr E| = 1 := by
    rw [abs_discr_eq_discr_maximalRealSubfield_sq, ← sq_abs, h_abs_F, one_pow]
  have h_rd_one : rootDiscr E = 1 := by
    have hsq := abs_discr_eq_rootDiscr_pow (K := E)
    have h_abs_R : (|(NumberField.discr E : ℝ)|) = 1 := by exact_mod_cast h_abs_E
    rw [h_abs_R, h_eq1, pow_one] at hsq
    have hrd_pos : 0 < rootDiscr E := rootDiscr_pos E
    nlinarith [sq_nonneg (rootDiscr E - 1)]
  have h_det : (2 / Real.pi * rootDiscr E) ^ (Core.numInfPlaces E * Fintype.card Unit) *
      ((Core.numInfPlaces E * Fintype.card Unit).factorial : ℝ) <
        ideleAbs (1 : GL Unit (𝔸 E)).det := by
    rw [h_rd_one, h_eq1, Fintype.card_unit, mul_one, pow_one, mul_one, Nat.factorial_one,
      Nat.cast_one, mul_one, map_one, map_one]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_lt_one Real.pi_pos]
    linarith
  obtain ⟨ξ, hξ_lat, hξ_len, hξ_ne⟩ := Core.exists_ne_zero_frameLength_lt_one (1 : GL Unit (𝔸 E)) h_det
  have hx_ne : ξ () ≠ 0 := fun h ↦ hξ_ne (funext fun () ↦ h)
  have hx_int : IsIntegral ℤ (ξ ()) := by
    have h_mem := hξ_lat ()
    have h_fin : algebraMap E (𝔸f E) (ξ ()) ∈ Ô E := by simpa [toAdele] using h_mem
    exact algebraMap_mem_Ô.1 h_fin
  have h_sub : Subsingleton (InfinitePlace E) :=
    Fintype.card_le_one_iff_subsingleton.1 (by change Core.numInfPlaces E ≤ 1; omega)
  let v₀ : InfinitePlace E := Classical.arbitrary _
  have h_univ : (Finset.univ : Finset (InfinitePlace E)) = {v₀} := by
    ext v; simp [Subsingleton.elim v v₀]
  have h_sum_lt : ∑ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 < 1 := by
    have h_sq : Core.frameLength (1 : GL Unit (𝔸 E)) ξ ^ 2 < 1 := by
      have h_nn : 0 ≤ Core.frameLength (1 : GL Unit (𝔸 E)) ξ := by
        unfold Core.frameLength; exact norm_nonneg _
      nlinarith
    have h_fl : Core.frameLength (1 : GL Unit (𝔸 E)) ξ ^ 2 =
        ∑ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 := by
      unfold Core.frameLength
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fintype.sum_prod_type_right]
      simp [toAdele]
    linarith
  have h_norm_ge : (1 : ℝ) ≤ ∏ v : InfinitePlace E, ‖Φ v (ξ ())‖ ^ 2 := by
    have h_prod := abs_norm_eq_prod_norm_sq (E := E) (ξ ())
    rw [← h_prod]
    let xO : 𝓞 E := ⟨ξ (), hx_int⟩
    have hxO_ne : xO ≠ 0 := fun h ↦ hx_ne (congrArg Subtype.val h)
    have hnorm_ne : Algebra.norm ℤ xO ≠ 0 := by
      intro h0
      have h0Q : Algebra.norm ℚ (ξ ()) = 0 := by
        have := Algebra.coe_norm_int xO
        rw [h0, Int.cast_zero] at this
        exact this.symm
      exact hx_ne (Algebra.norm_eq_zero_iff.1 h0Q)
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ xO| := Int.one_le_abs hnorm_ne
    have h2 : (Algebra.norm ℚ (ξ ()) : ℝ) = (Algebra.norm ℤ xO : ℝ) := by
      have := Algebra.coe_norm_int xO
      exact_mod_cast this.symm
    rw [h2]
    exact_mod_cast h1
  rw [h_univ, Finset.sum_singleton] at h_sum_lt
  rw [h_univ, Finset.prod_singleton] at h_norm_ge
  linarith

lemma HasUnitSubStar.two_le_numInfPlaces {E : Type} [Field E] [CMType E] [HasUnitSubStar E] :
    2 ≤ Core.numInfPlaces E :=
  LocallyUnramifiedCM.two_le_numInfPlaces

/-- Any CM field satisfying `New.LocallyUnramifiedCM E` has `New.volÔ E ≤ 1` (since it has at least
two infinite places and hence root discriminant at least `2`). -/
lemma LocallyUnramifiedCM.volÔ_le_one {E : Type} [Field E] [CMType E] [LocallyUnramifiedCM E] :
    volÔ E ≤ 1 := by
  have h_rd : 2 ≤ rootDiscr E :=
    two_le_rootDiscr_of_two_le_numInfPlaces LocallyUnramifiedCM.two_le_numInfPlaces
  rw [← NNReal.coe_le_coe, NNReal.coe_one, volÔ_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

lemma HasUnitSubStar.volÔ_le_one {E : Type} [Field E] [CMType E] [HasUnitSubStar E] :
    volÔ E ≤ 1 :=
  LocallyUnramifiedCM.volÔ_le_one

end FundamentalDomains

/-! ## Lattices with an integral Gram matrix -/

section IntegralLattice

open MeasureTheory Matrix Module Fintype ZSpan

/-- The fundamental domain of the product basis `Pi.basis b` is the product of the fundamental
domains; if these have volume `1`, so has the product. -/
lemma volume_fundamentalDomain_pi_basis {ι : Type*} [Fintype ι] {σ V : ι → Type*}
    [∀ i : ι, NormedAddCommGroup (V i)] [∀ i : ι, NormedSpace ℝ (V i)]
    [∀ i : ι, MeasureSpace (V i)] [∀ i : ι, SigmaFinite (volume : Measure (V i))]
    (b : ∀ i : ι, Basis (σ i) ℝ (V i)) (hb : ∀ i : ι, volume (fundamentalDomain (b i)) = 1) :
    volume (fundamentalDomain (Pi.basis b)) = 1 := by
  have h_pi : fundamentalDomain (Pi.basis b) = Set.univ.pi fun i ↦ fundamentalDomain (b i) :=
    Set.ext fun x ↦ by simp [mem_fundamentalDomain, Sigma.forall]
  simp [h_pi, volume_pi_pi, hb]

/-- The unit square in `ℂ` has area `1`. -/
lemma volume_fundamentalDomain_basisOneI : volume (fundamentalDomain Complex.basisOneI) = 1 := by
  rw [measure_congr (fundamentalDomain_ae_parallelepiped Complex.basisOneI volume),
    ← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.volume_parallelepiped]

/-- Let `L` be a lattice in a real vector space with a basis `e` whose fundamental domain has
measure `1`. If the euclidean product in the coordinates of `e` is integral on `L`, then `L` has a
fundamental domain of finite measure at least `1`. -/
lemma exists_isAddFundamentalDomain_of_integral {V σ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] [Fintype σ] (e : Basis σ ℝ V) (he : μ (fundamentalDomain e) = 1)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (h_int : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, ∑ s : σ, e.repr x s * e.repr y s = n) :
    ∃ D : Set V, MeasurableSet D ∧ IsAddFundamentalDomain L D μ ∧ 1 ≤ μ D ∧ μ D ≠ ⊤ := by
  -- The measure is `|det M|` for the matrix `M` of a basis `b` of `L`, and `Mᵀ M` is an integer
  -- matrix with nonzero determinant.
  classical
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  let b : Basis σ ℤ L := (Free.chooseBasis ℤ L).reindex <| equivOfCardEq <| by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_eq_card_basis e]
  let M : Matrix σ σ ℝ := e.toMatrix (b.ofZLatticeBasis ℝ L)
  have h_det : M.det ≠ 0 := (e.isUnit_det (b.ofZLatticeBasis ℝ L)).ne_zero
  have h_entry (s t : σ) : ∃ n : ℤ, (Mᵀ * M) s t = n := by
    simpa [M, Matrix.mul_apply, Basis.toMatrix_apply] using h_int _ (b s).2 _ (b t).2
  choose N hN using h_entry
  have h_map : (Int.castRingHom ℝ).mapMatrix (of N) = Mᵀ * M := ext fun s t ↦ (hN s t).symm
  have h_cast : ((of N).det : ℝ) = M.det ^ 2 := by
    rw [← eq_intCast (Int.castRingHom ℝ), RingHom.map_det, h_map, det_mul, det_transpose, sq]
  have h_one_le : (1 : ℝ) ≤ M.det ^ 2 := by
    have h_pos : (0 : ℝ) < (of N).det := by simpa [h_cast, sq_pos_iff] using h_det
    rw [← h_cast]
    exact_mod_cast h_pos
  refine ⟨fundamentalDomain (b.ofZLatticeBasis ℝ L), fundamentalDomain_measurableSet _,
    ZLattice.isAddFundamentalDomain b μ, ?_, (fundamentalDomain_isBounded _).measure_lt_top.ne⟩
  rw [measure_fundamentalDomain _ μ e, he, mul_one, Basis.det_apply]
  exact ENNReal.one_le_ofReal.2 ((one_le_sq_iff_one_le_abs _).1 h_one_le)

end IntegralLattice

end New
