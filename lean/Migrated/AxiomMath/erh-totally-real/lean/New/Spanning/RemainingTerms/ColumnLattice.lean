import New.Spanning.RemainingTerms.FrameCount

/-!
# The covolume of the lattice of columns

The tuples of vectors of the lattice `Λ ∩ X₀` of a class form a lattice in the product of the
complex places. The real inner product of two of its points is an integer, so its covolume is at
least `1`.

## Main definitions and results

* `New.Filling.columnLattice`, `New.Filling.exists_isAddFundamentalDomain_columnLattice`: the
  lattice of tuples of vectors of `Λ ∩ X₀` and its fundamental domain.

Notions from other files:

* `S : Filling E 𝔰`: the data of the filling theorem over the CM field `E` for the shape `𝔰`; the
  space `X₀` has a basis indexed by `𝔰.κ`, a set of `𝔰.k` elements.
* `c : S.Classes`: a class of the definite unitary group of `X₀`, with lattice `Λ`.
* `S.classCoordX₀ c`: the matrix that writes vectors of `X₀` in a basis of `Λ`; thus a vector lies
  in `Λ ∩ X₀` if its image under this matrix is integral.
* `Φ v`: the chosen complex embedding of `E` at the infinite place `v`.
* `Ô E`, `finAdeleMatrix q`: the integral finite adeles, and the matrix `q` over the finite adeles.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

open MeasureTheory Matrix Module Fintype NumberField

namespace New.Filling

open Variety

section Columns

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {ι : Type}

variable (E 𝔰 ι) in
/-- The point of the product of the complex places given by a matrix over `E` whose columns are
`ι` vectors of `X₀`: at the place `v`, the entry `q a l` goes to the conjugate of `Φ v (q a l)`. -/
def conjColumnsAtInfinity : Matrix 𝔰.κ ι E →+ (InfinitePlace E → ι → 𝔰.κ → ℂ) where
  toFun q v l a := star (Φ v (q a l))
  map_zero' := by simp [funext_iff]
  map_add' q q' := by simp [funext_iff]

@[simp]
lemma conjColumnsAtInfinity_apply (q : Matrix 𝔰.κ ι E) (v : InfinitePlace E) (l : ι) (a : 𝔰.κ) :
    conjColumnsAtInfinity E 𝔰 ι q v l a = star (Φ v (q a l)) :=
  rfl

lemma conjColumnsAtInfinity_injective : Function.Injective (conjColumnsAtInfinity E 𝔰 ι) := by
  intro q q' h_eq
  ext a l
  exact (Φ (Classical.arbitrary (InfinitePlace E))).injective
    (star_injective (congrFun₂ (congrFun h_eq _) l a))

/-- Let `Φ v` be the chosen complex embedding of `E` at the infinite place `v`. The map
`conjColumnsAtInfinity`, which sends a matrix `q` over `E` to the family of the complex conjugates
of its images `Φ v (q a l)`, indexed by the place `v`, the column `l` and the row `a`, has dense
range. -/
lemma denseRange_conjColumnsAtInfinity : DenseRange (conjColumnsAtInfinity E 𝔰 ι) := by
  -- `E` is dense in the product of the complex places; take one copy for each entry.
  let conjSwap (x : 𝔰.κ → ι → InfinitePlace E → ℂ) : InfinitePlace E → ι → 𝔰.κ → ℂ :=
    fun v l a ↦ star (x a l v)
  have h_surjective : Function.Surjective conjSwap :=
    fun y ↦ ⟨fun a l v ↦ star (y v l a), by simp [conjSwap]⟩
  have h_dense : DenseRange (Pi.map fun _ : 𝔰.κ ↦ Pi.map fun _ : ι ↦ RingHom.pi (Φ (E := E))) :=
    .piMap fun _ ↦ .piMap fun _ ↦ denseRange_Φ
  show DenseRange (conjSwap ∘ Pi.map fun _ : 𝔰.κ ↦ Pi.map fun _ : ι ↦ RingHom.pi (Φ (E := E)))
  exact h_surjective.denseRange.comp h_dense (by fun_prop)

variable (ι) in
/-- The tuples of vectors of `Λ ∩ X₀`, for the lattice `Λ` of the class `c`, as the columns of a
matrix. -/
def integralColumns (S : Filling E 𝔰) (c : S.Classes) : AddSubgroup (Matrix 𝔰.κ ι E) where
  carrier := {q : Matrix 𝔰.κ ι E | IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q)}
  zero_mem' := by simp [IsIntMatrix]
  add_mem' hq hq' := by simpa [Matrix.map_add, Matrix.mul_add] using hq.add hq'
  neg_mem' hq := by simpa [Matrix.map_neg] using hq.neg

variable (ι) in
/-- The image of the tuples of vectors of `Λ ∩ X₀` in the product of the complex places. -/
def columnLattice (S : Filling E 𝔰) (c : S.Classes) :
    AddSubgroup (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
  (S.integralColumns ι c).map (conjColumnsAtInfinity E 𝔰 ι)

/-- A point is in the lattice of columns if and only if it is the image under
`conjColumnsAtInfinity` of a matrix over `E` whose columns lie in the lattice of the class `c`. -/
lemma mem_columnLattice {S : Filling E 𝔰} {c : S.Classes} {x : InfinitePlace E → ι → 𝔰.κ → ℂ} :
    x ∈ S.columnLattice ι c ↔ ∃ q : Matrix 𝔰.κ ι E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q) ∧ conjColumnsAtInfinity E 𝔰 ι q = x :=
  .rfl

variable [Fintype ι]

instance {S : Filling E 𝔰} {c : S.Classes} : Countable (S.columnLattice ι c) := by
  have : Countable (Matrix 𝔰.κ ι E) := inferInstanceAs (Countable (𝔰.κ → ι → E))
  exact ((Set.to_countable _).image _).to_subtype

omit [Fintype ι] in
/-- If `q` and `q'` are matrices whose columns lie in `Λ ∩ X₀`, for the lattice `Λ` of the class
`c`, then the hermitian products of their columns, the entries of `qᴴ * q'`, are algebraic
integers. Here `E` contains a primitive root of unity of order `5040`. -/
lemma isIntegral_conjTranspose_mul {S : Filling E 𝔰} {c : S.Classes}
    {q q' : Matrix 𝔰.κ ι E} (hq : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q))
    (hq' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q')) (l l' : ι) :
    IsIntegral ℤ ((qᴴ * q') l l') := by
  have h_gram : (S.classCoordX₀ c * finAdeleMatrix q)ᴴ * S.latticeMiddle (𝔸f E) *
      (S.classCoordX₀ c * finAdeleMatrix q') = finAdeleMatrix (qᴴ * q') := calc
    _ = (finAdeleMatrix q)ᴴ * ((S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *
        finAdeleMatrix q' := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = finAdeleMatrix (qᴴ * q') := by
      rw [gram_classCoordX₀, Matrix.mul_one, ← finAdeleMatrix_conjTranspose, ← Matrix.map_mul]
  have h_int : ((S.classCoordX₀ c * finAdeleMatrix q)ᴴ * S.latticeMiddle (𝔸f E) *
      (S.classCoordX₀ c * finAdeleMatrix q')) l l' ∈ Ô E :=
    (hq.conjTranspose.mul S.isUnimodular_latticeMiddle.isIntMatrix).mul hq' l l'
  rw [h_gram] at h_int
  exact algebraMap_mem_Ô.1 h_int

/-- A nonzero vector of `Λ ∩ X₀`, for the lattice `Λ` of the class `c`, has length at least `1` at
some place, so the lattice of columns is discrete. -/
instance {S : Filling E 𝔰} {c : S.Classes} :
    DiscreteTopology (S.columnLattice ι c) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  -- The tuples all of whose vectors are short at every place form a neighbourhood of zero.
  let U : Set (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
    ⋂ (v : InfinitePlace E) (l : ι), {x | ∑ a : 𝔰.κ, ‖x v l a‖ ^ 2 < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun v ↦ isOpen_iInter_of_finite fun l ↦
    isOpen_lt (by fun_prop) continuous_const
  suffices h_zero : ({0} : Set (S.columnLattice ι c)) = Subtype.val ⁻¹' U by
    rw [h_zero]
    exact hU.preimage continuous_subtype_val
  ext ⟨x, hx⟩
  obtain ⟨q, hq, rfl⟩ := mem_columnLattice.1 hx
  refine ⟨fun h_eq ↦ ?_, fun h_short ↦ Subtype.ext ?_⟩
  · have h_point : conjColumnsAtInfinity E 𝔰 ι q = 0 := congrArg Subtype.val h_eq
    change conjColumnsAtInfinity E 𝔰 ι q ∈ U
    rw [h_point]
    simp [U]
  · have h_col (l : ι) : q.col l = 0 := col_eq_zero_of_norm_lt_one hq fun v ↦ by
      simpa using Set.mem_iInter₂.1 h_short v l
    have hq_zero : q = 0 := ext fun a l ↦ congrFun (h_col l) a
    simp [hq_zero]

end Columns

/-- Let `S` be filling data of shape `𝔰` over the CM field `E`, let `c` be a class of the definite
unitary group of `X₀ = E ^ 𝔰.κ`, with lattice `Λ`, and let `ι` be a finite set. The subgroup
`S.columnLattice ι c` is the image of the `ι`-tuples of vectors of `Λ ∩ X₀`, under the conjugates
of the chosen complex embeddings of `E`, in the product over the infinite places of `E` of the
spaces of `ι`-tuples of vectors of `ℂ ^ 𝔰.κ`. It spans this product over `ℝ`. -/
lemma span_columnLattice {E : Type} [Field E] [CMType E] {𝔰 : Shape} {ι : Type} [Fintype ι]
    {S : Filling E 𝔰} {c : S.Classes} :
    Submodule.span ℝ (S.columnLattice ι c : Set (InfinitePlace E → ι → 𝔰.κ → ℂ)) = ⊤ := by
  -- Every tuple of vectors of `X₀` has a nonzero integer multiple in `Λ ∩ X₀`, so the span
  -- contains the image of all such tuples, which is dense.
  have h_range : Set.range (conjColumnsAtInfinity E 𝔰 ι) ⊆
      Submodule.span ℝ (S.columnLattice ι c : Set (InfinitePlace E → ι → 𝔰.κ → ℂ)) := by
    rintro _ ⟨q, rfl⟩
    -- A common denominator of the finitely many coordinates makes them all integral.
    obtain ⟨N, hN, h_mem⟩ : ∃ N : ℕ, N ≠ 0 ∧
        ∀ x ∈ Set.range (S.classCoordX₀ c * finAdeleMatrix q).uncurry, (N : 𝔸f E) • x ∈ Ô E :=
      exists_natCast_smul_mem_of_isCompact E (Set.finite_range _).isCompact
        (isOpen_Ô.mem_nhds (zero_mem _))
    have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix (N • q)) := fun a l ↦ by
      simpa [Function.uncurry, Matrix.mul_apply, Finset.mul_sum, mul_left_comm] using
        h_mem _ ⟨(a, l), rfl⟩
    have h_point : conjColumnsAtInfinity E 𝔰 ι (N • q) ∈ S.columnLattice ι c :=
      mem_columnLattice.2 ⟨N • q, h_int, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hN : (N : ℝ) ≠ 0),
      Nat.cast_smul_eq_nsmul, ← map_nsmul]
    exact Submodule.subset_span h_point
  -- The span is closed and contains a dense set.
  have h_dense :
      Dense (Submodule.span ℝ (S.columnLattice ι c : Set (InfinitePlace E → ι → 𝔰.κ → ℂ)) :
        Set (InfinitePlace E → ι → 𝔰.κ → ℂ)) :=
    denseRange_conjColumnsAtInfinity.mono h_range
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.1 h_dense,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- Let the totally complex number field `E` contain an algebraic integer `i` with `i * i = -1`. For
an algebraic integer `x` of `E`, the sum over the infinite places `v` of the real parts of the
images `Φ v x` under the chosen embeddings, which is half the trace of `x`, is an integer. -/
lemma exists_int_eq_sum_re {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [PlaceEmbedding E] (h_neg_one : ∃ i : 𝓞 E, i * i = -1) {x : E}
    (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, ∑ v : InfinitePlace E, (Φ v x).re = n := by
  -- Let `i² = -1` in `E`, and let `t v` be the image of `x` under the embedding at `v` that sends
  -- `i` to `I`. The sum of the `t v` is an algebraic integer equal to `(p - q I) / 2`, for the
  -- traces `p` of `x` and `q` of `i x`. So its squared absolute value `(p² + q²) / 4` is an
  -- integer, and `p` is even.
  classical
  obtain ⟨i, hi⟩ := h_neg_one
  have h_trace {y : E} (hy : IsIntegral ℤ y) :
      ∃ n : ℤ, ∑ v : InfinitePlace E, 2 * (Φ v y).re = n := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = Algebra.trace ℚ E y :=
      IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace hy)
    exact ⟨n, by rw [← trace_eq_sum_Φ, ← hn, eq_intCast, Rat.cast_intCast]⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, ∑ v : InfinitePlace E, 2 * (Φ v x).re = p := h_trace hx
  obtain ⟨q, hq⟩ : ∃ q : ℤ, ∑ v : InfinitePlace E, 2 * (Φ v (i * x)).re = q :=
    h_trace (i.2.mul hx)
  let t (v : InfinitePlace E) : ℂ := if Φ v i = Complex.I then Φ v x else star (Φ v x)
  have h_term (v : InfinitePlace E) : t v = (Φ v x).re - (Φ v (i * x)).re * Complex.I := by
    have h_sq : Φ v i ^ 2 = Complex.I ^ 2 := by
      simpa [sq] using congrArg (fun y : 𝓞 E ↦ Φ v y) hi
    obtain h_eq_I | h_eq_neg_I : Φ v i = Complex.I ∨ Φ v i = -Complex.I :=
      sq_eq_sq_iff_eq_or_eq_neg.1 h_sq
    · simp [t, h_eq_I, Complex.ext_iff]
    · simp [t, h_eq_neg_I, Complex.ext_iff, neg_eq_self]
  have h_int : IsIntegral ℤ (∑ v : InfinitePlace E, t v) := .sum _ fun v _ ↦ by
    unfold t
    split_ifs
    exacts [map_isIntegral_int _ hx, map_isIntegral_int (starRingEnd ℂ) (map_isIntegral_int _ hx)]
  have h_sum : ∑ v : InfinitePlace E, t v = ((p : ℝ) - (q : ℝ) * Complex.I) / 2 := by
    simp only [h_term, ← hp, ← hq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h_norm : IsIntegral ℤ (algebraMap ℚ ℂ ((p ^ 2 + q ^ 2) / 4)) := by
    have h_eq : algebraMap ℚ ℂ ((p ^ 2 + q ^ 2) / 4) =
        (∑ v : InfinitePlace E, t v) * starRingEnd ℂ (∑ v : InfinitePlace E, t v) := by
      rw [h_sum, Complex.mul_conj, Complex.normSq_div]
      simp [Complex.normSq_apply, sq]
      norm_num
    rw [h_eq]
    exact h_int.mul (map_isIntegral_int (starRingEnd ℂ) h_int)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, algebraMap ℤ ℚ m = (p ^ 2 + q ^ 2) / 4 :=
    IsIntegrallyClosed.isIntegral_iff.1 h_norm.tower_bot_of_field
  have h_four : 4 * m = p ^ 2 + q ^ 2 := by
    rw [eq_intCast, eq_div_iff four_ne_zero, mul_comm] at hm
    exact_mod_cast hm
  obtain ⟨n, rfl⟩ : Even p := by
    obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' p
    · exact even_two_mul a
    · obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' q <;> lia
  rw [← Finset.mul_sum] at hp
  push_cast at hp
  exact ⟨n, by linarith⟩

/-- Let `S` be filling data over the CM field `E`, let `c` be a class of the definite unitary
group of `X₀ = E ^ 𝔰.κ`, with lattice `Λ`, and let `ι` be a finite set. The subgroup
`S.columnLattice ι c` is the image of the `ι`-tuples of vectors of `Λ ∩ X₀` under the conjugates
of the chosen complex embeddings, one for each infinite place. It has a measurable fundamental
domain whose Lebesgue measure is finite and at least `(volÔ E ^ (card ι * 𝔰.k))⁻¹`. -/
theorem exists_isAddFundamentalDomain_columnLattice {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (ι : Type) [Fintype ι] (S : Filling E 𝔰) (c : S.Classes) :
    ∃ D : Set (InfinitePlace E → ι → 𝔰.κ → ℂ),
      MeasurableSet D ∧
      IsAddFundamentalDomain (S.columnLattice ι c) D volume ∧
      ((volÔ E : ENNReal) ^ (Fintype.card ι * 𝔰.k))⁻¹ ≤ volume D ∧
      volume D ≠ ⊤ := by
  classical
  -- Extract a `GL 𝔰.κ (𝔸f E)` basis `m_inv` of the `Ô E`-lattice `S.classLatticeX₀ c` from
  -- `sublatticeBasis (S.gram_classCoordX₀ c) ⊤`.
  let V : Submodule E (𝔰.κ → E) := ⊤
  let eqv : 𝔰.κ ≃ Fin (Module.finrank E V) :=
    Fintype.equivOfCardEq (by simp [V])
  let M : Matrix 𝔰.κ (Fin (Module.finrank E V)) (𝔸f E) :=
    (sublatticeBasis (S.gram_classCoordX₀ c) V).val
  have hM_prim : IsPrimitiveMatrix (Ô E) (S.classCoordX₀ c * M) :=
    isPrimitiveMatrix_mul_sublatticeBasis (S.gram_classCoordX₀ c) V
  obtain ⟨y, a, ⟨Ly, hLy⟩, -, hM_eq⟩ :=
    exists_sublatticeBasis_eq_finAdeleMatrix_mul (S.gram_classCoordX₀ c) V
  let Msq : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := M.submatrix id eqv
  have hMsq_unit : IsUnit Msq := by
    let Lsq : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := a⁻¹.val.submatrix eqv eqv * (finAdeleMatrix Ly).submatrix eqv id
    have hLsq : Lsq * Msq = 1 := by
      have h_fin : finAdeleMatrix Ly * finAdeleMatrix y = 1 := by
        rw [finAdeleMatrix, finAdeleMatrix, ← Matrix.map_mul, hLy,
          Matrix.map_one _ (map_zero _) (map_one _)]
      have h_left : (a⁻¹.val * finAdeleMatrix Ly) * M = 1 := by
        rw [show M = finAdeleMatrix y * a.val from hM_eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (finAdeleMatrix Ly), h_fin, Matrix.one_mul, a.inv_mul]
      refine Matrix.ext fun i j ↦ ?_
      have h1 : ((a⁻¹.val * finAdeleMatrix Ly) * M) (eqv i) (eqv j) =
          (1 : Matrix _ _ _) (eqv i) (eqv j) := congrFun (congrFun h_left (eqv i)) (eqv j)
      simpa [Lsq, Msq, Matrix.mul_apply, Fintype.sum_equiv eqv, Matrix.one_apply,
        eqv.injective.eq_iff] using h1
    have h_det : IsUnit Msq.det :=
      isUnit_iff_exists_inv.2 ⟨Lsq.det, by rw [mul_comm, ← Matrix.det_mul, hLsq, Matrix.det_one]⟩
    exact (Matrix.isUnit_iff_isUnit_det Msq).2 h_det
  let m_inv : GL 𝔰.κ (𝔸f E) := hMsq_unit.unit
  let m : GL 𝔰.κ (𝔸f E) := m_inv⁻¹
  have hm_inv_val : m_inv.val = Msq := rfl
  -- `B = S.classCoordX₀ c * m_inv` is primitive over `Ô E`, hence integral with an integral left inverse.
  have hB_prim : IsPrimitiveMatrix (Ô E) (S.classCoordX₀ c * m_inv.val) := by
    have h_eq : S.classCoordX₀ c * m_inv.val = (S.classCoordX₀ c * M).submatrix id eqv := by
      refine Matrix.ext fun i j ↦ ?_
      simp [hm_inv_val, Msq, Matrix.mul_apply]
    obtain ⟨h_int, L, hL_int, hL_mul⟩ := hM_prim
    refine ⟨fun i j ↦ by rw [h_eq]; exact h_int i (eqv j), L.submatrix eqv id,
      fun i j ↦ hL_int (eqv i) j, ?_⟩
    rw [h_eq]
    refine Matrix.ext fun i j ↦ ?_
    have h1 := congrFun (congrFun hL_mul (eqv i)) (eqv j)
    simpa [Matrix.mul_apply, Matrix.one_apply, eqv.injective.eq_iff] using h1
  -- Since `B` and `S.latticeMiddle` are integral, `m_invᴴ * m_inv = Bᴴ * latticeMiddle * B` is integral,
  -- so `det(m_invᴴ * m_inv) ∈ Ô E`, giving `genIndex m_inv.det ≥ 1` and `genIndex m.det ≤ 1`.
  have hm_det_le : genIndex m.val.det ≤ 1 := by
    have h_gram : m_inv.valᴴ * m_inv.val =
        (S.classCoordX₀ c * m_inv.val)ᴴ * S.latticeMiddle (𝔸f E) * (S.classCoordX₀ c * m_inv.val) := by
      calc m_inv.valᴴ * m_inv.val
        _ = m_inv.valᴴ * 1 * m_inv.val := by rw [Matrix.mul_one]
        _ = m_inv.valᴴ * ((S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) * m_inv.val := by
            rw [S.gram_classCoordX₀ c]
        _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h_int_gram : IsIntMatrix (Ô E) (m_inv.valᴴ * m_inv.val) := by
      rw [h_gram]
      exact (hB_prim.1.conjTranspose.mul S.isUnimodular_latticeMiddle.isIntMatrix).mul hB_prim.1
    have h_det_mem : star m_inv.val.det * m_inv.val.det ∈ Ô E := by
      have h_det_eq : (m_inv.valᴴ * m_inv.val).det = star m_inv.val.det * m_inv.val.det := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose]
      rw [← h_det_eq]
      exact h_int_gram.det_mem
    have h_det_unit : IsUnit (star m_inv.val.det * m_inv.val.det) :=
      (m_inv.det.isUnit.map (starRingEnd (𝔸f E))).mul m_inv.det.isUnit
    have h_card := genIndex_eq_card isOpen_Ô isCompact_Ô h_det_mem h_det_unit
    have h_sq_eq : genIndex m_inv.val.det ^ 2 =
        (Nat.card (Ô E ⧸ Ideal.span {(⟨star m_inv.val.det * m_inv.val.det, h_det_mem⟩ : Ô E)}) : ℝ) := by
      rw [← h_card, map_mul, genIndex_star, sq]
    have h_pos_minv : 0 < genIndex m_inv.val.det := by
      simpa using genIndex_pos (R := 𝔸f E) m_inv.det
    have h_card_pos : (0 : ℝ) <
        (Nat.card (Ô E ⧸ Ideal.span {(⟨star m_inv.val.det * m_inv.val.det, h_det_mem⟩ : Ô E)}) : ℝ) := by
      rw [← h_sq_eq]; positivity
    have h_one_le_sq : (1 : ℝ) ≤ genIndex m_inv.val.det ^ 2 := by
      rw [h_sq_eq]
      exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast h_card_pos.ne')
    have h_one_le : 1 ≤ genIndex m_inv.val.det := by nlinarith
    have h_mul_one : genIndex m.val.det * genIndex m_inv.val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, show m.val * m_inv.val = 1 from m_inv.inv_mul,
        Matrix.det_one, map_one]
    have h_pos_m : 0 < genIndex m.val.det := by
      simpa using genIndex_pos (R := 𝔸f E) m.det
    nlinarith
  -- One column has a strict fundamental domain `F₀` of volume `1 / genIndex m.det / volÔ E ^ 𝔰.k`.
  obtain ⟨F₀, hF₀_meas, hF₀_vol, hF₀_fund⟩ :=
    exists_fundamental_domain_classLattice (E := E) (1 : RealVectors E 𝔰.κ) isUnit_one m
  have hF₀_vol_ge : ((volÔ E : ENNReal) ^ 𝔰.k)⁻¹ ≤ volume F₀ ∧ volume F₀ ≠ ⊤ := by
    have h_pos_m : 0 < genIndex m.val.det := by
      simpa using genIndex_pos (R := 𝔸f E) m.det
    have h_vol_real : volume.real F₀ = (genIndex m.val.det)⁻¹ * ((volÔ E : ℝ) ^ 𝔰.k)⁻¹ := by
      simpa [div_eq_mul_inv] using hF₀_vol
    have h_fin : volume F₀ ≠ ⊤ := by
      by_contra h_top
      have h0 : volume.real F₀ = 0 := by simp [Measure.real, h_top]
      rw [h_vol_real] at h0
      exact mul_ne_zero (inv_ne_zero h_pos_m.ne')
        (inv_ne_zero (pow_ne_zero _ (NNReal.coe_ne_zero.2 (volÔ_ne_zero (E := E))))) h0
    have h_ge_real : ((volÔ E : ℝ) ^ 𝔰.k)⁻¹ ≤ volume.real F₀ := by
      rw [h_vol_real]
      have h1 : 1 ≤ (genIndex m.val.det)⁻¹ := (one_le_inv₀ h_pos_m).2 hm_det_le
      nlinarith [inv_nonneg.2 (pow_nonneg (NNReal.coe_nonneg (volÔ E)) 𝔰.k)]
    refine ⟨?_, h_fin⟩
    rw [← ENNReal.ofReal_toReal h_fin, ← Measure.real]
    calc ((volÔ E : ENNReal) ^ 𝔰.k)⁻¹
      _ = ENNReal.ofReal (((volÔ E : ℝ) ^ 𝔰.k)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (volÔ_ne_zero (E := E)))) _),
            ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (volume.real F₀) := ENNReal.ofReal_le_ofReal h_ge_real
  -- Swap coordinates and conjugate: `(ι → 𝔰.κ → InfinitePlace E → ℂ) ≃ᵐ (InfinitePlace E → ι → 𝔰.κ → ℂ)`.
  let idxEquiv : (ι × 𝔰.κ) × InfinitePlace E ≃ (InfinitePlace E × ι) × 𝔰.κ :=
    { toFun := fun ⟨⟨l, a⟩, v⟩ ↦ ⟨⟨v, l⟩, a⟩
      invFun := fun ⟨⟨v, l⟩, a⟩ ↦ ⟨⟨l, a⟩, v⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eFlat₁ : (ι → RealVectors E 𝔰.κ) ≃ᵐ ((ι × 𝔰.κ) × InfinitePlace E → ℂ) :=
    (MeasurableEquiv.curry ι 𝔰.κ (InfinitePlace E → ℂ)).symm.trans
      (MeasurableEquiv.curry (ι × 𝔰.κ) (InfinitePlace E) ℂ).symm
  let ePerm : ((ι × 𝔰.κ) × InfinitePlace E → ℂ) ≃ᵐ ((InfinitePlace E × ι) × 𝔰.κ → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) idxEquiv
  let eFlat₂ : ((InfinitePlace E × ι) × 𝔰.κ → ℂ) ≃ᵐ (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
    (MeasurableEquiv.curry (InfinitePlace E × ι) 𝔰.κ ℂ).trans
      (MeasurableEquiv.curry (InfinitePlace E) ι (𝔰.κ → ℂ))
  let eConjC : ℂ ≃ᵐ ℂ :=
    (Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))).trans
      Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv.symm
  have heConjC_apply (z : ℂ) : eConjC z = star z := by
    apply Complex.ext <;> rfl
  have heConjC_mp : MeasurePreserving eConjC volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm.comp
      (((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
        Complex.volume_preserving_equiv_real_prod)
  let eConj : (InfinitePlace E → ι → 𝔰.κ → ℂ) ≃ᵐ (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.piCongrRight fun _ ↦
      MeasurableEquiv.piCongrRight fun _ ↦ eConjC
  let e : (ι → RealVectors E 𝔰.κ) ≃ᵐ (InfinitePlace E → ι → 𝔰.κ → ℂ) :=
    ((eFlat₁.trans ePerm).trans eFlat₂).trans eConj
  have he_mp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving eFlat₁ volume volume :=
      measurePreserving_curry.symm.comp measurePreserving_curry.symm
    have h2 : MeasurePreserving ePerm volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) idxEquiv
    have h3 : MeasurePreserving eFlat₂ volume volume :=
      measurePreserving_curry.comp measurePreserving_curry
    have h4 : MeasurePreserving eConj volume volume :=
      MeasureTheory.volume_preserving_pi fun _ ↦ MeasureTheory.volume_preserving_pi fun _ ↦
        MeasureTheory.volume_preserving_pi fun _ ↦ heConjC_mp
    exact h4.comp (h3.comp (h2.comp h1))
  have he_apply (f : ι → RealVectors E 𝔰.κ) (v : InfinitePlace E) (l : ι) (a : 𝔰.κ) :
      e f v l a = star (f l a v) := by
    change eConjC (f l a v) = star (f l a v)
    exact heConjC_apply (f l a v)
  have he_add (f g : ι → RealVectors E 𝔰.κ) : e (f + g) = e f + e g := by
    ext v l a; simp [he_apply]
  -- Take `D = e.symm ⁻¹' (Set.univ.pi fun _ ↦ F₀)`.
  let P : Set (ι → RealVectors E 𝔰.κ) := Set.univ.pi fun _ : ι ↦ F₀
  have hP_meas : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ hF₀_meas
  let D : Set (InfinitePlace E → ι → 𝔰.κ → ℂ) := e.symm ⁻¹' P
  have hD_meas : MeasurableSet D := e.symm.measurable hP_meas
  have hD_vol_eq : volume D = volume F₀ ^ Fintype.card ι := by
    have h_pre : volume D = volume P := by
      rw [← he_mp.measure_preimage hD_meas.nullMeasurableSet,
        show e ⁻¹' D = P by ext y; simp [D]]
    rw [h_pre, MeasureTheory.volume_pi_pi]
    simp
  have hD_vol : ((volÔ E : ENNReal) ^ (Fintype.card ι * 𝔰.k))⁻¹ ≤ volume D := by
    rw [hD_vol_eq, mul_comm, pow_mul, ENNReal.inv_pow]
    exact pow_le_pow_left' hF₀_vol_ge.1 _
  have hD_fin : volume D ≠ ⊤ := by
    rw [hD_vol_eq]
    exact ENNReal.pow_ne_top hF₀_vol_ge.2
  -- `S.classCoordX₀ c *ᵥ v` is integral iff `m *ᵥ v` is integral, by primitivity of `S.classCoordX₀ c * m_inv`.
  have h_vec_iff (v : 𝔰.κ → 𝔸f E) :
      (∀ i : 𝔰.MiddleIndex, (S.classCoordX₀ c *ᵥ v) i ∈ Ô E) ↔
        (∀ i : 𝔰.κ, (m.val *ᵥ v) i ∈ Ô E) := by
    obtain ⟨hB_int, LB, hLB_int, hLB_mul⟩ := hB_prim
    constructor
    · intro hv i
      have h_eq : m.val *ᵥ v = LB *ᵥ (S.classCoordX₀ c *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_one (LB * S.classCoordX₀ c),
          ← show m_inv.val * m.val = 1 from m_inv.mul_inv, ← Matrix.mul_assoc,
          Matrix.mul_assoc LB, hLB_mul, Matrix.one_mul]
      rw [h_eq]
      exact sum_mem fun j _ ↦ mul_mem (hLB_int i j) (hv j)
    · intro hv i
      have h_eq : S.classCoordX₀ c *ᵥ v = (S.classCoordX₀ c * m_inv.val) *ᵥ (m.val *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
          show m_inv.val * m.val = 1 from m_inv.mul_inv, Matrix.mul_one]
      rw [h_eq]
      exact sum_mem fun j _ ↦ mul_mem (hB_int i j) (hv j)
  -- Pull back `x` along `e` and solve uniquely in each column `l : ι` via `hF₀_fund`.
  have h_col_mem (f : ι → RealVectors E 𝔰.κ) :
      (∀ l : ι, f l ∈ classLattice m⁻¹ ⊥
        (ContinuousLinearEquiv.smulLeft (isUnit_one (M := RealVectors E 𝔰.κ)).unit)) ↔
        e f ∈ S.columnLattice ι c := by
    constructor
    · intro hf
      have h_ex (l : ι) : ∃ y : 𝔰.κ → E,
          (∀ i : 𝔰.MiddleIndex, (S.classCoordX₀ c *ᵥ (algebraMap E (𝔸f E) ∘ y)) i ∈ Ô E) ∧
            toRealVectors y = f l := by
        obtain ⟨y, hy_tor, hy_eq⟩ := (mem_classLattice (g := m⁻¹)).1 (hf l)
        have hy_eq' : toRealVectors y = f l := by
          simpa [ContinuousLinearEquiv.smulLeft] using hy_eq
        refine ⟨y, (h_vec_iff _).2 ?_, hy_eq'⟩
        have h0 : frameTorsionClass m⁻¹ y = 0 := hy_tor
        have h1 : ∀ i : 𝔰.κ, (m.val *ᵥ ((Algebra.linearMap E (𝔸f E)).compLeft 𝔰.κ) y) i ∈ Ô E := by
          simpa [frameTorsionClass, frameCoords] using h0
        exact h1
      choose q hq_int hq_eq using h_ex
      refine mem_columnLattice.2 ⟨Matrix.of fun a l ↦ q l a, fun i l ↦ ?_, ?_⟩
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, finAdeleMatrix] using hq_int l i
      · ext v l a
        simp [he_apply, conjColumnsAtInfinity, ← hq_eq l]
    · intro hx l
      obtain ⟨q, hq_int, hq_eq⟩ := mem_columnLattice.1 hx
      refine (mem_classLattice (g := m⁻¹)).2 ⟨q.col l, ?_, ?_⟩
      · show frameTorsionClass m⁻¹ (q.col l) = 0
        rw [frameTorsionClass, frameCoords, inv_inv]
        simpa using (h_vec_iff _).1 fun i ↦ by
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, finAdeleMatrix] using hq_int i l
      · change (1 : RealVectors E 𝔰.κ) * toRealVectors (q.col l) = f l
        rw [one_mul]
        ext a v
        have h1 : e f v l a = star (Φ v (q a l)) := by
          simpa [conjColumnsAtInfinity] using congrFun (congrFun (congrFun hq_eq.symm v) l) a
        rw [he_apply] at h1
        simpa [toRealVectors] using (star_injective h1).symm
  have h_uniq (x : InfinitePlace E → ι → 𝔰.κ → ℂ) :
      ∃! g : S.columnLattice ι c, g +ᵥ x ∈ D := by
    choose g hg_mem hg_uniq using fun l : ι ↦ hF₀_fund (e.symm x l)
    let f : ι → RealVectors E 𝔰.κ := fun l ↦ (g l).val
    have hf_mem : e f ∈ S.columnLattice ι c := (h_col_mem f).1 fun l ↦ (g l).property
    refine ⟨⟨e f, hf_mem⟩, ?_, ?_⟩
    · show e.symm (e f + x) ∈ P
      intro l _
      have h_add : e.symm (e f + x) l = f l + e.symm x l := by
        have h1 : e (f + e.symm x) = e f + x := by rw [he_add, e.apply_symm_apply]
        simp [← h1]
      rw [h_add]
      exact hg_mem l
    · rintro ⟨y, hy_mem⟩ hyD
      have hf'_mem : ∀ l : ι, e.symm y l ∈
          classLattice m⁻¹ ⊥
            (ContinuousLinearEquiv.smulLeft (isUnit_one (M := RealVectors E 𝔰.κ)).unit) :=
        (h_col_mem (e.symm y)).2 (by simpa using hy_mem)
      apply Subtype.ext
      change y = e f
      rw [← e.apply_symm_apply y]
      congr 1
      ext l a v
      have h_mem_l : e.symm y l + e.symm x l ∈ F₀ := by
        have h1 : e (e.symm y + e.symm x) = y + x := by rw [he_add, e.apply_symm_apply, e.apply_symm_apply]
        have h2 : e.symm (y + x) l ∈ F₀ := hyD l (Set.mem_univ l)
        simpa [← h1] using h2
      have h_eq_l : (⟨e.symm y l, hf'_mem l⟩ : classLattice m⁻¹ ⊥ _) = g l :=
        hg_uniq l ⟨e.symm y l, hf'_mem l⟩ h_mem_l
      exact congrFun (congrFun (congrArg Subtype.val h_eq_l) a) v
  refine ⟨D, hD_meas,
    ⟨hD_meas.nullMeasurableSet, Filter.Eventually.of_forall fun x ↦ (h_uniq x).exists,
      fun g₁ g₂ hne ↦ Disjoint.aedisjoint <| Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_⟩,
    hD_vol, hD_fin⟩
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, h_eq⟩ := hx₂
  dsimp only at h_eq
  have h1 : (-g₁) +ᵥ (g₁ +ᵥ y₁) ∈ D := by simpa [vadd_vadd] using hy₁
  have h2 : (-g₂) +ᵥ (g₁ +ᵥ y₁) ∈ D := by rw [← h_eq]; simpa [vadd_vadd] using hy₂
  exact hne (neg_inj.1 ((h_uniq (g₁ +ᵥ y₁)).unique h1 h2))

end New.Filling
