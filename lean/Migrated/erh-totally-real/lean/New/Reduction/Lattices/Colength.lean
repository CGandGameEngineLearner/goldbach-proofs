import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Colength of modules, and endomorphisms surjective up to a bounded colength

A substitute for the colength of one module in another, and the bookkeeping of such colengths under
images, preimages, sums of submodules and products of endomorphisms.

* `New.ColengthDvd`: every finite family in `M` is carried into `N` by a square matrix whose
  determinant divides `z`; read it as "the colength of `N` in `M` divides `z`" or, over a valuation
  ring, "`N` has colength at most `v(z)` in `M`". `N ≤ M` is not required.
* `New.ColengthDvd.comap`, `New.ColengthDvd.map`, `New.ColengthDvd.trans`, `New.ColengthDvd.comp`:
  it passes along linear maps, and the bounds multiply along chains and compositions.
* `New.ColengthDvd.inf`, `New.ColengthDvd.biInf`: finite sector-intersection colength (PR `#1401`
  `global-volume-consumer-audit.md` §2 — integral linear combinations preserve each sector kernel,
  so bounds multiply under finite intersections without requiring an integral isomorphism).
* `New.IsOntoUpToColength`, `New.IsOntoUpToColength.prod`: endomorphisms that keep `M` and are onto
  modulo `p ^ n` up to a colength dividing `p ^ l` with `l ≤ c`; the bounds `c` add under products.
* `New.ColengthDvd.of_det_dvd`: over a valuation domain the image of a square matrix `A` has
  colength dividing every multiple of `det A`, by the Smith normal form.
* `New.ColengthDvd.relLength_le`, `New.IsOntoUpToColength.exists_relLength_le`: over a discrete
  valuation ring `New.ColengthDvd` bounds a length.
-/

namespace New

open Matrix Submodule Finset Pointwise Module

section AddCommMonoid

variable {O U V ι : Type*} [CommRing O] [AddCommMonoid U] [Module O U] [AddCommMonoid V]
  [Module O V] {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

variable (M N z) in
/-- `New.ColengthDvd M N z`, for submodules `M`, `N` of `V` and `z : O`, is read as "the colength of
`N` in `M` divides `z`" (over a valuation ring: it is at most `v(z)`). It needs no bases and no
inclusion `N ≤ M`: for every finite family `Φ k` (`k : Fin n`) of vectors of `M` there is a square
matrix `m` indexed by `Fin n` with `det m ∣ z` such that all `∑ k, m i k • Φ k` lie in `N`. -/
def ColengthDvd : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → V), (∀ k : Fin n, Φ k ∈ M) → ∃ m : Matrix (Fin n) (Fin n) O,
    det m ∣ z ∧ ∀ i : Fin n, ∑ k : Fin n, m i k • Φ k ∈ N

@[simp]
lemma ColengthDvd.of_le (hMN : M ≤ N) : ColengthDvd M N z := fun _ _ hΦ ↦
  ⟨1, by simp, fun i ↦ by simpa [Matrix.one_apply] using hMN (hΦ i)⟩

lemma ColengthDvd.of_dvd (hMN : ColengthDvd M N z) (hz : z ∣ z') : ColengthDvd M N z' :=
  fun n Φ hΦ ↦ (hMN n Φ hΦ).imp fun _ ⟨h_det, h_mem⟩ ↦ ⟨h_det.trans hz, h_mem⟩

/-- Colength bounds multiply along chains. Let `M`, `N`, `P` be submodules of `V`, with no inclusion
assumed. If every finite family in `M` is carried into `N` by a square matrix whose determinant
divides `z` (this is `ColengthDvd M N z`), and likewise from `N` into `P` with `a`, then every
finite family in `M` is carried into `P` by a square matrix whose determinant divides `z * a`. -/
lemma ColengthDvd.trans (hMN : ColengthDvd M N z) (hNP : ColengthDvd N P a) :
    ColengthDvd M P (z * a) := by
  intro n Φ hΦ
  -- combine `Φ` by `m` into `N`, then combine the results by `m'` into `P`
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ hΦ
  obtain ⟨m', hm'_det, hm'_mem⟩ := hNP n (fun i : Fin n ↦ ∑ k, m i k • Φ k) hm_mem
  have h_assoc (i : Fin n) : ∑ k, (m' * m) i k • Φ k = ∑ j, m' i j • ∑ k, m j k • Φ k := by
    simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm
  refine ⟨m' * m, ?_, fun i ↦ by simpa only [h_assoc] using hm'_mem i⟩
  simpa [mul_comm z] using mul_dvd_mul hm'_det hm_det

/-- Colength bounds pull back along a linear map `f : U → V`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `f (M') ⊆ M` and every `x ∈ M'` with `f x ∈ N` lies in
`N'`, then the same holds for `M'`, `N'` and `z`. -/
lemma ColengthDvd.comap (hMN : ColengthDvd M N z) (f : U →ₗ[O] V) (hM : M' ≤ M.comap f)
    (hN : ∀ x ∈ M', f x ∈ N → x ∈ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n (f ∘ Φ) fun k ↦ hM (hΦ k)
  exact ⟨m, hm_det, fun i ↦ hN _ (sum_smul_mem M' _ fun k _ ↦ hΦ k) (by simpa using hm_mem i)⟩

/-- Colength bounds push forward along a linear map `f : V → U`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `M' ⊆ f (M) + N'` and `f (N) ⊆ N'`, then the same holds
for `M'`, `N'` and `z`. -/
lemma ColengthDvd.map (hMN : ColengthDvd M N z) (f : V →ₗ[O] U) (hM' : M' ≤ M.map f ⊔ N')
    (hN : N.map f ≤ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  -- Write `Φ k = f (x k) + y k` with `x k ∈ M` and `y k ∈ N'`.
  have h_split (k : Fin n) : ∃ x ∈ M, ∃ y ∈ N', f x + y = Φ k := by
    simpa using mem_sup.1 (hM' (hΦ k))
  choose x hx y hy hxy using h_split
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n x hx
  refine ⟨m, hm_det, fun i ↦ ?_⟩
  -- The combination of the Φ k is f (∑ k, m i k • x k) plus a combination of the y k.
  simpa [← hxy, sum_add_distrib] using
    add_mem (hN (mem_map_of_mem (hm_mem i))) (sum_smul_mem N' (m i) fun k _ ↦ hy k)

/-- Let `M`, `N` be submodules of `V` and let the endomorphism `f` keep `M`. If every finite family
in `M` is carried into `f (M) + a • M` by a square matrix whose determinant divides `z`, and into
`N + a • M` by one whose determinant divides `z'` (these are instances of `ColengthDvd`), then it is
carried into `f (N) + a • M` by one whose determinant divides `z * z'`. -/
lemma ColengthDvd.comp {f : V →ₗ[O] V} (hf_keep : M.map f ≤ M)
    (hf_onto : ColengthDvd M (M.map f ⊔ a • M) z) (hMN : ColengthDvd M (N ⊔ a • M) z') :
    ColengthDvd M (N.map f ⊔ a • M) (z * z') := by
  -- Push `hMN` forward by `f` and chain it after `hf_onto`; `f (a • M) ≤ a • M` because `f` keeps
  -- `M`.
  refine hf_onto.trans (hMN.map f (by order) ?_)
  grw [Submodule.map_sup, map_pointwise_smul, hf_keep]

/-- **Intersection of two submodules (PR `#1401` `global-volume-consumer-audit.md` §2).**
If `M ⊓ N₁` has colength dividing `z₁` in `M` and `M ⊓ N₂` has colength dividing `z₂` in `M`, then
`M ⊓ (N₁ ⊓ N₂)` has colength dividing `z₁ * z₂` in `M`: integral linear combinations preserve `N₁`,
so no integral isomorphism or splitting of sector coordinates is needed. -/
lemma ColengthDvd.inf {N₁ N₂ : Submodule O V} {z₁ z₂ : O}
    (h₁ : ColengthDvd M (M ⊓ N₁) z₁) (h₂ : ColengthDvd M (M ⊓ N₂) z₂) :
    ColengthDvd M (M ⊓ (N₁ ⊓ N₂)) (z₁ * z₂) := by
  intro n Φ hΦ
  obtain ⟨m₁, hm₁_det, hm₁_mem⟩ := h₁ n Φ hΦ
  let Ψ : Fin n → V := fun i ↦ ∑ k : Fin n, m₁ i k • Φ k
  obtain ⟨m₂, hm₂_det, hm₂_mem⟩ := h₂ n Ψ fun i ↦ (hm₁_mem i).1
  have h_assoc (i : Fin n) : ∑ k : Fin n, (m₂ * m₁) i k • Φ k = ∑ j : Fin n, m₂ i j • Ψ j := by
    simpa [Ψ, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm
  refine ⟨m₂ * m₁, ?_, fun i ↦ ?_⟩
  · simpa [mul_comm z₁] using mul_dvd_mul hm₂_det hm₁_det
  · rw [h_assoc i]
    exact ⟨(hm₂_mem i).1, sum_smul_mem N₁ _ fun j _ ↦ (hm₁_mem j).2, (hm₂_mem i).2⟩

/-- **Finite sector-intersection colength (PR `#1401` `global-volume-consumer-audit.md` §2).**
If each sector submodule `M ⊓ N r` (`r ∈ s`) has colength dividing `z r` in `M`, then their
simultaneous intersection `M ⊓ ⨅ r ∈ s, N r` has colength dividing `∏ r ∈ s, z r` in `M`. -/
lemma ColengthDvd.biInf [DecidableEq ι] (s : Finset ι) {N : ι → Submodule O V} {z : ι → O}
    (h : ∀ r ∈ s, ColengthDvd M (M ⊓ N r) (z r)) :
    ColengthDvd M (M ⊓ ⨅ r ∈ s, N r) (∏ r ∈ s, z r) := by
  induction s using Finset.induction with
  | empty => exact .of_le (by simp)
  | insert r s hr ih =>
    rw [Finset.iInf_insert, Finset.prod_insert hr]
    exact (h r (mem_insert_self r s)).inf
      (ih fun r' hr' ↦ h r' (mem_insert_of_mem hr'))

/-! ### Endomorphisms that are onto up to a bounded colength -/

/-- The endomorphism `y` of `V` keeps `M` and is onto on `M` modulo `p ^ n` up to a colength
dividing `p ^ l`, for some natural number `l ≤ c`: every finite family in `M` is carried into
`y (M) + p ^ n • M` by a square matrix whose determinant divides `p ^ l` (see `ColengthDvd`). -/
def IsOntoUpToColength (p : O) (M : Submodule O V) (n : ℕ) (y : End O V) (c : ℝ) : Prop :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ ColengthDvd M (M.map y ⊔ p ^ n • M) (p ^ l)

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil => simp [IsOntoUpToColength, End.one_eq_id]
  | cons a L ih =>
    -- The product `T a ∘ ∏ L` keeps `M`, and the bounds multiply by `ColengthDvd.comp`.
    obtain ⟨ha_map, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_map, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [IsOntoUpToColength, List.map_cons, List.prod_cons, End.mul_eq_comp, map_comp]
    refine ⟨by grw [hL_map, ha_map], i + j, by simpa using add_le_add hi hj, ?_⟩
    simpa [pow_add] using ColengthDvd.comp ha_map ha hL

end AddCommMonoid

/-! ### The image of a square matrix over a valuation domain -/

section AddCommGroup

variable {O V ι : Type*} [CommRing O] [AddCommGroup V] [Module O V]
  {M N : Submodule O V} {z : O}

/-- Let `O` be a valuation domain, `M` a submodule of `V`, `f` a linear form on `V` and `a : O`. The
vectors of `M` on which `f` is divisible by `a` have colength dividing `a` in `M`, in the sense of
`ColengthDvd`: every finite family in `M` is carried into them by a square matrix whose determinant
divides `a`. -/
lemma colengthDvd_inf_comap_span [IsDomain O] [ValuationRing O] (M : Submodule O V) (f : V →ₗ[O] O)
    (a : O) : ColengthDvd M (M ⊓ Submodule.comap f (Ideal.span {a})) a := by
  intro n Φ hΦ
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp, finZeroElim⟩
  -- Take a member `Φ p` whose value divides the others, subtract multiples of it to clear them,
  -- and multiply it by `a`.
  classical
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun k ↦ Ideal.span {f (Φ k)}) ⟨⟨0, hn⟩, mem_univ _⟩
  replace hp (k : Fin n) : f (Φ p) ∣ f (Φ k) :=
    Ideal.span_singleton_le_span_singleton.1 (hp k (mem_univ k))
  choose c hc using hp
  let m : Matrix (Fin n) (Fin n) O := updateCol 1 p fun i ↦ if i = p then a else -c i
  have h_det : m.det = a := by simp [m, ← cramer_apply, cramer_one]
  have h_comb (i : Fin n) : ∑ k, m i k • Φ k = if i = p then a • Φ p else Φ i - c i • Φ p := by
    obtain rfl | hip := eq_or_ne i p
    · rw [Fintype.sum_eq_single i] <;> simp +contextual [m, eq_comm]
    · rw [Fintype.sum_eq_add i p hip] <;>
        simp +contextual [m, hip, Ne.symm hip, sub_eq_add_neg, eq_comm]
  refine ⟨m, h_det.dvd, fun i ↦ ⟨sum_smul_mem M _ fun k _ ↦ hΦ k, ?_⟩⟩
  rw [h_comb]
  split_ifs <;> simp [Ideal.mem_span_singleton, hc i, mul_comm]

/-- Let `O` be a valuation domain and `A` a square matrix over `O` indexed by `ι` whose determinant
divides `z`. If the submodule `L` of `ι → O` contains the image of `A`, then `L` has colength
dividing `z` in the sense of `ColengthDvd`: every finite family in `ι → O` is carried into `L` by a
square matrix, of the size of the family, whose determinant divides `z`.

A consequence of the elementary divisor theorem (Smith normal form) over a valuation domain. -/
lemma ColengthDvd.of_det_dvd [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι O} {L : Submodule O (ι → O)} (h_dvd : A.det ∣ z)
    (h_le : LinearMap.range A.mulVecLin ≤ L) : ColengthDvd (⊤ : Submodule O (ι → O)) L z := by
  -- Write `A = g · diag(d) · g'` with `g`, `g'` invertible. Let `S s` consist of the vectors `x`
  -- such that the `j`-th coordinate of `g⁻¹ x` is divisible by `d j` for all `j ∈ s`.
  obtain ⟨g, -, g', -, d, rfl⟩ := isValuationPair_top.smith_normal_form A
  let f (j : ι) : (ι → O) →ₗ[O] O := .proj j ∘ₗ g⁻¹.val.mulVecLin
  let S (s : Finset ι) : Submodule O (ι → O) := ⨅ j ∈ s, Submodule.comap (f j) (Ideal.span {d j})
  -- Each further coordinate costs `d j` (via `ColengthDvd.biInf`).
  have h_chain (s : Finset ι) : ColengthDvd ⊤ (S s) (∏ j ∈ s, d j) := by
    simpa only [S, top_inf_eq] using ColengthDvd.biInf (M := (⊤ : Submodule O (ι → O))) s
      fun j _ ↦ colengthDvd_inf_comap_span ⊤ (f j) (d j)
  -- The last module lies in the image of `A`.
  have h_image : S univ ≤ LinearMap.range (g.val * diagonal d * g'.val).mulVecLin := by
    intro x hx
    simp only [S, mem_iInf, mem_univ, forall_const] at hx
    choose w hw using fun j ↦ Ideal.mem_span_singleton.1 (hx j)
    have h_diag : diagonal d *ᵥ w = g⁻¹.val *ᵥ x :=
      funext fun j ↦ by simpa [f, mulVec_diagonal] using (hw j).symm
    exact ⟨g'⁻¹.val *ᵥ w, by simp [mul_assoc, h_diag]⟩
  have h_prod : ∏ j, d j ∣ z := .trans (by simp) h_dvd
  simpa using ((h_chain univ).of_dvd h_prod).trans (of_le (z := 1) (h_image.trans h_le))

/-- Over a valuation domain `O`, the submodule `a • O ^ ι` of `O ^ ι` has colength dividing
`a ^ #ι` in the sense of `ColengthDvd`: every finite family in `O ^ ι` is carried into `a • O ^ ι`
by a square matrix whose determinant divides `a ^ #ι`. -/
lemma colengthDvd_top_smul_top [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι] (a : O) :
    ColengthDvd (⊤ : Submodule O (ι → O)) (a • ⊤) (a ^ Fintype.card ι) := by
  refine .of_det_dvd (A := a • (1 : Matrix ι ι O)) (by simp) ?_
  rintro _ ⟨v, rfl⟩
  simpa [smul_mulVec] using smul_mem_pointwise_smul v a ⊤ mem_top

/-- Over a valuation domain `O`, let `N` be a submodule of `V` and `s` a finite set of vectors. The
colength of `N + z • V` in `N + span s` divides `z ^ #s`, in the sense of `ColengthDvd`: every
finite family in `N + span s` is carried into `N + z • V` by a square matrix whose determinant
divides `z ^ #s`. -/
lemma colengthDvd_sup_span {O V : Type*} [CommRing O] [AddCommMonoid V] [Module O V]
    [IsDomain O] [ValuationRing O] (N : Submodule O V) (s : Finset V)
    (z : O) : ColengthDvd (N ⊔ span O (s : Set V)) (N ⊔ z • ⊤) (z ^ #s) := by
  -- Push the bound for `z • O ^ s` in `O ^ s` forward along the map to linear combinations of `s`.
  classical
  let comb : (s → O) →ₗ[O] V := Fintype.linearCombination O fun v : s ↦ (v : V)
  have h_range : Submodule.map comb ⊤ = span O s := by simp [comb, Fintype.range_linearCombination]
  have h_free : ColengthDvd (⊤ : Submodule O (s → O)) (z • ⊤) (z ^ #s) := by
    simpa using colengthDvd_top_smul_top (ι := s) z
  refine h_free.map comb (by order) ?_
  grw [map_pointwise_smul, le_top (a := Submodule.map comb ⊤), ← le_sup_right]

/-- **Same-column finite-index clearing (R13 `auxiliary-upper-assembly.md` §4 eq. (15)).**
Over a valuation domain `O` with fraction field `K`, for any submodule `M` of a finite-dimensional
`K`-vector space `V` and any scalar `a : O`, the scaled submodule `a • M` has colength dividing
`a ^ finrank K V` in `M`: integral unimodular row elimination reduces any `n` vectors in `M` to at
most `finrank K V` nonzero rows, so multiplying those rows by `a` clears all `n` vectors into
`a • M` with determinant dividing `a ^ finrank K V`. -/
lemma ColengthDvd.smul_of_finrank {K : Type*} [Field K] [IsDomain O] [ValuationRing O]
    [Algebra O K] [IsFractionRing O K] [Module K V] [IsScalarTower O K V]
    [FiniteDimensional K V] (M : Submodule O V) (a : O) :
    ColengthDvd M (a • M) (a ^ Module.finrank K V) := by
  intro n
  induction n with
  | zero =>
    intro Φ _
    exact ⟨1, by simp, fun i ↦ Fin.elim0 i⟩
  | succ n' ih =>
    classical
    intro Φ hΦ
    by_cases hle : n' + 1 ≤ Module.finrank K V
    · refine ⟨a • 1, ?_, fun i ↦ ?_⟩
      · rw [det_smul, det_one, mul_one, Fintype.card_fin]
        exact pow_dvd_pow a hle
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact smul_mem_pointwise_smul (Φ i) a M (hΦ i)
    · push Not at hle
      -- `Φ` has more vectors than `finrank K V`, so it is `K`-linearly dependent.
      have h_dep : ¬LinearIndependent K Φ := fun h_ind ↦
        hle.not_ge (by simpa [Fintype.card_fin] using h_ind.fintype_card_le_finrank)
      rw [Fintype.not_linearIndependent_iff] at h_dep
      obtain ⟨c, hsum_c, i_nz, hi_nz⟩ := h_dep
      -- Clear denominators in `K = Frac(O)` to get a nontrivial `O`-linear relation.
      have h_frac (k : Fin (n' + 1)) : ∃ (num den : O), den ≠ 0 ∧
          algebraMap O K den * c k = algebraMap O K num := by
        obtain ⟨⟨num, den, hden⟩, h_eq⟩ := IsLocalization.surj (nonZeroDivisors O) (c k)
        exact ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.1 hden, mul_comm (c k) _ ▸ h_eq⟩
      choose num den hden h_rel using h_frac
      let D : O := ∏ j : Fin (n' + 1), den j
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hden j
      let r : Fin (n' + 1) → O := fun k ↦ (∏ j ∈ univ.erase k, den j) * num k
      have hr_eq (k : Fin (n' + 1)) : algebraMap O K (r k) = algebraMap O K D * c k := by
        have hD_split : D = (∏ j ∈ univ.erase k, den j) * den k :=
          (Finset.mul_prod_erase univ den (mem_univ k)).symm.trans (mul_comm _ _)
        rw [hD_split, map_mul, map_mul, mul_assoc, h_rel k]
      have hr_nz : r i_nz ≠ 0 := by
        intro h0
        have h1 : algebraMap O K D * c i_nz = 0 := by rw [← hr_eq i_nz, h0, map_zero]
        have hD_K : algebraMap O K D ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hD_ne
        exact hi_nz ((mul_eq_zero.1 h1).resolve_left hD_K)
      have hr_sum : ∑ k, r k • Φ k = 0 := by
        have h_alg : ∑ k, algebraMap O K (r k) • Φ k = 0 := by
          simp_rw [hr_eq, mul_smul, ← Finset.smul_sum, hsum_c, smul_zero]
        simpa only [algebraMap_smul] using h_alg
      -- In a valuation ring, pick `i₀` with minimal valuation (`∀ k, r i₀ ∣ r k`).
      have h_min : ∃ i₀ : Fin (n' + 1), r i₀ ≠ 0 ∧ ∀ k, r i₀ ∣ r k := by
        let S : Finset (Fin (n' + 1)) := univ.filter fun k ↦ r k ≠ 0
        have hS : S.Nonempty := ⟨i_nz, mem_filter.2 ⟨mem_univ _, hr_nz⟩⟩
        have h_ex : ∀ T : Finset (Fin (n' + 1)), T.Nonempty →
            ∃ i₀ ∈ T, ∀ k ∈ T, r i₀ ∣ r k := by
          intro T
          refine Finset.induction_on T (by simp) fun a s ha ih _ ↦ ?_
          rcases s.eq_empty_or_nonempty with rfl | hs
          · exact ⟨a, mem_singleton_self a, fun k hk ↦ by rw [mem_singleton.1 hk]⟩
          · obtain ⟨j, hj, hj_dvd⟩ := ih hs
            rcases ValuationRing.dvd_total (r a) (r j) with h_aj | h_ja
            · exact ⟨a, mem_insert_self a s, fun k hk ↦ by
                rcases mem_insert.1 hk with rfl | hks
                · exact dvd_rfl
                · exact h_aj.trans (hj_dvd k hks)⟩
            · exact ⟨j, mem_insert_of_mem hj, fun k hk ↦ by
                rcases mem_insert.1 hk with rfl | hks
                · exact h_ja
                · exact hj_dvd k hks⟩
        obtain ⟨i₀, hi₀S, hi₀_dvd⟩ := h_ex S hS
        refine ⟨i₀, (mem_filter.1 hi₀S).2, fun k ↦ ?_⟩
        by_cases hk : r k = 0
        · rw [hk]; exact dvd_zero _
        · exact hi₀_dvd k (mem_filter.2 ⟨mem_univ _, hk⟩)
      obtain ⟨i₀, hi₀_ne, hi₀_dvd⟩ := h_min
      choose q₀ hq₀ using hi₀_dvd
      let q : Fin (n' + 1) → O := fun k ↦ if k = i₀ then 1 else q₀ k
      have hq_mul (k : Fin (n' + 1)) : r k = r i₀ * q k := by
        by_cases hk : k = i₀
        · subst hk; simp [q]
        · simp [q, hk, hq₀ k]
      have hq_sum : ∑ k, q k • Φ k = 0 := by
        have h_mul : algebraMap O K (r i₀) • ∑ k, q k • Φ k = 0 := by
          rw [Finset.smul_sum]
          have h_term (k : Fin (n' + 1)) :
              algebraMap O K (r i₀) • (q k • Φ k) = r k • Φ k := by
            rw [algebraMap_smul, smul_smul, ← hq_mul k]
          simp_rw [h_term, hr_sum]
        have hri₀_K : algebraMap O K (r i₀) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hi₀_ne
        exact (smul_eq_zero.1 h_mul).resolve_left hri₀_K
      -- Apply IH to the `n'` remaining vectors `Φ ∘ i₀.succAbove`.
      obtain ⟨m', hm'_det, hm'_mem⟩ := ih (Φ ∘ i₀.succAbove) fun j ↦ hΦ (i₀.succAbove j)
      -- Embed `m'` in rows/cols away from `i₀`, with row `i₀` = `q` and col `i₀` = `e_{i₀}`.
      let m : Matrix (Fin (n' + 1)) (Fin (n' + 1)) O :=
        of fun i k ↦
          i₀.succAboveCases (q k) (fun j ↦ i₀.succAboveCases 0 (fun l ↦ m' j l) k) i
      have hm_col (i : Fin (n' + 1)) : m i i₀ = if i = i₀ then 1 else 0 := by
        refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
        · simp [m, q]
        · simp [m, i₀.succAbove_ne j]
      have hm_sub : m.submatrix i₀.succAbove i₀.succAbove = m' := by
        ext j l
        simp [m]
      have hm_det : m.det = m'.det := by
        rw [Matrix.det_succ_column m i₀, Finset.sum_eq_single i₀]
        · simp [hm_col, hm_sub, Even.neg_one_pow (show Even (i₀.val + i₀.val) from ⟨i₀.val, rfl⟩)]
        · intro i _ hi
          simp [hm_col, hi]
        · intro h; exact absurd (mem_univ i₀) h
      refine ⟨m, hm_det ▸ hm'_det, fun i ↦ ?_⟩
      refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
      · have h_row : ∑ k, m i₀ k • Φ k = 0 := by simpa [m] using hq_sum
        rw [h_row]
        exact Submodule.zero_mem _
      · have h_row : ∑ k, m (i₀.succAbove j) k • Φ k = ∑ l, m' j l • Φ (i₀.succAbove l) := by
          rw [i₀.sum_univ_succAbove]
          simp [m]
        rw [h_row]
        exact hm'_mem j

/-! ### Comparison with lengths -/

/-- Over a discrete valuation ring `O`, `ColengthDvd` bounds a length. Let `M`, `N` be submodules of
`V` with `M` finitely generated; `N` need not lie in `M`. If every finite family in `M` is carried
into `N` by a square matrix whose determinant divides `z`, then `relLength M N`, the length of
`M / (M ∩ N)`, is at most the length of `O / z`. -/
lemma ColengthDvd.relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    relLength M N ≤ length O (O ⧸ Ideal.span {z}) := by
  -- For generators `Φ` of `M` the hypothesis gives a matrix `m` with `det m ∣ z` and `m Φ` in `N`.
  -- Write `m = Q * diagonal a * P` in Smith normal form. The vectors `Ψ = P Φ` still generate `M`
  -- and `a j • Ψ j ∈ N`, so the quotient is an image of the product of the `O / a j`.
  -- `DVR O` bundles the two instances above; it is assumed by the imported lemmas on lengths.
  have : DVR O := {}
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  obtain ⟨Q, -, P, -, a, rfl⟩ := isValuationPair_top.smith_normal_form m
  let Ψ : Fin n → V := P.val • Φ
  have h_comb : diagonal a • Ψ = Q⁻¹.val • (Q.val * diagonal a * P.val) • Φ := by
    simp only [Ψ, smul_smul, mul_assoc, Units.inv_mul_cancel_left]
  have h_kill (j : Fin n) : a j • N.mkQ (Ψ j) = 0 := by
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero,
      show a j • Ψ j = (diagonal a • Ψ) j by simp [diagonal], h_comb]
    exact N.sum_mem fun i _ ↦ N.smul_mem (Q⁻¹.val j i) (hm_mem i)
  let π : (∀ j : Fin n, O ⧸ Ideal.span {a j}) →ₗ[O] V ⧸ N :=
    ∑ j, liftQSpanSingleton (a j) (.toSpanSingleton O _ (N.mkQ (Ψ j))) (h_kill j) ∘ₗ .proj j
  have h_onto : (span O (Set.range Φ)).map N.mkQ ≤ .map π ⊤ := by
    rw [map_le_iff_le_comap, span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j ↦ Submodule.Quotient.mk (P⁻¹.val i j), mem_top, ?_⟩
    have h_back : P⁻¹.val • Ψ = Φ := by simp [Ψ, smul_smul]
    -- The classes stay `Submodule.Quotient.mk`, the form on which `π` evaluates.
    simp [π, ← h_back, -Ideal.Quotient.mk_eq_mk]
  have h_dvd : ∏ j, a j ∣ z := .trans (by simp) hm_det
  calc relLength (span O (Set.range Φ)) N
    _ ≤ length O (⊤ : Submodule O (∀ j : Fin n, O ⧸ Ideal.span {a j})) :=
      (relLength_eq_length_map_mkQ _ _).trans_le (length_le_of_le_map π ⊤ h_onto)
    _ = IsDiscreteValuationRing.addVal O (∏ j, a j) := by simp [addVal_prod]
    _ ≤ IsDiscreteValuationRing.addVal O z := IsDiscreteValuationRing.addVal_le_iff_dvd.2 h_dvd
    _ = length O (O ⧸ Ideal.span {z}) := length_quot_span_eq_addVal.symm

/-- Over a valuation domain `O`, adjoining a single vector `x₀` killed modulo `N` by `a` raises
colength by at most `a`: `ColengthDvd (N ⊔ span O {x₀}) N a`. -/
lemma colengthDvd_sup_span_singleton [IsDomain O] [ValuationRing O] (N : Submodule O V)
    {x₀ : V} {a : O} (ha : a • x₀ ∈ N) :
    ColengthDvd (N ⊔ Submodule.span O {x₀}) N a := by
  intro n Φ hΦ
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp, finZeroElim⟩
  have h_split (k : Fin n) : ∃ y ∈ N, ∃ c : O, y + c • x₀ = Φ k := by
    obtain ⟨y, hy, w, hw, h_eq⟩ := mem_sup.1 (hΦ k)
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
    exact ⟨y, hy, c, h_eq⟩
  choose y hy c hc using h_split
  classical
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun k ↦ Ideal.span {c k}) ⟨⟨0, hn⟩, mem_univ _⟩
  replace hp (k : Fin n) : c p ∣ c k :=
    Ideal.span_singleton_le_span_singleton.1 (hp k (mem_univ k))
  choose q hq using hp
  let m : Matrix (Fin n) (Fin n) O := updateCol 1 p fun i ↦ if i = p then a else -q i
  have h_det : m.det = a := by simp [m, ← cramer_apply, cramer_one]
  have h_comb (i : Fin n) : ∑ k, m i k • Φ k = if i = p then a • Φ p else Φ i - q i • Φ p := by
    obtain rfl | hip := eq_or_ne i p
    · rw [Fintype.sum_eq_single i] <;> simp +contextual [m, eq_comm]
    · rw [Fintype.sum_eq_add i p hip] <;>
        simp +contextual [m, hip, Ne.symm hip, sub_eq_add_neg, eq_comm]
  refine ⟨m, h_det.dvd, fun i ↦ ?_⟩
  rw [h_comb]
  split_ifs with hip
  · rw [← hc p, smul_add, smul_comm a (c p) x₀]
    exact N.add_mem (N.smul_mem a (hy p)) (N.smul_mem (c p) ha)
  · have h_sub : Φ i - q i • Φ p = y i - q i • y p := by
      rw [← hc i, ← hc p, smul_add, smul_smul, mul_comm (q i) (c p), ← hq i]
      abel
    rw [h_sub]
    exact N.sub_mem (hy i) (N.smul_mem (q i) (hy p))

/-- **Base-change preservation of `ColengthDvd` along any ring homomorphism into a valuation domain
(PR `#1401` `global-volume-consumer-audit.md` §2: why later coefficient extensions cause no loss).**
If `M` is finitely generated over `O` and `ColengthDvd M N z` holds over `O`, then for any
valuation domain `O'` with `[Algebra O O'] [Module O' V] [IsScalarTower O O' V]`,
`ColengthDvd (span O' M) (span O' N) (algebraMap O O' z)` holds over `O'`. -/
lemma ColengthDvd.span_extend {O' : Type*} [CommRing O'] [IsDomain O'] [ValuationRing O']
    [Algebra O O'] [Module O' V] [IsScalarTower O O' V]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    ColengthDvd (Submodule.span O' (M : Set V)) (Submodule.span O' (N : Set V))
      (algebraMap O O' z) := by
  obtain ⟨m, Ψ, hΨ⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨A, hA_det, hA_mem⟩ := hMN m Ψ fun j ↦ hΨ ▸ subset_span ⟨j, rfl⟩
  let A' : Matrix (Fin m) (Fin m) O' := (A.map (algebraMap O O'))ᵀ
  have hA'_dvd : A'.det ∣ algebraMap O O' z := by
    rw [det_transpose]
    change ((algebraMap O O').mapMatrix A).det ∣ algebraMap O O' z
    rw [← RingHom.map_det]
    exact map_dvd (algebraMap O O') hA_det
  let comb : (Fin m → O') →ₗ[O'] V := Fintype.linearCombination O' Ψ
  have h_span_eq : Submodule.span O' (M : Set V) = Submodule.map comb ⊤ := by
    rw [show Submodule.map comb ⊤ = Submodule.span O' (Set.range Ψ) by
      simp [comb, Fintype.range_linearCombination]]
    refine le_antisymm (span_le.2 ?_) (span_mono fun x hx ↦ hΨ ▸ subset_span hx)
    change M ≤ (Submodule.span O' (Set.range Ψ)).restrictScalars O
    rw [← hΨ, span_le]
    exact subset_span
  have h_range_le : (LinearMap.range A'.mulVecLin).map comb ≤ Submodule.span O' (N : Set V) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    have h_eq : comb (A'.mulVecLin v) = ∑ i : Fin m, v i • ∑ j : Fin m, A i j • Ψ j := by
      simp only [comb, Fintype.linearCombination_apply, mulVecLin_apply, mulVec, dotProduct, A',
        transpose_apply, Matrix.map_apply, Finset.sum_smul, Finset.smul_sum, mul_smul,
        algebraMap_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm]
    rw [h_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (subset_span (hA_mem i))
  exact (ColengthDvd.of_det_dvd (L := LinearMap.range A'.mulVecLin) hA'_dvd le_rfl).map comb
    (le_sup_of_le_left h_span_eq.le) h_range_le

/-- Exact converse of `ColengthDvd.relLength_le` over any discrete valuation ring `O` with
uniformiser `π` (PR `#1401` `global-volume-consumer-audit.md` §2): if `relLength M N ≤ ℓ`, then
`ColengthDvd M N (π ^ ℓ)` (requiring neither freeness nor finite generation of `M`). -/
lemma ColengthDvd.of_relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {ℓ : ℕ} (h_len : relLength M N ≤ ℓ) :
    ColengthDvd M N (π ^ ℓ) := by
  induction ℓ generalizing M with
  | zero =>
    have h_zero : relLength M N = 0 := le_antisymm (by simpa using h_len) bot_le
    exact .of_le (relLength_eq_zero.1 h_zero)
  | succ ℓ ih =>
    by_cases hMN : M ≤ N
    · exact .of_le hMN
    have h_ne_top : relLength M N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_len
    have h_nt : Nontrivial (M ⧸ N.submoduleOf M) := by
      rw [Submodule.Quotient.nontrivial_iff]
      intro h_top
      exact hMN fun x hx ↦ by
        have : (⟨x, hx⟩ : M) ∈ N.submoduleOf M := h_top ▸ mem_top
        exact this
    cases length_ne_top_iff.1 h_ne_top with
    | of_subsingleton => exact absurd ‹Subsingleton _› (not_subsingleton_iff_nontrivial.2 h_nt)
    | @of_simple_quotient _ _ _ K h_simple _ =>
      obtain ⟨I, hI_max, ⟨eQ⟩⟩ := isSimpleModule_iff_quot_maximal.1 h_simple
      have hI_eq : I = Ideal.span {π} := by
        rw [IsLocalRing.eq_maximalIdeal hI_max,
          (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ]
      obtain ⟨q₀, hq₀⟩ := Submodule.Quotient.mk_surjective K (eQ.symm (Ideal.Quotient.mk I 1))
      obtain ⟨⟨x₀, hx₀_M⟩, hx₀_eq⟩ := Submodule.Quotient.mk_surjective (N.submoduleOf M) q₀
      let P : Submodule O V := (Submodule.comap (N.submoduleOf M).mkQ K).map M.subtype
      have hP_mem (x : V) :
          x ∈ P ↔ ∃ hx : x ∈ M, Submodule.Quotient.mk (p := N.submoduleOf M) ⟨x, hx⟩ ∈ K := by
        simp [P]
      have hP_le_M : P ≤ M := fun x hx ↦ ((hP_mem x).1 hx).1
      have hM_le : M ≤ P ⊔ Submodule.span O {x₀} := by
        intro y hyM
        obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (eQ (Submodule.Quotient.mk (p := K)
          (Submodule.Quotient.mk (p := N.submoduleOf M) ⟨y, hyM⟩)))
        have h_diff_K : Submodule.Quotient.mk (p := N.submoduleOf M) ⟨y - c • x₀,
            M.sub_mem hyM (M.smul_mem c hx₀_M)⟩ ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K]
          apply eQ.injective
          have h_mk : Submodule.Quotient.mk (p := N.submoduleOf M)
              ⟨y - c • x₀, M.sub_mem hyM (M.smul_mem c hx₀_M)⟩ =
              Submodule.Quotient.mk (p := N.submoduleOf M) ⟨y, hyM⟩ - c • q₀ := by
            rw [← hx₀_eq, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]; rfl
          rw [h_mk, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hq₀, map_sub, map_smul,
            LinearEquiv.apply_symm_apply, ← hc, map_zero, Algebra.smul_def]
          simp
        have h_sub_P : y - c • x₀ ∈ P := (hP_mem _).2 ⟨M.sub_mem hyM (M.smul_mem c hx₀_M), h_diff_K⟩
        have h_eq : (y - c • x₀) + c • x₀ = y := sub_add_cancel y _
        rw [← h_eq]
        exact Submodule.add_mem_sup h_sub_P
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x₀))
      have hπ_x₀ : π • x₀ ∈ P := by
        refine (hP_mem _).2 ⟨M.smul_mem π hx₀_M, ?_⟩
        rw [← Submodule.Quotient.mk_eq_zero K]
        apply eQ.injective
        have h_mk : Submodule.Quotient.mk (p := N.submoduleOf M) ⟨π • x₀, M.smul_mem π hx₀_M⟩ =
            π • q₀ := by
          rw [← hx₀_eq, ← Submodule.Quotient.mk_smul]; rfl
        rw [h_mk, Submodule.Quotient.mk_smul, hq₀, map_smul, LinearEquiv.apply_symm_apply, map_zero,
          Algebra.smul_def]
        simp [Ideal.Quotient.eq_zero_iff_mem, hI_eq]
      have hM_to_P : ColengthDvd M P π :=
        (ColengthDvd.of_le (z := (1 : O)) hM_le).trans (colengthDvd_sup_span_singleton P hπ_x₀) |>
          fun h ↦ by simpa using h
      have h_relP : relLength P N = length O K := by
        let φ : P →ₗ[O] K :=
          { toFun x := ⟨Submodule.Quotient.mk (p := N.submoduleOf M) ⟨x.1, hP_le_M x.2⟩,
              ((hP_mem x.1).1 x.2).2⟩
            map_add' _ _ := Subtype.ext (by rfl)
            map_smul' _ _ := Subtype.ext (by rfl) }
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨q, hqK⟩
          obtain ⟨⟨y, hyM⟩, rfl⟩ := Submodule.Quotient.mk_surjective (N.submoduleOf M) q
          exact ⟨⟨y, (hP_mem y).2 ⟨hyM, hqK⟩⟩, Subtype.ext rfl⟩
        have hφ_ker : LinearMap.ker φ = N.submoduleOf P := by
          ext ⟨y, hyP⟩
          rw [LinearMap.mem_ker, Subtype.ext_iff]
          exact Submodule.Quotient.mk_eq_zero (N.submoduleOf M)
        have h_iso : (P ⧸ N.submoduleOf P) ≃ₗ[O] K :=
          (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
        exact h_iso.length_eq
      have h_len_M : relLength M N = length O K + 1 := by
        rw [relLength, length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype
          K.mkQ_surjective (LinearMap.exact_subtype_mkQ K),
          length_eq_one O ((M ⧸ N.submoduleOf M) ⧸ K)]
      have h_len_P : relLength P N ≤ ℓ := by
        rw [h_relP]
        have h_le' : length O K + 1 ≤ (ℓ : ℕ∞) + 1 := by rw [← h_len_M]; simpa using h_len
        exact (ENat.add_le_add_iff_right (by simp)).1 h_le'
      have hP_to_N : ColengthDvd P N (π ^ ℓ) := ih h_len_P
      simpa [pow_succ'] using hM_to_P.trans hP_to_N

/-- Let `M` be a finitely generated submodule of `V` over a discrete valuation ring `O`, and let
`IsOntoUpToColength p M n y c` hold: the endomorphism `y` keeps `M` and, for some natural number
`l ≤ c`, every finite family in `M` is carried into `y (M) + p ^ n • M` by a square matrix whose
determinant divides `p ^ l`. Then, for some natural number `l ≤ c`, the length
`relLength M (y (M) + p ^ n • M)` of `M / (y (M) + p ^ n • M)` is at most `l` times the length of
`O / p`. -/
lemma IsOntoUpToColength.exists_relLength_le [IsDomain O] [IsDiscreteValuationRing O] {p : O}
    {n : ℕ} {y : End O V} {c : ℝ} (h_onto : IsOntoUpToColength p M n y c) (hM : M.FG) :
    ∃ l : ℕ, l ≤ c ∧ relLength M (M.map y ⊔ p ^ n • M) ≤ l * length O (O ⧸ Ideal.span {p}) := by
  have : DVR O := {}
  obtain ⟨-, l, hl, h_colength⟩ := h_onto
  exact ⟨l, hl, (h_colength.relLength_le hM).trans_eq (by simp [length_quot_span_eq_addVal])⟩

end AddCommGroup

end New
