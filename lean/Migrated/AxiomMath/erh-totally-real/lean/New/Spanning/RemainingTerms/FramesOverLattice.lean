import New.Spanning.RemainingTerms.FrameParts

/-!
# Counting frames over a lattice of small discriminant

Modulo moves, few frames of near terms have a lattice `L_γ^M` that contains a given lattice `L` of
small discriminant (`New.Filling.IsFrameSet.encard_le`, and for the terms of one label
`New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`). After the cell rank and the matrix
of products are fixed, the frames are sorted in three rounds: by the lift of `L`, by the part in
`X₀`, and by the part in the isotropic space.

Notions from other files:

* `New.frameImage γ`: the frame `γ f` of `γ`, the image of the standard frame
  `f = (e₁, …, e_ϱ, z)` of `n = ϱ + 1` vectors; `S.frameProducts γ` is the matrix of products of
  `f` with `γ f`.
* `S.classUnipotent₀ c`: the group of moves for the class `c`.
* `S.HasCellRank j γ`: the element `γ` has cell rank `j ≤ ϱ + 1`: from the index `j` on, the flags
  of `f` and `γ f` share vectors whose two leading coefficients have the same norm, and the leading
  minor of order `j` of the matrix of products is nonzero; a further condition singles out
  `j = ϱ + 1`.
* `S.sharedVectors j γ`: the matrix whose columns `k ≥ j` are the coordinates in the isotropic
  space of the columns of `γ f · adj Y`, the others being `0`. Here `Y` consists of the first `j`
  rows of the matrix of products completed by rows of `1`; for `γ` of cell rank `j` these columns
  lie in the spans of both frames.
* `S.termLattice c c' γ`: the lattice `L_γ^M` of the `v ∈ Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ X)` is orthogonal to `γ f`, where `Λ` is the lattice of `c` and `X` is the isotropic
  space spanned by `e₁, …, e_ϱ`.
* `New.genIndex d`: the generalised index of an idele `d`, the inverse of the factor by which `d`
  scales Haar measure.
-/

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

/-- Colour the elements of `A` by `φ` with at most `N` colours, so that elements of one colour are
related by `R`. If every nonempty set of pairwise related elements of `A` has at most `x` elements,
then `A` has at most `N * x` elements. -/
lemma encard_le_of_encard_range_le {α β : Type} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞}
    (φ : A → β) (h_colours : (Set.range φ).encard ≤ N) (h_rel : ∀ a b : A, φ a = φ b → R a b)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B, (∀ a ∈ B, ∀ b ∈ B, R a b) → B.encard ≤ x) :
    A.encard ≤ N * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_of_encard_range_le (w := fun _ ↦ 1) φ h_colours h_rel fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- Let `E` be a number field. Let `K` and `K'` be modules of vectors of finite adeles over the ring
`Ô E` of integral finite adeles, with `K ∩ K'` of finite index in `K'`. Attach to each element of
`A` a family `f a`, indexed by `ι`, of vectors of `K'`. If every nonempty subset of `A` whose
families are congruent modulo `K` has at most `x` elements, then `A` has at most
`[K' : K ∩ K'] ^ card ι * x` elements. -/
lemma encard_le_of_colouring {E : Type} [Field E] [NumberField E]
    {α ι σ : Type} [Fintype ι] {A : Set α} (f : α → ι → σ → 𝔸f E)
    {K K' : Submodule (Ô E) (σ → 𝔸f E)} (h_index : submoduleIndex K K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') {x : ℝ≥0∞}
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B,
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → B.encard ≤ x) :
    A.encard ≤ ENNReal.ofReal (submoduleIndex K K' ^ card ι) * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_relIndex_pow_mul f h_index hf (fun _ ↦ 1) x fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- For `b ≥ 3` we have `1 + 2 b ^ m ≤ b ^ m'` whenever `m < m'`. -/
private lemma one_add_two_mul_pow_le_pow {b : ℝ} (hb : 3 ≤ b) {m m' : ℕ} (h_lt : m < m') :
    1 + 2 * b ^ m ≤ b ^ m' := by
  calc 1 + 2 * b ^ m ≤ b ^ (m + 1) := by
        nlinarith [pow_succ b m, one_le_pow₀ (a := b) (n := m) (by linarith)]
    _ ≤ b ^ m' := pow_le_pow_right₀ (by linarith) h_lt

section FrameSets

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

section Moves

variable {c : S.Classes} {u γ : S.G E}

/-- A move fixes the standard frame. -/
private lemma mem_besselU0_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c) : u ∈ besselU0 :=
  (Subgroup.mem_inf.1 hu).2

/-- A move for the class `c` keeps the set of terms over `(c, s, c')`. -/
private lemma mul_mem_termsOver_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c)
    {s : S.ResidueGL}
    {c' : S.Classes} (hγ : γ ∈ S.termsOver c s c') : u * γ ∈ S.termsOver c s c' := by
  -- That `h_c⁻¹ u h_c` lies in the principal level says that `u` is a term over `(c, 1, c)`.
  have h_over : u ∈ S.termsOver c 1 c := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).2
  simpa using termsOver.mul h_over hγ

/-- A move keeps the cell rank of an element. -/
private lemma HasCellRank.mul_of_mem_classUnipotent₀ {j : Fin (𝔰.ϱ + 2)}
    (h_cellRank : S.HasCellRank j γ) (hu : u ∈ S.classUnipotent₀ c) :
    S.HasCellRank j (u * γ) := by
  have h_stable : S.HasCellRank j (u⁻¹⁻¹ * γ * 1) ↔ S.HasCellRank j γ :=
    isStable_hasCellRank j u⁻¹ (inv_mem (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1) 1
      (one_mem _) γ
  simpa [h_cellRank] using h_stable

end Moves

variable (S) in
/-- A frame set for the class `c`: a set of near terms `(c', γ)` over blocks `(c, s, c')`, for any
`s`, whose frames are different modulo moves, the elements of the unipotent group of level `M`
that fix the standard frame. -/
structure IsFrameSet (c : S.Classes) (B : Set (S.Classes × S.G E)) : Prop where
  /-- The terms are near. -/
  near : ∀ p ∈ B, S.IsNear p.2
  /-- The terms lie over blocks with the first class `c`. -/
  mem_termsOver : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1
  /-- Terms whose frames agree after moves are equal. -/
  separated : ∀ p ∈ B, ∀ q ∈ B, ∀ u ∈ S.classUnipotent₀ c, ∀ u' ∈ S.classUnipotent₀ c,
    frameImage (u * p.2).val.val = frameImage (u' * q.2).val.val → p = q

/-- A subset of a frame set is a frame set. -/
lemma IsFrameSet.mono {c : S.Classes} {B : Set (S.Classes × S.G E)} (hB : S.IsFrameSet c B)
    {D : Set (S.Classes × S.G E)} (hD : D ⊆ B) : S.IsFrameSet c D where
  near p hp := hB.near p (hD hp)
  mem_termsOver p hp := hB.mem_termsOver p (hD hp)
  separated p hp q hq := hB.separated p (hD hp) q (hD hq)

variable [S.IsAdmissible] {c : S.Classes} {B : Set (S.Classes × S.G E)}

omit [S.IsAdmissible] in
/-- The `h_β`-twisted matrix of products `D_β * frameProducts p.2 * D_β` of a term of a frame set
has entries in `Ô E`. -/
lemma IsFrameSet.isIntMatrix_frameProducts (hB : S.IsFrameSet c B) {p : S.Classes × S.G E}
    (hp : p ∈ B) :
    IsIntMatrix (Ô E)
      (S.frameDefectDiag.val * finAdeleMatrix (S.frameProducts p.2) * S.frameDefectDiag.val) := by
  obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
  rw [← frameGram_translateByClassReps (c := c) (c' := p.1)]
  exact fun a b ↦ S.isUnimodular_latticeMiddle.splitGram.isIntMatrix.mul
    (termsOver.isIntMatrix_translateByClassReps h_over) _ _

omit [S.IsAdmissible] in
/-- `S.diffIdele.val` lies in `Ô E`, so `S.defectIdele.val` divides `algebraMap E (𝔸f E) S.deltaE.val`
in `Ô E`, hence multiplying an element of `E` whose product with `β ^ m` lies in `Ô E` by
`S.deltaE.val ^ m` yields an algebraic integer. -/
private lemma isIntegral_deltaE_pow_mul {m : ℕ} {x : E}
    (hx : (S.defectIdele ^ m).val * algebraMap E (𝔸f E) x ∈ Ô E) :
    IsIntegral ℤ (S.deltaE.val ^ m * x) := by
  have h_diff_mem : S.diffIdele.val ∈ Ô E := by
    refine mem_Ô.2 fun w ↦ ?_
    rw [S.v_diffIdele w]
    exact WithZero.exp_le_exp.2 (by omega)
  have h_eq : algebraMap E (𝔸f E) (S.deltaE.val ^ m * x) =
      (S.diffIdele.val ^ m) * ((S.defectIdele ^ m).val * algebraMap E (𝔸f E) x) := by
    have h_u : S.deltaEUnit = S.diffIdele * S.defectIdele := by
      simp [Filling.defectIdele, SkewDefectDatum.defectIdele, mul_comm]
    have h_val : algebraMap E (𝔸f E) S.deltaE.val = S.diffIdele.val * S.defectIdele.val :=
      congrArg Units.val h_u
    rw [map_mul, map_pow, h_val, mul_pow, Units.val_pow_eq_pow_val, mul_assoc]
  refine algebraMap_mem_Ô.1 ?_
  rw [h_eq]
  exact mul_mem (pow_mem h_diff_mem m) hx

/-- Let `E` be a CM field, `S` admissible filling data over `E`, and `c` a class. Let `B` be a frame
set for `c`: near terms over blocks with the first class `c`, whose frames differ modulo moves, the
unipotent elements of level `M` that fix the standard frame. The terms of `B` have at most
`b ^ (274 n³ f)` matrices of products of the standard frame with their frame. Here `b = S.b` is the
size parameter of `S`, `n` is the length of the frame and `f` the number of infinite places. -/
lemma IsFrameSet.encard_range_frameProducts_le (hB : S.IsFrameSet c B) :
    (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) := by
  -- Scaling entry `(a, b)` by `S.deltaE ^ ((ϱ - a) + (ϱ - b))` produces an algebraic integer
  -- bounded at every infinite place, and is injective since `S.deltaE ≠ 0`.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  let scale (Z : Matrix (Fin 𝔰.n) (Fin 𝔰.n) E) (ab : Fin 𝔰.n × Fin 𝔰.n) : E :=
    S.deltaE.val ^ ((𝔰.ϱ - ab.1.val) + (𝔰.ϱ - ab.2.val)) * Z ab.1 ab.2
  have h_inj : Function.Injective scale := fun Z₁ Z₂ h ↦ by
    ext a b
    have h_eq := congrFun h (a, b)
    exact mul_left_cancel₀ (pow_ne_zero _ S.deltaE_ne_zero) h_eq
  have h_packing : (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (136 * 𝔰.n)) ^ (card (Fin 𝔰.n × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le scale (by positivity) ?_ h_inj.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, b⟩
    obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
    refine ⟨isIntegral_deltaE_pow_mul (defectIdele_pow_mul_frameProducts_mem_Ô h_over a b),
      fun v ↦ ?_⟩
    have h_exp : (𝔰.ϱ - a.val) + (𝔰.ϱ - b.val) ≤ 2 * 𝔰.n := by
      have : 𝔰.n = 𝔰.ϱ + 1 := rfl; omega
    calc ‖Φ v (S.deltaE.val ^ ((𝔰.ϱ - a.val) + (𝔰.ϱ - b.val)) * S.frameProducts p.2 a b)‖
        = ‖Φ v S.deltaE.val‖ ^ ((𝔰.ϱ - a.val) + (𝔰.ϱ - b.val)) *
            ‖Φ v (S.frameProducts p.2 a b)‖ := by rw [map_mul, map_pow, norm_mul, norm_pow]
      _ ≤ S.b ^ ((𝔰.ϱ - a.val) + (𝔰.ϱ - b.val)) * S.b ^ (134 * 𝔰.n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (IsAdmissible.norm_deltaE_le v) _)
            ((hB.near p hp).norm_frameProducts_le v a b) (norm_nonneg _) (by positivity)
      _ ≤ S.b ^ (2 * 𝔰.n) * S.b ^ (134 * 𝔰.n) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ S.one_le_b h_exp) (by positivity)
      _ = S.b ^ (136 * 𝔰.n) := by rw [← pow_add, show 2 * 𝔰.n + 134 * 𝔰.n = 136 * 𝔰.n by ring]
  have h_radius : 1 + 2 * S.b ^ (136 * 𝔰.n) ≤ S.b ^ (137 * 𝔰.n) :=
    one_add_two_mul_pow_le_pow (by linarith) (by lia)
  grw [h_packing, h_radius, ← pow_mul, card_prod, Fintype.card_fin]
  exact le_of_eq (by ring_nf)

omit [S.IsAdmissible] in
/-- There are `ϱ + 2` cell ranks, and `ϱ + 2 ≤ b ^ (2 f)` with `f` the number of infinite places. -/
private lemma varrho_add_two_le_b_pow : ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ (2 * numInfPlaces E) :=
  calc ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ 2 := by
        have h_succ : ((𝔰.ϱ + 1 : ℕ) : ℝ) ≤ S.b := S.succ_le_b
        push_cast at h_succ ⊢
        nlinarith [S.thousand_le_b]
    _ ≤ S.b ^ (2 * numInfPlaces E) :=
      pow_le_pow_right₀ S.one_le_b (Nat.le_mul_of_pos_right 2 Fintype.card_pos)

end FrameSets

variable {E : Type} [Field E] [CMType E] [LocallyUnramifiedCM E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]

section Rounds

variable {j : Fin (𝔰.ϱ + 2)} {c : S.Classes} {B : Set (S.Classes × S.G E)}
  {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}

omit [LocallyUnramifiedCM E] [S.IsAdmissible] in
/-- Helper: the `h_β`-twisted `paddedLeading j Z` determinant equals `β ^ (2 e) * leadingMinor Z j`
where `e = ∑_{a < j} (ϱ - a)`, and lies in `Ô E` when `D_β Z D_β` is integral. -/
private lemma defect_leadingMinor_mem_Ô {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ_int : IsIntMatrix (Ô E) (S.frameDefectDiag.val * finAdeleMatrix Z * S.frameDefectDiag.val)) :
    (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
      algebraMap E (𝔸f E) (leadingMinor Z j) ∈ Ô E := by
  let e : ℕ := ∑ a : Fin j, (𝔰.ϱ - a.val)
  let β_pow (n : ℕ) : (𝔸f E)ˣ := S.defectIdele ^ n
  let uTop (a : Fin (𝔰.ϱ + 1)) : (𝔸f E)ˣ :=
    if a.val < j.val then β_pow (𝔰.ϱ - a.val) else (β_pow (𝔰.ϱ - a.val))⁻¹
  let dTop : GL (Fin (𝔰.ϱ + 1)) (𝔸f E) := diagGL uTop
  have h_diagGL_val {n : Type} [Fintype n] [DecidableEq n] (u : n → (𝔸f E)ˣ) :
      (diagGL u).val = diagonal (fun a ↦ (u a).val) := by
    ext a b; simp [diagGL, diagonal_apply]
  have h_frameDiag_val :
      S.frameDefectDiag.val = diagonal (fun a : Fin (𝔰.ϱ + 1) ↦ (β_pow (𝔰.ϱ - a.val)).val) :=
    h_diagGL_val _
  have h_dTop_val : dTop.val = diagonal (fun a : Fin (𝔰.ϱ + 1) ↦ (uTop a).val) :=
    h_diagGL_val uTop
  let Z_lat := S.frameDefectDiag.val * finAdeleMatrix Z * S.frameDefectDiag.val
  let Y_lat := paddedLeading j Z_lat
  have hY_lat_int : IsIntMatrix (Ô E) Y_lat := by
    intro a b; simp only [Y_lat, paddedLeading, of_apply]; split_ifs
    · exact hZ_int a b
    · exact one_mem (Ô E)
    · exact zero_mem (Ô E)
  have hY_lat_eq : Y_lat = dTop.val * finAdeleMatrix (paddedLeading j Z) * S.frameDefectDiag.val := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Y_lat, Z_lat, paddedLeading, of_apply, h_dTop_val, h_frameDiag_val,
      diagonal_mul, mul_diagonal, finAdeleMatrix, Matrix.map_apply]
    by_cases ha : a.val < j.val
    · simp [ha, uTop]
    · by_cases hab : a = b
      · subst hab; simp [ha, uTop, Units.inv_mul]
      · simp [ha, hab]
  have h_det_diag : dTop.val.det * S.frameDefectDiag.val.det = (β_pow (2 * e)).val := by
    rw [h_dTop_val, h_frameDiag_val, det_diagonal, det_diagonal, ← Finset.prod_mul_distrib]
    have h_term (a : Fin (𝔰.ϱ + 1)) :
        (uTop a).val * (β_pow (𝔰.ϱ - a.val)).val =
          if a.val < j.val then (S.defectIdele ^ (2 * (𝔰.ϱ - a.val))).val else 1 := by
      simp only [uTop]
      split_ifs with ha
      · rw [two_mul, pow_add, Units.val_mul]
      · exact Units.inv_mul _
    simp_rw [h_term, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have h_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin (𝔰.ϱ + 1) ↦ a.val < j.val),
        (2 * (𝔰.ϱ - a.val)) = 2 * e := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.1 ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ by ext; exact Fin.mk.inj h)
        (fun b _ ↦ ⟨⟨b.val, by lia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.is_lt⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← h_sum]
    simp only [β_pow, Units.val_pow_eq_pow_val, Finset.prod_pow_eq_pow_sum]
  have h_det : Y_lat.det = (β_pow (2 * e)).val * algebraMap E (𝔸f E) (leadingMinor Z j) := by
    rw [hY_lat_eq, det_mul, det_mul, mul_right_comm, h_det_diag, finAdeleMatrix,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_paddedLeading]
  rw [← h_det]
  exact hY_lat_int.det_mem

omit [LocallyUnramifiedCM E] [S.IsAdmissible] in
/-- For `γ ∈ S.termsOver c s c'`, scaling `(a, k)` of `S.sharedVectors j γ` by
`(β ^ (ϱ - a))⁻¹ * β ^ (2 e + (ϱ - k))` lies in `Ô E` (where `e = ∑_{b < j} (ϱ - b)`).
Requires no `defectIdele_mem_Ô`. -/
lemma defectIdele_zpow_mul_sharedVectors_mem_Ô {γ : S.G E} {s : S.ResidueGL} {c' : S.Classes}
    (h_over : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
      ((S.defectIdele ^ (2 * ∑ b : Fin j, (𝔰.ϱ - b.val) + (𝔰.ϱ - k.val))).val *
        algebraMap E (𝔸f E) (S.sharedVectors j γ a k)) ∈ Ô E := by
  rw [sharedVectors, of_apply]
  split_ifs with hk
  swap
  · simp
  let e : ℕ := ∑ b : Fin j, (𝔰.ϱ - b.val)
  let β_pow (n : ℕ) : (𝔸f E)ˣ := S.defectIdele ^ n
  let uTop (b : Fin (𝔰.ϱ + 1)) : (𝔸f E)ˣ :=
    if b.val < j.val then β_pow (𝔰.ϱ - b.val) else (β_pow (𝔰.ϱ - b.val))⁻¹
  let dTop : GL (Fin (𝔰.ϱ + 1)) (𝔸f E) := diagGL uTop
  have h_diagGL_val {n : Type} [Fintype n] [DecidableEq n] (u : n → (𝔸f E)ˣ) :
      (diagGL u).val = diagonal (fun b ↦ (u b).val) := by
    ext i l; simp [diagGL, diagonal_apply]
  have h_frameDiag_val :
      S.frameDefectDiag.val = diagonal (fun b : Fin (𝔰.ϱ + 1) ↦ (β_pow (𝔰.ϱ - b.val)).val) :=
    h_diagGL_val _
  have h_frameDiag_inv_val :
      S.frameDefectDiag⁻¹.val =
        diagonal (fun b : Fin (𝔰.ϱ + 1) ↦ ((β_pow (𝔰.ϱ - b.val))⁻¹ : (𝔸f E)ˣ).val) := by
    rw [show S.frameDefectDiag⁻¹ = diagGL (fun b : Fin (𝔰.ϱ + 1) ↦ (β_pow (𝔰.ϱ - b.val))⁻¹) by
      rw [frameDefectDiag, ← map_inv]; rfl, h_diagGL_val]
  have h_dTop_val : dTop.val = diagonal (fun b : Fin (𝔰.ϱ + 1) ↦ (uTop b).val) :=
    h_diagGL_val uTop
  have h_dTop_inv_val : dTop⁻¹.val = diagonal (fun b : Fin (𝔰.ϱ + 1) ↦ ((uTop b)⁻¹ : (𝔸f E)ˣ).val) := by
    rw [show dTop⁻¹ = diagGL (fun b ↦ (uTop b)⁻¹) by rw [show dTop = diagGL uTop from rfl, ← map_inv]; rfl,
      h_diagGL_val]
  let Z_lat := S.frameDefectDiag.val * finAdeleMatrix (S.frameProducts γ) * S.frameDefectDiag.val
  have hZ_int : IsIntMatrix (Ô E) Z_lat := by
    rw [show Z_lat = S.frameDefectDiag.val * finAdeleMatrix (S.frameProducts γ) *
        S.frameDefectDiag.val from rfl, ← frameGram_translateByClassReps (c := c) (c' := c')]
    exact fun i l ↦ S.isUnimodular_latticeMiddle.splitGram.isIntMatrix.mul
      (termsOver.isIntMatrix_translateByClassReps h_over) _ _
  let Y_lat := paddedLeading j Z_lat
  have hY_lat_int : IsIntMatrix (Ô E) Y_lat := by
    intro i l; simp only [Y_lat, paddedLeading, of_apply]; split_ifs
    · exact hZ_int i l
    · exact one_mem (Ô E)
    · exact zero_mem (Ô E)
  have hY_lat_eq : Y_lat = dTop.val * finAdeleMatrix (paddedLeading j (S.frameProducts γ)) *
      S.frameDefectDiag.val := by
    refine Matrix.ext fun i l ↦ ?_
    simp only [Y_lat, Z_lat, paddedLeading, of_apply, h_dTop_val, h_frameDiag_val,
      diagonal_mul, mul_diagonal, finAdeleMatrix, Matrix.map_apply]
    by_cases hi : i.val < j.val
    · simp [hi, uTop]
    · by_cases hil : i = l
      · subst hil; simp [hi, uTop, Units.inv_mul]
      · simp [hi, hil]
  have h_det_diag : dTop.val.det * S.frameDefectDiag.val.det = (β_pow (2 * e)).val := by
    rw [h_dTop_val, h_frameDiag_val, det_diagonal, det_diagonal, ← Finset.prod_mul_distrib]
    have h_term (b : Fin (𝔰.ϱ + 1)) :
        (uTop b).val * (β_pow (𝔰.ϱ - b.val)).val =
          if b.val < j.val then (S.defectIdele ^ (2 * (𝔰.ϱ - b.val))).val else 1 := by
      simp only [uTop]
      split_ifs with hb
      · rw [two_mul, pow_add, Units.val_mul]
      · exact Units.inv_mul _
    simp_rw [h_term, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have h_sum : ∑ b ∈ Finset.univ.filter (fun b : Fin (𝔰.ϱ + 1) ↦ b.val < j.val),
        (2 * (𝔰.ϱ - b.val)) = 2 * e := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun b hb ↦ ⟨b.val, (Finset.mem_filter.1 hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun b₁ _ b₂ _ h ↦ by ext; exact Fin.mk.inj h)
        (fun b _ ↦ ⟨⟨b.val, by lia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.is_lt⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← h_sum]
    simp only [β_pow, Units.val_pow_eq_pow_val, Finset.prod_pow_eq_pow_sum]
  have h_adj_gl {n : Type} [Fintype n] [DecidableEq n] (g : GL n (𝔸f E)) :
      g.val.adjugate = g.val.det • g⁻¹.val := by
    have h := congrArg (g⁻¹.val * ·) (mul_adjugate g.val)
    simpa [Matrix.mul_assoc, Matrix.mul_smul] using h
  have hY_lat_adj : Y_lat.adjugate =
      (β_pow (2 * e)).val •
        (S.frameDefectDiag⁻¹.val * finAdeleMatrix (paddedLeading j (S.frameProducts γ)).adjugate *
          dTop⁻¹.val) := by
    rw [hY_lat_eq, adjugate_mul_distrib, adjugate_mul_distrib, h_adj_gl S.frameDefectDiag,
      h_adj_gl dTop, finAdeleMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate,
      RingHom.mapMatrix_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, h_det_diag]
  let F_lat : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁
  have hF_int : IsIntMatrix (Ô E) F_lat :=
    fun i b ↦ termsOver.isIntMatrix_translateByClassReps h_over (.inl i) (𝔰.besselFrame b)
  have hF_eq : F_lat =
      (diagonal fun i : Fin 𝔰.ϱ ↦ ((β_pow (𝔰.ϱ - i.val))⁻¹ : (𝔸f E)ˣ).val) *
        finAdeleMatrix (frameImage γ.val.val).toRows₁ * S.frameDefectDiag.val := by
    refine Matrix.ext fun i b ↦ ?_
    change frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b = _
    rw [frameImage_translateByClassReps, h_frameDiag_val, mul_diagonal, mul_diagonal,
      diagonal_mul, classCoord_eq_fromBlocks]
    simp only [Matrix.mul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply,
      diagonal_apply, Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, finAdeleMatrix,
      Matrix.map_apply, β_pow]
    rfl
  have h_prod_mem : (F_lat * Y_lat.adjugate) a k ∈ Ô E := hF_int.mul hY_lat_int.adjugate a k
  have h_prod_eq : (F_lat * Y_lat.adjugate) a k =
      ((β_pow (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
        ((β_pow (2 * e + (𝔰.ϱ - k.val))).val *
          algebraMap E (𝔸f E) ((frameImage γ.val.val * (paddedLeading j (S.frameProducts γ)).adjugate) (.inl a) k)) := by
    have hk_not_lt : ¬ k.val < j.val := not_lt.2 hk
    have h_uTop_k : ((uTop k)⁻¹ : (𝔸f E)ˣ) = β_pow (𝔰.ϱ - k.val) := by simp [uTop, hk_not_lt]
    have h_mat : F_lat * Y_lat.adjugate =
        (β_pow (2 * e)).val •
          ((diagonal fun i : Fin 𝔰.ϱ ↦ ((β_pow (𝔰.ϱ - i.val))⁻¹ : (𝔸f E)ˣ).val) *
            finAdeleMatrix ((frameImage γ.val.val).toRows₁ *
              (paddedLeading j (S.frameProducts γ)).adjugate) * dTop⁻¹.val) := by
      rw [hF_eq, hY_lat_adj, Matrix.mul_smul]
      congr 1
      simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left, finAdeleMatrix_mul]
    rw [h_mat, Matrix.smul_apply, smul_eq_mul, h_dTop_inv_val, mul_diagonal, diagonal_mul, h_uTop_k]
    simp only [finAdeleMatrix, Matrix.map_apply, β_pow, pow_add, Units.val_mul]
    have h_entry : ((frameImage γ.val.val).toRows₁ * (paddedLeading j (S.frameProducts γ)).adjugate) a k =
        (frameImage γ.val.val * (paddedLeading j (S.frameProducts γ)).adjugate) (.inl a) k := rfl
    rw [h_entry]; ring
  rwa [h_prod_eq] at h_prod_mem

omit [LocallyUnramifiedCM E] in
/-- Let `B` be a frame set whose terms all have cell rank `j`. Then there are at most
`b ^ (368 n⁴ f')` matrices `S.sharedVectors j γ`. -/
lemma IsFrameSet.encard_range_sharedVectors_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) :
    (Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (368 * 𝔰.n ^ 4 * numInfPlaces E)) := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  obtain ⟨c_cl, hc_ne, _, hc_β, hc_norm⟩ := S.exists_ne_zero_mul_defectIdele_mem_Ô_norm_le
  have hc_val_ne : c_cl.val ≠ 0 := mod_cast hc_ne
  let e : ℕ := ∑ b : Fin j, (𝔰.ϱ - b.val)
  let scale (M : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) E) (ak : Fin 𝔰.ϱ × Fin 𝔰.n) : E :=
    c_cl.val ^ (𝔰.ϱ - ak.1.val) * S.deltaE.val ^ (2 * e + (𝔰.ϱ - ak.2.val)) * M ak.1 ak.2
  have h_inj : Function.Injective scale := fun M₁ M₂ h ↦ by
    ext a k
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hc_val_ne) (pow_ne_zero _ S.deltaE_ne_zero))
      (congrFun h (a, k))
  have h_packing : (Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (183 * 𝔰.n ^ 2 + 26 * 𝔰.n)) ^
        (card (Fin 𝔰.ϱ × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le scale (by positivity) ?_ h_inj.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, k⟩
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    refine ⟨?_, fun v ↦ ?_⟩
    · have h_mem := defectIdele_zpow_mul_sharedVectors_mem_Ô (j := j) h_over a k
      have h_clear : (algebraMap E (𝔸f E) c_cl.val * S.defectIdele.val) ^ (𝔰.ϱ - a.val) ∈ Ô E :=
        pow_mem hc_β (𝔰.ϱ - a.val)
      have h_mul_c : (S.defectIdele ^ (2 * e + (𝔰.ϱ - k.val))).val *
          algebraMap E (𝔸f E) (c_cl.val ^ (𝔰.ϱ - a.val) * S.sharedVectors j p.2 a k) ∈ Ô E := by
        have h1 := mul_mem h_clear h_mem
        have h_eq : (algebraMap E (𝔸f E) c_cl.val * S.defectIdele.val) ^ (𝔰.ϱ - a.val) *
              (((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
                ((S.defectIdele ^ (2 * e + (𝔰.ϱ - k.val))).val *
                  algebraMap E (𝔸f E) (S.sharedVectors j p.2 a k))) =
            (S.defectIdele ^ (2 * e + (𝔰.ϱ - k.val))).val *
              algebraMap E (𝔸f E) (c_cl.val ^ (𝔰.ϱ - a.val) * S.sharedVectors j p.2 a k) := by
          have h_can : S.defectIdele.val ^ (𝔰.ϱ - a.val) *
              ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val = 1 := by
            rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
          rw [mul_pow, map_mul, map_pow]
          calc algebraMap E (𝔸f E) c_cl.val ^ (𝔰.ϱ - a.val) * S.defectIdele.val ^ (𝔰.ϱ - a.val) *
                (((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val *
                  ((S.defectIdele ^ (2 * e + (𝔰.ϱ - k.val))).val *
                    algebraMap E (𝔸f E) (S.sharedVectors j p.2 a k)))
              = (S.defectIdele.val ^ (𝔰.ϱ - a.val) *
                  ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹ : (𝔸f E)ˣ).val) *
                ((S.defectIdele ^ (2 * e + (𝔰.ϱ - k.val))).val *
                  (algebraMap E (𝔸f E) c_cl.val ^ (𝔰.ϱ - a.val) *
                    algebraMap E (𝔸f E) (S.sharedVectors j p.2 a k))) := by ring
            _ = _ := by rw [h_can, one_mul]
        rwa [h_eq] at h1
      have h_int := isIntegral_deltaE_pow_mul h_mul_c
      simpa only [scale, mul_left_comm, mul_assoc] using h_int
    · have h_exp : 2 * e + (𝔰.ϱ - k.val) ≤ 𝔰.n ^ 2 := by
        have h1 : e ≤ ∑ b : Fin (𝔰.ϱ + 1), (𝔰.ϱ - b.val) := by
          have h_img : e = ∑ b ∈ Finset.univ.image (Fin.castLE j.is_le), (𝔰.ϱ - b.val) := by
            rw [Finset.sum_image (fun x _ y _ h ↦ Fin.castLE_injective j.is_le h)]; rfl
          rw [h_img]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h2 : 2 * ∑ b : Fin (𝔰.ϱ + 1), (𝔰.ϱ - b.val) = 𝔰.ϱ * (𝔰.ϱ + 1) := by
          have h_range : ∑ b : Fin (𝔰.ϱ + 1), (𝔰.ϱ - b.val) = ∑ i ∈ Finset.range (𝔰.ϱ + 1), i := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_bij (fun b _ ↦ ⟨𝔰.ϱ - b.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun b₁ _ b₂ _ h ↦ by ext; have := Fin.mk.inj h; omega)
              (fun b _ ↦ ⟨⟨𝔰.ϱ - b.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
              (fun _ _ ↦ rfl)
          rw [h_range, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]; ring
        have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
        have h_sub : 𝔰.ϱ - k.val ≤ 𝔰.ϱ := Nat.sub_le _ _
        nlinarith
      have hc_pow : ‖Φ v c_cl.val‖ ^ (𝔰.ϱ - a.val) ≤ S.b ^ (26 * 𝔰.n) := by
        calc ‖Φ v c_cl.val‖ ^ (𝔰.ϱ - a.val)
            ≤ (S.b ^ 26) ^ (𝔰.ϱ - a.val) := pow_le_pow_left₀ (norm_nonneg _) (hc_norm v) _
          _ = S.b ^ (26 * (𝔰.ϱ - a.val)) := by rw [← pow_mul]
          _ ≤ S.b ^ (26 * 𝔰.n) :=
              pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_left 26 ((Nat.sub_le _ _).trans 𝔰.ϱ.le_succ))
      calc ‖Φ v (c_cl.val ^ (𝔰.ϱ - a.val) * S.deltaE.val ^ (2 * e + (𝔰.ϱ - k.val)) *
              S.sharedVectors j p.2 a k)‖
          = ‖Φ v c_cl.val‖ ^ (𝔰.ϱ - a.val) * ‖Φ v S.deltaE.val‖ ^ (2 * e + (𝔰.ϱ - k.val)) *
              ‖Φ v (S.sharedVectors j p.2 a k)‖ := by
            simp only [map_mul, map_pow, norm_mul, norm_pow]
        _ ≤ S.b ^ (26 * 𝔰.n) * S.b ^ (2 * e + (𝔰.ϱ - k.val)) * S.b ^ (182 * 𝔰.n ^ 2) := by
            refine mul_le_mul (mul_le_mul hc_pow
              (pow_le_pow_left₀ (norm_nonneg _) (IsAdmissible.norm_deltaE_le v) _)
              (by positivity) (by positivity))
              ((h_cellRank p hp).norm_sharedVectors_le (hB.near p hp) v a k) (norm_nonneg _)
              (by positivity)
        _ ≤ S.b ^ (26 * 𝔰.n) * S.b ^ (𝔰.n ^ 2) * S.b ^ (182 * 𝔰.n ^ 2) := by
            gcongr
            exact S.one_le_b
        _ = S.b ^ (183 * 𝔰.n ^ 2 + 26 * 𝔰.n) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
  have h_radius : 1 + 2 * S.b ^ (183 * 𝔰.n ^ 2 + 26 * 𝔰.n) ≤ S.b ^ (184 * 𝔰.n ^ 2) := by
    have h_le : 183 * 𝔰.n ^ 2 + 26 * 𝔰.n + 1 ≤ 184 * 𝔰.n ^ 2 := by
      have hn : 10 ^ 5 ≤ 𝔰.n := S.ten_pow_five_le_varrho.trans 𝔰.ϱ.le_succ
      have h1 : 26 * 𝔰.n + 1 ≤ 𝔰.n ^ 2 := by
        rw [sq]
        exact (by omega : 26 * 𝔰.n + 1 ≤ 27 * 𝔰.n).trans (Nat.mul_le_mul_right _ (by omega))
      omega
    exact (one_add_two_mul_pow_le_pow (by linarith) (Nat.lt_succ_self _)).trans
      (pow_le_pow_right₀ S.one_le_b h_le)
  have h_exponent : 184 * 𝔰.n ^ 2 * (card (Fin 𝔰.ϱ × Fin 𝔰.n) * numInfPlaces E * 2) ≤
      368 * 𝔰.n ^ 4 * numInfPlaces E := by
    rw [card_prod, Fintype.card_fin, Fintype.card_fin]
    lia
  grw [h_packing, h_radius, ← pow_mul]
  exact ofReal_le_ofReal (pow_le_pow_right₀ (by linarith) h_exponent)

omit [S.IsAdmissible] in
private lemma exists_frameImage_mul_eq_of_sub_mem {γ γ' : S.G E} {c' c'' : S.Classes}
    (hγ : S.frameProducts γ = Z) (hγ' : S.frameProducts γ' = Z)
    (hZ_int : IsIntMatrix (Ô E)
      (S.frameDefectDiag.val * finAdeleMatrix Z * S.frameDefectDiag.val))
    (h_minor : leadingMinor Z j ≠ 0)
    (h_shared : S.sharedVectors j γ' = S.sharedVectors j γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ)
    {d : (𝔸f E)ˣ}
    (hd : d.val = (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
      ((S.frameModulus j Z : E) : 𝔸f E))
    (h_congr : ∀ i : Fin 𝔰.ϱ, (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ i -
      (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ i ∈ d • intVectors (Ô E)
        (Fin 𝔰.n)) :
    ∃ u ∈ S.classUnipotent₀ c, frameImage (u * γ).val.val = frameImage γ'.val.val := by
  subst hγ
  have hd_ne : S.frameModulus j (S.frameProducts γ) ≠ 0 := frameModulus_ne_zero h_minor
  let ξ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) E := (frameImage γ'.val.val - frameImage γ.val.val).toRows₁
  let e : ℕ := ∑ a : Fin j, (𝔰.ϱ - a.val)
  let D_iso_inv : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) (𝔸f E) :=
    diagonal fun i : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - i.val))⁻¹ : (𝔸f E)ˣ).val
  have h_frameDiag_val : S.frameDefectDiag.val =
      diagonal fun a : Fin (𝔰.ϱ + 1) ↦ (S.defectIdele ^ (𝔰.ϱ - a.val)).val := by
    ext i l; simp [frameDefectDiag, diagGL, diagonal_apply]
  have h_diff : (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ -
      (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ =
        D_iso_inv * finAdeleMatrix ξ * S.frameDefectDiag.val := by
    refine Matrix.ext fun i a ↦ ?_
    change frameImage (S.translateByClassReps c c'' γ').val.val (.inl i) a -
      frameImage (S.translateByClassReps c c' γ).val.val (.inl i) a = _
    rw [frameImage_translateByClassReps, frameImage_translateByClassReps, h_frameDiag_val,
      mul_diagonal, mul_diagonal, mul_diagonal, diagonal_mul, classCoord_eq_fromBlocks]
    simp only [ξ, finAdeleMatrix, Matrix.map_apply,
      Matrix.mul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, diagonal_apply,
      Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    have h_sub_entry : (frameImage γ'.val.val - frameImage γ.val.val).toRows₁ i a =
        frameImage γ'.val.val (.inl i) a - frameImage γ.val.val (.inl i) a := rfl
    rw [h_sub_entry, map_sub]
    ring
  have hξ : IsIntMatrix (Ô E)
      ((S.defectIdele⁻¹ ^ (4 * e)).val •
        (D_iso_inv * finAdeleMatrix ((S.frameModulus j (S.frameProducts γ))⁻¹ • ξ) *
          S.frameDefectDiag.val)) := by
    intro i a
    obtain ⟨v, hv, h_row⟩ : ∃ v ∈ intVectors (Ô E) (Fin 𝔰.n),
        d.val • v = (D_iso_inv * finAdeleMatrix ξ * S.frameDefectDiag.val) i := by
      rw [← h_diff]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr i)
    have h_entry : (S.defectIdele ^ (4 * e)).val * (S.frameModulus j (S.frameProducts γ) : 𝔸f E) *
        v a = (D_iso_inv * finAdeleMatrix ξ * S.frameDefectDiag.val) i a := by
      rw [← hd]
      exact congrFun h_row a
    have h_inv_β : (S.defectIdele⁻¹ ^ (4 * e)).val * (S.defectIdele ^ (4 * e)).val = 1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow]
    have h_inv_M : algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ))⁻¹ *
        algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    have h_quot : ((S.defectIdele⁻¹ ^ (4 * e)).val •
          (D_iso_inv * finAdeleMatrix ((S.frameModulus j (S.frameProducts γ))⁻¹ • ξ) *
            S.frameDefectDiag.val)) i a = v a := by
      have h_scale : (D_iso_inv * finAdeleMatrix ((S.frameModulus j (S.frameProducts γ))⁻¹ • ξ) *
            S.frameDefectDiag.val) i a =
          algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ))⁻¹ *
            (D_iso_inv * finAdeleMatrix ξ * S.frameDefectDiag.val) i a := by
        rw [finAdeleMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.smul_apply, smul_eq_mul, h_scale, ← h_entry]
      calc (S.defectIdele⁻¹ ^ (4 * e)).val *
            (algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ))⁻¹ *
              ((S.defectIdele ^ (4 * e)).val *
                algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ)) * v a))
          = ((S.defectIdele⁻¹ ^ (4 * e)).val * (S.defectIdele ^ (4 * e)).val) *
              (algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ))⁻¹ *
                algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts γ))) * v a := by ring
        _ = v a := by rw [h_inv_β, h_inv_M, one_mul, one_mul]
    rw [h_quot]
    exact hv a
  exact exists_mem_classUnipotent₀_frameImage_mul_eq c hγ' hZ_int h_minor h_shared
    (apply_inr_besselFrame_eq hγ' h_part) hξ (smul_inv_smul₀ hd_ne ξ).symm

omit [S.IsAdmissible] in
lemma IsFrameSet.encard_le_of_sharedVectors_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (h_shared : ∀ p ∈ B, ∀ q ∈ B, S.sharedVectors j p.2 = S.sharedVectors j q.2)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ}
    (hd : d.val = (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
      ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  obtain rfl | ⟨p₁, hp₁⟩ := B.eq_empty_or_nonempty
  · simp
  obtain rfl : S.frameProducts p₁.2 = Z := hZ p₁ hp₁
  have hZ_int : IsIntMatrix (Ô E)
      (S.frameDefectDiag.val * finAdeleMatrix (S.frameProducts p₁.2) * S.frameDefectDiag.val) :=
    hB.isIntMatrix_frameProducts hp₁
  have h_fix (p : S.Classes × S.G E) (hp : p ∈ B) : u p ∈ besselU0 :=
    mem_besselU0_of_mem_classUnipotent₀ (hu p hp)
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) :
      S.frameProducts (u p * p.2) = S.frameProducts p₁.2 :=
    (frameProducts_mul_of_mem_besselU0 (h_fix p hp) p.2).trans (hZ p hp)
  have hd_int : d.val ∈ Ô E := by
    rw [hd]
    have h_m : (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
        algebraMap E (𝔸f E) (leadingMinor (S.frameProducts p₁.2) j) ∈ Ô E :=
      defect_leadingMinor_mem_Ô hZ_int
    have h_star_β : star (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val =
        (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val := by
      have h1 : star S.defectIdele.val = S.defectIdele.val := congrArg Units.val S.star_defectIdele
      simp [Units.val_pow_eq_pow_val, h1]
    have h_prod : ((S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
          algebraMap E (𝔸f E) (leadingMinor (S.frameProducts p₁.2) j)) *
        star ((S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
          algebraMap E (𝔸f E) (leadingMinor (S.frameProducts p₁.2) j)) =
        (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
          algebraMap E (𝔸f E) ((paddedLeading j (S.frameProducts p₁.2) *
            (paddedLeading j (S.frameProducts p₁.2))ᴴ).det) := by
      rw [star_mul, h_star_β, det_mul, det_conjTranspose, det_paddedLeading, map_mul,
        ← star_algebraMap_finAdele, show 4 * ∑ a : Fin j, (𝔰.ϱ - a.val) =
          2 * ∑ a : Fin j, (𝔰.ϱ - a.val) + 2 * ∑ a : Fin j, (𝔰.ϱ - a.val) by omega,
        pow_add, Units.val_mul]
      ring
    have h_eq : (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
        algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts p₁.2)) =
        (S.M : 𝔸f E) * (((S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
          algebraMap E (𝔸f E) (leadingMinor (S.frameProducts p₁.2) j)) *
        star ((S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
          algebraMap E (𝔸f E) (leadingMinor (S.frameProducts p₁.2) j))) := by
      rw [h_prod, frameModulus, nsmul_eq_mul, map_mul, map_natCast]; ring
    rw [h_eq]
    exact mul_mem (natCast_mem (Ô E) S.M) (mul_mem h_m (star_mem_Ô h_m))
  let block (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) (𝔸f E) :=
    (frameImage (S.translateByClassReps c p.1 (u p * p.2)).val.val).toRows₁
  have h_block_int (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin 𝔰.ϱ) :
      block p i ∈ intVectors (Ô E) (Fin 𝔰.n) := by
    obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
    exact fun a ↦ termsOver.isIntMatrix_translateByClassReps
      (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over) (.inl i) (𝔰.besselFrame a)
  have h_unique (p : S.Classes × S.G E) (hp : p ∈ B) (q : S.Classes × S.G E) (hq : q ∈ B)
      (h_congr : ∀ i : Fin 𝔰.ϱ, block q i - block p i ∈ d • intVectors (Ô E) (Fin 𝔰.n)) :
      p = q := by
    have h_shared_moved : S.sharedVectors j (u q * q.2) = S.sharedVectors j (u p * p.2) := by
      rw [(h_cellRank q hq).sharedVectors_mul_of_mem_besselU0 (h_fix q hq),
        (h_cellRank p hp).sharedVectors_mul_of_mem_besselU0 (h_fix p hp), h_shared q hq p hp]
    obtain ⟨v, hv, h_frame⟩ : ∃ v ∈ S.classUnipotent₀ c,
        frameImage (v * (u p * p.2)).val.val = frameImage (u q * q.2).val.val :=
      exists_frameImage_mul_eq_of_sub_mem (hZ_moved p hp) (hZ_moved q hq) hZ_int
        (h_cellRank p₁ hp₁).leadingMinor_ne_zero h_shared_moved (h_part q hq p hp) hd h_congr
    rw [← mul_assoc] at h_frame
    exact hB.separated p hp q hq (v * u p) (mul_mem hv (hu p hp)) (u q) (hu q hq) h_frame
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (submoduleIndex (d • intVectors (Ô E) (Fin 𝔰.n))
          (intVectors (Ô E) (Fin 𝔰.n)) ^ card (Fin 𝔰.ϱ)) * 1 := by
        refine encard_le_of_colouring block (submoduleIndex_smul_ne_zero hd_int) h_block_int
          fun C hC _ _ h_congr ↦ ?_
        exact_mod_cast Set.encard_le_one_iff.2 fun p q hp hq ↦
          h_unique p (hC hp) q (hC hq) (h_congr q hq p hp)
    _ = ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
        rw [submoduleIndex_smul_intVectors hd_int, Fintype.card_fin, Fintype.card_fin, mul_one]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
lemma IsFrameSet.encard_le_of_framePartX₀_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ}
    (hd : d.val = (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
      ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (368 * 𝔰.n ^ 4 * numInfPlaces E)) *
      ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  refine encard_le_of_encard_range_le (fun p : B ↦ S.sharedVectors j p.val.2)
    (hB.encard_range_sharedVectors_le h_cellRank)
    (R := fun p q ↦ S.sharedVectors j p.2 = S.sharedVectors j q.2) (fun _ _ h ↦ h) ?_
  intro D hD _ _ h_shared
  exact (hB.mono hD).encard_le_of_sharedVectors_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) h_shared (fun p hp ↦ hu p (hD hp))
    (fun p hp q hq ↦ h_part p (hD hp) q (hD hq)) hd

lemma IsFrameSet.encard_le_of_conjTranspose_mul_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B) (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_orth : ∀ p ∈ B, (framePartX₀ (u p * p.2))ᴴ * y = (framePartX₀ (u p₀ * p₀.2))ᴴ * y)
    {d d' : (𝔸f E)ˣ}
    (hd : d.val = (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val) + 𝔰.ϱ) *
      S.defectDen ^ (2 * 𝔰.ϱ)).val * ((S.M * leadingMinor Z j : E) : 𝔸f E))
    (hd' : d'.val = (S.defectIdele ^ (4 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
      ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
      (ENNReal.ofReal (S.b ^ (368 * 𝔰.n ^ 4 * numInfPlaces E)) *
        ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ)) := by
  let x (p : S.Classes × S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ (u p * p.2)
  let P : Submodule (Ô E) (𝔰.κ → 𝔸f E) := S.complementLattice c y
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.frameProducts (u p * p.2) = Z :=
    (frameProducts_mul_of_mem_besselU0 (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) p.2).trans
      (hZ p hp)
  have hZ_int : IsIntMatrix (Ô E)
      (S.frameDefectDiag.val * finAdeleMatrix Z * S.frameDefectDiag.val) := by
    simpa [hZ p₀ hp₀] using hB.isIntMatrix_frameProducts hp₀
  have hd_int : d.val ∈ Ô E := by
    rw [hd, Units.val_mul, pow_add, Units.val_mul, map_mul, map_natCast,
      show 2 * 𝔰.ϱ = 𝔰.ϱ + 𝔰.ϱ by ring, pow_add, Units.val_mul]
    have h_m := defect_leadingMinor_mem_Ô (j := j) hZ_int
    have h_clear : (S.defectIdele ^ 𝔰.ϱ).val * (S.defectDen ^ 𝔰.ϱ).val ∈ Ô E := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_comm, ← mul_pow,
        ← Units.val_mul, S.defectDen_mul_defectIdele]
      exact pow_mem S.defectNum_mem_Ô 𝔰.ϱ
    have h_eq : (S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val * (S.defectIdele ^ 𝔰.ϱ).val *
        ((S.defectDen ^ 𝔰.ϱ).val * (S.defectDen ^ 𝔰.ϱ).val) *
        ((S.M : 𝔸f E) * algebraMap E (𝔸f E) (leadingMinor Z j)) =
        (S.M : 𝔸f E) * (S.defectDen ^ 𝔰.ϱ).val * ((S.defectIdele ^ 𝔰.ϱ).val * (S.defectDen ^ 𝔰.ϱ).val) *
          ((S.defectIdele ^ (2 * ∑ a : Fin j, (𝔰.ϱ - a.val))).val *
            algebraMap E (𝔸f E) (leadingMinor Z j)) := by ring
    rw [h_eq]
    exact mul_mem (mul_mem (mul_mem (natCast_mem (Ô E) S.M)
      (by rw [Units.val_pow_eq_pow_val]; exact pow_mem S.defectDen_mem_Ô _)) h_clear) h_m
  have h_mem (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin (𝔰.ϱ + 1)) :
      (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) ∈ P := by
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    obtain ⟨s₀, h_over₀⟩ : ∃ s : S.ResidueGL, p₀.2 ∈ S.termsOver c s p₀.1 := hB.mem_termsOver p₀ hp₀
    have h_zero : yᴴ * (x p - x p₀) = 0 := by
      rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_sub, Matrix.sub_mul, h_orth p hp, sub_self]
    have h_col : yᴴ *ᵥ (x p - x p₀).col i = 0 := funext fun a ↦ congrFun₂ h_zero a i
    have h_lat := col_framePartX₀_sub_mem
      (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p₀ hp₀) h_over₀)
      (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over)
      ((hZ_moved p hp).trans (hZ_moved p₀ hp₀).symm) i
    let V : Submodule E (𝔰.κ → E) := LinearMap.ker yᴴ.mulVecLin
    let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) :=
      (sublatticeBasis (S.gram_classCoordX₀ c) V).val
    obtain ⟨⟨-, q, hq_int, hq⟩, y₀, a₀, -, hy₀, hm⟩ :=
      (sublatticeBasis (S.gram_classCoordX₀ c) V).property
    obtain ⟨t, ht⟩ : ∃ t : Fin (finrank E V) → E, y₀ *ᵥ t = (x p - x p₀).col i :=
      hy₀.ge h_col
    let s : Fin (finrank E V) → 𝔸f E :=
      (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (a₀⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t))
    have hs : m *ᵥ s = (S.defectIdele ^ (𝔰.ϱ - i.val)).val •
        (((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) := by
      rw [show s = (S.defectIdele ^ (𝔰.ϱ - i.val)).val •
          (a₀⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t)) from rfl, mulVec_smul]
      refine congrArg ((S.defectIdele ^ (𝔰.ϱ - i.val)).val • ·) ?_
      rw [← ht, show m = finAdeleMatrix y₀ * a₀.val from hm, mulVec_mulVec, Matrix.mul_assoc,
        Units.mul_inv, Matrix.mul_one]
      funext k
      simp [finAdeleMatrix, (algebraMap E (𝔸f E)).map_mulVec]
    have hs_int : q *ᵥ S.classCoordX₀ c *ᵥ m *ᵥ s ∈ intVectors (Ô E) (Fin (finrank E V)) := by
      rw [hs]
      exact hq_int.mulVec h_lat
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hq, one_mulVec] at hs_int
    exact ⟨s, hs_int, hs⟩
  have h_index : (submoduleIndex (d • P) P : ℝ) = genIndex d.val ^ l :=
    submoduleIndex_smul_complementLattice hy h_rank hd_int
  have h_index_ne : submoduleIndex (d • P) P ≠ 0 := by
    exact_mod_cast h_index.trans_ne (pow_pos (genIndex_pos d) l).ne'
  have h_factor : ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) =
      ENNReal.ofReal ((submoduleIndex (d • P) P : ℝ) ^ card (Fin 𝔰.n)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring
    (fun p i ↦ (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i))
    h_index_ne h_mem fun D hD p₁ hp₁ h_congr ↦ ?_
  have h_join : ∀ p ∈ D, ∃ u' ∈ S.classUnipotent₀ c, framePartX₀ (u' * p.2) = x p₁ := by
    intro p hp
    have h_multiple (i : Fin (𝔰.ϱ + 1)) :
        (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (((↑) : E → 𝔸f E) ∘ (x p - x p₁).col i) ∈
          d • S.classLatticeX₀ c := by
      obtain ⟨v, hv, h_value⟩ : ∃ v ∈ P, d.val • v =
          (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) -
            (S.defectIdele ^ (𝔰.ϱ - i.val)).val • (((↑) : E → 𝔸f E) ∘ (x p₁ - x p₀).col i) :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr p hp p₁ hp₁ i)
      refine ⟨v, saturatedLattice_le _ _ hv, h_value.trans ?_⟩
      funext a; simp [mul_sub]
    have h_moved_cellRank (q : S.Classes × S.G E) (hq : q ∈ B) : S.HasCellRank j (u q * q.2) :=
      (h_cellRank q hq).mul_of_mem_classUnipotent₀ (hu q hq)
    have hZ₁ : S.frameProducts (u p₁ * p₁.2) = Z := hZ_moved p₁ (hD hp₁)
    have hZ_eq : S.frameProducts (u p * p.2) = S.frameProducts (u p₁ * p₁.2) :=
      (hZ_moved p (hD hp)).trans hZ₁.symm
    obtain ⟨v, hv, h_moved⟩ : ∃ v ∈ S.classUnipotent₀ c, framePartX₀ (v * (u p * p.2)) = x p₁ :=
      (h_moved_cellRank p₁ (hD hp₁)).exists_framePartX₀_mul_eq_of_sub_mem
        (h_moved_cellRank p (hD hp)) hZ_eq (by rw [hZ₁, hd]) (by rwa [hZ₁]) h_multiple
    exact ⟨v * u p, mul_mem hv (hu p (hD hp)), by rwa [mul_assoc]⟩
  choose! u' hu' h_eq using h_join
  exact (hB.mono hD).encard_le_of_framePartX₀_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hu' (fun p hp q hq ↦ (h_eq p hp).trans (h_eq q hq).symm) hd'

lemma IsFrameSet.encard_le_of_le_termLattice (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2)
    {d d' : (𝔸f E)ˣ}
    (hd : d.val = (S.defectIdele ^ (2 * ∑ b : Fin j, (𝔰.ϱ - b.val) + 𝔰.ϱ) *
      S.defectDen ^ (2 * 𝔰.ϱ)).val * ((S.M * leadingMinor Z j : E) : 𝔸f E))
    (hd' : d'.val = (S.defectIdele ^ (4 * ∑ b : Fin j, (𝔰.ϱ - b.val))).val *
      ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) *
        (ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
          (ENNReal.ofReal (S.b ^ (368 * 𝔰.n ^ 4 * numInfPlaces E)) *
            ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ))) := by
  have h_lift : ∀ p ∈ B, ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift p.2 y a w :=
    fun p hp ↦ exists_isLift (h_le_termLattice p hp)
  choose! w hw using h_lift
  let K : Submodule (Ô E) (Fin r → 𝔸f E) :=
    colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ
  have h_index : (submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 :=
    submoduleIndex_gram_eq_discriminant_sq hy h_le_classLattice
  have h_index_ne : submoduleIndex K (intVectors (Ô E) (Fin r)) ≠ 0 := by
    exact_mod_cast h_index.trans_ne
      (pow_pos (IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩) 2).ne'
  have h_factor :
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) =
        ENNReal.ofReal ((submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) ^ card (Fin 𝔰.ϱ)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring
    (fun p i ↦ ((diagonal fun b : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - b.val))⁻¹ : (𝔸f E)ˣ).val) *
      finAdeleMatrix (w p) * a.val) i)
    h_index_ne (fun p hp i ↦ (hw p hp).isIntMatrix i) fun D hD p₁ hp₁ h_congr ↦ ?_
  have h_join : ∀ p ∈ D, ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * p.2))ᴴ * y = -((S.M : E) • ((isotropicRows Z)ᴴ * w p₁)) := by
    intro p hp
    rw [← hZ p (hD hp)]
    exact (hw p (hD hp)).exists_conjTranspose_framePartX₀_mul_eq_neg hy h_le_classLattice
      (h_congr p₁ hp₁ p hp)
  choose! u hu h_eq using h_join
  exact (hB.mono hD).encard_le_of_conjTranspose_mul_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hp₁ hy h_rank hu
    (fun p hp ↦ (h_eq p hp).trans (h_eq p₁ hp₁).symm) hd hd'

private lemma IsFrameSet.encard_le_of_frameProducts_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B)
    (hZ : ∀ p ∈ B, S.frameProducts p.2 = S.frameProducts p₀.2) (hy : HasLeftInv y)
    (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ≤ S.discriminantBound)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ ((368 * 𝔰.n ^ 4 +
      2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  let N : ℝ := S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E)
  have h_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  have h_disc_sq : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 ≤ N := by
    grw [h_disc, discriminantBound, ← pow_mul]
    exact pow_le_pow_right₀ hb (by lia)
  have h_minor : leadingMinor (S.frameProducts p₀.2) j ≠ 0 :=
    (h_cellRank p₀ hp₀).leadingMinor_ne_zero
  have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
  let d : (𝔸f E)ˣ := S.defectIdele ^ (2 * ∑ b : Fin j, (𝔰.ϱ - b.val) + 𝔰.ϱ) *
    S.defectDen ^ (2 * 𝔰.ϱ) *
    principalIdele
      (Units.mk0 (S.M * leadingMinor (S.frameProducts p₀.2) j) (mul_ne_zero hM_ne h_minor))
  let d' : (𝔸f E)ˣ := S.defectIdele ^ (4 * ∑ b : Fin j, (𝔰.ϱ - b.val)) *
    principalIdele
      (Units.mk0 (S.frameModulus j (S.frameProducts p₀.2)) (S.frameModulus_ne_zero h_minor))
  have hd_pos : 0 < genIndex d.val := genIndex_pos d
  have hd'_pos : 0 < genIndex d'.val := genIndex_pos d'
  have hd_le : genIndex d.val ≤ N := (hB.near p₀ hp₀).genIndex_defect_M_mul_leadingMinor_le j
  have hd'_le : genIndex d'.val ≤ N := (hB.near p₀ hp₀).genIndex_defect_frameModulus_le
  grw [hB.encard_le_of_le_termLattice (d := d) (d' := d') h_cellRank hZ hy h_rank
    h_le_classLattice h_le_termLattice (hd := rfl) (hd' := rfl), h_disc_sq, hd_le, hd'_le]
  simp (disch := positivity) only [← ofReal_mul]
  simp only [N, ← pow_mul, ← pow_add]
  exact le_of_eq (by ring_nf)

theorem IsFrameSet.encard_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c) (h_disc : discriminant r L ≤ S.discriminantBound)
    (h_le_termLattice : ∀ p ∈ B, L ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  obtain ⟨y, a, hy, rfl⟩ : ∃ (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
      HasLeftInv y ∧ colLattice (Ô E) (finAdeleMatrix y * a.val) = L := hL
  choose! rankOf h_rankOf using h_cellRank
  have h_ranks : (Set.range fun p : B ↦ rankOf p).encard ≤
      ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) := by
    grw [Set.encard_le_card, ← varrho_add_two_le_b_pow, ofReal_natCast]
    simp
  let count : ℝ≥0∞ := ENNReal.ofReal (S.b ^ ((368 * 𝔰.n ^ 4 +
    2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E))
  have h_one_rank (j : Fin (𝔰.ϱ + 2)) (D : Set (S.Classes × S.G E)) (hD : D ⊆ B)
      (h_cellRank : ∀ p ∈ D, S.HasCellRank j p.2) :
      D.encard ≤ ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) * count := by
    refine encard_le_of_encard_range_le (fun p : D ↦ S.frameProducts p.val.2)
      (hB.mono hD).encard_range_frameProducts_le
      (R := fun p q ↦ S.frameProducts p.2 = S.frameProducts q.2) (fun _ _ h ↦ h) ?_
    intro C hC p₀ hp₀ hZ
    exact (hB.mono (hC.trans hD)).encard_le_of_frameProducts_eq
      (fun p hp ↦ h_cellRank p (hC hp)) hp₀ (fun p hp ↦ hZ p hp p₀ hp₀) hy h_rank
      h_le_classLattice h_disc fun p hp ↦ h_le_termLattice p (hD (hC hp))
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) *
          (ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) * count) := by
        refine encard_le_of_encard_range_le (fun p : B ↦ rankOf p) h_ranks
          (R := fun p q ↦ rankOf p = rankOf q) (fun _ _ h ↦ h) ?_
        intro D hD p₀ hp₀ h_same
        refine h_one_rank (rankOf p₀) D hD fun p hp ↦ ?_
        rw [← h_same p hp p₀ hp₀]
        exact h_rankOf p (hD hp)
    _ = ENNReal.ofReal (S.b ^ ((2 + 274 * 𝔰.n ^ 3 + (368 * 𝔰.n ^ 4 +
          2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ))) * numInfPlaces E)) := by
        simp (disch := positivity) only [count, ← ofReal_mul, ← pow_add]
        ring_nf
    _ ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) :=
        ofReal_le_ofReal (pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ (by lia)))

end Rounds

/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`, of level `M = p₀ p₁` (`S.M`) and size parameter `b = S.b`. Let `Λ` be the lattice of the
class `c`, `X₀` the anisotropic space (of dimension `𝔰.k`), `X` the isotropic space, `n` the length
of the frame and `f` the number of infinite places. Let `L ⊆ Λ ∩ X₀` be a lattice of rank `r`, with
`r + l = 𝔰.k`, and discriminant at most `b ^ (n³ f)`. Then at most `b ^ (2000 n⁶ (l + 1) f)` pairs
`p = (c', γ)` with `S.IsNearTermAt c t p` have `L ⊆ S.termLattice c c' γ`. The condition
`S.IsNearTermAt c t p` says three things. First, `γ` is a near term from `c'` to `c` and is the
representative picked in its double coset. Second, `γ` has some cell rank `j`: from the index `j`
on, the flags of the standard frame and of `γ`'s frame share vectors, and the leading minor of order
`j` of their matrix of products is nonzero. Third, `γ` has label `t`, the position of its reduction
in its coset of `S.reducedImage besselS`, the image in `S.ResidueGL` of the integral points of the
Bessel group. -/
theorem encard_setOf_isNearTermAt_and_le_termLattice_le {c : S.Classes} {r l : ℕ}
    (t : S.reducedImage besselS)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r L ≤ S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}.encard ≤
      ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  let B : Set (S.Classes × S.G E) :=
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}
  have h_near : ∀ p ∈ B, S.IsNear p.2 := by
    rintro p ⟨⟨⟨⟨h_near, -⟩, -⟩, -⟩, -⟩
    exact h_near
  have h_over : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := by
    rintro p ⟨⟨-, s, h_over, -⟩, -⟩
    exact ⟨s, h_over⟩
  have h_cellRank : ∀ p ∈ B, ∃ i : Fin (𝔰.ϱ + 2), S.HasCellRank i p.2 := by
    rintro p ⟨⟨⟨-, h_cellRank⟩, -⟩, -⟩
    exact h_cellRank
  -- Terms of one label are determined by their frames modulo moves.
  have h_frames : S.IsFrameSet c B :=
    ⟨h_near, h_over, fun p hp q hq u hu u' hu' ↦ hp.1.eq_of_frameImage_eq hu hu' hq.1⟩
  exact h_frames.encard_le h_cellRank h_rank hL h_le_classLattice h_disc fun p hp ↦ hp.2

end New.Filling
