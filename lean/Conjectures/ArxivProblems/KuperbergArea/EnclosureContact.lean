import Conjectures.ArxivProblems.KuperbergArea.Defs

open scoped Topology

namespace KuperbergArea

/-! ### Section 1: Quadrilateral Definitions, Convex Hull Characterization, and 2D Area -/

/-- Midpoint of side `i` (from `q i` to `q (i + 1)`) of a 4-vertex tuple. -/
noncomputable def quadMidpoint (q : Fin 4 → Pt) (i : Fin 4) : Pt :=
  (1 / 2 : ℝ) • (q i + q (i + 1))

/-- Twice the signed shoelace area of a 4-vertex tuple. -/
def quadArea2 (q : Fin 4 → Pt) : ℝ :=
  det2 (q 0) (q 1) + det2 (q 1) (q 2) + det2 (q 2) (q 3) + det2 (q 3) (q 0)

/-- Weak counterclockwise convexity condition on a 4-vertex tuple. -/
def IsWeakCCWQuad (q : Fin 4 → Pt) : Prop :=
  ∀ i : Fin 4, 0 ≤ det2 (q (i + 1) - q i) (q (i + 2) - q i)

/-- Strict counterclockwise convexity condition on a 4-vertex tuple. -/
def IsStrictCCWQuad (q : Fin 4 → Pt) : Prop :=
  ∀ i : Fin 4, 0 < det2 (q (i + 1) - q i) (q (i + 2) - q i)

/-- Cyclic index shift of a 4-vertex tuple. -/
def shiftQuad (q : Fin 4 → Pt) (k : Fin 4) : Fin 4 → Pt :=
  fun i => q (i + k)

/-- An optimal genuine quadrilateral enclosure of `K`. -/
def IsOptimalQuad (K : Set Pt) (q : Fin 4 → Pt) : Prop :=
  IsStrictCCWQuad q ∧ K ⊆ convexHull ℝ (Set.range q) ∧
    area (convexHull ℝ (Set.range q)) = qVal K

private lemma forall_fin_four {P : Fin 4 → Prop} : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩

private lemma det2_cyclic (a b c : Pt) : det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
  unfold det2
  simp
  ring

lemma quadArea2_eq_triangles (q : Fin 4 → Pt) :
    quadArea2 q = det2 (q 1 - q 0) (q 2 - q 0) + det2 (q 2 - q 0) (q 3 - q 0) := by
  unfold quadArea2 det2
  simp
  ring

lemma IsStrictCCWQuad.isWeak {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) : IsWeakCCWQuad q :=
  fun i => le_of_lt (hq i)

lemma IsStrictCCWQuad.quadArea2_pos {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) :
    0 < quadArea2 q := by
  rw [quadArea2_eq_triangles]
  have h0 : 0 < det2 (q 1 - q 0) (q 2 - q 0) := hq 0
  have h2 : 0 < det2 (q 3 - q 2) (q 0 - q 2) := hq 2
  have heq : det2 (q 2 - q 0) (q 3 - q 0) = det2 (q 3 - q 2) (q 0 - q 2) := by
    rw [det2_cyclic (q 0) (q 2) (q 3)]
  linarith

lemma shiftQuad_range (q : Fin 4 → Pt) (k : Fin 4) :
    Set.range (shiftQuad q k) = Set.range q := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + k, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i - k, by simp [shiftQuad]⟩

lemma shiftQuad_quadArea2 (q : Fin 4 → Pt) (k : Fin 4) :
    quadArea2 (shiftQuad q k) = quadArea2 q := by
  fin_cases k <;> simp [quadArea2, shiftQuad] <;> ring

lemma shiftQuad_isStrictCCW {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (k : Fin 4) :
    IsStrictCCWQuad (shiftQuad q k) := by
  intro i
  simpa [shiftQuad, add_assoc, add_comm, add_left_comm] using hq (i + k)

lemma IsStrictCCWQuad.edge_det_other_pos {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (i : Fin 4) :
    0 < det2 (q (i + 1) - q i) (q (i + 3) - q i) := by
  have h := hq (i + 3)
  have h1 : i + 3 + 1 = i := by
    fin_cases i <;> decide
  have h2 : i + 3 + 2 = i + 1 := by
    fin_cases i <;> decide
  rw [h1, h2] at h
  have heq : det2 (q (i + 1) - q i) (q (i + 3) - q i) =
      det2 (q i - q (i + 3)) (q (i + 1) - q (i + 3)) := by
    rw [det2_cyclic (q (i + 3)) (q i) (q (i + 1))]
  linarith

lemma IsStrictCCWQuad.edge_det_nonneg_of_vertex {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q)
    (i j : Fin 4) : 0 ≤ det2 (q (i + 1) - q i) (q j - q i) := by
  have hsub : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hsub with rfl | rfl | rfl | rfl
  · simp [det2]
  · simp [det2_self]
  · exact le_of_lt (hq i)
  · exact le_of_lt (hq.edge_det_other_pos i)

private lemma convex_halfPlane_det2 (u p0 : Pt) :
    Convex ℝ { p : Pt | 0 ≤ det2 u (p - p0) } := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ det2 u ((a • x + b • y) - p0)
  have hsub : (a • x + b • y) - p0 = a • (x - p0) + b • (y - p0) := by
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc a * x.1 + b * y.1 - p0.1 = a * x.1 + b * y.1 - (a + b) * p0.1 := by rw [hab, one_mul]
        _ = a * (x.1 - p0.1) + b * (y.1 - p0.1) := by ring
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc a * x.2 + b * y.2 - p0.2 = a * x.2 + b * y.2 - (a + b) * p0.2 := by rw [hab, one_mul]
        _ = a * (x.2 - p0.2) + b * (y.2 - p0.2) := by ring
  rw [hsub, det2_add_right, det2_smul_right, det2_smul_right]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma mem_convexHull_triangle_of_det2_nonneg {a b c p : Pt}
    (hpos : 0 < det2 (b - a) (c - a))
    (h1 : 0 ≤ det2 (b - a) (p - a))
    (h2 : 0 ≤ det2 (c - b) (p - b))
    (h3 : 0 ≤ det2 (a - c) (p - c)) :
    p ∈ convexHull ℝ ({a, b, c} : Set Pt) := by
  set D : ℝ := det2 (b - a) (c - a) with hD_def
  set wa : ℝ := det2 (c - b) (p - b) / D
  set wb : ℝ := det2 (a - c) (p - c) / D
  set wc : ℝ := det2 (b - a) (p - a) / D
  have hDne : D ≠ 0 := ne_of_gt hpos
  have hwa : 0 ≤ wa := div_nonneg h2 (le_of_lt hpos)
  have hwb : 0 ≤ wb := div_nonneg h3 (le_of_lt hpos)
  have hwc : 0 ≤ wc := div_nonneg h1 (le_of_lt hpos)
  have hsum : wa + wb + wc = 1 := by
    dsimp only [wa, wb, wc]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hDne, hD_def]
    unfold det2
    simp
    ring
  have hp : wa • a + wb • b + wc • c = p := by
    ext
    · dsimp only [wa, wb, wc]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hDne]
      rw [hD_def]
      unfold det2
      simp
      ring
    · dsimp only [wa, wb, wc]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hDne]
      rw [hD_def]
      unfold det2
      simp
      ring
  have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set Pt)) := convex_convexHull ℝ _
  by_cases hab : wa + wb = 0
  · have hwa0 : wa = 0 := by linarith
    have hwb0 : wb = 0 := by linarith
    have hwc1 : wc = 1 := by linarith
    rw [← hp, hwa0, hwb0, hwc1]
    simpa using hc_mem
  · have hab_pos : 0 < wa + wb := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hq_mem : (wa / (wa + wb)) • a + (wb / (wa + wb)) • b ∈
        convexHull ℝ ({a, b, c} : Set Pt) := by
      refine hconv ha_mem hb_mem (div_nonneg hwa (le_of_lt hab_pos))
        (div_nonneg hwb (le_of_lt hab_pos)) ?_
      field_simp [ne_of_gt hab_pos]
    have hfin := hconv hq_mem hc_mem (le_of_lt hab_pos) hwc (by linarith)
    have hcomb : (wa + wb) • ((wa / (wa + wb)) • a + (wb / (wa + wb)) • b) + wc • c = p := by
      rw [← hp]
      ext <;> simp <;> field_simp [ne_of_gt hab_pos]
    rwa [hcomb] at hfin

lemma convexHull_strictCCWQuad_eq_halfPlanes {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) :
    convexHull ℝ (Set.range q) =
      { p : Pt | ∀ i : Fin 4, 0 ≤ det2 (q (i + 1) - q i) (p - q i) } := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩ i
      exact hq.edge_det_nonneg_of_vertex i j
    · intro x hx y hy a b ha hb hab i
      exact convex_halfPlane_det2 (q (i + 1) - q i) (q i) (hx i) (hy i) ha hb hab
  · intro p hp
    by_cases hdiag : 0 ≤ det2 (q 2 - q 0) (p - q 0)
    · have hpos : 0 < det2 (q 2 - q 0) (q 3 - q 0) := by
        rw [det2_cyclic (q 0) (q 2) (q 3)]
        exact hq 2
      have hmem : p ∈ convexHull ℝ ({q 0, q 2, q 3} : Set Pt) :=
        mem_convexHull_triangle_of_det2_nonneg hpos hdiag (hp 2) (hp 3)
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact Set.mem_range_self _
    · have hpos : 0 < det2 (q 1 - q 0) (q 2 - q 0) := hq 0
      have h3 : 0 ≤ det2 (q 0 - q 2) (p - q 2) := by
        have heq : det2 (q 0 - q 2) (p - q 2) = -det2 (q 2 - q 0) (p - q 0) := by
          unfold det2; simp; ring
        linarith
      have hmem : p ∈ convexHull ℝ ({q 0, q 1, q 2} : Set Pt) :=
        mem_convexHull_triangle_of_det2_nonneg hpos (hp 0) (hp 1) h3
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact Set.mem_range_self _

private lemma area_nonneg (S : Set Pt) : 0 ≤ area S :=
  ENNReal.toReal_nonneg

private lemma qVal_le_area_of_subset {K : Set Pt} {q : Fin 4 → Pt}
    (hKq : K ⊆ convexHull ℝ (Set.range q)) :
    qVal K ≤ area (convexHull ℝ (Set.range q)) := by
  unfold qVal
  refine csInf_le ?_ ⟨q, hKq, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨q', _, rfl⟩
  exact area_nonneg _

/-- Linear map corresponding to `matMulPt M`. -/
private def matMulLin (M : Matrix (Fin 2) (Fin 2) ℝ) : Pt →ₗ[ℝ] Pt where
  toFun := matMulPt M
  map_add' := matMulPt_add M
  map_smul' := matMulPt_smul M

/-! ### Section 2: Exact Pivot Area Variation Formula (Equation (3.1)) and Lemma 3.2 -/

/-- First moving vertex of `Q(t, s)` along the edge `(-1, 0) - (-u, v)`. -/
noncomputable def pivotV0 (u v t : ℝ) : Pt :=
  (-1, 0) - (t / (2 * (v - (1 - u) * t))) • ((1 - u, v) : Pt)

/-- Second moving vertex of `Q(t, s)` at the intersection of the two tilted lines. -/
noncomputable def pivotV1 (t s : ℝ) : Pt :=
  ((s * (1 - t)) / (2 * (1 + s * t)), (t * (1 + s)) / (2 * (1 + s * t)))

/-- Third moving vertex of `Q(t, s)` along the edge `(0, 1) - (-u, v)`. -/
noncomputable def pivotV2 (u v s : ℝ) : Pt :=
  (0, 1) + (s / (2 * (u + (1 - v) * s))) • ((-u, v - 1) : Pt)

/-- Fixed fourth vertex of `Q(t, s)`. -/
def pivotV3 (u v : ℝ) : Pt := (-u, v)

/-- The 4-vertex quadrilateral `Q(t, s)` for Lemma 3.2. -/
noncomputable def pivotQuad (u v t s : ℝ) : Fin 4 → Pt :=
  ![pivotV0 u v t, pivotV1 t s, pivotV2 u v s, pivotV3 u v]

/-- Twice the signed shoelace area of `Q(t, s)`. -/
noncomputable def pivotArea2 (u v t s : ℝ) : ℝ :=
  quadArea2 (pivotQuad u v t s)

lemma pivotV0_on_line0 (u v t : ℝ) (hD : v - (1 - u) * t ≠ 0) :
    (pivotV0 u v t).2 = t * ((pivotV0 u v t).1 + 1 / 2) := by
  simp only [pivotV0, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  set D0 := v - (1 - u) * t with hD0
  have hD0' : 2 * D0 ≠ 0 := mul_ne_zero (by norm_num) hD
  field_simp [hD0, hD0']
  rw [hD0]
  ring

lemma pivotV0_on_edge3 (u v t : ℝ) :
    det2 (pivotV0 u v t - (-1, 0)) (pivotV3 u v - (-1, 0)) = 0 := by
  simp only [pivotV0, pivotV3, det2]
  simp
  ring

lemma pivotV1_on_line0 (t s : ℝ) (hD : 1 + s * t ≠ 0) :
    (pivotV1 t s).2 = t * ((pivotV1 t s).1 + 1 / 2) := by
  simp only [pivotV1]
  set D2 := 1 + s * t with hD2
  have hD2' : 2 * D2 ≠ 0 := mul_ne_zero (by norm_num) hD
  field_simp [hD2, hD2']
  rw [hD2]
  ring

lemma pivotV1_on_line1 (t s : ℝ) (hD : 1 + s * t ≠ 0) :
    (pivotV1 t s).1 = s * (1 / 2 - (pivotV1 t s).2) := by
  simp only [pivotV1]
  set D2 := 1 + s * t with hD2
  have hD2' : 2 * D2 ≠ 0 := mul_ne_zero (by norm_num) hD
  field_simp [hD2, hD2']
  rw [hD2]
  ring

lemma pivotV2_on_line1 (u v s : ℝ) (hD : u + (1 - v) * s ≠ 0) :
    (pivotV2 u v s).1 = s * (1 / 2 - (pivotV2 u v s).2) := by
  simp only [pivotV2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set D1 := u + (1 - v) * s with hD1
  have hD1' : 2 * D1 ≠ 0 := mul_ne_zero (by norm_num) hD
  field_simp [hD1, hD1']
  rw [hD1]
  ring

lemma pivotV2_on_edge2 (u v s : ℝ) :
    det2 (pivotV2 u v s - (0, 1)) (pivotV3 u v - (0, 1)) = 0 := by
  simp only [pivotV2, pivotV3, det2]
  simp
  ring

lemma pivotArea2_zero (u v : ℝ) : pivotArea2 u v 0 0 = u + v := by
  simp [pivotArea2, quadArea2, pivotQuad, pivotV0, pivotV1, pivotV2, pivotV3, det2]

lemma pivotQuad_zero_isStrictCCW {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : 1 < u + v) :
    IsStrictCCWQuad (pivotQuad u v 0 0) := by
  intro i
  fin_cases i <;>
    simp [pivotQuad, pivotV0, pivotV1, pivotV2, pivotV3, det2] <;>
    linarith

/-- Exact pivot area variation identity, equation (3.1) on p. 5. -/
theorem pivot_area_formula (u v t s : ℝ)
    (h0 : v - (1 - u) * t ≠ 0)
    (h1 : u + (1 - v) * s ≠ 0)
    (h2 : 1 + s * t ≠ 0) :
    4 * (pivotArea2 u v t s - pivotArea2 u v 0 0) =
      (1 - u) * t ^ 2 / (v - (1 - u) * t) +
      (1 - v) * s ^ 2 / (u + (1 - v) * s) -
      s * t * (2 + s - t) / (1 + s * t) := by
  rw [pivotArea2_zero]
  simp only [pivotArea2, quadArea2, pivotQuad, pivotV0, pivotV1, pivotV2, pivotV3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set D0 := v - (1 - u) * t with hD0
  set D1 := u + (1 - v) * s with hD1
  set D2 := 1 + s * t with hD2
  have h0' : 2 * D0 ≠ 0 := mul_ne_zero (by norm_num) h0
  have h1' : 2 * D1 ≠ 0 := mul_ne_zero (by norm_num) h1
  have h2' : 2 * D2 ≠ 0 := mul_ne_zero (by norm_num) h2
  field_simp [h0, h1, h2, h0', h1', h2']
  rw [hD0, hD1, hD2]
  ring

lemma pivot_area_s_zero (u v t : ℝ) (h0 : v - (1 - u) * t ≠ 0) :
    4 * (pivotArea2 u v t 0 - pivotArea2 u v 0 0) =
      (1 - u) * t ^ 2 / (v - (1 - u) * t) := by
  by_cases hu : u = 0
  · subst hu
    rw [pivotArea2_zero]
    simp only [pivotArea2, quadArea2, pivotQuad, pivotV0, pivotV1, pivotV2, pivotV3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    set D0 := v - (1 - 0) * t with hD0
    have h0' : 2 * D0 ≠ 0 := mul_ne_zero (by norm_num) h0
    field_simp [h0, h0']
    rw [hD0]
    ring
  · have h := pivot_area_formula u v t 0 h0 (by simpa using hu) (by norm_num)
    simpa using h

lemma pivot_area_u_eq_one (v t : ℝ) (hv : v ≠ 0) :
    pivotArea2 1 v t 0 = pivotArea2 1 v 0 0 := by
  have h := pivot_area_s_zero 1 v t (by simpa using hv)
  simp at h
  linarith

lemma pivot_tangent_sign_pos {u v : ℝ} (hv : 0 < v)
    (hmin : ∃ ε > 0, ∀ t, 0 < t → t < ε → pivotArea2 u v 0 0 ≤ pivotArea2 u v t 0) :
    u ≤ 1 := by
  rcases hmin with ⟨ε, hε, hle⟩
  set δ : ℝ := min ε (v / (|1 - u| + 1))
  have hδ : 0 < δ := lt_min hε (div_pos hv (by positivity))
  set t : ℝ := δ / 2 with ht_def
  have ht0 : 0 < t := half_pos hδ
  have htε : t < ε := lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
  have ht_bound : t < v / (|1 - u| + 1) :=
    lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
  have hDpos : 0 < v - (1 - u) * t := by
    have hmul : (|1 - u| + 1) * t < v := by
      have hpos : 0 < |1 - u| + 1 := by positivity
      rwa [lt_div_iff₀ hpos, mul_comm] at ht_bound
    have habs : (1 - u) * t ≤ |1 - u| * t :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt ht0)
    nlinarith
  have hform := pivot_area_s_zero u v t (ne_of_gt hDpos)
  have hnonneg : 0 ≤ (1 - u) * t ^ 2 / (v - (1 - u) * t) := by
    linarith [hle t ht0 htε]
  have hnum : 0 ≤ (1 - u) * t ^ 2 := by
    have := mul_nonneg hnonneg (le_of_lt hDpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hDpos)] at this
  have h1u : 0 ≤ 1 - u := nonneg_of_mul_nonneg_left hnum (sq_pos_of_pos ht0)
  linarith

lemma pivot_tangent_sign_neg {u v : ℝ} (hv : 0 < v)
    (hmin : ∃ ε > 0, ∀ t, -ε < t → t < 0 → pivotArea2 u v 0 0 ≤ pivotArea2 u v t 0) :
    u ≤ 1 := by
  rcases hmin with ⟨ε, hε, hle⟩
  set δ : ℝ := min ε (v / (|1 - u| + 1))
  have hδ : 0 < δ := lt_min hε (div_pos hv (by positivity))
  set t : ℝ := -(δ / 2) with ht_def
  have ht0 : t < 0 := neg_lt_zero.mpr (half_pos hδ)
  have htε : -ε < t := by
    have h1 : δ / 2 < ε := lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
    rw [ht_def]
    linarith
  have ht_bound : -t < v / (|1 - u| + 1) := by
    have h1 : δ / 2 < v / (|1 - u| + 1) := lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
    rw [ht_def]
    linarith
  have hDpos : 0 < v - (1 - u) * t := by
    have hmul : (|1 - u| + 1) * (-t) < v := by
      have hpos : 0 < |1 - u| + 1 := by positivity
      rwa [lt_div_iff₀ hpos, mul_comm] at ht_bound
    have habs : (1 - u) * t ≤ |1 - u| * (-t) := by
      have : (1 - u) * t ≤ |(1 - u) * t| := le_abs_self _
      rw [abs_mul, abs_of_neg ht0] at this
      exact this
    nlinarith
  have hform := pivot_area_s_zero u v t (ne_of_gt hDpos)
  have hnonneg : 0 ≤ (1 - u) * t ^ 2 / (v - (1 - u) * t) := by
    linarith [hle t htε ht0]
  have hnum : 0 ≤ (1 - u) * t ^ 2 := by
    have := mul_nonneg hnonneg (le_of_lt hDpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hDpos)] at this
  have h1u : 0 ≤ 1 - u := nonneg_of_mul_nonneg_left hnum (sq_pos_of_neg ht0)
  linarith

theorem pivot_tangent_sign {u v : ℝ} (hv : 0 < v)
    (hmin : (∃ ε > 0, ∀ t, 0 < t → t < ε → pivotArea2 u v 0 0 ≤ pivotArea2 u v t 0) ∨
      (∃ ε > 0, ∀ t, -ε < t → t < 0 → pivotArea2 u v 0 0 ≤ pivotArea2 u v t 0)) :
    u ≤ 1 := by
  rcases hmin with hpos | hneg
  · exact pivot_tangent_sign_pos hv hpos
  · exact pivot_tangent_sign_neg hv hneg

lemma pivot_same_sense_tendsto (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Filter.Tendsto
      (fun t => 4 * (pivotArea2 u v t t - pivotArea2 u v 0 0) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ))
      (nhds ((u + v) * (1 - u - v) / (u * v))) := by
  have hd1 : v - (1 - u) * (0 : ℝ) ≠ 0 := by simpa using ne_of_gt hv
  have hd2 : u + (1 - v) * (0 : ℝ) ≠ 0 := by simpa using ne_of_gt hu
  have hd3 : (1 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hc1 : ContinuousAt (fun t : ℝ => (1 - u) / (v - (1 - u) * t)) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => 1 - u) (g := fun t : ℝ => v - (1 - u) * t)
      continuousAt_const
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd1
  have hc2 : ContinuousAt (fun t : ℝ => (1 - v) / (u + (1 - v) * t)) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => 1 - v) (g := fun t : ℝ => u + (1 - v) * t)
      continuousAt_const
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hd2
  have hc3 : ContinuousAt (fun t : ℝ => (2 : ℝ) / (1 + t ^ 2)) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => (2 : ℝ)) (g := fun t : ℝ => 1 + t ^ 2)
      continuousAt_const
      (continuousAt_const.add (continuousAt_id.pow 2)) hd3
  have hg_cont : ContinuousAt
      (fun t : ℝ => (1 - u) / (v - (1 - u) * t) + (1 - v) / (u + (1 - v) * t) - 2 / (1 + t ^ 2))
      0 := (hc1.add hc2).sub hc3
  have hg0 : (1 - u) / (v - (1 - u) * 0) + (1 - v) / (u + (1 - v) * 0) - 2 / (1 + 0 ^ 2) =
      (u + v) * (1 - u - v) / (u * v) := by
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    field_simp [hu0, hv0]
    ring
  have hg_tendsto : Filter.Tendsto
      (fun t : ℝ => (1 - u) / (v - (1 - u) * t) + (1 - v) / (u + (1 - v) * t) - 2 / (1 + t ^ 2))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds ((u + v) * (1 - u - v) / (u * v))) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hg_tendsto.congr' ?_
  have h1 : ∀ᶠ t in nhds (0 : ℝ), v - (1 - u) * t ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => v - (1 - u) * t) 0 :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact hc.eventually_ne (by simpa using ne_of_gt hv)
  have h2 : ∀ᶠ t in nhds (0 : ℝ), u + (1 - v) * t ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => u + (1 - v) * t) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact hc.eventually_ne (by simpa using ne_of_gt hu)
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), t ≠ 0 :=
    self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, h3] with t ht1 ht2 ht0
  have hsq : 1 + t * t ≠ 0 := by nlinarith
  have hform := pivot_area_formula u v t t ht1 ht2 hsq
  rw [hform]
  have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hsq' : 1 + t ^ 2 ≠ 0 := by nlinarith
  field_simp [ht1, ht2, hsq, hsq', ht2_ne]
  ring

lemma pivot_same_sense_eventually_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : 1 < u + v) :
    ∃ δ > 0, ∀ t, 0 < |t| → |t| < δ → pivotArea2 u v t t < pivotArea2 u v 0 0 := by
  have hlim := pivot_same_sense_tendsto u v hu hv
  have hneg : (u + v) * (1 - u - v) / (u * v) < 0 := by
    refine div_neg_of_neg_of_pos ?_ (mul_pos hu hv)
    nlinarith
  have hev : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ),
      4 * (pivotArea2 u v t t - pivotArea2 u v 0 0) / t ^ 2 < 0 :=
    hlim.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun t htpos htlt => ?_⟩
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq] using htlt
  have hne : t ∈ ({0}ᶜ : Set ℝ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro ht0
    simp [ht0] at htpos
  have hlt := h hdist hne
  have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero hne
  have hmul : 4 * (pivotArea2 u v t t - pivotArea2 u v 0 0) < 0 := by
    have := mul_neg_of_neg_of_pos hlt htsq
    rwa [div_mul_cancel₀ _ (ne_of_gt htsq)] at this
  linarith

theorem no_adjacent_same_sense_pivot_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : 1 < u + v) :
    ¬ ∃ ε > 0, ∀ t, 0 < t → t < ε → pivotArea2 u v 0 0 ≤ pivotArea2 u v t t := by
  rintro ⟨ε, hε, hle⟩
  rcases pivot_same_sense_eventually_lt hu hv huv with ⟨δ, hδ, hlt⟩
  set t := min ε δ / 2
  have htpos : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_left _ _)
  have htδ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
  have h1 := hle t htpos htε
  have h2 := hlt t (by simpa [abs_of_pos htpos] using htpos) (by simpa [abs_of_pos htpos] using htδ)
  linarith

theorem no_adjacent_same_sense_pivot_neg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : 1 < u + v) :
    ¬ ∃ ε > 0, ∀ t, -ε < t → t < 0 → pivotArea2 u v 0 0 ≤ pivotArea2 u v t t := by
  rintro ⟨ε, hε, hle⟩
  rcases pivot_same_sense_eventually_lt hu hv huv with ⟨δ, hδ, hlt⟩
  set t := -(min ε δ / 2) with ht_def
  have htneg : t < 0 := neg_lt_zero.mpr (half_pos (lt_min hε hδ))
  have htε : -ε < t := by
    have h1 : min ε δ / 2 < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_left _ _)
    rw [ht_def]
    linarith
  have htδ : |t| < δ := by
    rw [abs_of_neg htneg, ht_def]
    have h1 : min ε δ / 2 < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
    linarith
  have h1 := hle t htε htneg
  have h2 := hlt t (abs_pos.mpr (ne_of_lt htneg)) htδ
  linarith

theorem no_adjacent_same_sense_pivot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : 1 < u + v) :
    ¬ ((∃ ε > 0, ∀ t, 0 < t → t < ε → pivotArea2 u v 0 0 ≤ pivotArea2 u v t t) ∨
      (∃ ε > 0, ∀ t, -ε < t → t < 0 → pivotArea2 u v 0 0 ≤ pivotArea2 u v t t)) := by
  rintro (hpos | hneg)
  · exact no_adjacent_same_sense_pivot_pos hu hv huv hpos
  · exact no_adjacent_same_sense_pivot_neg hu hv huv hneg

lemma continuousAt_pivotV0 (u v : ℝ) (hv : v ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => pivotV0 u v p.1) (0, 0) := by
  unfold pivotV0
  have hd : 2 * (v - (1 - u) * (0 : ℝ)) ≠ 0 := by
    have : 2 * v ≠ 0 := mul_ne_zero (by norm_num) hv
    simpa using this
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / (2 * (v - (1 - u) * p.1))) (0, 0) :=
    ContinuousAt.div (f := fun p : ℝ × ℝ => p.1)
      (g := fun p : ℝ × ℝ => 2 * (v - (1 - u) * p.1))
      continuousAt_fst
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)))
      hd
  exact continuousAt_const.sub (hc.smul continuousAt_const)

lemma continuousAt_pivotV1 :
    ContinuousAt (fun p : ℝ × ℝ => pivotV1 p.1 p.2) (0, 0) := by
  unfold pivotV1
  have hd : 2 * (1 + (0 : ℝ) * (0 : ℝ)) ≠ 0 := by norm_num
  have h1 : ContinuousAt (fun p : ℝ × ℝ => p.2 * (1 - p.1) / (2 * (1 + p.2 * p.1))) (0, 0) :=
    ContinuousAt.div (f := fun p : ℝ × ℝ => p.2 * (1 - p.1))
      (g := fun p : ℝ × ℝ => 2 * (1 + p.2 * p.1))
      (continuousAt_snd.mul (continuousAt_const.sub continuousAt_fst))
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)))
      hd
  have h2 : ContinuousAt (fun p : ℝ × ℝ => p.1 * (1 + p.2) / (2 * (1 + p.2 * p.1))) (0, 0) :=
    ContinuousAt.div (f := fun p : ℝ × ℝ => p.1 * (1 + p.2))
      (g := fun p : ℝ × ℝ => 2 * (1 + p.2 * p.1))
      (continuousAt_fst.mul (continuousAt_const.add continuousAt_snd))
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)))
      hd
  exact h1.prodMk h2

lemma continuousAt_pivotV2 (u v : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => pivotV2 u v p.2) (0, 0) := by
  unfold pivotV2
  have hd : 2 * (u + (1 - v) * (0 : ℝ)) ≠ 0 := by
    have : 2 * u ≠ 0 := mul_ne_zero (by norm_num) hu
    simpa using this
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.2 / (2 * (u + (1 - v) * p.2))) (0, 0) :=
    ContinuousAt.div (f := fun p : ℝ × ℝ => p.2)
      (g := fun p : ℝ × ℝ => 2 * (u + (1 - v) * p.2))
      continuousAt_snd
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)))
      hd
  exact continuousAt_const.add (hc.smul continuousAt_const)

lemma continuousAt_det2_comp {α : Type*} [TopologicalSpace α] {f g : α → Pt} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => det2 (f a) (g a)) x := by
  unfold det2
  exact ((continuous_fst.continuousAt.comp hf).mul (continuous_snd.continuousAt.comp hg)).sub
    ((continuous_snd.continuousAt.comp hf).mul (continuous_fst.continuousAt.comp hg))

lemma pivotQuad_hull_eq_of_pos {u v t s : ℝ}
    (h0' : v - (1 - u) * t ≠ 0) (h1' : u + (1 - v) * s ≠ 0) (h2' : 1 + s * t ≠ 0)
    (hccw : IsStrictCCWQuad (pivotQuad u v t s))
    (hdx : 0 < (pivotV1 t s).1 - (pivotV0 u v t).1)
    (hdy : 0 < (pivotV2 u v s).2 - (pivotV1 t s).2)
    (hc2 : 0 < 1 - s / (2 * (u + (1 - v) * s)))
    (hc3 : 0 < 1 + t / (2 * (v - (1 - u) * t))) :
    convexHull ℝ (Set.range (pivotQuad u v t s)) =
      { p : Pt | t * (p.1 + 1 / 2) ≤ p.2 ∧ p.1 ≤ s * (1 / 2 - p.2) ∧
        0 ≤ det2 (pivotV3 u v - (0, 1)) (p - (0, 1)) ∧
        0 ≤ det2 ((-1, 0) - pivotV3 u v) (p - pivotV3 u v) } := by
  rw [convexHull_strictCCWQuad_eq_halfPlanes hccw]
  ext p
  change (∀ i : Fin 4, 0 ≤ det2 (pivotQuad u v t s (i + 1) - pivotQuad u v t s i)
    (p - pivotQuad u v t s i)) ↔ _
  rw [forall_fin_four]
  have hdet0 : det2 (pivotV1 t s - pivotV0 u v t) (p - pivotV0 u v t) =
      ((pivotV1 t s).1 - (pivotV0 u v t).1) * (p.2 - t * (p.1 + 1 / 2)) := by
    have hy0 := pivotV0_on_line0 u v t h0'
    have hy1 := pivotV1_on_line0 t s h2'
    unfold det2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hy0, hy1]
    ring
  have hdet1 : det2 (pivotV2 u v s - pivotV1 t s) (p - pivotV1 t s) =
      ((pivotV2 u v s).2 - (pivotV1 t s).2) * (s * (1 / 2 - p.2) - p.1) := by
    have hx1 := pivotV1_on_line1 t s h2'
    have hx2 := pivotV2_on_line1 u v s h1'
    unfold det2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hx1, hx2]
    ring
  have hdet2 : det2 (pivotV3 u v - pivotV2 u v s) (p - pivotV2 u v s) =
      (1 - s / (2 * (u + (1 - v) * s))) * det2 (pivotV3 u v - (0, 1)) (p - (0, 1)) := by
    unfold pivotV2 pivotV3 det2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hdet3 : det2 (pivotV0 u v t - pivotV3 u v) (p - pivotV3 u v) =
      (1 + t / (2 * (v - (1 - u) * t))) * det2 ((-1, 0) - pivotV3 u v) (p - pivotV3 u v) := by
    unfold pivotV0 pivotV3 det2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hiff0 : 0 ≤ det2 (pivotV1 t s - pivotV0 u v t) (p - pivotV0 u v t) ↔
      t * (p.1 + 1 / 2) ≤ p.2 := by
    rw [hdet0, mul_nonneg_iff_of_pos_left hdx]
    exact sub_nonneg
  have hiff1 : 0 ≤ det2 (pivotV2 u v s - pivotV1 t s) (p - pivotV1 t s) ↔
      p.1 ≤ s * (1 / 2 - p.2) := by
    rw [hdet1, mul_nonneg_iff_of_pos_left hdy]
    exact sub_nonneg
  have hiff2 : 0 ≤ det2 (pivotV3 u v - pivotV2 u v s) (p - pivotV2 u v s) ↔
      0 ≤ det2 (pivotV3 u v - (0, 1)) (p - (0, 1)) :=
    by rw [hdet2, mul_nonneg_iff_of_pos_left hc2]
  have hiff3 : 0 ≤ det2 (pivotV0 u v t - pivotV3 u v) (p - pivotV3 u v) ↔
      0 ≤ det2 ((-1, 0) - pivotV3 u v) (p - pivotV3 u v) :=
    by rw [hdet3, mul_nonneg_iff_of_pos_left hc3]
  have hq0 : pivotQuad u v t s 0 = pivotV0 u v t := rfl
  have hq1 : pivotQuad u v t s 1 = pivotV1 t s := rfl
  have hq2 : pivotQuad u v t s 2 = pivotV2 u v s := rfl
  have hq3 : pivotQuad u v t s 3 = pivotV3 u v := rfl
  have hfin : (0 : Fin 4) + 1 = 1 ∧ (1 : Fin 4) + 1 = 2 ∧
      (2 : Fin 4) + 1 = 3 ∧ (3 : Fin 4) + 1 = 0 := by decide
  rw [hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2, hq0, hq1, hq2, hq3]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨hiff0.mp a, hiff1.mp b, hiff2.mp c, hiff3.mp d⟩,
    fun ⟨a, b, c, d⟩ => ⟨hiff0.mpr a, hiff1.mpr b, hiff2.mpr c, hiff3.mpr d⟩⟩

lemma pivotQuad_eventually_strictCCW_and_hull {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : 1 < u + v) :
    ∃ δ > 0, ∀ t s, |t| < δ → |s| < δ →
      v - (1 - u) * t ≠ 0 ∧ u + (1 - v) * s ≠ 0 ∧ 1 + s * t ≠ 0 ∧
      IsStrictCCWQuad (pivotQuad u v t s) ∧
      convexHull ℝ (Set.range (pivotQuad u v t s)) =
        { p : Pt | t * (p.1 + 1 / 2) ≤ p.2 ∧ p.1 ≤ s * (1 / 2 - p.2) ∧
          0 ≤ det2 (pivotV3 u v - (0, 1)) (p - (0, 1)) ∧
          0 ≤ det2 ((-1, 0) - pivotV3 u v) (p - pivotV3 u v) } := by
  have hcV0 := continuousAt_pivotV0 u v (ne_of_gt hv)
  have hcV1 := continuousAt_pivotV1
  have hcV2 := continuousAt_pivotV2 u v (ne_of_gt hu)
  have hcQ : ∀ i : Fin 4, ContinuousAt (fun p : ℝ × ℝ => pivotQuad u v p.1 p.2 i) (0, 0) := by
    intro i
    fin_cases i
    · exact hcV0
    · exact hcV1
    · exact hcV2
    · exact continuousAt_const
  have hD0 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < v - (1 - u) * p.1 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)).eventually
      (lt_mem_nhds (by simpa using hv))
  have hD1 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < u + (1 - v) * p.2 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)).eventually
      (lt_mem_nhds (by simpa using hu))
  have hD2 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < 1 + p.2 * p.1 := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => 1 + p.2 * p.1) (0, 0) :=
      continuousAt_const.add (continuousAt_snd.mul continuousAt_fst)
    exact hc.eventually (lt_mem_nhds (by norm_num))
  have hCCW : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), IsStrictCCWQuad (pivotQuad u v p.1 p.2) := by
    unfold IsStrictCCWQuad
    rw [Filter.eventually_all]
    intro i
    exact (continuousAt_det2_comp ((hcQ (i + 1)).sub (hcQ i))
      ((hcQ (i + 2)).sub (hcQ i))).eventually (lt_mem_nhds (pivotQuad_zero_isStrictCCW hu hv huv i))
  have he0 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < (pivotV1 p.1 p.2).1 - (pivotV0 u v p.1).1 :=
    ((continuous_fst.continuousAt.comp hcV1).sub (continuous_fst.continuousAt.comp hcV0)).eventually
      (lt_mem_nhds (by simp [pivotV0, pivotV1]))
  have he1 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < (pivotV2 u v p.2).2 - (pivotV1 p.1 p.2).2 :=
    ((continuous_snd.continuousAt.comp hcV2).sub (continuous_snd.continuousAt.comp hcV1)).eventually
      (lt_mem_nhds (by simp [pivotV1, pivotV2]))
  have he2 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < 1 - p.2 / (2 * (u + (1 - v) * p.2)) := by
    have hd : 2 * (u + (1 - v) * (0 : ℝ)) ≠ 0 := by
      have : 2 * u ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hu)
      simpa using this
    exact (continuousAt_const.sub
      (ContinuousAt.div (f := fun p : ℝ × ℝ => p.2)
        (g := fun p : ℝ × ℝ => 2 * (u + (1 - v) * p.2))
        continuousAt_snd
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)))
        hd)).eventually (lt_mem_nhds (by norm_num))
  have he3 : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), 0 < 1 + p.1 / (2 * (v - (1 - u) * p.1)) := by
    have hd : 2 * (v - (1 - u) * (0 : ℝ)) ≠ 0 := by
      have : 2 * v ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hv)
      simpa using this
    exact (continuousAt_const.add
      (ContinuousAt.div (f := fun p : ℝ × ℝ => p.1)
        (g := fun p : ℝ × ℝ => 2 * (v - (1 - u) * p.1))
        continuousAt_fst
        (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)))
        hd)).eventually (lt_mem_nhds (by norm_num))
  have hall := hD0.and (hD1.and (hD2.and (hCCW.and (he0.and (he1.and (he2.and he3))))))
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun t s ht hs => ?_⟩
  have hdist : dist (t, s) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using ht, by simpa [Real.dist_eq] using hs⟩
  rcases h hdist with ⟨h0, h1, h2, hccw, hdx, hdy, hc2, hc3⟩
  exact ⟨ne_of_gt h0, ne_of_gt h1, ne_of_gt h2, hccw,
    pivotQuad_hull_eq_of_pos (ne_of_gt h0) (ne_of_gt h1) (ne_of_gt h2) hccw hdx hdy hc2 hc3⟩

/-- Side `i` of `q` can pivot in the specified sense (`ccw = true` for CCW, `false` for CW)
about its midpoint while keeping `K` in the inner half-plane. -/
def CanPivotSide (K : Set Pt) (q : Fin 4 → Pt) (i : Fin 4) (ccw : Bool) : Prop :=
  ∃ ε > 0, ∀ θ : ℝ, (if ccw then 0 < θ ∧ θ < ε else -ε < θ ∧ θ < 0) →
    ∀ p ∈ K, 0 ≤ det2 ((q (i + 1) - q i) + θ • rot90 (q (i + 1) - q i)) (p - quadMidpoint q i)

/-- Orientation-preserving affine map sending `(-1, 0), (0, 0), (0, 1)` to `q 0, q 1, q 2`. -/
def quadAffineMap (q : Fin 4 → Pt) (p : Pt) : Pt :=
  q 1 + p.1 • (q 1 - q 0) + p.2 • (q 2 - q 1)

lemma quadAffineMap_det2 (q : Fin 4 → Pt) (a b c : Pt) :
    det2 (quadAffineMap q b - quadAffineMap q a) (quadAffineMap q c - quadAffineMap q a) =
      det2 (q 1 - q 0) (q 2 - q 0) * det2 (b - a) (c - a) := by
  unfold quadAffineMap det2
  simp
  ring

lemma quadAffineMap_quadArea2 (q r : Fin 4 → Pt) :
    quadArea2 (quadAffineMap q ∘ r) = det2 (q 1 - q 0) (q 2 - q 0) * quadArea2 r := by
  rw [quadArea2_eq_triangles, quadArea2_eq_triangles]
  simp only [Function.comp_apply]
  rw [quadAffineMap_det2, quadAffineMap_det2]
  ring

lemma quadAffineMap_isStrictCCW {q r : Fin 4 → Pt} (hq : IsStrictCCWQuad q)
    (hr : IsStrictCCWQuad r) : IsStrictCCWQuad (quadAffineMap q ∘ r) := by
  intro i
  simp only [Function.comp_apply]
  rw [quadAffineMap_det2]
  exact mul_pos (hq 0) (hr i)

lemma quadAffineMap_image_convexHull (q : Fin 4 → Pt) (S : Set Pt) :
    quadAffineMap q '' convexHull ℝ S = convexHull ℝ (quadAffineMap q '' S) := by
  let f : Pt →ᵃ[ℝ] Pt :=
    { toFun := quadAffineMap q
      linear := matMulLin !![(q 1 - q 0).1, (q 2 - q 1).1; (q 1 - q 0).2, (q 2 - q 1).2]
      map_vadd' := by
        intro p v
        ext <;> simp [quadAffineMap, matMulLin, matMulPt] <;> ring }
  exact AffineMap.image_convexHull f S

/-- Canonical parameters `(u, v)` of a strictly CCW quadrilateral `q`. -/
noncomputable def quadParamU (q : Fin 4 → Pt) : ℝ :=
  det2 (q 2 - q 1) (q 3 - q 1) / det2 (q 1 - q 0) (q 2 - q 0)

noncomputable def quadParamV (q : Fin 4 → Pt) : ℝ :=
  det2 (q 1 - q 0) (q 3 - q 0) / det2 (q 1 - q 0) (q 2 - q 0)

lemma quadParamU_pos {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) : 0 < quadParamU q :=
  div_pos (hq 1) (hq 0)

lemma quadParamV_pos {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) : 0 < quadParamV q :=
  div_pos (hq.edge_det_other_pos 0) (hq 0)

lemma quadParam_sum_gt_one {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) :
    1 < quadParamU q + quadParamV q := by
  unfold quadParamU quadParamV
  have hD : 0 < det2 (q 1 - q 0) (q 2 - q 0) := hq 0
  rw [← add_div, one_lt_div hD]
  have h2 : 0 < det2 (q 3 - q 2) (q 0 - q 2) := hq 2
  have hid : det2 (q 2 - q 1) (q 3 - q 1) + det2 (q 1 - q 0) (q 3 - q 0) -
      det2 (q 1 - q 0) (q 2 - q 0) = det2 (q 3 - q 2) (q 0 - q 2) := by
    unfold det2; simp; ring
  linarith

lemma quadAffineMap_pivotQuad_zero {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) :
    quadAffineMap q ∘ pivotQuad (quadParamU q) (quadParamV q) 0 0 = q := by
  set D := det2 (q 1 - q 0) (q 2 - q 0) with hD_def
  have hDne : D ≠ 0 := ne_of_gt (hq 0)
  funext i
  fin_cases i
  · simp [quadAffineMap, pivotQuad, pivotV0]
  · simp [quadAffineMap, pivotQuad, pivotV1]
  · simp [quadAffineMap, pivotQuad, pivotV2]
  · change quadAffineMap q (pivotV3 (quadParamU q) (quadParamV q)) = q 3
    ext
    · simp only [quadAffineMap, pivotV3, quadParamU, quadParamV,
        Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, ← hD_def]
      field_simp [hDne]
      rw [hD_def]
      unfold det2; simp; ring
    · simp only [quadAffineMap, pivotV3, quadParamU, quadParamV,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, ← hD_def]
      field_simp [hDne]
      rw [hD_def]
      unfold det2; simp; ring

/-- Inverse of `quadAffineMap q` for a strictly CCW quadrilateral `q`. -/
noncomputable def quadAffineInv (q : Fin 4 → Pt) (p : Pt) : Pt :=
  (det2 (p - q 1) (q 2 - q 1) / det2 (q 1 - q 0) (q 2 - q 0),
   det2 (q 1 - q 0) (p - q 1) / det2 (q 1 - q 0) (q 2 - q 0))

lemma quadAffineMap_inv {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (p : Pt) :
    quadAffineMap q (quadAffineInv q p) = p := by
  set D := det2 (q 1 - q 0) (q 2 - q 0) with hD_def
  have hDne : D ≠ 0 := ne_of_gt (hq 0)
  ext
  · simp only [quadAffineMap, quadAffineInv, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
      smul_eq_mul, ← hD_def]
    field_simp [hDne]
    rw [hD_def]
    unfold det2; simp; ring
  · simp only [quadAffineMap, quadAffineInv, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
      smul_eq_mul, ← hD_def]
    field_simp [hDne]
    rw [hD_def]
    unfold det2; simp; ring

lemma quadAffineInv_map {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (p : Pt) :
    quadAffineInv q (quadAffineMap q p) = p := by
  set D := det2 (q 1 - q 0) (q 2 - q 0) with hD_def
  have hDne : D ≠ 0 := ne_of_gt (hq 0)
  ext
  · simp only [quadAffineMap, quadAffineInv, ← hD_def]
    field_simp [hDne]
    rw [hD_def]
    unfold det2; simp; ring
  · simp only [quadAffineMap, quadAffineInv, ← hD_def]
    field_simp [hDne]
    rw [hD_def]
    unfold det2; simp; ring

lemma canPivotSide0_to_canonical {K : Set Pt} {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q)
    {ccw : Bool} (hpiv : CanPivotSide K q 0 ccw) :
    ∃ ε > 0, ∀ t : ℝ, (if ccw then 0 < t ∧ t < ε else -ε < t ∧ t < 0) →
      ∀ p ∈ K, t * ((quadAffineInv q p).1 + 1 / 2) ≤ (quadAffineInv q p).2 := by
  rcases hpiv with ⟨ε, hε, hK⟩
  set e0 := q 1 - q 0
  set e1 := q 2 - q 1
  set Δ := det2 e0 e1
  set L0 := dot2 e0 e0
  set c0 := dot2 e0 e1
  have hΔ : 0 < Δ := by
    have heq : Δ = det2 (q 1 - q 0) (q 2 - q 0) := by
      dsimp only [Δ, e0, e1]; unfold det2; simp; ring
    rw [heq]; exact hq 0
  have hL0 : 0 < L0 := by
    have hne : e0 ≠ 0 := by
      intro h0
      have hΔ0 : Δ = 0 := by dsimp only [Δ]; rw [h0]; simp [det2]
      linarith
    dsimp only [L0]; unfold dot2
    by_contra hle
    push Not at hle
    have h1 : e0.1 = 0 := by nlinarith
    have h2 : e0.2 = 0 := by nlinarith
    exact hne (Prod.ext h1 h2)
  set α : ℝ := c0 / L0
  set β : ℝ := Δ / L0
  have hβ : 0 < β := div_pos hΔ hL0
  have h1 : ∀ᶠ t : ℝ in nhds 0, 0 < 1 + α * t := by
    have hc : ContinuousAt (fun t : ℝ => 1 + α * t) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact hc.eventually (lt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ t : ℝ in nhds 0, |(β * t) / (1 + α * t)| < ε := by
    have hc : ContinuousAt (fun t : ℝ => |(β * t) / (1 + α * t)|) 0 :=
      continuous_abs.continuousAt.comp
        (ContinuousAt.div (f := fun t : ℝ => β * t) (g := fun t : ℝ => 1 + α * t)
          (continuousAt_const.mul continuousAt_id)
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by norm_num))
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  have hall := h1.and h2
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun t ht p hpK => ?_⟩
  have ht_abs : dist t 0 < δ := by
    cases ccw
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht
      rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]
      linarith
    · simp only [↓reduceIte] at ht
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
  rcases hδ_prop ht_abs with ⟨hden_pos, hθ_abs⟩
  set θ := (β * t) / (1 + α * t)
  have hθ_cond : if ccw then 0 < θ ∧ θ < ε else -ε < θ ∧ θ < 0 := by
    cases ccw
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      have hθneg : θ < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ ht.2) hden_pos
      exact ⟨by linarith [neg_lt_of_abs_lt hθ_abs], hθneg⟩
    · simp only [↓reduceIte] at ht ⊢
      have hθpos : 0 < θ := div_pos (mul_pos hβ ht.1) hden_pos
      exact ⟨hθpos, lt_of_abs_lt hθ_abs⟩
  have hdet := hK θ hθ_cond p hpK
  have hdecomp : e0 + t • e1 = (1 + α * t) • (e0 + θ • rot90 e0) := by
    have hL0ne : L0 ≠ 0 := ne_of_gt hL0
    have hdenne : 1 + α * t ≠ 0 := ne_of_gt hden_pos
    have hmul : (1 + α * t) * θ = β * t := mul_div_cancel₀ _ hdenne
    have hvec : e1 = α • e0 + β • rot90 e0 := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, rot90, α, β]
        field_simp [hL0ne]
        dsimp only [L0, c0, Δ]; unfold dot2 det2; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, rot90, α, β]
        field_simp [hL0ne]
        dsimp only [L0, c0, Δ]; unfold dot2 det2; ring
    conv_lhs => rw [hvec]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc e0.1 + t * (α * e0.1 + β * (rot90 e0).1)
          = (1 + α * t) * e0.1 + (β * t) * (rot90 e0).1 := by ring
        _ = (1 + α * t) * e0.1 + ((1 + α * t) * θ) * (rot90 e0).1 := by rw [← hmul]
        _ = (1 + α * t) * (e0.1 + θ * (rot90 e0).1) := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc e0.2 + t * (α * e0.2 + β * (rot90 e0).2)
          = (1 + α * t) * e0.2 + (β * t) * (rot90 e0).2 := by ring
        _ = (1 + α * t) * e0.2 + ((1 + α * t) * θ) * (rot90 e0).2 := by rw [← hmul]
        _ = (1 + α * t) * (e0.2 + θ * (rot90 e0).2) := by ring
  have hdet' : 0 ≤ det2 (e0 + t • e1) (p - quadMidpoint q 0) := by
    rw [hdecomp, det2_smul_left]
    exact mul_nonneg (le_of_lt hden_pos) hdet
  have hmid : quadMidpoint q 0 = quadAffineMap q (-1 / 2, 0) := by
    ext <;> simp [quadMidpoint, quadAffineMap] <;> ring
  have he_eq : e0 + t • e1 = quadAffineMap q (1 / 2, t) - quadAffineMap q (-1 / 2, 0) := by
    ext <;> simp [quadAffineMap, e0, e1] <;> ring
  have hinv_eq : det2 (e0 + t • e1) (p - quadMidpoint q 0) =
      det2 (q 1 - q 0) (q 2 - q 0) * ((quadAffineInv q p).2 - t * ((quadAffineInv q p).1 + 1 / 2)) := by
    rw [hmid, he_eq]
    conv_lhs => rw [← quadAffineMap_inv hq p]
    rw [quadAffineMap_det2]
    congr 1
    unfold det2
    simp
    ring
  rw [hinv_eq] at hdet'
  have hsub : 0 ≤ (quadAffineInv q p).2 - t * ((quadAffineInv q p).1 + 1 / 2) :=
    nonneg_of_mul_nonneg_right hdet' (hq 0)
  linarith

lemma canPivotSide1_to_canonical {K : Set Pt} {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q)
    {ccw : Bool} (hpiv : CanPivotSide K q 1 ccw) :
    ∃ ε > 0, ∀ s : ℝ, (if ccw then 0 < s ∧ s < ε else -ε < s ∧ s < 0) →
      ∀ p ∈ K, (quadAffineInv q p).1 ≤ s * (1 / 2 - (quadAffineInv q p).2) := by
  rcases hpiv with ⟨ε, hε, hK⟩
  set e0 := q 1 - q 0
  set e1 := q 2 - q 1
  set Δ := det2 e0 e1
  set L1 := dot2 e1 e1
  set c1 := dot2 e1 e0
  have hΔ : 0 < Δ := by
    have heq : Δ = det2 (q 1 - q 0) (q 2 - q 0) := by
      dsimp only [Δ, e0, e1]; unfold det2; simp; ring
    rw [heq]; exact hq 0
  have hL1 : 0 < L1 := by
    have hne : e1 ≠ 0 := by
      intro h0
      have hΔ0 : Δ = 0 := by dsimp only [Δ]; rw [h0]; simp [det2]
      linarith
    dsimp only [L1]; unfold dot2
    by_contra hle
    push Not at hle
    have h1 : e1.1 = 0 := by nlinarith
    have h2 : e1.2 = 0 := by nlinarith
    exact hne (Prod.ext h1 h2)
  set α : ℝ := c1 / L1
  set β : ℝ := Δ / L1
  have hβ : 0 < β := div_pos hΔ hL1
  have h1 : ∀ᶠ s : ℝ in nhds 0, 0 < 1 - α * s := by
    have hc : ContinuousAt (fun s : ℝ => 1 - α * s) 0 :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact hc.eventually (lt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ s : ℝ in nhds 0, |(β * s) / (1 - α * s)| < ε := by
    have hc : ContinuousAt (fun s : ℝ => |(β * s) / (1 - α * s)|) 0 :=
      continuous_abs.continuousAt.comp
        (ContinuousAt.div (f := fun s : ℝ => β * s) (g := fun s : ℝ => 1 - α * s)
          (continuousAt_const.mul continuousAt_id)
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by norm_num))
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  have hall := h1.and h2
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun s hs p hpK => ?_⟩
  have hs_abs : dist s 0 < δ := by
    cases ccw
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      rw [Real.dist_eq, sub_zero, abs_of_neg hs.2]
      linarith
    · simp only [↓reduceIte] at hs
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2
  rcases hδ_prop hs_abs with ⟨hden_pos, hθ_abs⟩
  set θ := (β * s) / (1 - α * s)
  have hθ_cond : if ccw then 0 < θ ∧ θ < ε else -ε < θ ∧ θ < 0 := by
    cases ccw
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hθneg : θ < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hs.2) hden_pos
      exact ⟨by linarith [neg_lt_of_abs_lt hθ_abs], hθneg⟩
    · simp only [↓reduceIte] at hs ⊢
      have hθpos : 0 < θ := div_pos (mul_pos hβ hs.1) hden_pos
      exact ⟨hθpos, lt_of_abs_lt hθ_abs⟩
  have hdet := hK θ hθ_cond p hpK
  have hdecomp : e1 - s • e0 = (1 - α * s) • (e1 + θ • rot90 e1) := by
    have hL1ne : L1 ≠ 0 := ne_of_gt hL1
    have hdenne : 1 - α * s ≠ 0 := ne_of_gt hden_pos
    have hmul : (1 - α * s) * θ = β * s := mul_div_cancel₀ _ hdenne
    have hvec : e0 = α • e1 - β • rot90 e1 := by
      ext
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, rot90, α, β]
        field_simp [hL1ne]
        dsimp only [L1, c1, Δ]; unfold dot2 det2; ring
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, rot90, α, β]
        field_simp [hL1ne]
        dsimp only [L1, c1, Δ]; unfold dot2 det2; ring
    conv_lhs => rw [hvec]
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc e1.1 - s * (α * e1.1 - β * (rot90 e1).1)
          = (1 - α * s) * e1.1 + (β * s) * (rot90 e1).1 := by ring
        _ = (1 - α * s) * e1.1 + ((1 - α * s) * θ) * (rot90 e1).1 := by rw [← hmul]
        _ = (1 - α * s) * (e1.1 + θ * (rot90 e1).1) := by ring
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc e1.2 - s * (α * e1.2 - β * (rot90 e1).2)
          = (1 - α * s) * e1.2 + (β * s) * (rot90 e1).2 := by ring
        _ = (1 - α * s) * e1.2 + ((1 - α * s) * θ) * (rot90 e1).2 := by rw [← hmul]
        _ = (1 - α * s) * (e1.2 + θ * (rot90 e1).2) := by ring
  have hdet' : 0 ≤ det2 (e1 - s • e0) (p - quadMidpoint q 1) := by
    rw [hdecomp, det2_smul_left]
    exact mul_nonneg (le_of_lt hden_pos) hdet
  have hmid : quadMidpoint q 1 = quadAffineMap q (0, 1 / 2) := by
    ext <;> simp [quadMidpoint, quadAffineMap] <;> ring
  have he_eq : e1 - s • e0 = quadAffineMap q (-s, 3 / 2) - quadAffineMap q (0, 1 / 2) := by
    ext <;> simp [quadAffineMap, e0, e1] <;> ring
  have hinv_eq : det2 (e1 - s • e0) (p - quadMidpoint q 1) =
      det2 (q 1 - q 0) (q 2 - q 0) * (s * (1 / 2 - (quadAffineInv q p).2) - (quadAffineInv q p).1) := by
    rw [hmid, he_eq]
    conv_lhs => rw [← quadAffineMap_inv hq p]
    rw [quadAffineMap_det2]
    congr 1
    unfold det2
    simp
    ring
  rw [hinv_eq] at hdet'
  have hsub : 0 ≤ s * (1 / 2 - (quadAffineInv q p).2) - (quadAffineInv q p).1 :=
    nonneg_of_mul_nonneg_right hdet' (hq 0)
  linarith

private lemma quadParamU_sub_one_mul_det {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (i : Fin 4) :
    det2 (q i - q (i + 3)) (q (i + 2) - q (i + 1)) =
      (quadParamU (shiftQuad q i) - 1) *
        det2 (shiftQuad q i 1 - shiftQuad q i 0) (shiftQuad q i 2 - shiftQuad q i 0) := by
  set q' := shiftQuad q i
  have hD : 0 < det2 (q' 1 - q' 0) (q' 2 - q' 0) := shiftQuad_isStrictCCW hq i 0
  have h1 : q i - q (i + 3) = q' 0 - q' 3 := by simp [q', shiftQuad, add_comm]
  have h2 : q (i + 2) - q (i + 1) = q' 2 - q' 1 := by simp [q', shiftQuad, add_comm]
  rw [h1, h2, sub_mul, one_mul]
  unfold quadParamU
  rw [div_mul_cancel₀ _ (ne_of_gt hD)]
  unfold det2; simp; ring

private lemma quadArea2_eq_pivot_zero {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (i : Fin 4) :
    quadArea2 q =
      det2 (shiftQuad q i 1 - shiftQuad q i 0) (shiftQuad q i 2 - shiftQuad q i 0) *
        pivotArea2 (quadParamU (shiftQuad q i)) (quadParamV (shiftQuad q i)) 0 0 := by
  set q' := shiftQuad q i
  have hq' : IsStrictCCWQuad q' := shiftQuad_isStrictCCW hq i
  rw [← shiftQuad_quadArea2 q i]
  change quadArea2 q' = _
  conv_lhs => rw [← quadAffineMap_pivotQuad_zero hq']
  rw [quadAffineMap_quadArea2]
  rfl

private lemma pivot_area_le_of_optimal {K : Set Pt} {q : Fin 4 → Pt}
    (harea : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2)
    (hq : IsOptimalQuad K q) (i : Fin 4) {t s : ℝ}
    (hccw : IsStrictCCWQuad (pivotQuad (quadParamU (shiftQuad q i)) (quadParamV (shiftQuad q i)) t s))
    (hsub : ∀ p ∈ K, quadAffineInv (shiftQuad q i) p ∈
      convexHull ℝ (Set.range (pivotQuad (quadParamU (shiftQuad q i)) (quadParamV (shiftQuad q i)) t s))) :
    pivotArea2 (quadParamU (shiftQuad q i)) (quadParamV (shiftQuad q i)) 0 0 ≤
      pivotArea2 (quadParamU (shiftQuad q i)) (quadParamV (shiftQuad q i)) t s := by
  set q' := shiftQuad q i
  have hq' : IsStrictCCWQuad q' := shiftQuad_isStrictCCW hq.1 i
  have hD : 0 < det2 (q' 1 - q' 0) (q' 2 - q' 0) := hq' 0
  set u := quadParamU q'
  set v := quadParamV q'
  have hKsub : K ⊆ convexHull ℝ (Set.range (quadAffineMap q' ∘ pivotQuad u v t s)) := by
    rw [Set.range_comp, ← quadAffineMap_image_convexHull]
    exact fun p hpK => ⟨quadAffineInv q' p, hsub p hpK, quadAffineMap_inv hq' p⟩
  have hq_t : IsStrictCCWQuad (quadAffineMap q' ∘ pivotQuad u v t s) :=
    quadAffineMap_isStrictCCW hq' hccw
  have hle : qVal K ≤ area (convexHull ℝ (Set.range (quadAffineMap q' ∘ pivotQuad u v t s))) :=
    qVal_le_area_of_subset hKsub
  rw [← hq.2.2, harea q hq.1, harea _ hq_t, quadAffineMap_quadArea2,
    quadArea2_eq_pivot_zero hq.1 i] at hle
  change det2 (q' 1 - q' 0) (q' 2 - q' 0) * pivotArea2 u v 0 0 / 2 ≤
      det2 (q' 1 - q' 0) (q' 2 - q' 0) * pivotArea2 u v t s / 2 at hle
  exact le_of_mul_le_mul_left (by linarith) hD

/-- Geometric Lemma 3.2 (part 1): if side `i` of a genuine optimal quadrilateral can pivot,
then `[T_-, T_+] ≤ 0`. -/
theorem lemma_3_2_pivot_tangent_sign {K : Set Pt} {q : Fin 4 → Pt}
    (harea : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2)
    (hq : IsOptimalQuad K q) (i : Fin 4) (ccw : Bool) (hpiv : CanPivotSide K q i ccw) :
    det2 (q i - q (i + 3)) (q (i + 2) - q (i + 1)) ≤ 0 := by
  set q' := shiftQuad q i
  have hq' : IsStrictCCWQuad q' := shiftQuad_isStrictCCW hq.1 i
  have hKq' : K ⊆ convexHull ℝ (Set.range q') := by simpa [q', shiftQuad_range] using hq.2.1
  have hpiv' : CanPivotSide K q' 0 ccw := by
    rcases hpiv with ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun θ hθ p hp => by simpa [q', shiftQuad, quadMidpoint, add_comm] using h θ hθ p hp⟩
  set u := quadParamU q'
  set v := quadParamV q'
  have hu : 0 < u := quadParamU_pos hq'
  have hv : 0 < v := quadParamV_pos hq'
  have huv : 1 < u + v := quadParam_sum_gt_one hq'
  rcases pivotQuad_eventually_strictCCW_and_hull hu hv huv with ⟨δ1, hδ1, hgeom⟩
  rcases canPivotSide0_to_canonical hq' hpiv' with ⟨δ2, hδ2, hcan⟩
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hbase_mem : ∀ p ∈ K,
      quadAffineInv q' p ∈ convexHull ℝ (Set.range (pivotQuad u v 0 0)) := by
    intro p hpK
    have hpQ : p ∈ convexHull ℝ (Set.range q') := hKq' hpK
    rw [← quadAffineMap_pivotQuad_zero hq', Set.range_comp, ← quadAffineMap_image_convexHull] at hpQ
    rcases hpQ with ⟨y, hy, rfl⟩
    rwa [quadAffineInv_map hq']
  have hmin_t : ∀ t, (if ccw then 0 < t ∧ t < δ else -δ < t ∧ t < 0) →
      pivotArea2 u v 0 0 ≤ pivotArea2 u v t 0 := by
    intro t ht
    have ht1 : |t| < δ1 := by
      cases ccw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht
        rw [abs_of_neg ht.2]; exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      · simp only [↓reduceIte] at ht
        rw [abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht2 : if ccw then 0 < t ∧ t < δ2 else -δ2 < t ∧ t < 0 := by
      cases ccw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1, ht.2⟩
      · simp only [↓reduceIte] at ht ⊢
        exact ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    rcases hgeom t 0 ht1 (by simpa using hδ1) with ⟨_, _, _, hccw_t, hhull_t⟩
    rcases hgeom 0 0 (by simpa using hδ1) (by simpa using hδ1) with ⟨_, _, _, _, hhull_0⟩
    refine pivot_area_le_of_optimal harea hq i hccw_t fun p hpK => ?_
    rw [hhull_t]
    have hp0 := hbase_mem p hpK
    rw [hhull_0] at hp0
    exact ⟨hcan t ht2 p hpK, hp0.2.1, hp0.2.2.1, hp0.2.2.2⟩
  have hu_le : u ≤ 1 := by
    cases ccw
    · exact pivot_tangent_sign_neg hv ⟨δ, hδ, fun t h1 h2 => hmin_t t (by simp [h1, h2])⟩
    · exact pivot_tangent_sign_pos hv ⟨δ, hδ, fun t h1 h2 => hmin_t t (by simp [h1, h2])⟩
  rw [quadParamU_sub_one_mul_det hq.1 i]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (hq' 0))

/-- Geometric Lemma 3.2 (part 2, equality case): when `[T_-, T_+] = 0`, pivoting side `i`
about its midpoint preserves the quadrilateral area for all small rotations. -/
theorem lemma_3_2_pivot_area_const {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (i : Fin 4)
    (hdet0 : det2 (q i - q (i + 3)) (q (i + 2) - q (i + 1)) = 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      let q' := shiftQuad q i
      let qt := quadAffineMap q' ∘ pivotQuad (quadParamU q') (quadParamV q') t 0
      IsStrictCCWQuad qt ∧ quadArea2 qt = quadArea2 q := by
  set q' := shiftQuad q i
  have hq' : IsStrictCCWQuad q' := shiftQuad_isStrictCCW hq i
  set u := quadParamU q'
  set v := quadParamV q'
  have hu : 0 < u := quadParamU_pos hq'
  have hv : 0 < v := quadParamV_pos hq'
  have huv : 1 < u + v := quadParam_sum_gt_one hq'
  have hu1 : u = 1 := by
    rw [quadParamU_sub_one_mul_det hq i] at hdet0
    rcases mul_eq_zero.mp hdet0 with h | h
    · linarith
    · exact absurd h (ne_of_gt (hq' 0))
  rcases pivotQuad_eventually_strictCCW_and_hull hu hv huv with ⟨δ, hδ, hgeom⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rcases hgeom t 0 ht (by simpa using hδ) with ⟨_, _, _, hccw_t, _⟩
  refine ⟨quadAffineMap_isStrictCCW hq' hccw_t, ?_⟩
  rw [quadAffineMap_quadArea2, quadArea2_eq_pivot_zero hq i]
  change det2 (q' 1 - q' 0) (q' 2 - q' 0) * pivotArea2 u v t 0 =
    det2 (q' 1 - q' 0) (q' 2 - q' 0) * pivotArea2 u v 0 0
  rw [hu1, pivot_area_u_eq_one v t (ne_of_gt hv)]

/-- Geometric Lemma 3.2 (part 3): two adjacent sides of a genuine optimal quadrilateral
cannot pivot in the same sense. -/
theorem lemma_3_2_no_adjacent_same_sense_pivot {K : Set Pt} {q : Fin 4 → Pt}
    (harea : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2)
    (hq : IsOptimalQuad K q) (i : Fin 4) (ccw : Bool) :
    ¬ (CanPivotSide K q i ccw ∧ CanPivotSide K q (i + 1) ccw) := by
  rintro ⟨hpiv0, hpiv1⟩
  set q' := shiftQuad q i
  have hq' : IsStrictCCWQuad q' := shiftQuad_isStrictCCW hq.1 i
  have hKq' : K ⊆ convexHull ℝ (Set.range q') := by simpa [q', shiftQuad_range] using hq.2.1
  have hpiv0' : CanPivotSide K q' 0 ccw := by
    rcases hpiv0 with ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun θ hθ p hp => by simpa [q', shiftQuad, quadMidpoint, add_comm] using h θ hθ p hp⟩
  have hpiv1' : CanPivotSide K q' 1 ccw := by
    rcases hpiv1 with ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun θ hθ p hp => ?_⟩
    have h12 : (1 : Fin 4) + 1 + i = i + 1 + 1 := by fin_cases i <;> decide
    have h2 : (2 : Fin 4) + i = i + 1 + 1 := by fin_cases i <;> decide
    have h1 : (1 : Fin 4) + i = i + 1 := by fin_cases i <;> decide
    simpa [q', shiftQuad, quadMidpoint, h12, h2, h1] using h θ hθ p hp
  set u := quadParamU q'
  set v := quadParamV q'
  have hu : 0 < u := quadParamU_pos hq'
  have hv : 0 < v := quadParamV_pos hq'
  have huv : 1 < u + v := quadParam_sum_gt_one hq'
  rcases pivotQuad_eventually_strictCCW_and_hull hu hv huv with ⟨δ1, hδ1, hgeom⟩
  rcases canPivotSide0_to_canonical hq' hpiv0' with ⟨δ2, hδ2, hcan0⟩
  rcases canPivotSide1_to_canonical hq' hpiv1' with ⟨δ3, hδ3, hcan1⟩
  set δ := min δ1 (min δ2 δ3)
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  have hbase_mem : ∀ p ∈ K,
      quadAffineInv q' p ∈ convexHull ℝ (Set.range (pivotQuad u v 0 0)) := by
    intro p hpK
    have hpQ : p ∈ convexHull ℝ (Set.range q') := hKq' hpK
    rw [← quadAffineMap_pivotQuad_zero hq', Set.range_comp, ← quadAffineMap_image_convexHull] at hpQ
    rcases hpQ with ⟨y, hy, rfl⟩
    rwa [quadAffineInv_map hq']
  have hmin_t : ∀ t, (if ccw then 0 < t ∧ t < δ else -δ < t ∧ t < 0) →
      pivotArea2 u v 0 0 ≤ pivotArea2 u v t t := by
    intro t ht
    have ht1 : |t| < δ1 := by
      cases ccw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht
        rw [abs_of_neg ht.2]; exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      · simp only [↓reduceIte] at ht
        rw [abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht2 : if ccw then 0 < t ∧ t < δ2 else -δ2 < t ∧ t < 0 := by
      have hle2 : δ ≤ δ2 := le_trans (min_le_right _ _) (min_le_left _ _)
      cases ccw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢; exact ⟨by linarith, ht.2⟩
      · simp only [↓reduceIte] at ht ⊢; exact ⟨ht.1, lt_of_lt_of_le ht.2 hle2⟩
    have ht3 : if ccw then 0 < t ∧ t < δ3 else -δ3 < t ∧ t < 0 := by
      have hle3 : δ ≤ δ3 := le_trans (min_le_right _ _) (min_le_right _ _)
      cases ccw
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢; exact ⟨by linarith, ht.2⟩
      · simp only [↓reduceIte] at ht ⊢; exact ⟨ht.1, lt_of_lt_of_le ht.2 hle3⟩
    rcases hgeom t t ht1 ht1 with ⟨_, _, _, hccw_t, hhull_t⟩
    rcases hgeom 0 0 (by simpa using hδ1) (by simpa using hδ1) with ⟨_, _, _, _, hhull_0⟩
    refine pivot_area_le_of_optimal harea hq i hccw_t fun p hpK => ?_
    rw [hhull_t]
    have hp0 := hbase_mem p hpK
    rw [hhull_0] at hp0
    exact ⟨hcan0 t ht2 p hpK, hcan1 t ht3 p hpK, hp0.2.2.1, hp0.2.2.2⟩
  cases ccw
  · exact no_adjacent_same_sense_pivot_neg hu hv huv
      ⟨δ, hδ, fun t h1 h2 => hmin_t t (by simp [h1, h2])⟩
  · exact no_adjacent_same_sense_pivot_pos hu hv huv
      ⟨δ, hδ, fun t h1 h2 => hmin_t t (by simp [h1, h2])⟩

/-! ### Section 3: Midpoint Pivot Contradiction (Lemma 3.1 Part 1, p. 5) -/

/-- Moving vertex 0 when side 0 on `[0, 1] × {0}` is tilted to `y = t * (x - r)`. -/
noncomputable def tiltV0 (c d r t : ℝ) : Pt :=
  (-r * t / (d - c * t)) • ((c, d) : Pt)

/-- Moving vertex 1 when side 0 on `[0, 1] × {0}` is tilted to `y = t * (x - r)`. -/
noncomputable def tiltV1 (a b r t : ℝ) : Pt :=
  (1, 0) + ((1 - r) * t / (b - (a - 1) * t)) • ((a - 1, b) : Pt)

/-- Tilted 4-vertex quadrilateral around `(r, 0)` on side 0. -/
noncomputable def tiltQuad (a b c d r t : ℝ) : Fin 4 → Pt :=
  ![tiltV0 c d r t, tiltV1 a b r t, (a, b), (c, d)]

lemma tiltV0_on_line (c d r t : ℝ) (hD : d - c * t ≠ 0) :
    (tiltV0 c d r t).2 = t * ((tiltV0 c d r t).1 - r) := by
  simp only [tiltV0, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  set D := d - c * t with hD_def
  field_simp [hD]
  rw [hD_def]
  ring

lemma tiltV1_on_line (a b r t : ℝ) (hD : b - (a - 1) * t ≠ 0) :
    (tiltV1 a b r t).2 = t * ((tiltV1 a b r t).1 - r) := by
  simp only [tiltV1, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  set D := b - (a - 1) * t with hD_def
  field_simp [hD]
  rw [hD_def]
  ring

lemma tiltQuad_zero_eq (a b c d r : ℝ) :
    tiltQuad a b c d r 0 = ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] := by
  funext i
  fin_cases i <;> ext <;> simp [tiltQuad, tiltV0, tiltV1]

lemma tiltQuad_area2_sub (a b c d r t : ℝ) (hd : d - c * t ≠ 0) (hb : b - (a - 1) * t ≠ 0) :
    quadArea2 (tiltQuad a b c d r t) - quadArea2 (tiltQuad a b c d r 0) =
      t * (r * d / (d - c * t) - (1 - r) * b / (b - (a - 1) * t) -
        r * (1 - r) * t * (b * c - d * (a - 1)) / ((d - c * t) * (b - (a - 1) * t))) := by
  simp only [quadArea2, tiltQuad, tiltV0, tiltV1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set D1 := d - c * t with hD1
  set D2 := b - (a - 1) * t with hD2
  have hprod : D1 * D2 ≠ 0 := mul_ne_zero hd hb
  field_simp [hd, hb, hprod]
  rw [hD1, hD2]
  ring

/-- Exact area derivative when tilting `[0, 1] × {0}` around `(r, 0)`:
`(A(t) - A(0)) / t → r^2 / 2 - (1 - r)^2 / 2 = r - 1 / 2`. -/
theorem tiltQuad_area_deriv (a b c d r : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    Filter.Tendsto
      (fun t => (quadArea2 (tiltQuad a b c d r t) - quadArea2 (tiltQuad a b c d r 0)) / (2 * t))
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (r ^ 2 / 2 - (1 - r) ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t =>
    (r * d / (d - c * t) - (1 - r) * b / (b - (a - 1) * t) -
      r * (1 - r) * t * (b * c - d * (a - 1)) / ((d - c * t) * (b - (a - 1) * t))) / 2
  have hd0 : d - c * (0 : ℝ) ≠ 0 := by simpa using hd
  have hb0 : b - (a - 1) * (0 : ℝ) ≠ 0 := by simpa using hb
  have hprod0 : (d - c * (0 : ℝ)) * (b - (a - 1) * (0 : ℝ)) ≠ 0 := mul_ne_zero hd0 hb0
  have hc1 : ContinuousAt (fun t : ℝ => r * d / (d - c * t)) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => r * d) (g := fun t : ℝ => d - c * t)
      continuousAt_const (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd0
  have hc2 : ContinuousAt (fun t : ℝ => (1 - r) * b / (b - (a - 1) * t)) 0 :=
    ContinuousAt.div (f := fun _ : ℝ => (1 - r) * b) (g := fun t : ℝ => b - (a - 1) * t)
      continuousAt_const (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hb0
  have hc3 : ContinuousAt (fun t : ℝ =>
      r * (1 - r) * t * (b * c - d * (a - 1)) / ((d - c * t) * (b - (a - 1) * t))) 0 :=
    ContinuousAt.div
      (f := fun t : ℝ => r * (1 - r) * t * (b * c - d * (a - 1)))
      (g := fun t : ℝ => (d - c * t) * (b - (a - 1) * t))
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
      hprod0
  have hg_cont : ContinuousAt g 0 := ((hc1.sub hc2).sub hc3).div_const 2
  have hg0 : g 0 = r ^ 2 / 2 - (1 - r) ^ 2 / 2 := by
    dsimp only [g]
    field_simp [hb, hd]
    ring
  have hg_tendsto : Filter.Tendsto g (nhdsWithin 0 ({0}ᶜ)) (nhds (r ^ 2 / 2 - (1 - r) ^ 2 / 2)) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hg_tendsto.congr' ?_
  have h1 : ∀ᶠ t in nhds (0 : ℝ), d - c * t ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne hd0
  have h2 : ∀ᶠ t in nhds (0 : ℝ), b - (a - 1) * t ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne hb0
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, h3] with t ht1 ht2 ht0
  rw [tiltQuad_area2_sub a b c d r t ht1 ht2]
  dsimp only [g]
  field_simp [ht0]

lemma tiltQuad_hull_eq_of_pos {a b c d r t : ℝ}
    (hd_ne : d - c * t ≠ 0) (hb_ne : b - (a - 1) * t ≠ 0)
    (hccw_t : IsStrictCCWQuad (tiltQuad a b c d r t))
    (hdx_pos : 0 < (tiltV1 a b r t).1 - (tiltV0 c d r t).1)
    (hc1_pos : 0 < 1 - (1 - r) * t / (b - (a - 1) * t))
    (hc3_pos : 0 < 1 + r * t / (d - c * t)) :
    convexHull ℝ (Set.range (tiltQuad a b c d r t)) =
      { p : Pt | t * (p.1 - r) ≤ p.2 ∧
        0 ≤ det2 ((a, b) - (1, 0)) (p - (1, 0)) ∧
        0 ≤ det2 ((c, d) - (a, b)) (p - (a, b)) ∧
        0 ≤ det2 ((0, 0) - (c, d)) (p - (c, d)) } := by
  rw [convexHull_strictCCWQuad_eq_halfPlanes hccw_t]
  ext p
  change (∀ i : Fin 4, 0 ≤ det2 (tiltQuad a b c d r t (i + 1) - tiltQuad a b c d r t i)
    (p - tiltQuad a b c d r t i)) ↔ _
  rw [forall_fin_four]
  have hfin : (0 : Fin 4) + 1 = 1 ∧ (1 : Fin 4) + 1 = 2 ∧
      (2 : Fin 4) + 1 = 3 ∧ (3 : Fin 4) + 1 = 0 := by decide
  have hq0 : tiltQuad a b c d r t 0 = tiltV0 c d r t := rfl
  have hq1 : tiltQuad a b c d r t 1 = tiltV1 a b r t := rfl
  have hq2 : tiltQuad a b c d r t 2 = (a, b) := rfl
  have hq3 : tiltQuad a b c d r t 3 = (c, d) := rfl
  rw [hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2, hq0, hq1, hq2, hq3]
  have hdet0 : det2 (tiltV1 a b r t - tiltV0 c d r t) (p - tiltV0 c d r t) =
      ((tiltV1 a b r t).1 - (tiltV0 c d r t).1) * (p.2 - t * (p.1 - r)) := by
    have hy0 := tiltV0_on_line c d r t hd_ne
    have hy1 := tiltV1_on_line a b r t hb_ne
    unfold det2
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hy0, hy1]
    ring
  have hdet1 : det2 ((a, b) - tiltV1 a b r t) (p - tiltV1 a b r t) =
      (1 - (1 - r) * t / (b - (a - 1) * t)) * det2 ((a, b) - (1, 0)) (p - (1, 0)) := by
    unfold tiltV1 det2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hdet3 : det2 (tiltV0 c d r t - (c, d)) (p - (c, d)) =
      (1 + r * t / (d - c * t)) * det2 ((0, 0) - (c, d)) (p - (c, d)) := by
    unfold tiltV0 det2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hiff0 : 0 ≤ det2 (tiltV1 a b r t - tiltV0 c d r t) (p - tiltV0 c d r t) ↔
      t * (p.1 - r) ≤ p.2 := by
    rw [hdet0, mul_nonneg_iff_of_pos_left hdx_pos]
    exact sub_nonneg
  have hiff1 : 0 ≤ det2 ((a, b) - tiltV1 a b r t) (p - tiltV1 a b r t) ↔
      0 ≤ det2 ((a, b) - (1, 0)) (p - (1, 0)) :=
    by rw [hdet1, mul_nonneg_iff_of_pos_left hc1_pos]
  have hiff3 : 0 ≤ det2 (tiltV0 c d r t - (c, d)) (p - (c, d)) ↔
      0 ≤ det2 ((0, 0) - (c, d)) (p - (c, d)) :=
    by rw [hdet3, mul_nonneg_iff_of_pos_left hc3_pos]
  exact ⟨fun ⟨x0, x1, x2, x3⟩ => ⟨hiff0.mp x0, hiff1.mp x1, x2, hiff3.mp x3⟩,
    fun ⟨x0, x1, x2, x3⟩ => ⟨hiff0.mpr x0, hiff1.mpr x1, x2, hiff3.mpr x3⟩⟩

lemma tiltQuad_eventually_strictCCW_and_lt {a b c d r : ℝ}
    (hq : IsStrictCCWQuad (tiltQuad a b c d r 0)) (hr : r < 1 / 2) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      d - c * t ≠ 0 ∧ b - (a - 1) * t ≠ 0 ∧
      IsStrictCCWQuad (tiltQuad a b c d r t) ∧
      quadArea2 (tiltQuad a b c d r t) < quadArea2 (tiltQuad a b c d r 0) ∧
      convexHull ℝ (Set.range (tiltQuad a b c d r t)) =
        { p : Pt | t * (p.1 - r) ≤ p.2 ∧
          0 ≤ det2 ((a, b) - (1, 0)) (p - (1, 0)) ∧
          0 ≤ det2 ((c, d) - (a, b)) (p - (a, b)) ∧
          0 ≤ det2 ((0, 0) - (c, d)) (p - (c, d)) } := by
  have hb : 0 < b := by
    have h0 := hq 0
    simp [tiltQuad, tiltV0, tiltV1, det2] at h0
    exact h0
  have hd : 0 < d := by
    have h3 := hq.edge_det_other_pos 0
    simp [tiltQuad, tiltV0, tiltV1, det2] at h3
    exact h3
  have hd0 : d - c * (0 : ℝ) ≠ 0 := by simpa using ne_of_gt hd
  have hb0 : b - (a - 1) * (0 : ℝ) ≠ 0 := by simpa using ne_of_gt hb
  have hcV0 : ContinuousAt (tiltV0 c d r) 0 := by
    unfold tiltV0
    exact (ContinuousAt.div (f := fun t : ℝ => -r * t) (g := fun t : ℝ => d - c * t)
      (continuousAt_const.mul continuousAt_id)
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd0).smul continuousAt_const
  have hcV1 : ContinuousAt (tiltV1 a b r) 0 := by
    unfold tiltV1
    exact continuousAt_const.add
      ((ContinuousAt.div (f := fun t : ℝ => (1 - r) * t) (g := fun t : ℝ => b - (a - 1) * t)
        (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hb0).smul
        continuousAt_const)
  have hcQ : ∀ i : Fin 4, ContinuousAt (fun t : ℝ => tiltQuad a b c d r t i) 0 := by
    intro i
    fin_cases i
    · exact hcV0
    · exact hcV1
    · exact continuousAt_const
    · exact continuousAt_const
  have h1 : ∀ᶠ t : ℝ in nhds 0, 0 < d - c * t :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually
      (lt_mem_nhds (by simpa using hd))
  have h2 : ∀ᶠ t : ℝ in nhds 0, 0 < b - (a - 1) * t :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually
      (lt_mem_nhds (by simpa using hb))
  have hCCW : ∀ᶠ t : ℝ in nhds 0, IsStrictCCWQuad (tiltQuad a b c d r t) := by
    unfold IsStrictCCWQuad
    rw [Filter.eventually_all]
    intro i
    exact (continuousAt_det2_comp ((hcQ (i + 1)).sub (hcQ i))
      ((hcQ (i + 2)).sub (hcQ i))).eventually (lt_mem_nhds (hq i))
  have hdx : ∀ᶠ t : ℝ in nhds 0, 0 < (tiltV1 a b r t).1 - (tiltV0 c d r t).1 :=
    ((continuous_fst.continuousAt.comp hcV1).sub (continuous_fst.continuousAt.comp hcV0)).eventually
      (lt_mem_nhds (by simp [tiltV0, tiltV1]))
  have hc1 : ∀ᶠ t : ℝ in nhds 0, 0 < 1 - (1 - r) * t / (b - (a - 1) * t) :=
    (continuousAt_const.sub
      (ContinuousAt.div (f := fun t : ℝ => (1 - r) * t) (g := fun t : ℝ => b - (a - 1) * t)
        (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hb0)).eventually
      (lt_mem_nhds (by norm_num))
  have hc3 : ∀ᶠ t : ℝ in nhds 0, 0 < 1 + r * t / (d - c * t) :=
    (continuousAt_const.add
      (ContinuousAt.div (f := fun t : ℝ => r * t) (g := fun t : ℝ => d - c * t)
        (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd0)).eventually
      (lt_mem_nhds (by norm_num))
  have hderiv : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ),
      (quadArea2 (tiltQuad a b c d r t) - quadArea2 (tiltQuad a b c d r 0)) / (2 * t) < 0 := by
    have hneg : r ^ 2 / 2 - (1 - r) ^ 2 / 2 < 0 := by nlinarith
    exact (tiltQuad_area_deriv a b c d r (ne_of_gt hb) (ne_of_gt hd)).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hderiv
  have hall := h1.and (h2.and (hCCW.and (hdx.and (hc1.and (hc3.and hderiv)))))
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using htδ
  rcases h hdist with ⟨hd_pos, hb_pos, hccw_t, hdx_pos, hc1_pos, hc3_pos, hder_t⟩
  have hd_ne : d - c * t ≠ 0 := ne_of_gt hd_pos
  have hb_ne : b - (a - 1) * t ≠ 0 := ne_of_gt hb_pos
  have hlt_area : quadArea2 (tiltQuad a b c d r t) < quadArea2 (tiltQuad a b c d r 0) := by
    have hq_neg := hder_t (ne_of_gt ht0)
    have hmul := mul_neg_of_neg_of_pos hq_neg (by linarith : 0 < 2 * t)
    rw [div_mul_cancel₀ _ (by linarith)] at hmul
    linarith
  exact ⟨hd_ne, hb_ne, hccw_t, hlt_area,
    tiltQuad_hull_eq_of_pos hd_ne hb_ne hccw_t hdx_pos hc1_pos hc3_pos⟩

/-- Compactness lemma: if all contacts of compact `K ⊆ {y ≥ 0}` with `y = 0` have `x < r`,
then for all sufficiently small `t ≥ 0`, `K` lies in the tilted half-plane `y ≥ t * (x - r)`. -/
theorem tilt_halfplane_contains_of_strict_contact {K : Set Pt} (hKc : IsCompact K)
    (hKy : ∀ p ∈ K, 0 ≤ p.2) {r : ℝ} (hcontact : ∀ p ∈ K, p.2 = 0 → p.1 < r) :
    ∃ t0 > 0, ∀ t, 0 ≤ t → t < t0 → ∀ p ∈ K, t * (p.1 - r) ≤ p.2 := by
  set S : Set Pt := K ∩ { p : Pt | r ≤ p.1 }
  by_cases hS : S.Nonempty
  · have hScomp : IsCompact S := hKc.inter_right (isClosed_le continuous_const continuous_fst)
    rcases hScomp.exists_isMinOn hS continuous_snd.continuousOn with ⟨pmin, hpminS, hpmin⟩
    rcases hScomp.exists_isMaxOn hS continuous_fst.continuousOn with ⟨pmax, hpmaxS, hpmax⟩
    have hm_pos : 0 < pmin.2 := by
      have hge : 0 ≤ pmin.2 := hKy pmin hpminS.1
      have hne : pmin.2 ≠ 0 := by
        intro h0
        have hlt : pmin.1 < r := hcontact pmin hpminS.1 h0
        have hge' : r ≤ pmin.1 := hpminS.2
        linarith
      exact lt_of_le_of_ne hge (Ne.symm hne)
    set M : ℝ := max (pmax.1 - r) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨pmin.2 / M, div_pos hm_pos hM_pos, fun t ht0 htt0 p hpK => ?_⟩
    by_cases hpr : r ≤ p.1
    · have hpS : p ∈ S := ⟨hpK, hpr⟩
      have hpx : p.1 - r ≤ M := le_trans (sub_le_sub_right (hpmax hpS) r) (le_max_left _ _)
      have hpy : pmin.2 ≤ p.2 := hpmin hpS
      have htm : t * M ≤ pmin.2 := by
        have h1 : t * M < (pmin.2 / M) * M := mul_lt_mul_of_pos_right htt0 hM_pos
        rw [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at h1
        exact le_of_lt h1
      calc t * (p.1 - r) ≤ t * M := mul_le_mul_of_nonneg_left hpx ht0
        _ ≤ pmin.2 := htm
        _ ≤ p.2 := hpy
    · have hlt : p.1 - r ≤ 0 := by linarith
      calc t * (p.1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hlt
        _ ≤ p.2 := hKy p hpK
  · refine ⟨1, zero_lt_one, fun t ht0 _ p hpK => ?_⟩
    have hpr : p.1 < r := by
      by_contra hge
      push Not at hge
      exact hS ⟨p, hpK, hge⟩
    calc t * (p.1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
      _ ≤ p.2 := hKy p hpK

/-- Canonical midpoint pivot contradiction (strict contact `< r < 1 / 2`). -/
theorem tilt_canonical_strict_decrease_direct {a b c d r : ℝ}
    (hq : IsStrictCCWQuad (tiltQuad a b c d r 0)) (hr : r < 1 / 2)
    {K : Set Pt} (hKc : IsCompact K)
    (hKq : K ⊆ convexHull ℝ (Set.range (tiltQuad a b c d r 0)))
    (hcontact : ∀ p ∈ K, p.2 = 0 → p.1 < r) :
    ∃ t > 0, IsStrictCCWQuad (tiltQuad a b c d r t) ∧
      K ⊆ convexHull ℝ (Set.range (tiltQuad a b c d r t)) ∧
      quadArea2 (tiltQuad a b c d r t) < quadArea2 (tiltQuad a b c d r 0) := by
  have hbase_hp : ∀ p ∈ K, 0 ≤ p.2 ∧
      0 ≤ det2 ((a, b) - (1, 0)) (p - (1, 0)) ∧
      0 ≤ det2 ((c, d) - (a, b)) (p - (a, b)) ∧
      0 ≤ det2 ((0, 0) - (c, d)) (p - (c, d)) := by
    intro p hpK
    have hpQ := hKq hpK
    rw [convexHull_strictCCWQuad_eq_halfPlanes hq] at hpQ
    have h0 := hpQ 0
    have h1 := hpQ 1
    have h2 := hpQ 2
    have h3 := hpQ 3
    simp only [tiltQuad_zero_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 h3
    have hy : 0 ≤ p.2 := by
      unfold det2 at h0; simp at h0; exact h0
    exact ⟨hy, h1, h2, h3⟩
  rcases tilt_halfplane_contains_of_strict_contact hKc (fun p hp => (hbase_hp p hp).1) hcontact with
    ⟨t0, ht0, hhalf⟩
  rcases tiltQuad_eventually_strictCCW_and_lt hq hr with ⟨δ, hδ, hgeom⟩
  set t := min t0 δ / 2
  have ht_pos : 0 < t := half_pos (lt_min ht0 hδ)
  have ht_t0 : t < t0 := lt_of_lt_of_le (half_lt_self (lt_min ht0 hδ)) (min_le_left _ _)
  have ht_δ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min ht0 hδ)) (min_le_right _ _)
  rcases hgeom t ht_pos ht_δ with ⟨_, _, hccw_t, hlt_t, hhull_t⟩
  refine ⟨t, ht_pos, hccw_t, ?_, hlt_t⟩
  intro p hpK
  rw [hhull_t]
  exact ⟨hhalf t (le_of_lt ht_pos) ht_t0 p hpK, (hbase_hp p hpK).2⟩

/-- Canonical midpoint pivot contradiction (closed contact `≤ r < 1 / 2`):
pivoting around `r' = (r + 1 / 2) / 2 < 1 / 2` yields a strictly smaller CCW quadrilateral. -/
theorem tilt_canonical_strict_decrease {a b c d r : ℝ}
    (hq : IsStrictCCWQuad ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)]) (hr : r < 1 / 2)
    {K : Set Pt} (hKc : IsCompact K)
    (hKq : K ⊆ convexHull ℝ (Set.range ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)]))
    (hcontact : ∀ p ∈ K, p.2 = 0 → p.1 ≤ r) :
    ∃ q' : Fin 4 → Pt, IsStrictCCWQuad q' ∧ K ⊆ convexHull ℝ (Set.range q') ∧
      quadArea2 q' < quadArea2 ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] := by
  set r' := (r + 1 / 2) / 2
  have hr' : r' < 1 / 2 := by dsimp only [r']; linarith
  have hrr' : r < r' := by dsimp only [r']; linarith
  have hq0 : IsStrictCCWQuad (tiltQuad a b c d r' 0) := by
    rwa [tiltQuad_zero_eq]
  have hKq0 : K ⊆ convexHull ℝ (Set.range (tiltQuad a b c d r' 0)) := by
    rwa [tiltQuad_zero_eq]
  rcases tilt_canonical_strict_decrease_direct hq0 hr' hKc hKq0
      (fun p hpK hp0 => lt_of_le_of_lt (hcontact p hpK hp0) hrr') with
    ⟨t, _, hccw, hsub, hlt⟩
  rw [tiltQuad_zero_eq] at hlt
  exact ⟨tiltQuad a b c d r' t, hccw, hsub, hlt⟩

/-- Similarity map sending `q 0 ↦ (0, 0)` and `q 1 ↦ (1, 0)`. -/
noncomputable def side0Sim (q : Fin 4 → Pt) (p : Pt) : Pt :=
  let e := q 1 - q 0
  let L := dot2 e e
  (dot2 e (p - q 0) / L, det2 e (p - q 0) / L)

/-- Inverse of `side0Sim q`. -/
def side0SimInv (q : Fin 4 → Pt) (p : Pt) : Pt :=
  q 0 + p.1 • (q 1 - q 0) + p.2 • rot90 (q 1 - q 0)

lemma side0_len_pos {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) :
    0 < dot2 (q 1 - q 0) (q 1 - q 0) := by
  have hne : q 1 - q 0 ≠ 0 := by
    intro h0
    have h := hq 0
    have h0' : q (0 + 1) - q 0 = 0 := by simpa using h0
    rw [h0'] at h
    simp [det2] at h
  unfold dot2
  by_contra hle
  push Not at hle
  have h1 : (q 1 - q 0).1 = 0 := by nlinarith
  have h2 : (q 1 - q 0).2 = 0 := by nlinarith
  exact hne (Prod.ext h1 h2)

lemma side0Sim_inv {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (p : Pt) :
    side0SimInv q (side0Sim q p) = p := by
  set L := dot2 (q 1 - q 0) (q 1 - q 0) with hL_def
  have hLne : L ≠ 0 := ne_of_gt (side0_len_pos hq)
  ext
  · simp only [side0SimInv, side0Sim, Prod.fst_add, Prod.smul_fst, smul_eq_mul, rot90, ← hL_def]
    field_simp [hLne]
    rw [hL_def]; unfold dot2 det2; simp; ring
  · simp only [side0SimInv, side0Sim, Prod.snd_add, Prod.smul_snd, smul_eq_mul, rot90, ← hL_def]
    field_simp [hLne]
    rw [hL_def]; unfold dot2 det2; simp; ring

lemma side0SimInv_sim {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (p : Pt) :
    side0Sim q (side0SimInv q p) = p := by
  set L := dot2 (q 1 - q 0) (q 1 - q 0) with hL_def
  have hLne : L ≠ 0 := ne_of_gt (side0_len_pos hq)
  ext
  · simp only [side0SimInv, side0Sim, ← hL_def]
    field_simp [hLne]
    rw [hL_def]; unfold dot2 rot90; simp; ring
  · simp only [side0SimInv, side0Sim, ← hL_def]
    field_simp [hLne]
    rw [hL_def]; unfold dot2 det2 rot90; simp; ring

lemma side0SimInv_det2 (q : Fin 4 → Pt) (a b c : Pt) :
    det2 (side0SimInv q b - side0SimInv q a) (side0SimInv q c - side0SimInv q a) =
      dot2 (q 1 - q 0) (q 1 - q 0) * det2 (b - a) (c - a) := by
  unfold side0SimInv det2 dot2 rot90
  simp
  ring

lemma side0Sim_det2 {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (a b c : Pt) :
    det2 (side0Sim q b - side0Sim q a) (side0Sim q c - side0Sim q a) =
      det2 (b - a) (c - a) / dot2 (q 1 - q 0) (q 1 - q 0) := by
  have hLne : dot2 (q 1 - q 0) (q 1 - q 0) ≠ 0 := ne_of_gt (side0_len_pos hq)
  have h := side0SimInv_det2 q (side0Sim q a) (side0Sim q b) (side0Sim q c)
  rw [side0Sim_inv hq, side0Sim_inv hq, side0Sim_inv hq] at h
  rw [eq_div_iff hLne]
  linarith

lemma side0SimInv_quadArea2 (q r : Fin 4 → Pt) :
    quadArea2 (side0SimInv q ∘ r) = dot2 (q 1 - q 0) (q 1 - q 0) * quadArea2 r := by
  rw [quadArea2_eq_triangles, quadArea2_eq_triangles]
  simp only [Function.comp_apply]
  rw [side0SimInv_det2, side0SimInv_det2]
  ring

lemma side0SimInv_image_convexHull (q : Fin 4 → Pt) (S : Set Pt) :
    side0SimInv q '' convexHull ℝ S = convexHull ℝ (side0SimInv q '' S) := by
  let f : Pt →ᵃ[ℝ] Pt :=
    { toFun := side0SimInv q
      linear := matMulLin !![(q 1 - q 0).1, (rot90 (q 1 - q 0)).1;
        (q 1 - q 0).2, (rot90 (q 1 - q 0)).2]
      map_vadd' := by
        intro p v
        ext <;> simp [side0SimInv, matMulLin, matMulPt] <;> ring }
  exact AffineMap.image_convexHull f S

lemma side0Sim_image_convexHull {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (S : Set Pt) :
    side0Sim q '' convexHull ℝ S = convexHull ℝ (side0Sim q '' S) := by
  have hinj : Function.LeftInverse (side0Sim q) (side0SimInv q) := side0SimInv_sim hq
  have hrinv : Function.RightInverse (side0Sim q) (side0SimInv q) := side0Sim_inv hq
  have h1 := congrArg (fun A => side0Sim q '' A) (side0SimInv_image_convexHull q (side0Sim q '' S))
  have h2 : side0Sim q '' (side0SimInv q '' convexHull ℝ (side0Sim q '' S)) =
      convexHull ℝ (side0Sim q '' S) := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [hinj]
    · intro hp; exact ⟨side0SimInv q p, ⟨p, hp, rfl⟩, hinj p⟩
  have h3 : side0SimInv q '' (side0Sim q '' S) = S := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [hrinv]
    · intro hp; exact ⟨side0Sim q p, ⟨p, hp, rfl⟩, hrinv p⟩
  rw [h2, h3] at h1
  exact h1.symm

lemma continuous_side0Sim (q : Fin 4 → Pt) : Continuous (side0Sim q) := by
  unfold side0Sim dot2 det2
  fun_prop

lemma convex_side0Sim_image {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) {K : Set Pt}
    (hK : Convex ℝ K) : Convex ℝ (side0Sim q '' K) := by
  have h := side0Sim_image_convexHull hq K
  rw [hK.convexHull_eq] at h
  rw [h]
  exact convex_convexHull ℝ _

private lemma image_range_rev (R : Pt → Pt) (q : Fin 4 → Pt) :
    R '' Set.range q = Set.range ![R (q 1), R (q 0), R (q 3), R (q 2)] := by
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨2, by simp⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨q 1, ⟨1, rfl⟩, by simp⟩
    · exact ⟨q 0, ⟨0, rfl⟩, by simp⟩
    · exact ⟨q 3, ⟨3, rfl⟩, by simp⟩
    · exact ⟨q 2, ⟨2, rfl⟩, by simp⟩

private lemma midpoint_must_contact_canonical_left {a b c d : ℝ}
    (hq : IsStrictCCWQuad ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)])
    {K : Set Pt} (hKc : IsCompact K)
    (hKq : K ⊆ convexHull ℝ (Set.range ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)]))
    (hleft : ∀ p ∈ K, p.2 = 0 → p.1 < 1 / 2) :
    ∃ q' : Fin 4 → Pt, IsStrictCCWQuad q' ∧ K ⊆ convexHull ℝ (Set.range q') ∧
      quadArea2 q' < quadArea2 ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] := by
  set C : Set Pt := K ∩ { p : Pt | p.2 = 0 }
  have hCcomp : IsCompact C := hKc.inter_right (isClosed_eq continuous_snd continuous_const)
  have hbound : ∃ r < 1 / 2, ∀ p ∈ K, p.2 = 0 → p.1 ≤ r := by
    by_cases hCne : C.Nonempty
    · rcases hCcomp.exists_isMaxOn hCne continuous_fst.continuousOn with ⟨pmax, hpmax, hmax⟩
      exact ⟨pmax.1, hleft pmax hpmax.1 hpmax.2, fun p hpK hp0 => hmax ⟨hpK, hp0⟩⟩
    · exact ⟨0, by norm_num, fun p hpK hp0 => False.elim (hCne ⟨p, hpK, hp0⟩)⟩
  rcases hbound with ⟨r, hr, hcontact⟩
  exact tilt_canonical_strict_decrease hq hr hKc hKq hcontact

lemma midpoint_must_contact_canonical {a b c d : ℝ}
    (hq : IsStrictCCWQuad ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)])
    {K : Set Pt} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKq : K ⊆ convexHull ℝ (Set.range ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)]))
    (hmin : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' → K ⊆ convexHull ℝ (Set.range q') →
      quadArea2 ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] ≤ quadArea2 q') :
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ K := by
  by_contra hnot
  set C : Set Pt := K ∩ { p : Pt | p.2 = 0 }
  have hCconv : Convex ℝ C := hKconv.inter fun x hx y hy r s _ _ _ => by
    change r * x.2 + s * y.2 = 0; rw [show x.2 = 0 from hx, show y.2 = 0 from hy]; ring
  have hne_both : ¬ (∃ p1 ∈ C, p1.1 < 1 / 2) ∨ ¬ (∃ p2 ∈ C, 1 / 2 < p2.1) := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨p1, hp1C, hp1⟩, ⟨p2, hp2C, hp2⟩⟩
    set α : ℝ := (p2.1 - 1 / 2) / (p2.1 - p1.1)
    set β : ℝ := (1 / 2 - p1.1) / (p2.1 - p1.1)
    have hdiff : 0 < p2.1 - p1.1 := by linarith
    have hcomb : α • p1 + β • p2 = ((1 / 2 : ℝ), (0 : ℝ)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β]
        field_simp [ne_of_gt hdiff]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [show p1.2 = 0 from hp1C.2, show p2.2 = 0 from hp2C.2]; ring
    have hmem : ((1 / 2 : ℝ), (0 : ℝ)) ∈ C :=
      hcomb ▸ hCconv hp1C hp2C (div_nonneg (by linarith) (le_of_lt hdiff))
        (div_nonneg (by linarith) (le_of_lt hdiff))
        (by dsimp only [α, β]; field_simp [ne_of_gt hdiff]; ring)
    exact hnot hmem.1
  rcases hne_both with hno_left | hno_right
  · push Not at hno_left
    let R : Pt → Pt := fun p => (1 - p.1, p.2)
    have hRinv : ∀ p, R (R p) = p := fun p => by ext <;> simp [R]
    let qR : Fin 4 → Pt := ![((0 : ℝ), (0 : ℝ)), (1, 0), (1 - c, d), (1 - a, b)]
    have hqR_ccw : IsStrictCCWQuad qR := by
      intro i; have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
      simp [det2] at h0 h1 h2 h3; fin_cases i <;> simp [qR, det2] <;> linarith
    have hR_aff : ∀ S : Set Pt, R '' convexHull ℝ S = convexHull ℝ (R '' S) := fun S =>
      AffineMap.image_convexHull
        { toFun := R, linear := matMulLin !![(-1 : ℝ), 0; 0, 1]
          map_vadd' := fun p v => by
            ext
            · simp [R, matMulLin, matMulPt]; ring
            · simp [R, matMulLin, matMulPt] } S
    have hR_range : R '' Set.range ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] = Set.range qR := by
      rw [image_range_rev]; congr 1; funext j; fin_cases j <;> ext <;> simp [R, qR]
    have hRK_comp : IsCompact (R '' K) :=
      hKc.image ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    have hRK_sub : R '' K ⊆ convexHull ℝ (Set.range qR) := by
      rw [← hR_range, ← hR_aff]; exact Set.image_mono hKq
    have hRK_left : ∀ p ∈ R '' K, p.2 = 0 → p.1 < 1 / 2 := by
      rintro _ ⟨y, hyK, rfl⟩ hy0
      have hge := hno_left y ⟨hyK, hy0⟩
      have hne : y.1 ≠ 1 / 2 := fun h12 =>
        hnot ((show y = ((1 / 2 : ℝ), (0 : ℝ)) from Prod.ext h12 hy0) ▸ hyK)
      simp only [R]; linarith [lt_of_le_of_ne hge (Ne.symm hne)]
    rcases midpoint_must_contact_canonical_left hqR_ccw hRK_comp hRK_sub hRK_left with
      ⟨qR', hqR'_ccw, hRK_sub', hlt'⟩
    let q' : Fin 4 → Pt := ![R (qR' 1), R (qR' 0), R (qR' 3), R (qR' 2)]
    have hq'_ccw : IsStrictCCWQuad q' := by
      intro i; have h0 := hqR'_ccw 0; have h1 := hqR'_ccw 1; have h2 := hqR'_ccw 2; have h3 := hqR'_ccw 3
      fin_cases i <;> (simp [q', R, det2] at h0 h1 h2 h3 ⊢; linarith)
    have hKq' : K ⊆ convexHull ℝ (Set.range q') := by
      rw [← image_range_rev R qR', ← hR_aff]
      exact fun p hpK => ⟨R p, hRK_sub' ⟨p, hpK, rfl⟩, hRinv p⟩
    have harea_q' : quadArea2 q' = quadArea2 qR' := by unfold quadArea2 det2; simp [q', R]; ring
    have harea_qR : quadArea2 qR = quadArea2 ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)] := by
      unfold quadArea2 det2; simp [qR]; ring
    linarith [hmin q' hq'_ccw hKq']
  · push Not at hno_right
    have hleft : ∀ p ∈ K, p.2 = 0 → p.1 < 1 / 2 := fun p hpK hp0 =>
      lt_of_le_of_ne (hno_right p ⟨hpK, hp0⟩)
        (fun h12 => hnot ((show p = ((1 / 2 : ℝ), (0 : ℝ)) from Prod.ext h12 hp0) ▸ hpK))
    rcases midpoint_must_contact_canonical_left hq hKc hKq hleft with ⟨q', hq'_ccw, hKq', hlt⟩
    linarith [hmin q' hq'_ccw hKq']

/-- Lemma 3.1 Part 1 (minimality form): in any area-minimizing strictly CCW quadrilateral
enclosure of compact convex `K`, every side midpoint belongs to `K` and `frontier K`. -/
theorem midpoint_must_contact_of_min {K : Set Pt} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q) (hKq : K ⊆ convexHull ℝ (Set.range q))
    (hmin : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' → K ⊆ convexHull ℝ (Set.range q') →
      quadArea2 q ≤ quadArea2 q')
    (i : Fin 4) : quadMidpoint q i ∈ K ∧ quadMidpoint q i ∈ frontier K := by
  set qs := shiftQuad q i
  have hqs : IsStrictCCWQuad qs := shiftQuad_isStrictCCW hq i
  have hKqs : K ⊆ convexHull ℝ (Set.range qs) := by simpa [qs, shiftQuad_range] using hKq
  have hL : 0 < dot2 (qs 1 - qs 0) (qs 1 - qs 0) := side0_len_pos hqs
  set a := (side0Sim qs (qs 2)).1
  set b := (side0Sim qs (qs 2)).2
  set c := (side0Sim qs (qs 3)).1
  set d := (side0Sim qs (qs 3)).2
  set q0 : Fin 4 → Pt := ![((0 : ℝ), (0 : ℝ)), (1, 0), (a, b), (c, d)]
  have hsim_eq : side0Sim qs ∘ qs = q0 := by
    funext j
    fin_cases j
    · simp [side0Sim, q0, dot2, det2]
    · change side0Sim qs (qs 1) = q0 1
      ext
      · simp only [side0Sim, q0, Matrix.cons_val_one]
        exact div_self (ne_of_gt hL)
      · simp [side0Sim, q0, det2_self]
    · simp [q0, a, b]
    · simp [q0, c, d]
  have hq0_ccw : IsStrictCCWQuad q0 := by
    intro j
    rw [← hsim_eq]
    simp only [Function.comp_apply]
    rw [side0Sim_det2 hqs]
    exact div_pos (hqs j) hL
  have hK0_sub : side0Sim qs '' K ⊆ convexHull ℝ (Set.range q0) := by
    rw [← hsim_eq, Set.range_comp, ← side0Sim_image_convexHull hqs]
    exact Set.image_mono hKqs
  have hmin0 : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      side0Sim qs '' K ⊆ convexHull ℝ (Set.range q') → quadArea2 q0 ≤ quadArea2 q' := by
    intro q' hq'_ccw hsub'
    have hq'' : IsStrictCCWQuad (side0SimInv qs ∘ q') := by
      intro j
      simp only [Function.comp_apply]
      rw [side0SimInv_det2]
      exact mul_pos hL (hq'_ccw j)
    have hKq'' : K ⊆ convexHull ℝ (Set.range (side0SimInv qs ∘ q')) := by
      rw [Set.range_comp, ← side0SimInv_image_convexHull]
      intro p hpK
      exact ⟨side0Sim qs p, hsub' ⟨p, hpK, rfl⟩, side0Sim_inv hqs p⟩
    have hle := hmin (side0SimInv qs ∘ q') hq'' hKq''
    rw [side0SimInv_quadArea2] at hle
    have hq_eq : quadArea2 q = dot2 (qs 1 - qs 0) (qs 1 - qs 0) * quadArea2 q0 := by
      rw [← shiftQuad_quadArea2 q i]
      change quadArea2 qs = _
      have hcomp : side0SimInv qs ∘ q0 = qs := by
        rw [← hsim_eq]
        funext j
        exact side0Sim_inv hqs (qs j)
      conv_lhs => rw [← hcomp]
      rw [side0SimInv_quadArea2]
    rw [hq_eq] at hle
    exact le_of_mul_le_mul_left hle hL
  have hmid_img : ((1 / 2 : ℝ), (0 : ℝ)) ∈ side0Sim qs '' K :=
    midpoint_must_contact_canonical hq0_ccw (convex_side0Sim_image hqs hKconv)
      (hKc.image (continuous_side0Sim qs)) hK0_sub hmin0
  have hmid_mem : quadMidpoint q i ∈ K := by
    rcases hmid_img with ⟨p, hpK, hp_eq⟩
    have hinv : p = side0SimInv qs (1 / 2, 0) := by
      rw [← hp_eq, side0Sim_inv hqs]
    have hmid_eq : side0SimInv qs (1 / 2, 0) = quadMidpoint q i := by
      ext <;> simp [side0SimInv, quadMidpoint, qs, shiftQuad, add_comm] <;> ring
    rwa [← hmid_eq, ← hinv]
  refine ⟨hmid_mem, ?_⟩
  refine ⟨subset_closure hmid_mem, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨ε, hε, hball⟩
  set e := q (i + 1) - q i
  have hLe : 0 < dot2 e e := by
    have : qs 1 - qs 0 = e := by simp [qs, shiftQuad, e, add_comm]
    rwa [← this]
  set r := ε / (2 * (‖rot90 e‖ + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  set p := quadMidpoint q i - r • rot90 e
  have hp_ball : p ∈ Metric.ball (quadMidpoint q i) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p - quadMidpoint q i = -(r • rot90 e) := by
      ext <;> simp [p]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : ‖rot90 e‖ < ‖rot90 e‖ + 1 := lt_add_one _
    have h2 : r * ‖rot90 e‖ < r * (‖rot90 e‖ + 1) := mul_lt_mul_of_pos_left h1 hr
    have h3 : r * (‖rot90 e‖ + 1) = ε / 2 := by
      dsimp only [r]; field_simp [show ‖rot90 e‖ + 1 ≠ 0 by positivity]
    linarith
  have hpK : p ∈ K := hball hp_ball
  have hpQ : p ∈ convexHull ℝ (Set.range q) := hKq hpK
  rw [convexHull_strictCCWQuad_eq_halfPlanes hq] at hpQ
  have hge := hpQ i
  have hcalc : det2 e (p - q i) = -(r * dot2 e e) := by
    unfold p quadMidpoint e det2 dot2 rot90
    simp
    ring
  change 0 ≤ det2 e (p - q i) at hge
  rw [hcalc] at hge
  have hneg : -(r * dot2 e e) < 0 := neg_lt_zero.mpr (mul_pos hr hLe)
  linarith

/-- Lemma 3.1 Part 1: every side midpoint of an optimal genuine quadrilateral enclosure of
compact convex `K` lies in `K` and on `frontier K`. -/
theorem midpoint_must_contact {K : Set Pt} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (harea : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2)
    {q : Fin 4 → Pt} (hq : IsOptimalQuad K q) (i : Fin 4) :
    quadMidpoint q i ∈ K ∧ quadMidpoint q i ∈ frontier K := by
  refine midpoint_must_contact_of_min hKconv hKc hq.1 hq.2.1 ?_ i
  intro q' hq' hKq'
  have hle : qVal K ≤ area (convexHull ℝ (Set.range q')) := qVal_le_area_of_subset hKq'
  rw [← hq.2.2, harea q hq.1, harea q' hq'] at hle
  linarith

/-! ### Section 4: Extreme Point Coverage Core (Lemma 3.1 Part 2, p. 5) -/

/-- The shaved body `L_δ = conv(B ∪ (K \ ball x δ))` used in Lemma 3.1 Part 2. -/
def Ldelta (B K : Set Pt) (x : Pt) (δ : ℝ) : Set Pt :=
  convexHull ℝ (B ∪ (K \ Metric.ball x δ))

private lemma area_pos_of_body {K : Set Pt} (hK : Body K) : 0 < area K := by
  rcases hK.nonempty_int with ⟨p0, hp0⟩
  have hpos : 0 < MeasureTheory.volume (interior K) :=
    isOpen_interior.measure_pos MeasureTheory.volume ⟨p0, hp0⟩
  have hle : MeasureTheory.volume (interior K) ≤ MeasureTheory.volume K :=
    MeasureTheory.measure_mono interior_subset
  have hKpos : MeasureTheory.volume K ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos hle)
  have hKfin : MeasureTheory.volume K ≠ ⊤ := hK.compact.measure_lt_top.ne
  exact ENNReal.toReal_pos hKpos hKfin

private lemma exists_quad_enclosing_compact {B : Set Pt} (hB : IsCompact B) :
    ∃ q : Fin 4 → Pt, B ⊆ convexHull ℝ (Set.range q) := by
  rcases hB.isBounded.subset_closedBall (0 : Pt) with ⟨R, hR⟩
  set M := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let q : Fin 4 → Pt := ![(-M, -M), (M, -M), (M, M), (-M, M)]
  have hccw : IsStrictCCWQuad q := by
    intro i
    fin_cases i <;> (simp [q, det2]; nlinarith)
  refine ⟨q, fun p hpB => ?_⟩
  rw [convexHull_strictCCWQuad_eq_halfPlanes hccw]
  have hdist : ‖p‖ ≤ M := by
    have hp : p ∈ Metric.closedBall (0 : Pt) R := hR hpB
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    exact le_trans hp (le_max_left _ _)
  have hx : |p.1| ≤ M := le_trans (le_max_left _ _) hdist
  have hy : |p.2| ≤ M := le_trans (le_max_right _ _) hdist
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rcases abs_le.mp hy with ⟨hy1, hy2⟩
  intro i
  fin_cases i <;> (simp [q, det2]; nlinarith)

private lemma qVal_mono {A B : Set Pt} (hAB : A ⊆ B) (hB : IsCompact B) : qVal A ≤ qVal B := by
  unfold qVal
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact area_nonneg _
  · rcases exists_quad_enclosing_compact hB with ⟨q, hq⟩
    exact ⟨area (convexHull ℝ (Set.range q)), q, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, Set.Subset.trans hAB hq, rfl⟩

private lemma convex_smul_add_mem_interior {K : Set Pt} (hK : Convex ℝ K) {p0 x : Pt}
    (hp0 : p0 ∈ interior K) (hx : x ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • p0 + t • x ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp0 ⊢
  rcases hp0 with ⟨ε, hε, hball⟩
  have h1t : 0 < 1 - t := by linarith
  refine ⟨(1 - t) * ε, mul_pos h1t hε, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set w : Pt := p0 + (1 - t)⁻¹ • (z - ((1 - t) • p0 + t • x))
  have hw_ball : w ∈ Metric.ball p0 ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - p0 = (1 - t)⁻¹ • (z - ((1 - t) • p0 + t • x)) := by
      ext <;> simp [w]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t)]
    have h1 := mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
    rwa [inv_mul_cancel_left₀ (ne_of_gt h1t)] at h1
  have hwK : w ∈ K := hball hw_ball
  have hz_eq : (1 - t) • w + t • x = z := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, w]
      field_simp [ne_of_gt h1t]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, w]
      field_simp [ne_of_gt h1t]; ring
  rw [← hz_eq]
  exact hK hwK hx (le_of_lt h1t) ht0 (by ring)

lemma convex_diff_extremePoint {K : Set Pt} (hK : Convex ℝ K) {x : Pt}
    (hx : x ∈ K.extremePoints ℝ) : Convex ℝ (K \ {x}) := by
  intro a ha b hb r s hr hs hrs
  refine ⟨hK ha.1 hb.1 hr hs hrs, ?_⟩
  intro heq
  change r • a + s • b = x at heq
  by_cases hr0 : r = 0
  · have hs1 : s = 1 := by linarith
    rw [hr0, hs1, zero_smul, one_smul, zero_add] at heq
    exact hb.2 heq
  · by_cases hs0 : s = 0
    · have hr1 : r = 1 := by linarith
      rw [hr1, hs0, one_smul, zero_smul, add_zero] at heq
      exact ha.2 heq
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hseg : x ∈ openSegment ℝ a b := ⟨r, s, hrpos, hspos, hrs, heq⟩
      have hax : a = x := hx.2 ha.1 hb.1 hseg
      exact ha.2 hax

lemma extremePoint_not_mem_interior {K : Set Pt} {x : Pt} (hx : x ∈ K.extremePoints ℝ) :
    x ∉ interior K := by
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨ε, hε, hball⟩
  set a : Pt := x + (ε / 2, 0)
  set b : Pt := x - (ε / 2, 0)
  have ha_ball : a ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a - x = (ε / 2, 0) := by ext <;> simp [a]
    rw [hsub, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (half_pos hε), abs_zero,
      max_eq_left (le_of_lt (half_pos hε))]
    linarith
  have hb_ball : b ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : b - x = (-(ε / 2), 0) := by ext <;> simp [b]
    rw [hsub, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hε), abs_zero, max_eq_left (le_of_lt (half_pos hε))]
    linarith
  have hseg : x ∈ openSegment ℝ a b := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [a, b] <;> ring
  have hax : a = x := hx.2 (hball ha_ball) (hball hb_ball) hseg
  have h1 := congrArg Prod.fst hax
  simp [a] at h1
  linarith

private lemma isCompact_convexHull_pt {S : Set Pt} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  by_cases hSne : S.Nonempty
  · set Δ : Set (Fin 3 → ℝ) := { w : Fin 3 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin 3, w i = 1 }
    set P : Set (Fin 3 → Pt) := Set.pi Set.univ (fun _ => S)
    have hΔ_closed : IsClosed Δ := by
      have h1 : IsClosed { w : Fin 3 → ℝ | ∀ i, 0 ≤ w i } := by
        have heq : { w : Fin 3 → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : Fin 3, { w : Fin 3 → ℝ | 0 ≤ w i } := by
          ext w; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { w : Fin 3 → ℝ | ∑ i : Fin 3, w i = 1 } := by
        have hc : Continuous (fun w : Fin 3 → ℝ => ∑ i : Fin 3, w i) := by
          simp_rw [Fin.sum_univ_three]
          exact ((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)
        exact isClosed_eq hc continuous_const
      exact h1.inter h2
    have hΔ_sub : Δ ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
      intro w ⟨hw0, hw1⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i), ← hw1]
      exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    have hΔ_comp : IsCompact Δ :=
      (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset hΔ_closed hΔ_sub
    have hP_comp : IsCompact P := isCompact_univ_pi fun _ => hS
    let F : (Fin 3 → ℝ) × (Fin 3 → Pt) → Pt := fun wp => ∑ i : Fin 3, wp.1 i • wp.2 i
    have hF_cont : Continuous F := by
      have heq : F = fun wp => wp.1 0 • wp.2 0 + wp.1 1 • wp.2 1 + wp.1 2 • wp.2 2 := by
        funext wp; simp [F, Fin.sum_univ_three]
      rw [heq]
      exact (((continuous_apply 0).comp continuous_fst).smul ((continuous_apply 0).comp continuous_snd) |>.add
        (((continuous_apply 1).comp continuous_fst).smul ((continuous_apply 1).comp continuous_snd))).add
        (((continuous_apply 2).comp continuous_fst).smul ((continuous_apply 2).comp continuous_snd))
    have himg : convexHull ℝ S = F '' (Δ ×ˢ P) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases eq_pos_convex_span_of_mem_convexHull hx with
          ⟨ι, hfin, z, w, hzS, hind, hwpos, hwsum, hwx⟩
        have hrank : Module.finrank ℝ Pt = 2 := by
          rw [Module.finrank_prod, Module.finrank_self]
        have hcard : Fintype.card ι ≤ 3 :=
          le_trans hind.card_le_finrank_succ
            (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hrank) 1)
        rcases hSne with ⟨s0, hs0⟩
        let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
        let w' : Fin 3 → ℝ := fun j =>
          if hj : j.1 < Fintype.card ι then w (e.symm ⟨j.1, hj⟩) else 0
        let p' : Fin 3 → Pt := fun j =>
          if hj : j.1 < Fintype.card ι then z (e.symm ⟨j.1, hj⟩) else s0
        have hw'0 : ∀ j : Fin 3, 0 ≤ w' j := by
          intro j; dsimp only [w']; split_ifs with hj
          · exact le_of_lt (hwpos _)
          · exact le_refl 0
        have hp'S : ∀ j : Fin 3, p' j ∈ S := by
          intro j; dsimp only [p']; split_ifs with hj
          · exact hzS ⟨_, rfl⟩
          · exact hs0
        have hfin3 : ∀ {M : Type} [AddCommMonoid M] (n : ℕ) (_ : n ≤ 3) (f : Fin n → M),
            (∑ j : Fin 3, if hj : j.1 < n then f ⟨j.1, hj⟩ else 0) = ∑ k : Fin n, f k := by
          intro M _ n hn f
          interval_cases n
          · simp
          · simp
          · simp [Fin.sum_univ_three, Fin.sum_univ_two]
          · simp [Fin.sum_univ_three]
        have hsum_w : ∑ j : Fin 3, w' j = ∑ i : ι, w i := by
          rw [← e.symm.sum_comp w]
          exact hfin3 (Fintype.card ι) hcard (fun k => w (e.symm k))
        have hsum_p : ∑ j : Fin 3, w' j • p' j = ∑ i : ι, w i • z i := by
          rw [← e.symm.sum_comp (fun i => w i • z i)]
          have hterm : ∀ j : Fin 3, w' j • p' j =
              if hj : j.1 < Fintype.card ι then w (e.symm ⟨j.1, hj⟩) • z (e.symm ⟨j.1, hj⟩) else 0 := by
            intro j; dsimp only [w', p']; split_ifs <;> simp
          simp_rw [hterm]
          exact hfin3 (Fintype.card ι) hcard (fun k => w (e.symm k) • z (e.symm k))
        exact ⟨(w', p'), ⟨⟨hw'0, hsum_w.trans hwsum⟩, fun j _ => hp'S j⟩, hsum_p.trans hwx⟩
      · rintro _ ⟨⟨w, p⟩, ⟨⟨hw0, hw1⟩, hpS⟩, rfl⟩
        exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw0 i) hw1
          (fun i _ => subset_convexHull ℝ S (hpS i (Set.mem_univ i)))
    rw [himg]
    exact (hΔ_comp.prod hP_comp).image hF_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, convexHull_empty]
    exact isCompact_empty

lemma Ldelta_subset {B K : Set Pt} (hK : Body K) (hBK : B ⊆ interior K) (x : Pt) (δ : ℝ) :
    Ldelta B K x δ ⊆ K := by
  refine convexHull_min ?_ hK.convex
  exact Set.union_subset (Set.Subset.trans hBK interior_subset) Set.sdiff_subset

lemma Ldelta_body {B K : Set Pt} (hB : Body B) (hK : Body K) (x : Pt) (δ : ℝ) :
    Body (Ldelta B K x δ) := by
  refine ⟨convex_convexHull ℝ _, ?_, ?_⟩
  · have hdiff : IsCompact (K \ Metric.ball x δ) :=
      hK.compact.inter_right Metric.isOpen_ball.isClosed_compl
    exact isCompact_convexHull_pt (hB.compact.union hdiff)
  · have hsub : B ⊆ Ldelta B K x δ :=
      Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)
    exact hB.nonempty_int.mono (interior_mono hsub)

lemma extremePoint_not_mem_Ldelta {B K : Set Pt} (hK : Body K) (hBK : B ⊆ interior K)
    {x : Pt} (hx : x ∈ K.extremePoints ℝ) {δ : ℝ} (hδ : 0 < δ) :
    x ∉ Ldelta B K x δ := by
  have hnot_int : x ∉ interior K := extremePoint_not_mem_interior hx
  have hBsub : B ⊆ K \ {x} := fun p hpB =>
    ⟨interior_subset (hBK hpB), fun hpx => hnot_int (hpx ▸ hBK hpB)⟩
  have hDsub : K \ Metric.ball x δ ⊆ K \ {x} := fun p hp =>
    ⟨hp.1, fun hpx => hp.2 (hpx ▸ Metric.mem_ball_self hδ)⟩
  have hLsub : Ldelta B K x δ ⊆ K \ {x} :=
    convexHull_min (Set.union_subset hBsub hDsub) (convex_diff_extremePoint hK.convex hx)
  intro hxL
  exact (hLsub hxL).2 rfl

lemma area_strict_mono_of_closed_ssubset {L K : Set Pt} (hK : Body K)
    (hLclosed : IsClosed L) (hLK : L ⊆ K) {x : Pt} (hxK : x ∈ K) (hxL : x ∉ L) :
    area L < area K := by
  rcases hK.nonempty_int with ⟨p0, hp0⟩
  have hopen : IsOpen Lᶜ := hLclosed.isOpen_compl
  rw [Metric.isOpen_iff] at hopen
  rcases hopen x hxL with ⟨ε, hε, hball⟩
  set s : ℝ := min (1 / 2) (ε / (2 * (dist p0 x + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hε (by positivity))
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set t : ℝ := 1 - s
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  set y : Pt := (1 - t) • p0 + t • x
  have hy_int : y ∈ interior K := convex_smul_add_mem_interior hK.convex hp0 hxK ht0 ht1
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = s • (p0 - x) := by
      ext <;> simp [y, t] <;> ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, ← dist_eq_norm]
    have h1 : s ≤ ε / (2 * (dist p0 x + 1)) := min_le_right _ _
    have h2 : dist p0 x < dist p0 x + 1 := lt_add_one _
    have h3 : s * dist p0 x < s * (dist p0 x + 1) := mul_lt_mul_of_pos_left h2 hs0
    have h4 : s * (dist p0 x + 1) ≤ (ε / (2 * (dist p0 x + 1))) * (dist p0 x + 1) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 : (ε / (2 * (dist p0 x + 1))) * (dist p0 x + 1) = ε / 2 := by
      field_simp [show dist p0 x + 1 ≠ 0 by positivity]
    linarith
  set U : Set Pt := Metric.ball x ε ∩ interior K
  have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_interior
  have hU_sub : U ⊆ K \ L := fun p hp => ⟨interior_subset hp.2, hball hp.1⟩
  have hU_pos : 0 < MeasureTheory.volume U :=
    hU_open.measure_pos MeasureTheory.volume ⟨y, hy_ball, hy_int⟩
  have hdiff_pos : 0 < MeasureTheory.volume (K \ L) :=
    lt_of_lt_of_le hU_pos (MeasureTheory.measure_mono hU_sub)
  have hunion : L ∪ (K \ L) = K := Set.union_sdiff_cancel hLK
  have hinter : L ∩ (K \ L) = ∅ := Set.inter_sdiff_self L K
  have hadd := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
    (s := K \ L) (t := L) hLclosed.measurableSet
  rw [Set.union_comm, hunion, Set.inter_comm, hinter, MeasureTheory.measure_empty, add_zero] at hadd
  have hKfin : MeasureTheory.volume K ≠ ⊤ := hK.compact.measure_lt_top.ne
  have hLfin : MeasureTheory.volume L ≠ ⊤ :=
    ne_top_of_le_ne_top hKfin (MeasureTheory.measure_mono hLK)
  have hDfin : MeasureTheory.volume (K \ L) ≠ ⊤ :=
    ne_top_of_le_ne_top hKfin (MeasureTheory.measure_mono Set.sdiff_subset)
  have harea_eq : area K = area (K \ L) + area L := by
    unfold area
    rw [hadd, ENNReal.toReal_add hDfin hLfin]
  have hD_pos : 0 < area (K \ L) := ENNReal.toReal_pos (ne_of_gt hdiff_pos) hDfin
  linarith

lemma Ldelta_area_lt {B K : Set Pt} (hB : Body B) (hK : Body K) (hBK : B ⊆ interior K)
    {x : Pt} (hx : x ∈ K.extremePoints ℝ) {δ : ℝ} (hδ : 0 < δ) :
    area (Ldelta B K x δ) < area K :=
  area_strict_mono_of_closed_ssubset hK (Ldelta_body hB hK x δ).compact.isClosed
    (Ldelta_subset hK hBK x δ) hx.1 (extremePoint_not_mem_Ldelta hK hBK hx hδ)

/-- Key separation step of Lemma 3.1 Part 2: if side `i` of a strictly CCW enclosure of `L_δ`
excludes a point `y ∈ K` and its midpoint `z` belongs to `L_δ`, then `dist z x ≤ δ`. -/
theorem excluded_side_midpoint_dist_le {B K : Set Pt} (hK : Body K) (hBK : B ⊆ interior K)
    {x : Pt} {δ : ℝ} {q : Fin 4 → Pt} (hq : IsStrictCCWQuad q)
    (hLq : Ldelta B K x δ ⊆ convexHull ℝ (Set.range q))
    {i : Fin 4} (hmid : quadMidpoint q i ∈ Ldelta B K x δ)
    {y : Pt} (hyK : y ∈ K) (hy_excl : det2 (q (i + 1) - q i) (y - q i) < 0) :
    dist (quadMidpoint q i) x ≤ δ := by
  by_contra hgt
  push Not at hgt
  set z := quadMidpoint q i
  set t : ℝ := min (1 / 2) ((dist z x - δ) / (2 * (dist y z + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  set w : Pt := (1 - t) • z + t • y
  have hzK : z ∈ K := Ldelta_subset hK hBK x δ hmid
  have hwK : w ∈ K := hK.convex hzK hyK (by linarith) (le_of_lt ht0) (by ring)
  have hw_dist : δ < dist w x := by
    have htri : dist z x ≤ dist z w + dist w x := dist_triangle z w x
    have hzw : dist z w = t * dist y z := by
      rw [dist_comm, dist_eq_norm]
      have hsub : w - z = t • (y - z) := by
        ext <;> simp [w] <;> ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm]
    have hle : t ≤ (dist z x - δ) / (2 * (dist y z + 1)) := min_le_right _ _
    have hlt1 : dist y z < dist y z + 1 := lt_add_one _
    have hlt2 : t * dist y z < t * (dist y z + 1) := mul_lt_mul_of_pos_left hlt1 ht0
    have hle2 : t * (dist y z + 1) ≤
        ((dist z x - δ) / (2 * (dist y z + 1))) * (dist y z + 1) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have heq2 : ((dist z x - δ) / (2 * (dist y z + 1))) * (dist y z + 1) = (dist z x - δ) / 2 := by
      field_simp [show dist y z + 1 ≠ 0 by positivity]
    linarith
  have hw_not_ball : w ∉ Metric.ball x δ := by
    rw [Metric.mem_ball]
    linarith
  have hw_L : w ∈ Ldelta B K x δ :=
    subset_convexHull ℝ _ (Or.inr ⟨hwK, hw_not_ball⟩)
  have hw_Q : w ∈ convexHull ℝ (Set.range q) := hLq hw_L
  rw [convexHull_strictCCWQuad_eq_halfPlanes hq] at hw_Q
  have hge := hw_Q i
  have hdet_w : det2 (q (i + 1) - q i) (w - q i) = t * det2 (q (i + 1) - q i) (y - q i) := by
    unfold w z quadMidpoint det2
    simp
    ring
  change 0 ≤ det2 (q (i + 1) - q i) (w - q i) at hge
  rw [hdet_w] at hge
  have hneg : t * det2 (q (i + 1) - q i) (y - q i) < 0 := mul_neg_of_pos_of_neg ht0 hy_excl
  linarith

private lemma mem_convexHull_range_fin4_iff (r : Fin 4 → Pt) (p : Pt) :
    p ∈ convexHull ℝ (Set.range r) ↔
      ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 4, w i = 1) ∧ ∑ i : Fin 4, w i • r i = p := by
  constructor
  · intro hp
    refine (convexHull_min (t := { p : Pt | ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧
        (∑ i : Fin 4, w i = 1) ∧ ∑ i : Fin 4, w i • r i = p }) ?_ ?_) hp
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs <;> norm_num
      · simp
      · simp
    · rintro x ⟨wx, hwx0, hwx1, rfl⟩ y ⟨wy, hwy0, hwy1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * wx i + b * wy i, ?_, ?_, ?_⟩
      · intro i; exact add_nonneg (mul_nonneg ha (hwx0 i)) (mul_nonneg hb (hwy0 i))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwx1, hwy1]
        linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ (Set.range r)).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

private lemma mem_convexHull_of_tendsto {q : ℕ → Fin 4 → Pt} {q0 : Fin 4 → Pt}
    (ht : Filter.Tendsto q Filter.atTop (nhds q0))
    {p : Pt} (hp : ∀ᶠ n in Filter.atTop, p ∈ convexHull ℝ (Set.range (q n))) :
    p ∈ convexHull ℝ (Set.range q0) := by
  rw [Filter.eventually_atTop] at hp
  rcases hp with ⟨N, hN⟩
  have hw_ex : ∀ k : ℕ, ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 4, w i = 1) ∧
      ∑ i : Fin 4, w i • q (k + N) i = p :=
    fun k => (mem_convexHull_range_fin4_iff (q (k + N)) p).mp (hN (k + N) (Nat.le_add_left N k))
  choose w hw0 hw1 hwp using hw_ex
  set Δ : Set (Fin 4 → ℝ) := { u : Fin 4 → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin 4, u i = 1 }
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { u : Fin 4 → ℝ | ∀ i, 0 ≤ u i } := by
      have heq : { u : Fin 4 → ℝ | ∀ i, 0 ≤ u i } = ⋂ i : Fin 4, { u : Fin 4 → ℝ | 0 ≤ u i } := by
        ext u; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { u : Fin 4 → ℝ | ∑ i : Fin 4, u i = 1 } := by
      have hc : Continuous (fun u : Fin 4 → ℝ => ∑ i : Fin 4, u i) := by
        simp_rw [Fin.sum_univ_four]
        exact (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)).add
          (continuous_apply 3)
      exact isClosed_eq hc continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Metric.closedBall (0 : Fin 4 → ℝ) 1 := by
    intro u ⟨hu0, hu1⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hu0 i), ← hu1]
    exact Finset.single_le_sum (fun j _ => hu0 j) (Finset.mem_univ i)
  have hΔ_comp : IsCompact Δ := (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset hΔ_closed hΔ_sub
  rcases hΔ_comp.tendsto_subseq (fun k => ⟨hw0 k, hw1 k⟩) with ⟨w0, hw0_mem, φ, hφ, hw_lim⟩
  have hq_lim : Filter.Tendsto (fun k => q (φ k + N)) Filter.atTop (nhds q0) :=
    ht.comp ((Filter.tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hsum_lim : Filter.Tendsto (fun k => ∑ i : Fin 4, w (φ k) i • q (φ k + N) i)
      Filter.atTop (nhds (∑ i : Fin 4, w0 i • q0 i)) := by
    simp_rw [Fin.sum_univ_four]
    have hterm : ∀ i : Fin 4, Filter.Tendsto (fun k => w (φ k) i • q (φ k + N) i)
        Filter.atTop (nhds (w0 i • q0 i)) := fun i =>
      ((continuous_apply i).continuousAt.tendsto.comp hw_lim).smul
        ((continuous_apply i).continuousAt.tendsto.comp hq_lim)
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
  have hconst_lim : Filter.Tendsto (fun k => ∑ i : Fin 4, w (φ k) i • q (φ k + N) i)
      Filter.atTop (nhds p) := by
    have heq : (fun k => ∑ i : Fin 4, w (φ k) i • q (φ k + N) i) = fun _ => p :=
      funext fun k => hwp (φ k)
    rw [heq]
    exact tendsto_const_nhds
  have hp_eq : ∑ i : Fin 4, w0 i • q0 i = p := tendsto_nhds_unique hsum_lim hconst_lim
  exact (mem_convexHull_range_fin4_iff q0 p).mpr ⟨w0, hw0_mem.1, hw0_mem.2, hp_eq⟩

/-- Lemma 3.1 Part 2 (parameterized core): given a maximizer `K` of `qVal K / area K` with
`area K < qVal K`, every extreme point `x ∈ K` occurs as the side-0 midpoint of an optimal
genuine quadrilateral enclosure of `K`. -/
theorem extreme_point_is_midpoint_core {K : Set Pt} (hK : Body K)
    (hK_lt : area K < qVal K)
    (hK_max : ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K)
    {x : Pt} (hx : x ∈ K.extremePoints ℝ)
    (harea_weak : ∀ q : Fin 4 → Pt, IsWeakCCWQuad q →
      area (convexHull ℝ (Set.range q)) = quadArea2 q / 2)
    (hcontract : ∃ B : Set Pt, Body B ∧ B ⊆ interior K ∧ area K < qVal B)
    (hstrict_area : ∀ L : Set Pt, IsClosed L → L ⊆ K → x ∉ L → area L < area K)
    (hattain : ∀ L : Set Pt, Body L → area L < qVal L → ∃ q : Fin 4 → Pt, IsOptimalQuad L q)
    (hbound : ∀ (B : Set Pt), Body B → ∀ M : ℝ, ∃ R : ℝ,
      ∀ q : Fin 4 → Pt, B ⊆ convexHull ℝ (Set.range q) →
        area (convexHull ℝ (Set.range q)) ≤ M → ∀ i : Fin 4, ‖q i‖ ≤ R)
    (hgenuine : ∀ q : Fin 4 → Pt, IsWeakCCWQuad q → K ⊆ convexHull ℝ (Set.range q) →
      area (convexHull ℝ (Set.range q)) = qVal K → IsStrictCCWQuad q) :
    ∃ q : Fin 4 → Pt, IsOptimalQuad K q ∧ quadMidpoint q 0 = x := by
  have harea : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2 :=
    fun q' hq' => harea_weak q' hq'.isWeak
  rcases hcontract with ⟨B, hB, hBK, hqB⟩
  have hAK_pos : 0 < area K := area_pos_of_body hK
  have hqK_pos : 0 < qVal K := lt_trans hAK_pos hK_lt
  have hstep : ∀ n : ℕ, ∃ q : Fin 4 → Pt,
      IsOptimalQuad (Ldelta B K x (1 / ((n : ℝ) + 1))) q ∧
      dist (quadMidpoint q 0) x ≤ 1 / ((n : ℝ) + 1) ∧
      qVal (Ldelta B K x (1 / ((n : ℝ) + 1))) < qVal K := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    set L := Ldelta B K x δ
    have hL : Body L := Ldelta_body hB hK x δ
    have hAL_pos : 0 < area L := area_pos_of_body hL
    have hAL_lt : area L < area K :=
      hstrict_area L hL.compact.isClosed (Ldelta_subset hK hBK x δ)
        (extremePoint_not_mem_Ldelta hK hBK hx hδ)
    have hBL : B ⊆ L := Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)
    have hqBL : qVal B ≤ qVal L := qVal_mono hBL hL.compact
    have hL_lt : area L < qVal L := lt_trans hAL_lt (lt_of_lt_of_le hqB hqBL)
    have hqL_lt : qVal L < qVal K := by
      have hratio := hK_max L hL
      have hmul : qVal L ≤ qVal K * (area L / area K) := by
        rw [div_le_div_iff₀ hAL_pos hAK_pos] at hratio
        rw [mul_div_assoc', le_div_iff₀ hAK_pos]
        linarith
      have hfrac : area L / area K < 1 := (div_lt_one hAK_pos).mpr hAL_lt
      nlinarith
    rcases hattain L hL hL_lt with ⟨q0, hq0⟩
    have hnot_sub : ¬ K ⊆ convexHull ℝ (Set.range q0) := by
      intro hsub
      have hle := qVal_le_area_of_subset hsub
      rw [hq0.2.2] at hle
      linarith
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨y, hyK, hy_notQ⟩
    rw [convexHull_strictCCWQuad_eq_halfPlanes hq0.1] at hy_notQ
    change ¬ ∀ i : Fin 4, 0 ≤ det2 (q0 (i + 1) - q0 i) (y - q0 i) at hy_notQ
    push Not at hy_notQ
    rcases hy_notQ with ⟨i, hy_excl⟩
    set q := shiftQuad q0 i
    have hq_ccw : IsStrictCCWQuad q := shiftQuad_isStrictCCW hq0.1 i
    have hq_opt : IsOptimalQuad L q :=
      ⟨hq_ccw, by simpa [q, shiftQuad_range] using hq0.2.1,
        by simpa [q, shiftQuad_range] using hq0.2.2⟩
    have hmid_L : quadMidpoint q 0 ∈ L :=
      (midpoint_must_contact hL.convex hL.compact harea hq_opt 0).1
    have hy_excl0 : det2 (q (0 + 1) - q 0) (y - q 0) < 0 := by
      have h1 : q (0 + 1) = q0 (i + 1) := by simp [q, shiftQuad, add_comm]
      have h0 : q 0 = q0 i := by simp [q, shiftQuad]
      rw [h1, h0]
      exact hy_excl
    have hdist : dist (quadMidpoint q 0) x ≤ δ :=
      excluded_side_midpoint_dist_le hK hBK hq_ccw hq_opt.2.1 hmid_L hyK hy_excl0
    exact ⟨q, hq_opt, hdist, hqL_lt⟩
  choose q hq_opt hdist hqL_lt using hstep
  have hBsub : ∀ n, B ⊆ convexHull ℝ (Set.range (q n)) := fun n =>
    Set.Subset.trans (Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)) (hq_opt n).2.1
  have hArea_le : ∀ n, area (convexHull ℝ (Set.range (q n))) ≤ qVal K := fun n => by
    rw [(hq_opt n).2.2]
    exact le_of_lt (hqL_lt n)
  rcases hbound B hB (qVal K) with ⟨R, hR⟩
  have hmem : ∀ n : ℕ, q n ∈ Metric.closedBall (0 : Fin 4 → Pt) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR0 : 0 ≤ R := le_trans (norm_nonneg (q 0 0)) (hR (q 0) (hBsub 0) (hArea_le 0) 0)
    rw [pi_norm_le_iff_of_nonneg hR0]
    exact hR (q n) (hBsub n) (hArea_le n)
  rcases (isCompact_closedBall (0 : Fin 4 → Pt) R).tendsto_subseq hmem with
    ⟨q0, _, φ, hφ, hlim⟩
  have hmid_x : quadMidpoint q0 0 = x := by
    have hlim_mid : Filter.Tendsto (fun n => quadMidpoint (q (φ n)) 0) Filter.atTop
        (nhds (quadMidpoint q0 0)) := by
      unfold quadMidpoint
      exact (((continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hlim).add
        ((continuous_apply (1 : Fin 4)).continuousAt.tendsto.comp hlim)).const_smul (1 / 2 : ℝ)
    have hlim_x : Filter.Tendsto (fun n => quadMidpoint (q (φ n)) 0) Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hge : N ≤ φ n := le_trans hn (hφ.id_le n)
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
      exact lt_of_le_of_lt (le_trans (hdist (φ n)) hinv) hN
    exact tendsto_nhds_unique hlim_mid hlim_x
  have hKq0 : K ⊆ convexHull ℝ (Set.range q0) := by
    intro p hpK
    by_cases hpx : p = x
    · rw [hpx, ← hmid_x]
      unfold quadMidpoint
      have hcomb : (1 / 2 : ℝ) • (q0 0 + q0 (0 + 1)) = (1 / 2 : ℝ) • q0 0 + (1 / 2 : ℝ) • q0 1 := by
        ext <;> simp
      rw [hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_range_self 0))
        (subset_convexHull ℝ _ (Set.mem_range_self 1)) (by norm_num) (by norm_num) (by norm_num)
    · have hdp : 0 < dist p x := dist_pos.mpr hpx
      rcases exists_nat_one_div_lt hdp with ⟨N, hN⟩
      refine mem_convexHull_of_tendsto hlim ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hge : N ≤ φ n := le_trans hn (hφ.id_le n)
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
      have hnot_ball : p ∉ Metric.ball x (1 / ((φ n : ℝ) + 1)) := by
        rw [Metric.mem_ball]
        linarith
      exact (hq_opt (φ n)).2.1 (subset_convexHull ℝ _ (Or.inr ⟨hpK, hnot_ball⟩))
  have hweak_q0 : IsWeakCCWQuad q0 := by
    intro i
    have hlim_det : Filter.Tendsto
        (fun n => det2 (q (φ n) (i + 1) - q (φ n) i) (q (φ n) (i + 2) - q (φ n) i))
        Filter.atTop
        (nhds (det2 (q0 (i + 1) - q0 i) (q0 (i + 2) - q0 i))) := by
      have hc : Continuous (fun r : Fin 4 → Pt => det2 (r (i + 1) - r i) (r (i + 2) - r i)) := by
        unfold det2; fun_prop
      exact hc.continuousAt.tendsto.comp hlim
    exact ge_of_tendsto' hlim_det fun n => le_of_lt ((hq_opt (φ n)).1 i)
  have harea_le_q0 : area (convexHull ℝ (Set.range q0)) ≤ qVal K := by
    rw [harea_weak q0 hweak_q0]
    have hlim_area : Filter.Tendsto (fun n => quadArea2 (q (φ n)) / 2)
        Filter.atTop (nhds (quadArea2 q0 / 2)) := by
      have hc : Continuous (fun r : Fin 4 → Pt => quadArea2 r / 2) := by
        unfold quadArea2 det2; fun_prop
      exact hc.continuousAt.tendsto.comp hlim
    exact le_of_tendsto' hlim_area fun n => by
      rw [← harea (q (φ n)) (hq_opt (φ n)).1]
      exact hArea_le (φ n)
  have harea_q0 : area (convexHull ℝ (Set.range q0)) = qVal K :=
    le_antisymm harea_le_q0 (qVal_le_area_of_subset hKq0)
  have hstrict_q0 : IsStrictCCWQuad q0 := hgenuine q0 hweak_q0 hKq0 harea_q0
  exact ⟨q0, ⟨hstrict_q0, hKq0, harea_q0⟩, hmid_x⟩

/-- Lemma 3.1 Part 2 (with built-in strict area monotonicity and `x ∉ L_δ`). -/
theorem extreme_point_is_midpoint {K : Set Pt} (hK : Body K)
    (hK_lt : area K < qVal K)
    (hK_max : ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K)
    {x : Pt} (hx : x ∈ K.extremePoints ℝ)
    (harea_weak : ∀ q : Fin 4 → Pt, IsWeakCCWQuad q →
      area (convexHull ℝ (Set.range q)) = quadArea2 q / 2)
    (hcontract : ∃ B : Set Pt, Body B ∧ B ⊆ interior K ∧ area K < qVal B)
    (hattain : ∀ L : Set Pt, Body L → area L < qVal L → ∃ q : Fin 4 → Pt, IsOptimalQuad L q)
    (hbound : ∀ (B : Set Pt), Body B → ∀ M : ℝ, ∃ R : ℝ,
      ∀ q : Fin 4 → Pt, B ⊆ convexHull ℝ (Set.range q) →
        area (convexHull ℝ (Set.range q)) ≤ M → ∀ i : Fin 4, ‖q i‖ ≤ R)
    (hgenuine : ∀ q : Fin 4 → Pt, IsWeakCCWQuad q → K ⊆ convexHull ℝ (Set.range q) →
      area (convexHull ℝ (Set.range q)) = qVal K → IsStrictCCWQuad q) :
    ∃ q : Fin 4 → Pt, IsOptimalQuad K q ∧ quadMidpoint q 0 = x :=
  extreme_point_is_midpoint_core hK hK_lt hK_max hx harea_weak hcontract
    (fun _ hLc hLK hxL => area_strict_mono_of_closed_ssubset hK hLc hLK hx.1 hxL)
    hattain hbound hgenuine

end KuperbergArea
