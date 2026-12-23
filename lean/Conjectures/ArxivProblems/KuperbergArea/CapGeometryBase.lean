import Conjectures.ArxivProblems.KuperbergArea.Defs

open scoped BigOperators

namespace KuperbergArea

/-! ### Section 1: 2D Determinant, Shoelace, and Measure Primitives -/

lemma cg_det2_plucker (a b c d : Pt) :
    det2 a b * det2 c d = det2 a c * det2 b d - det2 a d * det2 b c := by
  unfold det2; ring

lemma cg_det2_cramer (u v w : Pt) :
    det2 v w • u = det2 u w • v - det2 u v • w := by
  ext <;> simp [det2] <;> ring

lemma cg_det2_neg_left (u v : Pt) : det2 (-u) v = -det2 u v := by
  unfold det2; simp; ring

lemma cg_det2_neg_right (u v : Pt) : det2 u (-v) = -det2 u v := by
  unfold det2; simp; ring

lemma cg_det2_collinear_add {X Y Z : Pt} (h : det2 (Y - X) (Z - X) = 0) :
    det2 X Y + det2 Y Z = det2 X Z := by
  unfold det2 at h ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  linarith

lemma cg_parallel_of_det2_zero {u v w : Pt} (huv : det2 u v ≠ 0) (hvw : det2 v w = 0) :
    w = (det2 u w / det2 u v) • v := by
  have hc := cg_det2_cramer w u v
  rw [det2_antisymm w v, hvw, neg_zero, zero_smul, zero_sub, det2_antisymm w u] at hc
  have hmul : det2 u v • w = det2 u w • v := by rw [hc]; module
  ext
  · have h1 := congr_arg Prod.fst hmul
    simp only [Prod.smul_fst, smul_eq_mul] at h1 ⊢
    field_simp [huv]; linarith
  · have h2 := congr_arg Prod.snd hmul
    simp only [Prod.smul_snd, smul_eq_mul] at h2 ⊢
    field_simp [huv]; linarith

lemma cg_det2_collinear_on_line {O v X Y Z : Pt} (hv : v ≠ 0)
    (hX : det2 v (X - O) = 0) (hY : det2 v (Y - O) = 0) (hZ : det2 v (Z - O) = 0) :
    det2 X Y + det2 Y Z = det2 X Z := by
  apply cg_det2_collinear_add
  have h1 : det2 v (Y - X) = 0 := by
    have : Y - X = (Y - O) - (X - O) := by abel
    rw [this, det2_sub_right, hY, hX, sub_zero]
  have h2 : det2 v (Z - X) = 0 := by
    have : Z - X = (Z - O) - (X - O) := by abel
    rw [this, det2_sub_right, hZ, hX, sub_zero]
  have hvn : det2 (rot90 v) v ≠ 0 := by
    rw [det2_rot90_left]; unfold dot2; intro h0
    apply hv; ext <;> simp <;> nlinarith
  rw [cg_parallel_of_det2_zero hvn h1, cg_parallel_of_det2_zero hvn h2,
    det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]

def quadDoubleArea (A B C D : Pt) : ℝ :=
  det2 A B + det2 B C + det2 C D + det2 D A

def pentagonDoubleArea (V : Fin 5 → Pt) : ℝ :=
  ∑ i : Fin 5, det2 (V i) (V (i + 1))

lemma cg_quadDoubleArea_eq_tri_sum (A B C D : Pt) :
    quadDoubleArea A B C D = det2 (B - A) (C - A) + det2 (C - A) (D - A) := by
  unfold quadDoubleArea det2; simp; ring

lemma cg_quadDoubleArea_cyclic (A B C D : Pt) :
    quadDoubleArea B C D A = quadDoubleArea A B C D := by
  unfold quadDoubleArea; ring

lemma cg_quadDoubleArea_affine_map (O v1 v2 A B C D : Pt) :
    let f : Pt → Pt := fun p => O + p.1 • v1 + p.2 • v2
    quadDoubleArea (f A) (f B) (f C) (f D) = det2 v1 v2 * quadDoubleArea A B C D := by
  intro f
  simp only [f, quadDoubleArea, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

lemma cg_affine_comb_sub (O x y : Pt) {a b : ℝ} (hab : a + b = 1) :
    a • x + b • y - O = a • (x - O) + b • (y - O) := by
  calc a • x + b • y - O = a • x + b • y - (a + b) • O := by rw [hab, one_smul]
    _ = a • (x - O) + b • (y - O) := by module

lemma cg_convex_det2_le (O v : Pt) (c : ℝ) :
    Convex ℝ { X : Pt | det2 (X - O) v ≤ c } := by
  intro x hx y hy a b ha hb hab
  change det2 (a • x + b • y - O) v ≤ c
  rw [cg_affine_comb_sub O x y hab, det2_add_left, det2_smul_left, det2_smul_left]
  calc a * det2 (x - O) v + b * det2 (y - O) v
      ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by linear_combination c * hab

lemma cg_convex_det2_ge (O v : Pt) (c : ℝ) :
    Convex ℝ { X : Pt | c ≤ det2 (X - O) v } := by
  intro x hx y hy a b ha hb hab
  change c ≤ det2 (a • x + b • y - O) v
  rw [cg_affine_comb_sub O x y hab, det2_add_left, det2_smul_left, det2_smul_left]
  calc c = a * c + b * c := by linear_combination -c * hab
    _ ≤ a * det2 (x - O) v + b * det2 (y - O) v := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma cg_convex_fst_le (c : ℝ) : Convex ℝ { p : Pt | p.1 ≤ c } := by
  intro x hx y hy a b ha hb hab
  change a * x.1 + b * y.1 ≤ c
  calc a * x.1 + b * y.1 ≤ a * c + b * c := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by linear_combination c * hab

lemma cg_convex_fst_ge (c : ℝ) : Convex ℝ { p : Pt | c ≤ p.1 } := by
  intro x hx y hy a b ha hb hab
  change c ≤ a * x.1 + b * y.1
  calc c = a * c + b * c := by linear_combination -c * hab
    _ ≤ a * x.1 + b * y.1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma cg_area_nonneg (S : Set Pt) : 0 ≤ area S := ENNReal.toReal_nonneg

lemma cg_area_mono {S T : Set Pt} (hST : S ⊆ T) (hT : MeasureTheory.volume T ≠ ⊤) :
    area S ≤ area T := ENNReal.toReal_mono hT (MeasureTheory.measure_mono hST)

private lemma cg_area_union_of_inter_null {S T : Set Pt} (hT : MeasurableSet T)
    (hST : MeasureTheory.volume (S ∩ T) = 0)
    (hSf : MeasureTheory.volume S ≠ ⊤) (hTf : MeasureTheory.volume T ≠ ⊤) :
    area (S ∪ T) = area S + area T := by
  unfold area
  have hU : MeasureTheory.volume (S ∪ T) + MeasureTheory.volume (S ∩ T) =
      MeasureTheory.volume S + MeasureTheory.volume T :=
    MeasureTheory.measure_union_add_inter S hT
  rw [hST, add_zero] at hU
  rw [hU, ENNReal.toReal_add hSf hTf]

private lemma volume_image_add_left (O : Pt) (S : Set Pt) :
    MeasureTheory.volume ((fun u => O + u) '' S) = MeasureTheory.volume S := by
  have hEq : (fun u => O + u) '' S = (fun x => -O + x) ⁻¹' S := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, h⟩ => by rwa [← h, neg_add_cancel_left], fun hx => ⟨-O + x, hx, by abel⟩⟩
  rw [hEq, MeasureTheory.measure_preimage_add]

lemma cg_volume_line_zero (O v : Pt) (hv : v ≠ 0) :
    MeasureTheory.volume { X : Pt | det2 (X - O) v = 0 } = 0 := by
  let f : Pt →ₗ[ℝ] ℝ :=
    { toFun := fun u => det2 u v
      map_add' := fun a b => det2_add_left a b v
      map_smul' := fun c a => by simp [det2_smul_left] }
  let S : Submodule ℝ Pt := LinearMap.ker f
  have hne : S ≠ ⊤ := by
    intro htop
    have h0 : det2 (rot90 v) v = 0 := by change rot90 v ∈ S; rw [htop]; trivial
    rw [det2_rot90_left] at h0
    have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := by unfold dot2 at h0; linarith
    apply hv; ext <;> simp <;> nlinarith
  have hEq : { X : Pt | det2 (X - O) v = 0 } = (fun u => O + u) '' (S : Set Pt) := by
    ext X
    refine ⟨fun hX => ⟨X - O, hX, by dsimp only; rw [add_comm, sub_add_cancel]⟩, fun ⟨u, hu, h⟩ => ?_⟩
    rw [← h]; change det2 (O + u - O) v = 0; rw [add_sub_cancel_left]; exact hu
  rw [hEq, volume_image_add_left]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hne

lemma cg_area_union_of_sep_line {S T : Set Pt} {O v : Pt} (hv : v ≠ 0)
    (hT : MeasurableSet T) (hSf : MeasureTheory.volume S ≠ ⊤) (hTf : MeasureTheory.volume T ≠ ⊤)
    (hS : S ⊆ { X : Pt | 0 ≤ det2 (X - O) v }) (hT' : T ⊆ { X : Pt | det2 (X - O) v ≤ 0 }) :
    area (S ∪ T) = area S + area T := by
  apply cg_area_union_of_inter_null hT _ hSf hTf
  apply MeasureTheory.measure_mono_null _ (cg_volume_line_zero O v hv)
  rintro X ⟨h1, h2⟩
  have ha : 0 ≤ det2 (X - O) v := hS h1
  have hb : det2 (X - O) v ≤ 0 := hT' h2
  change det2 (X - O) v = 0; linarith

private def stdLinMap (v1 v2 : Pt) : Pt →ₗ[ℝ] Pt where
  toFun p := p.1 • v1 + p.2 • v2
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private def ptEquivFin2 : Pt ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

private lemma det_stdLinMap (v1 v2 : Pt) : LinearMap.det (stdLinMap v1 v2) = det2 v1 v2 := by
  let b : Module.Basis (Fin 2) ℝ Pt := Module.Basis.ofEquivFun ptEquivFin2
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, stdLinMap, LinearMap.coe_mk, AddHom.coe_mk,
    b, Module.Basis.ofEquivFun_repr_apply, ptEquivFin2, LinearEquiv.coe_mk, det2]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cg_area_image_affine_eq (O v1 v2 : Pt) (S : Set Pt) :
    area ((fun p : Pt => O + p.1 • v1 + p.2 • v2) '' S) = |det2 v1 v2| * area S := by
  have hcomp : (fun p : Pt => O + p.1 • v1 + p.2 • v2) '' S =
      (fun u => O + u) '' ((stdLinMap v1 v2) '' S) := by
    ext x; simp only [Set.mem_image, stdLinMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨_, ⟨p, hp, rfl⟩, by rw [← h]; abel⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, h⟩ => ⟨p, hp, by rw [← h]; abel⟩⟩
  unfold area
  rw [hcomp, volume_image_add_left, MeasureTheory.Measure.addHaar_image_linearMap,
    det_stdLinMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private def stdTriangle : Set Pt := { p : Pt | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 }

private lemma volume_stdTriangle : MeasureTheory.volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  have hm : MeasurableSet stdTriangle :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  rw [MeasureTheory.Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' stdTriangle) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' stdTriangle = Set.Icc 0 (1 - x) := by
        ext y; simp only [Set.mem_preimage, stdTriangle, Set.mem_Icc]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨hx.1, h1, by linarith⟩⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' stdTriangle = ∅ := by
        ext y; simp only [Set.mem_preimage, stdTriangle, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [hset, MeasureTheory.measure_empty]
  simp_rw [hslice]
  rw [MeasureTheory.lintegral_indicator measurableSet_Icc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    congr 1
    rw [intervalIntegral.integral_sub hi1 hi2]
    simp [integral_id]; norm_num
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    change (0 : ℝ) ≤ 1 - x; linarith [hx.2]

private lemma convexHull_triangle_eq_image (A B C : Pt) :
    convexHull ℝ ({A, B, C} : Set Pt) =
      (fun p : Pt => A + p.1 • (B - A) + p.2 • (C - A)) '' stdTriangle := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro x (rfl | rfl | rfl)
      · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by simp⟩
      · exact ⟨(1, 0), ⟨zero_le_one, le_rfl, by norm_num⟩, by simp⟩
      · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, by norm_num⟩, by simp⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
      refine ⟨(a * p.1 + b * q.1, a * p.2 + b * q.2),
        ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1], by nlinarith [hp.2.2, hq.2.2]⟩, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        linear_combination -A.1 * hab
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        linear_combination -A.2 * hab
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({A, B, C} : Set Pt)
    by_cases h0 : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simpa [hs0, ht0] using hA
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hBC := hconv hB hC (div_nonneg hs (le_of_lt hpos)) (div_nonneg ht (le_of_lt hpos))
        (by rw [← add_div, div_self (ne_of_gt hpos)])
      have hmem := hconv hA hBC (by linarith : 0 ≤ 1 - (s + t)) (le_of_lt hpos) (by ring)
      convert hmem using 1
      ext <;> simp <;> field_simp [ne_of_gt hpos] <;> ring

lemma cg_area_triangle (A B C : Pt) :
    area (convexHull ℝ ({A, B, C} : Set Pt)) = |det2 (B - A) (C - A)| / 2 := by
  rw [convexHull_triangle_eq_image, cg_area_image_affine_eq]
  unfold area; rw [volume_stdTriangle, ENNReal.toReal_ofReal (by norm_num)]; ring

lemma cg_area_triangle_of_nonneg {A B C : Pt} (h : 0 ≤ det2 (B - A) (C - A)) :
    area (convexHull ℝ ({A, B, C} : Set Pt)) = det2 (B - A) (C - A) / 2 := by
  rw [cg_area_triangle, abs_of_nonneg h]

lemma cg_mem_convexHull_triangle_iff {A B C X : Pt} (h : 0 < det2 (B - A) (C - A)) :
    X ∈ convexHull ℝ ({A, B, C} : Set Pt) ↔
      det2 (X - A) (B - A) ≤ 0 ∧ det2 (X - B) (C - B) ≤ 0 ∧ det2 (X - C) (A - C) ≤ 0 := by
  rw [convexHull_triangle_eq_image]
  have hD : det2 (B - A) (C - A) ≠ 0 := ne_of_gt h
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have h1 : det2 (A + s • (B - A) + t • (C - A) - A) (B - A) = -t * det2 (B - A) (C - A) := by
      unfold det2; simp; ring
    have h2 : det2 (A + s • (B - A) + t • (C - A) - B) (C - B) =
        -(1 - s - t) * det2 (B - A) (C - A) := by unfold det2; simp; ring
    have h3 : det2 (A + s • (B - A) + t • (C - A) - C) (A - C) = -s * det2 (B - A) (C - A) := by
      unfold det2; simp; ring
    rw [h1, h2, h3]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    let D := det2 (B - A) (C - A)
    let s := -det2 (X - C) (A - C) / D
    let t := -det2 (X - A) (B - A) / D
    have hsum : det2 (X - A) (B - A) + det2 (X - B) (C - B) + det2 (X - C) (A - C) = -D := by
      unfold D det2; simp; ring
    refine ⟨(s, t), ⟨div_nonneg (by linarith) (le_of_lt h),
      div_nonneg (by linarith) (le_of_lt h), by dsimp only [s, t]; rw [← add_div, div_le_one h]; linarith⟩, ?_⟩
    have hD' : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := by simpa [det2] using hD
    ext
    · simp only [s, t, D, det2, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hD']; ring
    · simp only [s, t, D, det2, Prod.snd_add, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hD']; ring

private lemma isCompact_convexHull_fin {n : ℕ} (f : Fin n → Pt) :
    IsCompact (convexHull ℝ (Set.range f)) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range f)

lemma cg_isCompact_convexHull_triple (A B C : Pt) :
    IsCompact (convexHull ℝ ({A, B, C} : Set Pt)) :=
  (show ({A, B, C} : Set Pt).Finite by simp).isCompact_convexHull (𝕜 := ℝ)

private lemma volume_convexHull_fin_ne_top {n : ℕ} (f : Fin n → Pt) :
    MeasureTheory.volume (convexHull ℝ (Set.range f)) ≠ ⊤ :=
  (isCompact_convexHull_fin f).measure_lt_top.ne

lemma cg_volume_convexHull_triple_ne_top (A B C : Pt) :
    MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Pt)) ≠ ⊤ :=
  (cg_isCompact_convexHull_triple A B C).measure_lt_top.ne

lemma cg_qVal_le_of_subset {K : Set Pt} {q : Fin 4 → Pt}
    (hK : K ⊆ convexHull ℝ (Set.range q)) :
    qVal K ≤ area (convexHull ℝ (Set.range q)) := by
  unfold qVal
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ cg_area_nonneg _⟩ ⟨q, hK, rfl⟩

private lemma area_strictConvexQuad {Q : Fin 4 → Pt}
    (ha : 0 < det2 (Q 1 - Q 0) (Q 2 - Q 0))
    (hb : 0 < det2 (Q 2 - Q 0) (Q 3 - Q 0))
    (hc : 0 < det2 (Q 2 - Q 1) (Q 3 - Q 1))
    (hd : 0 < det2 (Q 1 - Q 0) (Q 3 - Q 0)) :
    area (convexHull ℝ (Set.range Q)) = quadDoubleArea (Q 0) (Q 1) (Q 2) (Q 3) / 2 := by
  let H := { X : Pt | det2 (X - Q 0) (Q 1 - Q 0) ≤ 0 } ∩
    { X : Pt | det2 (X - Q 1) (Q 2 - Q 1) ≤ 0 } ∩
    { X : Pt | det2 (X - Q 2) (Q 3 - Q 2) ≤ 0 } ∩
    { X : Pt | det2 (X - Q 3) (Q 0 - Q 3) ≤ 0 }
  have hQ_sub_H : convexHull ℝ (Set.range Q) ⊆ H := by
    apply convexHull_min _ (((cg_convex_det2_le _ _ 0).inter (cg_convex_det2_le _ _ 0)).inter
      (cg_convex_det2_le _ _ 0) |>.inter (cg_convex_det2_le _ _ 0))
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · refine ⟨⟨⟨by simp [det2], ?_⟩, ?_⟩, by change det2 (Q 0 - Q 3) (Q 0 - Q 3) ≤ 0; rw [det2_self]⟩
      · change det2 (Q 0 - Q 1) (Q 2 - Q 1) ≤ 0
        have : det2 (Q 0 - Q 1) (Q 2 - Q 1) = -det2 (Q 1 - Q 0) (Q 2 - Q 0) := by
          unfold det2; simp; ring
        linarith
      · change det2 (Q 0 - Q 2) (Q 3 - Q 2) ≤ 0
        have : det2 (Q 0 - Q 2) (Q 3 - Q 2) = -det2 (Q 2 - Q 0) (Q 3 - Q 0) := by
          unfold det2; simp; ring
        linarith
    · refine ⟨⟨⟨by change det2 (Q 1 - Q 0) (Q 1 - Q 0) ≤ 0; rw [det2_self], by simp [det2]⟩, ?_⟩, ?_⟩
      · change det2 (Q 1 - Q 2) (Q 3 - Q 2) ≤ 0
        have : det2 (Q 1 - Q 2) (Q 3 - Q 2) = -det2 (Q 2 - Q 1) (Q 3 - Q 1) := by
          unfold det2; simp; ring
        linarith
      · change det2 (Q 1 - Q 3) (Q 0 - Q 3) ≤ 0
        have : det2 (Q 1 - Q 3) (Q 0 - Q 3) = -det2 (Q 1 - Q 0) (Q 3 - Q 0) := by
          unfold det2; simp; ring
        linarith
    · refine ⟨⟨⟨?_, by change det2 (Q 2 - Q 1) (Q 2 - Q 1) ≤ 0; rw [det2_self]⟩, by simp [det2]⟩, ?_⟩
      · change det2 (Q 2 - Q 0) (Q 1 - Q 0) ≤ 0; rw [det2_antisymm]; linarith
      · change det2 (Q 2 - Q 3) (Q 0 - Q 3) ≤ 0
        have : det2 (Q 2 - Q 3) (Q 0 - Q 3) = -det2 (Q 2 - Q 0) (Q 3 - Q 0) := by
          unfold det2; simp; ring
        linarith
    · refine ⟨⟨⟨?_, ?_⟩, by change det2 (Q 3 - Q 2) (Q 3 - Q 2) ≤ 0; rw [det2_self]⟩, by simp [det2]⟩
      · change det2 (Q 3 - Q 0) (Q 1 - Q 0) ≤ 0; rw [det2_antisymm]; linarith
      · change det2 (Q 3 - Q 1) (Q 2 - Q 1) ≤ 0; rw [det2_antisymm]; linarith
  have hH_sub_U : H ⊆ convexHull ℝ ({Q 0, Q 1, Q 2} : Set Pt) ∪
      convexHull ℝ ({Q 0, Q 2, Q 3} : Set Pt) := by
    rintro X ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    by_cases hd0 : 0 ≤ det2 (X - Q 0) (Q 2 - Q 0)
    · left; rw [cg_mem_convexHull_triangle_iff ha]
      refine ⟨h0, h1, ?_⟩
      have : det2 (X - Q 2) (Q 0 - Q 2) = -det2 (X - Q 0) (Q 2 - Q 0) := by
        unfold det2; simp; ring
      linarith
    · right; rw [cg_mem_convexHull_triangle_iff hb]
      exact ⟨le_of_not_ge hd0, h2, h3⟩
  have hU_sub_Q : convexHull ℝ ({Q 0, Q 1, Q 2} : Set Pt) ∪
      convexHull ℝ ({Q 0, Q 2, Q 3} : Set Pt) ⊆ convexHull ℝ (Set.range Q) :=
    Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
      (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
  have hEq : convexHull ℝ (Set.range Q) =
      convexHull ℝ ({Q 0, Q 1, Q 2} : Set Pt) ∪ convexHull ℝ ({Q 0, Q 2, Q 3} : Set Pt) :=
    Set.Subset.antisymm (hQ_sub_H.trans hH_sub_U) hU_sub_Q
  have hv : Q 2 - Q 0 ≠ 0 := by intro h0; rw [h0] at ha; simp [det2] at ha
  rw [hEq, cg_area_union_of_sep_line hv (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet
    (cg_volume_convexHull_triple_ne_top _ _ _) (cg_volume_convexHull_triple_ne_top _ _ _)]
  · rw [cg_area_triangle_of_nonneg (le_of_lt ha), cg_area_triangle_of_nonneg (le_of_lt hb),
      cg_quadDoubleArea_eq_tri_sum]; ring
  · apply convexHull_min _ (cg_convex_det2_ge (Q 0) (Q 2 - Q 0) 0)
    rintro x (rfl | rfl | rfl)
    · change 0 ≤ det2 (Q 0 - Q 0) _; simp [det2]
    · exact le_of_lt ha
    · change 0 ≤ det2 (Q 2 - Q 0) (Q 2 - Q 0); rw [det2_self]
  · apply convexHull_min _ (cg_convex_det2_le (Q 0) (Q 2 - Q 0) 0)
    rintro x (rfl | rfl | rfl)
    · change det2 (Q 0 - Q 0) _ ≤ 0; simp [det2]
    · change det2 (Q 2 - Q 0) (Q 2 - Q 0) ≤ 0; rw [det2_self]
    · change det2 (Q 3 - Q 0) (Q 2 - Q 0) ≤ 0; rw [det2_antisymm]; linarith

/-! ### Section 2: Pentagon Vertex Geometry & (5.3) Determinant Identities -/

def edgeVec (V : Fin 5 → Pt) (i : Fin 5) : Pt := V (i + 1) - V i
def diagVec (V : Fin 5 → Pt) (i : Fin 5) : Pt := edgeVec V (i - 1) + edgeVec V i
def earD (V : Fin 5 → Pt) (i : Fin 5) : ℝ := det2 (edgeVec V (i - 1)) (edgeVec V i)
def earT (V : Fin 5 → Pt) (i : Fin 5) : ℝ := det2 (edgeVec V (i - 1)) (edgeVec V (i + 1))
def Rminus (V : Fin 5 → Pt) (i : Fin 5) : ℝ := pentagonDoubleArea V - earD V i - earD V (i - 2)
def Rplus (V : Fin 5 → Pt) (i : Fin 5) : ℝ := pentagonDoubleArea V - earD V i - earD V (i + 2)
def yHeight (V : Fin 5 → Pt) (j : Fin 5) (Y : Pt) : ℝ := det2 (Y - V j) (edgeVec V j)
noncomputable def earLambda (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  earT V j / (earD V j * earD V (j + 1))
noncomputable def mPlus (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  earD V j * earD V (j + 1) / (earD V (j + 1) + earT V j)
noncomputable def mPlusRev (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  earD V j * earD V (j + 1) / (earD V j + earT V j)

structure ConvexPentagon (V : Fin 5 → Pt) : Prop where
  hD : ∀ i : Fin 5, 0 < earD V i
  hR : ∀ i : Fin 5, 0 < det2 (diagVec V i) (edgeVec V (i + 1))

lemma cg_fin5_sub1_add1 (i : Fin 5) : (i - 1) + 1 = i := sub_add_cancel i 1
lemma cg_fin5_add1_sub1 (i : Fin 5) : (i + 1) - 1 = i := add_sub_cancel_right i 1
lemma cg_fin5_add1_add1 (i : Fin 5) : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
lemma cg_fin5_add2_sub1 (i : Fin 5) : (i + 2) - 1 = i + 1 := by fin_cases i <;> decide
lemma cg_fin5_add3_sub1 (i : Fin 5) : (i + 3) - 1 = i + 2 := by fin_cases i <;> decide
lemma cg_fin5_add3_add1 (i : Fin 5) : (i + 3) + 1 = i - 1 := by fin_cases i <;> decide
lemma cg_fin5_sub2_eq_add3 (i : Fin 5) : i - 2 = i + 3 := by fin_cases i <;> decide
lemma cg_fin5_sub1_sub1 (i : Fin 5) : (i - 1) - 1 = i + 3 := by fin_cases i <;> decide
lemma cg_fin5_add2_add1 (i : Fin 5) : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
lemma cg_fin5_add2_add2 (i : Fin 5) : (i + 2) + 2 = i - 1 := by fin_cases i <;> decide
lemma cg_fin5_add3_add2 (i : Fin 5) : (i + 3) + 2 = i := by fin_cases i <;> decide
lemma cg_fin5_sub2_add1 (i : Fin 5) : (i - 2) + 1 = i - 1 := by fin_cases i <;> decide
lemma cg_fin5_sub2_sub1 (i : Fin 5) : (i - 2) - 1 = i + 2 := by fin_cases i <;> decide
lemma cg_fin5_add4_eq_sub1 (i : Fin 5) : i + 4 = i - 1 := by fin_cases i <;> decide

lemma pentagonDoubleArea_expand (V : Fin 5 → Pt) (i : Fin 5) :
    pentagonDoubleArea V = det2 (V (i - 1)) (V i) + det2 (V i) (V (i + 1)) +
      det2 (V (i + 1)) (V (i + 2)) + det2 (V (i + 2)) (V (i + 3)) +
      det2 (V (i + 3)) (V (i - 1)) := by
  unfold pentagonDoubleArea
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun k : Fin 5 => det2 (V k) (V (k + 1)))]
  change ∑ k : Fin 5, det2 (V (i + k)) (V ((i + k) + 1)) = _
  simp only [Fin.sum_univ_five, add_zero, cg_fin5_add1_add1,
    cg_fin5_add2_add1, cg_fin5_add3_add1, cg_fin5_add4_eq_sub1, cg_fin5_sub1_add1]
  ring

lemma sum_edgeVec (V : Fin 5 → Pt) : ∑ i : Fin 5, edgeVec V i = 0 := by
  simp only [Fin.sum_univ_five, edgeVec]; ext <;> simp

private lemma edgeVec_sum_from (V : Fin 5 → Pt) (i : Fin 5) :
    edgeVec V (i - 1) + edgeVec V i + edgeVec V (i + 1) + edgeVec V (i + 2) +
      edgeVec V (i + 3) = 0 := by
  have h : ∑ k : Fin 5, edgeVec V (i + k) = 0 := by
    change ∑ k : Fin 5, edgeVec V ((Equiv.addLeft i) k) = 0
    rw [Equiv.sum_comp (Equiv.addLeft i) (edgeVec V)]; exact sum_edgeVec V
  simp only [Fin.sum_univ_five, add_zero, cg_fin5_add4_eq_sub1] at h
  rw [← h]; abel

lemma diagVec_eq_sub (V : Fin 5 → Pt) (i : Fin 5) :
    diagVec V i = V (i + 1) - V (i - 1) := by
  unfold diagVec edgeVec; rw [cg_fin5_sub1_add1]; abel

lemma det2_diagVec_edgeVec_succ (V : Fin 5 → Pt) (i : Fin 5) :
    det2 (diagVec V i) (edgeVec V (i + 1)) = earD V (i + 1) + earT V i := by
  unfold diagVec earD earT; rw [cg_fin5_add1_sub1, det2_add_left]; ring

lemma det2_diagVec_edgeVec_succ_eq_Rminus (V : Fin 5 → Pt) (i : Fin 5) :
    det2 (diagVec V i) (edgeVec V (i + 1)) = Rminus V i := by
  unfold Rminus; rw [pentagonDoubleArea_expand V i, diagVec_eq_sub]
  unfold earD edgeVec
  rw [cg_fin5_sub1_add1, cg_fin5_sub2_eq_add3, cg_fin5_add3_sub1, cg_fin5_add2_add1,
    cg_fin5_add3_add1, cg_fin5_add1_add1]
  unfold det2; simp; ring

lemma det2_edgeVec_add3_diagVec (V : Fin 5 → Pt) (i : Fin 5) :
    det2 (edgeVec V (i + 3)) (diagVec V i) = earD V (i - 1) + earT V (i - 1) := by
  unfold diagVec earD earT; rw [cg_fin5_sub1_sub1, cg_fin5_sub1_add1, det2_add_right]

lemma det2_edgeVec_add3_diagVec_eq_Rplus (V : Fin 5 → Pt) (i : Fin 5) :
    det2 (edgeVec V (i + 3)) (diagVec V i) = Rplus V i := by
  unfold Rplus; rw [pentagonDoubleArea_expand V i, diagVec_eq_sub]
  unfold earD edgeVec
  rw [cg_fin5_sub1_add1, cg_fin5_add2_sub1, cg_fin5_add2_add1, cg_fin5_add3_add1,
    cg_fin5_add1_add1]
  unfold det2; simp; ring

lemma Rplus_eq_Rminus_add2 (V : Fin 5 → Pt) (i : Fin 5) : Rplus V i = Rminus V (i + 2) := by
  unfold Rplus Rminus; rw [show (i + 2) - 2 = i by fin_cases i <;> decide]; ring

lemma Rminus_eq_earD_add_earT (V : Fin 5 → Pt) (i : Fin 5) :
    Rminus V i = earD V (i + 1) + earT V i := by
  rw [← det2_diagVec_edgeVec_succ_eq_Rminus, det2_diagVec_edgeVec_succ]

lemma Rplus_eq_earD_add_earT (V : Fin 5 → Pt) (i : Fin 5) :
    Rplus V i = earD V (i - 1) + earT V (i - 1) := by
  rw [← det2_edgeVec_add3_diagVec_eq_Rplus, det2_edgeVec_add3_diagVec]

lemma ConvexPentagon.Rminus_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    0 < Rminus V i := by rw [← det2_diagVec_edgeVec_succ_eq_Rminus]; exact hP.hR i

lemma ConvexPentagon.Rplus_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    0 < Rplus V i := by rw [Rplus_eq_Rminus_add2]; exact hP.Rminus_pos (i + 2)

lemma ConvexPentagon.edgeVec_ne_zero {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    edgeVec V i ≠ 0 := by
  intro h0; have h := hP.hD i; unfold earD at h; rw [h0] at h; simp [det2] at h

lemma ConvexPentagon.diagVec_ne_zero {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    diagVec V i ≠ 0 := by
  intro h0; have h := hP.hR i; rw [h0] at h; simp [det2] at h

lemma det2_diagVec_edgeVec_add2 (V : Fin 5 → Pt) (j : Fin 5) :
    det2 (diagVec V (j - 1)) (edgeVec V (j + 1)) = earD V (j + 2) - earD V (j + 1) := by
  have hF : diagVec V (j - 1) = -(edgeVec V j + edgeVec V (j + 1) + edgeVec V (j + 2)) := by
    unfold diagVec; rw [cg_fin5_sub1_sub1]
    exact eq_neg_of_add_eq_zero_left (by rw [← edgeVec_sum_from V j]; abel)
  rw [hF, cg_det2_neg_left, det2_add_left, det2_add_left, det2_self, add_zero]
  have h1 : det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) := by
    unfold earD; rw [cg_fin5_add1_sub1]
  have h2 : det2 (edgeVec V (j + 2)) (edgeVec V (j + 1)) = -earD V (j + 2) := by
    rw [det2_antisymm]; unfold earD; rw [cg_fin5_add2_sub1]
  linarith

lemma det2_edgeVec_pred_diagVec_add2 (V : Fin 5 → Pt) (j : Fin 5) :
    det2 (edgeVec V (j - 1)) (diagVec V (j + 2)) = earD V (j - 1) - earD V j := by
  have hF : diagVec V (j + 2) = -(edgeVec V (j - 1) + edgeVec V j + edgeVec V (j + 3)) := by
    unfold diagVec; rw [cg_fin5_add2_sub1]
    exact eq_neg_of_add_eq_zero_left (by rw [← edgeVec_sum_from V j]; abel)
  rw [hF, cg_det2_neg_right, det2_add_right, det2_add_right, det2_self, zero_add]
  have h1 : det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j := rfl
  have h2 : det2 (edgeVec V (j - 1)) (edgeVec V (j + 3)) = -earD V (j - 1) := by
    rw [det2_antisymm]; unfold earD; rw [cg_fin5_sub1_sub1]
  linarith

lemma det2_diagVec_diagVec (V : Fin 5 → Pt) (j : Fin 5) :
    det2 (diagVec V (j - 1)) (diagVec V j) = Rplus V j + earD V j := by
  unfold diagVec; rw [cg_fin5_sub1_sub1, det2_add_left]
  rw [show det2 (edgeVec V (j + 3)) (edgeVec V (j - 1) + edgeVec V j) = Rplus V j from
    det2_edgeVec_add3_diagVec_eq_Rplus V j]
  rw [det2_add_right, det2_self, zero_add]; rfl

lemma pentagon_det_identity (V : Fin 5 → Pt) (i : Fin 5) :
    earD V i * earD V (i + 2) = earT V i * earT V (i + 1) + earT V (i - 2) * earD V (i + 1) := by
  have h := cg_det2_plucker (edgeVec V (i - 1)) (edgeVec V i) (edgeVec V (i + 1)) (edgeVec V (i + 2))
  have h1 : det2 (edgeVec V (i - 1)) (edgeVec V i) = earD V i := rfl
  have h2 : det2 (edgeVec V (i + 1)) (edgeVec V (i + 2)) = earD V (i + 2) := by
    unfold earD; rw [cg_fin5_add2_sub1]
  have h3 : det2 (edgeVec V (i - 1)) (edgeVec V (i + 1)) = earT V i := rfl
  have h4 : det2 (edgeVec V i) (edgeVec V (i + 2)) = earT V (i + 1) := by
    unfold earT; rw [cg_fin5_add1_sub1, cg_fin5_add1_add1]
  have h5 : det2 (edgeVec V (i - 1)) (edgeVec V (i + 2)) = -earT V (i - 2) := by
    rw [det2_antisymm]; unfold earT; rw [cg_fin5_sub2_sub1, cg_fin5_sub2_add1]
  have h6 : det2 (edgeVec V i) (edgeVec V (i + 1)) = earD V (i + 1) := by
    unfold earD; rw [cg_fin5_add1_sub1]
  rw [h1, h2, h3, h4, h5, h6] at h; linarith

lemma pentagon_earT_eq (V : Fin 5 → Pt) (i : Fin 5) :
    earT V i = pentagonDoubleArea V - earD V i - earD V (i + 1) - earD V (i - 2) := by
  have h1 := det2_diagVec_edgeVec_succ V i
  have h2 := det2_diagVec_edgeVec_succ_eq_Rminus V i
  unfold Rminus at h2; linarith

lemma pentagon_ear_sum_identity (V : Fin 5 → Pt) :
    pentagonDoubleArea V * (∑ i : Fin 5, earD V i) =
      (pentagonDoubleArea V) ^ 2 + ∑ i : Fin 5, earD V i * earD V (i + 1) := by
  have hdet := pentagon_det_identity V 0
  have ht0 := pentagon_earT_eq V 0
  have ht1 := pentagon_earT_eq V 1
  have ht3 := pentagon_earT_eq V 3
  have e1 : (0 : Fin 5) - 2 = 3 := by decide
  have e2 : (1 : Fin 5) - 2 = 4 := by decide
  have e3 : (3 : Fin 5) - 2 = 1 := by decide
  have e4 : (0 : Fin 5) + 1 = 1 := by decide
  have e5 : (0 : Fin 5) + 2 = 2 := by decide
  have e6 : (1 : Fin 5) + 1 = 2 := by decide
  have e7 : (3 : Fin 5) + 1 = 4 := by decide
  have e8 : (2 : Fin 5) + 1 = 3 := by decide
  have e9 : (4 : Fin 5) + 1 = 0 := by decide
  rw [e1, e4, e5] at hdet; rw [e1, e4] at ht0; rw [e2, e6] at ht1; rw [e3, e7] at ht3
  rw [ht0, ht1, ht3] at hdet
  simp only [Fin.sum_univ_five, e4, e6, e8, e7, e9]
  linear_combination hdet

lemma pentagon_edge_relation (V : Fin 5 → Pt) (j : Fin 5) :
    earD V (j + 1) • edgeVec V (j - 1) =
      earT V j • edgeVec V j - earD V j • edgeVec V (j + 1) := by
  have h := cg_det2_cramer (edgeVec V (j - 1)) (edgeVec V j) (edgeVec V (j + 1))
  rwa [show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
    unfold earD; rw [cg_fin5_add1_sub1]] at h

lemma yHeight_vertex_le_zero {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j k : Fin 5) :
    yHeight V j (V k) ≤ 0 := by
  have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 ∨ k = j - 1 := by
    fin_cases j <;> fin_cases k <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp [yHeight, det2]
  · unfold yHeight edgeVec; rw [det2_self]
  · have h : yHeight V j (V (j + 2)) = -earD V (j + 1) := by
      unfold yHeight earD
      rw [cg_fin5_add1_sub1, show V (j + 2) - V j = edgeVec V j + edgeVec V (j + 1) by
        unfold edgeVec; rw [cg_fin5_add1_add1]; abel, det2_add_left, det2_self, zero_add, det2_antisymm]
    linarith [hP.hD (j + 1)]
  · have h : yHeight V j (V (j + 3)) = -Rminus V (j - 1) := by
      unfold yHeight
      rw [show V (j + 3) - V j = -diagVec V (j - 1) by
        rw [diagVec_eq_sub, cg_fin5_sub1_add1, cg_fin5_sub1_sub1]; abel, cg_det2_neg_left]
      have hd := det2_diagVec_edgeVec_succ_eq_Rminus V (j - 1)
      rw [cg_fin5_sub1_add1] at hd; linarith
    linarith [hP.Rminus_pos (j - 1)]
  · have h : yHeight V j (V (j - 1)) = -earD V j := by
      unfold yHeight earD
      rw [show V (j - 1) - V j = -edgeVec V (j - 1) by
        unfold edgeVec; rw [cg_fin5_sub1_add1]; abel, cg_det2_neg_left]
    linarith [hP.hD j]

private lemma pentagon_tri_orient (V : Fin 5 → Pt) (i : Fin 5) :
    det2 (V i - V (i - 1)) (V (i + 1) - V (i - 1)) = earD V i ∧
    det2 (V (i + 1) - V (i - 1)) (V (i + 2) - V (i - 1)) = Rminus V i ∧
    det2 (V (i + 2) - V (i - 1)) (V (i + 3) - V (i - 1)) = earD V (i - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show V i - V (i - 1) = edgeVec V (i - 1) by unfold edgeVec; rw [cg_fin5_sub1_add1],
      ← diagVec_eq_sub]; unfold diagVec earD; rw [det2_add_right, det2_self, zero_add]
  · rw [← diagVec_eq_sub, show V (i + 2) - V (i - 1) = diagVec V i + edgeVec V (i + 1) by
      rw [diagVec_eq_sub]; unfold edgeVec; rw [cg_fin5_add1_add1]; abel,
      det2_add_right, det2_self, zero_add, det2_diagVec_edgeVec_succ_eq_Rminus]
  · rw [show V (i + 3) - V (i - 1) = -edgeVec V (i + 3) by unfold edgeVec; rw [cg_fin5_add3_add1]; abel,
      show V (i + 2) - V (i - 1) = -(edgeVec V (i + 2) + edgeVec V (i + 3)) by
        unfold edgeVec; rw [cg_fin5_add2_add1, cg_fin5_add3_add1]; abel,
      cg_det2_neg_left, cg_det2_neg_right, neg_neg, det2_add_left, det2_self, add_zero]
    unfold earD; rw [cg_fin5_sub2_eq_add3, cg_fin5_add3_sub1]

private lemma pentagon_tri_decomp_at {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    convexHull ℝ (Set.range V) =
      convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Pt) ∪
      (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
       convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt)) ∧
    convexHull ℝ (Set.range V) = ⋂ j : Fin 5, { X : Pt | yHeight V j X ≤ 0 } := by
  have hor := pentagon_tri_orient V i
  have hsub1 : convexHull ℝ (Set.range V) ⊆ ⋂ j : Fin 5, { X : Pt | yHeight V j X ≤ 0 } :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; exact Set.mem_iInter.mpr fun j => yHeight_vertex_le_zero hP j k)
      (convex_iInter fun j => cg_convex_det2_le (V j) (edgeVec V j) 0)
  have hsub2 : (⋂ j : Fin 5, { X : Pt | yHeight V j X ≤ 0 }) ⊆
      convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Pt) ∪
      (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
       convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt)) := by
    intro X hX
    have hy : ∀ j : Fin 5, yHeight V j X ≤ 0 := fun j => (Set.mem_iInter.mp hX) j
    by_cases hf1 : 0 ≤ det2 (X - V (i - 1)) (V (i + 1) - V (i - 1))
    · left; rw [cg_mem_convexHull_triangle_iff (by rw [hor.1]; exact hP.hD i)]
      refine ⟨?_, hy i, ?_⟩
      · have : det2 (X - V (i - 1)) (V i - V (i - 1)) = yHeight V (i - 1) X := by
          unfold yHeight edgeVec; rw [cg_fin5_sub1_add1]
        rw [this]; exact hy (i - 1)
      · have : det2 (X - V (i + 1)) (V (i - 1) - V (i + 1)) =
            -det2 (X - V (i - 1)) (V (i + 1) - V (i - 1)) := by unfold det2; simp; ring
        linarith
    · right
      by_cases hf2 : 0 ≤ det2 (X - V (i - 1)) (V (i + 2) - V (i - 1))
      · left; rw [cg_mem_convexHull_triangle_iff (by rw [hor.2.1]; exact hP.Rminus_pos i)]
        refine ⟨le_of_not_ge hf1, ?_, ?_⟩
        · have : det2 (X - V (i + 1)) (V (i + 2) - V (i + 1)) = yHeight V (i + 1) X := by
            unfold yHeight edgeVec; rw [cg_fin5_add1_add1]
          rw [this]; exact hy (i + 1)
        · have : det2 (X - V (i + 2)) (V (i - 1) - V (i + 2)) =
              -det2 (X - V (i - 1)) (V (i + 2) - V (i - 1)) := by unfold det2; simp; ring
          linarith
      · right; rw [cg_mem_convexHull_triangle_iff (by rw [hor.2.2]; exact hP.hD (i - 2))]
        refine ⟨le_of_not_ge hf2, ?_, ?_⟩
        · have : det2 (X - V (i + 2)) (V (i + 3) - V (i + 2)) = yHeight V (i + 2) X := by
            unfold yHeight edgeVec; rw [cg_fin5_add2_add1]
          rw [this]; exact hy (i + 2)
        · have : det2 (X - V (i + 3)) (V (i - 1) - V (i + 3)) = yHeight V (i + 3) X := by
            unfold yHeight edgeVec; rw [cg_fin5_add3_add1]
          rw [this]; exact hy (i + 3)
  have hsub3 : convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Pt) ∪
      (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
       convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt)) ⊆ convexHull ℝ (Set.range V) :=
    Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
      (Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
        (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)))
  exact ⟨Set.Subset.antisymm (hsub1.trans hsub2) hsub3, Set.Subset.antisymm hsub1 (hsub2.trans hsub3)⟩

lemma convexHull_pentagon_eq_inter_halfPlanes {V : Fin 5 → Pt} (hP : ConvexPentagon V) :
    convexHull ℝ (Set.range V) = ⋂ j : Fin 5, { X : Pt | yHeight V j X ≤ 0 } :=
  (pentagon_tri_decomp_at hP 0).2

private lemma ear_union_area_of_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) (Y : Pt)
    (hY : 0 < det2 (Y - V (i - 1)) (diagVec V i)) :
    area (convexHull ℝ ({V (i - 1), Y, V (i + 1)} : Set Pt) ∪
      (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
       convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt))) =
      (det2 (Y - V (i - 1)) (diagVec V i) + Rminus V i + earD V (i - 2)) / 2 := by
  have hor := pentagon_tri_orient V i
  have hv2 : V (i + 2) - V (i - 1) ≠ 0 := by
    intro h0; have hp := hP.Rminus_pos i; rw [← hor.2.1, h0] at hp; simp [det2] at hp
  have hQ_area : area (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
      convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt)) =
      (Rminus V i + earD V (i - 2)) / 2 := by
    rw [cg_area_union_of_sep_line hv2 (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet
      (cg_volume_convexHull_triple_ne_top _ _ _) (cg_volume_convexHull_triple_ne_top _ _ _)]
    · rw [cg_area_triangle_of_nonneg (by rw [hor.2.1]; exact le_of_lt (hP.Rminus_pos i)),
        cg_area_triangle_of_nonneg (by rw [hor.2.2]; exact le_of_lt (hP.hD (i - 2))),
        hor.2.1, hor.2.2]; ring
    · apply convexHull_min _ (cg_convex_det2_ge (V (i - 1)) (V (i + 2) - V (i - 1)) 0)
      rintro x (rfl | rfl | rfl)
      · change 0 ≤ det2 (V (i - 1) - V (i - 1)) _; simp [det2]
      · change 0 ≤ det2 (V (i + 1) - V (i - 1)) (V (i + 2) - V (i - 1))
        rw [hor.2.1]; exact le_of_lt (hP.Rminus_pos i)
      · change 0 ≤ det2 (V (i + 2) - V (i - 1)) (V (i + 2) - V (i - 1)); rw [det2_self]
    · apply convexHull_min _ (cg_convex_det2_le (V (i - 1)) (V (i + 2) - V (i - 1)) 0)
      rintro x (rfl | rfl | rfl)
      · change det2 (V (i - 1) - V (i - 1)) _ ≤ 0; simp [det2]
      · change det2 (V (i + 2) - V (i - 1)) (V (i + 2) - V (i - 1)) ≤ 0; rw [det2_self]
      · change det2 (V (i + 3) - V (i - 1)) (V (i + 2) - V (i - 1)) ≤ 0
        rw [det2_antisymm, hor.2.2]; linarith [hP.hD (i - 2)]
  have h1 : det2 (V (i + 1) - V (i - 1)) (diagVec V i) = 0 := by rw [← diagVec_eq_sub, det2_self]
  have h2 : det2 (V (i + 2) - V (i - 1)) (diagVec V i) = -Rminus V i := by
    rw [show V (i + 2) - V (i - 1) = diagVec V i + edgeVec V (i + 1) by
      rw [diagVec_eq_sub]; unfold edgeVec; rw [cg_fin5_add1_add1]; abel,
      det2_add_left, det2_self, zero_add, det2_antisymm, det2_diagVec_edgeVec_succ_eq_Rminus]
  have h3 : det2 (V (i + 3) - V (i - 1)) (diagVec V i) = -Rplus V i := by
    rw [show V (i + 3) - V (i - 1) = -edgeVec V (i + 3) by unfold edgeVec; rw [cg_fin5_add3_add1]; abel,
      cg_det2_neg_left, det2_edgeVec_add3_diagVec_eq_Rplus]
  rw [cg_area_union_of_sep_line (hP.diagVec_ne_zero i)
    ((cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet.union
      (cg_isCompact_convexHull_triple _ _ _).isClosed.measurableSet)
    (cg_volume_convexHull_triple_ne_top _ _ _)
    (((cg_isCompact_convexHull_triple _ _ _).union (cg_isCompact_convexHull_triple _ _ _)).measure_lt_top.ne)]
  · have htri : det2 (Y - V (i - 1)) (V (i + 1) - V (i - 1)) =
        det2 (Y - V (i - 1)) (diagVec V i) := by rw [diagVec_eq_sub]
    rw [cg_area_triangle_of_nonneg (by rw [htri]; exact le_of_lt hY), htri, hQ_area]; ring
  · apply convexHull_min _ (cg_convex_det2_ge (V (i - 1)) (diagVec V i) 0)
    rintro x (rfl | rfl | rfl)
    · change 0 ≤ det2 (V (i - 1) - V (i - 1)) _; simp [det2]
    · exact le_of_lt hY
    · change 0 ≤ det2 (V (i + 1) - V (i - 1)) (diagVec V i); linarith
  · refine Set.union_subset (convexHull_min ?_ (cg_convex_det2_le (V (i - 1)) (diagVec V i) 0))
      (convexHull_min ?_ (cg_convex_det2_le (V (i - 1)) (diagVec V i) 0))
    · rintro x (rfl | rfl | rfl)
      · change det2 (V (i - 1) - V (i - 1)) _ ≤ 0; simp [det2]
      · change det2 (V (i + 1) - V (i - 1)) (diagVec V i) ≤ 0; linarith
      · change det2 (V (i + 2) - V (i - 1)) (diagVec V i) ≤ 0; linarith [hP.Rminus_pos i]
    · rintro x (rfl | rfl | rfl)
      · change det2 (V (i - 1) - V (i - 1)) _ ≤ 0; simp [det2]
      · change det2 (V (i + 2) - V (i - 1)) (diagVec V i) ≤ 0; linarith [hP.Rminus_pos i]
      · change det2 (V (i + 3) - V (i - 1)) (diagVec V i) ≤ 0; linarith [hP.Rplus_pos i]

lemma pentagon_area_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) :
    area (convexHull ℝ (Set.range V)) = pentagonDoubleArea V / 2 := by
  rw [(pentagon_tri_decomp_at hP 0).1]
  have hpos : 0 < det2 (V 0 - V (0 - 1)) (diagVec V 0) := by
    rw [diagVec_eq_sub, (pentagon_tri_orient V 0).1]; exact hP.hD 0
  rw [ear_union_area_of_pos hP 0 (V 0) hpos, diagVec_eq_sub, (pentagon_tri_orient V 0).1]
  unfold Rminus; ring

lemma pentagon_support_diagVec {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (hVK : ∀ k : Fin 5, V k ∈ K)
    (hMax : ∀ W : Fin 5 → Pt, (∀ k : Fin 5, W k ∈ K) →
      area (convexHull ℝ (Set.range W)) ≤ area (convexHull ℝ (Set.range V)))
    (i : Fin 5) {Y : Pt} (hYK : Y ∈ K) :
    det2 (Y - V i) (diagVec V i) ≤ 0 := by
  by_contra hlt; push Not at hlt
  let W : Fin 5 → Pt := Function.update V i Y
  have hWK : ∀ k : Fin 5, W k ∈ K := fun k => by
    by_cases hk : k = i <;> simp [W, hk, hYK, hVK]
  have hdetY : det2 (Y - V (i - 1)) (diagVec V i) = earD V i + det2 (Y - V i) (diagVec V i) := by
    rw [show Y - V (i - 1) = (Y - V i) + edgeVec V (i - 1) by
      unfold edgeVec; rw [cg_fin5_sub1_add1]; abel, det2_add_left]
    have : det2 (edgeVec V (i - 1)) (diagVec V i) = earD V i := by
      unfold diagVec earD; rw [det2_add_right, det2_self, zero_add]
    linarith
  have hsub : convexHull ℝ ({V (i - 1), Y, V (i + 1)} : Set Pt) ∪
      (convexHull ℝ ({V (i - 1), V (i + 1), V (i + 2)} : Set Pt) ∪
       convexHull ℝ ({V (i - 1), V (i + 2), V (i + 3)} : Set Pt)) ⊆
      convexHull ℝ (Set.range W) := by
    have hm1 : V (i - 1) ∈ Set.range W := ⟨i - 1, by simp [W, show i - 1 ≠ i by fin_cases i <;> decide]⟩
    have hmY : Y ∈ Set.range W := ⟨i, by simp [W]⟩
    have hmp1 : V (i + 1) ∈ Set.range W := ⟨i + 1, by simp [W, show i + 1 ≠ i by fin_cases i <;> decide]⟩
    have hmp2 : V (i + 2) ∈ Set.range W := ⟨i + 2, by simp [W, show i + 2 ≠ i by fin_cases i <;> decide]⟩
    have hmp3 : V (i + 3) ∈ Set.range W := ⟨i + 3, by simp [W, show i + 3 ≠ i by fin_cases i <;> decide]⟩
    exact Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption))
      (Set.union_subset (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption))
        (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption)))
  have hle1 := cg_area_mono hsub (volume_convexHull_fin_ne_top W)
  rw [ear_union_area_of_pos hP i Y (by linarith [hP.hD i]), hdetY] at hle1
  have hle2 := hMax W hWK; rw [pentagon_area_eq hP] at hle2; unfold Rminus at hle1; linarith

lemma pentagon_support_diagVec_of_mVal {K : Set Pt} {V : Fin 5 → Pt}
    (hP : ConvexPentagon V) (hK : Body K) (hVK : ∀ k : Fin 5, V k ∈ K)
    (hMax : area (convexHull ℝ (Set.range V)) = mVal 5 K)
    (i : Fin 5) {Y : Pt} (hYK : Y ∈ K) :
    det2 (Y - V i) (diagVec V i) ≤ 0 := by
  refine pentagon_support_diagVec hP hVK (fun W hWK => ?_) i hYK
  rw [hMax]; unfold mVal
  exact le_csSup ⟨area K, fun _ ⟨q, hq, h⟩ => h ▸ cg_area_mono
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact hq k) hK.convex) hK.compact.measure_lt_top.ne⟩
    ⟨W, hWK, rfl⟩

/-! ### Section 3: Base Enclosing Quadrilateral (5.5) & Translated Edge (5.9) -/

noncomputable def baseQuadVert (V : Fin 5 → Pt) (i : Fin 5) : Fin 4 → Pt :=
  ![V (i + 1) - (earD V i / Rminus V i) • edgeVec V (i + 1),
    V (i + 2),
    V (i + 3),
    V (i - 1) + (earD V i / Rplus V i) • edgeVec V (i + 3)]

noncomputable def A0 (V : Fin 5 → Pt) (i : Fin 5) : ℝ :=
  pentagonDoubleArea V / 2 +
    (earD V i / 2) * (earD V (i + 1) / Rminus V i + earD V (i - 1) / Rplus V i)

noncomputable def transQuadVert (V : Fin 5 → Pt) (i : Fin 5) (h : ℝ) : Fin 4 → Pt :=
  ![baseQuadVert V i 0,
    V (i + 2) + (h / earD V (i + 2)) • edgeVec V (i + 1),
    V (i + 3) - (h / earD V (i + 3)) • edgeVec V (i + 3),
    baseQuadVert V i 3]

lemma baseQuadVert_0_eq_diagVec {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    baseQuadVert V i 0 = V i + (earD V (i + 1) / Rminus V i) • diagVec V i := by
  have hRm : Rminus V i ≠ 0 := ne_of_gt (hP.Rminus_pos i)
  have hrel := pentagon_edge_relation V i
  have hRm_eq := Rminus_eq_earD_add_earT V i
  simp only [baseQuadVert, Matrix.cons_val_zero]
  rw [show V (i + 1) = V i + edgeVec V i by unfold edgeVec; abel]
  have h1 := congr_arg Prod.fst hrel; have h2 := congr_arg Prod.snd hrel
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1 h2
  ext
  · simp only [diagVec, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp [hRm]; rw [hRm_eq]; linear_combination -h1
  · simp only [diagVec, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp [hRm]; rw [hRm_eq]; linear_combination -h2

lemma baseQuadVert_3_eq_diagVec {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    baseQuadVert V i 3 = V i - (earD V (i - 1) / Rplus V i) • diagVec V i := by
  have hRp : Rplus V i ≠ 0 := ne_of_gt (hP.Rplus_pos i)
  have hrel := pentagon_edge_relation V (i - 1)
  have hRp_eq := Rplus_eq_earD_add_earT V i
  rw [cg_fin5_sub1_add1, cg_fin5_sub1_sub1] at hrel
  simp only [baseQuadVert, Matrix.cons_val]
  rw [show V (i - 1) = V i - edgeVec V (i - 1) by unfold edgeVec; rw [cg_fin5_sub1_add1]; abel]
  have h1 := congr_arg Prod.fst hrel; have h2 := congr_arg Prod.snd hrel
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1 h2
  ext
  · simp only [diagVec, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp [hRp]; rw [hRp_eq]; linear_combination h1
  · simp only [diagVec, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp [hRp]; rw [hRp_eq]; linear_combination h2

lemma base_quad_shoelace {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    quadDoubleArea (baseQuadVert V i 0) (baseQuadVert V i 1)
      (baseQuadVert V i 2) (baseQuadVert V i 3) / 2 = A0 V i := by
  have h0 := baseQuadVert_0_eq_diagVec hP i
  have h3 := baseQuadVert_3_eq_diagVec hP i
  have hc1 : det2 (baseQuadVert V i 0) (V (i + 1)) + det2 (V (i + 1)) (V (i + 2)) =
      det2 (baseQuadVert V i 0) (V (i + 2)) := by
    apply cg_det2_collinear_add
    have hsub1 : V (i + 1) - baseQuadVert V i 0 =
        (earD V i / Rminus V i) • edgeVec V (i + 1) := by
      simp only [baseQuadVert, Matrix.cons_val_zero]; abel
    have hsub2 : V (i + 2) - baseQuadVert V i 0 =
        (1 + earD V i / Rminus V i) • edgeVec V (i + 1) := by
      simp only [baseQuadVert, Matrix.cons_val_zero]
      rw [show V (i + 2) - (V (i + 1) - (earD V i / Rminus V i) • edgeVec V (i + 1)) =
        (V (i + 2) - V (i + 1)) + (earD V i / Rminus V i) • edgeVec V (i + 1) by abel,
        show V (i + 2) - V (i + 1) = edgeVec V (i + 1) by unfold edgeVec; rw [cg_fin5_add1_add1]]
      module
    rw [hsub1, hsub2, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hc2 : det2 (V (i + 3)) (V (i - 1)) + det2 (V (i - 1)) (baseQuadVert V i 3) =
      det2 (V (i + 3)) (baseQuadVert V i 3) := by
    apply cg_det2_collinear_add
    have hsub : V (i - 1) - V (i + 3) = edgeVec V (i + 3) := by unfold edgeVec; rw [cg_fin5_add3_add1]
    have hsub2 : baseQuadVert V i 3 - V (i + 3) = (1 + earD V i / Rplus V i) • edgeVec V (i + 3) := by
      simp only [baseQuadVert, Matrix.cons_val]; rw [add_sub_right_comm, hsub]; module
    rw [hsub, hsub2, det2_smul_right, det2_self, mul_zero]
  have hc3 : det2 (baseQuadVert V i 3) (V i) + det2 (V i) (baseQuadVert V i 0) =
      det2 (baseQuadVert V i 3) (baseQuadVert V i 0) := by
    apply cg_det2_collinear_add; rw [h0, h3]
    have hv1 : V i - (V i - (earD V (i - 1) / Rplus V i) • diagVec V i) =
        (earD V (i - 1) / Rplus V i) • diagVec V i := by abel
    have hv2 : V i + (earD V (i + 1) / Rminus V i) • diagVec V i -
        (V i - (earD V (i - 1) / Rplus V i) • diagVec V i) =
        (earD V (i + 1) / Rminus V i + earD V (i - 1) / Rplus V i) • diagVec V i := by module
    rw [hv1, hv2, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have htriL : det2 (V i) (baseQuadVert V i 0) + det2 (baseQuadVert V i 0) (V (i + 1)) -
      det2 (V i) (V (i + 1)) = earD V i * earD V (i + 1) / Rminus V i := by
    have h1 : det2 (V i) (baseQuadVert V i 0) + det2 (baseQuadVert V i 0) (V (i + 1)) -
        det2 (V i) (V (i + 1)) = det2 (baseQuadVert V i 0 - V i) (V (i + 1) - V i) := by
      unfold det2; simp; ring
    rw [h1, h0, add_sub_cancel_left, det2_smul_left,
      show det2 (diagVec V i) (V (i + 1) - V i) = earD V i by
        unfold diagVec earD edgeVec; rw [det2_add_left, det2_self, add_zero]]; ring
  have htriR : det2 (V i) (V (i - 1)) + det2 (V (i - 1)) (baseQuadVert V i 3) +
      det2 (baseQuadVert V i 3) (V i) = earD V i * earD V (i - 1) / Rplus V i := by
    have h1 : det2 (V i) (V (i - 1)) + det2 (V (i - 1)) (baseQuadVert V i 3) +
        det2 (baseQuadVert V i 3) (V i) =
        det2 (V (i - 1) - V i) (baseQuadVert V i 3 - V i) := by unfold det2; simp; ring
    rw [h1, h3, show V i - (earD V (i - 1) / Rplus V i) • diagVec V i - V i =
        -(earD V (i - 1) / Rplus V i) • diagVec V i by module,
      show V (i - 1) - V i = -edgeVec V (i - 1) by unfold edgeVec; rw [cg_fin5_sub1_add1]; abel,
      det2_smul_right, cg_det2_neg_left,
      show det2 (edgeVec V (i - 1)) (diagVec V i) = earD V i by
        unfold diagVec earD; rw [det2_add_right, det2_self, zero_add]]; ring
  have hpent := pentagonDoubleArea_expand V i
  have hanti : det2 (V i) (V (i - 1)) = -det2 (V (i - 1)) (V i) := det2_antisymm _ _
  have hq : quadDoubleArea (baseQuadVert V i 0) (baseQuadVert V i 1)
      (baseQuadVert V i 2) (baseQuadVert V i 3) =
      det2 (baseQuadVert V i 0) (V (i + 2)) + det2 (V (i + 2)) (V (i + 3)) +
      det2 (V (i + 3)) (baseQuadVert V i 3) +
      det2 (baseQuadVert V i 3) (baseQuadVert V i 0) := by simp [quadDoubleArea, baseQuadVert]
  have hA : A0 V i = pentagonDoubleArea V / 2 +
      (earD V i * earD V (i + 1) / Rminus V i) / 2 +
      (earD V i * earD V (i - 1) / Rplus V i) / 2 := by unfold A0; ring
  rw [hA]; linarith

lemma base_quad_area {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) :
    area (convexHull ℝ (Set.range (baseQuadVert V i))) = A0 V i := by
  rw [← base_quad_shoelace hP i]
  have he1 : baseQuadVert V i 1 - baseQuadVert V i 0 =
      (1 + earD V i / Rminus V i) • edgeVec V (i + 1) := by
    simp only [baseQuadVert, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_sub_eq_add_sub, add_sub_right_comm,
      show V (i + 2) - V (i + 1) = edgeVec V (i + 1) by unfold edgeVec; rw [cg_fin5_add1_add1]]; module
  have he2 : baseQuadVert V i 2 - baseQuadVert V i 1 = edgeVec V (i + 2) := by
    simp only [baseQuadVert, Matrix.cons_val]; unfold edgeVec; rw [cg_fin5_add2_add1]
  have he3 : baseQuadVert V i 3 - baseQuadVert V i 2 =
      (1 + earD V i / Rplus V i) • edgeVec V (i + 3) := by
    simp only [baseQuadVert, Matrix.cons_val]
    rw [add_sub_right_comm,
      show V (i - 1) - V (i + 3) = edgeVec V (i + 3) by unfold edgeVec; rw [cg_fin5_add3_add1]]; module
  have he0 : baseQuadVert V i 0 - baseQuadVert V i 3 =
      (earD V (i + 1) / Rminus V i + earD V (i - 1) / Rplus V i) • diagVec V i := by
    rw [baseQuadVert_0_eq_diagVec hP i, baseQuadVert_3_eq_diagVec hP i]; module
  have hpm : 0 < 1 + earD V i / Rminus V i := by linarith [div_pos (hP.hD i) (hP.Rminus_pos i)]
  have hpp : 0 < 1 + earD V i / Rplus V i := by linarith [div_pos (hP.hD i) (hP.Rplus_pos i)]
  have hpf : 0 < earD V (i + 1) / Rminus V i + earD V (i - 1) / Rplus V i := by
    exact add_pos (div_pos (hP.hD (i + 1)) (hP.Rminus_pos i)) (div_pos (hP.hD (i - 1)) (hP.Rplus_pos i))
  apply area_strictConvexQuad
  · rw [show baseQuadVert V i 2 - baseQuadVert V i 0 =
        (baseQuadVert V i 1 - baseQuadVert V i 0) + (baseQuadVert V i 2 - baseQuadVert V i 1) by abel,
      det2_add_right, det2_self, zero_add, he1, he2, det2_smul_left,
      show det2 (edgeVec V (i + 1)) (edgeVec V (i + 2)) = earD V (i + 2) by
        unfold earD; rw [cg_fin5_add2_sub1]]
    exact mul_pos hpm (hP.hD (i + 2))
  · rw [show det2 (baseQuadVert V i 2 - baseQuadVert V i 0)
        (baseQuadVert V i 3 - baseQuadVert V i 0) =
        det2 (baseQuadVert V i 3 - baseQuadVert V i 2)
        (baseQuadVert V i 0 - baseQuadVert V i 3) by unfold det2; simp; ring,
      he3, he0, det2_smul_left, det2_smul_right, det2_edgeVec_add3_diagVec_eq_Rplus]
    exact mul_pos hpp (mul_pos hpf (hP.Rplus_pos i))
  · rw [show baseQuadVert V i 3 - baseQuadVert V i 1 =
        (baseQuadVert V i 2 - baseQuadVert V i 1) + (baseQuadVert V i 3 - baseQuadVert V i 2) by abel,
      det2_add_right, det2_self, zero_add, he2, he3, det2_smul_right,
      show det2 (edgeVec V (i + 2)) (edgeVec V (i + 3)) = earD V (i + 3) by
        unfold earD; rw [cg_fin5_add3_sub1]]
    exact mul_pos hpp (hP.hD (i + 3))
  · rw [show det2 (baseQuadVert V i 1 - baseQuadVert V i 0)
        (baseQuadVert V i 3 - baseQuadVert V i 0) =
        det2 (baseQuadVert V i 0 - baseQuadVert V i 3)
        (baseQuadVert V i 1 - baseQuadVert V i 0) by unfold det2; simp; ring,
      he0, he1, det2_smul_left, det2_smul_right, det2_diagVec_edgeVec_succ_eq_Rminus]
    exact mul_pos hpf (mul_pos hpm (hP.Rminus_pos i))

lemma transQuadVert_edge2_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) (h : ℝ) :
    transQuadVert V i h 2 - transQuadVert V i h 1 =
      (1 - earLambda V (i + 2) * h) • edgeVec V (i + 2) := by
  have hD2 : earD V (i + 2) ≠ 0 := ne_of_gt (hP.hD (i + 2))
  have hD3 : earD V (i + 3) ≠ 0 := ne_of_gt (hP.hD (i + 3))
  have hrel := pentagon_edge_relation V (i + 2)
  rw [cg_fin5_add2_add1, cg_fin5_add2_sub1] at hrel
  have hr1 := congr_arg Prod.fst hrel; have hr2 := congr_arg Prod.snd hrel
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hr1 hr2
  have he2 : V (i + 3) - V (i + 2) = edgeVec V (i + 2) := by unfold edgeVec; rw [cg_fin5_add2_add1]
  simp only [transQuadVert, Matrix.cons_val, earLambda, cg_fin5_add2_add1]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have he2f := congr_arg Prod.fst he2; simp only [Prod.fst_sub] at he2f
    field_simp [hD2, hD3]; linear_combination earD V (i + 2) * earD V (i + 3) * he2f - h * hr1
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have he2s := congr_arg Prod.snd he2; simp only [Prod.snd_sub] at he2s
    field_simp [hD2, hD3]; linear_combination earD V (i + 2) * earD V (i + 3) * he2s - h * hr2

lemma translated_edge_increment {V : Fin 5 → Pt} (hP : ConvexPentagon V) (i : Fin 5) (h : ℝ) :
    quadDoubleArea (transQuadVert V i h 0) (transQuadVert V i h 1)
      (transQuadVert V i h 2) (transQuadVert V i h 3) / 2 =
      A0 V i + h - earLambda V (i + 2) * h ^ 2 / 2 := by
  rw [← base_quad_shoelace hP i]
  have hD2 : earD V (i + 2) ≠ 0 := ne_of_gt (hP.hD (i + 2))
  have hD3 : earD V (i + 3) ≠ 0 := ne_of_gt (hP.hD (i + 3))
  have hc1 : det2 (baseQuadVert V i 0) (baseQuadVert V i 1) +
      det2 (baseQuadVert V i 1) (transQuadVert V i h 1) =
      det2 (baseQuadVert V i 0) (transQuadVert V i h 1) := by
    apply cg_det2_collinear_add
    have ha : baseQuadVert V i 1 - baseQuadVert V i 0 =
        (1 + earD V i / Rminus V i) • edgeVec V (i + 1) := by
      simp only [baseQuadVert, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sub_sub_eq_add_sub, add_sub_right_comm,
        show V (i + 2) - V (i + 1) = edgeVec V (i + 1) by unfold edgeVec; rw [cg_fin5_add1_add1]]; module
    have hb : transQuadVert V i h 1 - baseQuadVert V i 0 =
        (1 + earD V i / Rminus V i + h / earD V (i + 2)) • edgeVec V (i + 1) := by
      simp only [transQuadVert, baseQuadVert, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_sub_right_comm, sub_sub_eq_add_sub, add_sub_right_comm,
        show V (i + 2) - V (i + 1) = edgeVec V (i + 1) by unfold edgeVec; rw [cg_fin5_add1_add1]]; module
    rw [ha, hb, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hc2 : det2 (transQuadVert V i h 2) (baseQuadVert V i 2) +
      det2 (baseQuadVert V i 2) (baseQuadVert V i 3) =
      det2 (transQuadVert V i h 2) (baseQuadVert V i 3) := by
    apply cg_det2_collinear_add
    have ha : baseQuadVert V i 2 - transQuadVert V i h 2 =
        (h / earD V (i + 3)) • edgeVec V (i + 3) := by
      simp only [transQuadVert, baseQuadVert, Matrix.cons_val]; abel
    have hb : baseQuadVert V i 3 - transQuadVert V i h 2 =
        (1 + earD V i / Rplus V i + h / earD V (i + 3)) • edgeVec V (i + 3) := by
      simp only [transQuadVert, baseQuadVert, Matrix.cons_val]
      rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_right_comm,
        show V (i - 1) - V (i + 3) = edgeVec V (i + 3) by unfold edgeVec; rw [cg_fin5_add3_add1]]; module
    rw [ha, hb, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have htrap : quadDoubleArea (baseQuadVert V i 1) (transQuadVert V i h 1)
      (transQuadVert V i h 2) (baseQuadVert V i 2) = 2 * h - earLambda V (i + 2) * h ^ 2 := by
    rw [cg_quadDoubleArea_eq_tri_sum]
    have he1 : transQuadVert V i h 1 - baseQuadVert V i 1 =
        (h / earD V (i + 2)) • edgeVec V (i + 1) := by
      simp only [transQuadVert, baseQuadVert, Matrix.cons_val]; abel
    have he2 := transQuadVert_edge2_eq hP i h
    have he3 : baseQuadVert V i 2 - baseQuadVert V i 1 = edgeVec V (i + 2) := by
      simp only [baseQuadVert, Matrix.cons_val]; unfold edgeVec; rw [cg_fin5_add2_add1]
    have ht1 : det2 (transQuadVert V i h 1 - baseQuadVert V i 1)
        (transQuadVert V i h 2 - baseQuadVert V i 1) = h * (1 - earLambda V (i + 2) * h) := by
      rw [show transQuadVert V i h 2 - baseQuadVert V i 1 =
          (transQuadVert V i h 1 - baseQuadVert V i 1) +
          (transQuadVert V i h 2 - transQuadVert V i h 1) by abel,
        det2_add_right, det2_self, zero_add, he1, he2, det2_smul_left, det2_smul_right,
        show det2 (edgeVec V (i + 1)) (edgeVec V (i + 2)) = earD V (i + 2) by
          unfold earD; rw [cg_fin5_add2_sub1]]
      field_simp [hD2]
    have ht2 : det2 (transQuadVert V i h 2 - baseQuadVert V i 1)
        (baseQuadVert V i 2 - baseQuadVert V i 1) = h := by
      have hv : transQuadVert V i h 2 - baseQuadVert V i 1 =
          edgeVec V (i + 2) - (h / earD V (i + 3)) • edgeVec V (i + 3) := by
        simp only [transQuadVert, baseQuadVert, Matrix.cons_val]
        rw [← show V (i + 3) - V (i + 2) = edgeVec V (i + 2) by unfold edgeVec; rw [cg_fin5_add2_add1]]
        abel
      rw [hv, he3, det2_sub_left, det2_self, zero_sub, det2_smul_left,
        show det2 (edgeVec V (i + 3)) (edgeVec V (i + 2)) = -earD V (i + 3) by
          rw [det2_antisymm]; unfold earD; rw [cg_fin5_add3_sub1]]
      field_simp [hD3]
    rw [ht1, ht2]; ring
  have hanti : det2 (baseQuadVert V i 2) (baseQuadVert V i 1) =
      -det2 (baseQuadVert V i 1) (baseQuadVert V i 2) := det2_antisymm _ _
  have h0 : transQuadVert V i h 0 = baseQuadVert V i 0 := rfl
  have h3 : transQuadVert V i h 3 = baseQuadVert V i 3 := rfl
  unfold quadDoubleArea at htrap ⊢; rw [h0, h3]; linarith

/-! ### Section 4: Cap Local Coordinates, Disjoint Open Caps (5.7)-(5.8) -/

noncomputable def fromLocal (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) : Pt :=
  V j + p.1 • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1)

noncomputable def toLocal (V : Fin 5 → Pt) (j : Fin 5) (Y : Pt) : Pt :=
  (det2 (Y - V j) (edgeVec V (j + 1)) / earD V (j + 1), yHeight V j Y)

noncomputable def fromLocalRev (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) : Pt :=
  V (j + 1) - p.1 • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1)

noncomputable def toLocalRev (V : Fin 5 → Pt) (j : Fin 5) (Y : Pt) : Pt :=
  (det2 (Y - V (j + 1)) (edgeVec V (j - 1)) / earD V j, yHeight V j Y)

def openCap (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : Set Pt :=
  { Y ∈ K | 0 < yHeight V j Y }

def closedCap (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : Set Pt :=
  { Y ∈ K | 0 ≤ yHeight V j Y }

noncomputable def capB (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  2 * area (closedCap K V j)

noncomputable def capH (K : Set Pt) (V : Fin 5 → Pt) (j : Fin 5) : ℝ :=
  sSup (yHeight V j '' K)

lemma cg_continuous_yHeight (V : Fin 5 → Pt) (j : Fin 5) : Continuous (yHeight V j) := by
  unfold yHeight det2; fun_prop

lemma cg_continuous_toLocal (V : Fin 5 → Pt) (j : Fin 5) : Continuous (toLocal V j) := by
  unfold toLocal yHeight det2; fun_prop

lemma cg_continuous_toLocalRev (V : Fin 5 → Pt) (j : Fin 5) : Continuous (toLocalRev V j) := by
  unfold toLocalRev yHeight det2; fun_prop

lemma cg_fromLocal_eq_affine (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocal V j p =
      V j + p.1 • edgeVec V j + p.2 • (-(1 / earD V (j + 1)) • edgeVec V (j + 1)) := by
  unfold fromLocal; ext <;> simp <;> ring

lemma cg_fromLocalRev_eq_affine (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocalRev V j p =
      V (j + 1) + p.1 • (-edgeVec V j) + p.2 • ((1 / earD V j) • edgeVec V (j - 1)) := by
  unfold fromLocalRev; ext <;> simp <;> ring

lemma cg_fromLocal_sub_Vj (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocal V j p - V j = p.1 • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by
  unfold fromLocal; abel

private lemma fromLocal_sub_Vj1 (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocal V j p - V (j + 1) =
      (p.1 - 1) • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by
  unfold fromLocal
  calc V j + p.1 • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) - V (j + 1)
      = -(V (j + 1) - V j) + p.1 • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by abel
    _ = (p.1 - 1) • edgeVec V j - (p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by
        rw [show V (j + 1) - V j = edgeVec V j from rfl]; module

lemma cg_fromLocalRev_sub_Vj1 (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocalRev V j p - V (j + 1) =
      (-p.1) • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) := by
  unfold fromLocalRev; module

private lemma fromLocalRev_sub_Vj (V : Fin 5 → Pt) (j : Fin 5) (p : Pt) :
    fromLocalRev V j p - V j =
      (1 - p.1) • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) := by
  unfold fromLocalRev
  calc V (j + 1) - p.1 • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) - V j
      = (V (j + 1) - V j) - p.1 • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) := by abel
    _ = (1 - p.1) • edgeVec V j + (p.2 / earD V j) • edgeVec V (j - 1) := by
        rw [show V (j + 1) - V j = edgeVec V j from rfl]; module

lemma cg_fromLocal_det {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) :
    det2 (edgeVec V j) (-(1 / earD V (j + 1)) • edgeVec V (j + 1)) = -1 := by
  rw [det2_smul_right, show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
    unfold earD; rw [cg_fin5_add1_sub1]]
  field_simp [ne_of_gt (hP.hD (j + 1))]

lemma cg_fromLocalRev_det {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) :
    det2 (-edgeVec V j) ((1 / earD V j) • edgeVec V (j - 1)) = 1 := by
  rw [cg_det2_neg_left, det2_smul_right, det2_antisymm,
    show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl]
  field_simp [ne_of_gt (hP.hD j)]

lemma toLocal_fromLocal {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    toLocal V j (fromLocal V j p) = p := by
  have hD : earD V (j + 1) ≠ 0 := ne_of_gt (hP.hD (j + 1))
  have hd : det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) := by
    unfold earD; rw [cg_fin5_add1_sub1]
  ext
  · simp only [toLocal, cg_fromLocal_sub_Vj, det2_sub_left, det2_smul_left, det2_self, mul_zero,
      sub_zero, hd]; field_simp [hD]
  · simp only [toLocal, yHeight, cg_fromLocal_sub_Vj, det2_sub_left, det2_smul_left, det2_self,
      mul_zero, zero_sub]; rw [det2_antisymm, hd]; field_simp [hD]

lemma fromLocal_toLocal {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    fromLocal V j (toLocal V j Y) = Y := by
  have hD : earD V (j + 1) ≠ 0 := ne_of_gt (hP.hD (j + 1))
  have hc := cg_det2_cramer (Y - V j) (edgeVec V j) (edgeVec V (j + 1))
  rw [show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
    unfold earD; rw [cg_fin5_add1_sub1]] at hc
  have hc1 := congr_arg Prod.fst hc; have hc2 := congr_arg Prod.snd hc
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hc1 hc2
  unfold fromLocal toLocal yHeight
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp [hD]; linear_combination -hc1
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp [hD]; linear_combination -hc2

lemma toLocalRev_fromLocalRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    toLocalRev V j (fromLocalRev V j p) = p := by
  have hD : earD V j ≠ 0 := ne_of_gt (hP.hD j)
  have hd : det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j := rfl
  ext
  · simp only [toLocalRev, cg_fromLocalRev_sub_Vj1, det2_add_left, det2_smul_left, det2_self,
      mul_zero, add_zero]; rw [det2_antisymm, hd]; field_simp [hD]
  · simp only [toLocalRev, yHeight, fromLocalRev_sub_Vj, det2_add_left, det2_smul_left, det2_self,
      mul_zero, zero_add, hd]; field_simp [hD]

lemma fromLocalRev_toLocalRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    fromLocalRev V j (toLocalRev V j Y) = Y := by
  have hD : earD V j ≠ 0 := ne_of_gt (hP.hD j)
  have hc := cg_det2_cramer (Y - V (j + 1)) (edgeVec V (j - 1)) (edgeVec V j)
  have hy : det2 (Y - V (j + 1)) (edgeVec V j) = yHeight V j Y := by
    unfold yHeight
    rw [show Y - V (j + 1) = (Y - V j) - edgeVec V j by unfold edgeVec; abel,
      det2_sub_left, det2_self, sub_zero]
  rw [show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl, hy] at hc
  have hc1 := congr_arg Prod.fst hc; have hc2 := congr_arg Prod.snd hc
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hc1 hc2
  unfold fromLocalRev toLocalRev
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp [hD]; linear_combination -hc1
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp [hD]; linear_combination -hc2

lemma toLocal_fromLocalRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    toLocal V j (fromLocalRev V j p) = (1 - p.1 + earLambda V j * p.2, p.2) := by
  have hD0 : earD V j ≠ 0 := ne_of_gt (hP.hD j)
  have hD1 : earD V (j + 1) ≠ 0 := ne_of_gt (hP.hD (j + 1))
  ext
  · simp only [toLocal, fromLocalRev_sub_Vj, det2_add_left, det2_smul_left, earLambda,
      show det2 (edgeVec V j) (edgeVec V (j + 1)) = earD V (j + 1) by
        unfold earD; rw [cg_fin5_add1_sub1],
      show det2 (edgeVec V (j - 1)) (edgeVec V (j + 1)) = earT V j from rfl]
    field_simp [hD0, hD1]
  · simp only [toLocal, yHeight, fromLocalRev_sub_Vj, det2_add_left, det2_smul_left, det2_self,
      mul_zero, zero_add, show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl]
    field_simp [hD0]

lemma toLocalRev_fromLocal {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (p : Pt) :
    toLocalRev V j (fromLocal V j p) = (1 - p.1 + earLambda V j * p.2, p.2) := by
  have hD0 : earD V j ≠ 0 := ne_of_gt (hP.hD j)
  have hD1 : earD V (j + 1) ≠ 0 := ne_of_gt (hP.hD (j + 1))
  ext
  · simp only [toLocalRev, fromLocal_sub_Vj1, det2_sub_left, det2_smul_left, earLambda,
      show det2 (edgeVec V j) (edgeVec V (j - 1)) = -earD V j by rw [det2_antisymm]; rfl,
      show det2 (edgeVec V (j + 1)) (edgeVec V (j - 1)) = -earT V j by rw [det2_antisymm]; rfl]
    field_simp [hD0, hD1]; ring
  · simpa [toLocal, toLocalRev] using congr_arg Prod.snd (toLocal_fromLocal hP j p)

lemma area_image_fromLocal {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (C : Set Pt) :
    area (fromLocal V j '' C) = area C := by
  have heq : fromLocal V j '' C =
      (fun p : Pt => V j + p.1 • edgeVec V j +
        p.2 • (-(1 / earD V (j + 1)) • edgeVec V (j + 1))) '' C := by
    congr 1; funext p; exact cg_fromLocal_eq_affine V j p
  rw [heq, cg_area_image_affine_eq, cg_fromLocal_det hP j]; simp

lemma area_image_toLocal {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (S : Set Pt) :
    area (toLocal V j '' S) = area S := by
  have heq : fromLocal V j '' (toLocal V j '' S) = S := by
    ext Y; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨Z, hZ, h1⟩, h2⟩ => by rw [← h2, ← h1, fromLocal_toLocal hP j Z]; exact hZ,
      fun hY => ⟨toLocal V j Y, ⟨Y, hY, rfl⟩, fromLocal_toLocal hP j Y⟩⟩
  rw [← area_image_fromLocal hP j (toLocal V j '' S), heq]

lemma area_image_fromLocalRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (C : Set Pt) :
    area (fromLocalRev V j '' C) = area C := by
  have heq : fromLocalRev V j '' C =
      (fun p : Pt => V (j + 1) + p.1 • (-edgeVec V j) +
        p.2 • ((1 / earD V j) • edgeVec V (j - 1))) '' C := by
    congr 1; funext p; exact cg_fromLocalRev_eq_affine V j p
  rw [heq, cg_area_image_affine_eq, cg_fromLocalRev_det hP j]; simp

lemma area_image_toLocalRev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (S : Set Pt) :
    area (toLocalRev V j '' S) = area S := by
  have heq : fromLocalRev V j '' (toLocalRev V j '' S) = S := by
    ext Y; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨Z, hZ, h1⟩, h2⟩ => by rw [← h2, ← h1, fromLocalRev_toLocalRev hP j Z]; exact hZ,
      fun hY => ⟨toLocalRev V j Y, ⟨Y, hY, rfl⟩, fromLocalRev_toLocalRev hP j Y⟩⟩
  rw [← area_image_fromLocalRev hP j (toLocalRev V j '' S), heq]

lemma mPlus_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) : 0 < mPlus V j := by
  unfold mPlus; rw [← Rminus_eq_earD_add_earT]
  exact div_pos (mul_pos (hP.hD j) (hP.hD (j + 1))) (hP.Rminus_pos j)

lemma mPlusRev_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) : 0 < mPlusRev V j := by
  unfold mPlusRev
  rw [show earD V j + earT V j = Rplus V (j + 1) by rw [Rplus_eq_earD_add_earT, cg_fin5_add1_sub1]]
  exact div_pos (mul_pos (hP.hD j) (hP.hD (j + 1))) (hP.Rplus_pos (j + 1))

lemma cap_coords_bounds {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) {Y : Pt}
    (hSj : det2 (Y - V j) (diagVec V j) ≤ 0)
    (hSj1 : det2 (Y - V (j + 1)) (diagVec V (j + 1)) ≤ 0) :
    let p := toLocal V j Y
    p.2 ≤ mPlus V j * p.1 ∧
    p.2 ≤ earD V (j + 1) * (1 - p.1) ∧
    p.2 ≤ earD V j * earD V (j + 1) / (earD V j + earD V (j + 1) + earT V j) := by
  intro p
  have hY : Y = fromLocal V j p := (fromLocal_toLocal hP j Y).symm
  have hD0 := hP.hD j; have hD1 := hP.hD (j + 1)
  have hRm : 0 < earD V (j + 1) + earT V j := by
    rw [← Rminus_eq_earD_add_earT]; exact hP.Rminus_pos j
  have h1 : det2 (Y - V j) (diagVec V j) =
      -p.1 * earD V j + p.2 * (earD V (j + 1) + earT V j) / earD V (j + 1) := by
    rw [hY, cg_fromLocal_sub_Vj, det2_sub_left, det2_smul_left, det2_smul_left,
      show det2 (edgeVec V j) (diagVec V j) = -earD V j by
        unfold diagVec earD; rw [det2_add_right, det2_self, add_zero, det2_antisymm],
      show det2 (edgeVec V (j + 1)) (diagVec V j) = -(earD V (j + 1) + earT V j) by
        rw [det2_antisymm, det2_diagVec_edgeVec_succ]]
    field_simp [ne_of_gt hD1]; ring
  have h2 : det2 (Y - V (j + 1)) (diagVec V (j + 1)) = (p.1 - 1) * earD V (j + 1) + p.2 := by
    rw [hY, fromLocal_sub_Vj1, det2_sub_left, det2_smul_left, det2_smul_left,
      show det2 (edgeVec V j) (diagVec V (j + 1)) = earD V (j + 1) by
        unfold diagVec earD; rw [cg_fin5_add1_sub1, det2_add_right, det2_self, zero_add],
      show det2 (edgeVec V (j + 1)) (diagVec V (j + 1)) = -earD V (j + 1) by
        unfold diagVec earD; rw [cg_fin5_add1_sub1, det2_add_right, det2_self, add_zero, det2_antisymm]]
    field_simp [ne_of_gt hD1]; ring
  have hb1 : p.2 ≤ mPlus V j * p.1 := by
    unfold mPlus; rw [h1] at hSj
    have hmul : p.2 * (earD V (j + 1) + earT V j) ≤ p.1 * earD V j * earD V (j + 1) := by
      have := mul_le_mul_of_nonneg_right hSj (le_of_lt hD1)
      field_simp [ne_of_gt hD1] at this; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hRm]; linarith
  have hb2 : p.2 ≤ earD V (j + 1) * (1 - p.1) := by rw [h2] at hSj1; linarith
  refine ⟨hb1, hb2, ?_⟩
  rw [le_div_iff₀ (by linarith : 0 < earD V j + earD V (j + 1) + earT V j)]
  have hmul1 : p.2 * (earD V (j + 1) + earT V j) ≤ p.1 * (earD V j * earD V (j + 1)) := by
    have := mul_le_mul_of_nonneg_right hb1 (le_of_lt hRm)
    unfold mPlus at this; field_simp [ne_of_gt hRm] at this; linarith
  nlinarith [hb2, hD0, hmul1]

lemma cap_coords_bounds_rev {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) {Y : Pt}
    (hSj : det2 (Y - V j) (diagVec V j) ≤ 0)
    (hSj1 : det2 (Y - V (j + 1)) (diagVec V (j + 1)) ≤ 0) :
    let p := toLocalRev V j Y
    p.2 ≤ mPlusRev V j * p.1 ∧ p.2 ≤ earD V j * (1 - p.1) := by
  intro p
  have hY : Y = fromLocalRev V j p := (fromLocalRev_toLocalRev hP j Y).symm
  have hD0 := hP.hD j
  have hRp : 0 < earD V j + earT V j := by
    rw [show earD V j + earT V j = Rplus V (j + 1) by rw [Rplus_eq_earD_add_earT, cg_fin5_add1_sub1]]
    exact hP.Rplus_pos (j + 1)
  have h1 : det2 (Y - V (j + 1)) (diagVec V (j + 1)) =
      -p.1 * earD V (j + 1) + p.2 * (earD V j + earT V j) / earD V j := by
    rw [hY, cg_fromLocalRev_sub_Vj1, det2_add_left, det2_smul_left, det2_smul_left,
      show det2 (edgeVec V j) (diagVec V (j + 1)) = earD V (j + 1) by
        unfold diagVec earD; rw [cg_fin5_add1_sub1, det2_add_right, det2_self, zero_add],
      show det2 (edgeVec V (j - 1)) (diagVec V (j + 1)) = earD V j + earT V j by
        unfold diagVec earD earT; rw [cg_fin5_add1_sub1, det2_add_right]]
    ring
  have h2 : det2 (Y - V j) (diagVec V j) = (p.1 - 1) * earD V j + p.2 := by
    rw [hY, fromLocalRev_sub_Vj, det2_add_left, det2_smul_left, det2_smul_left,
      show det2 (edgeVec V j) (diagVec V j) = -earD V j by
        unfold diagVec earD; rw [det2_add_right, det2_self, add_zero, det2_antisymm],
      show det2 (edgeVec V (j - 1)) (diagVec V j) = earD V j by
        unfold diagVec earD; rw [det2_add_right, det2_self, zero_add]]
    field_simp [ne_of_gt hD0]; ring
  refine ⟨?_, by rw [h2] at hSj; linarith⟩
  unfold mPlusRev; rw [h1] at hSj1
  have hmul : p.2 * (earD V j + earT V j) ≤ p.1 * earD V (j + 1) * earD V j := by
    have := mul_le_mul_of_nonneg_right hSj1 (le_of_lt hD0)
    field_simp [ne_of_gt hD0] at this; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hRp]; linarith

lemma one_sub_earLambda_mul_pos {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) {y : ℝ}
    (hy0 : 0 ≤ y)
    (hy : y ≤ earD V j * earD V (j + 1) / (earD V j + earD V (j + 1) + earT V j)) :
    0 < 1 - earLambda V j * y := by
  have hD0 := hP.hD j; have hD1 := hP.hD (j + 1)
  have hRm : 0 < earD V (j + 1) + earT V j := by
    rw [← Rminus_eq_earD_add_earT]; exact hP.Rminus_pos j
  have hden : 0 < earD V j + earD V (j + 1) + earT V j := by linarith
  unfold earLambda
  by_cases hT : 0 ≤ earT V j
  · have hmul : earT V j / (earD V j * earD V (j + 1)) * y ≤
        earT V j / (earD V j + earD V (j + 1) + earT V j) := by
      calc _ ≤ earT V j / (earD V j * earD V (j + 1)) *
            (earD V j * earD V (j + 1) / (earD V j + earD V (j + 1) + earT V j)) :=
            mul_le_mul_of_nonneg_left hy (div_nonneg hT (le_of_lt (mul_pos hD0 hD1)))
        _ = _ := by field_simp [ne_of_gt hD0, ne_of_gt hD1]
    have hlt : earT V j / (earD V j + earD V (j + 1) + earT V j) < 1 := by
      rw [div_lt_one hden]; linarith
    linarith
  · have hnp := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hT) (le_of_lt (mul_pos hD0 hD1))) hy0
    linarith

lemma yHeight_succ_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    yHeight V (j + 1) Y = ((toLocal V j Y).1 - 1) * earD V (j + 1) := by
  have hY := (fromLocal_toLocal hP j Y).symm
  set p := toLocal V j Y; unfold yHeight; rw [hY, fromLocal_sub_Vj1]
  rw [det2_sub_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, sub_zero]
  unfold earD; rw [cg_fin5_add1_sub1]

lemma yHeight_add2_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    yHeight V (j + 2) Y = ((toLocal V j Y).1 - 1) * earT V (j + 1) -
      (1 + (toLocal V j Y).2 / earD V (j + 1)) * earD V (j + 2) := by
  have hY := (fromLocal_toLocal hP j Y).symm
  set p := toLocal V j Y; unfold yHeight; rw [hY]
  have hsub : fromLocal V j p - V (j + 2) =
      (p.1 - 1) • edgeVec V j - (1 + p.2 / earD V (j + 1)) • edgeVec V (j + 1) := by
    have : fromLocal V j p - V (j + 2) = (fromLocal V j p - V (j + 1)) - edgeVec V (j + 1) := by
      unfold edgeVec; rw [cg_fin5_add1_add1]; abel
    rw [this, fromLocal_sub_Vj1]; module
  rw [hsub, det2_sub_left, det2_smul_left, det2_smul_left,
    show det2 (edgeVec V j) (edgeVec V (j + 2)) = earT V (j + 1) by
      unfold earT; rw [cg_fin5_add1_sub1, cg_fin5_add1_add1],
    show det2 (edgeVec V (j + 1)) (edgeVec V (j + 2)) = earD V (j + 2) by
      unfold earD; rw [cg_fin5_add2_sub1]]

lemma yHeight_pred_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    yHeight V (j - 1) Y = ((toLocalRev V j Y).1 - 1) * earD V j := by
  have hY := (fromLocalRev_toLocalRev hP j Y).symm
  set p := toLocalRev V j Y; unfold yHeight; rw [hY]
  have hsub : fromLocalRev V j p - V (j - 1) =
      (1 - p.1) • edgeVec V j + (1 + p.2 / earD V j) • edgeVec V (j - 1) := by
    have : fromLocalRev V j p - V (j - 1) = (fromLocalRev V j p - V j) + edgeVec V (j - 1) := by
      unfold edgeVec; rw [cg_fin5_sub1_add1]; abel
    rw [this, fromLocalRev_sub_Vj]; module
  rw [hsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero,
    det2_antisymm, show det2 (edgeVec V (j - 1)) (edgeVec V j) = earD V j from rfl]; ring

lemma yHeight_sub2_eq {V : Fin 5 → Pt} (hP : ConvexPentagon V) (j : Fin 5) (Y : Pt) :
    yHeight V (j - 2) Y = ((toLocalRev V j Y).1 - 1) * earT V (j - 1) -
      (1 + (toLocalRev V j Y).2 / earD V j) * earD V (j - 1) := by
  have hY := (fromLocalRev_toLocalRev hP j Y).symm
  set p := toLocalRev V j Y; unfold yHeight; rw [hY]
  have hsub : fromLocalRev V j p - V (j - 2) =
      (1 - p.1) • edgeVec V j + (1 + p.2 / earD V j) • edgeVec V (j - 1) + edgeVec V (j - 2) := by
    have : fromLocalRev V j p - V (j - 2) =
        (fromLocalRev V j p - V j) + edgeVec V (j - 1) + edgeVec V (j - 2) := by
      unfold edgeVec; rw [cg_fin5_sub2_add1, cg_fin5_sub1_add1]; abel
    rw [this, fromLocalRev_sub_Vj]; module
  rw [hsub, det2_add_left, det2_add_left, det2_self, add_zero, det2_smul_left, det2_smul_left,
    show det2 (edgeVec V j) (edgeVec V (j - 2)) = -earT V (j - 1) by
      rw [det2_antisymm]; unfold earT; rw [cg_fin5_sub1_add1, cg_fin5_sub1_sub1, cg_fin5_sub2_eq_add3],
    show det2 (edgeVec V (j - 1)) (edgeVec V (j - 2)) = -earD V (j - 1) by
      rw [det2_antisymm]; unfold earD; rw [cg_fin5_sub1_sub1, cg_fin5_sub2_eq_add3]]; ring

lemma openCap_local_bounds {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0)
    (j : Fin 5) {Y : Pt} (hY : Y ∈ openCap K V j) :
    0 < (toLocal V j Y).1 ∧ (toLocal V j Y).1 < 1 ∧
    ∀ j' : Fin 5, j' ≠ j → yHeight V j' Y < 0 := by
  have hb := cap_coords_bounds hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)
  have hbr := cap_coords_bounds_rev hP j (hSupp j Y hY.1) (hSupp (j + 1) Y hY.1)
  have hy_pos : 0 < (toLocal V j Y).2 := hY.2
  have hyr_pos : 0 < (toLocalRev V j Y).2 := hY.2
  have ht_pos : 0 < (toLocal V j Y).1 := by nlinarith [hb.1, mPlus_pos hP j]
  have ht_lt : (toLocal V j Y).1 < 1 := by nlinarith [hb.2.1, hP.hD (j + 1)]
  have htr_pos : 0 < (toLocalRev V j Y).1 := by nlinarith [hbr.1, mPlusRev_pos hP j]
  have htr_lt : (toLocalRev V j Y).1 < 1 := by nlinarith [hbr.2, hP.hD j]
  refine ⟨ht_pos, ht_lt, fun j' hj' => ?_⟩
  have hcases : j' = j + 1 ∨ j' = j + 2 ∨ j' = j - 1 ∨ j' = j - 2 := by
    fin_cases j <;> fin_cases j' <;> first | contradiction | decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [yHeight_succ_eq hP j Y]; exact mul_neg_of_neg_of_pos (by linarith) (hP.hD (j + 1))
  · rw [yHeight_add2_eq hP j Y]
    have hRm : 0 < earD V (j + 2) + earT V (j + 1) := by
      have := Rminus_eq_earD_add_earT V (j + 1); rw [cg_fin5_add1_add1] at this
      rw [← this]; exact hP.Rminus_pos (j + 1)
    have hdiv := div_pos hy_pos (hP.hD (j + 1))
    by_cases hT : 0 ≤ earT V (j + 1) <;> nlinarith [hP.hD (j + 2)]
  · rw [yHeight_pred_eq hP j Y]; exact mul_neg_of_neg_of_pos (by linarith) (hP.hD j)
  · rw [yHeight_sub2_eq hP j Y]
    have hRp : 0 < earD V (j - 1) + earT V (j - 1) := by
      rw [← Rplus_eq_earD_add_earT]; exact hP.Rplus_pos j
    have hdiv := div_pos hyr_pos (hP.hD j)
    by_cases hT : 0 ≤ earT V (j - 1) <;> nlinarith [hP.hD (j - 1)]

lemma open_caps_disjoint {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0) :
    (∀ j j' : Fin 5, j ≠ j' → Disjoint (openCap K V j) (openCap K V j')) ∧
    (⋃ j : Fin 5, openCap K V j) = K \ convexHull ℝ (Set.range V) := by
  refine ⟨fun j j' hne => Set.disjoint_left.mpr fun Y hYj hYj' =>
      by linarith [(openCap_local_bounds hP hSupp j hYj).2.2 j' hne.symm, hYj'.2], ?_⟩
  rw [convexHull_pentagon_eq_inter_halfPlanes hP]
  ext Y
  simp only [Set.mem_iUnion, openCap, Set.mem_sdiff, Set.mem_iInter, not_forall]
  constructor
  · rintro ⟨j, hYK, hj⟩
    exact ⟨hYK, j, fun hle => not_lt_of_ge hle hj⟩
  · rintro ⟨hYK, j, hnot⟩
    exact ⟨j, hYK, lt_of_not_ge hnot⟩

lemma exists_capH_attained {K : Set Pt} {V : Fin 5 → Pt} (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K) (j : Fin 5) :
    ∃ Y ∈ K, yHeight V j Y = capH K V j ∧ ∀ Z ∈ K, yHeight V j Z ≤ capH K V j := by
  rcases hK.compact.exists_isMaxOn ⟨V j, hVK j⟩ (cg_continuous_yHeight V j).continuousOn with
    ⟨Y, hYK, hmax⟩
  have hgr : IsGreatest (yHeight V j '' K) (yHeight V j Y) :=
    ⟨⟨Y, hYK, rfl⟩, fun _ ⟨Z, hZK, h⟩ => h ▸ hmax hZK⟩
  have heq : capH K V j = yHeight V j Y := hgr.csSup_eq
  exact ⟨Y, hYK, heq.symm, fun Z hZK => by rw [heq]; exact hmax hZK⟩

lemma capH_nonneg_le_capB {K : Set Pt} {V : Fin 5 → Pt} (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K) (j : Fin 5) :
    0 ≤ capH K V j ∧ capH K V j ≤ capB K V j := by
  rcases exists_capH_attained hK hVK j with ⟨Y, hYK, hYeq, hYmax⟩
  have h0 : 0 ≤ capH K V j := by
    have : yHeight V j (V j) = 0 := by simp [yHeight, det2]
    linarith [hYmax (V j) (hVK j)]
  refine ⟨h0, ?_⟩
  have hconv : Convex ℝ (closedCap K V j) :=
    hK.convex.inter (cg_convex_det2_ge (V j) (edgeVec V j) 0)
  have hsub : convexHull ℝ ({V j, Y, V (j + 1)} : Set Pt) ⊆ closedCap K V j := by
    apply convexHull_min _ hconv
    rintro x (rfl | rfl | rfl)
    · exact ⟨hVK j, by simp [yHeight, det2]⟩
    · exact ⟨hYK, by linarith⟩
    · exact ⟨hVK (j + 1), by unfold yHeight edgeVec; rw [det2_self]⟩
  have hfin : MeasureTheory.volume (closedCap K V j) ≠ ⊤ :=
    (hK.compact.inter_right (isClosed_le continuous_const (cg_continuous_yHeight V j))).measure_lt_top.ne
  have hle := cg_area_mono hsub hfin
  have hdet : det2 (Y - V j) (V (j + 1) - V j) = capH K V j := hYeq
  rw [cg_area_triangle_of_nonneg (by rw [hdet]; exact h0), hdet] at hle
  unfold capB; linarith

private lemma volume_closedCap_eq_openCap {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V)
    (hK : Body K) (j : Fin 5) :
    MeasureTheory.volume (closedCap K V j) = MeasureTheory.volume (openCap K V j) := by
  have hsplit : closedCap K V j = openCap K V j ∪ { Y ∈ K | yHeight V j Y = 0 } := by
    ext Y; simp only [closedCap, openCap, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun ⟨h1, h2⟩ => (lt_or_eq_of_le h2).elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨h1, h.symm⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, le_of_eq h2.symm⟩)⟩
  have hnull : MeasureTheory.volume { Y ∈ K | yHeight V j Y = 0 } = 0 :=
    MeasureTheory.measure_mono_null (fun _ h => h.2)
      (cg_volume_line_zero (V j) (edgeVec V j) (hP.edgeVec_ne_zero j))
  have hmeas : MeasurableSet { Y ∈ K | yHeight V j Y = 0 } :=
    hK.compact.isClosed.measurableSet.inter
      (isClosed_eq (cg_continuous_yHeight V j) continuous_const).measurableSet
  have hdisj : Disjoint (openCap K V j) { Y ∈ K | yHeight V j Y = 0 } :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2]
  rw [hsplit, MeasureTheory.measure_union hdisj hmeas, hnull, add_zero]

lemma sum_capB_eq {K : Set Pt} {V : Fin 5 → Pt} (hP : ConvexPentagon V) (hK : Body K)
    (hVK : ∀ i : Fin 5, V i ∈ K)
    (hSupp : ∀ i : Fin 5, ∀ Y ∈ K, det2 (Y - V i) (diagVec V i) ≤ 0) :
    ∑ j : Fin 5, capB K V j = 2 * area K - pentagonDoubleArea V := by
  have hdisj := open_caps_disjoint hP hSupp
  let T := convexHull ℝ (Set.range V)
  have hTK : T ⊆ K := convexHull_min (by rintro _ ⟨k, rfl⟩; exact hVK k) hK.convex
  have hKeq : K = T ∪ ⋃ j : Fin 5, openCap K V j := by
    rw [hdisj.2]; exact (Set.union_sdiff_cancel hTK).symm
  have hopen_meas : ∀ j : Fin 5, MeasurableSet (openCap K V j) := fun j =>
    hK.compact.isClosed.measurableSet.inter
      (isOpen_lt (continuous_const : Continuous fun _ : Pt => (0 : ℝ))
        (cg_continuous_yHeight V j)).measurableSet
  have hvol : MeasureTheory.volume K =
      MeasureTheory.volume T + ∑ j : Fin 5, MeasureTheory.volume (openCap K V j) := by
    conv_lhs => rw [hKeq]
    rw [MeasureTheory.measure_union (hdisj.2 ▸ disjoint_sdiff_self_right)
      (MeasurableSet.iUnion hopen_meas),
      MeasureTheory.measure_iUnion (fun i j hij => hdisj.1 i j hij) hopen_meas, tsum_fintype]
  have hcap_fin : ∀ j : Fin 5, MeasureTheory.volume (openCap K V j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hK.compact.measure_lt_top.ne (MeasureTheory.measure_mono fun _ h => h.1)
  have hsum_fin : (∑ j : Fin 5, MeasureTheory.volume (openCap K V j)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun j _ => lt_top_iff_ne_top.mpr (hcap_fin j)).ne
  have harea : area K = area T + ∑ j : Fin 5, area (openCap K V j) := by
    unfold area
    rw [hvol, ENNReal.toReal_add (volume_convexHull_fin_ne_top V) hsum_fin,
      ENNReal.toReal_sum (fun j _ => hcap_fin j)]
  rw [pentagon_area_eq hP] at harea
  have hB : ∀ j : Fin 5, capB K V j = 2 * area (openCap K V j) := fun j => by
    unfold capB area; rw [volume_closedCap_eq_openCap hP hK j]
  simp_rw [hB, ← Finset.mul_sum]; linarith

end KuperbergArea
