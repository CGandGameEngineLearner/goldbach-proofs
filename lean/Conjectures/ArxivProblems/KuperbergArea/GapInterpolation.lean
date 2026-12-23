import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-!
# Section 3.4: Constant-Area Gap Interpolation and 4-Periodic Gluing

This module formalizes:
1. The explicit constant-area parametrization `gapS`, `gapT` and identity (3.5).
2. Single-gap parallelogram interpolation (`GapEndpoints`, `interpolate_gap`) together with
   cyclic/reversed gap reduction (`GeneralGapEndpoints`, `interpolate_general_gap`).
3. Gluing a compact chain with gap bridges on `[0, 1]` into a continuous 4-periodic
   `MovingFrame K` (`gluePath`, `build_moving_frame`), including the `ccw` orientation theorem
   from nondecreasing supporting angles.
-/

/-! ### Part 1: Explicit Constant-Area Parametrization (`gapS`, `gapT`) -/

/-- The primary speed parameter `s(w) = w / (w + (b / 2) * (1 - w)^2)` on `[0, 1]`. -/
noncomputable def gapS (b w : ℝ) : ℝ :=
  w / (w + (b / 2) * (1 - w) ^ 2)

/-- The secondary speed parameter `t(w) = w * s(w)` on `[0, 1]`. -/
noncomputable def gapT (b w : ℝ) : ℝ :=
  w * gapS b w

/-- The four midpoint progress parameters `(s, t, a*s + (1-a)*t, b*s + (1-b)*t)`. -/
noncomputable def gapParam (a b : ℝ) (i : Fin 4) (w : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => gapS b w
  | ⟨1, _⟩ => gapT b w
  | ⟨2, _⟩ => a * gapS b w + (1 - a) * gapT b w
  | ⟨3, _⟩ => b * gapS b w + (1 - b) * gapT b w

lemma gapS_denom_pos {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    0 < w + (b / 2) * (1 - w) ^ 2 := by
  rcases eq_or_lt_of_le hw with rfl | hpos
  · linarith
  · have hsq : 0 ≤ (b / 2) * (1 - w) ^ 2 := by positivity
    linarith

lemma gapS_denom_ne_zero {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    w + (b / 2) * (1 - w) ^ 2 ≠ 0 :=
  ne_of_gt (gapS_denom_pos hb hw)

lemma gapS_zero (b : ℝ) : gapS b 0 = 0 := by
  simp [gapS]

lemma gapS_one (b : ℝ) : gapS b 1 = 1 := by
  simp [gapS]

lemma gapT_zero (b : ℝ) : gapT b 0 = 0 := by
  simp [gapT]

lemma gapT_one (b : ℝ) : gapT b 1 = 1 := by
  simp [gapT, gapS]

lemma continuousOn_gapS {b : ℝ} (hb : 0 < b) :
    ContinuousOn (gapS b) (Set.Icc 0 1) := by
  unfold gapS
  refine continuousOn_id.div ?_ (fun w hw => gapS_denom_ne_zero hb hw.1)
  have h1 : ContinuousOn (fun w : ℝ => (1 - w) ^ 2) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  exact continuousOn_id.add (continuousOn_const.mul h1)

lemma continuousOn_gapT {b : ℝ} (hb : 0 < b) :
    ContinuousOn (gapT b) (Set.Icc 0 1) :=
  continuousOn_id.mul (continuousOn_gapS hb)

lemma gapS_sub_gapS {b w₁ w₂ : ℝ} (hb : 0 < b) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    gapS b w₂ - gapS b w₁ =
      (b / 2) * (w₂ - w₁) * (1 - w₁ * w₂) /
        ((w₁ + (b / 2) * (1 - w₁) ^ 2) * (w₂ + (b / 2) * (1 - w₂) ^ 2)) := by
  unfold gapS
  have hd₁ : w₁ + (b / 2) * (1 - w₁) ^ 2 ≠ 0 := gapS_denom_ne_zero hb hw₁
  have hd₂ : w₂ + (b / 2) * (1 - w₂) ^ 2 ≠ 0 := gapS_denom_ne_zero hb hw₂
  rw [div_sub_div _ _ hd₂ hd₁, div_eq_div_iff (mul_ne_zero hd₂ hd₁) (mul_ne_zero hd₁ hd₂)]
  ring

lemma strictMonoOn_gapS {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (gapS b) (Set.Icc 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hdiff := gapS_sub_gapS hb hw₁.1 hw₂.1
  have hnum : 0 < (b / 2) * (w₂ - w₁) * (1 - w₁ * w₂) := by
    have hb2 : 0 < b / 2 := by linarith
    have hwsub : 0 < w₂ - w₁ := by linarith
    have hprod : w₁ * w₂ < 1 := by
      have hw₁_lt : w₁ < 1 := lt_of_lt_of_le hlt hw₂.2
      nlinarith [hw₁.1, hw₂.1, hw₂.2]
    have h1prod : 0 < 1 - w₁ * w₂ := by linarith
    exact mul_pos (mul_pos hb2 hwsub) h1prod
  have hden : 0 < (w₁ + (b / 2) * (1 - w₁) ^ 2) * (w₂ + (b / 2) * (1 - w₂) ^ 2) :=
    mul_pos (gapS_denom_pos hb hw₁.1) (gapS_denom_pos hb hw₂.1)
  have hpos : 0 < gapS b w₂ - gapS b w₁ := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

lemma gapS_mem_Icc {b w : ℝ} (hb : 0 < b) (hw : w ∈ Set.Icc 0 1) :
    gapS b w ∈ Set.Icc 0 1 := by
  have hd : 0 < w + (b / 2) * (1 - w) ^ 2 := gapS_denom_pos hb hw.1
  have hsq : 0 ≤ (b / 2) * (1 - w) ^ 2 := by positivity
  constructor
  · exact div_nonneg hw.1 (le_of_lt hd)
  · rw [gapS, div_le_one hd]
    linarith

lemma strictMonoOn_gapT {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (gapT b) (Set.Icc 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hs_lt : gapS b w₁ < gapS b w₂ := strictMonoOn_gapS hb hw₁ hw₂ hlt
  have hs₁_nonneg : 0 ≤ gapS b w₁ := (gapS_mem_Icc hb hw₁).1
  have hw₂_pos : 0 < w₂ := lt_of_le_of_lt hw₁.1 hlt
  unfold gapT
  nlinarith

lemma gapT_mem_Icc {b w : ℝ} (hb : 0 < b) (hw : w ∈ Set.Icc 0 1) :
    gapT b w ∈ Set.Icc 0 1 := by
  have hs := gapS_mem_Icc hb hw
  constructor
  · exact mul_nonneg hw.1 hs.1
  · unfold gapT
    nlinarith [hw.1, hw.2, hs.1, hs.2]

lemma gapS_gapT_area_eq_raw {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    b * (gapS b w - gapT b w) ^ 2 - 2 * gapT b w * (1 - gapS b w) = 0 := by
  set d := w + (b / 2) * (1 - w) ^ 2
  have hd : d ≠ 0 := gapS_denom_ne_zero hb hw
  have hst : gapS b w - gapT b w = w * (1 - w) / d := by
    unfold gapT gapS
    ring
  have h1s : 1 - gapS b w = (b / 2) * (1 - w) ^ 2 / d := by
    rw [eq_div_iff hd]
    unfold gapS
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd]
    dsimp [d]
    ring
  rw [hst, h1s]
  unfold gapT gapS
  ring

/-- Exact area-preservation identity (3.5) for `gapS` and `gapT`. -/
lemma gapS_gapT_area_eq {a b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    a * b * (gapS b w - gapT b w) ^ 2 - 2 * a * gapT b w * (1 - gapS b w) = 0 := by
  have hraw := gapS_gapT_area_eq_raw hb hw
  linear_combination a * hraw

lemma gapParam_zero (a b : ℝ) (i : Fin 4) : gapParam a b i 0 = 0 := by
  fin_cases i <;> simp [gapParam, gapS_zero, gapT_zero]

lemma gapParam_one (a b : ℝ) (i : Fin 4) : gapParam a b i 1 = 1 := by
  fin_cases i <;> simp [gapParam, gapS_one, gapT_one]

lemma continuousOn_gapParam {a b : ℝ} (hb : 0 < b) (i : Fin 4) :
    ContinuousOn (gapParam a b i) (Set.Icc 0 1) := by
  have hs := continuousOn_gapS hb
  have ht := continuousOn_gapT hb
  fin_cases i
  · exact hs
  · exact ht
  · exact (continuousOn_const.mul hs).add (continuousOn_const.mul ht)
  · exact (continuousOn_const.mul hs).add (continuousOn_const.mul ht)

lemma strictMonoOn_gapParam {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i : Fin 4) :
    StrictMonoOn (gapParam a b i) (Set.Icc 0 1) := by
  have hs := strictMonoOn_gapS hb0
  have ht := strictMonoOn_gapT hb0
  fin_cases i
  · exact hs
  · exact ht
  · intro w₁ hw₁ w₂ hw₂ hlt
    have h1 := hs hw₁ hw₂ hlt
    have h2 := ht hw₁ hw₂ hlt
    change a * gapS b w₁ + (1 - a) * gapT b w₁ < a * gapS b w₂ + (1 - a) * gapT b w₂
    nlinarith
  · intro w₁ hw₁ w₂ hw₂ hlt
    have h1 := hs hw₁ hw₂ hlt
    have h2 := ht hw₁ hw₂ hlt
    change b * gapS b w₁ + (1 - b) * gapT b w₁ < b * gapS b w₂ + (1 - b) * gapT b w₂
    nlinarith

lemma gapParam_mem_Icc {a b w : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i : Fin 4) (hw : w ∈ Set.Icc 0 1) :
    gapParam a b i w ∈ Set.Icc 0 1 := by
  have hs := gapS_mem_Icc hb0 hw
  have ht := gapT_mem_Icc hb0 hw
  fin_cases i
  · exact hs
  · exact ht
  · constructor <;> dsimp [gapParam] <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  · constructor <;> dsimp [gapParam] <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

/-! ### Part 2: 2D Basis Helpers and Single-Gap Parallelogram Interpolation -/

lemma basis_decomp_cramer {d2 d3 : Pt} (hΔ : det2 d2 d3 ≠ 0) (v : Pt) :
    v = (det2 v d3 / det2 d2 d3) • d2 + (det2 d2 v / det2 d2 d3) • d3 := by
  ext
  · apply mul_left_cancel₀ hΔ
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hΔ, ← mul_assoc, mul_div_cancel₀ _ hΔ]
    unfold det2
    ring
  · apply mul_left_cancel₀ hΔ
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hΔ, ← mul_assoc, mul_div_cancel₀ _ hΔ]
    unfold det2
    ring

lemma det2_basis (d2 d3 : Pt) (x₁ y₁ x₂ y₂ : ℝ) :
    det2 (x₁ • d2 + y₁ • d3) (x₂ • d2 + y₂ • d3) = (x₁ * y₂ - y₁ * x₂) * det2 d2 d3 := by
  simp [det2]
  ring

lemma basis_eq_iff {d2 d3 : Pt} (hΔ : det2 d2 d3 ≠ 0) {x₁ y₁ x₂ y₂ : ℝ} :
    x₁ • d2 + y₁ • d3 = x₂ • d2 + y₂ • d3 ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have h1 : det2 (x₁ • d2 + y₁ • d3) d3 = det2 (x₂ • d2 + y₂ • d3) d3 := by rw [h]
    have h2 : det2 d2 (x₁ • d2 + y₁ • d3) = det2 d2 (x₂ • d2 + y₂ • d3) := by rw [h]
    have hx : x₁ * det2 d2 d3 = x₂ * det2 d2 d3 := by
      simpa [det2_add_left, det2_smul_left, det2_self] using h1
    have hy : y₁ * det2 d2 d3 = y₂ * det2 d2 d3 := by
      simpa [det2_add_right, det2_smul_right, det2_self] using h2
    exact ⟨mul_right_cancel₀ hΔ hx, mul_right_cancel₀ hΔ hy⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Cyclic invariance of the parallelogram signed area `det2 (Q (k+1) - Q k) (Q (k+3) - Q k)`. -/
lemma parallelogram_det2_shift {Q : Fin 4 → Pt} (hpar : Q 0 + Q 2 = Q 1 + Q 3) (k : Fin 4) :
    det2 (Q (k + 1) - Q k) (Q (k + 3) - Q k) = det2 (Q 1 - Q 0) (Q 3 - Q 0) := by
  have hx2 : (Q 2).1 = (Q 1).1 + (Q 3).1 - (Q 0).1 := by
    have := congrArg Prod.fst hpar
    simp only [Prod.fst_add] at this
    linarith
  have hy2 : (Q 2).2 = (Q 1).2 + (Q 3).2 - (Q 0).2 := by
    have := congrArg Prod.snd hpar
    simp only [Prod.snd_add] at this
    linarith
  fin_cases k
  · rfl
  · change det2 (Q 2 - Q 1) (Q 0 - Q 1) = det2 (Q 1 - Q 0) (Q 3 - Q 0)
    simp only [det2, Prod.fst_sub, Prod.snd_sub, hx2, hy2]
    ring
  · change det2 (Q 3 - Q 2) (Q 1 - Q 2) = det2 (Q 1 - Q 0) (Q 3 - Q 0)
    simp only [det2, Prod.fst_sub, Prod.snd_sub, hx2, hy2]
    ring
  · change det2 (Q 0 - Q 3) (Q 2 - Q 3) = det2 (Q 1 - Q 0) (Q 3 - Q 0)
    simp only [det2, Prod.fst_sub, Prod.snd_sub, hx2, hy2]
    ring

/-- Cyclic invariance of the parallelogram midpoint equation `Q k + Q (k+2) = Q (k+1) + Q (k+3)`. -/
lemma parallelogram_eq_shift {Q : Fin 4 → Pt} (hpar : Q 0 + Q 2 = Q 1 + Q 3) (k : Fin 4) :
    Q k + Q (k + 2) = Q (k + 1) + Q (k + 3) := by
  fin_cases k
  · exact hpar
  · simpa [add_comm] using hpar.symm
  · simpa [add_comm] using hpar
  · simpa [add_comm] using hpar.symm

/-- Segment containment in a supporting line. -/
lemma segment_subset_suppLine {K : Set Pt} {θ : ℝ} {x y : Pt}
    (hx : x ∈ suppLine K θ) (hy : y ∈ suppLine K θ) :
    segment ℝ x y ⊆ suppLine K θ := by
  intro z hz
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  simp only [suppLine, Set.mem_ofPred_eq] at hx hy ⊢
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right, hx, hy]
  linear_combination hst * suppFun K (unitVec θ)

/-- Positive-basis decomposition of the four gap displacements from the Section 3.4 sign
conditions in the positively oriented basis `(T₂, T₃)`. -/
lemma basis_decomp_of_parallelogram_signs {D : Fin 4 → Pt} {T₂ T₃ : Pt}
    {σ h j k l c₂ c₃ : ℝ}
    (hT : 0 < det2 T₂ T₃) (hσ : σ ^ 2 = 1)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hpar : D 0 + D 2 = D 1 + D 3)
    (hD0 : σ • D 0 = (-h) • T₂ + j • T₃)
    (hD1 : σ • D 1 = k • T₂ + (-l) • T₃)
    (hD2 : D 2 = c₂ • T₂) (hD3 : D 3 = c₃ • T₃) :
    0 < det2 (D 2) (D 3) ∧
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
        D 0 = (-a) • D 2 + b • D 3 ∧
        D 1 = (1 - a) • D 2 + (b - 1) • D 3 := by
  have hTne : det2 T₂ T₃ ≠ 0 := ne_of_gt hT
  have hparσ : σ • D 0 + σ • D 2 = σ • D 1 + σ • D 3 := by
    rw [← smul_add, ← smul_add, hpar]
  rw [hD0, hD1, hD2, hD3, smul_smul, smul_smul] at hparσ
  have heq : (-h + σ * c₂) • T₂ + j • T₃ = k • T₂ + (-l + σ * c₃) • T₃ := by
    ext
    · have := congrArg Prod.fst hparσ
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
      linarith
    · have := congrArg Prod.snd hparσ
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢
      linarith
  obtain ⟨hc₂_eq, hc₃_eq⟩ := (basis_eq_iff hTne).mp heq
  have hσc₂ : σ * c₂ = h + k := by linarith
  have hσc₃ : σ * c₃ = j + l := by linarith
  have hhk : 0 < h + k := by linarith
  have hjl : 0 < j + l := by linarith
  have hc₂c₃ : c₂ * c₃ = (h + k) * (j + l) := by
    calc
      c₂ * c₃ = σ ^ 2 * (c₂ * c₃) := by rw [hσ, one_mul]
      _ = (σ * c₂) * (σ * c₃) := by ring
      _ = (h + k) * (j + l) := by rw [hσc₂, hσc₃]
  have hdet23 : 0 < det2 (D 2) (D 3) := by
    rw [hD2, hD3, det2_smul_left, det2_smul_right, ← mul_assoc, hc₂c₃]
    exact mul_pos (mul_pos hhk hjl) hT
  refine ⟨hdet23, h / (h + k), j / (j + l), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos hh hhk
  · rw [div_lt_one hhk]; linarith
  · exact div_pos hj hjl
  · rw [div_lt_one hjl]; linarith
  · have hD0' : D 0 = σ • (σ • D 0) := by rw [smul_smul, ← sq, hσ, one_smul]
    rw [hD0', hD0, hD2, hD3]
    have hhkne : h + k ≠ 0 := ne_of_gt hhk
    have hjlne : j + l ≠ 0 := ne_of_gt hjl
    have hc₂' : c₂ = σ * (h + k) := by
      calc c₂ = σ ^ 2 * c₂ := by rw [hσ, one_mul]
        _ = σ * (σ * c₂) := by ring
        _ = σ * (h + k) := by rw [hσc₂]
    have hc₃' : c₃ = σ * (j + l) := by
      calc c₃ = σ ^ 2 * c₃ := by rw [hσ, one_mul]
        _ = σ * (σ * c₃) := by ring
        _ = σ * (j + l) := by rw [hσc₃]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hc₂', hc₃']
      field_simp [hhkne, hjlne]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hc₂', hc₃']
      field_simp [hhkne, hjlne]
  · have hD1' : D 1 = σ • (σ • D 1) := by rw [smul_smul, ← sq, hσ, one_smul]
    rw [hD1', hD1, hD2, hD3]
    have hhkne : h + k ≠ 0 := ne_of_gt hhk
    have hjlne : j + l ≠ 0 := ne_of_gt hjl
    have hc₂' : c₂ = σ * (h + k) := by
      calc c₂ = σ ^ 2 * c₂ := by rw [hσ, one_mul]
        _ = σ * (σ * c₂) := by ring
        _ = σ * (h + k) := by rw [hσc₂]
    have hc₃' : c₃ = σ * (j + l) := by
      calc c₃ = σ ^ 2 * c₃ := by rw [hσ, one_mul]
        _ = σ * (σ * c₃) := by ring
        _ = σ * (j + l) := by rw [hσc₃]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hc₂', hc₃']
      field_simp [hhkne, hjlne]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hc₂', hc₃']
      field_simp [hhkne, hjlne]
      ring

/-- Endpoints and Section 3.4 tangency/parallelism data of a canonical gap (changed positions
`0, 1`, fixed lines `2, 3`, intersection `O`). Note that `(N 0 - O) - 2 • (N 3 - O)` is the
translation-invariant vector from the side-0 endpoint `2 • N 3 - O` to `N 0`, and likewise
`(M 1 - O) - 2 • (M 2 - O)` is the vector from the side-1 endpoint `2 • M 2 - O` to `M 1`. -/
structure GapEndpoints (K : Set Pt) where
  N : Fin 4 → Pt
  M : Fin 4 → Pt
  O : Pt
  a : ℝ
  b : ℝ
  ha0 : 0 < a
  ha1 : a < 1
  hb0 : 0 < b
  hb1 : b < 1
  hparN : N 0 + N 2 = N 1 + N 3
  hparM : M 0 + M 2 = M 1 + M 3
  hareaN : det2 (N 1 - N 0) (N 3 - N 0) = qVal K / 2
  hareaM : det2 (M 1 - M 0) (M 3 - M 0) = qVal K / 2
  hseg_K : ∀ i, segment ℝ (N i) (M i) ⊆ K
  hseg_frontier : ∀ i, segment ℝ (N i) (M i) ⊆ frontier K
  hdet23 : 0 < det2 (M 2 - N 2) (M 3 - N 3)
  hD0 : M 0 - N 0 = (-a) • (M 2 - N 2) + b • (M 3 - N 3)
  hD1 : M 1 - N 1 = (1 - a) • (M 2 - N 2) + (b - 1) • (M 3 - N 3)
  hO2 : det2 (N 2 - O) (M 2 - N 2) = 0
  hO3 : det2 (N 3 - O) (M 3 - N 3) = 0
  hstart : det2 ((N 0 - O) - 2 • (N 3 - O)) (M 0 - N 0) = 0
  hfinish : det2 ((M 1 - O) - 2 • (M 2 - O)) (M 1 - N 1) = 0

/-- Two-parameter parallelogram family `Z(s, t)` across a gap. -/
def GapEndpoints.family {K : Set Pt} (G : GapEndpoints K) (s t : ℝ) : Fin 4 → Pt :=
  fun i => match i with
  | ⟨0, _⟩ => G.N 0 + s • (G.M 0 - G.N 0)
  | ⟨1, _⟩ => G.N 1 + t • (G.M 1 - G.N 1)
  | ⟨2, _⟩ => G.N 2 + (G.a * s + (1 - G.a) * t) • (G.M 2 - G.N 2)
  | ⟨3, _⟩ => G.N 3 + (G.b * s + (1 - G.b) * t) • (G.M 3 - G.N 3)

lemma GapEndpoints.family_parallelogram {K : Set Pt} (G : GapEndpoints K) (s t : ℝ) :
    G.family s t 0 + G.family s t 2 = G.family s t 1 + G.family s t 3 := by
  dsimp [GapEndpoints.family]
  rw [G.hD0, G.hD1]
  have h1 : (G.N 0).1 + (G.N 2).1 = (G.N 1).1 + (G.N 3).1 := congrArg Prod.fst G.hparN
  have h2 : (G.N 0).2 + (G.N 2).2 = (G.N 1).2 + (G.N 3).2 := congrArg Prod.snd G.hparN
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith

lemma GapEndpoints.family_zero_zero {K : Set Pt} (G : GapEndpoints K) :
    G.family 0 0 = G.N := by
  funext i
  fin_cases i <;> simp [GapEndpoints.family]

lemma GapEndpoints.family_one_one {K : Set Pt} (G : GapEndpoints K) :
    G.family 1 1 = G.M := by
  funext i
  fin_cases i <;> simp [GapEndpoints.family]

/-- Core Section 3.4 area polynomial calculation: `a + b = 1` and exact identity (3.5) for all
`(s, t)` in `GapEndpoints.family`. -/
lemma GapEndpoints.area_poly_and_sum {K : Set Pt} (G : GapEndpoints K) :
    G.a + G.b = 1 ∧
      ∀ s t : ℝ,
        det2 (G.family s t 1 - G.family s t 0) (G.family s t 3 - G.family s t 0) -
          det2 (G.N 1 - G.N 0) (G.N 3 - G.N 0) =
          (G.a * G.b * (s - t) ^ 2 - 2 * G.a * t * (1 - s)) *
            det2 (G.M 2 - G.N 2) (G.M 3 - G.N 3) := by
  set d2 : Pt := G.M 2 - G.N 2
  set d3 : Pt := G.M 3 - G.N 3
  set Δ : ℝ := det2 d2 d3
  have hΔpos : 0 < Δ := G.hdet23
  have hΔ : Δ ≠ 0 := ne_of_gt hΔpos
  set x₀ : ℝ := det2 (G.N 0 - G.O) d3 / Δ
  set y₀ : ℝ := det2 d2 (G.N 0 - G.O) / Δ
  set u₀ : ℝ := det2 (G.N 1 - G.O) d3 / Δ
  set v₀ : ℝ := det2 d2 (G.N 1 - G.O) / Δ
  set ξ₀ : ℝ := det2 (G.N 2 - G.O) d3 / Δ
  set η₀ : ℝ := det2 d2 (G.N 3 - G.O) / Δ
  have hN0 : G.N 0 - G.O = x₀ • d2 + y₀ • d3 := basis_decomp_cramer hΔ (G.N 0 - G.O)
  have hN1 : G.N 1 - G.O = u₀ • d2 + v₀ • d3 := basis_decomp_cramer hΔ (G.N 1 - G.O)
  have hN2 : G.N 2 - G.O = ξ₀ • d2 := by
    have hc := basis_decomp_cramer hΔ (G.N 2 - G.O)
    have hz : det2 d2 (G.N 2 - G.O) = 0 := by rw [det2_antisymm, G.hO2, neg_zero]
    rw [hz, zero_div, zero_smul, add_zero] at hc
    exact hc
  have hN3 : G.N 3 - G.O = η₀ • d3 := by
    have hc := basis_decomp_cramer hΔ (G.N 3 - G.O)
    have hz : det2 (G.N 3 - G.O) d3 = 0 := G.hO3
    rw [hz, zero_div, zero_smul, zero_add] at hc
    exact hc
  have hparO : (G.N 0 - G.O) + (G.N 2 - G.O) = (G.N 1 - G.O) + (G.N 3 - G.O) := by
    ext
    · have := congrArg Prod.fst G.hparN
      simp only [Prod.fst_add, Prod.fst_sub] at this ⊢
      linarith
    · have := congrArg Prod.snd G.hparN
      simp only [Prod.snd_add, Prod.snd_sub] at this ⊢
      linarith
  have hξη : ξ₀ = u₀ - x₀ ∧ η₀ = y₀ - v₀ := by
    rw [hN0, hN1, hN2, hN3] at hparO
    have heq : (x₀ + ξ₀) • d2 + y₀ • d3 = u₀ • d2 + (v₀ + η₀) • d3 := by
      ext
      · have := congrArg Prod.fst hparO
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
        linarith
      · have := congrArg Prod.snd hparO
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢
        linarith
    obtain ⟨h1, h2⟩ := (basis_eq_iff hΔ).mp heq
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hξ, hη⟩ := hξη
  let A : ℝ → ℝ → ℝ := fun s t =>
    let x := x₀ - G.a * s
    let y := y₀ + G.b * s
    let u := u₀ + (1 - G.a) * t
    let v := v₀ - (1 - G.b) * t
    2 * x * v - x * y - u * v
  have hdet_fam : ∀ s t : ℝ,
      det2 (G.family s t 1 - G.family s t 0) (G.family s t 3 - G.family s t 0) = A s t * Δ := by
    intro s t
    have hZ0 : G.family s t 0 - G.O = (x₀ - G.a * s) • d2 + (y₀ + G.b * s) • d3 := by
      have htmp : G.family s t 0 - G.O = (G.N 0 - G.O) + s • (G.M 0 - G.N 0) := by
        dsimp [GapEndpoints.family]; abel
      rw [htmp, hN0, G.hD0]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hZ1 : G.family s t 1 - G.O =
        (u₀ + (1 - G.a) * t) • d2 + (v₀ - (1 - G.b) * t) • d3 := by
      have htmp : G.family s t 1 - G.O = (G.N 1 - G.O) + t • (G.M 1 - G.N 1) := by
        dsimp [GapEndpoints.family]; abel
      rw [htmp, hN1, G.hD1]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hZ3 : G.family s t 3 - G.O =
        (0 : ℝ) • d2 + ((y₀ + G.b * s) - (v₀ - (1 - G.b) * t)) • d3 := by
      have htmp : G.family s t 3 - G.O =
          (G.N 3 - G.O) + (G.b * s + (1 - G.b) * t) • d3 := by
        dsimp [GapEndpoints.family]; abel
      rw [htmp, hN3, hη]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have h10 : G.family s t 1 - G.family s t 0 =
        ((u₀ + (1 - G.a) * t) - (x₀ - G.a * s)) • d2 +
          ((v₀ - (1 - G.b) * t) - (y₀ + G.b * s)) • d3 := by
      have hsub : G.family s t 1 - G.family s t 0 =
          (G.family s t 1 - G.O) - (G.family s t 0 - G.O) := by abel
      rw [hsub, hZ1, hZ0]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have h30 : G.family s t 3 - G.family s t 0 =
        (-(x₀ - G.a * s)) • d2 + (-(v₀ - (1 - G.b) * t)) • d3 := by
      have hsub : G.family s t 3 - G.family s t 0 =
          (G.family s t 3 - G.O) - (G.family s t 0 - G.O) := by abel
      rw [hsub, hZ3, hZ0]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [h10, h30, det2_basis]
    dsimp [A, Δ]
    ring
  have hA00 : det2 (G.N 1 - G.N 0) (G.N 3 - G.N 0) = A 0 0 * Δ := by
    simpa [GapEndpoints.family_zero_zero] using hdet_fam 0 0
  have hA11 : det2 (G.M 1 - G.M 0) (G.M 3 - G.M 0) = A 1 1 * Δ := by
    simpa [GapEndpoints.family_one_one] using hdet_fam 1 1
  have hAeq : A 0 0 = A 1 1 := by
    have hmul : A 0 0 * Δ = A 1 1 * Δ := by rw [← hA00, ← hA11, G.hareaN, G.hareaM]
    exact mul_right_cancel₀ hΔ hmul
  have hstart_eq : G.a * (2 * v₀ - y₀) + G.b * x₀ = 0 := by
    have hv : (G.N 0 - G.O) - 2 • (G.N 3 - G.O) = x₀ • d2 + (2 * v₀ - y₀) • d3 := by
      rw [hN0, hN3, hη, two_smul]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have h0 := G.hstart
    rw [hv, G.hD0, det2_basis] at h0
    have hfac : x₀ * G.b - (2 * v₀ - y₀) * (-G.a) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hΔ
    linarith
  have hfinish_eq :
      (1 - G.b) * (2 * (x₀ - G.a) - (u₀ + (1 - G.a))) + (1 - G.a) * (v₀ - (1 - G.b)) = 0 := by
    have hM1 : G.M 1 - G.O = (u₀ + (1 - G.a)) • d2 + (v₀ - (1 - G.b)) • d3 := by
      have htmp : G.M 1 - G.O = (G.N 1 - G.O) + (G.M 1 - G.N 1) := by abel
      rw [htmp, hN1, G.hD1]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hM2 : G.M 2 - G.O = (u₀ - x₀ + 1) • d2 := by
      have htmp : G.M 2 - G.O = (G.N 2 - G.O) + d2 := by dsimp only [d2]; abel
      rw [htmp, hN2, hξ]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hv : (G.M 1 - G.O) - 2 • (G.M 2 - G.O) =
        (2 * (x₀ - G.a) - (u₀ + (1 - G.a))) • d2 + (v₀ - (1 - G.b)) • d3 := by
      rw [hM1, hM2, two_smul]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have h0 := G.hfinish
    rw [hv, G.hD1, det2_basis] at h0
    have hfac :
        (2 * (x₀ - G.a) - (u₀ + (1 - G.a))) * (G.b - 1) - (v₀ - (1 - G.b)) * (1 - G.a) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hΔ
    linarith
  have hAs0 : ∀ s : ℝ, A s 0 = A 0 0 + G.a * G.b * s ^ 2 := by
    intro s
    dsimp [A]
    linear_combination -s * hstart_eq
  have hA1t : ∀ t : ℝ, A 1 t = A 0 0 + (1 - G.a) * (1 - G.b) * (1 - t) ^ 2 := by
    intro t
    rw [hAeq]
    dsimp [A]
    linear_combination (1 - t) * hfinish_eq
  have hab : G.a + G.b = 1 := by
    have h1 := hAs0 1
    have h2 := hA1t 0
    linarith
  refine ⟨hab, ?_⟩
  intro s t
  rw [hdet_fam s t, hA00]
  have hmix : A s t - A s 0 - A 1 t + A 1 0 = -2 * G.a * (1 - G.b) * t * (1 - s) := by
    dsimp [A]
    ring
  have hA_diff : A s t - A 0 0 = G.a * G.b * (s - t) ^ 2 - 2 * G.a * t * (1 - s) := by
    have hs := hAs0 s
    have ht := hA1t t
    have h10 := hAs0 1
    have hprod : (1 - G.a) * (1 - G.b) = G.a * G.b := by linear_combination -hab
    rw [hprod] at ht
    linear_combination hmix + hs + ht - h10
  rw [← sub_mul, hA_diff]

/-- In any canonical gap, `a + b = 1`. -/
theorem GapEndpoints.a_add_b_eq_one {K : Set Pt} (G : GapEndpoints K) :
    G.a + G.b = 1 :=
  G.area_poly_and_sum.1

/-- Exact identity (3.5) for the two-parameter gap family. -/
theorem GapEndpoints.area_formula {K : Set Pt} (G : GapEndpoints K) (s t : ℝ) :
    det2 (G.family s t 1 - G.family s t 0) (G.family s t 3 - G.family s t 0) -
        det2 (G.N 1 - G.N 0) (G.N 3 - G.N 0) =
      (G.a * G.b * (s - t) ^ 2 - 2 * G.a * t * (1 - s)) *
        det2 (G.M 2 - G.N 2) (G.M 3 - G.N 3) :=
  G.area_poly_and_sum.2 s t

/-- The explicit constant-area gap interpolation curve `w ↦ Z w i` on `[0, 1]`. -/
noncomputable def GapEndpoints.interp {K : Set Pt} (G : GapEndpoints K) (w : ℝ) (i : Fin 4) : Pt :=
  G.N i + gapParam G.a G.b i w • (G.M i - G.N i)

lemma GapEndpoints.interp_eq_family {K : Set Pt} (G : GapEndpoints K) (w : ℝ) :
    G.interp w = G.family (gapS G.b w) (gapT G.b w) := by
  funext i
  fin_cases i <;> rfl

lemma GapEndpoints.interp_zero {K : Set Pt} (G : GapEndpoints K) :
    G.interp 0 = G.N := by
  funext i
  simp [GapEndpoints.interp, gapParam_zero]

lemma GapEndpoints.interp_one {K : Set Pt} (G : GapEndpoints K) :
    G.interp 1 = G.M := by
  funext i
  simp [GapEndpoints.interp, gapParam_one]

lemma GapEndpoints.interp_continuousOn {K : Set Pt} (G : GapEndpoints K) (i : Fin 4) :
    ContinuousOn (fun w => G.interp w i) (Set.Icc 0 1) := by
  unfold GapEndpoints.interp
  exact continuousOn_const.add ((continuousOn_gapParam G.hb0 i).smul continuousOn_const)

lemma GapEndpoints.interp_mem_segment {K : Set Pt} (G : GapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ segment ℝ (G.N i) (G.M i) := by
  have hp := gapParam_mem_Icc G.ha0 G.ha1 G.hb0 G.hb1 i hw
  refine ⟨1 - gapParam G.a G.b i w, gapParam G.a G.b i w, by linarith [hp.2], hp.1, by ring, ?_⟩
  unfold GapEndpoints.interp
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma GapEndpoints.interp_mem_frontier {K : Set Pt} (G : GapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ frontier K :=
  G.hseg_frontier i (G.interp_mem_segment hw i)

lemma GapEndpoints.interp_mem_K {K : Set Pt} (G : GapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ K :=
  G.hseg_K i (G.interp_mem_segment hw i)

lemma GapEndpoints.interp_parallelogram {K : Set Pt} (G : GapEndpoints K) (w : ℝ) :
    G.interp w 0 + G.interp w 2 = G.interp w 1 + G.interp w 3 := by
  rw [G.interp_eq_family]
  exact G.family_parallelogram (gapS G.b w) (gapT G.b w)

lemma GapEndpoints.interp_area {K : Set Pt} (G : GapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    det2 (G.interp w 1 - G.interp w 0) (G.interp w 3 - G.interp w 0) = qVal K / 2 := by
  rw [G.interp_eq_family]
  have hform := G.area_formula (gapS G.b w) (gapT G.b w)
  have hzero : G.a * G.b * (gapS G.b w - gapT G.b w) ^ 2 -
      2 * G.a * gapT G.b w * (1 - gapS G.b w) = 0 :=
    gapS_gapT_area_eq G.hb0 hw.1
  rw [hzero, zero_mul, sub_eq_zero, G.hareaN] at hform
  exact hform

/-- Main single-gap interpolation theorem: `a + b = 1` and existence of a continuous,
strictly monotone segment interpolation `Z : ℝ → Fin 4 → Pt` preserving parallelogram structure,
boundary/body membership, and constant area `qVal K / 2`. -/
theorem interpolate_gap {K : Set Pt} (G : GapEndpoints K) :
    G.a + G.b = 1 ∧
      ∃ Z : ℝ → Fin 4 → Pt,
        (∀ i, ContinuousOn (fun w => Z w i) (Set.Icc 0 1)) ∧
        Z 0 = G.N ∧
        Z 1 = G.M ∧
        (∃ t : Fin 4 → ℝ → ℝ, ∀ i,
          ContinuousOn (t i) (Set.Icc 0 1) ∧
          StrictMonoOn (t i) (Set.Icc 0 1) ∧
          t i 0 = 0 ∧
          t i 1 = 1 ∧
          ∀ w ∈ Set.Icc 0 1, Z w i = G.N i + t i w • (G.M i - G.N i)) ∧
        (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ segment ℝ (G.N i) (G.M i)) ∧
        (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ frontier K) ∧
        (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ K) ∧
        (∀ w ∈ Set.Icc 0 1, Z w 0 + Z w 2 = Z w 1 + Z w 3) ∧
        (∀ w ∈ Set.Icc 0 1, det2 (Z w 1 - Z w 0) (Z w 3 - Z w 0) = qVal K / 2) := by
  refine ⟨G.a_add_b_eq_one, G.interp, G.interp_continuousOn, G.interp_zero, G.interp_one, ?_,
    fun w hw i => G.interp_mem_segment hw i,
    fun w hw i => G.interp_mem_frontier hw i,
    fun w hw i => G.interp_mem_K hw i,
    fun w _ => G.interp_parallelogram w,
    fun w hw => G.interp_area hw⟩
  refine ⟨gapParam G.a G.b, fun i => ?_⟩
  exact ⟨continuousOn_gapParam G.hb0 i,
    strictMonoOn_gapParam G.ha0 G.ha1 G.hb0 G.hb1 i,
    gapParam_zero G.a G.b i,
    gapParam_one G.a G.b i,
    fun _ _ => rfl⟩

/-- Arbitrary-position, arbitrary-orientation gap data reduced to `GapEndpoints K` via cyclic
shift `shift : Fin 4` and optional reversal `rev : Bool`. -/
structure GeneralGapEndpoints (K : Set Pt) where
  N : Fin 4 → Pt
  M : Fin 4 → Pt
  shift : Fin 4
  rev : Bool
  canonical : GapEndpoints K
  hN : canonical.N = fun i => if rev then M (i + shift) else N (i + shift)
  hM : canonical.M = fun i => if rev then N (i + shift) else M (i + shift)

/-- Undoing cyclic relabeling and reversal for a general gap on `[0, 1]`. -/
noncomputable def GeneralGapEndpoints.interp {K : Set Pt} (G : GeneralGapEndpoints K)
    (w : ℝ) (i : Fin 4) : Pt :=
  if G.rev then G.canonical.interp (1 - w) (i - G.shift)
  else G.canonical.interp w (i - G.shift)

lemma GeneralGapEndpoints.interp_continuousOn {K : Set Pt} (G : GeneralGapEndpoints K)
    (i : Fin 4) : ContinuousOn (fun w => G.interp w i) (Set.Icc 0 1) := by
  unfold GeneralGapEndpoints.interp
  cases G.rev
  · simpa using G.canonical.interp_continuousOn (i - G.shift)
  · simp only [↓reduceIte]
    refine (G.canonical.interp_continuousOn (i - G.shift)).comp
      (continuousOn_const.sub continuousOn_id) ?_
    intro w hw
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

lemma GeneralGapEndpoints.interp_zero {K : Set Pt} (G : GeneralGapEndpoints K) :
    G.interp 0 = G.N := by
  funext i
  unfold GeneralGapEndpoints.interp
  cases hrev : G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte, GapEndpoints.interp_zero, G.hN, hrev,
      sub_add_cancel]
  · simp only [↓reduceIte, sub_zero, GapEndpoints.interp_one, G.hM, hrev, sub_add_cancel]

lemma GeneralGapEndpoints.interp_one {K : Set Pt} (G : GeneralGapEndpoints K) :
    G.interp 1 = G.M := by
  funext i
  unfold GeneralGapEndpoints.interp
  cases hrev : G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte, GapEndpoints.interp_one, G.hM, hrev,
      sub_add_cancel]
  · simp only [↓reduceIte, sub_self, GapEndpoints.interp_zero, G.hN, hrev, sub_add_cancel]

lemma GeneralGapEndpoints.interp_mem_segment {K : Set Pt} (G : GeneralGapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ segment ℝ (G.N i) (G.M i) := by
  unfold GeneralGapEndpoints.interp
  cases hrev : G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmem := G.canonical.interp_mem_segment hw (i - G.shift)
    simpa [G.hN, G.hM, hrev, sub_add_cancel] using hmem
  · simp only [↓reduceIte]
    have hw' : 1 - w ∈ Set.Icc 0 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hmem := G.canonical.interp_mem_segment hw' (i - G.shift)
    rw [G.hN, G.hM] at hmem
    simp only [hrev, ↓reduceIte, sub_add_cancel] at hmem
    rwa [segment_symm] at hmem

lemma GeneralGapEndpoints.interp_mem_frontier {K : Set Pt} (G : GeneralGapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ frontier K := by
  unfold GeneralGapEndpoints.interp
  cases G.rev
  · simpa using G.canonical.interp_mem_frontier hw (i - G.shift)
  · simp only [↓reduceIte]
    exact G.canonical.interp_mem_frontier ⟨by linarith [hw.2], by linarith [hw.1]⟩ (i - G.shift)

lemma GeneralGapEndpoints.interp_mem_K {K : Set Pt} (G : GeneralGapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) (i : Fin 4) :
    G.interp w i ∈ K := by
  unfold GeneralGapEndpoints.interp
  cases G.rev
  · simpa using G.canonical.interp_mem_K hw (i - G.shift)
  · simp only [↓reduceIte]
    exact G.canonical.interp_mem_K ⟨by linarith [hw.2], by linarith [hw.1]⟩ (i - G.shift)

lemma GeneralGapEndpoints.interp_parallelogram {K : Set Pt} (G : GeneralGapEndpoints K) (w : ℝ) :
    G.interp w 0 + G.interp w 2 = G.interp w 1 + G.interp w 3 := by
  unfold GeneralGapEndpoints.interp
  cases G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpar := parallelogram_eq_shift (G.canonical.interp_parallelogram w) (-G.shift)
    simpa [sub_eq_add_neg, add_comm] using hpar
  · simp only [↓reduceIte]
    have hpar := parallelogram_eq_shift (G.canonical.interp_parallelogram (1 - w)) (-G.shift)
    simpa [sub_eq_add_neg, add_comm] using hpar

lemma GeneralGapEndpoints.interp_area {K : Set Pt} (G : GeneralGapEndpoints K)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    det2 (G.interp w 1 - G.interp w 0) (G.interp w 3 - G.interp w 0) = qVal K / 2 := by
  unfold GeneralGapEndpoints.interp
  cases G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsh := parallelogram_det2_shift (G.canonical.interp_parallelogram w) (-G.shift)
    rw [G.canonical.interp_area hw] at hsh
    simpa [sub_eq_add_neg, add_comm] using hsh
  · simp only [↓reduceIte]
    have hw' : 1 - w ∈ Set.Icc 0 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hsh := parallelogram_det2_shift (G.canonical.interp_parallelogram (1 - w)) (-G.shift)
    rw [G.canonical.interp_area hw'] at hsh
    simpa [sub_eq_add_neg, add_comm] using hsh

/-- Single-gap interpolation in arbitrary cyclic position and orientation. -/
theorem interpolate_general_gap {K : Set Pt} (G : GeneralGapEndpoints K) :
    ∃ Z : ℝ → Fin 4 → Pt,
      (∀ i, ContinuousOn (fun w => Z w i) (Set.Icc 0 1)) ∧
      Z 0 = G.N ∧
      Z 1 = G.M ∧
      (∃ t : Fin 4 → ℝ → ℝ, ∀ i,
        ContinuousOn (t i) (Set.Icc 0 1) ∧
        StrictMonoOn (t i) (Set.Icc 0 1) ∧
        t i 0 = 0 ∧
        t i 1 = 1 ∧
        ∀ w ∈ Set.Icc 0 1, Z w i = G.N i + t i w • (G.M i - G.N i)) ∧
      (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ segment ℝ (G.N i) (G.M i)) ∧
      (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ frontier K) ∧
      (∀ w ∈ Set.Icc 0 1, ∀ i, Z w i ∈ K) ∧
      (∀ w ∈ Set.Icc 0 1, Z w 0 + Z w 2 = Z w 1 + Z w 3) ∧
      (∀ w ∈ Set.Icc 0 1, det2 (Z w 1 - Z w 0) (Z w 3 - Z w 0) = qVal K / 2) := by
  refine ⟨G.interp, G.interp_continuousOn, G.interp_zero, G.interp_one, ?_,
    fun w hw i => G.interp_mem_segment hw i,
    fun w hw i => G.interp_mem_frontier hw i,
    fun w hw i => G.interp_mem_K hw i,
    fun w _ => G.interp_parallelogram w,
    fun w hw => G.interp_area hw⟩
  cases hrev : G.rev
  · refine ⟨fun i w => gapParam G.canonical.a G.canonical.b (i - G.shift) w, fun i => ?_⟩
    refine ⟨continuousOn_gapParam G.canonical.hb0 (i - G.shift),
      strictMonoOn_gapParam G.canonical.ha0 G.canonical.ha1 G.canonical.hb0 G.canonical.hb1
        (i - G.shift),
      gapParam_zero _ _ _, gapParam_one _ _ _, fun w _ => ?_⟩
    unfold GeneralGapEndpoints.interp GapEndpoints.interp
    simp [hrev, G.hN, G.hM, sub_add_cancel]
  · refine ⟨fun i w => 1 - gapParam G.canonical.a G.canonical.b (i - G.shift) (1 - w),
      fun i => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, fun w _ => ?_⟩
    · refine continuousOn_const.sub ((continuousOn_gapParam G.canonical.hb0 (i - G.shift)).comp
        (continuousOn_const.sub continuousOn_id) ?_)
      intro w hw
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
    · intro w₁ hw₁ w₂ hw₂ hlt
      have hsm := strictMonoOn_gapParam G.canonical.ha0 G.canonical.ha1 G.canonical.hb0
        G.canonical.hb1 (i - G.shift)
      have hlt' : gapParam G.canonical.a G.canonical.b (i - G.shift) (1 - w₂) <
          gapParam G.canonical.a G.canonical.b (i - G.shift) (1 - w₁) :=
        hsm ⟨by linarith [hw₂.2], by linarith [hw₂.1]⟩
            ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩ (by linarith)
      linarith
    · simp [gapParam_one]
    · simp [gapParam_zero]
    · unfold GeneralGapEndpoints.interp GapEndpoints.interp
      simp only [hrev, ↓reduceIte, G.hN, G.hM, sub_add_cancel]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Linear-in-time reparametrization of a bridge `Z` on `[0, 1]` to a gap interval `[u, v]`. -/
noncomputable def reparamGap (u v : ℝ) (Z : ℝ → Fin 4 → Pt) (s : ℝ) : Fin 4 → Pt :=
  Z ((s - u) / (v - u))

lemma reparamGap_left {u v : ℝ} (_huv : u < v) (Z : ℝ → Fin 4 → Pt) :
    reparamGap u v Z u = Z 0 := by
  unfold reparamGap
  simp

lemma reparamGap_right {u v : ℝ} (huv : u < v) (Z : ℝ → Fin 4 → Pt) :
    reparamGap u v Z v = Z 1 := by
  unfold reparamGap
  have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  simp [div_self hne]

lemma reparamGap_continuousOn {u v : ℝ} (huv : u < v) {Z : ℝ → Fin 4 → Pt}
    (hZ : ∀ i, ContinuousOn (fun w => Z w i) (Set.Icc 0 1)) (i : Fin 4) :
    ContinuousOn (fun s => reparamGap u v Z s i) (Set.Icc u v) := by
  unfold reparamGap
  refine (hZ i).comp ((continuousOn_id.sub continuousOn_const).div_const (v - u)) ?_
  intro s hs
  have hpos : 0 < v - u := sub_pos.mpr huv
  exact ⟨div_nonneg (by linarith [hs.1]) (le_of_lt hpos),
    (div_le_one hpos).mpr (by linarith [hs.2])⟩

lemma reparamGap_arg_mem_Icc {u v s : ℝ} (huv : u < v) (hs : s ∈ Set.Icc u v) :
    (s - u) / (v - u) ∈ Set.Icc 0 1 := by
  have hpos : 0 < v - u := sub_pos.mpr huv
  exact ⟨div_nonneg (by linarith [hs.1]) (le_of_lt hpos),
    (div_le_one hpos).mpr (by linarith [hs.2])⟩

/-! ### Part 3: Compact Chain + Gaps Gluing and `MovingFrame K` Construction -/

/-- A complementary open interval `(u, v)` of a closed set `C ⊆ [0, 1]`. -/
def IsGap (C : Set ℝ) (u v : ℝ) : Prop :=
  u ∈ C ∧ v ∈ C ∧ u < v ∧ Disjoint (Set.Ioo u v) C

/-- Left endpoint of the complementary gap of `C` containing `t`. -/
noncomputable def gapLeft (C : Set ℝ) (t : ℝ) : ℝ :=
  sSup (C ∩ Set.Iic t)

/-- Right endpoint of the complementary gap of `C` containing `t`. -/
noncomputable def gapRight (C : Set ℝ) (t : ℝ) : ℝ :=
  sInf (C ∩ Set.Ici t)

lemma gapLeft_mem {C : Set ℝ} (hC : IsClosed C) (h0 : (0 : ℝ) ∈ C)
    {t : ℝ} (ht : 0 ≤ t) : gapLeft C t ∈ C ∧ gapLeft C t ≤ t := by
  have hcl : IsClosed (C ∩ Set.Iic t) := hC.inter isClosed_Iic
  have hne : (C ∩ Set.Iic t).Nonempty := ⟨0, h0, ht⟩
  have hbdd : BddAbove (C ∩ Set.Iic t) := ⟨t, fun _ hx => hx.2⟩
  exact hcl.csSup_mem hne hbdd

lemma gapRight_mem {C : Set ℝ} (hC : IsClosed C) (h1 : (1 : ℝ) ∈ C)
    {t : ℝ} (ht : t ≤ 1) : gapRight C t ∈ C ∧ t ≤ gapRight C t := by
  have hcl : IsClosed (C ∩ Set.Ici t) := hC.inter isClosed_Ici
  have hne : (C ∩ Set.Ici t).Nonempty := ⟨1, h1, ht⟩
  have hbdd : BddBelow (C ∩ Set.Ici t) := ⟨t, fun _ hx => hx.2⟩
  exact hcl.csInf_mem hne hbdd

lemma isGap_gapLeft_gapRight {C : Set ℝ} (hC : IsClosed C) (h0 : (0 : ℝ) ∈ C) (h1 : (1 : ℝ) ∈ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (htC : t ∉ C) :
    IsGap C (gapLeft C t) (gapRight C t) ∧ t ∈ Set.Ioo (gapLeft C t) (gapRight C t) := by
  obtain ⟨huC, hule⟩ := gapLeft_mem hC h0 ht.1
  obtain ⟨hvC, hvge⟩ := gapRight_mem hC h1 ht.2
  have hult : gapLeft C t < t := lt_of_le_of_ne hule (fun heq => htC (heq ▸ huC))
  have hvgt : t < gapRight C t := lt_of_le_of_ne hvge (fun heq => htC (heq.symm ▸ hvC))
  have hdisj : Disjoint (Set.Ioo (gapLeft C t) (gapRight C t)) C := by
    rw [Set.disjoint_left]
    intro x hx hxC
    rcases le_total x t with hxt | htx
    · have hle : x ≤ gapLeft C t :=
        le_csSup ⟨t, fun _ hy => hy.2⟩ ⟨hxC, hxt⟩
      linarith [hx.1]
    · have hge : gapRight C t ≤ x :=
        csInf_le ⟨t, fun _ hy => hy.2⟩ ⟨hxC, htx⟩
      linarith [hx.2]
  exact ⟨⟨huC, hvC, lt_trans hult hvgt, hdisj⟩, ⟨hult, hvgt⟩⟩

lemma gapLeft_eq_of_isGap {C : Set ℝ} {u v t : ℝ} (hgap : IsGap C u v) (ht : t ∈ Set.Ioo u v) :
    gapLeft C t = u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨u, hgap.1, le_of_lt ht.1⟩ ?_
    intro x hx
    by_contra hlt
    push Not at hlt
    have hxoo : x ∈ Set.Ioo u v := ⟨hlt, lt_of_le_of_lt hx.2 ht.2⟩
    exact Set.disjoint_left.mp hgap.2.2.2 hxoo hx.1
  · exact le_csSup ⟨t, fun _ hy => hy.2⟩ ⟨hgap.1, le_of_lt ht.1⟩

lemma gapRight_eq_of_isGap {C : Set ℝ} {u v t : ℝ} (hgap : IsGap C u v) (ht : t ∈ Set.Ioo u v) :
    gapRight C t = v := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨t, fun _ hy => hy.2⟩ ⟨hgap.2.1, le_of_lt ht.2⟩
  · refine le_csInf ⟨v, hgap.2.1, le_of_lt ht.2⟩ ?_
    intro x hx
    by_contra hlt
    push Not at hlt
    have hxoo : x ∈ Set.Ioo u v := ⟨lt_of_lt_of_le ht.1 hx.2, hlt⟩
    exact Set.disjoint_left.mp hgap.2.2.2 hxoo hx.1

/-- Combined path on `[0, 1]` equal to `X i t` on `C` and to the gap bridge `Z u v t i` on each
complementary gap `(u, v)`. -/
noncomputable def gluePath (C : Set ℝ) (X : Fin 4 → ℝ → Pt)
    (Z : ℝ → ℝ → ℝ → Fin 4 → Pt) (t : ℝ) (i : Fin 4) : Pt := by
  classical
  exact if t ∈ C then X i t else Z (gapLeft C t) (gapRight C t) t i

lemma gluePath_of_mem {C : Set ℝ} {X : Fin 4 → ℝ → Pt} {Z : ℝ → ℝ → ℝ → Fin 4 → Pt}
    {t : ℝ} (ht : t ∈ C) (i : Fin 4) :
    gluePath C X Z t i = X i t := by
  unfold gluePath
  simp [ht]

lemma gluePath_of_isGap {C : Set ℝ} {X : Fin 4 → ℝ → Pt} {Z : ℝ → ℝ → ℝ → Fin 4 → Pt}
    {u v t : ℝ} (hgap : IsGap C u v) (ht : t ∈ Set.Ioo u v) (i : Fin 4) :
    gluePath C X Z t i = Z u v t i := by
  have htC : t ∉ C := Set.disjoint_left.mp hgap.2.2.2 ht
  unfold gluePath
  simp only [htC, ↓reduceIte, gapLeft_eq_of_isGap hgap ht, gapRight_eq_of_isGap hgap ht]

/-- Extend a path family defined on the subtype `C` to all of `ℝ` (preserving continuity on `C`). -/
noncomputable def extendFromSubtype {C : Set ℝ} (X : Fin 4 → C → Pt) (i : Fin 4) (t : ℝ) : Pt := by
  classical
  exact if ht : t ∈ C then X i ⟨t, ht⟩ else (0, 0)

lemma extendFromSubtype_of_mem {C : Set ℝ} (X : Fin 4 → C → Pt) (i : Fin 4)
    {t : ℝ} (ht : t ∈ C) : extendFromSubtype X i t = X i ⟨t, ht⟩ := by
  unfold extendFromSubtype
  simp [ht]

lemma continuousOn_extendFromSubtype {C : Set ℝ} {X : Fin 4 → C → Pt}
    (hX : ∀ i, Continuous (X i)) (i : Fin 4) :
    ContinuousOn (extendFromSubtype X i) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : Set.domRestrict C (extendFromSubtype X i) = X i := by
    funext ⟨t, ht⟩
    exact extendFromSubtype_of_mem X i ht
  rw [heq]
  exact hX i

/-- Continuity of the glued path on `[0, 1]`, handling both interior gap points, endpoints of
isolated gaps, and accumulation points of distinct gaps via convexity of metric balls. -/
theorem continuousOn_gluePath {C : Set ℝ} (hC : IsClosed C)
    (h0 : (0 : ℝ) ∈ C) (h1 : (1 : ℝ) ∈ C)
    {X : Fin 4 → ℝ → Pt} (hX : ∀ i, ContinuousOn (X i) C)
    {Z : ℝ → ℝ → ℝ → Fin 4 → Pt}
    (hZ_cont : ∀ u v, IsGap C u v → ∀ i, ContinuousOn (fun s => Z u v s i) (Set.Icc u v))
    (hZ_left : ∀ u v, IsGap C u v → ∀ i, Z u v u i = X i u)
    (hZ_right : ∀ u v, IsGap C u v → ∀ i, Z u v v i = X i v)
    (hZ_seg : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v, ∀ i,
      Z u v s i ∈ segment ℝ (X i u) (X i v))
    (i : Fin 4) :
    ContinuousOn (fun t => gluePath C X Z t i) (Set.Icc 0 1) := by
  intro t ht
  by_cases htC : t ∈ C
  · -- Case 2: `t ∈ C`. Prove left- and right-continuity within `[0, 1]` using ε-δ.
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [gluePath_of_mem htC]
    have hXt : ContinuousWithinAt (X i) C t := hX i t htC
    rw [Metric.continuousWithinAt_iff] at hXt
    obtain ⟨η, hη, hXη⟩ := hXt ε hε
    -- Right side: find `δR > 0` working for `s ∈ [t, min 1 (t + δR))`.
    have hRight : ∃ δR > 0, ∀ s ∈ Set.Icc 0 1, t ≤ s → s < t + δR →
        dist (gluePath C X Z s i) (X i t) < ε := by
      rcases eq_or_lt_of_le ht.2 with rfl | htlt1
      · refine ⟨1, zero_lt_one, fun s hs hle _ => ?_⟩
        have hs1 : s = 1 := le_antisymm hs.2 hle
        rw [hs1, gluePath_of_mem htC, dist_self]
        exact hε
      · by_cases hacc : ∃ c ∈ C, t < c ∧ c < t + η
        · obtain ⟨cR, hcRC, htcR, hcRη⟩ := hacc
          refine ⟨cR - t, sub_pos.mpr htcR, fun s hs hts hscR => ?_⟩
          have hscR' : s < cR := by linarith
          by_cases hsC : s ∈ C
          · rw [gluePath_of_mem hsC]
            refine hXη hsC ?_
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
            linarith
          · obtain ⟨hgap, hsoo⟩ := isGap_gapLeft_gapRight hC h0 h1 hs hsC
            set u := gapLeft C s
            set v := gapRight C s
            have hu_ge : t ≤ u := le_csSup ⟨s, fun _ hy => hy.2⟩ ⟨htC, hts⟩
            have hv_le : v ≤ cR := csInf_le ⟨s, fun _ hy => hy.2⟩ ⟨hcRC, le_of_lt hscR'⟩
            have hdu : dist (X i u) (X i t) < ε := by
              refine hXη hgap.1 ?_
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
              linarith [hsoo.1]
            have hdv : dist (X i v) (X i t) < ε := by
              refine hXη hgap.2.1 ?_
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_trans hts (le_of_lt hsoo.2)))]
              linarith
            have hseg : gluePath C X Z s i ∈ segment ℝ (X i u) (X i v) := by
              rw [gluePath_of_isGap hgap hsoo]
              exact hZ_seg u v hgap s ⟨le_of_lt hsoo.1, le_of_lt hsoo.2⟩ i
            have hball : gluePath C X Z s i ∈ Metric.ball (X i t) ε :=
              (convex_ball (X i t) ε).segment_subset (Metric.mem_ball.mpr hdu)
                (Metric.mem_ball.mpr hdv) hseg
            exact Metric.mem_ball.mp hball
        · -- No element of `C` in `(t, t + η)`; hence `(t, v)` is an immediate gap!
          have h1ge : t + η ≤ 1 := by
            by_contra hlt
            push Not at hlt
            exact hacc ⟨1, h1, htlt1, hlt⟩
          set s₀ := t + η / 2 with hs₀_def
          have hs₀Icc : s₀ ∈ Set.Icc 0 1 := ⟨by linarith [ht.1, hs₀_def], by linarith [hs₀_def]⟩
          have hs₀C : s₀ ∉ C := fun hc =>
            hacc ⟨s₀, hc, by linarith [hs₀_def], by linarith [hs₀_def]⟩
          obtain ⟨hgap, hs₀oo⟩ := isGap_gapLeft_gapRight hC h0 h1 hs₀Icc hs₀C
          have hu_eq : gapLeft C s₀ = t := by
            refine le_antisymm ?_
              (le_csSup ⟨s₀, fun _ hy => hy.2⟩ ⟨htC, show t ≤ s₀ by linarith [hs₀_def]⟩)
            by_contra hgt
            push Not at hgt
            exact hacc ⟨gapLeft C s₀, hgap.1, hgt, by linarith [hs₀oo.1, hs₀_def]⟩
          set v := gapRight C s₀
          have hgap' : IsGap C t v := by simpa [hu_eq] using hgap
          have hZt : ContinuousWithinAt (fun s => Z t v s i) (Set.Icc t v) t :=
            hZ_cont t v hgap' i t ⟨le_refl t, le_of_lt hgap'.2.2.1⟩
          rw [Metric.continuousWithinAt_iff, hZ_left t v hgap' i] at hZt
          obtain ⟨δ₁, hδ₁, hZδ₁⟩ := hZt ε hε
          refine ⟨min δ₁ (v - t), lt_min hδ₁ (sub_pos.mpr hgap'.2.2.1), fun s _ hts hsδ => ?_⟩
          rcases eq_or_lt_of_le hts with rfl | htlt
          · rw [gluePath_of_mem htC, dist_self]
            exact hε
          · have hsv : s < v := by linarith [min_le_right δ₁ (v - t)]
            have hsoo : s ∈ Set.Ioo t v := ⟨htlt, hsv⟩
            rw [gluePath_of_isGap hgap' hsoo]
            refine hZδ₁ ⟨le_of_lt htlt, le_of_lt hsv⟩ ?_
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
            linarith [min_le_left δ₁ (v - t)]
    -- Left side: symmetric argument for `s ∈ (max 0 (t - δL), t]`.
    have hLeft : ∃ δL > 0, ∀ s ∈ Set.Icc 0 1, t - δL < s → s ≤ t →
        dist (gluePath C X Z s i) (X i t) < ε := by
      rcases eq_or_lt_of_le ht.1 with h0t | h0ltt
      · refine ⟨1, zero_lt_one, fun s hs _ hle => ?_⟩
        have hs0 : s = 0 := le_antisymm (by linarith) hs.1
        rw [hs0, ← h0t, gluePath_of_mem h0, dist_self]
        exact hε
      · by_cases hacc : ∃ c ∈ C, t - η < c ∧ c < t
        · obtain ⟨cL, hcLC, hcLη, hcLt⟩ := hacc
          refine ⟨t - cL, sub_pos.mpr hcLt, fun s hs hscL hst => ?_⟩
          have hcLs : cL < s := by linarith
          by_cases hsC : s ∈ C
          · rw [gluePath_of_mem hsC]
            refine hXη hsC ?_
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
            linarith
          · obtain ⟨hgap, hsoo⟩ := isGap_gapLeft_gapRight hC h0 h1 hs hsC
            set u := gapLeft C s
            set v := gapRight C s
            have hu_ge : cL ≤ u := le_csSup ⟨s, fun _ hy => hy.2⟩ ⟨hcLC, le_of_lt hcLs⟩
            have hv_le : v ≤ t := csInf_le ⟨s, fun _ hy => hy.2⟩ ⟨htC, hst⟩
            have hdu : dist (X i u) (X i t) < ε := by
              refine hXη hgap.1 ?_
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_trans (le_of_lt hsoo.1) hst))]
              linarith
            have hdv : dist (X i v) (X i t) < ε := by
              refine hXη hgap.2.1 ?_
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv_le)]
              linarith [hsoo.2]
            have hseg : gluePath C X Z s i ∈ segment ℝ (X i u) (X i v) := by
              rw [gluePath_of_isGap hgap hsoo]
              exact hZ_seg u v hgap s ⟨le_of_lt hsoo.1, le_of_lt hsoo.2⟩ i
            have hball : gluePath C X Z s i ∈ Metric.ball (X i t) ε :=
              (convex_ball (X i t) ε).segment_subset (Metric.mem_ball.mpr hdu)
                (Metric.mem_ball.mpr hdv) hseg
            exact Metric.mem_ball.mp hball
        · -- No element of `C` in `(t - η, t)`; hence `(u, t)` is an immediate gap!
          have h0le : 0 ≤ t - η := by
            by_contra hlt
            push Not at hlt
            exact hacc ⟨0, h0, hlt, h0ltt⟩
          set s₀ := t - η / 2 with hs₀_def
          have hs₀Icc : s₀ ∈ Set.Icc 0 1 := ⟨by linarith [hs₀_def], by linarith [ht.2, hs₀_def]⟩
          have hs₀C : s₀ ∉ C := fun hc =>
            hacc ⟨s₀, hc, by linarith [hs₀_def], by linarith [hs₀_def]⟩
          obtain ⟨hgap, hs₀oo⟩ := isGap_gapLeft_gapRight hC h0 h1 hs₀Icc hs₀C
          have hv_eq : gapRight C s₀ = t := by
            refine le_antisymm
              (csInf_le ⟨s₀, fun _ hy => hy.2⟩ ⟨htC, show s₀ ≤ t by linarith [hs₀_def]⟩) ?_
            by_contra hlt
            push Not at hlt
            exact hacc ⟨gapRight C s₀, hgap.2.1, by linarith [hs₀oo.2, hs₀_def], hlt⟩
          set u := gapLeft C s₀
          have hgap' : IsGap C u t := by simpa [hv_eq] using hgap
          have hZt : ContinuousWithinAt (fun s => Z u t s i) (Set.Icc u t) t :=
            hZ_cont u t hgap' i t ⟨le_of_lt hgap'.2.2.1, le_refl t⟩
          rw [Metric.continuousWithinAt_iff, hZ_right u t hgap' i] at hZt
          obtain ⟨δ₁, hδ₁, hZδ₁⟩ := hZt ε hε
          refine ⟨min δ₁ (t - u), lt_min hδ₁ (sub_pos.mpr hgap'.2.2.1), fun s _ hsδ hst => ?_⟩
          rcases eq_or_lt_of_le hst with rfl | hsltt
          · rw [gluePath_of_mem htC, dist_self]
            exact hε
          · have hus : u < s := by linarith [min_le_right δ₁ (t - u)]
            have hsoo : s ∈ Set.Ioo u t := ⟨hus, hsltt⟩
            rw [gluePath_of_isGap hgap' hsoo]
            refine hZδ₁ ⟨le_of_lt hus, le_of_lt hsltt⟩ ?_
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
            linarith [min_le_left δ₁ (t - u)]
    obtain ⟨δR, hδR, hR⟩ := hRight
    obtain ⟨δL, hδL, hL⟩ := hLeft
    refine ⟨min δL δR, lt_min hδL hδR, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist
    rcases le_total s t with hst | hts
    · refine hL s hs ?_ hst
      rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hdist
      linarith [min_le_left δL δR]
    · refine hR s hs hts ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
      linarith [min_le_right δL δR]
  · -- Case 1: `t ∉ C`. Locally agrees with `Z u v · i` on the open interval `(u, v)`.
    obtain ⟨hgap, htoo⟩ := isGap_gapLeft_gapRight hC h0 h1 ht htC
    set u := gapLeft C t
    set v := gapRight C t
    have hZat : ContinuousAt (fun s => Z u v s i) t :=
      (hZ_cont u v hgap i).continuousAt (Icc_mem_nhds htoo.1 htoo.2)
    have heq : (fun s => gluePath C X Z s i) =ᶠ[nhds t] (fun s => Z u v s i) := by
      filter_upwards [Ioo_mem_nhds htoo.1 htoo.2] with s hs
      exact gluePath_of_isGap hgap hs i
    exact (hZat.congr heq.symm).continuousWithinAt

/-- Input bundle for gluing a compact chain `C ⊆ [0, 1]` and gap bridges `Z` into a continuous
parallelogram family on `[0, 1]`. -/
structure ChainGapData (K : Set Pt) where
  C : Set ℝ
  hC_compact : IsCompact C
  hC_sub : C ⊆ Set.Icc 0 1
  h0 : (0 : ℝ) ∈ C
  h1 : (1 : ℝ) ∈ C
  X : Fin 4 → ℝ → Pt
  hX_cont : ∀ i, ContinuousOn (X i) C
  hX_match : ∀ i : Fin 4, X i 1 = X (i + 1) 0
  hX_K : ∀ t ∈ C, ∀ i, X i t ∈ K
  hX_frontier : ∀ t ∈ C, ∀ i, X i t ∈ frontier K
  hX_par : ∀ t ∈ C, X 0 t + X 2 t = X 1 t + X 3 t
  hX_area : ∀ t ∈ C, det2 (X 1 t - X 0 t) (X 3 t - X 0 t) = qVal K / 2
  Z : ℝ → ℝ → ℝ → Fin 4 → Pt
  hZ_cont : ∀ u v, IsGap C u v → ∀ i, ContinuousOn (fun s => Z u v s i) (Set.Icc u v)
  hZ_left : ∀ u v, IsGap C u v → ∀ i, Z u v u i = X i u
  hZ_right : ∀ u v, IsGap C u v → ∀ i, Z u v v i = X i v
  hZ_seg : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v, ∀ i, Z u v s i ∈ segment ℝ (X i u) (X i v)
  hZ_K : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v, ∀ i, Z u v s i ∈ K
  hZ_frontier : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v, ∀ i, Z u v s i ∈ frontier K
  hZ_par : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v, Z u v s 0 + Z u v s 2 = Z u v s 1 + Z u v s 3
  hZ_area : ∀ u v, IsGap C u v → ∀ s ∈ Set.Icc u v,
    det2 (Z u v s 1 - Z u v s 0) (Z u v s 3 - Z u v s 0) = qVal K / 2

/-- The combined path `Xfull : ℝ → Fin 4 → Pt` of a `ChainGapData K`. -/
noncomputable def ChainGapData.Xfull {K : Set Pt} (D : ChainGapData K) : ℝ → Fin 4 → Pt :=
  gluePath D.C D.X D.Z

lemma ChainGapData.Xfull_continuousOn {K : Set Pt} (D : ChainGapData K) (i : Fin 4) :
    ContinuousOn (fun t => D.Xfull t i) (Set.Icc 0 1) :=
  continuousOn_gluePath D.hC_compact.isClosed D.h0 D.h1
    D.hX_cont D.hZ_cont D.hZ_left D.hZ_right D.hZ_seg i

lemma ChainGapData.Xfull_match {K : Set Pt} (D : ChainGapData K) (i : Fin 4) :
    D.Xfull 1 i = D.Xfull 0 (i + 1) := by
  simp only [ChainGapData.Xfull, gluePath_of_mem D.h1, gluePath_of_mem D.h0]
  exact D.hX_match i

lemma ChainGapData.Xfull_mem_K {K : Set Pt} (D : ChainGapData K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i : Fin 4) : D.Xfull t i ∈ K := by
  by_cases htC : t ∈ D.C
  · rw [ChainGapData.Xfull, gluePath_of_mem htC]; exact D.hX_K t htC i
  · obtain ⟨hgap, htoo⟩ := isGap_gapLeft_gapRight D.hC_compact.isClosed D.h0 D.h1 ht htC
    rw [ChainGapData.Xfull, gluePath_of_isGap hgap htoo]
    exact D.hZ_K _ _ hgap t ⟨le_of_lt htoo.1, le_of_lt htoo.2⟩ i

lemma ChainGapData.Xfull_mem_frontier {K : Set Pt} (D : ChainGapData K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i : Fin 4) : D.Xfull t i ∈ frontier K := by
  by_cases htC : t ∈ D.C
  · rw [ChainGapData.Xfull, gluePath_of_mem htC]; exact D.hX_frontier t htC i
  · obtain ⟨hgap, htoo⟩ := isGap_gapLeft_gapRight D.hC_compact.isClosed D.h0 D.h1 ht htC
    rw [ChainGapData.Xfull, gluePath_of_isGap hgap htoo]
    exact D.hZ_frontier _ _ hgap t ⟨le_of_lt htoo.1, le_of_lt htoo.2⟩ i

lemma ChainGapData.Xfull_par {K : Set Pt} (D : ChainGapData K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    D.Xfull t 0 + D.Xfull t 2 = D.Xfull t 1 + D.Xfull t 3 := by
  by_cases htC : t ∈ D.C
  · simp only [ChainGapData.Xfull, gluePath_of_mem htC]; exact D.hX_par t htC
  · obtain ⟨hgap, htoo⟩ := isGap_gapLeft_gapRight D.hC_compact.isClosed D.h0 D.h1 ht htC
    simp only [ChainGapData.Xfull, gluePath_of_isGap hgap htoo]
    exact D.hZ_par _ _ hgap t ⟨le_of_lt htoo.1, le_of_lt htoo.2⟩

lemma ChainGapData.Xfull_area {K : Set Pt} (D : ChainGapData K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    det2 (D.Xfull t 1 - D.Xfull t 0) (D.Xfull t 3 - D.Xfull t 0) = qVal K / 2 := by
  by_cases htC : t ∈ D.C
  · simp only [ChainGapData.Xfull, gluePath_of_mem htC]; exact D.hX_area t htC
  · obtain ⟨hgap, htoo⟩ := isGap_gapLeft_gapRight D.hC_compact.isClosed D.h0 D.h1 ht htC
    simp only [ChainGapData.Xfull, gluePath_of_isGap hgap htoo]
    exact D.hZ_area _ _ hgap t ⟨le_of_lt htoo.1, le_of_lt htoo.2⟩

/-! ### 4-Periodic Gluing of `p`, `c`, `P` and Supporting-Angle `ccw` Theorem -/

/-- Canonical residue of an integer modulo 4 in `Fin 4`. -/
def intMod4 (k : ℤ) : Fin 4 :=
  ⟨(k % 4).toNat, by omega⟩

lemma intMod4_add_one (k : ℤ) : intMod4 (k + 1) = intMod4 k + 1 := by
  ext
  simp only [intMod4, Fin.val_add, Fin.val_one']
  omega

lemma intMod4_add_four (k : ℤ) : intMod4 (k + 4) = intMod4 k := by
  ext
  simp only [intMod4]
  omega

lemma intMod4_add_nat (k : ℤ) (n : ℕ) : intMod4 (k + (n : ℤ)) = intMod4 k + Fin.ofNat 4 n := by
  ext
  simp only [intMod4, Fin.val_add, Fin.val_ofNat]
  omega

lemma intMod4_fin (i : Fin 4) : intMod4 (i : ℕ) = i := by
  fin_cases i <;> rfl

/-- 4-periodic boundary map `p` glued from `Xfull : ℝ → Fin 4 → Pt` on `[0, 1]`. -/
noncomputable def gluePeriodic (Xfull : ℝ → Fin 4 → Pt) (x : ℝ) : Pt :=
  Xfull (Int.fract x) (intMod4 ⌊x⌋)

lemma gluePeriodic_periodic (Xfull : ℝ → Fin 4 → Pt) (x : ℝ) :
    gluePeriodic Xfull (x + 4) = gluePeriodic Xfull x := by
  unfold gluePeriodic
  have hf : ⌊x + (4 : ℤ)⌋ = ⌊x⌋ + 4 := Int.floor_add_intCast x 4
  have hfr : Int.fract (x + (4 : ℤ)) = Int.fract x := Int.fract_add_intCast x 4
  norm_cast at hf hfr
  rw [hf, hfr, intMod4_add_four]

lemma gluePeriodic_add_nat (Xfull : ℝ → Fin 4 → Pt) (x : ℝ) (n : ℕ) :
    gluePeriodic Xfull (x + (n : ℕ)) = Xfull (Int.fract x) (intMod4 ⌊x⌋ + Fin.ofNat 4 n) := by
  unfold gluePeriodic
  have hf : ⌊x + (n : ℤ)⌋ = ⌊x⌋ + (n : ℤ) := Int.floor_add_intCast x n
  have hfr : Int.fract (x + (n : ℤ)) = Int.fract x := Int.fract_add_intCast x n
  norm_cast at hf hfr
  rw [hf, hfr, intMod4_add_nat]

lemma gluePeriodic_eq_Xfull {Xfull : ℝ → Fin 4 → Pt}
    (hmatch : ∀ i : Fin 4, Xfull 1 i = Xfull 0 (i + 1))
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (i : Fin 4) :
    gluePeriodic Xfull (s + (i : ℕ)) = Xfull s i := by
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · have h1 : (1 : ℝ) + (i : ℕ) = ((i : ℕ) + 1 : ℕ) := by push_cast; ring
    rw [h1]
    unfold gluePeriodic
    have hf : ⌊(((i : ℕ) + 1 : ℕ) : ℝ)⌋ = ((i : ℕ) + 1 : ℤ) := by
      exact_mod_cast Int.floor_natCast ((i : ℕ) + 1)
    have hfr : Int.fract (((i : ℕ) + 1 : ℕ) : ℝ) = 0 := Int.fract_natCast ((i : ℕ) + 1)
    rw [hf, hfr, intMod4_add_one, intMod4_fin, ← hmatch]
  · rw [gluePeriodic_add_nat]
    have hf : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hs.1, hslt⟩
    have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs.1, hslt⟩
    rw [hf, hfr]
    have h0 : intMod4 0 = 0 := rfl
    rw [h0, zero_add]
    have hi : Fin.ofNat 4 (i : ℕ) = i := by fin_cases i <;> rfl
    rw [hi]

lemma continuous_gluePeriodic {Xfull : ℝ → Fin 4 → Pt}
    (hcont : ∀ i, ContinuousOn (fun s => Xfull s i) (Set.Icc 0 1))
    (hmatch : ∀ i : Fin 4, Xfull 1 i = Xfull 0 (i + 1)) :
    Continuous (gluePeriodic Xfull) := by
  rw [continuous_iff_continuousAt]
  intro x
  set k : ℤ := ⌊x⌋
  have hkx : (k : ℝ) ≤ x := Int.floor_le x
  have hxk1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  rcases eq_or_lt_of_le hkx with hxeq | hklt
  · -- Integer point `x = k`: prove left- and right-continuity separately.
    have hRight : ContinuousWithinAt (gluePeriodic Xfull) (Set.Ici x) x := by
      have hcomp : ContinuousWithinAt (fun y : ℝ => Xfull (y - (k : ℝ)) (intMod4 k))
          (Set.Icc (k : ℝ) ((k : ℝ) + 1)) x := by
        refine (hcont (intMod4 k)).continuousWithinAt ⟨by linarith, by linarith⟩ |>.comp
          (continuous_id.sub continuous_const).continuousWithinAt ?_
        intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hIco : ContinuousWithinAt (fun y : ℝ => Xfull (y - (k : ℝ)) (intMod4 k))
          (Set.Ici x) x := by
        refine hcomp.mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxk1), self_mem_nhdsWithin] with y hy1 hy2
        have h1 : y < (k : ℝ) + 1 := Set.mem_Iio.mp hy1
        have h2 : x ≤ y := Set.mem_Ici.mp hy2
        exact ⟨by linarith, by linarith⟩
      refine hIco.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxk1), self_mem_nhdsWithin] with y hy1 hy2
        have h1 : y < (k : ℝ) + 1 := Set.mem_Iio.mp hy1
        have h2 : x ≤ y := Set.mem_Ici.mp hy2
        have hfy : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        unfold gluePeriodic
        rw [Int.fract, hfy]
      · unfold gluePeriodic
        rw [Int.fract, show ⌊x⌋ = k from rfl]
    have hLeft : ContinuousWithinAt (gluePeriodic Xfull) (Set.Iic x) x := by
      have hcomp : ContinuousWithinAt (fun y : ℝ => Xfull (y - ((k - 1 : ℤ) : ℝ)) (intMod4 (k - 1)))
          (Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)) x := by
        refine (hcont (intMod4 (k - 1))).continuousWithinAt ⟨by push_cast; linarith, by push_cast; linarith⟩
          |>.comp (continuous_id.sub continuous_const).continuousWithinAt ?_
        intro y hy
        have h1 : ((k - 1 : ℤ) : ℝ) ≤ y := hy.1
        have h2 : y ≤ (k : ℝ) := hy.2
        push_cast at h1
        exact ⟨by dsimp; push_cast; linarith, by dsimp; push_cast; linarith⟩
      have hIic : ContinuousWithinAt (fun y : ℝ => Xfull (y - ((k - 1 : ℤ) : ℝ)) (intMod4 (k - 1)))
          (Set.Iic x) x := by
        refine hcomp.mono_of_mem_nhdsWithin ?_
        have hlt : ((k - 1 : ℤ) : ℝ) < x := by push_cast; linarith
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with y hy1 hy2
        have h1 : ((k - 1 : ℤ) : ℝ) < y := Set.mem_Ioi.mp hy1
        have h2 : y ≤ x := Set.mem_Iic.mp hy2
        exact ⟨by linarith, by linarith⟩
      have hvalx : gluePeriodic Xfull x = Xfull (x - ((k - 1 : ℤ) : ℝ)) (intMod4 (k - 1)) := by
        unfold gluePeriodic
        have hfx : ⌊x⌋ = k := rfl
        have hfrx : Int.fract x = 0 := by rw [Int.fract, hfx, hxeq, sub_self]
        have hxsub : x - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; linarith
        rw [hfx, hfrx, hxsub, hmatch, ← intMod4_add_one]
        simp
      refine hIic.congr_of_eventuallyEq ?_ hvalx
      have hlt : ((k - 1 : ℤ) : ℝ) < x := by push_cast; linarith
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with y hy1 hy2
      have h1 : ((k - 1 : ℤ) : ℝ) < y := Set.mem_Ioi.mp hy1
      have h2 : y ≤ x := Set.mem_Iic.mp hy2
      rcases eq_or_lt_of_le h2 with rfl | hyltx
      · exact hvalx
      · have hfy : ⌊y⌋ = k - 1 :=
          Int.floor_eq_iff.mpr ⟨le_of_lt h1, by push_cast; linarith⟩
        unfold gluePeriodic
        rw [Int.fract, hfy]
    have hunion : ContinuousWithinAt (gluePeriodic Xfull) (Set.Iic x ∪ Set.Ici x) x :=
      hLeft.union hRight
    rw [ContinuousWithinAt, Set.Iic_union_Ici, nhdsWithin_univ] at hunion
    exact hunion
  · -- Non-integer point `k < x < k + 1`: locally agrees with `Xfull (· - k) (intMod4 k)`.
    have hcomp : ContinuousAt (fun y : ℝ => Xfull (y - (k : ℝ)) (intMod4 k)) x := by
      have hsub : ContinuousOn (fun y : ℝ => Xfull (y - (k : ℝ)) (intMod4 k))
          (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        refine (hcont (intMod4 k)).comp (continuousOn_id.sub continuousOn_const) ?_
        intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hsub.continuousAt (Icc_mem_nhds hklt hxk1)
    refine hcomp.congr ?_
    filter_upwards [Ioo_mem_nhds hklt hxk1] with y hy
    have hfy : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt hy.1, hy.2⟩
    unfold gluePeriodic
    rw [Int.fract, hfy]

/-- Parallelogram center `c(s) = (1/2) • (p(s) + p(s + 2))`. -/
noncomputable def glueCenter (p : ℝ → Pt) (s : ℝ) : Pt :=
  (1 / 2 : ℝ) • (p s + p (s + 2))

/-- Parallelogram frame matrix `P(s)` with columns `p(s) - c(s)` and `p(s + 1) - c(s)`. -/
noncomputable def glueMatrix (p : ℝ → Pt) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p s - glueCenter p s).1, (p (s + 1) - glueCenter p s).1;
     (p s - glueCenter p s).2, (p (s + 1) - glueCenter p s).2]

/-- Glue four monotone supporting-angle paths `β : ℝ → Fin 4 → ℝ` on `[0, 1]` into a monotone
function `α : ℝ → ℝ` satisfying `α (x + 4) = α x + 2 * π`. -/
noncomputable def glueAngles (β : ℝ → Fin 4 → ℝ) (x : ℝ) : ℝ :=
  β (Int.fract x) (intMod4 ⌊x⌋) + ((⌊x⌋ / 4 : ℤ) : ℝ) * (2 * Real.pi)

lemma glueAngles_periodic (β : ℝ → Fin 4 → ℝ) (x : ℝ) :
    glueAngles β (x + 4) = glueAngles β x + 2 * Real.pi := by
  unfold glueAngles
  have hf : ⌊x + (4 : ℤ)⌋ = ⌊x⌋ + 4 := Int.floor_add_intCast x 4
  have hfr : Int.fract (x + (4 : ℤ)) = Int.fract x := Int.fract_add_intCast x 4
  norm_cast at hf hfr
  have hdiv : (⌊x⌋ + 4) / 4 = ⌊x⌋ / 4 + 1 := by omega
  rw [hf, hfr, intMod4_add_four, hdiv]
  push_cast
  ring

lemma glueAngles_monotone {β : ℝ → Fin 4 → ℝ}
    (hmono : ∀ i : Fin 4, MonotoneOn (fun r => β r i) (Set.Icc 0 1))
    (h01 : β 1 0 ≤ β 0 1) (h12 : β 1 1 ≤ β 0 2)
    (h23 : β 1 2 ≤ β 0 3) (h30 : β 1 3 ≤ β 0 0 + 2 * Real.pi) :
    Monotone (glueAngles β) := by
  have hstep : ∀ k : ℤ,
      β 1 (intMod4 k) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) ≤
        β 0 (intMod4 (k + 1)) + (((k + 1) / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    intro k
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hm0 : intMod4 k = 0 := by ext; simp [intMod4, h]
      have hm1 : intMod4 (k + 1) = 1 := by ext; simp [intMod4]; omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      rw [hm0, hm1, hd]; linarith
    · have hm0 : intMod4 k = 1 := by ext; simp [intMod4, h]
      have hm1 : intMod4 (k + 1) = 2 := by ext; simp [intMod4]; omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      rw [hm0, hm1, hd]; linarith
    · have hm0 : intMod4 k = 2 := by ext; simp [intMod4, h]
      have hm1 : intMod4 (k + 1) = 3 := by ext; simp [intMod4]; omega
      have hd : (k + 1) / 4 = k / 4 := by omega
      rw [hm0, hm1, hd]; linarith
    · have hm0 : intMod4 k = 3 := by ext; simp [intMod4, h]
      have hm1 : intMod4 (k + 1) = 0 := by ext; simp [intMod4]; omega
      have hd : (k + 1) / 4 = k / 4 + 1 := by omega
      rw [hm0, hm1, hd]; push_cast; linarith
  have hbase : ∀ k : ℤ,
      β 0 (intMod4 k) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) ≤
        β 0 (intMod4 (k + 1)) + (((k + 1) / 4 : ℤ) : ℝ) * (2 * Real.pi) := fun k => by
    have h01k : β 0 (intMod4 k) ≤ β 1 (intMod4 k) :=
      hmono (intMod4 k) ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    linarith [hstep k]
  have hbase_le : ∀ a b : ℤ, a ≤ b →
      β 0 (intMod4 a) + ((a / 4 : ℤ) : ℝ) * (2 * Real.pi) ≤
        β 0 (intMod4 b) + ((b / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    intro a b hab
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have hb : b = a + (n : ℤ) := by omega
    subst hb
    clear hab hn
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
      rw [h1]
      exact le_trans ih (hbase (a + (m : ℤ)))
  intro x y hxy
  unfold glueAngles
  have hfx_le : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  rcases eq_or_lt_of_le hfx_le with hfeq | hflt
  · rw [hfeq]
    have hfr_le : Int.fract x ≤ Int.fract y := by
      rw [Int.fract, Int.fract, hfeq]; linarith
    have h1 := hmono (intMod4 ⌊y⌋)
      ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
      ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩ hfr_le
    linarith
  · have h1 : β (Int.fract x) (intMod4 ⌊x⌋) ≤ β 1 (intMod4 ⌊x⌋) :=
      hmono (intMod4 ⌊x⌋) ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
        ⟨zero_le_one, le_refl 1⟩ (le_of_lt (Int.fract_lt_one x))
    have h2 := hstep ⌊x⌋
    have h3 := hbase_le (⌊x⌋ + 1) ⌊y⌋ (by omega)
    have h4 : β 0 (intMod4 ⌊y⌋) ≤ β (Int.fract y) (intMod4 ⌊y⌋) :=
      hmono (intMod4 ⌊y⌋) ⟨le_refl 0, zero_le_one⟩
        ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩ (Int.fract_nonneg y)
    linarith

/-! #### Counterclockwise Orientation from Supporting Angles -/

lemma cauchy_binet_det2 (u v w z : Pt) :
    det2 u v * det2 w z = dot2 u w * dot2 v z - dot2 v w * dot2 u z := by
  unfold det2 dot2
  ring

lemma unitVec_linear_relation (a₀ a₁ a₂ : ℝ) :
    Real.sin (a₂ - a₁) • unitVec a₀ + Real.sin (a₀ - a₂) • unitVec a₁ +
      Real.sin (a₁ - a₀) • unitVec a₂ = 0 := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, unitVec, Real.sin_sub, Prod.fst_zero]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, unitVec, Real.sin_sub, Prod.snd_zero]
    ring

lemma det2_triangle_cycle (x₀ x₁ x₂ : Pt) :
    det2 (x₁ - x₀) (x₂ - x₀) = det2 (x₂ - x₁) (x₀ - x₁) := by
  unfold det2
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

lemma det2_triangle_cycle₂ (x₀ x₁ x₂ : Pt) :
    det2 (x₁ - x₀) (x₂ - x₀) = det2 (x₀ - x₂) (x₁ - x₂) := by
  unfold det2
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

lemma unitVec_add_two_pi (a : ℝ) : unitVec (a + 2 * Real.pi) = unitVec a := by
  ext <;> simp [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma tanVec_add_two_pi (a : ℝ) : tanVec (a + 2 * Real.pi) = tanVec a := by
  ext <;> simp [tanVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma det2_unitVec_tanVec (a : ℝ) : det2 (unitVec a) (tanVec a) = 1 := by
  unfold det2 unitVec tanVec
  have h := Real.cos_sq_add_sin_sq a
  nlinarith

lemma dot2_unitVec_tanVec (a : ℝ) : dot2 (unitVec a) (tanVec a) = 0 := by
  unfold dot2 unitVec tanVec
  ring

lemma ccw_triple_acute {a₀ a₁ a₂ : ℝ} {x₀ x₁ x₂ : Pt}
    (h10 : 0 < a₁ - a₀) (h1π : a₁ - a₀ < Real.pi)
    (h21 : 0 < a₂ - a₁) (h2π : a₂ - a₁ < Real.pi)
    (h30 : 0 < a₀ + 2 * Real.pi - a₂) (h3π : a₀ + 2 * Real.pi - a₂ < Real.pi)
    (h01 : dot2 (unitVec a₀) x₁ ≤ dot2 (unitVec a₀) x₀)
    (h02 : dot2 (unitVec a₀) x₂ ≤ dot2 (unitVec a₀) x₀)
    (h10s : dot2 (unitVec a₁) x₀ ≤ dot2 (unitVec a₁) x₁)
    (h12s : dot2 (unitVec a₁) x₂ ≤ dot2 (unitVec a₁) x₁)
    (h20s : dot2 (unitVec a₂) x₀ ≤ dot2 (unitVec a₂) x₂)
    (h21s : dot2 (unitVec a₂) x₁ ≤ dot2 (unitVec a₂) x₂) :
    0 ≤ det2 (x₁ - x₀) (x₂ - x₀) := by
  set n₀ := unitVec a₀
  set n₁ := unitVec a₁
  set n₂ := unitVec a₂
  set s₁ := Real.sin (a₁ - a₀)
  set s₂ := Real.sin (a₂ - a₁)
  set s₃ := Real.sin (a₀ + 2 * Real.pi - a₂)
  have hs₁ : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi h10 h1π
  have hs₂ : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi h21 h2π
  have hs₃ : 0 < s₃ := Real.sin_pos_of_pos_of_lt_pi h30 h3π
  have hs₃_eq : s₃ = Real.sin (a₀ - a₂) := by
    have harg : a₀ + 2 * Real.pi - a₂ = (a₀ - a₂) + 2 * Real.pi := by ring
    rw [show s₃ = Real.sin (a₀ + 2 * Real.pi - a₂) from rfl, harg, Real.sin_add_two_pi]
  have hrel : s₂ • n₀ + s₃ • n₁ + s₁ • n₂ = 0 := by
    rw [hs₃_eq]
    exact unitVec_linear_relation a₀ a₁ a₂
  have hdot_zero : ∀ x : Pt, s₂ * dot2 n₀ x + s₃ * dot2 n₁ x + s₁ * dot2 n₂ x = 0 := by
    intro x
    have h0 : dot2 (s₂ • n₀ + s₃ • n₁ + s₁ • n₂) x = 0 := by
      rw [hrel]; unfold dot2; simp
    simpa [dot2_add_left, dot2_smul_left] using h0
  set H : ℝ := s₂ * dot2 n₀ x₀ + s₃ * dot2 n₁ x₁ + s₁ * dot2 n₂ x₂
  set a' : ℝ := s₂ * (dot2 n₀ x₀ - dot2 n₀ x₁)
  set b' : ℝ := s₂ * (dot2 n₀ x₀ - dot2 n₀ x₂)
  set c' : ℝ := s₃ * (dot2 n₁ x₁ - dot2 n₁ x₀)
  set d' : ℝ := s₃ * (dot2 n₁ x₁ - dot2 n₁ x₂)
  set e' : ℝ := s₁ * (dot2 n₂ x₂ - dot2 n₂ x₀)
  set f' : ℝ := s₁ * (dot2 n₂ x₂ - dot2 n₂ x₁)
  have ha' : 0 ≤ a' := mul_nonneg (le_of_lt hs₂) (sub_nonneg.mpr h01)
  have hb' : 0 ≤ b' := mul_nonneg (le_of_lt hs₂) (sub_nonneg.mpr h02)
  have hc' : 0 ≤ c' := mul_nonneg (le_of_lt hs₃) (sub_nonneg.mpr h10s)
  have hd' : 0 ≤ d' := mul_nonneg (le_of_lt hs₃) (sub_nonneg.mpr h12s)
  have he' : 0 ≤ e' := mul_nonneg (le_of_lt hs₁) (sub_nonneg.mpr h20s)
  have hf' : 0 ≤ f' := mul_nonneg (le_of_lt hs₁) (sub_nonneg.mpr h21s)
  have haf : a' + f' = H := by linarith [hdot_zero x₁]
  have hbd : b' + d' = H := by linarith [hdot_zero x₂]
  have hce : c' + e' = H := by linarith [hdot_zero x₀]
  have hquad : 0 ≤ a' * d' + b' * c' - a' * c' := by
    have hHnonneg : 0 ≤ H := by linarith
    rcases eq_or_lt_of_le hHnonneg with hH0 | hHpos
    · have ha0 : a' = 0 := by linarith
      have hc0 : c' = 0 := by linarith
      rw [ha0, hc0]; norm_num
    · have hmiracle : H * (a' * d' + b' * c' - a' * c') = a' * d' * e' + b' * c' * f' := by
        linear_combination -(a' * d') * hce - (b' * c') * haf + (a' * c') * hbd
      have hrhs : 0 ≤ a' * d' * e' + b' * c' * f' := by positivity
      nlinarith
  have hcb := cauchy_binet_det2 n₀ n₁ (x₁ - x₀) (x₂ - x₀)
  rw [det2_unitVec] at hcb
  have hprod : s₂ * s₃ * (s₁ * det2 (x₁ - x₀) (x₂ - x₀)) = a' * d' + b' * c' - a' * c' := by
    rw [hcb]
    simp only [a', b', c', d', dot2_sub_right]
    ring
  have hspos : 0 < s₂ * s₃ * s₁ := mul_pos (mul_pos hs₂ hs₃) hs₁
  nlinarith

lemma ccw_triple_pi {a₀ a₁ a₂ : ℝ} {x₀ x₁ x₂ : Pt}
    (h1π : a₁ - a₀ = Real.pi)
    (h21 : 0 < a₂ - a₁) (h30 : 0 < a₀ + 2 * Real.pi - a₂)
    (h02 : dot2 (unitVec a₀) x₂ ≤ dot2 (unitVec a₀) x₀)
    (h12s : dot2 (unitVec a₁) x₂ ≤ dot2 (unitVec a₁) x₁)
    (h20s : dot2 (unitVec a₂) x₀ ≤ dot2 (unitVec a₂) x₂)
    (h21s : dot2 (unitVec a₂) x₁ ≤ dot2 (unitVec a₂) x₂) :
    0 ≤ det2 (x₁ - x₀) (x₂ - x₀) := by
  set θ₂ := a₂ - a₁
  have hθ₂lt : θ₂ < Real.pi := by linarith
  have hsin : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h21 hθ₂lt
  have ha₁ : a₁ = a₀ + Real.pi := by linarith
  have ha₂ : a₂ = a₀ + Real.pi + θ₂ := by linarith
  have hn₁ : unitVec a₁ = -unitVec a₀ := by
    ext <;> simp [ha₁, unitVec, Real.cos_add_pi, Real.sin_add_pi]
  have hn₂ : unitVec a₂ = (-Real.cos θ₂) • unitVec a₀ + (-Real.sin θ₂) • tanVec a₀ := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, unitVec, tanVec, ha₂]
      rw [show a₀ + Real.pi + θ₂ = (a₀ + θ₂) + Real.pi by ring, Real.cos_add_pi, Real.cos_add]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, unitVec, tanVec, ha₂]
      rw [show a₀ + Real.pi + θ₂ = (a₀ + θ₂) + Real.pi by ring, Real.sin_add_pi, Real.sin_add]
      ring
  set u := x₀ - x₂
  set v := x₁ - x₂
  have hp : 0 ≤ dot2 (unitVec a₀) u := by rw [dot2_sub_right]; linarith
  have hq : 0 ≤ -dot2 (unitVec a₀) v := by
    have h1 : dot2 (-unitVec a₀) v ≥ 0 := by
      rw [← hn₁, dot2_sub_right]; linarith
    have h2 : dot2 (-unitVec a₀) v = -dot2 (unitVec a₀) v := by unfold dot2; simp; ring
    linarith
  have hu2 : dot2 (unitVec a₂) u ≤ 0 := by rw [dot2_sub_right]; linarith
  have hv2 : dot2 (unitVec a₂) v ≤ 0 := by rw [dot2_sub_right]; linarith
  rw [hn₂, dot2_add_left, dot2_smul_left, dot2_smul_left] at hu2 hv2
  have hcb := cauchy_binet_det2 (unitVec a₀) (tanVec a₀) u v
  rw [det2_unitVec_tanVec, one_mul] at hcb
  rw [det2_triangle_cycle₂]
  have hmul : 0 ≤ Real.sin θ₂ * det2 u v := by
    rw [hcb]
    nlinarith
  nlinarith

lemma ccw_triple_obtuse {a₀ a₁ a₂ : ℝ} {x₀ x₁ x₂ : Pt}
    (h1π : Real.pi < a₁ - a₀)
    (h21 : 0 < a₂ - a₁) (h30 : 0 < a₀ + 2 * Real.pi - a₂)
    (h02 : dot2 (unitVec a₀) x₂ ≤ dot2 (unitVec a₀) x₀)
    (h12s : dot2 (unitVec a₁) x₂ ≤ dot2 (unitVec a₁) x₁)
    (h20s : dot2 (unitVec a₂) x₀ ≤ dot2 (unitVec a₂) x₂)
    (h21s : dot2 (unitVec a₂) x₁ ≤ dot2 (unitVec a₂) x₂) :
    0 ≤ det2 (x₁ - x₀) (x₂ - x₀) := by
  set n₀ := unitVec a₀
  set n₁ := unitVec a₁
  set n₂ := unitVec a₂
  set s₂ := Real.sin (a₂ - a₁)
  set s₃ := Real.sin (a₀ + 2 * Real.pi - a₂)
  set s₁ := Real.sin (2 * Real.pi - (a₁ - a₀))
  have hs₁ : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₂ : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi h21 (by linarith)
  have hs₃ : 0 < s₃ := Real.sin_pos_of_pos_of_lt_pi h30 (by linarith)
  have hs₁_eq : s₁ = -Real.sin (a₁ - a₀) := by
    have harg : 2 * Real.pi - (a₁ - a₀) = -(a₁ - a₀) + 2 * Real.pi := by ring
    rw [show s₁ = Real.sin (2 * Real.pi - (a₁ - a₀)) from rfl, harg, Real.sin_add_two_pi,
      Real.sin_neg]
  have hs₃_eq : s₃ = Real.sin (a₀ - a₂) := by
    have harg : a₀ + 2 * Real.pi - a₂ = (a₀ - a₂) + 2 * Real.pi := by ring
    rw [show s₃ = Real.sin (a₀ + 2 * Real.pi - a₂) from rfl, harg, Real.sin_add_two_pi]
  have hrel : s₁ • n₂ = s₂ • n₀ + s₃ • n₁ := by
    have h0 := unitVec_linear_relation a₀ a₁ a₂
    rw [← hs₃_eq] at h0
    ext
    · have := congrArg Prod.fst h0
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this ⊢
      rw [hs₁_eq]; linarith
    · have := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this ⊢
      rw [hs₁_eq]; linarith
  set u := x₀ - x₂
  set v := x₁ - x₂
  have h0u : 0 ≤ dot2 n₀ u := by rw [dot2_sub_right]; linarith
  have h1v : 0 ≤ dot2 n₁ v := by rw [dot2_sub_right]; linarith
  have h2u : dot2 n₂ u ≤ 0 := by rw [dot2_sub_right]; linarith
  have h2v : dot2 n₂ v ≤ 0 := by rw [dot2_sub_right]; linarith
  have hbu : s₂ * dot2 n₀ u ≤ s₃ * (-dot2 n₁ u) := by
    have hdot : s₁ * dot2 n₂ u = s₂ * dot2 n₀ u + s₃ * dot2 n₁ u := by
      have := congrArg (fun z => dot2 z u) hrel
      simpa [dot2_add_left, dot2_smul_left] using this
    nlinarith
  have hbv : s₃ * dot2 n₁ v ≤ s₂ * (-dot2 n₀ v) := by
    have hdot : s₁ * dot2 n₂ v = s₂ * dot2 n₀ v + s₃ * dot2 n₁ v := by
      have := congrArg (fun z => dot2 z v) hrel
      simpa [dot2_add_left, dot2_smul_left] using this
    nlinarith
  have hmul_ineq : (s₂ * dot2 n₀ u) * (s₃ * dot2 n₁ v) ≤
      (s₃ * (-dot2 n₁ u)) * (s₂ * (-dot2 n₀ v)) :=
    mul_le_mul hbu hbv (mul_nonneg (le_of_lt hs₃) h1v)
      (le_trans (mul_nonneg (le_of_lt hs₂) h0u) hbu)
  have hdet10 : det2 n₁ n₀ = s₁ := by
    rw [det2_unitVec, hs₁_eq, show a₀ - a₁ = -(a₁ - a₀) by ring, Real.sin_neg]
  have hcb := cauchy_binet_det2 n₁ n₀ u v
  rw [hdet10] at hcb
  rw [det2_triangle_cycle₂]
  change 0 ≤ det2 u v
  have hspos : 0 < s₁ * s₂ * s₃ := mul_pos (mul_pos hs₁ hs₂) hs₃
  have h1 : 0 ≤ s₂ * s₃ * (s₁ * det2 u v) := by
    rw [hcb]
    linarith
  have h2 : 0 ≤ (s₁ * s₂ * s₃) * det2 u v := by linarith
  nlinarith

lemma ccw_triple_strict {a₀ a₁ a₂ : ℝ} {x₀ x₁ x₂ : Pt}
    (h10 : a₀ < a₁) (h21 : a₁ < a₂) (h30 : a₂ < a₀ + 2 * Real.pi)
    (h01 : dot2 (unitVec a₀) x₁ ≤ dot2 (unitVec a₀) x₀)
    (h02 : dot2 (unitVec a₀) x₂ ≤ dot2 (unitVec a₀) x₀)
    (h10s : dot2 (unitVec a₁) x₀ ≤ dot2 (unitVec a₁) x₁)
    (h12s : dot2 (unitVec a₁) x₂ ≤ dot2 (unitVec a₁) x₁)
    (h20s : dot2 (unitVec a₂) x₀ ≤ dot2 (unitVec a₂) x₂)
    (h21s : dot2 (unitVec a₂) x₁ ≤ dot2 (unitVec a₂) x₂) :
    0 ≤ det2 (x₁ - x₀) (x₂ - x₀) := by
  rcases lt_trichotomy (a₁ - a₀) Real.pi with h1lt | h1eq | h1gt
  · rcases lt_trichotomy (a₂ - a₁) Real.pi with h2lt | h2eq | h2gt
    · rcases lt_trichotomy (a₀ + 2 * Real.pi - a₂) Real.pi with h3lt | h3eq | h3gt
      · exact ccw_triple_acute (by linarith) h1lt (by linarith) h2lt (by linarith) h3lt
          h01 h02 h10s h12s h20s h21s
      · rw [det2_triangle_cycle₂]
        exact ccw_triple_pi (a₀ := a₂) (a₁ := a₀ + 2 * Real.pi) (a₂ := a₁ + 2 * Real.pi)
          (by linarith) (by linarith) (by linarith)
          h21s (by simpa [unitVec_add_two_pi] using h01)
          (by simpa [unitVec_add_two_pi] using h12s) (by simpa [unitVec_add_two_pi] using h10s)
      · rw [det2_triangle_cycle₂]
        exact ccw_triple_obtuse (a₀ := a₂) (a₁ := a₀ + 2 * Real.pi) (a₂ := a₁ + 2 * Real.pi)
          (by linarith) (by linarith) (by linarith)
          h21s (by simpa [unitVec_add_two_pi] using h01)
          (by simpa [unitVec_add_two_pi] using h12s) (by simpa [unitVec_add_two_pi] using h10s)
    · rw [det2_triangle_cycle]
      exact ccw_triple_pi (a₀ := a₁) (a₁ := a₂) (a₂ := a₀ + 2 * Real.pi)
        h2eq (by linarith) (by linarith)
        h10s h20s
        (by simpa [unitVec_add_two_pi] using h01) (by simpa [unitVec_add_two_pi] using h02)
    · rw [det2_triangle_cycle]
      exact ccw_triple_obtuse (a₀ := a₁) (a₁ := a₂) (a₂ := a₀ + 2 * Real.pi)
        h2gt (by linarith) (by linarith)
        h10s h20s
        (by simpa [unitVec_add_two_pi] using h01) (by simpa [unitVec_add_two_pi] using h02)
  · exact ccw_triple_pi h1eq (by linarith) (by linarith) h02 h12s h20s h21s
  · exact ccw_triple_obtuse h1gt (by linarith) (by linarith) h02 h12s h20s h21s

/-- Any 4-periodic boundary curve with nondecreasing supporting angles increasing by `2π` per
period and positive tangential ordering at equal angles is counterclockwise (`ccw`). -/
theorem ccw_of_support_angles {p : ℝ → Pt} {α : ℝ → ℝ}
    (hper : ∀ s, p (s + 4) = p s)
    (hα_mono : Monotone α)
    (hα_per : ∀ s, α (s + 4) = α s + 2 * Real.pi)
    (hsupp : ∀ s t, dot2 (unitVec (α t)) (p s) ≤ dot2 (unitVec (α t)) (p t))
    (htan : ∀ s t, s ≤ t → α s = α t → 0 ≤ dot2 (tanVec (α s)) (p t - p s)) :
    ∀ s₀ s₁ s₂, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s₀ + 4 →
      0 ≤ det2 (p s₁ - p s₀) (p s₂ - p s₀) := by
  have hvec_along_tan : ∀ a : ℝ, ∀ v : Pt, dot2 (unitVec a) v = 0 →
      v = dot2 (tanVec a) v • tanVec a := by
    intro a v hv
    have hcb := basis_decomp_cramer (d2 := unitVec a) (d3 := tanVec a)
      (by rw [det2_unitVec_tanVec]; exact one_ne_zero) v
    have h1 : det2 v (tanVec a) = dot2 (unitVec a) v := by
      rw [← rot90_unitVec, det2_antisymm, det2_rot90_left]; ring
    have h2 : det2 (unitVec a) v = dot2 (tanVec a) v := by
      rw [← rot90_unitVec, dot2_rot90_left]
    rw [det2_unitVec_tanVec, div_one, div_one, h1, h2, hv, zero_smul, zero_add] at hcb
    exact hcb
  intro s₀ s₁ s₂ h01 h12 h24
  have ha01 : α s₀ ≤ α s₁ := hα_mono h01
  have ha12 : α s₁ ≤ α s₂ := hα_mono h12
  have ha24 : α s₂ ≤ α s₀ + 2 * Real.pi := by
    rw [← hα_per s₀]; exact hα_mono h24
  rcases eq_or_lt_of_le ha01 with heq01 | hlt01
  · have hdot0 : dot2 (unitVec (α s₀)) (p s₁ - p s₀) = 0 := by
      rw [dot2_sub_right]
      have hle1 := hsupp s₁ s₀
      have hle2 := hsupp s₀ s₁
      rw [← heq01] at hle2
      linarith
    have hv := hvec_along_tan (α s₀) (p s₁ - p s₀) hdot0
    have hc : 0 ≤ dot2 (tanVec (α s₀)) (p s₁ - p s₀) := htan s₀ s₁ h01 heq01
    have hrot : det2 (tanVec (α s₀)) (p s₂ - p s₀) =
        dot2 (unitVec (α s₀)) (p s₀) - dot2 (unitVec (α s₀)) (p s₂) := by
      rw [← rot90_unitVec, det2_rot90_left, dot2_sub_right]
      ring
    rw [hv, det2_smul_left, hrot]
    have hle := hsupp s₂ s₀
    nlinarith
  · rcases eq_or_lt_of_le ha12 with heq12 | hlt12
    · have hdot1 : dot2 (unitVec (α s₁)) (p s₂ - p s₁) = 0 := by
        rw [dot2_sub_right]
        have hle1 := hsupp s₂ s₁
        have hle2 := hsupp s₁ s₂
        rw [← heq12] at hle2
        linarith
      have hv := hvec_along_tan (α s₁) (p s₂ - p s₁) hdot1
      have hc : 0 ≤ dot2 (tanVec (α s₁)) (p s₂ - p s₁) := htan s₁ s₂ h12 heq12
      have hrot : det2 (tanVec (α s₁)) (p s₀ - p s₁) =
          dot2 (unitVec (α s₁)) (p s₁) - dot2 (unitVec (α s₁)) (p s₀) := by
        rw [← rot90_unitVec, det2_rot90_left, dot2_sub_right]
        ring
      rw [det2_triangle_cycle, hv, det2_smul_left, hrot]
      have hle := hsupp s₀ s₁
      nlinarith
    · rcases eq_or_lt_of_le ha24 with heq24 | hlt24
      · have heq24' : α s₂ = α (s₀ + 4) := by rw [hα_per, heq24]
        have hdot2 : dot2 (unitVec (α s₂)) (p s₀ - p s₂) = 0 := by
          rw [← hper s₀, dot2_sub_right]
          have hle1 := hsupp (s₀ + 4) s₂
          have hle2 := hsupp s₂ (s₀ + 4)
          rw [← heq24'] at hle2
          linarith
        have hv := hvec_along_tan (α s₂) (p s₀ - p s₂) hdot2
        have hc : 0 ≤ dot2 (tanVec (α s₂)) (p s₀ - p s₂) := by
          rw [← hper s₀]; exact htan s₂ (s₀ + 4) h24 heq24'
        have hrot : det2 (tanVec (α s₂)) (p s₁ - p s₂) =
            dot2 (unitVec (α s₂)) (p s₂) - dot2 (unitVec (α s₂)) (p s₁) := by
          rw [← rot90_unitVec, det2_rot90_left, dot2_sub_right]
          ring
        rw [det2_triangle_cycle₂, hv, det2_smul_left, hrot]
        have hle := hsupp s₁ s₂
        nlinarith
      · exact ccw_triple_strict hlt01 hlt12 hlt24
          (hsupp s₁ s₀) (hsupp s₂ s₀)
          (hsupp s₀ s₁) (hsupp s₂ s₁)
          (hsupp s₀ s₂) (hsupp s₁ s₂)

/-- Support-line membership on a compact body implies the global support inequality. -/
lemma supp_ineq_of_suppLine {K : Set Pt} (hK : IsCompact K) {p : ℝ → Pt} {α : ℝ → ℝ}
    (hpK : ∀ s, p s ∈ K) (hsuppL : ∀ s, p s ∈ suppLine K (α s)) :
    ∀ s t, dot2 (unitVec (α t)) (p s) ≤ dot2 (unitVec (α t)) (p t) := by
  intro s t
  have hcont : Continuous (fun x : Pt => dot2 (unitVec (α t)) x) := by
    unfold dot2
    exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hbdd : BddAbove ((fun x : Pt => dot2 (unitVec (α t)) x) '' K) :=
    (hK.image hcont).bddAbove
  have hle : dot2 (unitVec (α t)) (p s) ≤ suppFun K (unitVec (α t)) :=
    le_csSup hbdd ⟨p s, hpK s, rfl⟩
  have heq : dot2 (unitVec (α t)) (p t) = suppFun K (unitVec (α t)) := hsuppL t
  linarith

/-- Build a `MovingFrame K` directly from an already-glued continuous parallelogram path
`Xfull : ℝ → Fin 4 → Pt` on `[0, 1]` together with supporting angles `α` on `ℝ`. -/
noncomputable def build_moving_frame_of_path {K : Set Pt}
    (Xfull : ℝ → Fin 4 → Pt)
    (hcont : ∀ i, ContinuousOn (fun s => Xfull s i) (Set.Icc 0 1))
    (hmatch : ∀ i : Fin 4, Xfull 1 i = Xfull 0 (i + 1))
    (hK : ∀ s ∈ Set.Icc 0 1, ∀ i, Xfull s i ∈ K)
    (hfr : ∀ s ∈ Set.Icc 0 1, ∀ i, Xfull s i ∈ frontier K)
    (hpar : ∀ s ∈ Set.Icc 0 1, Xfull s 0 + Xfull s 2 = Xfull s 1 + Xfull s 3)
    (harea : ∀ s ∈ Set.Icc 0 1, det2 (Xfull s 1 - Xfull s 0) (Xfull s 3 - Xfull s 0) = qVal K / 2)
    (α : ℝ → ℝ)
    (hα_mono : Monotone α)
    (hα_per : ∀ s, α (s + 4) = α s + 2 * Real.pi)
    (hsupp : ∀ s t,
      dot2 (unitVec (α t)) (gluePeriodic Xfull s) ≤ dot2 (unitVec (α t)) (gluePeriodic Xfull t))
    (htan : ∀ s t, s ≤ t → α s = α t →
      0 ≤ dot2 (tanVec (α s)) (gluePeriodic Xfull t - gluePeriodic Xfull s)) :
    MovingFrame K := by
  let p : ℝ → Pt := gluePeriodic Xfull
  let c : ℝ → Pt := glueCenter p
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := glueMatrix p
  have hcont_p : Continuous p := continuous_gluePeriodic hcont hmatch
  have hcont_c : Continuous c := by
    unfold c glueCenter
    exact (continuous_const (y := (1 / 2 : ℝ))).smul
      (hcont_p.add (hcont_p.comp (continuous_id.add continuous_const)))
  have hcont_P : Continuous P := by
    unfold P glueMatrix
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j
    · exact (hcont_p.sub hcont_c).fst
    · exact ((hcont_p.comp (continuous_id.add continuous_const)).sub hcont_c).fst
    · exact (hcont_p.sub hcont_c).snd
    · exact ((hcont_p.comp (continuous_id.add continuous_const)).sub hcont_c).snd
  have hpar_all : ∀ s : ℝ, p s + p (s + 2) = p (s + 1) + p (s + 3) := by
    intro s
    have hfr_mem : Int.fract s ∈ Set.Icc 0 1 :=
      ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩
    have hsh := parallelogram_eq_shift (hpar (Int.fract s) hfr_mem) (intMod4 ⌊s⌋)
    have hp0 : p s = Xfull (Int.fract s) (intMod4 ⌊s⌋) := rfl
    have h1f : Fin.ofNat 4 1 = 1 := rfl
    have h2f : Fin.ofNat 4 2 = 2 := rfl
    have h3f : Fin.ofNat 4 3 = 3 := rfl
    have hp1 : p (s + 1) = Xfull (Int.fract s) (intMod4 ⌊s⌋ + 1) := by
      have h := gluePeriodic_add_nat Xfull s 1
      rw [h1f] at h
      simpa using h
    have hp2 : p (s + 2) = Xfull (Int.fract s) (intMod4 ⌊s⌋ + 2) := by
      have h := gluePeriodic_add_nat Xfull s 2
      rw [h2f] at h
      simpa using h
    have hp3 : p (s + 3) = Xfull (Int.fract s) (intMod4 ⌊s⌋ + 3) := by
      have h := gluePeriodic_add_nat Xfull s 3
      rw [h3f] at h
      simpa using h
    rw [hp0, hp1, hp2, hp3]
    exact hsh
  have hper_c : ∀ s : ℝ, c (s + 1) = c s := by
    intro s
    unfold c glueCenter
    have h1 : s + 1 + 2 = s + 3 := by ring
    rw [h1, ← hpar_all s]
  have hshift_P : ∀ s : ℝ, P (s + 1) = P s * matJ := by
    intro s
    ext i j
    have hc1 : glueCenter p (s + 1) = glueCenter p s := hper_c s
    have h2 : s + 1 + 1 = s + 2 := by ring
    have hp2 : p (s + 2) - glueCenter p s = -(p s - glueCenter p s) := by
      unfold glueCenter
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    fin_cases i <;> fin_cases j <;>
      simp [P, glueMatrix, matJ, Matrix.mul_apply, Fin.sum_univ_two, hc1, h2, hp2]
  have hdet_P : ∀ s : ℝ, (P s).det = qVal K / 4 := by
    intro s
    have hfr_mem : Int.fract s ∈ Set.Icc 0 1 :=
      ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩
    have hsh := parallelogram_det2_shift (hpar (Int.fract s) hfr_mem) (intMod4 ⌊s⌋)
    rw [harea (Int.fract s) hfr_mem] at hsh
    have hp0 : p s = Xfull (Int.fract s) (intMod4 ⌊s⌋) := rfl
    have h1f : Fin.ofNat 4 1 = 1 := rfl
    have h3f : Fin.ofNat 4 3 = 3 := rfl
    have hp1 : p (s + 1) = Xfull (Int.fract s) (intMod4 ⌊s⌋ + 1) := by
      have h := gluePeriodic_add_nat Xfull s 1
      rw [h1f] at h
      simpa using h
    have hp3 : p (s + 3) = Xfull (Int.fract s) (intMod4 ⌊s⌋ + 3) := by
      have h := gluePeriodic_add_nat Xfull s 3
      rw [h3f] at h
      simpa using h
    have harea_s : det2 (p (s + 1) - p s) (p (s + 3) - p s) = qVal K / 2 := by
      rw [hp0, hp1, hp3]; exact hsh
    have hpar_s := hpar_all s
    have hx2 : (p (s + 2)).1 = (p (s + 1)).1 + (p (s + 3)).1 - (p s).1 := by
      have := congrArg Prod.fst hpar_s
      simp only [Prod.fst_add] at this
      linarith
    have hy2 : (p (s + 2)).2 = (p (s + 1)).2 + (p (s + 3)).2 - (p s).2 := by
      have := congrArg Prod.snd hpar_s
      simp only [Prod.snd_add] at this
      linarith
    have h2det : 2 * (P s).det = det2 (p (s + 1) - p s) (p (s + 3) - p s) := by
      simp only [P, glueMatrix, glueCenter, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hx2, hy2]
      ring
    linarith
  have heq_frame : ∀ s (i : Fin 4), p (s + (i : ℕ)) = c s + matMulPt (P s) (AVert i) := by
    intro s i
    have hpar_s := hpar_all s
    have hx3 : (p (s + 3)).1 = (p s).1 + (p (s + 2)).1 - (p (s + 1)).1 := by
      have := congrArg Prod.fst hpar_s
      simp only [Prod.fst_add] at this
      linarith
    have hy3 : (p (s + 3)).2 = (p s).2 + (p (s + 2)).2 - (p (s + 1)).2 := by
      have := congrArg Prod.snd hpar_s
      simp only [Prod.snd_add] at this
      linarith
    have hA0 : AVert 0 = (1, 0) := rfl
    have hA1 : AVert 1 = (0, 1) := rfl
    have hA2 : AVert 2 = (-1, 0) := rfl
    have hA3 : AVert 3 = (0, -1) := rfl
    fin_cases i
    · change p (s + (0 : ℕ)) = c s + matMulPt (P s) (AVert 0)
      rw [hA0]
      ext <;> simp [P, glueMatrix, c, glueCenter, matMulPt]
    · change p (s + (1 : ℕ)) = c s + matMulPt (P s) (AVert 1)
      rw [hA1]
      ext <;> simp [P, glueMatrix, c, glueCenter, matMulPt]
    · change p (s + (2 : ℕ)) = c s + matMulPt (P s) (AVert 2)
      rw [hA2]
      ext <;> simp [P, glueMatrix, c, glueCenter, matMulPt] <;> ring
    · change p (s + (3 : ℕ)) = c s + matMulPt (P s) (AVert 3)
      rw [hA3]
      ext
      · simp [P, glueMatrix, c, glueCenter, matMulPt, hx3]; ring
      · simp [P, glueMatrix, c, glueCenter, matMulPt, hy3]; ring
  exact {
    p := p
    c := c
    P := P
    cont_p := hcont_p
    cont_c := hcont_c
    cont_P := hcont_P
    mem_K := fun s => hK (Int.fract s) ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩ _
    mem_frontier := fun s => hfr (Int.fract s) ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩ _
    periodic_p := gluePeriodic_periodic Xfull
    periodic_c := hper_c
    shift_P := hshift_P
    det_P := hdet_P
    eq_frame := heq_frame
    ccw := ccw_of_support_angles (gluePeriodic_periodic Xfull) hα_mono hα_per hsupp htan
  }

/-- Main gluing theorem (Section 3.4): assemble a `ChainGapData K` and nondecreasing supporting
angles on the glued 4-periodic curve into a complete `MovingFrame K`. -/
noncomputable def build_moving_frame {K : Set Pt} (D : ChainGapData K)
    (α : ℝ → ℝ)
    (hα_mono : Monotone α)
    (hα_per : ∀ s, α (s + 4) = α s + 2 * Real.pi)
    (hsupp : ∀ s t,
      dot2 (unitVec (α t)) (gluePeriodic D.Xfull s) ≤
        dot2 (unitVec (α t)) (gluePeriodic D.Xfull t))
    (htan : ∀ s t, s ≤ t → α s = α t →
      0 ≤ dot2 (tanVec (α s)) (gluePeriodic D.Xfull t - gluePeriodic D.Xfull s)) :
    MovingFrame K :=
  build_moving_frame_of_path D.Xfull
    D.Xfull_continuousOn
    D.Xfull_match
    (fun _ hs i => D.Xfull_mem_K hs i)
    (fun _ hs i => D.Xfull_mem_frontier hs i)
    (fun _ hs => D.Xfull_par hs)
    (fun _ hs => D.Xfull_area hs)
    α hα_mono hα_per hsupp htan

lemma build_moving_frame_p_eq {K : Set Pt} (D : ChainGapData K)
    (α : ℝ → ℝ) (hα_mono : Monotone α) (hα_per : ∀ s, α (s + 4) = α s + 2 * Real.pi)
    (hsupp : ∀ s t,
      dot2 (unitVec (α t)) (gluePeriodic D.Xfull s) ≤
        dot2 (unitVec (α t)) (gluePeriodic D.Xfull t))
    (htan : ∀ s t, s ≤ t → α s = α t →
      0 ≤ dot2 (tanVec (α s)) (gluePeriodic D.Xfull t - gluePeriodic D.Xfull s))
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (i : Fin 4) :
    (build_moving_frame D α hα_mono hα_per hsupp htan).p (s + (i : ℕ)) = D.Xfull s i :=
  gluePeriodic_eq_Xfull D.Xfull_match hs i

end KuperbergArea
