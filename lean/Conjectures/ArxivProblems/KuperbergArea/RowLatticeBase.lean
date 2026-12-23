import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-! ### Section 1: 2D Trigonometry, Support Function, and Line Intersections -/

lemma rl_unitVec_add_two_pi (a : ℝ) : unitVec (a + 2 * Real.pi) = unitVec a := by
  ext <;> simp [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma rl_unitVec_add_int_mul_two_pi (a : ℝ) (k : ℤ) :
    unitVec (a + (k : ℝ) * (2 * Real.pi)) = unitVec a := by
  ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma rl_tanVec_add_two_pi (a : ℝ) : tanVec (a + 2 * Real.pi) = tanVec a := by
  ext <;> simp [tanVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma rl_tanVec_add_int_mul_two_pi (a : ℝ) (k : ℤ) :
    tanVec (a + (k : ℝ) * (2 * Real.pi)) = tanVec a := by
  ext <;> simp [tanVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma rl_unitVec_add (a b : ℝ) :
    unitVec (a + b) = Real.cos b • unitVec a + Real.sin b • tanVec a := by
  ext
  · simp [unitVec, tanVec, Real.cos_add]; ring
  · simp [unitVec, tanVec, Real.sin_add]; ring

lemma rl_tanVec_add (a b : ℝ) :
    tanVec (a + b) = (-Real.sin b) • unitVec a + Real.cos b • tanVec a := by
  ext
  · simp [unitVec, tanVec, Real.sin_add]; ring
  · simp [unitVec, tanVec, Real.cos_add]; ring

lemma rl_dot2_unitVec_tanVec (a : ℝ) : dot2 (unitVec a) (tanVec a) = 0 := by
  unfold dot2 unitVec tanVec; ring

lemma rl_dot2_tanVec_unitVec (a : ℝ) : dot2 (tanVec a) (unitVec a) = 0 := by
  unfold dot2 unitVec tanVec; ring

lemma rl_dot2_tanVec_self (a : ℝ) : dot2 (tanVec a) (tanVec a) = 1 := by
  unfold dot2 tanVec
  have h := Real.sin_sq_add_cos_sq a
  linarith

lemma rl_dot2_tanVec_unitVec_diff (a b : ℝ) :
    dot2 (tanVec a) (unitVec b) = Real.sin (b - a) := by
  unfold dot2 tanVec unitVec
  rw [Real.sin_sub]
  ring

lemma rl_dot2_unitVec_tanVec_diff (a b : ℝ) :
    dot2 (unitVec a) (tanVec b) = -Real.sin (b - a) := by
  unfold dot2 unitVec tanVec
  rw [Real.sin_sub]
  ring

lemma rl_det2_unitVec_tanVec (a : ℝ) : det2 (unitVec a) (tanVec a) = 1 := by
  unfold det2 unitVec tanVec
  have h := Real.cos_sq_add_sin_sq a
  linarith

lemma rl_det2_tanVec_tanVec (a b : ℝ) : det2 (tanVec a) (tanVec b) = Real.sin (b - a) := by
  unfold det2 tanVec
  rw [Real.sin_sub]
  ring

lemma rl_det2_tanVec_left (a : ℝ) (v : Pt) : det2 (tanVec a) v = -dot2 (unitVec a) v := by
  rw [← rot90_unitVec, det2_rot90_left]

lemma rl_det2_tanVec_right (a : ℝ) (v : Pt) : det2 v (tanVec a) = dot2 (unitVec a) v := by
  rw [det2_antisymm, rl_det2_tanVec_left, neg_neg]

lemma rl_pt_decomp_basis (a : ℝ) (x : Pt) :
    x = dot2 (unitVec a) x • unitVec a + dot2 (tanVec a) x • tanVec a := by
  have hcs := Real.cos_sq_add_sin_sq a
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, dot2, unitVec, tanVec]
    linear_combination -x.1 * hcs
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, dot2, unitVec, tanVec]
    linear_combination -x.2 * hcs

lemma rl_sub_eq_tanVec_smul {a : ℝ} {x y : Pt}
    (h : dot2 (unitVec a) x = dot2 (unitVec a) y) :
    y - x = dot2 (tanVec a) (y - x) • tanVec a := by
  have h0 : dot2 (unitVec a) (y - x) = 0 := by
    rw [dot2_sub_right]; linarith
  conv_lhs => rw [rl_pt_decomp_basis a (y - x)]
  rw [h0, zero_smul, zero_add]

lemma rl_unitVec_linComb_three (a b c : ℝ) :
    Real.sin (c - a) • unitVec b =
      Real.sin (c - b) • unitVec a + Real.sin (b - a) • unitVec c := by
  ext
  · simp [unitVec, Real.sin_sub]; ring
  · simp [unitVec, Real.sin_sub]; ring

lemma rl_dot2_self_nonneg (v : Pt) : 0 ≤ dot2 v v := by
  unfold dot2
  exact add_nonneg (mul_self_nonneg v.1) (mul_self_nonneg v.2)

lemma rl_eq_zero_of_dot2_self_eq_zero {v : Pt} (hv : dot2 v v = 0) : v = 0 := by
  unfold dot2 at hv
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  ext <;> assumption

lemma rl_exists_angle_of_pos_comb {a b p q : ℝ} (hab : a < b) (hba : b - a < Real.pi)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ c ∈ Set.Ioo a b, ∃ r : ℝ, 0 < r ∧
      p • unitVec a + q • unitVec b = r • unitVec c := by
  set n : Pt := p • unitVec a + q • unitVec b
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hba
  have hdet_nb : 0 < det2 n (unitVec b) := by
    simp only [n, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero, det2_unitVec]
    positivity
  have htan_n : dot2 (tanVec a) n = q * Real.sin (b - a) := by
    simp only [n, dot2_add_right, dot2_smul_right, rl_dot2_tanVec_unitVec, mul_zero, zero_add,
      rl_dot2_tanVec_unitVec_diff]
  have htan_pos : 0 < dot2 (tanVec a) n := by
    rw [htan_n]; positivity
  have hnn_eq : dot2 n n = (dot2 (unitVec a) n) ^ 2 + (dot2 (tanVec a) n) ^ 2 := by
    conv_lhs => rw [rl_pt_decomp_basis a n]
    simp only [dot2_add_left, dot2_add_right, dot2_smul_left, dot2_smul_right,
      unitVec_dot_self, rl_dot2_unitVec_tanVec, rl_dot2_tanVec_unitVec, rl_dot2_tanVec_self]
    ring
  have hnn_pos : 0 < dot2 n n := by
    rw [hnn_eq]; positivity
  set r : ℝ := Real.sqrt (dot2 n n)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnn_pos
  have hr_sq : r ^ 2 = dot2 n n := Real.sq_sqrt (le_of_lt hnn_pos)
  set x : ℝ := dot2 (unitVec a) n / r
  set y : ℝ := dot2 (tanVec a) n / r
  have hy_pos : 0 < y := div_pos htan_pos hr_pos
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have hr0 : r ≠ 0 := ne_of_gt hr_pos
    simp only [x, y]
    field_simp [hr0]
    linarith [hnn_eq, hr_sq]
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y]
  set δ : ℝ := Real.arccos x
  have hcos_δ : Real.cos δ = x := Real.cos_arccos hx_ge hx_le
  have hsin_δ : Real.sin δ = y := by
    rw [Real.sin_arccos]
    have h1 : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (le_of_lt hy_pos)]
  have hδ_nonneg : 0 ≤ δ := Real.arccos_nonneg x
  have hδ_le_pi : δ ≤ Real.pi := Real.arccos_le_pi x
  have hδ_pos : 0 < δ := by
    by_contra h
    push Not at h
    have h0 : δ = 0 := le_antisymm h hδ_nonneg
    rw [h0, Real.sin_zero] at hsin_δ
    linarith
  have hδ_lt_pi : δ < Real.pi := by
    by_contra h
    push Not at h
    have h0 : δ = Real.pi := le_antisymm hδ_le_pi h
    rw [h0, Real.sin_pi] at hsin_δ
    linarith
  set c : ℝ := a + δ
  have huc : r • unitVec c = n := by
    rw [rl_unitVec_add, hcos_δ, hsin_δ]
    conv_rhs => rw [rl_pt_decomp_basis a n]
    have hr0 : r ≠ 0 := ne_of_gt hr_pos
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, x, y]
      field_simp [hr0]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, x, y]
      field_simp [hr0]
  have hsin_bc : 0 < Real.sin (b - c) := by
    rw [← det2_unitVec]
    have h1 : r * det2 (unitVec c) (unitVec b) = det2 n (unitVec b) := by
      rw [← det2_smul_left, huc]
    nlinarith
  have hbc_pos : 0 < b - c := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ c - b := by linarith
    have h2 : c - b ≤ Real.pi := by linarith
    have h3 : 0 ≤ Real.sin (c - b) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have h4 : Real.sin (b - c) = -Real.sin (c - b) := by
      rw [← Real.sin_neg]; ring_nf
    linarith
  exact ⟨c, ⟨by linarith, by linarith⟩, r, hr_pos, huc.symm⟩

lemma rl_body_nonempty {K : Set Pt} (hK : Body K) : K.Nonempty :=
  hK.nonempty_int.mono interior_subset

lemma rl_continuous_dot2_right (v : Pt) : Continuous (fun x : Pt => dot2 v x) := by
  unfold dot2
  fun_prop

lemma rl_suppFun_bddAbove {K : Set Pt} (hK : Body K) (v : Pt) :
    BddAbove ((fun x => dot2 v x) '' K) :=
  (hK.compact.image (rl_continuous_dot2_right v)).bddAbove

lemma rl_dot2_le_suppFun {K : Set Pt} (hK : Body K) (v : Pt) {x : Pt} (hx : x ∈ K) :
    dot2 v x ≤ suppFun K v :=
  le_csSup (rl_suppFun_bddAbove hK v) ⟨x, hx, rfl⟩

lemma rl_exists_mem_K_dot2_eq_suppFun {K : Set Pt} (hK : Body K) (v : Pt) :
    ∃ x ∈ K, dot2 v x = suppFun K v := by
  obtain ⟨x, hxK, hmax⟩ := hK.compact.exists_isMaxOn (rl_body_nonempty hK) (rl_continuous_dot2_right v).continuousOn
  refine ⟨x, hxK, ?_⟩
  apply le_antisymm
  · exact rl_dot2_le_suppFun hK v hxK
  · exact csSup_le ((rl_body_nonempty hK).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

lemma rl_exists_mem_suppLine {K : Set Pt} (hK : Body K) (a : ℝ) :
    ∃ x ∈ K, x ∈ suppLine K a :=
  rl_exists_mem_K_dot2_eq_suppFun hK (unitVec a)

lemma rl_suppFun_nonneg_smul {K : Set Pt} (hK : Body K) {c : ℝ} (hc : 0 ≤ c) (v : Pt) :
    suppFun K (c • v) = c * suppFun K v := by
  obtain ⟨x, hxK, hx⟩ := rl_exists_mem_K_dot2_eq_suppFun hK v
  apply le_antisymm
  · exact csSup_le ((rl_body_nonempty hK).image _) (by
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [dot2_smul_left]
      exact mul_le_mul_of_nonneg_left (rl_dot2_le_suppFun hK v hy) hc)
  · rw [← hx, ← dot2_smul_left]
    exact rl_dot2_le_suppFun hK (c • v) hxK

lemma rl_suppFun_unitVec_add_two_pi (K : Set Pt) (a : ℝ) :
    suppFun K (unitVec (a + 2 * Real.pi)) = suppFun K (unitVec a) := by
  rw [rl_unitVec_add_two_pi]

lemma rl_suppFun_unitVec_add_int_mul_two_pi (K : Set Pt) (a : ℝ) (k : ℤ) :
    suppFun K (unitVec (a + (k : ℝ) * (2 * Real.pi))) = suppFun K (unitVec a) := by
  rw [rl_unitVec_add_int_mul_two_pi]

lemma rl_body_exists_bound {K : Set Pt} (hK : Body K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, |x.1| ≤ R ∧ |x.2| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK.compact.isBounded.subset_closedBall (0 : Pt)
  refine ⟨max R₀ 1, by positivity, fun x hx => ?_⟩
  have hdist : dist x (0 : Pt) ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hx
  rw [Prod.dist_eq] at hdist
  have h1 : |x.1| ≤ R₀ := by
    have := le_trans (le_max_left _ _) hdist
    simpa [Real.dist_eq] using this
  have h2 : |x.2| ≤ R₀ := by
    have := le_trans (le_max_right _ _) hdist
    simpa [Real.dist_eq] using this
  exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_left _ _)⟩

lemma rl_body_exists_ball_subset {K : Set Pt} (hK : Body K) :
    ∃ x₀ : Pt, ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  exact ⟨x₀, r, hr, hball.trans interior_subset⟩

lemma rl_body_exists_strict_support_margin {K : Set Pt} (hK : Body K) :
    ∃ x₀ : Pt, ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, r ≤ suppFun K (unitVec a) - dot2 (unitVec a) x₀ := by
  obtain ⟨x₀, r, hr, hball⟩ := (rl_body_exists_ball_subset hK)
  refine ⟨x₀, r / 2, by positivity, fun a => ?_⟩
  set y : Pt := x₀ + (r / 2) • unitVec a
  have hy : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist y.1 x₀.1 = (r / 2) * |Real.cos a| := by
      rw [Real.dist_eq]
      have : y.1 - x₀.1 = (r / 2) * Real.cos a := by simp [y, unitVec]
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
    have h2 : dist y.2 x₀.2 = (r / 2) * |Real.sin a| := by
      rw [Real.dist_eq]
      have : y.2 - x₀.2 = (r / 2) * Real.sin a := by simp [y, unitVec]
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
    rw [h1, h2]
    have hc : |Real.cos a| ≤ 1 := Real.abs_cos_le_one a
    have hs : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
    exact max_lt (by nlinarith) (by nlinarith)
  have hle := rl_dot2_le_suppFun hK (unitVec a) hy
  have hdot : dot2 (unitVec a) y = dot2 (unitVec a) x₀ + r / 2 := by
    simp only [y, dot2_add_right, dot2_smul_right, unitVec_dot_self, mul_one]
  linarith

lemma rl_continuous_suppFun {K : Set Pt} (hK : Body K) : Continuous (suppFun K) := by
  obtain ⟨R, hR, hbound⟩ := (rl_body_exists_bound hK)
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (4 * R), by positivity, fun v hv => ?_⟩
  rw [Prod.dist_eq] at hv
  have h1 : |v.1 - u.1| < ε / (4 * R) := by
    have := lt_of_le_of_lt (le_max_left _ _) hv
    simpa [Real.dist_eq] using this
  have h2 : |v.2 - u.2| < ε / (4 * R) := by
    have := lt_of_le_of_lt (le_max_right _ _) hv
    simpa [Real.dist_eq] using this
  have hdiff : ∀ w₁ w₂ : Pt, |w₁.1 - w₂.1| < ε / (4 * R) → |w₁.2 - w₂.2| < ε / (4 * R) →
      suppFun K w₁ - suppFun K w₂ ≤ ε / 2 := by
    intro w₁ w₂ hw1 hw2
    obtain ⟨x, hxK, hx⟩ := rl_exists_mem_K_dot2_eq_suppFun hK w₁
    have hle := rl_dot2_le_suppFun hK w₂ hxK
    have ⟨hx1, hx2⟩ := hbound x hxK
    have hsub : dot2 w₁ x - dot2 w₂ x = (w₁.1 - w₂.1) * x.1 + (w₁.2 - w₂.2) * x.2 := by
      unfold dot2; ring
    have hbd1 : (w₁.1 - w₂.1) * x.1 ≤ |w₁.1 - w₂.1| * |x.1| := by
      rw [← abs_mul]; exact le_abs_self _
    have hbd2 : (w₁.2 - w₂.2) * x.2 ≤ |w₁.2 - w₂.2| * |x.2| := by
      rw [← abs_mul]; exact le_abs_self _
    have hm1 : |w₁.1 - w₂.1| * |x.1| ≤ (ε / (4 * R)) * R := by
      exact mul_le_mul (le_of_lt hw1) hx1 (abs_nonneg _) (by positivity)
    have hm2 : |w₁.2 - w₂.2| * |x.2| ≤ (ε / (4 * R)) * R := by
      exact mul_le_mul (le_of_lt hw2) hx2 (abs_nonneg _) (by positivity)
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hcalc : (ε / (4 * R)) * R + (ε / (4 * R)) * R = ε / 2 := by
      field_simp [hR0]; ring
    linarith
  rw [Real.dist_eq, abs_lt]
  have ha := hdiff v u h1 h2
  have hb := hdiff u v (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
  constructor <;> linarith

lemma rl_continuous_unitVec : Continuous unitVec := by
  unfold unitVec
  fun_prop

lemma rl_continuous_tanVec : Continuous tanVec := by
  unfold tanVec
  fun_prop

lemma rl_continuous_suppFun_unitVec {K : Set Pt} (hK : Body K) :
    Continuous (fun a : ℝ => suppFun K (unitVec a)) :=
  (rl_continuous_suppFun hK).comp rl_continuous_unitVec

lemma rl_qVal_pos {K : Set Pt} (hK : Body K) : 0 < qVal K := by
  obtain ⟨x₀, r, hr, hball⟩ := (rl_body_exists_ball_subset hK)
  obtain ⟨R, hR, hbound⟩ := (rl_body_exists_bound hK)
  set box : Set Pt := Set.Icc (x₀.1 - r / 2) (x₀.1 + r / 2) ×ˢ
    Set.Icc (x₀.2 - r / 2) (x₀.2 + r / 2)
  have hbox_sub : box ⊆ K := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have hx1 : |x.1 - x₀.1| ≤ r / 2 := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hx2 : |x.2 - x₀.2| ≤ r / 2 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    exact max_lt (by rw [Real.dist_eq]; linarith) (by rw [Real.dist_eq]; linarith)
  have hbox_vol : area box = r ^ 2 := by
    unfold area box
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    have h1 : x₀.1 + r / 2 - (x₀.1 - r / 2) = r := by ring
    have h2 : x₀.2 + r / 2 - (x₀.2 - r / 2) = r := by ring
    rw [h1, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hr)]
    ring
  have hS_ne : ({ a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
      a = area (convexHull ℝ (Set.range q)) }).Nonempty := by
    let q : Fin 4 → Pt := ![(-R, -R), (R, -R), (R, R), (-R, R)]
    refine ⟨area (convexHull ℝ (Set.range q)), q, ?_, rfl⟩
    intro x hx
    have ⟨hx1, hx2⟩ := hbound x hx
    have hx1' := abs_le.mp hx1
    have hx2' := abs_le.mp hx2
    set s : ℝ := (x.1 + R) / (2 * R)
    set t : ℝ := (x.2 + R) / (2 * R)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hq0 : (-R, -R) ∈ convexHull ℝ (Set.range q) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have hq1 : (R, -R) ∈ convexHull ℝ (Set.range q) :=
      subset_convexHull ℝ _ ⟨1, rfl⟩
    have hq2 : (R, R) ∈ convexHull ℝ (Set.range q) :=
      subset_convexHull ℝ _ ⟨2, rfl⟩
    have hq3 : (-R, R) ∈ convexHull ℝ (Set.range q) :=
      subset_convexHull ℝ _ ⟨3, rfl⟩
    have hbot : (x.1, -R) ∈ convexHull ℝ (Set.range q) := by
      have hconv := (convex_convexHull ℝ (Set.range q)) hq0 hq1 (by linarith : 0 ≤ 1 - s) hs0
        (by ring)
      convert hconv using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, s]
        have hR0 : R ≠ 0 := ne_of_gt hR
        field_simp [hR0]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
    have htop : (x.1, R) ∈ convexHull ℝ (Set.range q) := by
      have hconv := (convex_convexHull ℝ (Set.range q)) hq3 hq2 (by linarith : 0 ≤ 1 - s) hs0
        (by ring)
      convert hconv using 1
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, s]
        have hR0 : R ≠ 0 := ne_of_gt hR
        field_simp [hR0]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
    have hconv := (convex_convexHull ℝ (Set.range q)) hbot htop (by linarith : 0 ≤ 1 - t) ht0
      (by ring)
    convert hconv using 1
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, t]
      have hR0 : R ≠ 0 := ne_of_gt hR
      field_simp [hR0]; ring
  have hle : r ^ 2 ≤ qVal K := by
    unfold qVal
    apply le_csInf hS_ne
    rintro a ⟨q, hKq, rfl⟩
    rw [← hbox_vol]
    unfold area
    have hfin : MeasureTheory.volume (convexHull ℝ (Set.range q)) ≠ ⊤ := by
      obtain ⟨M, hM⟩ := (Set.finite_range q).isBounded.subset_closedBall (0 : Pt)
      have hsub : convexHull ℝ (Set.range q) ⊆ Metric.closedBall (0 : Pt) M :=
        convexHull_min hM (convex_closedBall (0 : Pt) M)
      exact (lt_of_le_of_lt (MeasureTheory.measure_mono hsub)
        (ProperSpace.isCompact_closedBall (0 : Pt) M).measure_lt_top).ne
    exact ENNReal.toReal_mono hfin (MeasureTheory.measure_mono (hbox_sub.trans hKq))
  nlinarith

/-- Unique intersection `Z_{a,b}` of `suppLine K a` and `suppLine K b` when `sin (b - a) ≠ 0`. -/
noncomputable def interPt (K : Set Pt) (a b : ℝ) : Pt :=
  ((suppFun K (unitVec a) * Real.sin b - suppFun K (unitVec b) * Real.sin a) / Real.sin (b - a),
   (Real.cos a * suppFun K (unitVec b) - Real.cos b * suppFun K (unitVec a)) / Real.sin (b - a))

lemma interPt_symm (K : Set Pt) (a b : ℝ) : interPt K b a = interPt K a b := by
  have hsin : Real.sin (a - b) = -Real.sin (b - a) := by
    rw [← Real.sin_neg]; ring_nf
  ext <;> simp only [interPt, hsin] <;> ring

lemma interPt_add_two_pi_left (K : Set Pt) (a b : ℝ) :
    interPt K (a + 2 * Real.pi) b = interPt K a b := by
  have hsub : b - (a + 2 * Real.pi) = (b - a) - 2 * Real.pi := by ring
  ext <;> simp [interPt, rl_suppFun_unitVec_add_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi,
    hsub, Real.sin_sub_two_pi]

lemma interPt_add_two_pi_right (K : Set Pt) (a b : ℝ) :
    interPt K a (b + 2 * Real.pi) = interPt K a b := by
  rw [interPt_symm, interPt_add_two_pi_left, interPt_symm]

lemma interPt_add_int_mul_two_pi_left (K : Set Pt) (a b : ℝ) (k : ℤ) :
    interPt K (a + (k : ℝ) * (2 * Real.pi)) b = interPt K a b := by
  have hsin : Real.sin (b - (a + (k : ℝ) * (2 * Real.pi))) = Real.sin (b - a) := by
    have hsub : b - (a + (k : ℝ) * (2 * Real.pi)) =
        (b - a) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hsub, Real.sin_add_int_mul_two_pi]
  ext <;> simp [interPt, rl_suppFun_unitVec_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, hsin]

lemma interPt_add_int_mul_two_pi_right (K : Set Pt) (a b : ℝ) (k : ℤ) :
    interPt K a (b + (k : ℝ) * (2 * Real.pi)) = interPt K a b := by
  rw [interPt_symm, interPt_add_int_mul_two_pi_left, interPt_symm]

lemma dot2_unitVec_interPt_left (K : Set Pt) {a b : ℝ} (hs : Real.sin (b - a) ≠ 0) :
    dot2 (unitVec a) (interPt K a b) = suppFun K (unitVec a) := by
  change Real.cos a * ((suppFun K (unitVec a) * Real.sin b - suppFun K (unitVec b) * Real.sin a) /
      Real.sin (b - a)) +
    Real.sin a * ((Real.cos a * suppFun K (unitVec b) - Real.cos b * suppFun K (unitVec a)) /
      Real.sin (b - a)) = suppFun K (unitVec a)
  field_simp [hs]
  rw [Real.sin_sub]
  ring

lemma dot2_unitVec_interPt_right (K : Set Pt) {a b : ℝ} (hs : Real.sin (b - a) ≠ 0) :
    dot2 (unitVec b) (interPt K a b) = suppFun K (unitVec b) := by
  have hs' : Real.sin (a - b) ≠ 0 := by
    have : Real.sin (a - b) = -Real.sin (b - a) := by rw [← Real.sin_neg]; ring_nf
    rw [this]; exact neg_ne_zero.mpr hs
  rw [← interPt_symm]
  exact dot2_unitVec_interPt_left K hs'

lemma interPt_mem_suppLine_left (K : Set Pt) {a b : ℝ} (hs : Real.sin (b - a) ≠ 0) :
    interPt K a b ∈ suppLine K a :=
  dot2_unitVec_interPt_left K hs

lemma interPt_mem_suppLine_right (K : Set Pt) {a b : ℝ} (hs : Real.sin (b - a) ≠ 0) :
    interPt K a b ∈ suppLine K b :=
  dot2_unitVec_interPt_right K hs

lemma eq_interPt_of_mem_suppLine (K : Set Pt) {a b : ℝ} (hs : Real.sin (b - a) ≠ 0)
    {P : Pt} (ha : P ∈ suppLine K a) (hb : P ∈ suppLine K b) :
    P = interPt K a b := by
  have h1 : Real.cos a * P.1 + Real.sin a * P.2 = suppFun K (unitVec a) := ha
  have h2 : Real.cos b * P.1 + Real.sin b * P.2 = suppFun K (unitVec b) := hb
  ext
  · simp only [interPt]
    field_simp [hs]
    rw [Real.sin_sub]
    linear_combination Real.sin b * h1 - Real.sin a * h2
  · simp only [interPt]
    field_simp [hs]
    rw [Real.sin_sub]
    linear_combination Real.cos a * h2 - Real.cos b * h1

lemma continuousOn_interPt {K : Set Pt} (hK : Body K) :
    ContinuousOn (fun p : ℝ × ℝ => interPt K p.1 p.2)
      { p : ℝ × ℝ | Real.sin (p.2 - p.1) ≠ 0 } := by
  have h1 : Continuous (fun p : ℝ × ℝ => suppFun K (unitVec p.1)) :=
    (rl_continuous_suppFun_unitVec hK).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => suppFun K (unitVec p.2)) :=
    (rl_continuous_suppFun_unitVec hK).comp continuous_snd
  have hden : Continuous (fun p : ℝ × ℝ => Real.sin (p.2 - p.1)) := by fun_prop
  apply ContinuousOn.prodMk
  · apply ContinuousOn.div
    · exact ((h1.mul (Real.continuous_sin.comp continuous_snd)).sub
        (h2.mul (Real.continuous_sin.comp continuous_fst))).continuousOn
    · exact hden.continuousOn
    · intro p hp; exact hp
  · apply ContinuousOn.div
    · exact (((Real.continuous_cos.comp continuous_fst).mul h2).sub
        ((Real.continuous_cos.comp continuous_snd).mul h1)).continuousOn
    · exact hden.continuousOn
    · intro p hp; exact hp

lemma rl_dot2_unitVec_add (a δ : ℝ) (X : Pt) :
    dot2 (unitVec (a + δ)) X = Real.cos δ * dot2 (unitVec a) X + Real.sin δ * dot2 (tanVec a) X := by
  rw [rl_unitVec_add, dot2_add_left, dot2_smul_left, dot2_smul_left]

lemma dot2_tanVec_interPt_add (K : Set Pt) (a δ : ℝ) :
    dot2 (tanVec a) (interPt K a (a + δ)) =
      (suppFun K (unitVec (a + δ)) - suppFun K (unitVec a) * Real.cos δ) / Real.sin δ := by
  by_cases hs : Real.sin δ = 0
  · simp [interPt, dot2, hs]
  · have hs' : Real.sin ((a + δ) - a) ≠ 0 := by simpa using hs
    have ha := dot2_unitVec_interPt_left K hs'
    have hb := dot2_unitVec_interPt_right K hs'
    rw [rl_dot2_unitVec_add, ha] at hb
    field_simp [hs]
    linarith

lemma dot2_tanVec_interPt_add_ge_of_pos {K : Set Pt} (hK : Body K) (a : ℝ) {δ : ℝ}
    (h0 : 0 < δ) (hpi : δ < Real.pi) {X : Pt} (hX : X ∈ K) :
    dot2 (tanVec a) X - (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ) ≤
      dot2 (tanVec a) (interPt K a (a + δ)) := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [dot2_tanVec_interPt_add]
  have hle : dot2 (unitVec (a + δ)) X ≤ suppFun K (unitVec (a + δ)) :=
    rl_dot2_le_suppFun hK _ hX
  rw [rl_dot2_unitVec_add] at hle
  have hs0 : Real.sin δ ≠ 0 := ne_of_gt hs
  rw [le_div_iff₀ hs]
  have hcalc : (dot2 (tanVec a) X -
      (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ)) * Real.sin δ =
      Real.cos δ * dot2 (unitVec a) X + Real.sin δ * dot2 (tanVec a) X -
        suppFun K (unitVec a) * Real.cos δ := by
    field_simp [hs0]; ring
  linarith

lemma dot2_tanVec_interPt_add_le_of_neg {K : Set Pt} (hK : Body K) (a : ℝ) {δ : ℝ}
    (hpi : -Real.pi < δ) (h0 : δ < 0) {X : Pt} (hX : X ∈ K) :
    dot2 (tanVec a) (interPt K a (a + δ)) ≤
      dot2 (tanVec a) X - (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ) := by
  have hs : Real.sin δ < 0 := by
    have : 0 < Real.sin (-δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  rw [dot2_tanVec_interPt_add]
  have hle : dot2 (unitVec (a + δ)) X ≤ suppFun K (unitVec (a + δ)) :=
    rl_dot2_le_suppFun hK _ hX
  rw [rl_dot2_unitVec_add] at hle
  have hs0 : Real.sin δ ≠ 0 := ne_of_lt hs
  rw [div_le_iff_of_neg hs]
  have hcalc : (dot2 (tanVec a) X -
      (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ)) * Real.sin δ =
      Real.cos δ * dot2 (unitVec a) X + Real.sin δ * dot2 (tanVec a) X -
        suppFun K (unitVec a) * Real.cos δ := by
    field_simp [hs0]; ring
  linarith

lemma dot2_tanVec_interPt_add_eq_at_support (K : Set Pt) (a : ℝ) {δ : ℝ}
    (hs : Real.sin δ ≠ 0) {X : Pt} (hX : X ∈ suppLine K (a + δ)) :
    dot2 (tanVec a) (interPt K a (a + δ)) =
      dot2 (tanVec a) X - (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ) := by
  rw [dot2_tanVec_interPt_add]
  have hEq : dot2 (unitVec (a + δ)) X = suppFun K (unitVec (a + δ)) := hX
  rw [rl_dot2_unitVec_add] at hEq
  rw [← hEq]
  field_simp [hs]
  ring

lemma interPt_tan_eq_sSup_of_pos {K : Set Pt} (hK : Body K) (a : ℝ) {δ : ℝ}
    (h0 : 0 < δ) (hpi : δ < Real.pi) :
    dot2 (tanVec a) (interPt K a (a + δ)) =
      sSup ((fun X => dot2 (tanVec a) X -
        (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ)) '' K) := by
  obtain ⟨X₀, hX₀K, hX₀⟩ := rl_exists_mem_suppLine hK (a + δ)
  have hs : Real.sin δ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
  have hAtt := dot2_tanVec_interPt_add_eq_at_support K a hs hX₀
  apply le_antisymm
  · rw [hAtt]
    apply le_csSup
    · refine ⟨dot2 (tanVec a) (interPt K a (a + δ)), ?_⟩
      rintro _ ⟨X, hXK, rfl⟩
      exact dot2_tanVec_interPt_add_ge_of_pos hK a h0 hpi hXK
    · exact ⟨X₀, hX₀K, rfl⟩
  · exact csSup_le ((rl_body_nonempty hK).image _) (by
      rintro _ ⟨X, hXK, rfl⟩
      exact dot2_tanVec_interPt_add_ge_of_pos hK a h0 hpi hXK)

lemma interPt_tan_eq_sInf_of_neg {K : Set Pt} (hK : Body K) (a : ℝ) {δ : ℝ}
    (hpi : -Real.pi < δ) (h0 : δ < 0) :
    dot2 (tanVec a) (interPt K a (a + δ)) =
      sInf ((fun X => dot2 (tanVec a) X -
        (suppFun K (unitVec a) - dot2 (unitVec a) X) * (Real.cos δ / Real.sin δ)) '' K) := by
  obtain ⟨X₀, hX₀K, hX₀⟩ := rl_exists_mem_suppLine hK (a + δ)
  have hs : Real.sin δ ≠ 0 := by
    have : 0 < Real.sin (-δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  have hAtt := dot2_tanVec_interPt_add_eq_at_support K a hs hX₀
  apply le_antisymm
  · exact le_csInf ((rl_body_nonempty hK).image _) (by
      rintro _ ⟨X, hXK, rfl⟩
      exact dot2_tanVec_interPt_add_le_of_neg hK a hpi h0 hXK)
  · rw [hAtt]
    apply csInf_le
    · refine ⟨dot2 (tanVec a) (interPt K a (a + δ)), ?_⟩
      rintro _ ⟨X, hXK, rfl⟩
      exact dot2_tanVec_interPt_add_le_of_neg hK a hpi h0 hXK
    · exact ⟨X₀, hX₀K, rfl⟩

/-- Intersection monotonicity on `(0, π)`: `δ ↦ T_a · Z_{a, a+δ}` is nondecreasing. -/
lemma interPt_tan_mono_pos {K : Set Pt} (hK : Body K) (a : ℝ) {δ₁ δ₂ : ℝ}
    (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < Real.pi) :
    dot2 (tanVec a) (interPt K a (a + δ₁)) ≤ dot2 (tanVec a) (interPt K a (a + δ₂)) := by
  obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + δ₁)
  have hs1 : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (lt_of_le_of_lt h12 h2)
  have hs2 : 0 < Real.sin δ₂ := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le h1 h12) h2
  rw [dot2_tanVec_interPt_add_eq_at_support K a (ne_of_gt hs1) hXsupp]
  have hge := dot2_tanVec_interPt_add_ge_of_pos hK a (lt_of_lt_of_le h1 h12) h2 hXK
  have hcot : Real.cos δ₂ / Real.sin δ₂ ≤ Real.cos δ₁ / Real.sin δ₁ := by
    have hdiff : Real.cos δ₁ / Real.sin δ₁ - Real.cos δ₂ / Real.sin δ₂ =
        Real.sin (δ₂ - δ₁) / (Real.sin δ₁ * Real.sin δ₂) := by
      rw [Real.sin_sub]
      field_simp [ne_of_gt hs1, ne_of_gt hs2]
    have hsin_nonneg : 0 ≤ Real.sin (δ₂ - δ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hpos : 0 ≤ Real.sin (δ₂ - δ₁) / (Real.sin δ₁ * Real.sin δ₂) :=
      div_nonneg hsin_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs2))
    linarith
  have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
    linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
  nlinarith

/-- Intersection monotonicity on `(-π, 0)`: `δ ↦ T_a · Z_{a, a+δ}` is nondecreasing. -/
lemma interPt_tan_mono_neg {K : Set Pt} (hK : Body K) (a : ℝ) {δ₁ δ₂ : ℝ}
    (h1 : -Real.pi < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 0) :
    dot2 (tanVec a) (interPt K a (a + δ₁)) ≤ dot2 (tanVec a) (interPt K a (a + δ₂)) := by
  obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + δ₂)
  have hs1 : Real.sin δ₁ < 0 := by
    have : 0 < Real.sin (-δ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  have hs2 : Real.sin δ₂ < 0 := by
    have : 0 < Real.sin (-δ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  rw [dot2_tanVec_interPt_add_eq_at_support K a (ne_of_lt hs2) hXsupp]
  have hle := dot2_tanVec_interPt_add_le_of_neg hK a h1 (lt_of_le_of_lt h12 h2) hXK
  have hcot : Real.cos δ₂ / Real.sin δ₂ ≤ Real.cos δ₁ / Real.sin δ₁ := by
    have hdiff : Real.cos δ₁ / Real.sin δ₁ - Real.cos δ₂ / Real.sin δ₂ =
        Real.sin (δ₂ - δ₁) / (Real.sin δ₁ * Real.sin δ₂) := by
      rw [Real.sin_sub]
      field_simp [ne_of_lt hs1, ne_of_lt hs2]
    have hsin_nonneg : 0 ≤ Real.sin (δ₂ - δ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hprod_pos : 0 < Real.sin δ₁ * Real.sin δ₂ := mul_pos_of_neg_of_neg hs1 hs2
    have hpos : 0 ≤ Real.sin (δ₂ - δ₁) / (Real.sin δ₁ * Real.sin δ₂) :=
      div_nonneg hsin_nonneg (le_of_lt hprod_pos)
    linarith
  have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
    linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
  nlinarith

lemma interPt_tan_le_of_mem_suppLine_neg {K : Set Pt} (hK : Body K) {a b : ℝ}
    (h1 : a - Real.pi < b) (h2 : b < a) {X : Pt} (hXK : X ∈ K) (hXa : X ∈ suppLine K a) :
    dot2 (tanVec a) (interPt K b a) ≤ dot2 (tanVec a) X := by
  rw [interPt_symm]
  have hb : b = a + (b - a) := by ring
  rw [hb]
  have hle := dot2_tanVec_interPt_add_le_of_neg hK a (δ := b - a) (by linarith) (by linarith) hXK
  have h0 : suppFun K (unitVec a) - dot2 (unitVec a) X = 0 := by
    have : dot2 (unitVec a) X = suppFun K (unitVec a) := hXa
    linarith
  simpa [h0] using hle

lemma mem_suppLine_le_interPt_tan_pos {K : Set Pt} (hK : Body K) {a b : ℝ}
    (h1 : a < b) (h2 : b < a + Real.pi) {X : Pt} (hXK : X ∈ K) (hXa : X ∈ suppLine K a) :
    dot2 (tanVec a) X ≤ dot2 (tanVec a) (interPt K a b) := by
  have hb : b = a + (b - a) := by ring
  rw [hb]
  have hge := dot2_tanVec_interPt_add_ge_of_pos hK a (δ := b - a) (by linarith) (by linarith) hXK
  have h0 : suppFun K (unitVec a) - dot2 (unitVec a) X = 0 := by
    have : dot2 (unitVec a) X = suppFun K (unitVec a) := hXa
    linarith
  simpa [h0] using hge

lemma interPt_tan_neg_le_pos {K : Set Pt} (hK : Body K) {a b c : ℝ}
    (h1 : a - Real.pi < b) (h2 : b < a) (h3 : a < c) (h4 : c < a + Real.pi) :
    dot2 (tanVec a) (interPt K b a) ≤ dot2 (tanVec a) (interPt K a c) := by
  obtain ⟨X, hXK, hXa⟩ := rl_exists_mem_suppLine hK a
  exact le_trans (interPt_tan_le_of_mem_suppLine_neg hK h1 h2 hXK hXa)
    (mem_suppLine_le_interPt_tan_pos hK h3 h4 hXK hXa)

/-! ### Section 2: PreRows, Optimal Rows, Corner Functional, and Lemma 3.4 -/

/-- A lifted sequence of 4 outward normal angles satisfying (3.2). -/
structure PreRow where
  θ : ℤ → ℝ
  periodic : ∀ i : ℤ, θ (i + 4) = θ i + 2 * Real.pi
  step_pos : ∀ i : ℤ, 0 < θ (i + 1) - θ i
  step_lt_pi : ∀ i : ℤ, θ (i + 1) - θ i < Real.pi

lemma PreRow.ext {α β : PreRow} (h : ∀ i : ℤ, α.θ i = β.θ i) : α = β := by
  cases α
  cases β
  congr
  exact funext h

lemma PreRow.periodic_mul (α : PreRow) (i k : ℤ) :
    α.θ (i + 4 * k) = α.θ i + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : i + 4 * ((n : ℤ) + 1) = (i + 4 * (n : ℤ)) + 4 := by ring
    rw [h1, α.periodic, ih]
    push_cast; ring
  | pred n ih =>
    have h1 : (i + 4 * (-(n : ℤ) - 1)) + 4 = i + 4 * (-(n : ℤ)) := by ring
    have h2 := α.periodic (i + 4 * (-(n : ℤ) - 1))
    rw [h1, ih] at h2
    push_cast at h2 ⊢
    linarith

lemma PreRow.step_sin_pos (α : PreRow) (i : ℤ) : 0 < Real.sin (α.θ (i + 1) - α.θ i) :=
  Real.sin_pos_of_pos_of_lt_pi (α.step_pos i) (α.step_lt_pi i)

lemma PreRow.step_sin_ne_zero (α : PreRow) (i : ℤ) : Real.sin (α.θ (i + 1) - α.θ i) ≠ 0 :=
  ne_of_gt (α.step_sin_pos i)

lemma PreRow.prev_step_pos (α : PreRow) (i : ℤ) : 0 < α.θ i - α.θ (i - 1) := by
  have := α.step_pos (i - 1)
  have h : i - 1 + 1 = i := by ring
  rwa [h] at this

lemma PreRow.prev_step_lt_pi (α : PreRow) (i : ℤ) : α.θ i - α.θ (i - 1) < Real.pi := by
  have := α.step_lt_pi (i - 1)
  have h : i - 1 + 1 = i := by ring
  rwa [h] at this

lemma PreRow.prev_step_sin_pos (α : PreRow) (i : ℤ) : 0 < Real.sin (α.θ i - α.θ (i - 1)) :=
  Real.sin_pos_of_pos_of_lt_pi (α.prev_step_pos i) (α.prev_step_lt_pi i)

lemma PreRow.prev_step_sin_ne_zero (α : PreRow) (i : ℤ) : Real.sin (α.θ i - α.θ (i - 1)) ≠ 0 :=
  ne_of_gt (α.prev_step_sin_pos i)

def PreRow.toFin4 (α : PreRow) : Fin 4 → ℝ := fun i => α.θ (i : ℤ)

lemma PreRow.ext_fin4 {α β : PreRow} (h : ∀ i : Fin 4, α.θ (i : ℤ) = β.θ (i : ℤ)) : α = β := by
  apply PreRow.ext
  intro k
  set r : ℤ := k % 4
  set q : ℤ := k / 4
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
  have hr4 : r < 4 := Int.emod_lt_of_pos k (by norm_num)
  have hk : k = r + 4 * q := (Int.emod_add_mul_ediv k 4).symm
  let i : Fin 4 := ⟨r.toNat, by omega⟩
  have hi : (i : ℤ) = r := by simp [i]; omega
  rw [hk, α.periodic_mul, β.periodic_mul, ← hi, h i]

lemma PreRow.toFin4_injective : Function.Injective PreRow.toFin4 := by
  intro α β h
  apply PreRow.ext_fin4
  intro i
  exact congrFun h i

def minRow (α β : PreRow) : PreRow where
  θ i := min (α.θ i) (β.θ i)
  periodic i := by
    rw [α.periodic, β.periodic, min_add_add_right]
  step_pos i := by
    have ha := α.step_pos i
    have hb := β.step_pos i
    have h1 : min (α.θ i) (β.θ i) < α.θ (i + 1) := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h2 : min (α.θ i) (β.θ i) < β.θ (i + 1) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h3 : min (α.θ i) (β.θ i) < min (α.θ (i + 1)) (β.θ (i + 1)) := lt_min h1 h2
    linarith
  step_lt_pi i := by
    have ha := α.step_lt_pi i
    have hb := β.step_lt_pi i
    rcases le_total (α.θ i) (β.θ i) with h | h
    · rw [min_eq_left h]
      have : min (α.θ (i + 1)) (β.θ (i + 1)) ≤ α.θ (i + 1) := min_le_left _ _
      linarith
    · rw [min_eq_right h]
      have : min (α.θ (i + 1)) (β.θ (i + 1)) ≤ β.θ (i + 1) := min_le_right _ _
      linarith

def maxRow (α β : PreRow) : PreRow where
  θ i := max (α.θ i) (β.θ i)
  periodic i := by
    rw [α.periodic, β.periodic, max_add_add_right]
  step_pos i := by
    have ha := α.step_pos i
    have hb := β.step_pos i
    rcases le_total (α.θ i) (β.θ i) with h | h
    · rw [max_eq_right h]
      have : β.θ (i + 1) ≤ max (α.θ (i + 1)) (β.θ (i + 1)) := le_max_right _ _
      linarith
    · rw [max_eq_left h]
      have : α.θ (i + 1) ≤ max (α.θ (i + 1)) (β.θ (i + 1)) := le_max_left _ _
      linarith
  step_lt_pi i := by
    have ha := α.step_lt_pi i
    have hb := β.step_lt_pi i
    have h1 : α.θ (i + 1) < max (α.θ i) (β.θ i) + Real.pi := by
      have := le_max_left (α.θ i) (β.θ i); linarith
    have h2 : β.θ (i + 1) < max (α.θ i) (β.θ i) + Real.pi := by
      have := le_max_right (α.θ i) (β.θ i); linarith
    have h3 : max (α.θ (i + 1)) (β.θ (i + 1)) < max (α.θ i) (β.θ i) + Real.pi := max_lt h1 h2
    linarith

instance : PartialOrder PreRow where
  le α β := ∀ i : ℤ, α.θ i ≤ β.θ i
  le_refl α i := le_refl _
  le_trans α β γ h1 h2 i := le_trans (h1 i) (h2 i)
  le_antisymm _ _ h1 h2 := PreRow.ext (fun i => le_antisymm (h1 i) (h2 i))

instance : Lattice PreRow where
  inf := minRow
  sup := maxRow
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 i := le_min (h1 i) (h2 i)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 i := max_le (h1 i) (h2 i)

lemma PreRow.le_iff_fin4 {α β : PreRow} :
    α ≤ β ↔ ∀ i : Fin 4, α.θ (i : ℤ) ≤ β.θ (i : ℤ) := by
  constructor
  · intro h i; exact h (i : ℤ)
  · intro h k
    set r : ℤ := k % 4
    set q : ℤ := k / 4
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
    have hr4 : r < 4 := Int.emod_lt_of_pos k (by norm_num)
    have hk : k = r + 4 * q := (Int.emod_add_mul_ediv k 4).symm
    let i : Fin 4 := ⟨r.toNat, by omega⟩
    have hi : (i : ℤ) = r := by simp [i]; omega
    rw [hk, α.periodic_mul, β.periodic_mul, ← hi]
    linarith [h i]

lemma PreRow.lt_iff_fin4 {α β : PreRow} :
    α < β ↔ (∀ i : Fin 4, α.θ (i : ℤ) ≤ β.θ (i : ℤ)) ∧ ∃ i : Fin 4, α.θ (i : ℤ) < β.θ (i : ℤ) := by
  rw [lt_iff_le_and_ne, PreRow.le_iff_fin4]
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨hle, ?_⟩
    by_contra h
    push Not at h
    apply hne
    apply PreRow.ext_fin4
    intro i
    exact le_antisymm (hle i) (h i)
  · rintro ⟨hle, ⟨i, hi⟩⟩
    refine ⟨hle, ?_⟩
    intro heq
    rw [heq] at hi
    exact lt_irrefl _ hi

instance : TopologicalSpace PreRow :=
  TopologicalSpace.induced PreRow.toFin4 inferInstance

lemma PreRow.isInducing_toFin4 : Topology.IsInducing PreRow.toFin4 := ⟨rfl⟩

lemma PreRow.isEmbedding_toFin4 : Topology.IsEmbedding PreRow.toFin4 :=
  ⟨PreRow.isInducing_toFin4, PreRow.toFin4_injective⟩

instance : T2Space PreRow :=
  PreRow.isEmbedding_toFin4.t2Space

lemma PreRow.continuous_toFin4 : Continuous PreRow.toFin4 :=
  continuous_induced_dom

lemma PreRow.continuous_eval (i : ℤ) : Continuous (fun α : PreRow => α.θ i) := by
  set r : ℤ := i % 4
  set q : ℤ := i / 4
  have hr0 : 0 ≤ r := Int.emod_nonneg i (by norm_num)
  have hr4 : r < 4 := Int.emod_lt_of_pos i (by norm_num)
  have hi_eq : i = r + 4 * q := (Int.emod_add_mul_ediv i 4).symm
  let j : Fin 4 := ⟨r.toNat, by omega⟩
  have hj : (j : ℤ) = r := by simp [j]; omega
  have hfn : (fun α : PreRow => α.θ i) =
      fun α : PreRow => PreRow.toFin4 α j + (q : ℝ) * (2 * Real.pi) := by
    ext α
    rw [hi_eq, α.periodic_mul, ← hj]
    rfl
  rw [hfn]
  exact ((continuous_apply j).comp PreRow.continuous_toFin4).add continuous_const

def cyclicShiftRow (k : ℤ) (α : PreRow) : PreRow where
  θ i := α.θ (i + k)
  periodic i := by
    have h : i + 4 + k = (i + k) + 4 := by ring
    rw [h, α.periodic]
  step_pos i := by
    have h : i + 1 + k = (i + k) + 1 := by ring
    rw [h]; exact α.step_pos (i + k)
  step_lt_pi i := by
    have h : i + 1 + k = (i + k) + 1 := by ring
    rw [h]; exact α.step_lt_pi (i + k)

def shiftRow (α : PreRow) : PreRow := cyclicShiftRow 1 α

lemma lt_shiftRow (α : PreRow) : α < shiftRow α := by
  rw [PreRow.lt_iff_fin4]
  refine ⟨fun i => le_of_lt (by simp only [shiftRow, cyclicShiftRow]; linarith [α.step_pos (i : ℤ)]),
    ⟨0, ?_⟩⟩
  simp only [shiftRow, cyclicShiftRow]
  have h : ((0 : Fin 4) : ℤ) = 0 := rfl
  rw [h]
  linarith [α.step_pos 0]

noncomputable def addTwoPiRow (k : ℤ) (α : PreRow) : PreRow where
  θ i := α.θ i + (k : ℝ) * (2 * Real.pi)
  periodic i := by rw [α.periodic]; ring
  step_pos i := by linarith [α.step_pos i]
  step_lt_pi i := by linarith [α.step_lt_pi i]

noncomputable def replaceAngle (α : PreRow) (i : ℤ) (a' : ℝ)
    (h1 : α.θ (i - 1) < a') (h2 : a' < α.θ (i + 1))
    (h3 : a' - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - a' < Real.pi) : PreRow where
  θ j := if (j - i) % 4 = 0 then a' + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else α.θ j
  periodic j := by
    have hmod : (j + 4 - i) % 4 = (j - i) % 4 := by omega
    have hdiv : (j + 4 - i) / 4 = (j - i) / 4 + 1 := by omega
    by_cases hm : (j - i) % 4 = 0
    · simp only [hmod, hm, ↓reduceIte, hdiv]
      push_cast; ring
    · simp only [hmod, hm, ↓reduceIte]
      exact α.periodic j
  step_pos j := by
    have hcases : (j - i) % 4 = 0 ∨ (j - i) % 4 = 1 ∨ (j - i) % 4 = 2 ∨ (j - i) % 4 = 3 := by
      omega
    rcases hcases with hm | hm | hm | hm
    · have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      set q : ℤ := (j - i) / 4
      have hj1 : j + 1 = (i + 1) + 4 * q := by omega
      rw [hj1, α.periodic_mul]
      linarith
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      exact α.step_pos j
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      exact α.step_pos j
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 = 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      set q : ℤ := (j + 1 - i) / 4
      have hj : j = (i - 1) + 4 * q := by omega
      rw [hj, α.periodic_mul]
      linarith
  step_lt_pi j := by
    have hcases : (j - i) % 4 = 0 ∨ (j - i) % 4 = 1 ∨ (j - i) % 4 = 2 ∨ (j - i) % 4 = 3 := by
      omega
    rcases hcases with hm | hm | hm | hm
    · have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      set q : ℤ := (j - i) / 4
      have hj1 : j + 1 = (i + 1) + 4 * q := by omega
      rw [hj1, α.periodic_mul]
      linarith
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      exact α.step_lt_pi j
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 ≠ 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      exact α.step_lt_pi j
    · have hm0 : (j - i) % 4 ≠ 0 := by omega
      have hm1 : (j + 1 - i) % 4 = 0 := by omega
      simp only [hm0, hm1, ↓reduceIte]
      set q : ℤ := (j + 1 - i) / 4
      have hj : j = (i - 1) + 4 * q := by omega
      rw [hj, α.periodic_mul]
      linarith

lemma replaceAngle_self (α : PreRow) (i : ℤ) (a' : ℝ)
    (h1 : α.θ (i - 1) < a') (h2 : a' < α.θ (i + 1))
    (h3 : a' - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - a' < Real.pi) :
    (replaceAngle α i a' h1 h2 h3 h4).θ i = a' := by
  simp [replaceAngle]

lemma replaceAngle_ne_mod4 (α : PreRow) (i j : ℤ) (a' : ℝ)
    (h1 : α.θ (i - 1) < a') (h2 : a' < α.θ (i + 1))
    (h3 : a' - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - a' < Real.pi)
    (hmod : (j - i) % 4 ≠ 0) :
    (replaceAngle α i a' h1 h2 h3 h4).θ j = α.θ j := by
  simp only [replaceAngle, hmod, ↓reduceIte]

noncomputable def rowVert (K : Set Pt) (α : PreRow) (i : ℤ) : Pt :=
  interPt K (α.θ i) (α.θ (i + 1))

lemma rowVert_add_four (K : Set Pt) (α : PreRow) (i : ℤ) :
    rowVert K α (i + 4) = rowVert K α i := by
  unfold rowVert
  have h1 : i + 4 + 1 = (i + 1) + 4 := by ring
  rw [h1, α.periodic, α.periodic, interPt_add_two_pi_left, interPt_add_two_pi_right]

lemma rowVert_add_four_mul (K : Set Pt) (α : PreRow) (i k : ℤ) :
    rowVert K α (i + 4 * k) = rowVert K α i := by
  unfold rowVert
  have h1 : i + 4 * k + 1 = (i + 1) + 4 * k := by ring
  rw [h1, α.periodic_mul, α.periodic_mul,
    interPt_add_int_mul_two_pi_left, interPt_add_int_mul_two_pi_right]

noncomputable def midPt (K : Set Pt) (α : PreRow) (i : ℤ) : Pt :=
  (1 / 2 : ℝ) • (interPt K (α.θ (i - 1)) (α.θ i) + interPt K (α.θ i) (α.θ (i + 1)))

lemma midPt_add_four (K : Set Pt) (α : PreRow) (i : ℤ) :
    midPt K α (i + 4) = midPt K α i := by
  unfold midPt
  have h1 : i + 4 - 1 = (i - 1) + 4 := by ring
  have h2 : i + 4 + 1 = (i + 1) + 4 := by ring
  rw [h1, h2, α.periodic, α.periodic, α.periodic,
    interPt_add_two_pi_left, interPt_add_two_pi_right,
    interPt_add_two_pi_left, interPt_add_two_pi_right]

lemma midPt_mem_suppLine (K : Set Pt) (α : PreRow) (i : ℤ) :
    midPt K α i ∈ suppLine K (α.θ i) := by
  change dot2 (unitVec (α.θ i)) (midPt K α i) = suppFun K (unitVec (α.θ i))
  unfold midPt
  rw [dot2_smul_right, dot2_add_right]
  have hs1 : Real.sin (α.θ i - α.θ (i - 1)) ≠ 0 := by
    have := α.step_sin_ne_zero (i - 1)
    have h : i - 1 + 1 = i := by ring
    rwa [h] at this
  have hs2 : Real.sin (α.θ (i + 1) - α.θ i) ≠ 0 := α.step_sin_ne_zero i
  rw [dot2_unitVec_interPt_right K hs1, dot2_unitVec_interPt_left K hs2]
  ring

noncomputable def sideLen (K : Set Pt) (α : PreRow) (i : ℤ) : ℝ :=
  dot2 (tanVec (α.θ i)) (rowVert K α i - rowVert K α (i - 1))

lemma sideLen_eq (K : Set Pt) (α : PreRow) (i : ℤ) :
    sideLen K α i =
      dot2 (tanVec (α.θ i)) (interPt K (α.θ i) (α.θ (i + 1))) -
        dot2 (tanVec (α.θ i)) (interPt K (α.θ (i - 1)) (α.θ i)) := by
  unfold sideLen rowVert
  have h : i - 1 + 1 = i := by ring
  rw [h, dot2_sub_right]

lemma sideLen_nonneg {K : Set Pt} (hK : Body K) (α : PreRow) (i : ℤ) :
    0 ≤ sideLen K α i := by
  rw [sideLen_eq]
  have hle := interPt_tan_neg_le_pos hK (a := α.θ i) (b := α.θ (i - 1)) (c := α.θ (i + 1))
    (by linarith [α.prev_step_lt_pi i]) (by linarith [α.prev_step_pos i])
    (by linarith [α.step_pos i]) (by linarith [α.step_lt_pi i])
  linarith

lemma rowVert_mem_suppLine_left (K : Set Pt) (α : PreRow) (i : ℤ) :
    rowVert K α i ∈ suppLine K (α.θ i) :=
  interPt_mem_suppLine_left K (α.step_sin_ne_zero i)

lemma rowVert_prev_mem_suppLine (K : Set Pt) (α : PreRow) (i : ℤ) :
    rowVert K α (i - 1) ∈ suppLine K (α.θ i) := by
  unfold rowVert
  have h : i - 1 + 1 = i := by ring
  rw [h]
  exact interPt_mem_suppLine_right K (α.prev_step_sin_ne_zero i)

lemma rowVert_sub_prev_eq_sideLen_smul (K : Set Pt) (α : PreRow) (i : ℤ) :
    rowVert K α i - rowVert K α (i - 1) = sideLen K α i • tanVec (α.θ i) :=
  rl_sub_eq_tanVec_smul
    ((rowVert_prev_mem_suppLine K α i).trans (rowVert_mem_suppLine_left K α i).symm)

lemma midPt_tan_mono {K : Set Pt} (hK : Body K) {α β : PreRow} {i : ℤ}
    (heq : α.θ i = β.θ i) (hprev : α.θ (i - 1) ≤ β.θ (i - 1))
    (hnext : α.θ (i + 1) ≤ β.θ (i + 1)) :
    dot2 (tanVec (α.θ i)) (midPt K α i) ≤ dot2 (tanVec (α.θ i)) (midPt K β i) := by
  unfold midPt
  simp only [dot2_smul_right, dot2_add_right]
  have hL : dot2 (tanVec (α.θ i)) (interPt K (α.θ (i - 1)) (α.θ i)) ≤
      dot2 (tanVec (α.θ i)) (interPt K (β.θ (i - 1)) (β.θ i)) := by
    rw [← heq, interPt_symm K (α.θ i) (α.θ (i - 1)), interPt_symm K (α.θ i) (β.θ (i - 1))]
    have ha : α.θ (i - 1) = α.θ i + (α.θ (i - 1) - α.θ i) := by ring
    have hb : β.θ (i - 1) = α.θ i + (β.θ (i - 1) - α.θ i) := by ring
    rw [ha, hb]
    exact interPt_tan_mono_neg hK (α.θ i)
      (by linarith [α.prev_step_lt_pi i]) (by linarith) (by linarith [β.prev_step_pos i])
  have hR : dot2 (tanVec (α.θ i)) (interPt K (α.θ i) (α.θ (i + 1))) ≤
      dot2 (tanVec (α.θ i)) (interPt K (β.θ i) (β.θ (i + 1))) := by
    rw [← heq]
    have ha : α.θ (i + 1) = α.θ i + (α.θ (i + 1) - α.θ i) := by ring
    have hb : β.θ (i + 1) = α.θ i + (β.θ (i + 1) - α.θ i) := by ring
    rw [ha, hb]
    exact interPt_tan_mono_pos hK (α.θ i)
      (α.step_pos i) (by linarith) (by linarith [β.step_lt_pi i])
  linarith

noncomputable def doubleAreaRow (K : Set Pt) (α : PreRow) : ℝ :=
  ∑ i : Fin 4,
    det2 (interPt K (α.θ ((i : ℤ) - 1)) (α.θ (i : ℤ)))
      (interPt K (α.θ (i : ℤ)) (α.θ ((i : ℤ) + 1)))

def IsOptRow (K : Set Pt) (α : PreRow) : Prop :=
  doubleAreaRow K α = 2 * qVal K ∧ ∀ i : ℤ, midPt K α i ∈ K

lemma doubleAreaRow_eq_sum_rowVert (K : Set Pt) (α : PreRow) :
    doubleAreaRow K α =
      det2 (rowVert K α (-1)) (rowVert K α 0) +
      det2 (rowVert K α 0) (rowVert K α 1) +
      det2 (rowVert K α 1) (rowVert K α 2) +
      det2 (rowVert K α 2) (rowVert K α 3) := by
  unfold doubleAreaRow rowVert
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num

lemma doubleAreaRow_eq_sum_from (K : Set Pt) (α : PreRow) (m : ℤ) :
    doubleAreaRow K α =
      det2 (rowVert K α (m - 1)) (rowVert K α m) +
      det2 (rowVert K α m) (rowVert K α (m + 1)) +
      det2 (rowVert K α (m + 1)) (rowVert K α (m + 2)) +
      det2 (rowVert K α (m + 2)) (rowVert K α (m + 3)) := by
  rw [doubleAreaRow_eq_sum_rowVert]
  set r : ℤ := m % 4
  set q : ℤ := m / 4
  have hm : m = r + 4 * q := (Int.emod_add_mul_ediv m 4).symm
  have hshift : ∀ a : ℤ, rowVert K α (m + a) = rowVert K α (r + a) := by
    intro a
    have : m + a = (r + a) + 4 * q := by linarith
    rw [this, rowVert_add_four_mul]
  have hm1 : rowVert K α (m - 1) = rowVert K α (r - 1) := by
    simpa [sub_eq_add_neg] using hshift (-1)
  have hm0 : rowVert K α m = rowVert K α r := by simpa using hshift 0
  rw [hm1, hm0, hshift 1, hshift 2, hshift 3]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have h3 : rowVert K α 3 = rowVert K α (-1) := by
    have : (3 : ℤ) = (-1) + 4 := by norm_num
    rw [this, rowVert_add_four]
  have h4 : rowVert K α 4 = rowVert K α 0 := by
    have : (4 : ℤ) = 0 + 4 := by norm_num
    rw [this, rowVert_add_four]
  have h5 : rowVert K α 5 = rowVert K α 1 := by
    have : (5 : ℤ) = 1 + 4 := by norm_num
    rw [this, rowVert_add_four]
  have h6 : rowVert K α 6 = rowVert K α 2 := by
    have : (6 : ℤ) = 2 + 4 := by norm_num
    rw [this, rowVert_add_four]
  rcases hcases with hr | hr | hr | hr <;> rw [hr] <;> norm_num <;>
    simp only [h3, h4, h5, h6] <;> ring

lemma doubleAreaRow_cyclicShiftRow (K : Set Pt) (k : ℤ) (α : PreRow) :
    doubleAreaRow K (cyclicShiftRow k α) = doubleAreaRow K α := by
  rw [doubleAreaRow_eq_sum_from K (cyclicShiftRow k α) 0, doubleAreaRow_eq_sum_from K α k]
  have hrv : ∀ j : ℤ, rowVert K (cyclicShiftRow k α) j = rowVert K α (j + k) := by
    intro j
    dsimp only [rowVert, cyclicShiftRow]
    have : j + 1 + k = j + k + 1 := by ring
    rw [this]
  simp only [hrv]
  have h1 : (0 : ℤ) - 1 + k = k - 1 := by ring
  have h2 : (0 : ℤ) + k = k := by ring
  have h3 : (0 : ℤ) + 1 + k = k + 1 := by ring
  have h4 : (0 : ℤ) + 2 + k = k + 2 := by ring
  have h5 : (0 : ℤ) + 3 + k = k + 3 := by ring
  rw [h1, h2, h3, h4, h5]

lemma doubleAreaRow_shiftRow (K : Set Pt) (α : PreRow) :
    doubleAreaRow K (shiftRow α) = doubleAreaRow K α :=
  doubleAreaRow_cyclicShiftRow K 1 α

lemma midPt_cyclicShiftRow (K : Set Pt) (k : ℤ) (α : PreRow) (i : ℤ) :
    midPt K (cyclicShiftRow k α) i = midPt K α (i + k) := by
  dsimp only [midPt, cyclicShiftRow]
  have h1 : i - 1 + k = i + k - 1 := by ring
  have h2 : i + 1 + k = i + k + 1 := by ring
  rw [h1, h2]

lemma isOptRow_cyclicShiftRow {K : Set Pt} {α : PreRow} (k : ℤ) (h : IsOptRow K α) :
    IsOptRow K (cyclicShiftRow k α) :=
  ⟨by rw [doubleAreaRow_cyclicShiftRow]; exact h.1,
   fun i => by rw [midPt_cyclicShiftRow]; exact h.2 (i + k)⟩

lemma isOptRow_shiftRow {K : Set Pt} {α : PreRow} (h : IsOptRow K α) :
    IsOptRow K (shiftRow α) :=
  isOptRow_cyclicShiftRow 1 h

lemma doubleAreaRow_addTwoPiRow (K : Set Pt) (k : ℤ) (α : PreRow) :
    doubleAreaRow K (addTwoPiRow k α) = doubleAreaRow K α := by
  unfold doubleAreaRow addTwoPiRow
  apply Finset.sum_congr rfl
  intro i _
  simp only [interPt_add_int_mul_two_pi_left, interPt_add_int_mul_two_pi_right]

lemma midPt_addTwoPiRow (K : Set Pt) (k : ℤ) (α : PreRow) (i : ℤ) :
    midPt K (addTwoPiRow k α) i = midPt K α i := by
  unfold midPt addTwoPiRow
  simp only [interPt_add_int_mul_two_pi_left, interPt_add_int_mul_two_pi_right]

lemma isOptRow_addTwoPiRow {K : Set Pt} {α : PreRow} (k : ℤ) (h : IsOptRow K α) :
    IsOptRow K (addTwoPiRow k α) :=
  ⟨by rw [doubleAreaRow_addTwoPiRow]; exact h.1,
   fun i => by rw [midPt_addTwoPiRow]; exact h.2 i⟩

lemma doubleAreaRow_eq_sum_sideLen_dist (K : Set Pt) (α : PreRow) (x₀ : Pt) :
    doubleAreaRow K α =
      ∑ i : Fin 4,
        (suppFun K (unitVec (α.θ (i : ℤ))) - dot2 (unitVec (α.θ (i : ℤ))) x₀) *
          sideLen K α (i : ℤ) := by
  have hshift : doubleAreaRow K α =
      ∑ i : Fin 4,
        det2 (rowVert K α ((i : ℤ) - 1) - x₀) (rowVert K α (i : ℤ) - x₀) := by
    rw [doubleAreaRow_eq_sum_rowVert, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
    have h3 : rowVert K α 3 = rowVert K α (-1) := by
      have : (3 : ℤ) = (-1) + 4 := by norm_num
      rw [this, rowVert_add_four]
    rw [h3]
    unfold det2; simp; ring
  rw [hshift]
  apply Finset.sum_congr rfl
  intro i _
  have hdiff : rowVert K α (i : ℤ) - x₀ =
      (rowVert K α ((i : ℤ) - 1) - x₀) + (rowVert K α (i : ℤ) - rowVert K α ((i : ℤ) - 1)) := by
    abel
  rw [hdiff, det2_add_right, det2_self, zero_add, rowVert_sub_prev_eq_sideLen_smul,
    det2_smul_right, rl_det2_tanVec_right, dot2_sub_right]
  have hv : dot2 (unitVec (α.θ (i : ℤ))) (rowVert K α ((i : ℤ) - 1)) =
      suppFun K (unitVec (α.θ (i : ℤ))) :=
    rowVert_prev_mem_suppLine K α (i : ℤ)
  rw [hv]; ring

lemma continuous_rowVert {K : Set Pt} (hK : Body K) (i : ℤ) :
    Continuous (fun α : PreRow => rowVert K α i) := by
  have hpair : Continuous (fun α : PreRow => (α.θ i, α.θ (i + 1))) :=
    (PreRow.continuous_eval i).prodMk (PreRow.continuous_eval (i + 1))
  change Continuous ((fun p : ℝ × ℝ => interPt K p.1 p.2) ∘ fun α : PreRow => (α.θ i, α.θ (i + 1)))
  exact (continuousOn_interPt hK).comp_continuous hpair (fun α => α.step_sin_ne_zero i)

lemma continuous_midPt {K : Set Pt} (hK : Body K) (i : ℤ) :
    Continuous (fun α : PreRow => midPt K α i) := by
  have h1 : (fun α : PreRow => midPt K α i) =
      fun α : PreRow => (1 / 2 : ℝ) • (rowVert K α (i - 1) + rowVert K α i) := by
    funext α
    unfold midPt rowVert
    have h : i - 1 + 1 = i := by ring
    rw [h]
  rw [h1]
  exact ((continuous_rowVert hK (i - 1)).add (continuous_rowVert hK i)).const_smul (1 / 2 : ℝ)

lemma continuous_doubleAreaRow {K : Set Pt} (hK : Body K) :
    Continuous (fun α : PreRow => doubleAreaRow K α) := by
  have hdet : Continuous (fun p : Pt × Pt => det2 p.1 p.2) := by
    unfold det2; fun_prop
  have hfn : (fun α : PreRow => doubleAreaRow K α) =
      fun α : PreRow =>
        det2 (rowVert K α (-1)) (rowVert K α 0) +
        det2 (rowVert K α 0) (rowVert K α 1) +
        det2 (rowVert K α 1) (rowVert K α 2) +
        det2 (rowVert K α 2) (rowVert K α 3) := by
    ext α; exact doubleAreaRow_eq_sum_rowVert K α
  rw [hfn]
  have hc : ∀ j : ℤ, Continuous (fun α : PreRow => det2 (rowVert K α j) (rowVert K α (j + 1))) :=
    fun j => hdet.comp ((continuous_rowVert hK j).prodMk (continuous_rowVert hK (j + 1)))
  exact (((hc (-1)).add (hc 0)).add (hc 1)).add (hc 2)

lemma collinear_det2_add {a : ℝ} {A B C : Pt}
    (hAB : dot2 (unitVec a) A = dot2 (unitVec a) B)
    (hAC : dot2 (unitVec a) A = dot2 (unitVec a) C) :
    det2 A B + det2 B C = det2 A C := by
  have h1 : B - A = dot2 (tanVec a) (B - A) • tanVec a := rl_sub_eq_tanVec_smul hAB
  have h2 : C - A = dot2 (tanVec a) (C - A) • tanVec a := rl_sub_eq_tanVec_smul hAC
  have hzero : det2 (B - A) (C - A) = 0 := by
    rw [h1, h2, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have halg : det2 (B - A) (C - A) = det2 A B + det2 B C - det2 A C := by
    unfold det2; simp; ring
  linarith

/-- Corner functional `F(a, b) = [P_a, Z_{a,b}] + [Z_{a,b}, P_b]`. -/
noncomputable def cornerF (K : Set Pt) (P : ℝ → Pt) (a b : ℝ) : ℝ :=
  det2 (P a) (interPt K a b) + det2 (interPt K a b) (P b)

/-- Canonical `2π`-periodic point on `suppLine K a`. -/
noncomputable def stdLinePt (K : Set Pt) (a : ℝ) : Pt :=
  suppFun K (unitVec a) • unitVec a

lemma stdLinePt_mem_suppLine (K : Set Pt) (a : ℝ) :
    stdLinePt K a ∈ suppLine K a := by
  change dot2 (unitVec a) (suppFun K (unitVec a) • unitVec a) = suppFun K (unitVec a)
  rw [dot2_smul_right, unitVec_dot_self, mul_one]

lemma stdLinePt_add_two_pi (K : Set Pt) (a : ℝ) :
    stdLinePt K (a + 2 * Real.pi) = stdLinePt K a := by
  unfold stdLinePt
  rw [rl_unitVec_add_two_pi]

lemma doubleAreaRow_eq_sum_cornerF (K : Set Pt) (P : ℝ → Pt)
    (hP_per : ∀ a : ℝ, P (a + 2 * Real.pi) = P a)
    (hP_mem : ∀ a : ℝ, P a ∈ suppLine K a)
    (α : PreRow) :
    doubleAreaRow K α = ∑ i : Fin 4, cornerF K P (α.θ (i : ℤ)) (α.θ ((i : ℤ) + 1)) := by
  rw [doubleAreaRow_eq_sum_rowVert, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, cornerF]
  norm_num
  have hP4 : P (α.θ 4) = P (α.θ 0) := by
    have : (4 : ℤ) = 0 + 4 := by norm_num
    rw [this, α.periodic, hP_per]
  have hZ3 : rowVert K α (-1) = interPt K (α.θ 3) (α.θ 4) := by
    have h1 : (-1 : ℤ) + 4 = 3 := by norm_num
    have h2 : (0 : ℤ) + 4 = 4 := by norm_num
    have := rowVert_add_four K α (-1)
    rw [h1] at this
    rw [← this]
    rfl
  rw [hP4, hZ3]
  have hc : ∀ j : ℤ,
      det2 (rowVert K α (j - 1)) (P (α.θ j)) + det2 (P (α.θ j)) (rowVert K α j) =
        det2 (rowVert K α (j - 1)) (rowVert K α j) := by
    intro j
    have hL : dot2 (unitVec (α.θ j)) (rowVert K α (j - 1)) = suppFun K (unitVec (α.θ j)) :=
      rowVert_prev_mem_suppLine K α j
    have hM : dot2 (unitVec (α.θ j)) (P (α.θ j)) = suppFun K (unitVec (α.θ j)) := hP_mem (α.θ j)
    have hR : dot2 (unitVec (α.θ j)) (rowVert K α j) = suppFun K (unitVec (α.θ j)) :=
      rowVert_mem_suppLine_left K α j
    exact collinear_det2_add (hL.trans hM.symm) (hL.trans hR.symm)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  norm_num at h0 h1 h2 h3
  rw [hZ3] at h0
  unfold rowVert at h0 h1 h2 h3 ⊢
  norm_num at h0 h1 h2 h3 ⊢
  linarith

/-- Exact shoelace change when replacing a single angle `α.θ i` by `a'`. -/
lemma doubleAreaRow_replaceAngle_sub (K : Set Pt) (α : PreRow) (i : ℤ) (a' : ℝ)
    (h1 : α.θ (i - 1) < a') (h2 : a' < α.θ (i + 1))
    (h3 : a' - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - a' < Real.pi) :
    let α' := replaceAngle α i a' h1 h2 h3 h4
    let p := interPt K (α.θ (i - 1)) (α.θ i)
    let z := interPt K (α.θ i) (α.θ (i + 1))
    let P := interPt K (α.θ (i - 1)) a'
    let Z := interPt K a' (α.θ (i + 1))
    doubleAreaRow K α' - doubleAreaRow K α =
      det2 (P - p) (Z - z) - 2 * det2 (z - p) ((1 / 2 : ℝ) • (P + Z) - p) := by
  intro α' p z P Z
  rw [doubleAreaRow_eq_sum_from K α' (i + 1), doubleAreaRow_eq_sum_from K α (i + 1)]
  have hθ_m1 : α'.θ (i - 1) = α.θ (i - 1) := replaceAngle_ne_mod4 α i (i - 1) a' h1 h2 h3 h4 (by omega)
  have hθ_0 : α'.θ i = a' := replaceAngle_self α i a' h1 h2 h3 h4
  have hθ_1 : α'.θ (i + 1) = α.θ (i + 1) := replaceAngle_ne_mod4 α i (i + 1) a' h1 h2 h3 h4 (by omega)
  have hθ_2 : α'.θ (i + 2) = α.θ (i + 2) := replaceAngle_ne_mod4 α i (i + 2) a' h1 h2 h3 h4 (by omega)
  have hθ_3 : α'.θ (i + 3) = α.θ (i + 3) := replaceAngle_ne_mod4 α i (i + 3) a' h1 h2 h3 h4 (by omega)
  have hθ_4 : α'.θ (i + 4) = a' + 2 * Real.pi := by
    rw [α'.periodic, hθ_0]
  have hV_i : rowVert K α i = z := rfl
  have hV'_i : rowVert K α' i = Z := by
    unfold rowVert; rw [hθ_0, hθ_1]
  have hV_1 : rowVert K α' (i + 1) = rowVert K α (i + 1) := by
    unfold rowVert
    have : i + 1 + 1 = i + 2 := by ring
    rw [this, hθ_1, hθ_2]
  have hV_2 : rowVert K α' (i + 2) = rowVert K α (i + 2) := by
    unfold rowVert
    have : i + 2 + 1 = i + 3 := by ring
    rw [this, hθ_2, hθ_3]
  have hV_3 : rowVert K α (i + 3) = p := by
    have h : i + 3 = (i - 1) + 4 := by ring
    rw [h, rowVert_add_four]
    unfold rowVert
    have h' : i - 1 + 1 = i := by ring
    rw [h']
  have hV'_3 : rowVert K α' (i + 3) = P := by
    have h : i + 3 = (i - 1) + 4 := by ring
    rw [h, rowVert_add_four]
    unfold rowVert
    have h' : i - 1 + 1 = i := by ring
    rw [h', hθ_m1, hθ_0]
  have hcol_v : det2 Z (rowVert K α (i + 1)) = det2 Z z + det2 z (rowVert K α (i + 1)) := by
    have hs1 : Real.sin (α.θ (i + 1) - a') ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) h4)
    have hs2 : Real.sin (α.θ (i + 1) - α.θ i) ≠ 0 := α.step_sin_ne_zero i
    have hZ : dot2 (unitVec (α.θ (i + 1))) Z = suppFun K (unitVec (α.θ (i + 1))) :=
      dot2_unitVec_interPt_right K hs1
    have hz : dot2 (unitVec (α.θ (i + 1))) z = suppFun K (unitVec (α.θ (i + 1))) :=
      dot2_unitVec_interPt_right K hs2
    have hW : dot2 (unitVec (α.θ (i + 1))) (rowVert K α (i + 1)) =
        suppFun K (unitVec (α.θ (i + 1))) :=
      rowVert_mem_suppLine_left K α (i + 1)
    exact (collinear_det2_add (hZ.trans hz.symm) (hZ.trans hW.symm)).symm
  have hcol_u : det2 (rowVert K α (i + 2)) P = det2 (rowVert K α (i + 2)) p + det2 p P := by
    have hs1 : Real.sin (a' - α.θ (i - 1)) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) h3)
    have hs2 : Real.sin (α.θ i - α.θ (i - 1)) ≠ 0 := α.prev_step_sin_ne_zero i
    have hW : dot2 (unitVec (α.θ (i - 1))) (rowVert K α (i + 2)) =
        suppFun K (unitVec (α.θ (i - 1))) := by
      have hW' : rowVert K α ((i + 3) - 1) ∈ suppLine K (α.θ (i + 3)) :=
        rowVert_prev_mem_suppLine K α (i + 3)
      have h23 : i + 3 - 1 = i + 2 := by ring
      have h3m1 : α.θ (i + 3) = α.θ (i - 1) + 2 * Real.pi := by
        have : i + 3 = (i - 1) + 4 := by ring
        rw [this, α.periodic]
      rw [h23, h3m1] at hW'
      change dot2 (unitVec (α.θ (i - 1) + 2 * Real.pi)) (rowVert K α (i + 2)) =
        suppFun K (unitVec (α.θ (i - 1) + 2 * Real.pi)) at hW'
      rwa [rl_unitVec_add_two_pi] at hW'
    have hp : dot2 (unitVec (α.θ (i - 1))) p = suppFun K (unitVec (α.θ (i - 1))) :=
      dot2_unitVec_interPt_left K hs2
    have hP : dot2 (unitVec (α.θ (i - 1))) P = suppFun K (unitVec (α.θ (i - 1))) :=
      dot2_unitVec_interPt_left K hs1
    exact (collinear_det2_add (hW.trans hp.symm) (hW.trans hP.symm)).symm
  have hV_4 : rowVert K α (i + 1 + 3) = rowVert K α i := by
    have : i + 1 + 3 = i + 4 := by ring
    rw [this, rowVert_add_four]
  have hV'_4 : rowVert K α' (i + 1 + 3) = rowVert K α' i := by
    have : i + 1 + 3 = i + 4 := by ring
    rw [this, rowVert_add_four]
  have hsub1 : i + 1 - 1 = i := by ring
  have hsub2 : i + 1 + 1 = i + 2 := by ring
  have hsub3 : i + 1 + 2 = i + 3 := by ring
  rw [hsub1, hsub2, hsub3, hV_4, hV'_4, hV_i, hV'_i, hV_1, hV_2, hV_3, hV'_3, hcol_v, hcol_u]
  have halg :
      det2 p P + det2 P Z + det2 Z z - det2 p z =
        det2 (P - p) (Z - z) - 2 * det2 (z - p) ((1 / 2 : ℝ) • (P + Z) - p) := by
    unfold det2; simp; ring
  linarith

/-- One-sided support-line tangential limit upper bound as `ε → 0⁺`. -/
lemma exists_small_pos_tan_upper {K : Set Pt} (hK : Body K) (a x_max δ : ℝ)
    (hxmax : ∀ X ∈ K, X ∈ suppLine K a → dot2 (tanVec a) X ≤ x_max)
    (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < Real.pi / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        dot2 (tanVec a) (interPt K a (a + ε)) ≤ x_max + δ := by
  set K_bad : Set Pt := { X ∈ K | x_max + δ ≤ dot2 (tanVec a) X }
  have hK_bad_comp : IsCompact K_bad :=
    hK.compact.inter_right (isClosed_le continuous_const (rl_continuous_dot2_right (tanVec a)))
  by_cases hne : K_bad.Nonempty
  · obtain ⟨X₀, hX₀bad, hmin⟩ := hK_bad_comp.exists_isMinOn hne
      (continuous_const.sub (rl_continuous_dot2_right (unitVec a))).continuousOn
    set η : ℝ := suppFun K (unitVec a) - dot2 (unitVec a) X₀
    have hη_pos : 0 < η := by
      have hle := rl_dot2_le_suppFun hK (unitVec a) hX₀bad.1
      by_contra h
      push Not at h
      have heq : dot2 (unitVec a) X₀ = suppFun K (unitVec a) := by linarith
      have hle_max := hxmax X₀ hX₀bad.1 heq
      linarith [hX₀bad.2]
    obtain ⟨M_pt, _, hM_max⟩ := hK.compact.exists_isMaxOn (rl_body_nonempty hK)
      (rl_continuous_dot2_right (tanVec a)).continuousOn
    set M : ℝ := dot2 (tanVec a) M_pt
    set C : ℝ := max ((M - x_max) / η + 1) 1
    have hC_pos : 0 < C := by positivity
    set ε₀ : ℝ := min (Real.pi / 4) (1 / (2 * C))
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    refine ⟨ε₀, hε₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]), ?_⟩
    intro ε hε0 hε1
    have hε_pi4 : ε < Real.pi / 4 := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_C : ε < 1 / (2 * C) := lt_of_lt_of_le hε1 (min_le_right _ _)
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin ε ≤ ε := le_of_lt (Real.sin_lt hε0)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ε := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hε0) (by linarith [Real.pi_pos])
        (le_of_lt (lt_trans hε_pi4 (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 3)))
      rw [Real.cos_pi_div_three] at h1
      exact h1
    have hcot_ge : C ≤ Real.cos ε / Real.sin ε := by
      rw [le_div_iff₀ hsin_pos]
      have h1 : C * Real.sin ε ≤ C * ε := mul_le_mul_of_nonneg_left hsin_le (le_of_lt hC_pos)
      have h2 : C * ε < 1 / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hε_C
        linarith
      linarith
    obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + ε)
    rw [dot2_tanVec_interPt_add_eq_at_support K a (ne_of_gt hsin_pos) hXsupp]
    by_cases hbad : X ∈ K_bad
    · have hη_le : η ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := hmin hbad
      have hMX : dot2 (tanVec a) X ≤ M := hM_max hXK
      have hC_ge : (M - x_max) / η + 1 ≤ C := le_max_left _ _
      have hprod : M - x_max ≤ η * C := by
        have := (div_le_iff₀ hη_pos).mp (by linarith : (M - x_max) / η ≤ C)
        linarith
      have hprod2 : η * C ≤ (suppFun K (unitVec a) - dot2 (unitVec a) X) *
          (Real.cos ε / Real.sin ε) :=
        mul_le_mul hη_le hcot_ge (le_of_lt hC_pos) (le_trans (le_of_lt hη_pos) hη_le)
      linarith
    · have hlt : dot2 (tanVec a) X < x_max + δ := by
        by_contra h; push Not at h; exact hbad ⟨hXK, h⟩
      have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
        linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
      have hcot_nonneg : 0 ≤ Real.cos ε / Real.sin ε := le_trans (le_of_lt hC_pos) hcot_ge
      nlinarith
  · refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
    intro ε hε0 hε1
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hcos_nonneg : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + ε)
    rw [dot2_tanVec_interPt_add_eq_at_support K a (ne_of_gt hsin_pos) hXsupp]
    have hlt : dot2 (tanVec a) X < x_max + δ := by
      by_contra h; push Not at h; exact hne ⟨X, hXK, h⟩
    have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
      linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
    have hcot_nonneg : 0 ≤ Real.cos ε / Real.sin ε := div_nonneg hcos_nonneg (le_of_lt hsin_pos)
    nlinarith

/-- One-sided support-line tangential limit lower bound as `ε → 0⁺` in the negative direction. -/
lemma exists_small_neg_tan_lower {K : Set Pt} (hK : Body K) (a x_min δ : ℝ)
    (hxmin : ∀ X ∈ K, X ∈ suppLine K a → x_min ≤ dot2 (tanVec a) X)
    (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < Real.pi / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        x_min - δ ≤ dot2 (tanVec a) (interPt K a (a - ε)) := by
  set K_bad : Set Pt := { X ∈ K | dot2 (tanVec a) X ≤ x_min - δ }
  have hK_bad_comp : IsCompact K_bad :=
    hK.compact.inter_right (isClosed_le (rl_continuous_dot2_right (tanVec a)) continuous_const)
  by_cases hne : K_bad.Nonempty
  · obtain ⟨X₀, hX₀bad, hmin⟩ := hK_bad_comp.exists_isMinOn hne
      (continuous_const.sub (rl_continuous_dot2_right (unitVec a))).continuousOn
    set η : ℝ := suppFun K (unitVec a) - dot2 (unitVec a) X₀
    have hη_pos : 0 < η := by
      have hle := rl_dot2_le_suppFun hK (unitVec a) hX₀bad.1
      by_contra h
      push Not at h
      have heq : dot2 (unitVec a) X₀ = suppFun K (unitVec a) := by linarith
      have hge_min := hxmin X₀ hX₀bad.1 heq
      linarith [hX₀bad.2]
    obtain ⟨m_pt, _, hm_min⟩ := hK.compact.exists_isMinOn (rl_body_nonempty hK)
      (rl_continuous_dot2_right (tanVec a)).continuousOn
    set m : ℝ := dot2 (tanVec a) m_pt
    set C : ℝ := max ((x_min - m) / η + 1) 1
    have hC_pos : 0 < C := by positivity
    set ε₀ : ℝ := min (Real.pi / 4) (1 / (2 * C))
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    refine ⟨ε₀, hε₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]), ?_⟩
    intro ε hε0 hε1
    have hε_pi4 : ε < Real.pi / 4 := lt_of_lt_of_le hε1 (min_le_left _ _)
    have hε_C : ε < 1 / (2 * C) := lt_of_lt_of_le hε1 (min_le_right _ _)
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hsin_le : Real.sin ε ≤ ε := le_of_lt (Real.sin_lt hε0)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ε := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hε0) (by linarith [Real.pi_pos])
        (le_of_lt (lt_trans hε_pi4 (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 3)))
      rw [Real.cos_pi_div_three] at h1
      exact h1
    have hcot_ge : C ≤ Real.cos ε / Real.sin ε := by
      rw [le_div_iff₀ hsin_pos]
      have h1 : C * Real.sin ε ≤ C * ε := mul_le_mul_of_nonneg_left hsin_le (le_of_lt hC_pos)
      have h2 : C * ε < 1 / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hε_C
        linarith
      linarith
    have hsub_eq : a - ε = a + (-ε) := by ring
    rw [hsub_eq]
    obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + (-ε))
    have hsin_neg_ne : Real.sin (-ε) ≠ 0 := by rw [Real.sin_neg]; linarith
    rw [dot2_tanVec_interPt_add_eq_at_support K a hsin_neg_ne hXsupp]
    have hcot_neg : Real.cos (-ε) / Real.sin (-ε) = -(Real.cos ε / Real.sin ε) := by
      rw [Real.cos_neg, Real.sin_neg, div_neg]
    rw [hcot_neg]
    by_cases hbad : X ∈ K_bad
    · have hη_le : η ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := hmin hbad
      have hmX : m ≤ dot2 (tanVec a) X := hm_min hXK
      have hC_ge : (x_min - m) / η + 1 ≤ C := le_max_left _ _
      have hprod : x_min - m ≤ η * C := by
        have := (div_le_iff₀ hη_pos).mp (by linarith : (x_min - m) / η ≤ C)
        linarith
      have hprod2 : η * C ≤ (suppFun K (unitVec a) - dot2 (unitVec a) X) *
          (Real.cos ε / Real.sin ε) :=
        mul_le_mul hη_le hcot_ge (le_of_lt hC_pos) (le_trans (le_of_lt hη_pos) hη_le)
      linarith
    · have hgt : x_min - δ < dot2 (tanVec a) X := by
        by_contra h; push Not at h; exact hbad ⟨hXK, h⟩
      have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
        linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
      have hcot_nonneg : 0 ≤ Real.cos ε / Real.sin ε := le_trans (le_of_lt hC_pos) hcot_ge
      nlinarith
  · refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
    intro ε hε0 hε1
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hcos_nonneg : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsub_eq : a - ε = a + (-ε) := by ring
    rw [hsub_eq]
    obtain ⟨X, hXK, hXsupp⟩ := rl_exists_mem_suppLine hK (a + (-ε))
    have hsin_neg_ne : Real.sin (-ε) ≠ 0 := by rw [Real.sin_neg]; linarith
    rw [dot2_tanVec_interPt_add_eq_at_support K a hsin_neg_ne hXsupp]
    have hcot_neg : Real.cos (-ε) / Real.sin (-ε) = -(Real.cos ε / Real.sin ε) := by
      rw [Real.cos_neg, Real.sin_neg, div_neg]
    rw [hcot_neg]
    have hgt : x_min - δ < dot2 (tanVec a) X := by
      by_contra h; push Not at h; exact hne ⟨X, hXK, h⟩
    have hmargin : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) X := by
      linarith [rl_dot2_le_suppFun hK (unitVec a) hXK]
    have hcot_nonneg : 0 ≤ Real.cos ε / Real.sin ε := div_nonneg hcos_nonneg (le_of_lt hsin_pos)
    nlinarith

private lemma pert_shift_bounds {K : Set Pt} {a u v sgn ε C₁ C₂ : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hs_au : 0 < Real.sin (a - u)) (hs_va : 0 < Real.sin (v - a))
    (hs_au' : Real.sin (a - u) / 2 ≤ Real.sin (a + sgn * ε - u))
    (hs_va' : Real.sin (v - a) / 2 ≤ Real.sin (v - (a + sgn * ε)))
    (hsin_ε : 0 < Real.sin ε)
    (hq1 : |dot2 (tanVec a) (interPt K a (a + sgn * ε)) - dot2 (tanVec a) (interPt K u a)| ≤ C₁)
    (hq2 : |dot2 (tanVec a) (interPt K a (a + sgn * ε)) - dot2 (tanVec a) (interPt K a v)| ≤ C₂) :
    let p := interPt K u a
    let z := interPt K a v
    let P := interPt K u (a + sgn * ε)
    let Z := interPt K (a + sgn * ε) v
    let Ku := 2 * C₁ / Real.sin (a - u)
    let Kv := 2 * C₂ / Real.sin (v - a)
    det2 (P - p) (Z - z) ≤ Ku * Kv * (Real.sin ε) ^ 2 ∧
    |dot2 (tanVec a) ((1 / 2 : ℝ) • (P + Z)) - dot2 (tanVec a) ((1 / 2 : ℝ) • (p + z))| ≤
      (Ku + Kv) * Real.sin ε / 2 := by
  intro p z P Z Ku Kv
  have hs_au'_pos : 0 < Real.sin (a + sgn * ε - u) := by linarith only [hs_au, hs_au']
  have hs_va'_pos : 0 < Real.sin (v - (a + sgn * ε)) := by linarith only [hs_va, hs_va']
  have hcos_sgn : Real.cos (sgn * ε) = Real.cos ε := by
    rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
  have hsin_sgn : Real.sin (sgn * ε) = sgn * Real.sin ε := by
    rcases hsgn with rfl | rfl <;> simp [Real.sin_neg]
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsin_sgn_ne : Real.sin (sgn * ε) ≠ 0 := by
    rw [hsin_sgn]
    rcases hsgn with rfl | rfl <;> linarith only [hsin_ε]
  have hp_a : dot2 (unitVec a) p = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_right K (ne_of_gt hs_au)
  have hz_a : dot2 (unitVec a) z = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_left K (ne_of_gt hs_va)
  have hP_u : dot2 (unitVec u) P = suppFun K (unitVec u) :=
    dot2_unitVec_interPt_left K (ne_of_gt hs_au'_pos)
  have hp_u : dot2 (unitVec u) p = suppFun K (unitVec u) :=
    dot2_unitVec_interPt_left K (ne_of_gt hs_au)
  have hZ_v : dot2 (unitVec v) Z = suppFun K (unitVec v) :=
    dot2_unitVec_interPt_right K (ne_of_gt hs_va'_pos)
  have hz_v : dot2 (unitVec v) z = suppFun K (unitVec v) :=
    dot2_unitVec_interPt_right K (ne_of_gt hs_va)
  set u_s : ℝ := dot2 (tanVec u) (P - p)
  set v_s : ℝ := dot2 (tanVec v) (Z - z)
  have hPp : P - p = u_s • tanVec u := rl_sub_eq_tanVec_smul (hp_u.trans hP_u.symm)
  have hZz : Z - z = v_s • tanVec v := rl_sub_eq_tanVec_smul (hz_v.trans hZ_v.symm)
  set q_ε : ℝ := dot2 (tanVec a) (interPt K a (a + sgn * ε))
  have hq_eq : suppFun K (unitVec (a + sgn * ε)) - suppFun K (unitVec a) * Real.cos ε =
      sgn * q_ε * Real.sin ε := by
    have h := dot2_tanVec_interPt_add K a (sgn * ε)
    have h1 : q_ε * Real.sin (sgn * ε) =
        suppFun K (unitVec (a + sgn * ε)) - suppFun K (unitVec a) * Real.cos (sgn * ε) := by
      have := congrArg (· * Real.sin (sgn * ε)) h
      simpa [q_ε, div_mul_cancel₀ _ hsin_sgn_ne] using this
    rw [hcos_sgn, hsin_sgn] at h1
    linarith only [h1]
  have hPp_dot : u_s * Real.sin (a + sgn * ε - u) = sgn * (q_ε - dot2 (tanVec a) p) * Real.sin ε := by
    have h1 : dot2 (unitVec (a + sgn * ε)) (P - p) = u_s * Real.sin (a + sgn * ε - u) := by
      rw [hPp, dot2_smul_right, dot2_comm, rl_dot2_tanVec_unitVec_diff]
    have h2 : dot2 (unitVec (a + sgn * ε)) P = suppFun K (unitVec (a + sgn * ε)) :=
      dot2_unitVec_interPt_right K (ne_of_gt hs_au'_pos)
    have h3 : dot2 (unitVec (a + sgn * ε)) p =
        Real.cos ε * suppFun K (unitVec a) + sgn * Real.sin ε * dot2 (tanVec a) p := by
      rw [rl_dot2_unitVec_add, hcos_sgn, hsin_sgn, hp_a]
    rw [dot2_sub_right, h2, h3] at h1
    linarith only [h1, hq_eq]
  have hZz_dot : v_s * (-Real.sin (v - (a + sgn * ε))) =
      sgn * (q_ε - dot2 (tanVec a) z) * Real.sin ε := by
    have h1 : dot2 (unitVec (a + sgn * ε)) (Z - z) = v_s * (-Real.sin (v - (a + sgn * ε))) := by
      rw [hZz, dot2_smul_right, dot2_comm, rl_dot2_tanVec_unitVec_diff]
      have : Real.sin (a + sgn * ε - v) = -Real.sin (v - (a + sgn * ε)) := by
        rw [← Real.sin_neg]; ring_nf
      rw [this]
    have h2 : dot2 (unitVec (a + sgn * ε)) Z = suppFun K (unitVec (a + sgn * ε)) :=
      dot2_unitVec_interPt_left K (ne_of_gt hs_va'_pos)
    have h3 : dot2 (unitVec (a + sgn * ε)) z =
        Real.cos ε * suppFun K (unitVec a) + sgn * Real.sin ε * dot2 (tanVec a) z := by
      rw [rl_dot2_unitVec_add, hcos_sgn, hsin_sgn, hz_a]
    rw [dot2_sub_right, h2, h3] at h1
    linarith only [h1, hq_eq]
  have hu_abs : |u_s| ≤ Ku * Real.sin ε := by
    have h1 : |u_s| * Real.sin (a + sgn * ε - u) = |q_ε - dot2 (tanVec a) p| * Real.sin ε := by
      have := congrArg abs hPp_dot
      rw [abs_mul, abs_mul, abs_mul, habs_sgn, one_mul,
        abs_of_pos hs_au'_pos, abs_of_pos hsin_ε] at this
      exact this
    have h2 : |u_s| * (Real.sin (a - u) / 2) ≤ C₁ * Real.sin ε := by
      have ha : |u_s| * (Real.sin (a - u) / 2) ≤ |u_s| * Real.sin (a + sgn * ε - u) :=
        mul_le_mul_of_nonneg_left hs_au' (abs_nonneg _)
      have hb : |q_ε - dot2 (tanVec a) p| * Real.sin ε ≤ C₁ * Real.sin ε :=
        mul_le_mul_of_nonneg_right hq1 (le_of_lt hsin_ε)
      linarith only [h1, ha, hb]
    have h3 : Ku * Real.sin ε = C₁ * Real.sin ε / (Real.sin (a - u) / 2) := by
      simp only [Ku]; field_simp [ne_of_gt hs_au]
    rw [h3, le_div_iff₀ (half_pos hs_au)]
    exact h2
  have hv_abs : |v_s| ≤ Kv * Real.sin ε := by
    have h1 : |v_s| * Real.sin (v - (a + sgn * ε)) = |q_ε - dot2 (tanVec a) z| * Real.sin ε := by
      have := congrArg abs hZz_dot
      rw [abs_mul, abs_neg, abs_mul, abs_mul, habs_sgn, one_mul,
        abs_of_pos hs_va'_pos, abs_of_pos hsin_ε] at this
      exact this
    have h2 : |v_s| * (Real.sin (v - a) / 2) ≤ C₂ * Real.sin ε := by
      have ha : |v_s| * (Real.sin (v - a) / 2) ≤ |v_s| * Real.sin (v - (a + sgn * ε)) :=
        mul_le_mul_of_nonneg_left hs_va' (abs_nonneg _)
      have hb : |q_ε - dot2 (tanVec a) z| * Real.sin ε ≤ C₂ * Real.sin ε :=
        mul_le_mul_of_nonneg_right hq2 (le_of_lt hsin_ε)
      linarith only [h1, ha, hb]
    have h3 : Kv * Real.sin ε = C₂ * Real.sin ε / (Real.sin (v - a) / 2) := by
      simp only [Kv]; field_simp [ne_of_gt hs_va]
    rw [h3, le_div_iff₀ (half_pos hs_va)]
    exact h2
  have hKu_nonneg : 0 ≤ Ku :=
    div_nonneg (mul_nonneg zero_le_two (le_trans (abs_nonneg _) hq1)) (le_of_lt hs_au)
  constructor
  · rw [hPp, hZz, det2_smul_left, det2_smul_right, rl_det2_tanVec_tanVec]
    have h1 : u_s * (v_s * Real.sin (v - u)) ≤ |u_s| * |v_s| * |Real.sin (v - u)| := by
      calc u_s * (v_s * Real.sin (v - u)) ≤ |u_s * (v_s * Real.sin (v - u))| := le_abs_self _
        _ = |u_s| * |v_s| * |Real.sin (v - u)| := by rw [abs_mul, abs_mul]; ring
    have h2 : |u_s| * |v_s| * |Real.sin (v - u)| ≤ |u_s| * |v_s| :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_sin_le_one _)
    have h3 : |u_s| * |v_s| ≤ (Ku * Real.sin ε) * (Kv * Real.sin ε) :=
      mul_le_mul hu_abs hv_abs (abs_nonneg _) (mul_nonneg hKu_nonneg (le_of_lt hsin_ε))
    have h4 : (Ku * Real.sin ε) * (Kv * Real.sin ε) = Ku * Kv * (Real.sin ε) ^ 2 := by ring
    linarith only [h1, h2, h3, h4]
  · have hdiff : (1 / 2 : ℝ) • (P + Z) - (1 / 2 : ℝ) • (p + z) = (1 / 2 : ℝ) • ((P - p) + (Z - z)) := by
      ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have hdot : dot2 (tanVec a) ((1 / 2 : ℝ) • (P + Z)) - dot2 (tanVec a) ((1 / 2 : ℝ) • (p + z)) =
        (1 / 2 : ℝ) * (u_s * Real.cos (u - a) + v_s * Real.cos (v - a)) := by
      rw [← dot2_sub_right, hdiff, dot2_smul_right, dot2_add_right, hPp, hZz,
        dot2_smul_right, dot2_smul_right]
      have hcu : dot2 (tanVec a) (tanVec u) = Real.cos (u - a) := by
        unfold dot2 tanVec; rw [Real.cos_sub]; ring
      have hcv : dot2 (tanVec a) (tanVec v) = Real.cos (v - a) := by
        unfold dot2 tanVec; rw [Real.cos_sub]; ring
      rw [hcu, hcv]
    rw [hdot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |u_s * Real.cos (u - a)| ≤ |u_s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |v_s * Real.cos (v - a)| ≤ |v_s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h3 : |u_s * Real.cos (u - a) + v_s * Real.cos (v - a)| ≤ |u_s| + |v_s| :=
      le_trans (abs_add_le _ _) (add_le_add h1 h2)
    linarith only [h3, hu_abs, hv_abs]

private lemma exists_small_eps7 {r1 r2 r3 r4 r5 r6 r7 : ℝ}
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4)
    (h5 : 0 < r5) (h6 : 0 < r6) (h7 : 0 < r7) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r1 ∧ ε < r2 ∧ ε < r3 ∧ ε < r4 ∧ ε < r5 ∧ ε < r6 ∧ ε < r7 := by
  set M := min (min r1 (min r2 r3)) (min (min r4 r5) (min r6 r7))
  have hM : 0 < M := lt_min (lt_min h1 (lt_min h2 h3)) (lt_min (lt_min h4 h5) (lt_min h6 h7))
  have hlt : M / 2 < M := half_lt_self hM
  have hL : M / 2 < min r1 (min r2 r3) := lt_of_lt_of_le hlt (min_le_left _ _)
  have hR : M / 2 < min (min r4 r5) (min r6 r7) := lt_of_lt_of_le hlt (min_le_right _ _)
  exact ⟨M / 2, half_pos hM,
    lt_of_lt_of_le hL (min_le_left _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hL (min_le_right _ _)) (min_le_left _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hL (min_le_right _ _)) (min_le_right _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hR (min_le_left _ _)) (min_le_left _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hR (min_le_left _ _)) (min_le_right _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hR (min_le_right _ _)) (min_le_left _ _),
    lt_of_lt_of_le (lt_of_lt_of_le hR (min_le_right _ _)) (min_le_right _ _)⟩

private lemma pert_area_neg_of_bounds {Ku Kv L δ s dA det1 det2_m : ℝ}
    (hs : 0 < s)
    (hs_small : Ku * Kv * s < 4 * L * δ)
    (hΔ : dA = det1 - det2_m)
    (h1 : det1 ≤ Ku * Kv * s ^ 2)
    (h2 : 4 * L * δ * s ≤ det2_m) : dA < 0 := by
  have hmul : Ku * Kv * s ^ 2 < 4 * L * δ * s := by
    have := mul_lt_mul_of_pos_right hs_small hs
    linarith only [this]
  linarith only [hΔ, h1, h2, hmul]

private lemma midPt_tan_le_xmax_of_opt {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : doubleAreaRow K α = 2 * qVal K) (i : ℤ)
    {X_max : Pt} (hX_maxK : X_max ∈ K) (hX_max_supp : X_max ∈ suppLine K (α.θ i))
    (hX_max_ge : ∀ X ∈ K, X ∈ suppLine K (α.θ i) →
      dot2 (tanVec (α.θ i)) X ≤ dot2 (tanVec (α.θ i)) X_max)
    (hL_pos : 0 < dot2 (tanVec (α.θ i)) (interPt K (α.θ i) (α.θ (i + 1))) -
      dot2 (tanVec (α.θ i)) (interPt K (α.θ (i - 1)) (α.θ i))) :
    dot2 (tanVec (α.θ i)) (midPt K α i) ≤ dot2 (tanVec (α.θ i)) X_max := by
  set a : ℝ := α.θ i
  set u : ℝ := α.θ (i - 1)
  set v : ℝ := α.θ (i + 1)
  set p : Pt := interPt K u a
  set z : Pt := interPt K a v
  set m : Pt := midPt K α i
  set xmax : ℝ := dot2 (tanVec a) X_max
  set L : ℝ := dot2 (tanVec a) z - dot2 (tanVec a) p
  have hp_a : dot2 (unitVec a) p = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_right K (α.prev_step_sin_ne_zero i)
  have hz_a : dot2 (unitVec a) z = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_left K (α.step_sin_ne_zero i)
  have hzp : z - p = L • tanVec a := by
    have := rl_sub_eq_tanVec_smul (hp_a.trans hz_a.symm)
    simpa [L, dot2_sub_right] using this
  by_contra hgt
  push Not at hgt
  set δ : ℝ := (dot2 (tanVec a) m - xmax) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by norm_num)
  obtain ⟨ε₁, hε₁_pos, hε₁_pi2, hupper⟩ := exists_small_pos_tan_upper hK a xmax δ hX_max_ge hδ
  have hsin_au : 0 < Real.sin (a - u) := α.prev_step_sin_pos i
  have hsin_va : 0 < Real.sin (v - a) := α.step_sin_pos i
  have hcont_u : Continuous (fun ε : ℝ => Real.sin (a + ε - u)) := by fun_prop
  have hcont_v : Continuous (fun ε : ℝ => Real.sin (v - (a + ε))) := by fun_prop
  obtain ⟨ε₂, hε₂_pos, hε₂_u⟩ := Metric.continuousAt_iff.mp (hcont_u.continuousAt (x := 0))
    (Real.sin (a - u) / 2) (half_pos hsin_au)
  obtain ⟨ε₃, hε₃_pos, hε₃_v⟩ := Metric.continuousAt_iff.mp (hcont_v.continuousAt (x := 0))
    (Real.sin (v - a) / 2) (half_pos hsin_va)
  set C₁ : ℝ := |xmax - dot2 (tanVec a) p| + δ
  set C₂ : ℝ := |xmax - dot2 (tanVec a) z| + δ
  have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  have hC₂ : 0 < C₂ := add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  set Ku : ℝ := 2 * C₁ / Real.sin (a - u)
  set Kv : ℝ := 2 * C₂ / Real.sin (v - a)
  have hKu : 0 < Ku := div_pos (mul_pos two_pos hC₁) hsin_au
  have hKv : 0 < Kv := div_pos (mul_pos two_pos hC₂) hsin_va
  obtain ⟨ε, hε_pos, hε_lt1, hε_ltv, hε_ltu, hε_lt2, hε_lt3, hε_lt4a, hε_lt4b⟩ :=
    exists_small_eps7 hε₁_pos (α.step_pos i)
      (show 0 < Real.pi - (a - u) by linarith only [α.prev_step_lt_pi i])
      hε₂_pos hε₃_pos (div_pos hδ (add_pos hKu hKv))
      (div_pos (mul_pos (mul_pos two_pos hL_pos) hδ) (mul_pos hKu hKv))
  have hsin_ε : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith only [hε_lt1, hε₁_pi2, Real.pi_pos])
  have hcos_ε : 0 < Real.cos ε :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hε_pos, Real.pi_pos], by linarith only [hε_lt1, hε₁_pi2]⟩
  have hsin_au_ge : Real.sin (a - u) / 2 ≤ Real.sin (a + ε - u) := by
    have hd := hε₂_u (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt2)
    rw [Real.dist_eq, abs_lt] at hd
    have h0 : a + 0 - u = a - u := by ring
    rw [h0] at hd; linarith only [hd.1]
  have hsin_va_ge : Real.sin (v - a) / 2 ≤ Real.sin (v - (a + ε)) := by
    have hd := hε₃_v (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt3)
    rw [Real.dist_eq, abs_lt] at hd
    have h0 : v - (a + 0) = v - a := by ring
    rw [h0] at hd; linarith only [hd.1]
  set q_ε : ℝ := dot2 (tanVec a) (interPt K a (a + ε))
  have hq_hi : q_ε ≤ xmax + δ := hupper ε hε_pos hε_lt1
  have hq_lo : xmax ≤ q_ε :=
    mem_suppLine_le_interPt_tan_pos hK (a := a) (b := a + ε) (by linarith only [hε_pos])
      (by linarith only [hε_lt1, hε₁_pi2, Real.pi_pos]) hX_maxK hX_max_supp
  have hqx : |q_ε - xmax| ≤ δ := abs_le.mpr ⟨by linarith only [hq_lo, hδ], by linarith only [hq_hi]⟩
  have hq1 : |q_ε - dot2 (tanVec a) p| ≤ C₁ := by
    have : q_ε - dot2 (tanVec a) p = (q_ε - xmax) + (xmax - dot2 (tanVec a) p) := by ring
    rw [this]; linarith only [abs_add_le (q_ε - xmax) (xmax - dot2 (tanVec a) p), hqx]
  have hq2 : |q_ε - dot2 (tanVec a) z| ≤ C₂ := by
    have : q_ε - dot2 (tanVec a) z = (q_ε - xmax) + (xmax - dot2 (tanVec a) z) := by ring
    rw [this]; linarith only [abs_add_le (q_ε - xmax) (xmax - dot2 (tanVec a) z), hqx]
  have ⟨hdet_bd, hM'_abs⟩ := pert_shift_bounds (K := K) (a := a) (u := u) (v := v)
    (sgn := 1) (ε := ε) (C₁ := C₁) (C₂ := C₂) (Or.inl rfl) hsin_au hsin_va
    (by simpa [one_mul] using hsin_au_ge) (by simpa [one_mul] using hsin_va_ge) hsin_ε
    (by simpa [one_mul] using hq1) (by simpa [one_mul] using hq2)
  simp only [one_mul] at hdet_bd hM'_abs
  let α' : PreRow := replaceAngle α i (a + ε)
    (by linarith only [α.prev_step_pos i, hε_pos]) (by linarith only [hε_ltv])
    (by linarith only [hε_ltu]) (by linarith only [α.step_lt_pi i, hε_pos])
  have hΔ := doubleAreaRow_replaceAngle_sub K α i (a + ε)
    (by linarith only [α.prev_step_pos i, hε_pos]) (by linarith only [hε_ltv])
    (by linarith only [hε_ltu]) (by linarith only [α.step_lt_pi i, hε_pos])
  dsimp only at hΔ
  set P : Pt := interPt K u (a + ε)
  set Z : Pt := interPt K (a + ε) v
  set M' : Pt := (1 / 2 : ℝ) • (P + Z)
  have hM'_abs' : |dot2 (tanVec a) M' - dot2 (tanVec a) m| ≤ (Ku + Kv) * Real.sin ε / 2 := hM'_abs
  have hdet_bd' : det2 (P - p) (Z - z) ≤ Ku * Kv * (Real.sin ε) ^ 2 := hdet_bd
  have hΔ' : doubleAreaRow K α' - doubleAreaRow K α =
      det2 (P - p) (Z - z) - 2 * det2 (z - p) (M' - p) := hΔ
  have hM'_tan : dot2 (tanVec a) m - δ ≤ dot2 (tanVec a) M' := by
    have hmul : (Ku + Kv) * ε < δ := by rw [mul_comm]; exact (lt_div_iff₀ (add_pos hKu hKv)).mp hε_lt4a
    have h4 : (Ku + Kv) * Real.sin ε < δ :=
      lt_trans (mul_lt_mul_of_pos_left (Real.sin_lt hε_pos) (add_pos hKu hKv)) hmul
    have hlo := (abs_le.mp hM'_abs').1
    have hpos : 0 < (Ku + Kv) * Real.sin ε := mul_pos (add_pos hKu hKv) hsin_ε
    linarith only [hlo, h4, hpos]
  have hmargin_M' : 2 * δ * Real.sin ε ≤ suppFun K (unitVec a) - dot2 (unitVec a) M' := by
    have hq_eq : suppFun K (unitVec (a + ε)) - suppFun K (unitVec a) * Real.cos ε =
        q_ε * Real.sin ε := by
      have h := dot2_tanVec_interPt_add K a ε
      have := congrArg (· * Real.sin ε) h
      have h1 : q_ε * Real.sin ε = suppFun K (unitVec (a + ε)) - suppFun K (unitVec a) * Real.cos ε := by
        simpa [q_ε, div_mul_cancel₀ _ (ne_of_gt hsin_ε)] using this
      linarith only [h1]
    have hM'_supp : dot2 (unitVec (a + ε)) M' = suppFun K (unitVec (a + ε)) := by
      unfold M'
      have hs1 : Real.sin (a + ε - u) ≠ 0 := ne_of_gt (by linarith only [hsin_au, hsin_au_ge])
      have hs2 : Real.sin (v - (a + ε)) ≠ 0 := ne_of_gt (by linarith only [hsin_va, hsin_va_ge])
      rw [dot2_smul_right, dot2_add_right, dot2_unitVec_interPt_right K hs1,
        dot2_unitVec_interPt_left K hs2]
      ring
    rw [rl_dot2_unitVec_add] at hM'_supp
    have h1 : Real.cos ε * (suppFun K (unitVec a) - dot2 (unitVec a) M') =
        (dot2 (tanVec a) M' - q_ε) * Real.sin ε := by linarith only [hM'_supp, hq_eq]
    have hδ_eq : 4 * δ = dot2 (tanVec a) m - xmax := by simp only [δ]; ring
    have h2 : 2 * δ ≤ dot2 (tanVec a) M' - q_ε := by linarith only [hM'_tan, hq_hi, hδ_eq]
    have h3 : 2 * δ * Real.sin ε ≤ Real.cos ε * (suppFun K (unitVec a) - dot2 (unitVec a) M') := by
      rw [h1]; exact mul_le_mul_of_nonneg_right h2 (le_of_lt hsin_ε)
    have h4' : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) M' :=
      le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos two_pos hδ) hsin_ε) h3)
        (le_of_lt hcos_ε))
    exact le_trans h3 (mul_le_of_le_one_left h4' (Real.cos_le_one ε))
  have hdet_main : 4 * L * δ * Real.sin ε ≤ 2 * det2 (z - p) (M' - p) := by
    rw [hzp, det2_smul_left, rl_det2_tanVec_left, dot2_sub_right, hp_a]
    have hm := mul_le_mul_of_nonneg_left hmargin_M' (mul_nonneg zero_le_two (le_of_lt hL_pos))
    linarith only [hm]
  have hsmall : Ku * Kv * Real.sin ε < 4 * L * δ := by
    have hmul : Ku * Kv * ε < 2 * L * δ := by
      rw [mul_comm]; exact (lt_div_iff₀ (mul_pos hKu hKv)).mp hε_lt4b
    have hmul2 : Ku * Kv * Real.sin ε < Ku * Kv * ε :=
      mul_lt_mul_of_pos_left (Real.sin_lt hε_pos) (mul_pos hKu hKv)
    exact lt_trans (lt_trans hmul2 hmul) (by linarith only [mul_pos hL_pos hδ])
  have hΔ_neg := pert_area_neg_of_bounds hsin_ε hsmall hΔ' hdet_bd' hdet_main
  linarith only [hΔ_neg, hα, hOpt α']

private lemma xmin_le_midPt_tan_of_opt {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : doubleAreaRow K α = 2 * qVal K) (i : ℤ)
    {X_min : Pt} (hX_minK : X_min ∈ K) (hX_min_supp : X_min ∈ suppLine K (α.θ i))
    (hX_min_le : ∀ X ∈ K, X ∈ suppLine K (α.θ i) →
      dot2 (tanVec (α.θ i)) X_min ≤ dot2 (tanVec (α.θ i)) X)
    (hL_pos : 0 < dot2 (tanVec (α.θ i)) (interPt K (α.θ i) (α.θ (i + 1))) -
      dot2 (tanVec (α.θ i)) (interPt K (α.θ (i - 1)) (α.θ i))) :
    dot2 (tanVec (α.θ i)) X_min ≤ dot2 (tanVec (α.θ i)) (midPt K α i) := by
  set a : ℝ := α.θ i
  set u : ℝ := α.θ (i - 1)
  set v : ℝ := α.θ (i + 1)
  set p : Pt := interPt K u a
  set z : Pt := interPt K a v
  set m : Pt := midPt K α i
  set xmin : ℝ := dot2 (tanVec a) X_min
  set L : ℝ := dot2 (tanVec a) z - dot2 (tanVec a) p
  have hp_a : dot2 (unitVec a) p = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_right K (α.prev_step_sin_ne_zero i)
  have hz_a : dot2 (unitVec a) z = suppFun K (unitVec a) :=
    dot2_unitVec_interPt_left K (α.step_sin_ne_zero i)
  have hzp : z - p = L • tanVec a := by
    have := rl_sub_eq_tanVec_smul (hp_a.trans hz_a.symm)
    simpa [L, dot2_sub_right] using this
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (xmin - dot2 (tanVec a) m) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
  obtain ⟨ε₁, hε₁_pos, hε₁_pi2, hlower⟩ := exists_small_neg_tan_lower hK a xmin δ hX_min_le hδ
  have hsin_au : 0 < Real.sin (a - u) := α.prev_step_sin_pos i
  have hsin_va : 0 < Real.sin (v - a) := α.step_sin_pos i
  have hcont_u : Continuous (fun ε : ℝ => Real.sin (a - ε - u)) := by fun_prop
  have hcont_v : Continuous (fun ε : ℝ => Real.sin (v - (a - ε))) := by fun_prop
  obtain ⟨ε₂, hε₂_pos, hε₂_u⟩ := Metric.continuousAt_iff.mp (hcont_u.continuousAt (x := 0))
    (Real.sin (a - u) / 2) (half_pos hsin_au)
  obtain ⟨ε₃, hε₃_pos, hε₃_v⟩ := Metric.continuousAt_iff.mp (hcont_v.continuousAt (x := 0))
    (Real.sin (v - a) / 2) (half_pos hsin_va)
  set C₁ : ℝ := |xmin - dot2 (tanVec a) p| + δ
  set C₂ : ℝ := |xmin - dot2 (tanVec a) z| + δ
  have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  have hC₂ : 0 < C₂ := add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  set Ku : ℝ := 2 * C₁ / Real.sin (a - u)
  set Kv : ℝ := 2 * C₂ / Real.sin (v - a)
  have hKu : 0 < Ku := div_pos (mul_pos two_pos hC₁) hsin_au
  have hKv : 0 < Kv := div_pos (mul_pos two_pos hC₂) hsin_va
  obtain ⟨ε, hε_pos, hε_lt1, hε_ltu, hε_ltv, hε_lt2, hε_lt3, hε_lt4a, hε_lt4b⟩ :=
    exists_small_eps7 hε₁_pos (α.prev_step_pos i)
      (show 0 < Real.pi - (v - a) by linarith only [α.step_lt_pi i])
      hε₂_pos hε₃_pos (div_pos hδ (add_pos hKu hKv))
      (div_pos (mul_pos (mul_pos two_pos hL_pos) hδ) (mul_pos hKu hKv))
  have hsin_ε : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith only [hε_lt1, hε₁_pi2, Real.pi_pos])
  have hcos_ε : 0 < Real.cos ε :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hε_pos, Real.pi_pos], by linarith only [hε_lt1, hε₁_pi2]⟩
  have hsin_au_ge : Real.sin (a - u) / 2 ≤ Real.sin (a - ε - u) := by
    have hd := hε₂_u (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt2)
    rw [Real.dist_eq, abs_lt] at hd
    have h0 : a - 0 - u = a - u := by ring
    rw [h0] at hd; linarith only [hd.1]
  have hsin_va_ge : Real.sin (v - a) / 2 ≤ Real.sin (v - (a - ε)) := by
    have hd := hε₃_v (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt3)
    rw [Real.dist_eq, abs_lt] at hd
    have h0 : v - (a - 0) = v - a := by ring
    rw [h0] at hd; linarith only [hd.1]
  set q_ε : ℝ := dot2 (tanVec a) (interPt K a (a - ε))
  have hq_lo : xmin - δ ≤ q_ε := hlower ε hε_pos hε_lt1
  have hq_hi : q_ε ≤ xmin := by
    change dot2 (tanVec a) (interPt K a (a - ε)) ≤ xmin
    rw [interPt_symm K (a - ε) a]
    exact interPt_tan_le_of_mem_suppLine_neg hK (a := a) (b := a - ε)
      (by linarith only [hε_lt1, hε₁_pi2, Real.pi_pos]) (by linarith only [hε_pos])
      hX_minK hX_min_supp
  have hqx : |q_ε - xmin| ≤ δ := abs_le.mpr ⟨by linarith only [hq_lo], by linarith only [hq_hi, hδ]⟩
  have hq1 : |q_ε - dot2 (tanVec a) p| ≤ C₁ := by
    have : q_ε - dot2 (tanVec a) p = (q_ε - xmin) + (xmin - dot2 (tanVec a) p) := by ring
    rw [this]; linarith only [abs_add_le (q_ε - xmin) (xmin - dot2 (tanVec a) p), hqx]
  have hq2 : |q_ε - dot2 (tanVec a) z| ≤ C₂ := by
    have : q_ε - dot2 (tanVec a) z = (q_ε - xmin) + (xmin - dot2 (tanVec a) z) := by ring
    rw [this]; linarith only [abs_add_le (q_ε - xmin) (xmin - dot2 (tanVec a) z), hqx]
  have hsub_eq : a + (-1 : ℝ) * ε = a - ε := by ring
  have ⟨hdet_bd, hM'_abs⟩ := pert_shift_bounds (K := K) (a := a) (u := u) (v := v)
    (sgn := -1) (ε := ε) (C₁ := C₁) (C₂ := C₂) (Or.inr rfl) hsin_au hsin_va
    (by rw [hsub_eq]; exact hsin_au_ge) (by rw [hsub_eq]; exact hsin_va_ge) hsin_ε
    (by rw [hsub_eq]; exact hq1) (by rw [hsub_eq]; exact hq2)
  rw [hsub_eq] at hdet_bd hM'_abs
  let α' : PreRow := replaceAngle α i (a - ε)
    (by linarith only [hε_ltu]) (by linarith only [α.step_pos i, hε_pos])
    (by linarith only [α.prev_step_lt_pi i, hε_pos]) (by linarith only [hε_ltv])
  have hΔ := doubleAreaRow_replaceAngle_sub K α i (a - ε)
    (by linarith only [hε_ltu]) (by linarith only [α.step_pos i, hε_pos])
    (by linarith only [α.prev_step_lt_pi i, hε_pos]) (by linarith only [hε_ltv])
  dsimp only at hΔ
  set P : Pt := interPt K u (a - ε)
  set Z : Pt := interPt K (a - ε) v
  set M' : Pt := (1 / 2 : ℝ) • (P + Z)
  have hM'_abs' : |dot2 (tanVec a) M' - dot2 (tanVec a) m| ≤ (Ku + Kv) * Real.sin ε / 2 := hM'_abs
  have hdet_bd' : det2 (P - p) (Z - z) ≤ Ku * Kv * (Real.sin ε) ^ 2 := hdet_bd
  have hΔ' : doubleAreaRow K α' - doubleAreaRow K α =
      det2 (P - p) (Z - z) - 2 * det2 (z - p) (M' - p) := hΔ
  have hM'_tan : dot2 (tanVec a) M' ≤ dot2 (tanVec a) m + δ := by
    have hmul : (Ku + Kv) * ε < δ := by rw [mul_comm]; exact (lt_div_iff₀ (add_pos hKu hKv)).mp hε_lt4a
    have h4 : (Ku + Kv) * Real.sin ε < δ :=
      lt_trans (mul_lt_mul_of_pos_left (Real.sin_lt hε_pos) (add_pos hKu hKv)) hmul
    have hhi := (abs_le.mp hM'_abs').2
    have hpos : 0 < (Ku + Kv) * Real.sin ε := mul_pos (add_pos hKu hKv) hsin_ε
    linarith only [hhi, h4, hpos]
  have hmargin_M' : 2 * δ * Real.sin ε ≤ suppFun K (unitVec a) - dot2 (unitVec a) M' := by
    have hq_eq : suppFun K (unitVec (a - ε)) - suppFun K (unitVec a) * Real.cos ε =
        -q_ε * Real.sin ε := by
      have hsub' : a - ε = a + (-ε) := by ring
      have h := dot2_tanVec_interPt_add K a (-ε)
      rw [← hsub', Real.cos_neg, Real.sin_neg] at h
      have hs0' : -Real.sin ε ≠ 0 := by linarith only [hsin_ε]
      have := congrArg (· * (-Real.sin ε)) h
      have h1 : q_ε * (-Real.sin ε) =
          suppFun K (unitVec (a - ε)) - suppFun K (unitVec a) * Real.cos ε := by
        simpa [q_ε, div_mul_cancel₀ _ hs0'] using this
      linarith only [h1]
    have hM'_supp : dot2 (unitVec (a - ε)) M' = suppFun K (unitVec (a - ε)) := by
      unfold M'
      have hs1 : Real.sin (a - ε - u) ≠ 0 := ne_of_gt (by linarith only [hsin_au, hsin_au_ge])
      have hs2 : Real.sin (v - (a - ε)) ≠ 0 := ne_of_gt (by linarith only [hsin_va, hsin_va_ge])
      rw [dot2_smul_right, dot2_add_right, dot2_unitVec_interPt_right K hs1,
        dot2_unitVec_interPt_left K hs2]
      ring
    have hsub' : a - ε = a + (-ε) := by ring
    have hdot_M' : dot2 (unitVec (a - ε)) M' =
        Real.cos ε * dot2 (unitVec a) M' - Real.sin ε * dot2 (tanVec a) M' := by
      rw [hsub', rl_dot2_unitVec_add, Real.cos_neg, Real.sin_neg]; ring
    rw [hdot_M'] at hM'_supp
    have h1 : Real.cos ε * (suppFun K (unitVec a) - dot2 (unitVec a) M') =
        (q_ε - dot2 (tanVec a) M') * Real.sin ε := by linarith only [hM'_supp, hq_eq]
    have hδ_eq : 4 * δ = xmin - dot2 (tanVec a) m := by simp only [δ]; ring
    have h2 : 2 * δ ≤ q_ε - dot2 (tanVec a) M' := by linarith only [hM'_tan, hq_lo, hδ_eq]
    have h3 : 2 * δ * Real.sin ε ≤ Real.cos ε * (suppFun K (unitVec a) - dot2 (unitVec a) M') := by
      rw [h1]; exact mul_le_mul_of_nonneg_right h2 (le_of_lt hsin_ε)
    have h4' : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) M' :=
      le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos two_pos hδ) hsin_ε) h3)
        (le_of_lt hcos_ε))
    exact le_trans h3 (mul_le_of_le_one_left h4' (Real.cos_le_one ε))
  have hdet_main : 4 * L * δ * Real.sin ε ≤ 2 * det2 (z - p) (M' - p) := by
    rw [hzp, det2_smul_left, rl_det2_tanVec_left, dot2_sub_right, hp_a]
    have hm := mul_le_mul_of_nonneg_left hmargin_M' (mul_nonneg zero_le_two (le_of_lt hL_pos))
    linarith only [hm]
  have hsmall : Ku * Kv * Real.sin ε < 4 * L * δ := by
    have hmul : Ku * Kv * ε < 2 * L * δ := by
      rw [mul_comm]; exact (lt_div_iff₀ (mul_pos hKu hKv)).mp hε_lt4b
    have hmul2 : Ku * Kv * Real.sin ε < Ku * Kv * ε :=
      mul_lt_mul_of_pos_left (Real.sin_lt hε_pos) (mul_pos hKu hKv)
    exact lt_trans (lt_trans hmul2 hmul) (by linarith only [mul_pos hL_pos hδ])
  have hΔ_neg := pert_area_neg_of_bounds hsin_ε hsmall hΔ' hdet_bd' hdet_main
  linarith only [hΔ_neg, hα, hOpt α']

/-- Any area-minimizing `PreRow` automatically has all side midpoints inside `K`. -/
lemma midPt_mem_of_doubleAreaRow_eq {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : doubleAreaRow K α = 2 * qVal K) (i : ℤ) :
    midPt K α i ∈ K := by
  set a : ℝ := α.θ i
  set u : ℝ := α.θ (i - 1)
  set v : ℝ := α.θ (i + 1)
  set p : Pt := interPt K u a
  set z : Pt := interPt K a v
  set m : Pt := midPt K α i
  set F : Set Pt := K ∩ suppLine K a
  have hF_comp : IsCompact F :=
    hK.compact.inter_right (isClosed_eq (rl_continuous_dot2_right (unitVec a)) continuous_const)
  have hF_ne : F.Nonempty := by
    obtain ⟨X, hXK, hXa⟩ := rl_exists_mem_suppLine hK a
    exact ⟨X, hXK, hXa⟩
  obtain ⟨X_min, hX_minF, hX_min_le⟩ := hF_comp.exists_isMinOn hF_ne
    (rl_continuous_dot2_right (tanVec a)).continuousOn
  obtain ⟨X_max, hX_maxF, hX_max_ge⟩ := hF_comp.exists_isMaxOn hF_ne
    (rl_continuous_dot2_right (tanVec a)).continuousOn
  set xmin : ℝ := dot2 (tanVec a) X_min
  set xmax : ℝ := dot2 (tanVec a) X_max
  have hm_supp : m ∈ suppLine K a := midPt_mem_suppLine K α i
  have hmem_of_Icc : xmin ≤ dot2 (tanVec a) m → dot2 (tanVec a) m ≤ xmax → m ∈ K := by
    intro hlo hhi
    by_cases hxeq : xmin = xmax
    · have h1 : dot2 (tanVec a) m = dot2 (tanVec a) X_min := by linarith
      have h2 : dot2 (unitVec a) m = dot2 (unitVec a) X_min :=
        hm_supp.trans hX_minF.2.symm
      have heq : m = X_min := by
        rw [rl_pt_decomp_basis a m, rl_pt_decomp_basis a X_min, h1, h2]
      rw [heq]; exact hX_minF.1
    · have hxlt : xmin < xmax := lt_of_le_of_ne (hX_min_le hX_maxF) hxeq
      set t : ℝ := (dot2 (tanVec a) m - xmin) / (xmax - xmin)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hconv := hK.convex hX_minF.1 hX_maxF.1 (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      have heq : (1 - t) • X_min + t • X_max = m := by
        have hden : xmax - xmin ≠ 0 := ne_of_gt (by linarith)
        have h1 : dot2 (unitVec a) ((1 - t) • X_min + t • X_max) = dot2 (unitVec a) m := by
          rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
          have ha1 : dot2 (unitVec a) X_min = suppFun K (unitVec a) := hX_minF.2
          have ha2 : dot2 (unitVec a) X_max = suppFun K (unitVec a) := hX_maxF.2
          have ham : dot2 (unitVec a) m = suppFun K (unitVec a) := hm_supp
          rw [ha1, ha2, ham]; ring
        have h2 : dot2 (tanVec a) ((1 - t) • X_min + t • X_max) = dot2 (tanVec a) m := by
          rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
          have hcalc : (1 - t) * xmin + t * xmax = dot2 (tanVec a) m := by
            simp only [t]
            field_simp [hden]
            ring
          exact hcalc
        rw [rl_pt_decomp_basis a ((1 - t) • X_min + t • X_max), rl_pt_decomp_basis a m, h1, h2]
      rwa [heq] at hconv
  have hp_le_xmin : dot2 (tanVec a) p ≤ xmin :=
    interPt_tan_le_of_mem_suppLine_neg hK (by linarith [α.prev_step_lt_pi i])
      (by linarith [α.prev_step_pos i]) hX_minF.1 hX_minF.2
  have hxmax_le_z : xmax ≤ dot2 (tanVec a) z :=
    mem_suppLine_le_interPt_tan_pos hK (by linarith [α.step_pos i])
      (by linarith [α.step_lt_pi i]) hX_maxF.1 hX_maxF.2
  have hm_tan : dot2 (tanVec a) m = (dot2 (tanVec a) p + dot2 (tanVec a) z) / 2 := by
    unfold m midPt
    rw [dot2_smul_right, dot2_add_right]; ring
  have hxmin_le_xmax : xmin ≤ xmax := hX_min_le hX_maxF
  by_cases hL0 : dot2 (tanVec a) z - dot2 (tanVec a) p = 0
  · exact hmem_of_Icc (by linarith) (by linarith)
  · have hL_pos : 0 < dot2 (tanVec a) z - dot2 (tanVec a) p :=
      lt_of_le_of_ne (by linarith) (Ne.symm hL0)
    have hhi := midPt_tan_le_xmax_of_opt hK hOpt hα i hX_maxF.1 hX_maxF.2
      (fun X hXK hXa => hX_max_ge ⟨hXK, hXa⟩) hL_pos
    have hlo := xmin_le_midPt_tan_of_opt hK hOpt hα i hX_minF.1 hX_minF.2
      (fun X hXK hXa => hX_min_le ⟨hXK, hXa⟩) hL_pos
    exact hmem_of_Icc hlo hhi

lemma isOptRow_of_doubleAreaRow_eq {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : doubleAreaRow K α = 2 * qVal K) :
    IsOptRow K α :=
  ⟨hα, midPt_mem_of_doubleAreaRow_eq hK hOpt hα⟩

end KuperbergArea
