import Mathlib

namespace SingleWellRefute

open Set MeasureTheory Filter Topology

abbrev UnitI := Icc (0 : ℝ) 1

noncomputable def clampR (y : ℝ) : ℝ := max (1 / 2 : ℝ) (min 2 y)

lemma clampR_mem (y : ℝ) : clampR y ∈ Icc (1 / 2 : ℝ) 2 := by
  unfold clampR; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampR_eq_self {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 2) : clampR y = y := by
  unfold clampR; rw [min_eq_right h2, max_eq_right h1]

lemma clampR_cont : Continuous clampR :=
  continuous_const.max (continuous_const.min continuous_id)

lemma max_sub_max_le (a x y : ℝ) : max a x ≤ max a y + |x - y| :=
  max_le (le_trans (le_max_left a y) (by linarith [abs_nonneg (x - y)]))
    (le_trans (show x ≤ y + |x - y| by linarith [(abs_le.1 (le_refl |x - y|)).2])
      (by linarith [le_max_right a y]))

lemma min_sub_min_le (b x y : ℝ) : min b x ≤ min b y + |x - y| :=
  min_le_iff.2 (by
    cases le_total b y with
    | inl h => left; rw [min_eq_left h]; linarith [abs_nonneg (x - y)]
    | inr h => right; rw [min_eq_right h]; linarith [(abs_le.1 (le_refl |x - y|)).2])

lemma clampR_lip (x y : ℝ) : |clampR x - clampR y| ≤ |x - y| := by
  unfold clampR
  rw [abs_le]
  have h1 : min 2 x - min 2 y ≤ |x - y| := by linarith [min_sub_min_le 2 x y]
  have h2 : min 2 y - min 2 x ≤ |x - y| := by
    have := min_sub_min_le 2 y x; rw [abs_sub_comm] at this; linarith
  have hmin : |min 2 x - min 2 y| ≤ |x - y| := abs_le.2 ⟨by linarith, h1⟩
  have h3 : max (1 / 2 : ℝ) (min 2 x) - max (1 / 2 : ℝ) (min 2 y) ≤ |min 2 x - min 2 y| := by
    linarith [max_sub_max_le (1 / 2 : ℝ) (min 2 x) (min 2 y)]
  have h4 : max (1 / 2 : ℝ) (min 2 y) - max (1 / 2 : ℝ) (min 2 x) ≤ |min 2 x - min 2 y| := by
    have := max_sub_max_le (1 / 2 : ℝ) (min 2 y) (min 2 x); rw [abs_sub_comm] at this; linarith
  exact ⟨by linarith, by linarith⟩

noncomputable def projI (t : ℝ) : UnitI :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma projI_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (projI t : ℝ) = t := by
  unfold projI; simp only [min_eq_right ht.2, max_eq_right ht.1]

lemma projI_eq_mk {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : projI t = ⟨t, ht⟩ :=
  Subtype.ext (projI_coe ht)

lemma projI_cont : Continuous projI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma prod_mem_Icc {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    s * u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hs.1 hu.1, by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩

noncomputable def radialRhs (K : ℝ) (C : ℝ → ℝ) (t y : ℝ) : ℝ :=
  (t * C t ^ 2 + K ^ 2 / 2 * (clampR y ^ 2 - 1)) * clampR y

lemma radialRhs_cont_of_cont {K : ℝ} {α : Type*} [TopologicalSpace α]
    {gC gt gy : α → ℝ} (hC : Continuous gC) (ht : Continuous gt) (hy : Continuous gy) :
    Continuous (fun a => radialRhs K (fun _ => gC a) (gt a) (gy a)) := by
  have hcl : Continuous (fun a => clampR (gy a)) := clampR_cont.comp hy
  exact ((ht.mul (hC.pow 2)).add (continuous_const.mul ((hcl.pow 2).sub continuous_const))).mul hcl

lemma cont_param_int {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, f s u) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

lemma cont_radialRhs_single (K : ℝ) (C F : C(UnitI, ℝ)) :
    Continuous (fun x : ℝ => radialRhs K (fun z => C (projI z)) x (F (projI x))) :=
  radialRhs_cont_of_cont (C.continuous.comp projI_cont) continuous_id (F.continuous.comp projI_cont)

lemma cont_radialRhs_pair (K α L : ℝ) (C H : C(UnitI, ℝ)) :
    Continuous (fun p : ℝ × ℝ =>
      radialRhs K (fun z => C (projI z)) (p.1 * p.2)
        (α + Real.exp (L * (p.1 * p.2)) * H (projI (p.1 * p.2)))) := by
  have hm : Continuous (fun p : ℝ × ℝ => p.1 * p.2) := continuous_fst.mul continuous_snd
  have hy : Continuous (fun p : ℝ × ℝ => α + Real.exp (L * (p.1 * p.2)) * H (projI (p.1 * p.2))) :=
    continuous_const.add ((Real.continuous_exp.comp (continuous_const.mul hm)).mul
      (H.continuous.comp (projI_cont.comp hm)))
  exact radialRhs_cont_of_cont (C.continuous.comp (projI_cont.comp hm)) hm hy

lemma radialRhs_lip {K h : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : ℝ → ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ C t ∧ C t ≤ h / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    |radialRhs K C t x - radialRhs K C t y| ≤ 10 * K ^ 2 * |x - y| := by
  have hx := clampR_mem x
  have hy := clampR_mem y
  have hCt := hC t ht
  have hC2 : t * C t ^ 2 ≤ K ^ 2 := by
    have : C t ^ 2 ≤ (h / 2) ^ 2 := pow_le_pow_left₀ hCt.1 hCt.2 2
    have h1 : t * C t ^ 2 ≤ 1 * (h / 2) ^ 2 := mul_le_mul ht.2 this (sq_nonneg _) (by norm_num)
    nlinarith
  have hmid_lb : (0 : ℝ) ≤ clampR x ^ 2 + clampR x * clampR y + clampR y ^ 2 := by
    nlinarith [hx.1, hy.1]
  have hmid_ub : clampR x ^ 2 + clampR x * clampR y + clampR y ^ 2 ≤ 12 := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hfac : |t * C t ^ 2 + K ^ 2 / 2 * (clampR x ^ 2 + clampR x * clampR y + clampR y ^ 2 - 1)| ≤
      10 * K ^ 2 := by
    rw [abs_le]; constructor
    · nlinarith [hmid_lb, mul_nonneg ht.1 (sq_nonneg (C t)), sq_nonneg K]
    · nlinarith [hmid_ub, hC2, sq_nonneg K]
  have heq : radialRhs K C t x - radialRhs K C t y =
      (t * C t ^ 2 + K ^ 2 / 2 * (clampR x ^ 2 + clampR x * clampR y + clampR y ^ 2 - 1)) *
        (clampR x - clampR y) := by
    unfold radialRhs; ring
  rw [heq, abs_mul]
  exact mul_le_mul hfac (clampR_lip x y) (abs_nonneg _) (by positivity)

-- Norm integral bound helper returning clean |b - a|
lemma abs_integral_sub_le {f g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) (hbd : ∀ x ∈ Icc a b, |f x - g x| ≤ M) :
    |(∫ x in a..b, f x) - (∫ x in a..b, g x)| ≤ M * (b - a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := fun x => f x - g x) (fun x hx => by
      rw [uIoc_of_le hab] at hx; rw [Real.norm_eq_abs]; exact hbd x ⟨hx.1.le, hx.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h1
  exact h1

lemma exp_mul_inv_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have := Real.add_one_le_exp x
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith

-- Bielecki contraction map for regularized IVP
noncomputable def bieleckiMap (K α : ℝ) (C : C(UnitI, ℝ)) (H : C(UnitI, ℝ)) : C(UnitI, ℝ) :=
  let L := 20 * K ^ 2
  ⟨fun t => (1 / 4 : ℝ) * Real.exp (-L * t.1) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        radialRhs K (fun x => C (projI x)) (s * u) (α + Real.exp (L * (s * u)) * H (projI (s * u))),
    by
      have hinner : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1,
          radialRhs K (fun x => C (projI x)) (s * u)
            (α + Real.exp (L * (s * u)) * H (projI (s * u)))) :=
        cont_param_int (cont_radialRhs_pair K α L C H)
      have houter : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun x => C (projI x)) (s * u)
            (α + Real.exp (L * (s * u)) * H (projI (s * u)))) :=
        intervalIntegral.continuous_primitive (fun a b => hinner.intervalIntegrable a b) 0
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).mul
        (houter.comp continuous_subtype_val)⟩

lemma bieleckiMap_apply (K α : ℝ) (C H : C(UnitI, ℝ)) (t : UnitI) :
    bieleckiMap K α C H t = (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        radialRhs K (fun x => C (projI x)) (s * u)
          (α + Real.exp ((20 * K ^ 2) * (s * u)) * H (projI (s * u))) := rfl

lemma bieleckiMap_dist {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2)
    (H₁ H₂ : C(UnitI, ℝ)) :
    dist (bieleckiMap K α C H₁) (bieleckiMap K α C H₂) ≤ (1 / 8 : ℝ) * dist H₁ H₂ := by
  have hL_pos : (0 : ℝ) < 20 * K ^ 2 := by positivity
  have hK_ne : K ≠ 0 := by linarith
  have hC' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C (projI x) ∧ C (projI x) ≤ h / 2 := fun x _ => hC (projI x)
  have hdist_pt : ∀ (s u : ℝ), s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      |radialRhs K (fun x => C (projI x)) (s * u) (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u))) -
       radialRhs K (fun x => C (projI x)) (s * u) (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))| ≤
      10 * K ^ 2 * Real.exp ((20 * K ^ 2) * s) * dist H₁ H₂ := fun s u hs hu => by
    have hsu := prod_mem_Icc hs hu
    have hlip := radialRhs_lip hK h8 hh hC' hsu
      (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u)))
      (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))
    have hsub : (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u))) -
        (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u))) =
        Real.exp ((20 * K ^ 2) * (s * u)) * (H₁ (projI (s * u)) - H₂ (projI (s * u))) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)] at hlip
    have hexp : Real.exp ((20 * K ^ 2) * (s * u)) ≤ Real.exp ((20 * K ^ 2) * s) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs.1 hu.2) hL_pos.le)
    have hhd : |H₁ (projI (s * u)) - H₂ (projI (s * u))| ≤ dist H₁ H₂ := by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
    exact hlip.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul hexp hhd (abs_nonneg _) (Real.exp_pos _).le) (by positivity)).trans_eq (by ring))
  have hc₁ : Continuous (fun p : ℝ × ℝ => radialRhs K (fun x => C (projI x)) (p.1 * p.2)
      (α + Real.exp ((20 * K ^ 2) * (p.1 * p.2)) * H₁ (projI (p.1 * p.2)))) :=
    cont_radialRhs_pair K α (20 * K ^ 2) C H₁
  have hc₂ : Continuous (fun p : ℝ × ℝ => radialRhs K (fun x => C (projI x)) (p.1 * p.2)
      (α + Real.exp ((20 * K ^ 2) * (p.1 * p.2)) * H₂ (projI (p.1 * p.2)))) :=
    cont_radialRhs_pair K α (20 * K ^ 2) C H₂
  have hI₁ : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
      (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u)))) := cont_param_int hc₁
  have hI₂ : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
      (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) := cont_param_int hc₂
  have hbd_s : ∀ s ∈ Icc (0 : ℝ) 1,
      |(∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
          (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u)))) -
       (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
          (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u))))| ≤
      (10 * K ^ 2 * dist H₁ H₂) * Real.exp ((20 * K ^ 2) * s) := fun s hs => by
    have h1 := abs_integral_sub_le (by norm_num : (0 : ℝ) ≤ 1)
      (hc₁.comp (continuous_const.prodMk continuous_id))
      (hc₂.comp (continuous_const.prodMk continuous_id))
      (M := 10 * K ^ 2 * Real.exp ((20 * K ^ 2) * s) * dist H₁ H₂)
      (fun u hu => hdist_pt s u hs hu)
    dsimp only [Function.comp_def, id_eq] at h1
    linarith
  have hexp_int : ∀ a : ℝ, ∫ s in (0 : ℝ)..a, Real.exp ((20 * K ^ 2) * s) =
      (Real.exp ((20 * K ^ 2) * a) - 1) / (20 * K ^ 2) := fun a => by
    have hd : ∀ s ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun x => Real.exp ((20 * K ^ 2) * x) / (20 * K ^ 2)) (Real.exp ((20 * K ^ 2) * s)) s := fun s _ => by
      have hlin : HasDerivAt (fun x : ℝ => (20 * K ^ 2) * x) (20 * K ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (20 * K ^ 2)
      have h1 : HasDerivAt (fun x : ℝ => Real.exp ((20 * K ^ 2) * x)) (Real.exp ((20 * K ^ 2) * s) * (20 * K ^ 2)) s :=
        (Real.hasDerivAt_exp ((20 * K ^ 2) * s)).comp s hlin
      have h2 := h1.div_const (20 * K ^ 2)
      rwa [mul_div_cancel_right₀ _ hL_pos.ne'] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [sub_div]
  rw [ContinuousMap.dist_le (by positivity)]
  intro t; rw [Real.dist_eq, bieleckiMap_apply, bieleckiMap_apply, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1)),
    ← intervalIntegral.integral_sub (hI₁.intervalIntegrable _ _) (hI₂.intervalIntegrable _ _)]
  have hint1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t.1)
    (f := fun s => (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
        (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₁ (projI (s * u)))) -
      (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
        (α + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))))
  rw [Real.norm_eq_abs] at hint1
  have hint2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) t.2.1
    ((hI₁.sub hI₂).norm.intervalIntegrable _ _)
    (g := fun s => (10 * K ^ 2 * dist H₁ H₂) * Real.exp ((20 * K ^ 2) * s))
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hbd_s s ⟨hs.1, hs.2.trans t.2.2⟩)
  rw [intervalIntegral.integral_const_mul, hexp_int t.1] at hint2
  have hle : (10 * K ^ 2 * dist H₁ H₂) * ((Real.exp ((20 * K ^ 2) * t.1) - 1) / (20 * K ^ 2)) ≤
      (1 / 2 : ℝ) * Real.exp ((20 * K ^ 2) * t.1) * dist H₁ H₂ := by
    have heq : (10 * K ^ 2 * dist H₁ H₂) * ((Real.exp ((20 * K ^ 2) * t.1) - 1) / (20 * K ^ 2)) =
        (1 / 2 : ℝ) * (Real.exp ((20 * K ^ 2) * t.1) - 1) * dist H₁ H₂ := by
      field_simp [hK_ne]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) dist_nonneg
  have hmul := mul_le_mul_of_nonneg_left ((hint1 t.2.1).trans (hint2.trans hle))
    (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1))
  refine hmul.trans_eq ?_
  have hc : Real.exp (-(20 * K ^ 2) * t.1) * Real.exp ((20 * K ^ 2) * t.1) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1) * ((1 / 2 : ℝ) * Real.exp ((20 * K ^ 2) * t.1) * dist H₁ H₂)
      = (1 / 8 : ℝ) * (Real.exp (-(20 * K ^ 2) * t.1) * Real.exp ((20 * K ^ 2) * t.1)) * dist H₁ H₂ := by ring
    _ = (1 / 8 : ℝ) * dist H₁ H₂ := by rw [hc, mul_one]

lemma ivp_exists {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) :
    ∃! H : C(UnitI, ℝ), bieleckiMap K α C H = H := by
  have hcon : ContractingWith (⟨1 / 8, by norm_num⟩ : NNReal) (bieleckiMap K α C) :=
    ⟨by change (1 / 8 : ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.2 fun H₁ H₂ => by
      change dist (bieleckiMap K α C H₁) (bieleckiMap K α C H₂) ≤ (1 / 8 : ℝ) * dist H₁ H₂
      exact bieleckiMap_dist hK h8 hh hC H₁ H₂⟩
  exact ⟨hcon.fixedPoint _, hcon.fixedPoint_isFixedPt, fun H hH => hcon.fixedPoint_unique hH⟩

noncomputable def ivpSol (K h α : ℝ) (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    (C : C(UnitI, ℝ)) (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) : C(UnitI, ℝ) :=
  let L := 20 * K ^ 2
  let H := (ivp_exists hK h8 hh hC (α := α)).choose
  ⟨fun t => α + Real.exp (L * t.1) * H t,
    continuous_const.add ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul H.continuous)⟩

lemma ivpSol_apply (K h α : ℝ) (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    (C : C(UnitI, ℝ)) (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) (t : UnitI) :
    ivpSol K h α hK h8 hh C hC t =
      α + Real.exp ((20 * K ^ 2) * t.1) * (ivp_exists hK h8 hh hC (α := α)).choose t := rfl

lemma ivpSol_eq {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) (t : UnitI) :
    ivpSol K h α hK h8 hh C hC t = α + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        radialRhs K (fun x => C (projI x)) (s * u)
          (ivpSol K h α hK h8 hh C hC (projI (s * u))) := by
  let H := (ivp_exists hK h8 hh hC (α := α)).choose
  have hfix : bieleckiMap K α C H = H := (ivp_exists hK h8 hh hC (α := α)).choose_spec.1
  have hval := congrArg (fun g : C(UnitI, ℝ) => g t) hfix
  rw [bieleckiMap_apply] at hval
  rw [ivpSol_apply]
  change α + Real.exp ((20 * K ^ 2) * t.1) * H t = _
  rw [← hval]
  have hcancel : Real.exp ((20 * K ^ 2) * t.1) * Real.exp (-(20 * K ^ 2) * t.1) = 1 := by
    rw [← Real.exp_add]; simp
  have hcongr : (∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        radialRhs K (fun x => C (projI x)) (s * u)
          (α + Real.exp ((20 * K ^ 2) * (s * u)) * H (projI (s * u)))) =
      (∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        radialRhs K (fun x => C (projI x)) (s * u)
          (ivpSol K h α hK h8 hh C hC (projI (s * u)))) := by
    apply intervalIntegral.integral_congr; intro s hs
    apply intervalIntegral.integral_congr; intro u hu
    have hsu : s * u ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le t.2.1] at hs; rw [uIcc_of_le (by norm_num)] at hu
      exact prod_mem_Icc ⟨hs.1, hs.2.trans t.2.2⟩ hu
    dsimp only
    rw [ivpSol_apply, projI_coe hsu]
  set I := ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
    radialRhs K (fun x => C (projI x)) (s * u)
      (ivpSol K h α hK h8 hh C hC (projI (s * u)))
  rw [hcongr]
  calc α + Real.exp ((20 * K ^ 2) * t.1) * ((1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1) * I)
      = α + (1 / 4 : ℝ) * (Real.exp ((20 * K ^ 2) * t.1) * Real.exp (-(20 * K ^ 2) * t.1)) * I := by ring
    _ = α + (1 / 4 : ℝ) * I := by rw [hcancel, mul_one]

lemma ivpSol_zero {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) :
    ivpSol K h α hK h8 hh C hC ⟨0, ⟨le_refl _, by norm_num⟩⟩ = α := by
  rw [ivpSol_eq]; simp

lemma ivpSol_dist_alpha {K h α₁ α₂ : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) :
    dist (ivpSol K h α₁ hK h8 hh C hC) (ivpSol K h α₂ hK h8 hh C hC) ≤
      (2 * Real.exp (20 * K ^ 2)) * |α₁ - α₂| := by
  have hL_pos : (0 : ℝ) < 20 * K ^ 2 := by positivity
  let H₁ := (ivp_exists hK h8 hh hC (α := α₁)).choose
  let H₂ := (ivp_exists hK h8 hh hC (α := α₂)).choose
  have hf₁ : bieleckiMap K α₁ C H₁ = H₁ := (ivp_exists hK h8 hh hC (α := α₁)).choose_spec.1
  have hf₂ : bieleckiMap K α₂ C H₂ = H₂ := (ivp_exists hK h8 hh hC (α := α₂)).choose_spec.1
  have hC' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ C (projI x) ∧ C (projI x) ≤ h / 2 := fun x _ => hC (projI x)
  have hα_bd : dist (bieleckiMap K α₁ C H₂) (bieleckiMap K α₂ C H₂) ≤ (1 / 8 : ℝ) * |α₁ - α₂| := by
    have hc₁ := cont_radialRhs_pair K α₁ (20 * K ^ 2) C H₂
    have hc₂ := cont_radialRhs_pair K α₂ (20 * K ^ 2) C H₂
    have hI₁ : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
        (α₁ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) :=
      cont_param_int (f := fun s u => radialRhs K (fun x => C (projI x)) (s * u)
        (α₁ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) hc₁
    have hI₂ : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
        (α₂ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) :=
      cont_param_int (f := fun s u => radialRhs K (fun x => C (projI x)) (s * u)
        (α₂ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) hc₂
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |(∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
            (α₁ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))) -
         (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (s * u)
            (α₂ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u))))| ≤
        10 * K ^ 2 * |α₁ - α₂| := fun s hs => by
      have h1 := abs_integral_sub_le (by norm_num : (0 : ℝ) ≤ 1)
        (hc₁.comp (continuous_const.prodMk continuous_id))
        (hc₂.comp (continuous_const.prodMk continuous_id))
        (M := 10 * K ^ 2 * |α₁ - α₂|) fun u hu => by
          have := radialRhs_lip hK h8 hh hC' (prod_mem_Icc hs hu)
            (α₁ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))
            (α₂ + Real.exp ((20 * K ^ 2) * (s * u)) * H₂ (projI (s * u)))
          simpa using this
      dsimp only [Function.comp_def, id_eq] at h1
      linarith
    rw [ContinuousMap.dist_le (by positivity)]
    intro t; rw [Real.dist_eq, bieleckiMap_apply, bieleckiMap_apply, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1))]
    have hi := abs_integral_sub_le t.2.1 hI₁ hI₂
      (M := 10 * K ^ 2 * |α₁ - α₂|) (fun s hs => hbd s ⟨hs.1, hs.2.trans t.2.2⟩)
    rw [sub_zero] at hi
    have hmul := mul_le_mul_of_nonneg_left hi
      (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1))
    have hexp : (20 * K ^ 2) * t.1 * Real.exp (-((20 * K ^ 2) * t.1)) ≤ 1 :=
      exp_mul_inv_le_one (mul_nonneg hL_pos.le t.2.1)
    have hrw : (1 / 4 : ℝ) * Real.exp (-(20 * K ^ 2) * t.1) * (10 * K ^ 2 * |α₁ - α₂| * t.1) =
        (1 / 8 : ℝ) * ((20 * K ^ 2) * t.1 * Real.exp (-((20 * K ^ 2) * t.1))) * |α₁ - α₂| := by
      have : -(20 * K ^ 2) * t.1 = -((20 * K ^ 2) * t.1) := by ring
      rw [this]; ring
    rw [hrw] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by norm_num)) (abs_nonneg _)).trans_eq (by ring))
  have hH_dist : dist H₁ H₂ ≤ (1 / 7 : ℝ) * |α₁ - α₂| := by
    have haux : ∀ (U₁ U₂ : C(UnitI, ℝ)),
        bieleckiMap K α₁ C U₁ = U₁ →
        bieleckiMap K α₂ C U₂ = U₂ →
        dist (bieleckiMap K α₁ C U₂) (bieleckiMap K α₂ C U₂) ≤ (1 / 8 : ℝ) * |α₁ - α₂| →
        dist U₁ U₂ ≤ (1 / 7 : ℝ) * |α₁ - α₂| := fun U₁ U₂ hu₁ hu₂ hα => by
      have h1 : dist U₁ U₂ ≤ dist (bieleckiMap K α₁ C U₁) (bieleckiMap K α₁ C U₂) +
          dist (bieleckiMap K α₁ C U₂) (bieleckiMap K α₂ C U₂) := by
        calc dist U₁ U₂ ≤ dist U₁ (bieleckiMap K α₁ C U₂) + dist (bieleckiMap K α₁ C U₂) U₂ :=
              dist_triangle _ _ _
          _ = dist (bieleckiMap K α₁ C U₁) (bieleckiMap K α₁ C U₂) +
              dist (bieleckiMap K α₁ C U₂) (bieleckiMap K α₂ C U₂) := by
              rw [hu₁, hu₂]
      have h2 : dist (bieleckiMap K α₁ C U₁) (bieleckiMap K α₁ C U₂) ≤ (1 / 8 : ℝ) * dist U₁ U₂ :=
        bieleckiMap_dist hK h8 hh hC (α := α₁) U₁ U₂
      linarith
    exact haux H₁ H₂ hf₁ hf₂ hα_bd
  rw [ContinuousMap.dist_le (by positivity)]
  intro t; rw [Real.dist_eq, ivpSol_apply, ivpSol_apply]
  set E_t : ℝ := Real.exp ((20 * K ^ 2) * t.1)
  set E_1 : ℝ := Real.exp (20 * K ^ 2)
  have hsplit : (α₁ + E_t * H₁ t) - (α₂ + E_t * H₂ t) =
      (α₁ - α₂) + E_t * (H₁ t - H₂ t) := by ring
  rw [hsplit]
  have htri : |(α₁ - α₂) + E_t * (H₁ t - H₂ t)| ≤ |α₁ - α₂| + E_t * |H₁ t - H₂ t| := by
    have h0 := abs_add_le (α₁ - α₂) (E_t * (H₁ t - H₂ t))
    rw [abs_mul, abs_of_pos (Real.exp_pos ((20 * K ^ 2) * t.1))] at h0
    exact h0
  have hexp : E_t ≤ E_1 :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hL_pos.le t.2.2)
  have hhd : |H₁ t - H₂ t| ≤ (1 / 7 : ℝ) * |α₁ - α₂| := by
    have h0 : |H₁ t - H₂ t| ≤ dist H₁ H₂ := by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist t
    exact h0.trans hH_dist
  have hprod : E_t * |H₁ t - H₂ t| ≤ E_1 * ((1 / 7 : ℝ) * |α₁ - α₂|) :=
    mul_le_mul hexp hhd (abs_nonneg _) (Real.exp_pos _).le
  have h1e : |α₁ - α₂| ≤ E_1 * |α₁ - α₂| := by
    simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp hL_pos.le) (abs_nonneg (α₁ - α₂))
  have hnn : 0 ≤ E_1 * |α₁ - α₂| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  linarith

lemma ivpSol_hasDerivAt {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2) :
    let F := ivpSol K h α hK h8 hh C hC
    let Fext : ℝ → ℝ := fun t => α + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u)))
    (∀ x ∈ Icc (0 : ℝ) 1, F (projI x) = Fext x) ∧
    (∀ t : ℝ, HasDerivAt Fext ((1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (t * u) (F (projI (t * u)))) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => x * deriv Fext x)
      ((1 / 4 : ℝ) * radialRhs K (fun x => C (projI x)) t (F (projI t))) t) := by
  intro F Fext
  set ψ : ℝ → ℝ := fun x => radialRhs K (fun z => C (projI z)) x (F (projI x))
  have hψ_c : Continuous ψ := cont_radialRhs_single K C F
  set g : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..1, ψ (s * u)
  have hg_c : Continuous g := cont_param_int (hψ_c.comp (continuous_fst.mul continuous_snd))
  have hF_eq : ∀ x ∈ Icc (0 : ℝ) 1, F (projI x) = Fext x := fun x hx => by
    have h1 := ivpSol_eq hK h8 hh hC (α := α) ⟨x, hx⟩
    rw [projI_eq_mk hx]; exact h1
  have hF_d : ∀ t : ℝ, HasDerivAt Fext ((1 / 4 : ℝ) * g t) t := fun t => by
    have hd := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 t)
      (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt
    have hd' := (hasDerivAt_const t α).add (hd.const_mul (1 / 4 : ℝ))
    convert hd' using 1; simp
  refine ⟨hF_eq, hF_d, ?_⟩
  intro t _
  have hxg_all : ∀ x : ℝ, x * g x = ∫ w in (0 : ℝ)..x, ψ w := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · unfold g; simp [intervalIntegral.mul_integral_comp_mul_left]
  have hfun : (fun x => x * deriv Fext x) = fun x => (1 / 4 : ℝ) * ∫ w in (0 : ℝ)..x, ψ w := by
    funext x; rw [(hF_d x).deriv]
    calc x * ((1 / 4 : ℝ) * g x) = (1 / 4 : ℝ) * (x * g x) := by ring
      _ = (1 / 4 : ℝ) * ∫ w in (0 : ℝ)..x, ψ w := by rw [hxg_all x]
  rw [hfun]
  have hd := intervalIntegral.integral_hasDerivAt_right (hψ_c.intervalIntegrable 0 t)
    (hψ_c.stronglyMeasurableAtFilter _ _) hψ_c.continuousAt
  exact hd.const_mul (1 / 4 : ℝ)

lemma no_max_of_pos_rhs {φ ψ : ℝ → ℝ} (hφ_c : Continuous φ)
    (_hφ_d : ∀ t : ℝ, DifferentiableAt ℝ φ t)
    (hprod : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => x * deriv φ x) (ψ t) t)
    (hψ_c : Continuous ψ) (hd1 : deriv φ 1 = 0)
    {tm : ℝ} (htm : tm ∈ Icc (0 : ℝ) 1) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ φ tm)
    (hpos : 0 < ψ tm) : False := by
  have hnhd : ∀ᶠ t in 𝓝 tm, 0 < ψ t := (isOpen_lt continuous_const hψ_c).mem_nhds hpos
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 hnhd
  by_cases hlt : tm < 1
  · set r : ℝ := min 1 (tm + ε / 2)
    have htm_lt_r : tm < r := lt_min hlt (by linarith)
    have hr_le : r ≤ 1 := min_le_left _ _
    have htm_d : tm * deriv φ tm = 0 := by
      by_cases h0 : tm = 0
      · simp [h0]
      · have hloc : IsLocalMax φ tm := Filter.mem_of_superset
          (Icc_mem_nhds (lt_of_le_of_ne htm.1 (Ne.symm h0)) hlt) hmax
        rw [hloc.deriv_eq_zero, mul_zero]
    have hd_pos : ∀ t ∈ Ioc tm r, 0 < deriv φ t := fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hprod x (by
          rw [uIcc_of_le ht.1.le] at hx
          exact ⟨htm.1.trans hx.1, hx.2.trans (ht.2.trans hr_le)⟩))
        (hψ_c.intervalIntegrable tm t)
      rw [htm_d, sub_zero] at hftc
      have hint_pos : 0 < ∫ x in tm..t, ψ x := intervalIntegral.integral_pos ht.1 hψ_c.continuousOn
        (fun x hx => (hε (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          have : x ≤ tm + ε / 2 := hx.2.trans (ht.2.trans (min_le_right _ _))
          linarith)).le)
        ⟨t, ⟨ht.1.le, le_refl _⟩, hε (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          have : t ≤ tm + ε / 2 := ht.2.trans (min_le_right _ _)
          linarith)⟩
      have ht_pos : 0 < t := lt_of_le_of_lt htm.1 ht.1
      nlinarith
    have hsm : StrictMonoOn φ (Icc tm r) := strictMonoOn_of_deriv_pos (convex_Icc tm r)
      hφ_c.continuousOn (fun x hx => by
        rw [interior_Icc] at hx; exact hd_pos x ⟨hx.1, hx.2.le⟩)
    linarith [hsm ⟨le_refl _, htm_lt_r.le⟩ ⟨htm_lt_r.le, le_refl _⟩ htm_lt_r,
      hmax r ⟨htm.1.trans htm_lt_r.le, hr_le⟩]
  · have htm1 : tm = 1 := le_antisymm htm.2 (not_lt.1 hlt)
    subst htm1
    set l : ℝ := max 0 (1 - ε / 2)
    have hl_lt : l < 1 := max_lt (by norm_num) (by linarith)
    have hl_nn : 0 ≤ l := le_max_left _ _
    have hd_neg : ∀ t ∈ Ioo l 1, deriv φ t < 0 := fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hprod x (by
          rw [uIcc_of_le ht.2.le] at hx
          exact ⟨hl_nn.trans (ht.1.le.trans hx.1), hx.2⟩))
        (hψ_c.intervalIntegrable t 1)
      rw [hd1, mul_zero, zero_sub] at hftc
      have hint_pos : 0 < ∫ x in t..1, ψ x := intervalIntegral.integral_pos ht.2 hψ_c.continuousOn
        (fun x hx => (hε (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
          have : 1 - ε / 2 ≤ x := (le_max_right _ _).trans (ht.1.le.trans hx.1.le)
          linarith)).le)
        ⟨1, ⟨ht.2.le, le_refl _⟩, hε (by simp [hε_pos])⟩
      have ht_pos : 0 < t := lt_of_le_of_lt hl_nn ht.1
      nlinarith
    have hsa : StrictAntiOn φ (Icc l 1) := strictAntiOn_of_deriv_neg (convex_Icc l 1)
      hφ_c.continuousOn (fun x hx => by
        rw [interior_Icc] at hx; exact hd_neg x hx)
    linarith [hsa ⟨le_refl _, hl_lt.le⟩ ⟨hl_lt.le, le_refl _⟩ hl_lt,
      hmax l ⟨hl_nn, hl_lt.le⟩]

lemma cont_deriv_ext {K : ℝ} {C F : C(UnitI, ℝ)} {Fext : ℝ → ℝ}
    (hFd : ∀ t : ℝ, HasDerivAt Fext ((1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (t * u) (F (projI (t * u)))) t) :
    Continuous (deriv Fext) := by
  have heq : deriv Fext = fun t => (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (t * u) (F (projI (t * u))) :=
    funext fun t => (hFd t).deriv
  rw [heq]
  exact continuous_const.mul (cont_param_int ((cont_radialRhs_single K C F).comp (continuous_fst.mul continuous_snd)))

private lemma radialF_bounds_of_zero {K h α : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC0 : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2)
    (hα_zero : (∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) u (ivpSol K h α hK h8 hh C hC0 (projI u))) = 0) :
    ∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ ivpSol K h α hK h8 hh C hC0 t ∧
      ivpSol K h α hK h8 hh C hC0 t ≤ 1 := by
  set δ := 2 * h ^ 2 / K ^ 2
  have hδ_le : δ ≤ 1 / 32 := by
    unfold δ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨hF_eq, hF_d, hprod_d⟩ := ivpSol_hasDerivAt hK h8 hh hC0 (α := α)
  set F := ivpSol K h α hK h8 hh C hC0
  set Fext : ℝ → ℝ := fun t => α + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
    radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u)))
  have hF_c : Continuous Fext := continuous_iff_continuousAt.2 fun x => (hF_d x).continuousAt
  have hψ_c : Continuous (fun t => (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t))) :=
    continuous_const.mul (cont_radialRhs_single K C F)
  have hF'_1 : deriv Fext 1 = 0 := by
    have hd := (hF_d 1).deriv
    have hsimp : (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (1 * u) (F (projI (1 * u)))) =
        ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) u (F (projI u)) := by
      apply intervalIntegral.integral_congr; intro u _; simp
    rw [hd, hsimp, hα_zero, mul_zero]
  have hub : ∀ t : UnitI, F t ≤ 1 := by
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨(0 : ℝ), ⟨le_refl _, by norm_num⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) hF_c.continuousOn
    intro t
    by_contra hgt; push Not at hgt
    have hft : F t = Fext t.1 := by
      have h1 := hF_eq t.1 t.2; rw [projI_eq_mk t.2] at h1; exact h1
    have hmax_t : Fext t.1 ≤ Fext tm := hmax t.2
    have htm_gt : 1 < Fext tm := by linarith
    have hpos : 0 < (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) tm (F (projI tm)) := by
      rw [hF_eq tm htm]; unfold radialRhs
      have hcl : 1 < clampR (Fext tm) := by
        unfold clampR; exact lt_of_lt_of_le (lt_min (by norm_num) htm_gt) (le_max_right _ _)
      have hC2 : 0 ≤ tm * C (projI tm) ^ 2 := mul_nonneg htm.1 (sq_nonneg _)
      have h3 : 0 < K ^ 2 / 2 * (clampR (Fext tm) ^ 2 - 1) :=
        mul_pos (by positivity) (by nlinarith [hcl])
      exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    exact no_max_of_pos_rhs hF_c (fun x => (hF_d x).differentiableAt) hprod_d hψ_c hF'_1 htm hmax hpos
  have hlb : ∀ t : UnitI, 1 - δ ≤ F t := by
    obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
      (⟨(0 : ℝ), ⟨le_refl _, by norm_num⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) hF_c.continuousOn
    intro t
    by_contra hlt; push Not at hlt
    have hft : F t = Fext t.1 := by
      have h1 := hF_eq t.1 t.2; rw [projI_eq_mk t.2] at h1; exact h1
    have hmin_t : Fext tm ≤ Fext t.1 := hmin t.2
    have htm_lt : Fext tm < 1 - δ := by linarith
    have hpos : 0 < -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) tm (F (projI tm))) := by
      rw [hF_eq tm htm]; unfold radialRhs
      have hcl := clampR_mem (Fext tm)
      have hcu : clampR (Fext tm) ≤ 1 - δ := by
        unfold clampR; exact max_le (by linarith [hδ_le]) (min_le_of_right_le htm_lt.le)
      have hC2 : tm * C (projI tm) ^ 2 ≤ h ^ 2 / 4 := by
        have hct := hC0 (projI tm)
        have hsqc : C (projI tm) ^ 2 ≤ (h / 2) ^ 2 := pow_le_pow_left₀ hct.1 hct.2 2
        have hm1 : tm * C (projI tm) ^ 2 ≤ 1 * (h / 2) ^ 2 :=
          mul_le_mul htm.2 hsqc (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have hneg : K ^ 2 / 2 * (clampR (Fext tm) ^ 2 - 1) ≤ -(3 * h ^ 2 / 2) := by
        have hsq : clampR (Fext tm) ^ 2 - 1 ≤ -(δ * (2 - δ)) := by
          have h1 : clampR (Fext tm) ^ 2 ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (by linarith [hcl.1]) hcu 2
          linarith
        have hKd : K ^ 2 * δ = 2 * h ^ 2 := by unfold δ; field_simp [show K ≠ 0 by linarith]
        have hstep : K ^ 2 / 2 * (clampR (Fext tm) ^ 2 - 1) ≤ K ^ 2 / 2 * (-(δ * (2 - δ))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hstep2 : K ^ 2 / 2 * (-(δ * (2 - δ))) = -(h ^ 2 * (2 - δ)) :=
          calc K ^ 2 / 2 * (-(δ * (2 - δ)))
              = -(K ^ 2 * δ) * (2 - δ) / 2 := by ring
            _ = -(2 * h ^ 2) * (2 - δ) / 2 := by rw [hKd]
            _ = -(h ^ 2 * (2 - δ)) := by ring
        have hstep3 : -(h ^ 2 * (2 - δ)) ≤ -(3 * h ^ 2 / 2) := by
          have hm := mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) ≤ 2 - δ by linarith [hδ_le]) (sq_nonneg h)
          linarith
        exact hstep.trans (hstep2.le.trans hstep3)
      have hsum : tm * C (projI tm) ^ 2 + K ^ 2 / 2 * (clampR (Fext tm) ^ 2 - 1) < 0 := by
        have hhp : 0 < h ^ 2 := sq_pos_of_pos hh
        linarith
      have hnegp : (tm * C (projI tm) ^ 2 + K ^ 2 / 2 * (clampR (Fext tm) ^ 2 - 1)) * clampR (Fext tm) < 0 :=
        mul_neg_of_neg_of_pos hsum (by linarith [hcl.1])
      linarith
    have hneg_prod : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun y => y * deriv (fun z => -Fext z) y)
          (-((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) x (F (projI x)))) x := fun x hx => by
      have hd := (hprod_d x hx).neg
      have heq : (fun y => y * deriv (fun z => -Fext z) y) = fun y => -(y * deriv Fext y) := by
        funext y
        have hdy : deriv (fun z => -Fext z) y = -deriv Fext y :=
          (hF_d y).neg.deriv.trans (by rw [(hF_d y).deriv])
        rw [hdy]; ring
      rw [heq]; exact hd
    exact no_max_of_pos_rhs (φ := fun z => -Fext z) hF_c.neg (fun x => (hF_d x).neg.differentiableAt)
      hneg_prod hψ_c.neg (by
        have hd1 : deriv (fun z => -Fext z) 1 = -deriv Fext 1 :=
          (hF_d 1).neg.deriv.trans (by rw [(hF_d 1).deriv])
        rw [hd1, hF'_1, neg_zero]) htm
      (fun x hx => neg_le_neg (hmin hx)) hpos
  exact fun t => ⟨hlb t, hub t⟩

lemma radialF_exists {K h : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C : C(UnitI, ℝ)} (hC : ∀ t : UnitI, h / 4 ≤ C t ∧ C t ≤ h / 2) :
    ∃ F : C(UnitI, ℝ),
      (∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F t ∧ F t ≤ 1) ∧
      (∀ t : UnitI, F t = F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
        ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
          ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
            F (projI (s * u))) ∧
      (∫ u in (0 : ℝ)..1,
        (u * C (projI u) ^ 2 + K ^ 2 / 2 * (F (projI u) ^ 2 - 1)) * F (projI u)) = 0 := by
  have hC0 : ∀ t : UnitI, 0 ≤ C t ∧ C t ≤ h / 2 := fun t => ⟨by linarith [(hC t).1], (hC t).2⟩
  set δ : ℝ := 2 * h ^ 2 / K ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 32 := by
    unfold δ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let phi : ℝ → ℝ := fun α => ∫ u in (0 : ℝ)..1,
    radialRhs K (fun x => C (projI x)) u (ivpSol K h α hK h8 hh C hC0 (projI u))
  have hphi_cont : Continuous phi := by
    apply continuous_iff_continuousAt.2; intro α₀
    rw [Metric.continuousAt_iff]; intro ε hε
    set M := 10 * K ^ 2 * (2 * Real.exp (20 * K ^ 2))
    refine ⟨ε / (M + 1), by positivity, fun α hα => ?_⟩
    rw [Real.dist_eq] at hα ⊢
    have hc1 := cont_radialRhs_single K C (ivpSol K h α hK h8 hh C hC0)
    have hc2 := cont_radialRhs_single K C (ivpSol K h α₀ hK h8 hh C hC0)
    have hbd := abs_integral_sub_le (by norm_num : (0 : ℝ) ≤ 1) hc1 hc2
      (M := M * |α - α₀|) fun u hu => by
        calc |radialRhs K (fun x => C (projI x)) u (ivpSol K h α hK h8 hh C hC0 (projI u)) -
              radialRhs K (fun x => C (projI x)) u (ivpSol K h α₀ hK h8 hh C hC0 (projI u))|
            ≤ 10 * K ^ 2 * |ivpSol K h α hK h8 hh C hC0 (projI u) -
                ivpSol K h α₀ hK h8 hh C hC0 (projI u)| :=
              radialRhs_lip hK h8 hh (fun x _ => hC0 (projI x)) hu _ _
          _ ≤ 10 * K ^ 2 * dist (ivpSol K h α hK h8 hh C hC0) (ivpSol K h α₀ hK h8 hh C hC0) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
          _ ≤ M * |α - α₀| := by
              have := ivpSol_dist_alpha hK h8 hh hC0 (α₁ := α) (α₂ := α₀)
              unfold M; nlinarith
    have h1 : M * |α - α₀| < (M + 1) * (ε / (M + 1)) := by
      have : 0 ≤ M := by positivity
      nlinarith [abs_nonneg (α - α₀)]
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    change |(∫ u in (0 : ℝ)..1, _) - (∫ u in (0 : ℝ)..1, _)| < ε
    linarith
  have hphi_1 : 0 < phi 1 := by
    obtain ⟨hF_eq, hF_d, hprod_d⟩ := ivpSol_hasDerivAt hK h8 hh hC0 (α := 1)
    set F := ivpSol K h 1 hK h8 hh C hC0
    set Fext : ℝ → ℝ := fun t => 1 + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u)))
    have hF_c : Continuous Fext := continuous_iff_continuousAt.2 fun x => (hF_d x).continuousAt
    have hdF_c : Continuous (deriv Fext) := cont_deriv_ext (K := K) (C := C) (F := F) hF_d
    have hψ_c : Continuous (fun t => (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t))) :=
      continuous_const.mul (cont_radialRhs_single K C F)
    have hc_rhs := (cont_radialRhs_single K C F).comp (continuous_fst.mul continuous_snd)
    set T : ℝ := 1 / K ^ 2
    have hT_pos : 0 < T := by positivity
    have hT_le1 : T ≤ 1 := by unfold T; rw [div_le_one (by positivity)]; nlinarith
    have hinit : ∀ t ∈ Icc (0 : ℝ) T, 1 ≤ Fext t := by
      obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_refl _, hT_pos.le⟩⟩ hF_c.continuousOn
      by_contra hneg; push Not at hneg
      obtain ⟨t₁, ht₁, hlt₁⟩ := hneg
      have hmin_t1 : Fext tm ≤ Fext t₁ := hmin ht₁
      set M : ℝ := 1 - Fext tm
      have hM_pos : 0 < M := by unfold M; linarith
      have hF_lb : ∀ x ∈ Icc (0 : ℝ) T, 1 - M ≤ Fext x := fun x hx => by
        have hmx : Fext tm ≤ Fext x := hmin hx
        unfold M; linarith
      have hrhs_lb : ∀ x ∈ Icc (0 : ℝ) T, -(2 * K ^ 2 * M) ≤ radialRhs K (fun z => C (projI z)) x (F (projI x)) := fun x hx => by
        rw [hF_eq x ⟨hx.1, hx.2.trans hT_le1⟩]; unfold radialRhs
        have hcl := clampR_mem (Fext x)
        have h1 : 0 ≤ x * C (projI x) ^ 2 * clampR (Fext x) :=
          mul_nonneg (mul_nonneg hx.1 (sq_nonneg _)) (by linarith [hcl.1])
        have h2 : -(2 * M) ≤ clampR (Fext x) ^ 2 - 1 := by
          by_cases hge : 1 ≤ Fext x
          · have : 1 ≤ clampR (Fext x) := by unfold clampR; exact le_max_of_le_right (le_min (by norm_num) hge)
            nlinarith
          · push Not at hge
            have hcl_lb : 1 - M ≤ clampR (Fext x) := by
              unfold clampR
              exact le_max_of_le_right (le_min (by linarith [hM_pos]) (hF_lb x hx))
            nlinarith [hcl.1, hcl_lb, hM_pos]
        have h4 : -(K ^ 2 * M) ≤ K ^ 2 / 2 * (clampR (Fext x) ^ 2 - 1) := by nlinarith [sq_nonneg K]
        have h3 : -(2 * K ^ 2 * M) ≤ (K ^ 2 / 2 * (clampR (Fext x) ^ 2 - 1)) * clampR (Fext x) := by
          have hm1 : -(K ^ 2 * M) * clampR (Fext x) ≤ (K ^ 2 / 2 * (clampR (Fext x) ^ 2 - 1)) * clampR (Fext x) :=
            mul_le_mul_of_nonneg_right h4 (by linarith [hcl.1])
          have hm2 : -(2 * K ^ 2 * M) ≤ -(K ^ 2 * M) * clampR (Fext x) := by
            have := mul_le_mul_of_nonneg_left hcl.2 (show (0 : ℝ) ≤ K ^ 2 * M by positivity)
            linarith
          exact hm2.trans hm1
        linarith
      have hint_lb : -(2 * K ^ 2 * M * tm) ≤ ∫ s in (0 : ℝ)..tm, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun z => C (projI z)) (s * u) (F (projI (s * u))) := by
        calc -(2 * K ^ 2 * M * tm) = ∫ _s in (0 : ℝ)..tm, (-(2 * K ^ 2 * M)) := by simp; ring
          _ ≤ _ := intervalIntegral.integral_mono_on htm.1 (continuous_const.intervalIntegrable _ _)
              ((cont_param_int hc_rhs).intervalIntegrable _ _)
              fun s hs => by
                calc -(2 * K ^ 2 * M) = ∫ _u in (0 : ℝ)..1, (-(2 * K ^ 2 * M)) := by simp
                  _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
                      ((hc_rhs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
                      fun u hu => hrhs_lb (s * u) ⟨mul_nonneg hs.1 hu.1, by nlinarith [hs.2, htm.2, hu.1, hu.2]⟩
      have htm_K : K ^ 2 * tm ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < K ^ 2)).1 htm.2; linarith
      have hFtm : Fext tm = 1 + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..tm, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun z => C (projI z)) (s * u) (F (projI (s * u))) := rfl
      have hM_def : M = 1 - Fext tm := rfl
      have hq : -(2 * K ^ 2 * M * tm) ≥ -(2 * M) := by
        have := mul_le_mul_of_nonneg_right htm_K (show (0 : ℝ) ≤ 2 * M by positivity)
        linarith
      linarith
    have hTp : 0 < T * deriv Fext T := by
      have hpos_int : 0 < ∫ t in (0 : ℝ)..T, (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t)) := by
        apply intervalIntegral.integral_pos hT_pos hψ_c.continuousOn
        · intro t ht
          rw [hF_eq t ⟨ht.1.le, ht.2.trans hT_le1⟩]; unfold radialRhs
          have h1t : 1 ≤ clampR (Fext t) := by
            unfold clampR; exact le_max_of_le_right (le_min (by norm_num) (hinit t ⟨ht.1.le, ht.2⟩))
          have h2t : 0 ≤ t * C (projI t) ^ 2 := mul_nonneg ht.1.le (sq_nonneg _)
          have h3t : 0 ≤ K ^ 2 / 2 * (clampR (Fext t) ^ 2 - 1) :=
            mul_nonneg (by positivity) (by nlinarith [h1t])
          exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
        · refine ⟨T, ⟨hT_pos.le, le_refl _⟩, ?_⟩
          rw [hF_eq T ⟨hT_pos.le, hT_le1⟩]; unfold radialRhs
          have h1t : 1 ≤ clampR (Fext T) := by
            unfold clampR; exact le_max_of_le_right (le_min (by norm_num) (hinit T ⟨hT_pos.le, le_refl _⟩))
          have h2t : 0 < T * C (projI T) ^ 2 := mul_pos hT_pos (by have := (hC (projI T)).1; nlinarith)
          have h3t : 0 ≤ K ^ 2 / 2 * (clampR (Fext T) ^ 2 - 1) :=
            mul_nonneg (by positivity) (by nlinarith [h1t])
          exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hprod_d t (by rw [uIcc_of_le hT_pos.le] at ht; exact ⟨ht.1, ht.2.trans hT_le1⟩))
        (hψ_c.intervalIntegrable _ _)
      simp only [zero_mul, sub_zero] at hftc
      linarith
    have hdp_pos : 0 < deriv Fext 1 := by
      by_contra hneg; push Not at hneg
      set S : Set ℝ := {t | t ∈ Icc T 1 ∧ deriv Fext t ≤ 0}
      have hS_ne : S.Nonempty := ⟨1, ⟨⟨hT_le1, le_refl _⟩, hneg⟩⟩
      have hS_bd : BddBelow S := ⟨T, fun _ hx => hx.1.1⟩
      set t₀ := sInf S
      have ht₀_mem : t₀ ∈ S :=
        IsClosed.csInf_mem (isClosed_Icc.inter (isClosed_le hdF_c continuous_const)) hS_ne hS_bd
      have hT_lt : T < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (fun heq => by
        rw [← heq] at ht₀_mem; nlinarith [ht₀_mem.2, hTp, hT_pos])
      have hderiv_ge0 : ∀ t ∈ Ico T t₀, 0 ≤ deriv Fext t := fun t ht => by
        by_contra hlt; push Not at hlt
        have := csInf_le hS_bd
          (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hlt.le⟩)
        linarith [ht.2]
      have hmono_F : ∀ t ∈ Icc T t₀, 1 ≤ Fext t := fun t ht => by
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc T t₀) hF_c.continuousOn
          (fun x _ => (hF_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by rw [interior_Icc] at hx; exact hderiv_ge0 x ⟨hx.1.le, hx.2⟩)
        exact (hinit T ⟨hT_pos.le, le_refl _⟩).trans (hm ⟨le_refl _, hT_lt.le⟩ ht ht.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hprod_d t (by rw [uIcc_of_le hT_lt.le] at ht; exact ⟨hT_pos.le.trans ht.1, ht.2.trans ht₀_mem.1.2⟩))
        (hψ_c.intervalIntegrable T t₀)
      have hint_nn : 0 ≤ ∫ t in T..t₀, (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t)) :=
        intervalIntegral.integral_nonneg hT_lt.le fun t ht => by
          rw [hF_eq t ⟨hT_pos.le.trans ht.1, ht.2.trans ht₀_mem.1.2⟩]; unfold radialRhs
          have h1t : 1 ≤ clampR (Fext t) := by
            unfold clampR; exact le_max_of_le_right (le_min (by norm_num) (hmono_F t ht))
          have h2t : 0 ≤ t * C (projI t) ^ 2 := mul_nonneg (hT_pos.le.trans ht.1) (sq_nonneg _)
          have h3t : 0 ≤ K ^ 2 / 2 * (clampR (Fext t) ^ 2 - 1) :=
            mul_nonneg (by positivity) (by nlinarith [h1t])
          exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
      have ht0_le : t₀ * deriv Fext t₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hT_pos.le.trans hT_lt.le) ht₀_mem.2
      linarith
    have hphi_eq : phi 1 = 4 * deriv Fext 1 := by
      have hd := (hF_d 1).deriv
      have hsimp : (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (1 * u) (F (projI (1 * u)))) = phi 1 := by
        show _ = ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) u (F (projI u))
        apply intervalIntegral.integral_congr; intro u _; simp
      rw [hsimp] at hd; linarith
    linarith
  have hphi_0 : phi (1 - δ) < 0 := by
    obtain ⟨hF_eq, hF_d, hprod_d⟩ := ivpSol_hasDerivAt hK h8 hh hC0 (α := 1 - δ)
    set F := ivpSol K h (1 - δ) hK h8 hh C hC0
    set Fext : ℝ → ℝ := fun t => (1 - δ) + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u)))
    have hF_c : Continuous Fext := continuous_iff_continuousAt.2 fun x => (hF_d x).continuousAt
    have hdF_c : Continuous (deriv Fext) := cont_deriv_ext (K := K) (C := C) (F := F) hF_d
    have hψ_c : Continuous (fun t => (1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t))) :=
      continuous_const.mul (cont_radialRhs_single K C F)
    have hc_rhs := (cont_radialRhs_single K C F).comp (continuous_fst.mul continuous_snd)
    have hrhs_neg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, y ≤ 1 - δ →
        radialRhs K (fun z => C (projI z)) t y < 0 := fun t ht y hy => by
      unfold radialRhs
      have hcl := clampR_mem y
      have hcu : clampR y ≤ 1 - δ := by
        unfold clampR; exact max_le (by linarith [hδ_le]) (min_le_of_right_le hy)
      have hC2 : t * C (projI t) ^ 2 ≤ h ^ 2 / 4 := by
        have hct := hC0 (projI t)
        have := mul_le_mul ht.2 (pow_le_pow_left₀ hct.1 hct.2 2) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have hneg : K ^ 2 / 2 * (clampR y ^ 2 - 1) ≤ -(3 * h ^ 2 / 2) := by
        have hsq : clampR y ^ 2 - 1 ≤ -(δ * (2 - δ)) := by nlinarith [hcu, hcl.1]
        have hKd : K ^ 2 * δ = 2 * h ^ 2 := by unfold δ; field_simp [show K ≠ 0 by linarith]
        have h2d : (3 / 2 : ℝ) ≤ 2 - δ := by linarith [hδ_le]
        have hstep := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ K ^ 2 / 2 by positivity)
        have hstep2 : K ^ 2 / 2 * (-(δ * (2 - δ))) = -(h ^ 2 * (2 - δ)) := by nlinarith [hKd]
        rw [hstep2] at hstep; nlinarith [h2d, sq_nonneg h]
      have hsum : t * C (projI t) ^ 2 + K ^ 2 / 2 * (clampR y ^ 2 - 1) < 0 := by nlinarith [hC2, hneg, hh]
      exact mul_neg_of_neg_of_pos hsum (by linarith [hcl.1])
    set T : ℝ := 1 / (20 * K ^ 2)
    have hT_pos : 0 < T := by positivity
    have hT_le1 : T ≤ 1 := by unfold T; rw [div_le_one (by positivity)]; nlinarith
    have hinit : ∀ t ∈ Icc (0 : ℝ) T, Fext t ≤ 1 - δ := by
      obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_refl _, hT_pos.le⟩⟩ hF_c.continuousOn
      by_contra hneg; push Not at hneg
      obtain ⟨t₁, ht₁, hgt₁⟩ := hneg
      have hmax_t1 : Fext t₁ ≤ Fext tm := hmax ht₁
      set M : ℝ := Fext tm - (1 - δ)
      have hM_pos : 0 < M := by unfold M; linarith
      have hF_ub : ∀ x ∈ Icc (0 : ℝ) T, Fext x ≤ (1 - δ) + M := fun x hx => by
        have hmx : Fext x ≤ Fext tm := hmax hx
        unfold M; linarith
      have hrhs_ub : ∀ x ∈ Icc (0 : ℝ) T, radialRhs K (fun z => C (projI z)) x (F (projI x)) ≤ 10 * K ^ 2 * M := fun x hx => by
        rw [hF_eq x ⟨hx.1, hx.2.trans hT_le1⟩]
        by_cases hle : Fext x ≤ 1 - δ
        · linarith [hrhs_neg x ⟨hx.1, hx.2.trans hT_le1⟩ (Fext x) hle, show 0 ≤ 10 * K ^ 2 * M by positivity]
        · push Not at hle
          have hlip := radialRhs_lip hK h8 hh (fun z _ => hC0 (projI z)) ⟨hx.1, hx.2.trans hT_le1⟩ (Fext x) (1 - δ)
          have h0 := hrhs_neg x ⟨hx.1, hx.2.trans hT_le1⟩ (1 - δ) le_rfl
          have hdx : |Fext x - (1 - δ)| ≤ M := by rw [abs_of_pos (by linarith)]; linarith [hF_ub x hx]
          have hup := (abs_le.1 hlip).2
          have hm := mul_le_mul_of_nonneg_left hdx (show (0 : ℝ) ≤ 10 * K ^ 2 by positivity)
          linarith
      have hint_ub : ∫ s in (0 : ℝ)..tm, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun z => C (projI z)) (s * u) (F (projI (s * u))) ≤ 10 * K ^ 2 * M * tm := by
        calc _ ≤ ∫ _s in (0 : ℝ)..tm, (10 * K ^ 2 * M) :=
              intervalIntegral.integral_mono_on htm.1
                ((cont_param_int hc_rhs).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _)
                fun s hs => by
                  calc _ ≤ ∫ _u in (0 : ℝ)..1, (10 * K ^ 2 * M) :=
                        intervalIntegral.integral_mono_on (by norm_num)
                          ((hc_rhs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
                          (continuous_const.intervalIntegrable _ _)
                          fun u hu => hrhs_ub (s * u) ⟨mul_nonneg hs.1 hu.1, by nlinarith [hs.2, htm.2, hu.1, hu.2]⟩
                    _ = 10 * K ^ 2 * M := by simp
          _ = 10 * K ^ 2 * M * tm := by simp; ring
      have htm_K : 20 * K ^ 2 * tm ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * K ^ 2)).1 htm.2; linarith
      have hFtm : Fext tm = (1 - δ) + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..tm, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun z => C (projI z)) (s * u) (F (projI (s * u))) := rfl
      have hM_def : M = Fext tm - (1 - δ) := rfl
      have hq : 10 * K ^ 2 * M * tm ≤ M / 2 := by
        have := mul_le_mul_of_nonneg_right htm_K (show (0 : ℝ) ≤ M / 2 by positivity)
        linarith
      linarith
    have hTp : T * deriv Fext T < 0 := by
      have hpos_int : 0 < ∫ t in (0 : ℝ)..T, -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t))) := by
        apply intervalIntegral.integral_pos hT_pos hψ_c.neg.continuousOn
        · intro t ht
          change 0 ≤ -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t)))
          rw [hF_eq t ⟨ht.1.le, ht.2.trans hT_le1⟩]
          linarith [hrhs_neg t ⟨ht.1.le, ht.2.trans hT_le1⟩ (Fext t) (hinit t ⟨ht.1.le, ht.2⟩)]
        · refine ⟨T, ⟨hT_pos.le, le_refl _⟩, ?_⟩
          change 0 < -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) T (F (projI T)))
          rw [hF_eq T ⟨hT_pos.le, hT_le1⟩]
          linarith [hrhs_neg T ⟨hT_pos.le, hT_le1⟩ (Fext T) (hinit T ⟨hT_pos.le, le_refl _⟩)]
      rw [intervalIntegral.integral_neg] at hpos_int
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hprod_d t (by rw [uIcc_of_le hT_pos.le] at ht; exact ⟨ht.1, ht.2.trans hT_le1⟩))
        (hψ_c.intervalIntegrable _ _)
      simp only [zero_mul, sub_zero] at hftc
      linarith
    have hdp_neg : deriv Fext 1 < 0 := by
      by_contra hpos; push Not at hpos
      set S : Set ℝ := {t | t ∈ Icc T 1 ∧ 0 ≤ deriv Fext t}
      have hS_ne : S.Nonempty := ⟨1, ⟨⟨hT_le1, le_refl _⟩, hpos⟩⟩
      have hS_bd : BddBelow S := ⟨T, fun _ hx => hx.1.1⟩
      set t₀ := sInf S
      have ht₀_mem : t₀ ∈ S :=
        IsClosed.csInf_mem (isClosed_Icc.inter (isClosed_le continuous_const hdF_c)) hS_ne hS_bd
      have hT_lt : T < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (fun heq => by
        rw [← heq] at ht₀_mem; nlinarith [ht₀_mem.2, hTp, hT_pos])
      have hderiv_le0 : ∀ t ∈ Ico T t₀, deriv Fext t ≤ 0 := fun t ht => by
        by_contra hgt; push Not at hgt
        have := csInf_le hS_bd
          (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hgt.le⟩)
        linarith [ht.2]
      have hanti_F : ∀ t ∈ Icc T t₀, Fext t ≤ 1 - δ := fun t ht => by
        have hm := antitoneOn_of_deriv_nonpos (convex_Icc T t₀) hF_c.continuousOn
          (fun x _ => (hF_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by rw [interior_Icc] at hx; exact hderiv_le0 x ⟨hx.1.le, hx.2⟩)
        exact (hm ⟨le_refl _, hT_lt.le⟩ ht ht.1).trans (hinit T ⟨hT_pos.le, le_refl _⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hprod_d t (by rw [uIcc_of_le hT_lt.le] at ht; exact ⟨hT_pos.le.trans ht.1, ht.2.trans ht₀_mem.1.2⟩))
        (hψ_c.intervalIntegrable T t₀)
      have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hT_lt.le
        (f := fun t => -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t))))
        fun t ht => by
          change 0 ≤ -((1 / 4 : ℝ) * radialRhs K (fun z => C (projI z)) t (F (projI t)))
          rw [hF_eq t ⟨hT_pos.le.trans ht.1, ht.2.trans ht₀_mem.1.2⟩]
          linarith [hrhs_neg t ⟨hT_pos.le.trans ht.1, ht.2.trans ht₀_mem.1.2⟩ (Fext t) (hanti_F t ht)]
      rw [intervalIntegral.integral_neg] at hnn
      have ht0_ge : 0 ≤ t₀ * deriv Fext t₀ := mul_nonneg (hT_pos.le.trans hT_lt.le) ht₀_mem.2
      linarith
    have hphi_eq : phi (1 - δ) = 4 * deriv Fext 1 := by
      have hd := (hF_d 1).deriv
      have hsimp : (∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) (1 * u) (F (projI (1 * u)))) = phi (1 - δ) := by
        show _ = ∫ u in (0 : ℝ)..1, radialRhs K (fun x => C (projI x)) u (F (projI u))
        apply intervalIntegral.integral_congr; intro u _; simp
      rw [hsimp] at hd; linarith
    linarith
  have hmem : (0 : ℝ) ∈ Icc (phi (1 - δ)) (phi 1) := ⟨hphi_0.le, hphi_1.le⟩
  obtain ⟨α, _, hα_zero⟩ := intermediate_value_Icc (by linarith : 1 - δ ≤ 1) hphi_cont.continuousOn hmem
  set F := ivpSol K h α hK h8 hh C hC0
  have hF_bounds : ∀ t : UnitI, 1 - δ ≤ F t ∧ F t ≤ 1 :=
    radialF_bounds_of_zero hK h8 hh hC0 hα_zero
  refine ⟨F, hF_bounds, ?_, ?_⟩
  · intro t
    have heq_int : (∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
          radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u)))) =
        ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
          ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
            F (projI (s * u)) := by
      apply intervalIntegral.integral_congr; intro s _
      apply intervalIntegral.integral_congr; intro u _
      have hb := hF_bounds (projI (s * u))
      dsimp only; unfold radialRhs; rw [clampR_eq_self (by linarith [hb.1, hδ_le]) (by linarith [hb.2])]
    have h0 : F ⟨0, ⟨le_refl _, by norm_num⟩⟩ = α := ivpSol_zero hK h8 hh hC0 (α := α)
    have h1 := ivpSol_eq hK h8 hh hC0 t (α := α)
    change F t = α + (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
      radialRhs K (fun x => C (projI x)) (s * u) (F (projI (s * u))) at h1
    rw [h1, h0, heq_int]
  · have : (∫ u in (0 : ℝ)..1, (u * C (projI u) ^ 2 + K ^ 2 / 2 * (F (projI u) ^ 2 - 1)) * F (projI u)) = phi α := by
      unfold phi; apply intervalIntegral.integral_congr; intro u _
      have hb := hF_bounds (projI u)
      dsimp only; unfold radialRhs; rw [clampR_eq_self (by linarith [hb.1, hδ_le]) (by linarith [hb.2])]
    rw [this, hα_zero]

lemma radialF_ext_derivs {K : ℝ} {C F : C(UnitI, ℝ)}
    (hFeq : ∀ t : UnitI, F t = F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
          F (projI (s * u)))
    (hFbc : (∫ u in (0 : ℝ)..1,
      (u * C (projI u) ^ 2 + K ^ 2 / 2 * (F (projI u) ^ 2 - 1)) * F (projI u)) = 0) :
    let ψ : ℝ → ℝ := fun x => (1 / 4 : ℝ) *
      (x * C (projI x) ^ 2 + K ^ 2 / 2 * (F (projI x) ^ 2 - 1)) * F (projI x)
    let Fext : ℝ → ℝ := fun t => F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
        ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
          F (projI (s * u))
    (∀ x ∈ Icc (0 : ℝ) 1, Fext x = F (projI x)) ∧
    Continuous Fext ∧
    Continuous ψ ∧
    (∀ t : ℝ, HasDerivAt Fext ((1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1,
      ((t * u) * C (projI (t * u)) ^ 2 + K ^ 2 / 2 * (F (projI (t * u)) ^ 2 - 1)) *
        F (projI (t * u))) t) ∧
    Continuous (deriv Fext) ∧
    deriv Fext 1 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => x * deriv Fext x) (ψ t) t) := by
  intro ψ Fext
  set qf : ℝ → ℝ := fun x => (x * C (projI x) ^ 2 + K ^ 2 / 2 * (F (projI x) ^ 2 - 1)) * F (projI x)
  have hC_p : Continuous (fun x : ℝ => C (projI x)) := C.continuous.comp projI_cont
  have hF_p : Continuous (fun x : ℝ => F (projI x)) := F.continuous.comp projI_cont
  have hqf_c : Continuous qf :=
    ((continuous_id.mul (hC_p.pow 2)).add (continuous_const.mul ((hF_p.pow 2).sub continuous_const))).mul hF_p
  have hψ_c : Continuous ψ := by
    have : ψ = fun x => (1 / 4 : ℝ) * qf x := by funext x; unfold ψ qf; ring
    rw [this]; exact continuous_const.mul hqf_c
  set g : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..1, qf (s * u)
  have hg_c : Continuous g := cont_param_int (hqf_c.comp (continuous_fst.mul continuous_snd))
  have hFd : ∀ t : ℝ, HasDerivAt Fext ((1 / 4 : ℝ) * g t) t := fun t => by
    have hd := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 t)
      (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt
    convert (hasDerivAt_const t (F ⟨0, ⟨le_refl _, by norm_num⟩⟩)).add (hd.const_mul (1 / 4 : ℝ)) using 1; simp
  have hdF_c : Continuous (deriv Fext) := by
    rw [show deriv Fext = fun t => (1 / 4 : ℝ) * g t from funext fun t => (hFd t).deriv]
    exact continuous_const.mul hg_c
  have hF1 : deriv Fext 1 = 0 := by
    rw [(hFd 1).deriv]; unfold g qf
    have : (∫ u in (0 : ℝ)..1, ((1 * u) * C (projI (1 * u)) ^ 2 + K ^ 2 / 2 * (F (projI (1 * u)) ^ 2 - 1)) *
        F (projI (1 * u))) = ∫ u in (0 : ℝ)..1, (u * C (projI u) ^ 2 + K ^ 2 / 2 * (F (projI u) ^ 2 - 1)) * F (projI u) := by
      apply intervalIntegral.integral_congr; intro u _; simp
    rw [this, hFbc, mul_zero]
  refine ⟨fun x hx => by rw [projI_eq_mk hx]; exact (hFeq ⟨x, hx⟩).symm,
    continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt,
    hψ_c, hFd, hdF_c, hF1, ?_⟩
  intro t _
  have hxg : ∀ x : ℝ, x * g x = ∫ w in (0 : ℝ)..x, qf w := fun x => by
    unfold g; simp [intervalIntegral.mul_integral_comp_mul_left]
  have hfun : (fun x => x * deriv Fext x) = fun x => (1 / 4 : ℝ) * ∫ w in (0 : ℝ)..x, qf w := by
    funext x; rw [(hFd x).deriv]
    calc x * ((1 / 4 : ℝ) * g x) = (1 / 4 : ℝ) * (x * g x) := by ring
      _ = (1 / 4 : ℝ) * ∫ w in (0 : ℝ)..x, qf w := by rw [hxg x]
  rw [hfun]
  have hd := intervalIntegral.integral_hasDerivAt_right (hqf_c.intervalIntegrable 0 t)
    (hqf_c.stronglyMeasurableAtFilter _ _) hqf_c.continuousAt
  convert hd.const_mul (1 / 4 : ℝ) using 1
  unfold ψ qf; ring

lemma radialF_lip {K h : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C₁ C₂ F₁ F₂ : C(UnitI, ℝ)}
    (hC₁ : ∀ t : UnitI, 0 ≤ C₁ t ∧ C₁ t ≤ h / 2)
    (hC₂ : ∀ t : UnitI, 0 ≤ C₂ t ∧ C₂ t ≤ h / 2)
    (hF₁_bd : ∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F₁ t ∧ F₁ t ≤ 1)
    (hF₂_bd : ∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F₂ t ∧ F₂ t ≤ 1)
    (hF₁_eq : ∀ t : UnitI, F₁ t = F₁ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        ((s * u) * C₁ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F₁ (projI (s * u)) ^ 2 - 1)) * F₁ (projI (s * u)))
    (hF₂_eq : ∀ t : UnitI, F₂ t = F₂ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
        ((s * u) * C₂ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F₂ (projI (s * u)) ^ 2 - 1)) * F₂ (projI (s * u)))
    (hF₁_bc : (∫ u in (0 : ℝ)..1, (u * C₁ (projI u) ^ 2 + K ^ 2 / 2 * (F₁ (projI u) ^ 2 - 1)) * F₁ (projI u)) = 0)
    (hF₂_bc : (∫ u in (0 : ℝ)..1, (u * C₂ (projI u) ^ 2 + K ^ 2 / 2 * (F₂ (projI u) ^ 2 - 1)) * F₂ (projI u)) = 0) :
    dist F₁ F₂ ≤ (2 * h / K ^ 2) * dist C₁ C₂ := by
  have hδ_le : 2 * h ^ 2 / K ^ 2 ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h_one_side : ∀ (A₁ A₂ B₁ B₂ : C(UnitI, ℝ)),
      (∀ t : UnitI, 0 ≤ A₁ t ∧ A₁ t ≤ h / 2) →
      (∀ t : UnitI, 0 ≤ A₂ t ∧ A₂ t ≤ h / 2) →
      (∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ B₁ t ∧ B₁ t ≤ 1) →
      (∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ B₂ t ∧ B₂ t ≤ 1) →
      (∀ t : UnitI, B₁ t = B₁ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
        ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
          ((s * u) * A₁ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (B₁ (projI (s * u)) ^ 2 - 1)) * B₁ (projI (s * u))) →
      (∀ t : UnitI, B₂ t = B₂ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
        ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
          ((s * u) * A₂ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (B₂ (projI (s * u)) ^ 2 - 1)) * B₂ (projI (s * u))) →
      (∫ u in (0 : ℝ)..1, (u * A₁ (projI u) ^ 2 + K ^ 2 / 2 * (B₁ (projI u) ^ 2 - 1)) * B₁ (projI u)) = 0 →
      (∫ u in (0 : ℝ)..1, (u * A₂ (projI u) ^ 2 + K ^ 2 / 2 * (B₂ (projI u) ^ 2 - 1)) * B₂ (projI u)) = 0 →
      ∀ t : UnitI, B₁ t - B₂ t ≤ (2 * h / K ^ 2) * dist A₁ A₂ := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ hB₁_eq hB₂_eq hB₁_bc hB₂_bc t
    obtain ⟨he1, hc1, hψ1_c, hd1, _, hbc1, hp1⟩ := radialF_ext_derivs hB₁_eq hB₁_bc
    obtain ⟨he2, hc2, hψ2_c, hd2, _, hbc2, hp2⟩ := radialF_ext_derivs hB₂_eq hB₂_bc
    set E1 : ℝ → ℝ := fun x => B₁ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1,
        ((s * u) * A₁ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (B₁ (projI (s * u)) ^ 2 - 1)) * B₁ (projI (s * u))
    set E2 : ℝ → ℝ := fun x => B₂ ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1,
        ((s * u) * A₂ (projI (s * u)) ^ 2 + K ^ 2 / 2 * (B₂ (projI (s * u)) ^ 2 - 1)) * B₂ (projI (s * u))
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun x => E1 x - E2 x)
      (⟨(0 : ℝ), ⟨le_refl _, by norm_num⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) (hc1.sub hc2).continuousOn
    by_contra hgt; push Not at hgt
    have hE1t : E1 t.1 = B₁ t := by rw [he1 t.1 t.2, projI_eq_mk t.2]
    have hE2t : E2 t.1 = B₂ t := by rw [he2 t.1 t.2, projI_eq_mk t.2]
    have hmax_t : E1 t.1 - E2 t.1 ≤ E1 tm - E2 tm := hmax t.2
    have hM_gt : (2 * h / K ^ 2) * dist A₁ A₂ < E1 tm - E2 tm := by linarith
    have hM_pos : 0 < E1 tm - E2 tm := lt_of_le_of_lt (by positivity) hM_gt
    set p : UnitI := projI tm
    have hE1 : E1 tm = B₁ p := he1 tm htm
    have hE2 : E2 tm = B₂ p := he2 tm htm
    have hpos : 0 < (1 / 4 : ℝ) * (tm * A₁ p ^ 2 + K ^ 2 / 2 * (B₁ p ^ 2 - 1)) * B₁ p -
        (1 / 4 : ℝ) * (tm * A₂ p ^ 2 + K ^ 2 / 2 * (B₂ p ^ 2 - 1)) * B₂ p := by
      have ha1 := hA₁ p; have ha2 := hA₂ p
      have hb1 := hB₁ p; have hb2 := hB₂ p
      have hb1_nn : 0 ≤ B₁ p := by linarith [hb1.1, hδ_le]
      have hCdiff : |A₁ p ^ 2 - A₂ p ^ 2| ≤ h * dist A₁ A₂ := by
        rw [show A₁ p ^ 2 - A₂ p ^ 2 = (A₁ p + A₂ p) * (A₁ p - A₂ p) by ring, abs_mul,
          abs_of_nonneg (by linarith [ha1.1, ha2.1])]
        exact mul_le_mul (by linarith [ha1.2, ha2.2])
          ((Real.dist_eq _ _).symm ▸ ContinuousMap.dist_apply_le_dist p) (abs_nonneg _) hh.le
      have ht1 : -(h * dist A₁ A₂) ≤ tm * (A₁ p ^ 2 - A₂ p ^ 2) * B₁ p := by
        have h1 : |tm * (A₁ p ^ 2 - A₂ p ^ 2) * B₁ p| ≤ h * dist A₁ A₂ := by
          rw [abs_mul, abs_mul, abs_of_nonneg htm.1, abs_of_nonneg hb1_nn]
          have hm1 : tm * |A₁ p ^ 2 - A₂ p ^ 2| ≤ h * dist A₁ A₂ := by
            have := mul_le_mul htm.2 hCdiff (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
            linarith
          have hm2 := mul_le_mul hm1 hb1.2 hb1_nn (by positivity)
          linarith
        linarith [(abs_le.1 h1).1]
      have ht2 : 0 ≤ tm * A₂ p ^ 2 * (B₁ p - B₂ p) :=
        mul_nonneg (mul_nonneg htm.1 (sq_nonneg _)) (by linarith [hM_pos, hE1, hE2])
      have hfac : (1 : ℝ) ≤ B₁ p ^ 2 + B₁ p * B₂ p + B₂ p ^ 2 - 1 := by
        have : 3 / 4 ≤ B₁ p := by linarith [hb1.1, hδ_le]
        have : 3 / 4 ≤ B₂ p := by linarith [hb2.1, hδ_le]
        nlinarith
      have ht3 : K ^ 2 / 2 * (B₁ p - B₂ p) ≤ K ^ 2 / 2 * ((B₁ p ^ 2 - 1) * B₁ p - (B₂ p ^ 2 - 1) * B₂ p) := by
        have heq : (B₁ p ^ 2 - 1) * B₁ p - (B₂ p ^ 2 - 1) * B₂ p =
            (B₁ p ^ 2 + B₁ p * B₂ p + B₂ p ^ 2 - 1) * (B₁ p - B₂ p) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by linarith [hM_pos, hE1, hE2]) hfac) (by positivity)
      have hKM : h * dist A₁ A₂ < K ^ 2 / 2 * (B₁ p - B₂ p) := by
        have h1 : 2 * h * dist A₁ A₂ < K ^ 2 * (E1 tm - E2 tm) := by
          have hmul : (2 * h * dist A₁ A₂) / K ^ 2 < E1 tm - E2 tm := by
            have heq : (2 * h * dist A₁ A₂) / K ^ 2 = (2 * h / K ^ 2) * dist A₁ A₂ := by ring
            linarith
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < K ^ 2)).1 hmul
          linarith
        rw [hE1, hE2] at h1; linarith
      have hsplit : (tm * A₁ p ^ 2 + K ^ 2 / 2 * (B₁ p ^ 2 - 1)) * B₁ p -
          (tm * A₂ p ^ 2 + K ^ 2 / 2 * (B₂ p ^ 2 - 1)) * B₂ p =
          tm * (A₁ p ^ 2 - A₂ p ^ 2) * B₁ p + tm * A₂ p ^ 2 * (B₁ p - B₂ p) +
          K ^ 2 / 2 * ((B₁ p ^ 2 - 1) * B₁ p - (B₂ p ^ 2 - 1) * B₂ p) := by ring
      linarith [hsplit, ht1, ht2, ht3, hKM]
    exact no_max_of_pos_rhs (φ := fun x => E1 x - E2 x)
      (hc1.sub hc2) (fun x => (hd1 x).differentiableAt.sub (hd2 x).differentiableAt)
      (fun x hx => by
        have heq : (fun y => y * deriv (fun z => E1 z - E2 z) y) = fun y => y * deriv E1 y - y * deriv E2 y := by
          funext y
          have hdy : deriv (fun z => E1 z - E2 z) y = deriv E1 y - deriv E2 y :=
            ((hd1 y).sub (hd2 y)).deriv.trans (by rw [(hd1 y).deriv, (hd2 y).deriv])
          rw [hdy]; ring
        rw [heq]; exact (hp1 x hx).sub (hp2 x hx))
      (hψ1_c.sub hψ2_c)
      (by
        have hd1' : deriv (fun x => E1 x - E2 x) 1 = deriv E1 1 - deriv E2 1 :=
          ((hd1 1).sub (hd2 1)).deriv.trans (by rw [(hd1 1).deriv, (hd2 1).deriv])
        rw [hd1', hbc1, hbc2, sub_zero])
      htm hmax hpos
  rw [ContinuousMap.dist_le (by positivity)]
  intro t; rw [Real.dist_eq, abs_le]
  exact ⟨by
    have := h_one_side C₂ C₁ F₂ F₁ hC₂ hC₁ hF₂_bd hF₁_bd hF₂_eq hF₁_eq hF₂_bc hF₁_bc t
    rw [dist_comm] at this; linarith,
    h_one_side C₁ C₂ F₁ F₂ hC₁ hC₂ hF₁_bd hF₂_bd hF₁_eq hF₂_eq hF₁_bc hF₂_bc t⟩

structure RadialSol (K h : ℝ) where
  F : C(UnitI, ℝ)
  C : C(UnitI, ℝ)
  G : C(UnitI, ℝ)
  F_bd : ∀ t : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F t ∧ F t ≤ 1
  C_bd : ∀ t : UnitI, 3 * h / 8 ≤ C t ∧ C t ≤ h / 2
  G_bd : ∀ t : UnitI, 3 * h / 4 ≤ G t ∧ G t ≤ h
  C_eq : ∀ t : UnitI, C t = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, G (projI (t.1 * u))
  G_eq : ∀ t : UnitI, G t = h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F (projI s) ^ 2 * C (projI s)
  F_eq : ∀ t : UnitI, F t = F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
    ∫ s in (0 : ℝ)..t.1, ∫ u in (0 : ℝ)..1,
      ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
        F (projI (s * u))
  F_bc : (∫ u in (0 : ℝ)..1, (u * C (projI u) ^ 2 + K ^ 2 / 2 * (F (projI u) ^ 2 - 1)) * F (projI u)) = 0
  G_one : G ⟨1, ⟨by norm_num, le_refl _⟩⟩ = h
  q_one_nonneg : 0 ≤ C ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 +
    K ^ 2 / 2 * (F ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 - 1)

noncomputable def GSet (h : ℝ) : Set C(UnitI, ℝ) :=
  {G | ∀ t : UnitI, 3 * h / 4 ≤ G t ∧ G t ≤ h}

lemma GSet_isClosed (h : ℝ) : IsClosed (GSet h) := by
  have heq : GSet h = ⋂ t : UnitI, {G : C(UnitI, ℝ) | 3 * h / 4 ≤ G t} ∩ {G | G t ≤ h} := by
    ext G; simp [GSet]
  rw [heq]
  exact isClosed_iInter fun t =>
    (isClosed_le continuous_const (continuous_eval_const t)).inter
      (isClosed_le (continuous_eval_const t) continuous_const)

lemma GSet_nonempty {h : ℝ} (hh : 0 < h) : (GSet h).Nonempty :=
  ⟨⟨fun _ => h, continuous_const⟩, fun _ => by change 3 * h / 4 ≤ h ∧ h ≤ h; exact ⟨by linarith, le_refl _⟩⟩

noncomputable def C_of_G (G : C(UnitI, ℝ)) : C(UnitI, ℝ) :=
  ⟨fun t => (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, G (projI (t.1 * u)),
    continuous_const.mul ((cont_param_int (f := fun s u => G (projI (s * u)))
      (G.continuous.comp (projI_cont.comp (continuous_fst.mul continuous_snd)))).comp continuous_subtype_val)⟩

lemma C_of_G_apply (G : C(UnitI, ℝ)) (t : UnitI) :
    C_of_G G t = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, G (projI (t.1 * u)) := rfl

lemma C_of_G_bd {h : ℝ} {G : C(UnitI, ℝ)} (hG : G ∈ GSet h) (t : UnitI) :
    3 * h / 8 ≤ C_of_G G t ∧ C_of_G G t ≤ h / 2 := by
  rw [C_of_G_apply]
  have hc : Continuous (fun u : ℝ => G (projI (t.1 * u))) :=
    G.continuous.comp (projI_cont.comp (continuous_const.mul continuous_id))
  constructor
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun u _ => (hG (projI (t.1 * u))).1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at this; linarith
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun u _ => (hG (projI (t.1 * u))).2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at this; linarith

lemma C_of_G_dist (G₁ G₂ : C(UnitI, ℝ)) : dist (C_of_G G₁) (C_of_G G₂) ≤ (1 / 2 : ℝ) * dist G₁ G₂ := by
  rw [ContinuousMap.dist_le (by positivity)]
  intro t; rw [Real.dist_eq, C_of_G_apply, C_of_G_apply]
  have hc1 : Continuous (fun u : ℝ => G₁ (projI (t.1 * u))) :=
    G₁.continuous.comp (projI_cont.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun u : ℝ => G₂ (projI (t.1 * u))) :=
    G₂.continuous.comp (projI_cont.comp (continuous_const.mul continuous_id))
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbd := abs_integral_sub_le (by norm_num : (0 : ℝ) ≤ 1) hc1 hc2
    (M := dist G₁ G₂) fun u _ => by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
  linarith

noncomputable def G_step (K h : ℝ) (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    (G : GSet h) : C(UnitI, ℝ) :=
  let C := C_of_G G.1
  let hC : ∀ t : UnitI, h / 4 ≤ C t ∧ C t ≤ h / 2 := fun t => ⟨by linarith [(C_of_G_bd G.2 t).1], (C_of_G_bd G.2 t).2⟩
  let F := (radialF_exists hK h8 hh hC).choose
  ⟨fun t => h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F (projI s) ^ 2 * C (projI s),
    by
      have hc : Continuous (fun s : ℝ => F (projI s) ^ 2 * C (projI s)) :=
        ((F.continuous.comp projI_cont).pow 2).mul (C.continuous.comp projI_cont)
      have hpr : Continuous (fun t : ℝ => ∫ s in t..(1 : ℝ), F (projI s) ^ 2 * C (projI s)) := by
        have heq : (fun t : ℝ => ∫ s in t..(1 : ℝ), F (projI s) ^ 2 * C (projI s)) =
            fun t => -(∫ s in (1 : ℝ)..t, F (projI s) ^ 2 * C (projI s)) :=
          funext fun t => intervalIntegral.integral_symm 1 t
        rw [heq]; exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 1).neg
      exact continuous_const.sub (continuous_const.mul (hpr.comp continuous_subtype_val))⟩

private lemma G_step_dist_bound {K h dG : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    {C₁ C₂ F₁ F₂ : C(UnitI, ℝ)} (hdG : 0 ≤ dG)
    (hC₁ : ∀ p : UnitI, 3 * h / 8 ≤ C₁ p ∧ C₁ p ≤ h / 2)
    (hF₁ : ∀ p : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F₁ p ∧ F₁ p ≤ 1)
    (hF₂ : ∀ p : UnitI, 1 - 2 * h ^ 2 / K ^ 2 ≤ F₂ p ∧ F₂ p ≤ 1)
    (hCd : dist C₁ C₂ ≤ (1 / 2 : ℝ) * dG)
    (hFd : dist F₁ F₂ ≤ (h / K ^ 2) * dG) (t : UnitI) :
    |(h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F₁ (projI s) ^ 2 * C₁ (projI s)) -
      (h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F₂ (projI s) ^ 2 * C₂ (projI s))| ≤ (1 / 2 : ℝ) * dG := by
  have hδ_le : 2 * h ^ 2 / K ^ 2 ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hc1 : Continuous (fun s : ℝ => F₁ (projI s) ^ 2 * C₁ (projI s)) :=
    ((F₁.continuous.comp projI_cont).pow 2).mul (C₁.continuous.comp projI_cont)
  have hc2 : Continuous (fun s : ℝ => F₂ (projI s) ^ 2 * C₂ (projI s)) :=
    ((F₂.continuous.comp projI_cont).pow 2).mul (C₂.continuous.comp projI_cont)
  have hrw : (h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F₁ (projI s) ^ 2 * C₁ (projI s)) -
      (h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F₂ (projI s) ^ 2 * C₂ (projI s)) =
      -(1 / 2 : ℝ) * ((∫ s in t.1..(1 : ℝ), F₁ (projI s) ^ 2 * C₁ (projI s)) -
        (∫ s in t.1..(1 : ℝ), F₂ (projI s) ^ 2 * C₂ (projI s))) := by ring
  rw [hrw, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have hpt : ∀ s ∈ Icc t.1 (1 : ℝ), |F₁ (projI s) ^ 2 * C₁ (projI s) - F₂ (projI s) ^ 2 * C₂ (projI s)| ≤ dG := fun s _ => by
    set p := projI s
    have hf1 := hF₁ p; have hf2 := hF₂ p; have hc1p := hC₁ p
    have hdiff : F₁ p ^ 2 * C₁ p - F₂ p ^ 2 * C₂ p =
        (F₁ p + F₂ p) * (F₁ p - F₂ p) * C₁ p + F₂ p ^ 2 * (C₁ p - C₂ p) := by ring
    rw [hdiff]
    have h1 : |(F₁ p + F₂ p) * (F₁ p - F₂ p) * C₁ p| ≤ h * dist F₁ F₂ := by
      have hsum_nn : 0 ≤ F₁ p + F₂ p := by linarith [hf1.1, hf2.1, hδ_le]
      have hc1_nn : 0 ≤ C₁ p := by linarith [hc1p.1]
      rw [abs_mul, abs_mul, abs_of_nonneg hsum_nn, abs_of_nonneg hc1_nn]
      have hfp : |F₁ p - F₂ p| ≤ dist F₁ F₂ := by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist p
      have hm1 : (F₁ p + F₂ p) * |F₁ p - F₂ p| ≤ 2 * dist F₁ F₂ :=
        mul_le_mul (by linarith [hf1.2, hf2.2]) hfp (abs_nonneg _) (by norm_num)
      exact (mul_le_mul hm1 hc1p.2 hc1_nn (by positivity)).trans_eq (by ring)
    have h2 : |F₂ p ^ 2 * (C₁ p - C₂ p)| ≤ dist C₁ C₂ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hf2s : F₂ p ^ 2 ≤ 1 := by
        have h1 : 0 ≤ F₂ p := by linarith [hf2.1, hδ_le]
        have := mul_le_mul hf2.2 hf2.2 h1 (by norm_num)
        linarith
      have hcp : |C₁ p - C₂ p| ≤ dist C₁ C₂ := by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist p
      exact (mul_le_mul hf2s hcp (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hcoeff : h ^ 2 / K ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hhd : h * dist F₁ F₂ ≤ (h ^ 2 / K ^ 2) * dG := by
      calc h * dist F₁ F₂ ≤ h * ((h / K ^ 2) * dG) := mul_le_mul_of_nonneg_left hFd hh.le
        _ = (h ^ 2 / K ^ 2) * dG := by ring
    have hhd2 : (h ^ 2 / K ^ 2) * dG ≤ (1 / 2 : ℝ) * dG := mul_le_mul_of_nonneg_right hcoeff hdG
    have htri := abs_add_le ((F₁ p + F₂ p) * (F₁ p - F₂ p) * C₁ p) (F₂ p ^ 2 * (C₁ p - C₂ p))
    linarith
  have hbd := abs_integral_sub_le t.2.2 hc1 hc2 (M := dG) hpt
  have hlen : dG * (1 - t.1) ≤ dG := by
    have := mul_le_mul_of_nonneg_left (show 1 - t.1 ≤ 1 by linarith [t.2.1]) hdG
    linarith
  linarith

lemma radialFG_exists {K h : ℝ} (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h) :
    Nonempty (RadialSol K h) := by
  have hmaps : ∀ G : GSet h, G_step K h hK h8 hh G ∈ GSet h := fun G t => by
    set C := C_of_G G.1
    have hC_bd := C_of_G_bd G.2
    have hC : ∀ x : UnitI, h / 4 ≤ C x ∧ C x ≤ h / 2 := fun x => ⟨by linarith [(hC_bd x).1], (hC_bd x).2⟩
    set F := (radialF_exists hK h8 hh hC).choose
    have hF_bd := (radialF_exists hK h8 hh hC).choose_spec.1
    have hδ_le : 2 * h ^ 2 / K ^ 2 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hc : Continuous (fun s : ℝ => F (projI s) ^ 2 * C (projI s)) :=
      ((F.continuous.comp projI_cont).pow 2).mul (C.continuous.comp projI_cont)
    show 3 * h / 4 ≤ h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F (projI s) ^ 2 * C (projI s) ∧
      h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F (projI s) ^ 2 * C (projI s) ≤ h
    constructor
    · have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) t.2.2 (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (g := fun _ => h / 2) fun s _ => by
          have hf := hF_bd (projI s); have hcs := hC_bd (projI s)
          have hf2 : F (projI s) ^ 2 ≤ 1 := by nlinarith [hf.1, hf.2, hδ_le]
          nlinarith [hcs.1, hcs.2, hh]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith [t.2.1, hh]
    · have h1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) t.2.2
        (f := fun s => F (projI s) ^ 2 * C (projI s))
        fun s _ => mul_nonneg (sq_nonneg _) (by linarith [(hC_bd (projI s)).1])
      linarith
  let T : GSet h → GSet h := fun G => ⟨G_step K h hK h8 hh G, hmaps G⟩
  have hcon : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.2 fun G₁ G₂ => ?_⟩
    change dist (G_step K h hK h8 hh G₁) (G_step K h hK h8 hh G₂) ≤ (1 / 2 : ℝ) * dist G₁.1 G₂.1
    set C₁ := C_of_G G₁.1; set C₂ := C_of_G G₂.1
    have hC₁_bd := C_of_G_bd G₁.2; have hC₂_bd := C_of_G_bd G₂.2
    have hC₁ : ∀ x : UnitI, h / 4 ≤ C₁ x ∧ C₁ x ≤ h / 2 := fun x => ⟨by linarith [(hC₁_bd x).1], (hC₁_bd x).2⟩
    have hC₂ : ∀ x : UnitI, h / 4 ≤ C₂ x ∧ C₂ x ≤ h / 2 := fun x => ⟨by linarith [(hC₂_bd x).1], (hC₂_bd x).2⟩
    set F₁ := (radialF_exists hK h8 hh hC₁).choose
    set F₂ := (radialF_exists hK h8 hh hC₂).choose
    obtain ⟨hF₁_bd, hF₁_eq, hF₁_bc⟩ := (radialF_exists hK h8 hh hC₁).choose_spec
    obtain ⟨hF₂_bd, hF₂_eq, hF₂_bc⟩ := (radialF_exists hK h8 hh hC₂).choose_spec
    have hC_d : dist C₁ C₂ ≤ (1 / 2 : ℝ) * dist G₁.1 G₂.1 := C_of_G_dist G₁.1 G₂.1
    have hF_d : dist F₁ F₂ ≤ (h / K ^ 2) * dist G₁.1 G₂.1 := by
      have h1 := radialF_lip hK h8 hh
        (fun x => ⟨by linarith [(hC₁ x).1], (hC₁ x).2⟩)
        (fun x => ⟨by linarith [(hC₂ x).1], (hC₂ x).2⟩)
        hF₁_bd hF₂_bd hF₁_eq hF₂_eq hF₁_bc hF₂_bc
      have h2 : (2 * h / K ^ 2) * dist C₁ C₂ ≤ (2 * h / K ^ 2) * ((1 / 2 : ℝ) * dist G₁.1 G₂.1) :=
        mul_le_mul_of_nonneg_left hC_d (by positivity)
      linarith [show (2 * h / K ^ 2) * ((1 / 2 : ℝ) * dist G₁.1 G₂.1) = (h / K ^ 2) * dist G₁.1 G₂.1 by ring]
    rw [ContinuousMap.dist_le (by positivity)]
    intro t; rw [Real.dist_eq]
    exact G_step_dist_bound hK h8 hh dist_nonneg hC₁_bd hF₁_bd hF₂_bd hC_d hF_d t
  have : CompleteSpace (GSet h) := (GSet_isClosed h).completeSpace_coe
  have : Nonempty (GSet h) := (GSet_nonempty hh).to_subtype
  set Gfix := hcon.fixedPoint T
  have hfix : G_step K h hK h8 hh Gfix = Gfix.1 := congrArg Subtype.val hcon.fixedPoint_isFixedPt
  set C := C_of_G Gfix.1
  have hC_bd := C_of_G_bd Gfix.2
  have hC : ∀ x : UnitI, h / 4 ≤ C x ∧ C x ≤ h / 2 := fun x => ⟨by linarith [(hC_bd x).1], (hC_bd x).2⟩
  set F := (radialF_exists hK h8 hh hC).choose
  obtain ⟨hF_bd, hF_eq, hF_bc⟩ := (radialF_exists hK h8 hh hC).choose_spec
  have hG_eq : ∀ t : UnitI, Gfix.1 t = h - (1 / 2 : ℝ) * ∫ s in t.1..(1 : ℝ), F (projI s) ^ 2 * C (projI s) :=
    fun t => (congrArg (fun g : C(UnitI, ℝ) => g t) hfix).symm
  have hG_one : Gfix.1 ⟨1, ⟨by norm_num, le_refl _⟩⟩ = h := by rw [hG_eq]; simp
  have hq1 : 0 ≤ C ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 +
      K ^ 2 / 2 * (F ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 - 1) := by
    have hδ_le : 2 * h ^ 2 / K ^ 2 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hG_mono : Monotone Gfix.1 := fun x y hxy => by
      rw [hG_eq x, hG_eq y]
      have hc : Continuous (fun s : ℝ => F (projI s) ^ 2 * C (projI s)) :=
        ((F.continuous.comp projI_cont).pow 2).mul (C.continuous.comp projI_cont)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (hc.intervalIntegrable x.1 y.1) (hc.intervalIntegrable y.1 1)
      have hnn : 0 ≤ ∫ s in x.1..y.1, F (projI s) ^ 2 * C (projI s) :=
        intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hxy fun s _ =>
          mul_nonneg (sq_nonneg _) (by linarith [(hC_bd (projI s)).1])
      linarith
    have hC_mono : Monotone C := fun x y hxy => by
      show (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Gfix.1 (projI (x.1 * u)) ≤
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Gfix.1 (projI (y.1 * u))
      have hcx : Continuous (fun u : ℝ => Gfix.1 (projI (x.1 * u))) :=
        Gfix.1.continuous.comp (projI_cont.comp (continuous_const.mul continuous_id))
      have hcy : Continuous (fun u : ℝ => Gfix.1 (projI (y.1 * u))) :=
        Gfix.1.continuous.comp (projI_cont.comp (continuous_const.mul continuous_id))
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
        (hcx.intervalIntegrable _ _) (hcy.intervalIntegrable _ _) fun u hu => by
          apply hG_mono
          show max 0 (min 1 (x.1 * u)) ≤ max 0 (min 1 (y.1 * u))
          exact max_le_max_left 0 (min_le_min_left 1 (mul_le_mul_of_nonneg_right hxy hu.1))
      linarith
    obtain ⟨hFe, hFc, hψc, hFd, hdE_c, hF1, hprod⟩ := radialF_ext_derivs hF_eq hF_bc
    set E : ℝ → ℝ := fun t => F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + (1 / 4 : ℝ) *
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1,
        ((s * u) * C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (F (projI (s * u)) ^ 2 - 1)) *
          F (projI (s * u))
    set q : ℝ → ℝ := fun x => x * C (projI x) ^ 2 + K ^ 2 / 2 * (F (projI x) ^ 2 - 1)
    by_contra hneg; push Not at hneg
    have hq_c : Continuous q :=
      (continuous_id.mul ((C.continuous.comp projI_cont).pow 2)).add
        (continuous_const.mul (((F.continuous.comp projI_cont).pow 2).sub continuous_const))
    have hq1_neg : q 1 < 0 := by
      unfold q; rw [projI_eq_mk ⟨by norm_num, le_refl _⟩, one_mul]; exact hneg
    obtain ⟨ε, hε_pos, hε_raw⟩ := Metric.eventually_nhds_iff.1
      ((isOpen_lt hq_c continuous_const).mem_nhds hq1_neg)
    have hε : ∀ y : ℝ, |y - 1| < ε → q y < 0 := fun y hy => by
      have h1 : dist y 1 < ε := by rwa [Real.dist_eq]
      exact hε_raw h1
    set δ' : ℝ := min (1 / 2) (ε / 2)
    have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by linarith)
    have hδ'_lt1 : 1 - δ' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)], by linarith⟩
    have hpos_near : ∀ t ∈ Ico (1 - δ') 1, 0 < t * deriv E t := fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hprod x (by
          rw [uIcc_of_le ht.2.le] at hx; exact ⟨hδ'_lt1.1.le.trans (ht.1.trans hx.1), hx.2⟩))
        (hψc.intervalIntegrable t 1)
      rw [hF1, mul_zero, zero_sub] at hftc
      have hint_pos : 0 < ∫ x in t..1, -((1 / 4 : ℝ) * q x * F (projI x)) := by
        apply intervalIntegral.integral_pos ht.2 hψc.neg.continuousOn
        · intro x hx
          have hqx : q x < 0 := hε x (by
            rw [abs_of_nonpos (by linarith [hx.2])]
            have := min_le_right (1 / 2 : ℝ) (ε / 2); linarith [hx.1, ht.1])
          have hfx : 0 < F (projI x) := by linarith [(hF_bd (projI x)).1, hδ_le]
          have : (1 / 4 : ℝ) * q x * F (projI x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hqx.le) hfx.le
          change 0 ≤ -((1 / 4 : ℝ) * q x * F (projI x)); linarith
        · refine ⟨1, ⟨ht.2.le, le_refl _⟩, ?_⟩
          have hfx : 0 < F (projI 1) := by linarith [(hF_bd (projI 1)).1, hδ_le]
          have : (1 / 4 : ℝ) * q 1 * F (projI 1) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hq1_neg) hfx
          change 0 < -((1 / 4 : ℝ) * q 1 * F (projI 1)); linarith
      rw [intervalIntegral.integral_neg] at hint_pos
      change ∫ y in t..1, (1 / 4 : ℝ) * q y * F (projI y) = -(t * deriv E t) at hftc
      linarith
    set S : Set ℝ := {t | t ∈ Icc (0 : ℝ) (1 - δ') ∧ t * deriv E t ≤ 0}
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_refl _, hδ'_lt1.1.le⟩, by simp⟩⟩
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le (continuous_id.mul hdE_c) continuous_const)
    set t₀ := sSup S
    have hS_bdd : BddAbove S := ⟨1, fun (_ : ℝ) hx => hx.1.2.trans hδ'_lt1.2.le⟩
    have ht₀_mem : t₀ ∈ S := IsClosed.csSup_mem hS_cl hS_ne hS_bdd
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt ht₀_mem.1.2 hδ'_lt1.2
    have hdp_pos : ∀ t ∈ Ioo t₀ 1, 0 < deriv E t := fun t ht => by
      have htp : 0 < t * deriv E t := by
        by_cases h1 : 1 - δ' ≤ t
        · exact hpos_near t ⟨h1, ht.2⟩
        · push Not at h1
          by_contra hle; push Not at hle
          have := le_csSup hS_bdd
            (show t ∈ S from ⟨⟨ht₀_mem.1.1.trans ht.1.le, h1.le⟩, hle⟩)
          linarith [ht.1]
      have ht_pos : 0 < t := lt_of_le_of_lt ht₀_mem.1.1 ht.1
      nlinarith
    have hmono_E : MonotoneOn E (Icc t₀ 1) := monotoneOn_of_deriv_nonneg (convex_Icc t₀ 1)
      hFc.continuousOn (fun x _ => (hFd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hdp_pos x hx).le)
    have ht₀_zero : t₀ * deriv E t₀ = 0 := by
      refine le_antisymm ht₀_mem.2 ?_
      have hlim : Tendsto (fun n : ℕ => (t₀ + (1 - t₀) / ((n : ℝ) + 2)) * deriv E (t₀ + (1 - t₀) / ((n : ℝ) + 2)))
          atTop (𝓝 (t₀ * deriv E t₀)) := by
        have ht0 : Tendsto (fun n : ℕ => t₀ + (1 - t₀) / ((n : ℝ) + 2)) atTop (𝓝 (t₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at ht0
        exact ((continuous_id.mul hdE_c).tendsto t₀).comp ht0
      refine ge_of_tendsto' hlim fun n => ?_
      have hpos_d : (0 : ℝ) < (1 - t₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hlt_d : (1 - t₀) / ((n : ℝ) + 2) < 1 - t₀ := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hd := hdp_pos (t₀ + (1 - t₀) / ((n : ℝ) + 2)) ⟨by linarith, by linarith⟩
      exact mul_nonneg (by linarith [ht₀_mem.1.1]) hd.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hprod x (by rw [uIcc_of_le ht₀_lt1.le] at hx; exact ⟨ht₀_mem.1.1.trans hx.1, hx.2⟩))
      (hψc.intervalIntegrable t₀ 1)
    rw [hF1, mul_zero, ht₀_zero, sub_zero] at hftc
    have hneg_int : 0 < ∫ x in t₀..1, -((1 / 4 : ℝ) * q x * F (projI x)) := by
      apply intervalIntegral.integral_pos ht₀_lt1 hψc.neg.continuousOn
      · intro x hx
        have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans hx.1.le, hx.2⟩
        have hFx : F (projI x) ≤ F (projI 1) := by
          rw [← hFe x hxm, ← hFe 1 ⟨by norm_num, le_refl _⟩]
          exact hmono_E ⟨hx.1.le, hx.2⟩ ⟨ht₀_lt1.le, le_refl _⟩ hx.2
        have hCx : C (projI x) ≤ C (projI 1) := hC_mono (by
          show (projI x).1 ≤ (projI 1).1; rw [projI_coe hxm, projI_coe ⟨by norm_num, le_refl _⟩]; exact hx.2)
        have hqx : q x ≤ q 1 := by
          unfold q
          have h1 : x * C (projI x) ^ 2 ≤ 1 * C (projI 1) ^ 2 :=
            mul_le_mul hx.2 (pow_le_pow_left₀ (by linarith [(hC_bd (projI x)).1]) hCx 2) (sq_nonneg _) (by norm_num)
          have h2 : F (projI x) ^ 2 ≤ F (projI 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(hF_bd (projI x)).1, hδ_le]) hFx 2
          nlinarith [sq_nonneg K]
        have hfx : 0 < F (projI x) := by linarith [(hF_bd (projI x)).1, hδ_le]
        have : (1 / 4 : ℝ) * q x * F (projI x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hqx.trans hq1_neg.le)) hfx.le
        change 0 ≤ -((1 / 4 : ℝ) * q x * F (projI x)); linarith
      · refine ⟨1, ⟨ht₀_lt1.le, le_refl _⟩, ?_⟩
        have hfx : 0 < F (projI 1) := by linarith [(hF_bd (projI 1)).1, hδ_le]
        have : (1 / 4 : ℝ) * q 1 * F (projI 1) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hq1_neg) hfx
        change 0 < -((1 / 4 : ℝ) * q 1 * F (projI 1)); linarith
    rw [intervalIntegral.integral_neg] at hneg_int
    change ∫ y in t₀..1, (1 / 4 : ℝ) * q y * F (projI y) = 0 at hftc
    linarith
  exact ⟨⟨F, C, Gfix.1, hF_bd, hC_bd, Gfix.2, fun t => by show C_of_G Gfix.1 t = _; rfl,
    hG_eq, hF_eq, hF_bc, hG_one, hq1⟩⟩

end SingleWellRefute
