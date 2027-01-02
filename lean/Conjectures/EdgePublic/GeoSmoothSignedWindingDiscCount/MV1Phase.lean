import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Setup

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Rolle's theorem zero-count bound: if `iteratedDeriv N g ≠ 0` on `[a, b]`,
then `g` has at most `N` distinct zeros in `[a, b]`. -/
theorem card_zeros_le_of_iteratedDeriv_ne_zero :
    ∀ (N : ℕ) {a b : ℝ} {g : ℝ → ℝ}, a ≤ b → ContDiff ℝ N g →
      (∀ t ∈ Set.Icc a b, iteratedDeriv N g t ≠ 0) →
      ∀ (s : Finset ℝ), (∀ t ∈ s, t ∈ Set.Icc a b ∧ g t = 0) → s.card ≤ N
  | 0, a, b, g, _, _, hne, s, hs => by
    by_contra h
    have hpos : 0 < s.card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    obtain ⟨htI, hgt⟩ := hs t ht
    exact hne t htI (by simpa using hgt)
  | N + 1, a, b, g, hab, hcd, hne, s, hs => by
    by_contra hgt
    have hcard : N + 2 ≤ s.card := by omega
    let L := s.sort (· ≤ ·)
    have hlen : L.length = s.card := Finset.length_sort _
    have hsorted : L.Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne
          (List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) i j hi hj hij)
          (fun heq => by
            have := (List.nodup_iff_injective_getElem.mp (s.sort_nodup (· ≤ ·)))
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
            have hval := congrArg Fin.val this; dsimp at hval; omega)
    have hmem : ∀ i : Fin L.length, L[i] ∈ s := fun i =>
      (Finset.mem_sort _).mp (List.getElem_mem i.isLt)
    have hlt_step : ∀ i : Fin (N + 1),
        L[i.val]'(by omega) < L[i.val + 1]'(by omega) := fun i =>
      List.pairwise_iff_getElem.mp hsorted i.val (i.val + 1) (by omega) (by omega) (by omega)
    have hrol : ∀ i : Fin (N + 1),
        ∃ c ∈ Set.Ioo (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)), deriv g c = 0 := fun i => by
      have h1 := hs _ (hmem ⟨i.val, by omega⟩)
      have h2 := hs _ (hmem ⟨i.val + 1, by omega⟩)
      have hg_diff : Differentiable ℝ g :=
        hcd.differentiable (by exact_mod_cast Nat.succ_ne_zero N)
      exact exists_deriv_eq_zero (hlt_step i) hg_diff.continuous.continuousOn (h1.2.trans h2.2.symm)
    choose c hc_ioo hc_zero using hrol
    have hc_inj : Function.Injective c := by
      intro i j hij; by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hlt
      · have hle : L[i.val + 1]'(by omega) ≤ L[j.val]'(by omega) := by
          by_cases heq : i.val + 1 = j.val
          · simp [heq]
          · exact (List.pairwise_iff_getElem.mp hsorted (i.val + 1) j.val
              (by omega) (by omega) (by omega)).le
        linarith [(hc_ioo i).2, (hc_ioo j).1, hij]
      · have hle : L[j.val + 1]'(by omega) ≤ L[i.val]'(by omega) := by
          by_cases heq : j.val + 1 = i.val
          · simp [heq]
          · exact (List.pairwise_iff_getElem.mp hsorted (j.val + 1) i.val
              (by omega) (by omega) (by omega)).le
        linarith [(hc_ioo j).2, (hc_ioo i).1, hij]
    let s' : Finset ℝ := Finset.univ.image c
    have hs'_card : s'.card = N + 1 := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
    have hcd' : ContDiff ℝ N (deriv g) := by
      have heq : deriv g = fun t => fderiv ℝ g t 1 := funext fun t =>
        ((hcd.differentiable (by exact_mod_cast Nat.succ_ne_zero N) t).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_id t)).deriv
      rw [heq]
      exact (hcd.fderiv_right (by norm_cast)).clm_apply contDiff_const
    have hne' : ∀ t ∈ Set.Icc a b, iteratedDeriv N (deriv g) t ≠ 0 := fun t ht => by
      rw [← iteratedDeriv_succ']; exact hne t ht
    have hs'_mem : ∀ t ∈ s', t ∈ Set.Icc a b ∧ deriv g t = 0 := by
      intro t ht; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      have h1 := (hs _ (hmem ⟨i.val, by omega⟩)).1
      have h2 := (hs _ (hmem ⟨i.val + 1, by omega⟩)).1
      have h1' : a ≤ L[i.val]'(by omega) := h1.1
      have h2' : L[i.val + 1]'(by omega) ≤ b := h2.2
      exact ⟨⟨by linarith [(hc_ioo i).1], by linarith [(hc_ioo i).2]⟩, hc_zero i⟩
    have hle := card_zeros_le_of_iteratedDeriv_ne_zero N hab hcd' hne' s' hs'_mem
    omega

/-- On any interval `[a, b]` where `(f t).re ≠ 0` on `(a, b)` and `f ≠ 0` on `[a, b]`,
`∫_a^b Im(f'(t)/f(t)) dt` has absolute value at most `π`. -/
lemma abs_integral_darg_le_pi_of_re_ne_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hnz : ∀ t ∈ Set.Icc a b, f t ≠ 0)
    (hre : ∀ t ∈ Set.Ioo a b, (f t).re ≠ 0) :
    |∫ t in a..b, (deriv f t / f t).im| ≤ Real.pi := by
  by_cases heq : a = b
  · subst heq; simp [Real.pi_pos.le]
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hcont_d : Continuous (fun t => (deriv f t / f t).im) → True := fun _ => trivial
  have hdf_c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hq_c : ContinuousOn (fun t => (deriv f t / f t).im) (Set.Icc a b) :=
    (Complex.continuous_im.comp_continuousOn
      (hdf_c.continuousOn.div hf.continuous.continuousOn hnz))
  have hprim : ∀ x y : ℝ, a < x → x ≤ y → y < b →
      ∫ t in x..y, (deriv f t / f t).im =
        Real.arctan ((f y).im / (f y).re) - Real.arctan ((f x).im / (f x).re) := by
    intro x y hax hxy hyb
    have hder : ∀ t ∈ Set.uIcc x y,
        HasDerivAt (fun s => Real.arctan ((f s).im / (f s).re)) ((deriv f t / f t).im) t := by
      intro t ht; rw [Set.uIcc_of_le hxy] at ht
      have hre_t : (f t).re ≠ 0 := hre t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hft : HasDerivAt f (deriv f t) t := (hf.differentiable one_ne_zero t).hasDerivAt
      have hfr : HasDerivAt (fun s => (f s).re) (deriv f t).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hft
      have hfi : HasDerivAt (fun s => (f s).im) (deriv f t).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hft
      have hdiv := hfi.div hfr hre_t
      have hat := (Real.hasDerivAt_arctan _).comp t hdiv
      refine hat.congr_deriv ?_
      have hns : (f t).re ^ 2 + (f t).im ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hre_t]
      rw [Complex.div_im, Complex.normSq_apply]
      simp only [Pi.div_apply]
      field_simp [hre_t, hns]
    have hi : IntervalIntegrable (fun t => (deriv f t / f t).im) volume x y :=
      (hq_c.mono (Set.Icc_subset_Icc hax.le hyb.le)).intervalIntegrable_of_Icc hxy
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hsub_bd : ∀ x y : ℝ, a < x → x ≤ y → y < b →
      |∫ t in x..y, (deriv f t / f t).im| ≤ Real.pi := fun x y hax hxy hyb => by
    rw [hprim x y hax hxy hyb]
    have h1 := Real.neg_pi_div_two_lt_arctan ((f y).im / (f y).re)
    have h2 := Real.arctan_lt_pi_div_two ((f y).im / (f y).re)
    have h3 := Real.neg_pi_div_two_lt_arctan ((f x).im / (f x).re)
    have h4 := Real.arctan_lt_pi_div_two ((f x).im / (f x).re)
    rw [abs_le]; constructor <;> linarith
  -- Take limits `x → a+`, `y → b-` using boundedness of `(deriv f / f).im` on `[a, b]`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_c
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hdiff_bd : ∀ x y : ℝ, a < x → x ≤ y → y < b →
      |∫ t in a..b, (deriv f t / f t).im| ≤ Real.pi + M * ((x - a) + (b - y)) := by
    intro x y hax hxy hyb
    have hi_ax : IntervalIntegrable (fun t => (deriv f t / f t).im) volume a x :=
      (hq_c.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hax.le
    have hi_xy : IntervalIntegrable (fun t => (deriv f t / f t).im) volume x y :=
      (hq_c.mono (Set.Icc_subset_Icc hax.le hyb.le)).intervalIntegrable_of_Icc hxy
    have hi_yb : IntervalIntegrable (fun t => (deriv f t / f t).im) volume y b :=
      (hq_c.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hyb.le
    have hspl : ∫ t in a..b, (deriv f t / f t).im =
        (∫ t in a..x, (deriv f t / f t).im) + (∫ t in x..y, (deriv f t / f t).im) +
        (∫ t in y..b, (deriv f t / f t).im) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi_ax hi_xy,
          intervalIntegral.integral_add_adjacent_intervals (hi_ax.trans hi_xy) hi_yb]
    have hb1 : |∫ t in a..x, (deriv f t / f t).im| ≤ M * (x - a) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x) (C := M)
        (fun t ht => hM t (by rw [Set.uIoc_of_le hax.le] at ht; exact ⟨ht.1.le, by linarith [ht.2]⟩))
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hax.le)] at this
    have hb2 : |∫ t in y..b, (deriv f t / f t).im| ≤ M * (b - y) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := b) (C := M)
        (fun t ht => hM t (by rw [Set.uIoc_of_le hyb.le] at ht; exact ⟨by linarith [ht.1], ht.2⟩))
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyb.le)] at this
    have hb3 := hsub_bd x y hax hxy hyb
    rw [hspl]
    calc _ ≤ |∫ t in a..x, _| + |∫ t in x..y, _| + |∫ t in y..b, _| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M * (x - a) + Real.pi + M * (b - y) := by linarith
      _ = Real.pi + M * ((x - a) + (b - y)) := by ring
  by_contra hgt; push Not at hgt
  set ε := (|∫ t in a..b, (deriv f t / f t).im| - Real.pi) / (2 * (M + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  set δ := min ε ((b - a) / 4)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have h := hdiff_bd (a + δ) (b - δ) (by linarith)
    (by linarith [min_le_right ε ((b - a) / 4)]) (by linarith)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have : M * ((a + δ - a) + (b - (b - δ))) = 2 * M * δ := by ring
  rw [this] at h
  have : 2 * M * δ < 2 * (M + 1) * ε := by nlinarith
  have : 2 * (M + 1) * ε = |∫ t in a..b, (deriv f t / f t).im| - Real.pi := by
    dsimp [ε]; field_simp [(by positivity : (2 * (M + 1) : ℝ) ≠ 0)]
  linarith

/-- If `(f t).re` has at most `K` zeros in `[a, b]` and `f ≠ 0` on `[a, b]`,
then `|∫_a^b Im(f'(t)/f(t)) dt| ≤ (K + 1) * π`. -/
theorem abs_integral_darg_le_of_card_zeros {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hnz : ∀ t ∈ Set.Icc a b, f t ≠ 0)
    {s : Finset ℝ} (hs : ∀ t ∈ Set.Icc a b, (f t).re = 0 → t ∈ s) :
    |∫ t in a..b, (deriv f t / f t).im| ≤ (s.card + 1 : ℝ) * Real.pi := by
  have hgen' : ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∀ (t : Finset ℝ), t.card ≤ n →
        (∀ x ∈ Set.Ioo a b, (f x).re = 0 → x ∈ t) →
        (∀ x ∈ Set.Icc a b, f x ≠ 0) →
        |∫ x in a..b, (deriv f x / f x).im| ≤ (t.card + 1 : ℝ) * Real.pi := by
    intro n; induction n with
    | zero =>
      intro a b hab t ht hmem hnz'
      have he : t = ∅ := Finset.card_eq_zero.mp (by omega)
      subst he; simp only [Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
      exact abs_integral_darg_le_pi_of_re_ne_zero hab hf hnz' fun x hx hr =>
        by simpa using hmem x hx hr
    | succ n ih =>
      intro a b hab t ht hmem hnz'
      let t_in := t.filter fun x => a < x ∧ x < b
      by_cases hemp : t_in = ∅
      · have hno : ∀ x ∈ Set.Ioo a b, (f x).re ≠ 0 := fun x hx hr => by
          have hx_in : x ∈ t_in := Finset.mem_filter.mpr ⟨hmem x hx hr, hx⟩
          rw [hemp] at hx_in; exact Finset.notMem_empty x hx_in
        exact (abs_integral_darg_le_pi_of_re_ne_zero hab hf hnz' hno).trans
          (by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ t.card by positivity])
      · have hne : t_in.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set m := t_in.min' hne
        have hm_in : m ∈ t_in := Finset.min'_mem t_in hne
        have hm_t : m ∈ t := (Finset.mem_filter.mp hm_in).1
        have hm_oo : a < m ∧ m < b := (Finset.mem_filter.mp hm_in).2
        have hleft_no : ∀ x ∈ Set.Ioo a m, (f x).re ≠ 0 := fun x hx hr => by
          have hx_in : x ∈ t_in := Finset.mem_filter.mpr
            ⟨hmem x ⟨hx.1, by linarith [hx.2, hm_oo.2]⟩ hr, hx.1, by linarith [hx.2, hm_oo.2]⟩
          linarith [Finset.min'_le t_in x hx_in, hx.2]
        have hleft := abs_integral_darg_le_pi_of_re_ne_zero hm_oo.1.le hf
          (fun x hx => hnz' x ⟨hx.1, by linarith [hx.2, hm_oo.2]⟩) hleft_no
        have hcard_er : (t.erase m).card = t.card - 1 := Finset.card_erase_of_mem hm_t
        have hright := ih m b hm_oo.2.le (t.erase m) (by omega)
          (fun x hx hr => Finset.mem_erase.mpr
            ⟨hx.1.ne', hmem x ⟨by linarith [hx.1, hm_oo.1], hx.2⟩ hr⟩)
          (fun x hx => hnz' x ⟨by linarith [hx.1, hm_oo.1], hx.2⟩)
        have hq_c : ContinuousOn (fun x => (deriv f x / f x).im) (Set.Icc a b) :=
          Complex.continuous_im.comp_continuousOn
            ((hf.continuous_deriv le_rfl).continuousOn.div hf.continuous.continuousOn hnz')
        have hi1 : IntervalIntegrable (fun x => (deriv f x / f x).im) volume a m :=
          (hq_c.mono (Set.Icc_subset_Icc le_rfl hm_oo.2.le)).intervalIntegrable_of_Icc hm_oo.1.le
        have hi2 : IntervalIntegrable (fun x => (deriv f x / f x).im) volume m b :=
          (hq_c.mono (Set.Icc_subset_Icc hm_oo.1.le le_rfl)).intervalIntegrable_of_Icc hm_oo.2.le
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hcard_c : ((t.erase m).card : ℝ) + 1 = (t.card : ℝ) := by
          rw [hcard_er, Nat.cast_sub (Finset.card_pos.mpr ⟨m, hm_t⟩)]; push_cast; ring
        exact (abs_add_le _ _).trans (by rw [hcard_c] at hright; linarith)
  exact hgen' s.card a b hab s le_rfl (fun x hx hr => hs x ⟨hx.1.le, hx.2.le⟩ hr) hnz

/-- `windingNum f z r` is an integer whenever `f` is `C¹` and nonvanishing on `dist w z = r` (`r > 0`). -/
theorem exists_int_eq_windingNum {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hnz : ∀ w : ℂ, dist w z = r → f w ≠ 0) :
    ∃ d : ℤ, windingNum f z r = (d : ℝ) := by
  set g : ℝ → ℂ := fun t => f (z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  have hg_cd : ContDiff ℝ sm g :=
    hf.comp (contDiff_const.add (contDiff_const.mul
      ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le smTop_le_top)))
  have hg_nz : ∀ t : ℝ, g t ≠ 0 := fun t => hnz _ (by
    rw [dist_eq_norm, show z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - z =
      (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_I_mul_ofReal, mul_one])
  set h : ℝ → ℂ := fun t => g t / (‖g t‖ : ℂ)
  have hh_norm : ∀ t : ℝ, ‖h t‖ = 1 := fun t => by
    dsimp [h]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (hg_nz t)),
      div_self (norm_pos_iff.mpr (hg_nz t)).ne']
  have hθ_c : Continuous (fun t : ℝ => (deriv g t / g t).im) :=
    Complex.continuous_im.comp ((hg_cd.continuous_deriv one_le_smTop).div hg_cd.continuous hg_nz)
  set θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (deriv g s / g s).im
  have hθ_d : ∀ t : ℝ, HasDerivAt θ (deriv g t / g t).im t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hθ_c.intervalIntegrable 0 t)
      (hθ_c.stronglyMeasurableAtFilter volume (𝓝 t)) hθ_c.continuousAt
  -- `d/dt (exp (-I * θ t) * h t) = 0`!
  have hconst_d : ∀ t : ℝ, HasDerivAt (fun s => Complex.exp (-Complex.I * (θ s : ℂ)) * h s) 0 t := by
    intro t
    have hg_d : HasDerivAt g (deriv g t) t := (hg_cd.differentiable smTop_ne_zero t).hasDerivAt
    have hnorm_d : HasDerivAt (fun s => ‖g s‖) ((deriv g t / g t).re * ‖g t‖) t := by
      have hsq : HasDerivAt (fun s => (g s).re ^ 2 + (g s).im ^ 2)
          (2 * ((g t).re * (deriv g t).re + (g t).im * (deriv g t).im)) t := by
        have h1 : HasDerivAt (fun s => (g s).re ^ 2) (2 * (g t).re ^ 1 * (deriv g t).re) t :=
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg_d).pow 2
        have h2 : HasDerivAt (fun s => (g s).im ^ 2) (2 * (g t).im ^ 1 * (deriv g t).im) t :=
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg_d).pow 2
        exact (h1.add h2).congr_deriv (by ring)
      have hns_eq : ∀ s, (g s).re ^ 2 + (g s).im ^ 2 = ‖g s‖ ^ 2 := fun s => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hns_pos : 0 < (g t).re ^ 2 + (g t).im ^ 2 := by
        rw [hns_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hg_nz t))
      have hd := (Real.hasDerivAt_sqrt hns_pos.ne').comp t hsq
      have hrew : (fun s => Real.sqrt ((g s).re ^ 2 + (g s).im ^ 2)) = fun s => ‖g s‖ :=
        funext fun s => by rw [hns_eq, Real.sqrt_sq (norm_nonneg _)]
      change HasDerivAt (fun s => Real.sqrt ((g s).re ^ 2 + (g s).im ^ 2)) _ t at hd
      rw [hrew] at hd
      refine hd.congr_deriv ?_
      rw [hns_eq, Real.sqrt_sq (norm_nonneg _), Complex.div_re, Complex.normSq_eq_norm_sq]
      have hn : ‖g t‖ ≠ 0 := (norm_pos_iff.mpr (hg_nz t)).ne'
      field_simp [hn]
    have hh_d : HasDerivAt h (Complex.I * ((deriv g t / g t).im : ℂ) * h t) t := by
      have hd := hg_d.div (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hnorm_d)
        (by change (‖g t‖ : ℂ) ≠ 0; exact_mod_cast (norm_pos_iff.mpr (hg_nz t)).ne')
      refine hd.congr_deriv ?_
      have hgn := hg_nz t
      have hnn : (‖g t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hgn).ne'
      have hsplit : deriv g t / g t = ((deriv g t / g t).re : ℂ) + Complex.I * ((deriv g t / g t).im : ℂ) := by
        apply Complex.ext <;> simp
      dsimp [h]
      have h1 : deriv g t = (deriv g t / g t) * g t := (div_mul_cancel₀ _ hgn).symm
      rw [h1, hsplit]; change _ = _; push_cast; field_simp [hnn]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have he_d : HasDerivAt (fun s => Complex.exp (-Complex.I * (θ s : ℂ)))
        (Complex.exp (-Complex.I * (θ t : ℂ)) * (-Complex.I * ((deriv g t / g t).im : ℂ))) t := by
      have heq : (fun s => Complex.exp (-Complex.I * (θ s : ℂ))) =
          fun s => (Real.cos (-θ s) : ℂ) + (Real.sin (-θ s) : ℂ) * Complex.I :=
        funext fun s => by
          rw [show -Complex.I * (θ s : ℂ) = ((-θ s : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [heq]
      have hnt := (hθ_d t).neg
      have hcos : HasDerivAt (fun s => (Real.cos (-θ s) : ℂ))
          ((-Real.sin (-θ t) * -(deriv g t / g t).im : ℝ) : ℂ) t := hnt.cos.ofReal_comp
      have hsin : HasDerivAt (fun s => (Real.sin (-θ s) : ℂ) * Complex.I)
          (((Real.cos (-θ t) * -(deriv g t / g t).im : ℝ) : ℂ) * Complex.I) t :=
        hnt.sin.ofReal_comp.mul_const Complex.I
      refine (hcos.add hsin).congr_deriv ?_
      rw [show -Complex.I * (θ t : ℂ) = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    refine (he_d.mul hh_d).congr_deriv ?_; ring
  have hconst : Complex.exp (-Complex.I * (θ (2 * Real.pi) : ℂ)) * h (2 * Real.pi) =
      Complex.exp (-Complex.I * (θ 0 : ℂ)) * h 0 := by
    have := is_const_of_deriv_eq_zero (fun t => (hconst_d t).differentiableAt)
      (fun t => (hconst_d t).deriv) (2 * Real.pi) 0
    exact this
  have hper : h (2 * Real.pi) = h 0 := by
    dsimp [h, g]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]; simp
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  rw [hper, hθ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
  have hh0_nz : h 0 ≠ 0 := fun h0 => by have := hh_norm 0; rw [h0, norm_zero] at this; norm_num at this
  have hexp1 : Complex.exp (-Complex.I * (θ (2 * Real.pi) : ℂ)) = 1 :=
    mul_right_cancel₀ hh0_nz (by simpa using hconst)
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨k, hk⟩ := hexp1
  refine ⟨-k, ?_⟩
  have him : -θ (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
    rw [show -Complex.I * (θ (2 * Real.pi) : ℂ) = ((-θ (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (k : ℂ) * (2 * ↑Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using this
  unfold windingNum
  change θ (2 * Real.pi) / (2 * Real.pi) = ((-k : ℤ) : ℝ)
  push_cast; field_simp [Real.pi_pos.ne']; linarith

/-- Homotopy invariance of `windingNum`: `r ↦ windingNum f z r` is constant on any
interval `[r₁, r₂]` (`0 < r₁`) where `f` has no zeros on the closed annulus `r₁ ≤ dist w z ≤ r₂`. -/
theorem windingNum_eq_of_annulus_nz {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) {z : ℂ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hnz : ∀ w : ℂ, r₁ ≤ dist w z → dist w z ≤ r₂ → f w ≠ 0) :
    windingNum f z r₁ = windingNum f z r₂ := by
  have hcont : ContinuousOn (fun r : ℝ => windingNum f z r) (Set.Icc r₁ r₂) := by
    unfold windingNum
    refine ContinuousOn.div_const ?_ (2 * Real.pi)
    let F : ℝ × ℝ → ℝ := fun p =>
      let g := fun t : ℝ => f (z + (p.1 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      (deriv g p.2 / g p.2).im
    have hF_eq : ∀ p : ℝ × ℝ, F p =
        (fderiv ℝ f (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
          ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) * Complex.I) /
          f (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))).im := fun p => by
      dsimp [F]
      have hgd : HasDerivAt (fun t : ℝ => z + (p.1 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
          ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) * Complex.I) p.2 := by
        have heq : (fun t : ℝ => z + (p.1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
            fun t : ℝ => z + (p.1 : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) :=
          funext fun t => by
            rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [heq]
        have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin p.2 : ℝ) : ℂ) p.2 :=
          (Real.hasDerivAt_cos p.2).ofReal_comp
        have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) * Complex.I)
            ((Real.cos p.2 : ℂ) * Complex.I) p.2 :=
          (Real.hasDerivAt_sin p.2).ofReal_comp.mul_const Complex.I
        refine (((hcos.add hsin).const_mul (p.1 : ℂ)).const_add z).congr_deriv ?_
        rw [mul_comm Complex.I (p.2 : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      have hd := (HasFDerivAt.comp_hasDerivAt p.2 (diff_of_sm hf _).hasFDerivAt hgd).deriv
      change (deriv (f ∘ fun t : ℝ => z + (p.1 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) p.2 / _).im = _
      rw [hd]
    have hFc : ContinuousOn F (Set.Icc r₁ r₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rw [show F = _ from funext hF_eq]
      have harg : Continuous (fun p : ℝ × ℝ => z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := by
        fun_prop
      have hdir : Continuous (fun p : ℝ × ℝ =>
          (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) * Complex.I) := by fun_prop
      have hfd_c : Continuous (fun p : ℝ × ℝ =>
          fderiv ℝ f (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
            ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) * Complex.I)) :=
        ((hf.fderiv_right (by rw [sm_add_one])).continuous.comp harg).clm_apply hdir
      refine Complex.continuous_im.comp_continuousOn (hfd_c.continuousOn.div
        (hf.continuous.comp harg).continuousOn fun p hp => hnz _ ?_ ?_)
      · rw [dist_eq_norm, show z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) - z =
          (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) by ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hp.1.1]),
          Complex.norm_exp_I_mul_ofReal, mul_one]; exact hp.1.1
      · rw [dist_eq_norm, show z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) - z =
          (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) by ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hp.1.1]),
          Complex.norm_exp_I_mul_ofReal, mul_one]; exact hp.1.2
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFc
    intro r hr
    rw [show (fun r' : ℝ => ∫ t in (0 : ℝ)..2 * Real.pi, F (r', t)) =
        fun r' : ℝ => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), F (r', t) from
      funext fun _ => intervalIntegral.integral_of_le (by positivity)]
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => C)
      (by filter_upwards [self_mem_nhdsWithin] with r' hr'
          exact (hFc.comp (continuous_const.prodMk continuous_id).continuousOn
            fun t ht => ⟨hr', Set.Ioc_subset_Icc_self ht⟩).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [self_mem_nhdsWithin] with r' hr'
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hC (r', t) ⟨hr', Set.Ioc_subset_Icc_self ht⟩)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (hFc.continuousWithinAt ⟨hr, Set.Ioc_subset_Icc_self ht⟩).comp
            (continuous_id.prodMk continuous_const).continuousWithinAt
            fun r' hr' => ⟨hr', Set.Ioc_subset_Icc_self ht⟩)
  -- A continuous integer-valued function on the connected interval `[r₁, r₂]` is constant!
  have hint : ∀ r ∈ Set.Icc r₁ r₂, ∃ d : ℤ, windingNum f z r = (d : ℝ) := fun r hr =>
    exists_int_eq_windingNum hf (by linarith [hr.1]) fun w hw => hnz w (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨d₁, hd₁⟩ := hint r₁ ⟨le_rfl, hle⟩
  by_contra hne
  have hS_eq : ∀ r ∈ Set.Icc r₁ r₂, windingNum f z r = (d₁ : ℝ) := by
    have hconn : IsPreconnected (Set.Icc r₁ r₂) := isPreconnected_Icc
    have him := hconn.image (windingNum f z) hcont
    by_contra hnot; push Not at hnot
    obtain ⟨r', hr', hne'⟩ := hnot
    obtain ⟨d', hd'⟩ := hint r' hr'
    have hne_d : (d₁ : ℝ) ≠ (d' : ℝ) := fun heq => hne' (hd'.trans heq.symm)
    rcases lt_or_gt_of_ne (show d₁ ≠ d' by intro h; subst h; exact hne_d rfl) with hlt | hlt
    · have hhalf : (d₁ : ℝ) + 1 / 2 ∈ windingNum f z '' Set.Icc r₁ r₂ :=
        him.Icc_subset ⟨r₁, ⟨le_rfl, hle⟩, hd₁⟩ ⟨r', hr', hd'⟩
          ⟨by linarith, by have h1 : (d₁ : ℝ) + 1 ≤ (d' : ℝ) := by exact_mod_cast hlt
                           linarith⟩
      obtain ⟨rm, hrm, hrm_eq⟩ := hhalf
      obtain ⟨dm, hdm⟩ := hint rm hrm
      rw [hdm] at hrm_eq
      have : (2 * dm : ℤ) = 2 * d₁ + 1 := by exact_mod_cast (by linarith : (2 * (dm : ℝ)) = 2 * (d₁ : ℝ) + 1)
      omega
    · have hhalf : (d₁ : ℝ) - 1 / 2 ∈ windingNum f z '' Set.Icc r₁ r₂ :=
        him.Icc_subset ⟨r', hr', hd'⟩ ⟨r₁, ⟨le_rfl, hle⟩, hd₁⟩
          ⟨by have h1 : (d' : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast hlt
              linarith, by linarith⟩
      obtain ⟨rm, hrm, hrm_eq⟩ := hhalf
      obtain ⟨dm, hdm⟩ := hint rm hrm
      rw [hdm] at hrm_eq
      have : (2 * dm : ℤ) = 2 * d₁ - 1 := by exact_mod_cast (by linarith : (2 * (dm : ℝ)) = 2 * (d₁ : ℝ) - 1)
      omega
  exact hne ((hS_eq r₂ ⟨hle, le_rfl⟩).symm ▸ hd₁)

end GeoMV1
