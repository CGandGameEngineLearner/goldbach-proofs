import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1NoArcTopo

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-! ### Polygonal chains in open connected components -/

private lemma exists_poly_chain_of_mem_comp {U : Set ℂ} (hU : IsOpen U) {p₁ p₂ : ℂ}
    (hp₁ : p₁ ∈ U) (hmem : p₂ ∈ connectedComponentIn U p₁) :
    ∃ (n : ℕ) (f : Fin (n + 1) → ℂ),
      f 0 = p₁ ∧ f ⟨n, Nat.lt_succ_self n⟩ = p₂ ∧
      ∀ i : Fin n, closedSeg (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) ⊆ U := by
  let R : Set ℂ := {w ∈ U | ∃ (n : ℕ) (f : Fin (n + 1) → ℂ),
    f 0 = p₁ ∧ f ⟨n, Nat.lt_succ_self n⟩ = w ∧
    ∀ i : Fin n, closedSeg (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) ⊆ U}
  have hstep_seg : ∀ {w y : ℂ} {r : ℝ}, Metric.ball w r ⊆ U → y ∈ Metric.ball w r →
      closedSeg w y ⊆ U := fun {w y r} hsub hy z ⟨t, ht, hzt⟩ => by
    apply hsub; rw [Metric.mem_ball, dist_eq_norm, hzt,
      show w + (t : ℂ) * (y - w) - w = (t : ℂ) * (y - w) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hyn : ‖y - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hle : t * ‖y - w‖ ≤ 1 * ‖y - w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    linarith
  have happend : ∀ {w y : ℂ}, w ∈ R → closedSeg w y ⊆ U → y ∈ U → y ∈ R := by
    intro w y ⟨_, n, f, hf0, hfn, hsegs⟩ hwy hyU
    let f' : Fin (n + 2) → ℂ := fun i =>
      if h : i.val ≤ n then f ⟨i.val, Nat.lt_succ_of_le h⟩ else y
    refine ⟨hyU, n + 1, f', by simp [f', hf0], by simp [f'], fun i => ?_⟩
    by_cases hi : i.val < n
    · have h1 : f' ⟨i.val, by omega⟩ = f ⟨i.val, by omega⟩ := by simp [f', show i.val ≤ n by omega]
      have h2 : f' ⟨i.val + 1, by omega⟩ = f ⟨i.val + 1, by omega⟩ := by simp [f', show i.val + 1 ≤ n by omega]
      rw [h1, h2]; exact hsegs ⟨i.val, hi⟩
    · have heq : i.val = n := by omega
      have h1 : f' ⟨i.val, by omega⟩ = w := by simp [f', heq, hfn]
      have h2 : f' ⟨i.val + 1, by omega⟩ = y := by simp [f', heq]
      rw [h1, h2]; exact hwy
  have hR_open : IsOpen R := by
    rw [Metric.isOpen_iff]; intro w hw
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU w hw.1
    exact ⟨r, hr, fun y hy => happend hw (hstep_seg hsub hy) (hsub hy)⟩
  have hseg_ball : ∀ {w y : ℂ} {r : ℝ}, y ∈ Metric.ball w r → closedSeg y w ⊆ Metric.ball w r :=
    fun {w y r} hy z ⟨t, ht, hzt⟩ => by
      rw [Metric.mem_ball, dist_eq_norm, hzt,
        show y + (t : ℂ) * (w - y) - w = ((1 - t : ℝ) : ℂ) * (y - w) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hyn : ‖y - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      nlinarith [ht.1, norm_nonneg (y - w)]
  have hRc_open' : IsOpen (U \ R) := by
    rw [Metric.isOpen_iff]; intro w ⟨hwU, hwR⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU w hwU
    exact ⟨r, hr, fun y hy => ⟨hsub hy, fun hyR => hwR (happend hyR ((hseg_ball hy).trans hsub) hwU)⟩⟩
  have hC_sub : connectedComponentIn U p₁ ⊆ U := connectedComponentIn_subset U p₁
  have hC_conn : IsPreconnected (connectedComponentIn U p₁) := isPreconnected_connectedComponentIn
  have hp₁R : p₁ ∈ R := ⟨hp₁, 0, fun _ => p₁, rfl, rfl, fun i => Fin.elim0 i⟩
  have hp₁C : p₁ ∈ connectedComponentIn U p₁ := mem_connectedComponentIn hp₁
  have hdisj : connectedComponentIn U p₁ ⊆ R ∨ connectedComponentIn U p₁ ⊆ U \ R := by
    have hcov : connectedComponentIn U p₁ ⊆ R ∪ (U \ R) := fun w hw => by
      by_cases hr : w ∈ R
      · exact Or.inl hr
      · exact Or.inr ⟨hC_sub hw, hr⟩
    by_contra hnot; push Not at hnot
    obtain ⟨a, haC, haR⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbC, hbRc⟩ := Set.not_subset.mp hnot.2
    have hne : (connectedComponentIn U p₁ ∩ (R ∩ (U \ R))).Nonempty :=
      hC_conn R (U \ R) hR_open hRc_open' hcov
        ⟨b, hbC, by by_contra h; exact hbRc ⟨hC_sub hbC, h⟩⟩
        ⟨a, haC, ⟨hC_sub haC, haR⟩⟩
    obtain ⟨_, _, h1, _, h2⟩ := hne
    exact h2 h1
  rcases hdisj with hsubR | hsubRc
  · exact (hsubR hmem).2
  · exact absurd hp₁R (hsubRc hp₁C).2

/-! ### Local branch chart properties -/

/-- A point `z ∈ K` is a regular 1D graph point of `K`. -/
def IsRegGraph (K : Set ℂ) (z : ℂ) : Prop :=
  ∃ (θ a b : ℝ) (f : ℝ → ℝ),
    0 < a ∧ 0 < b ∧ ContDiffOn ℝ sm f (Set.Icc (-a) a) ∧
    f 0 = 0 ∧ (∀ x ∈ Set.Icc (-a) a, |f x| < b) ∧
    let e := Complex.exp (Complex.I * (θ : ℂ))
    (∀ w : ℂ, let y := e⁻¹ * (w - z);
      y.re ∈ Set.Ioo (-a) a → y.im ∈ Set.Ioo (-b) b →
      (w ∈ K ↔ y.im = f y.re)) ∧
    (∀ w : ℂ, let y := e⁻¹ * (w - z);
      y.re ∈ Set.Icc (-a) a → y.im ∈ Set.Icc (-b) b →
      (w ∈ K ↔ y.im = f y.re))

/-- Shrink a radial graph `x ↦ x * t x` so `r ↦ ‖⟨x, x * t x⟩‖` crosses `r₀` uniquely on `(0, 2 * r_max)` and `(-2 * r_max, 0)`. -/
private lemma mv1_strictMono_or_anti_of_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b) := by
  by_cases heq : a = b
  · subst heq; left; intro x hx y hy hlt; linarith [hx.1, hx.2, hy.1, hy.2]
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  have hne_ab : f a ≠ f b := fun h => heq (hinj ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ h)
  -- Helper: given a < x < y < b or endpoints, f cannot flip order (IVT contradicts InjOn).
  have hno_peak : ∀ {u v w : ℝ}, a ≤ u → u < v → v < w → w ≤ b →
      ¬(f u < f v ∧ f w < f v) := fun {u v w} hau huv hvw hwb ⟨h1, h2⟩ => by
    let m := max (f u) (f w)
    have hmu : f u ≤ m := le_max_left _ _
    have hmw : f w ≤ m := le_max_right _ _
    have hmv : m < f v := max_lt h1 h2
    obtain ⟨x₁, hx₁, hx₁e⟩ := intermediate_value_Icc huv.le
      (hf.mono (Set.Icc_subset_Icc hau (by linarith))) ⟨hmu, hmv.le⟩
    obtain ⟨x₂, hx₂, hx₂e⟩ := intermediate_value_Icc' hvw.le
      (hf.mono (Set.Icc_subset_Icc (by linarith) hwb)) ⟨hmw, hmv.le⟩
    have hx1_lt : x₁ < v := lt_of_le_of_ne hx₁.2 fun h => by rw [h] at hx₁e; linarith
    have hv_lt : v < x₂ := lt_of_le_of_ne hx₂.1 fun h => by rw [← h] at hx₂e; linarith
    have := hinj ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩ (hx₁e.trans hx₂e.symm)
    linarith
  have hno_valley : ∀ {u v w : ℝ}, a ≤ u → u < v → v < w → w ≤ b →
      ¬(f v < f u ∧ f v < f w) := fun {u v w} hau huv hvw hwb ⟨h1, h2⟩ => by
    let m := min (f u) (f w)
    have hmu : m ≤ f u := min_le_left _ _
    have hmw : m ≤ f w := min_le_right _ _
    have hmv : f v < m := lt_min h1 h2
    obtain ⟨x₁, hx₁, hx₁e⟩ := intermediate_value_Icc' huv.le
      (hf.mono (Set.Icc_subset_Icc hau (by linarith))) ⟨hmv.le, hmu⟩
    obtain ⟨x₂, hx₂, hx₂e⟩ := intermediate_value_Icc hvw.le
      (hf.mono (Set.Icc_subset_Icc (by linarith) hwb)) ⟨hmv.le, hmw⟩
    have hx1_lt : x₁ < v := lt_of_le_of_ne hx₁.2 fun h => by rw [h] at hx₁e; linarith
    have hv_lt : v < x₂ := lt_of_le_of_ne hx₂.1 fun h => by rw [← h] at hx₂e; linarith
    have := hinj ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩ (hx₁e.trans hx₂e.symm)
    linarith
  have hstep : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      (f a < f b → f u < f v) ∧ (f b < f a → f v < f u) := by
    intro u v hu hv huv
    have hne_uv : f u ≠ f v := fun h => huv.ne (hinj hu hv h)
    constructor
    · intro hlt_ab
      by_contra hnot; push Not at hnot
      have hvu : f v < f u := lt_of_le_of_ne hnot hne_uv.symm
      by_cases hau : a = u
      · subst hau
        have hvb : v < b := lt_of_le_of_ne hv.2 fun h => by rw [h] at hvu; linarith
        exact hno_valley le_rfl huv hvb le_rfl ⟨hvu, by linarith⟩
      · have hau_lt : a < u := lt_of_le_of_ne hu.1 hau
        by_cases hfa_v : f a < f v
        · have hfa_u : f a < f u := lt_trans hfa_v hvu
          by_cases hvb : v = b
          · subst hvb; exact hno_peak le_rfl hau_lt huv le_rfl ⟨hfa_u, hvu⟩
          · exact hno_valley hu.1 huv (lt_of_le_of_ne hv.2 hvb) le_rfl ⟨hvu, by
              by_contra hle; push Not at hle
              have hbv : f b < f v := lt_of_le_of_ne hle fun h => hvb (hinj hv ⟨hab, le_rfl⟩ h.symm)
              exact hno_peak le_rfl hau_lt (lt_trans huv (lt_of_le_of_ne hv.2 hvb)) le_rfl ⟨hfa_u, by linarith⟩⟩
        · have hfv_a : f v < f a := lt_of_le_of_ne (not_lt.mp hfa_v) fun h =>
            (lt_trans hau_lt huv).ne (hinj ⟨le_rfl, hab⟩ hv h.symm)
          have hvb : v < b := lt_of_le_of_ne hv.2 fun h => by rw [h] at hfv_a; linarith
          exact hno_valley le_rfl (lt_trans hau_lt huv) hvb le_rfl ⟨hfv_a, by linarith⟩
    · intro hlt_ba
      by_contra hnot; push Not at hnot
      have huv_lt : f u < f v := lt_of_le_of_ne hnot hne_uv
      by_cases hau : a = u
      · subst hau
        have hvb : v < b := lt_of_le_of_ne hv.2 fun h => by rw [h] at huv_lt; linarith
        exact hno_peak le_rfl huv hvb le_rfl ⟨huv_lt, by linarith⟩
      · have hau_lt : a < u := lt_of_le_of_ne hu.1 hau
        by_cases hfv_a : f v < f a
        · have hfu_a : f u < f a := lt_trans huv_lt hfv_a
          by_cases hvb : v = b
          · subst hvb; exact hno_valley le_rfl hau_lt huv le_rfl ⟨hfu_a, huv_lt⟩
          · exact hno_peak hu.1 huv (lt_of_le_of_ne hv.2 hvb) le_rfl ⟨huv_lt, by
              by_contra hge; push Not at hge
              have hvb_lt : f v < f b := lt_of_le_of_ne hge fun h => hvb (hinj hv ⟨hab, le_rfl⟩ h)
              exact hno_valley le_rfl hau_lt (lt_trans huv (lt_of_le_of_ne hv.2 hvb)) le_rfl ⟨hfu_a, by linarith⟩⟩
        · have hfa_v : f a < f v := lt_of_le_of_ne (not_lt.mp hfv_a) fun h =>
            (lt_trans hau_lt huv).ne (hinj ⟨le_rfl, hab⟩ hv h)
          have hvb : v < b := lt_of_le_of_ne hv.2 fun h => by rw [h] at hfa_v; linarith
          exact hno_peak le_rfl (lt_trans hau_lt huv) hvb le_rfl ⟨hfa_v, by linarith⟩
  rcases lt_or_gt_of_ne hne_ab with hlt | hgt
  · left; exact fun u hu v hv huv => (hstep hu hv huv).1 hlt
  · right; exact fun u hu v hv huv => (hstep hu hv huv).2 hgt

lemma exists_unique_radius_crossing' {t : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ContDiffOn ℝ sm t (Set.Ioo (-δ) δ)) :
    ∃ r_max : ℝ, 0 < r_max ∧ 2 * r_max < δ ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) r_max,
        (∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) (2 * r_max) ∧ x ^ 2 * (1 + t x ^ 2) = r ^ 2) ∧
        (∃! x : ℝ, x ∈ Set.Ioo (-(2 * r_max)) (0 : ℝ) ∧ x ^ 2 * (1 + t x ^ 2) = r ^ 2) := by
  let g : ℝ → ℝ := fun x => x ^ 2 * (1 + t x ^ 2)
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have htd : ContDiffOn ℝ sm (deriv t) (Set.Ioo (-δ) δ) := fun x hx => by
    have hcd : ContDiffAt ℝ sm t x := ht.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hf : ContDiffAt ℝ sm (fun y => fderiv ℝ t y 1) x :=
      (hcd.fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const
    refine (hf.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => ?_)).contDiffWithinAt
    exact (((ht.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt smTop_ne_zero).hasFDerivAt.hasDerivAt.deriv)
  have hcont_h : ContinuousAt (fun x : ℝ => x * t x * deriv t x) 0 :=
    (continuousAt_id.mul (ht.contDiffAt (isOpen_Ioo.mem_nhds hmem0)).continuousAt).mul
      (htd.contDiffAt (isOpen_Ioo.mem_nhds hmem0)).continuousAt
  have hbd_ev : ∀ᶠ x in 𝓝 (0 : ℝ), |x * t x * deriv t x| < 1 / 2 :=
    (continuous_abs.continuousAt.comp hcont_h).tendsto.eventually
      (isOpen_Iio.mem_nhds (by simp))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (hbd_ev.and (isOpen_Ioo.mem_nhds hmem0))
  set r_max : ℝ := min (ρ / 4) (δ / 4)
  have hrm_pos : 0 < r_max := by dsimp [r_max]; positivity
  have h2rm_lt_ρ : 2 * r_max < ρ := by dsimp [r_max]; linarith [min_le_left (ρ / 4) (δ / 4)]
  have h2rm_lt_δ : 2 * r_max < δ := by dsimp [r_max]; linarith [min_le_right (ρ / 4) (δ / 4)]
  have hgd : ∀ x ∈ Set.Icc (-(2 * r_max)) (2 * r_max),
      HasDerivAt g (2 * x * (1 + t x ^ 2 + x * t x * deriv t x)) x := fun x hx => by
    have hmem : x ∈ Set.Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ht_d : HasDerivAt t (deriv t x) x :=
      ((ht.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt smTop_ne_zero).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun s : ℝ => 1 + t s ^ 2) (2 * t x * deriv t x) x :=
      ((ht_d.pow 2).const_add 1).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hg_pos_d : ∀ x ∈ Set.Ioo (0 : ℝ) (2 * r_max), 0 < deriv g x := fun x hx => by
    have h1 := (hgd x ⟨by linarith [hx.1], hx.2.le⟩).deriv
    have h2 := (hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])).1
    have h3 : 1 / 2 < 1 + t x ^ 2 + x * t x * deriv t x := by
      have := (abs_lt.mp h2).1; nlinarith [sq_nonneg (t x)]
    rw [h1]; nlinarith [hx.1]
  have hg_neg_d : ∀ x ∈ Set.Ioo (-(2 * r_max)) (0 : ℝ), deriv g x < 0 := fun x hx => by
    have h1 := (hgd x ⟨hx.1.le, by linarith [hx.2]⟩).deriv
    have h2 := (hρ (by rw [Real.dist_eq, sub_zero, abs_of_neg hx.2]; linarith [hx.1])).1
    have h3 : 1 / 2 < 1 + t x ^ 2 + x * t x * deriv t x := by
      have := (abs_lt.mp h2).1; nlinarith [sq_nonneg (t x)]
    rw [h1]; nlinarith [hx.2]
  have hg_cont : ContinuousOn g (Set.Icc (-(2 * r_max)) (2 * r_max)) :=
    fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Icc (0 : ℝ) (2 * r_max)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => hg_pos_d x (by rwa [interior_Icc] at hx))
  have hg_anti : StrictAntiOn g (Set.Icc (-(2 * r_max)) (0 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (fun x hx => hg_neg_d x (by rwa [interior_Icc] at hx))
  refine ⟨r_max, hrm_pos, h2rm_lt_δ, fun r hr => ?_⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hgp : r ^ 2 < g (2 * r_max) := by
    dsimp [g]; nlinarith [hr.1, hr.2, sq_nonneg (t (2 * r_max)), hrm_pos]
  have hgn : r ^ 2 < g (-(2 * r_max)) := by
    dsimp [g]; nlinarith [hr.1, hr.2, sq_nonneg (t (-(2 * r_max))), hrm_pos]
  constructor
  · obtain ⟨x, hxI, hgx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * r_max)
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) ⟨by nlinarith [hr.1, hg0], hgp.le⟩
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) (2 * r_max) := ⟨by
      by_contra h; have heq : x = 0 := le_antisymm (not_lt.mp h) hxI.1
      rw [heq, hg0] at hgx; nlinarith [hr.1], by
      by_contra h; have heq : x = 2 * r_max := le_antisymm hxI.2 (not_lt.mp h)
      rw [heq] at hgx; linarith⟩
    exact ⟨x, ⟨hx_oo, hgx⟩, fun y ⟨hy_oo, hgy⟩ =>
      hg_mono.injOn ⟨hy_oo.1.le, hy_oo.2.le⟩ ⟨hx_oo.1.le, hx_oo.2.le⟩ (hgy.trans hgx.symm)⟩
  · obtain ⟨x, hxI, hgx⟩ := intermediate_value_Icc' (by linarith : -(2 * r_max) ≤ (0 : ℝ))
      (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))) ⟨by nlinarith [hr.1, hg0], hgn.le⟩
    have hx_oo : x ∈ Set.Ioo (-(2 * r_max)) (0 : ℝ) := ⟨by
      by_contra h; have heq : x = -(2 * r_max) := le_antisymm (not_lt.mp h) hxI.1
      rw [heq] at hgx; linarith, by
      by_contra h; have heq : x = 0 := le_antisymm hxI.2 (not_lt.mp h)
      rw [heq, hg0] at hgx; nlinarith [hr.1]⟩
    exact ⟨x, ⟨hx_oo, hgx⟩, fun y ⟨hy_oo, hgy⟩ =>
      hg_anti.injOn ⟨hy_oo.1.le, hy_oo.2.le⟩ ⟨hx_oo.1.le, hx_oo.2.le⟩ (hgy.trans hgx.symm)⟩

/-- `w mod 2` handshaking separation: if `z₀ ∈ accumZeros u`, there exist `p₁, p₂ ∉ accumZeros u`
    with `u p₁ ≠ 0`, `u p₂ ≠ 0`, such that `p₂ ∉ connectedComponentIn (accumZeros u)ᶜ p₁`. -/

private def mv1OddBallAt (K_odd : Set ℂ) (p z : ℂ) : Prop :=
  ∃ r_max : ℝ, 0 < r_max ∧
    (∀ w ∈ Metric.ball z r_max, w ∈ K_odd → w ≠ z → IsRegGraph K_odd w) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) r_max,
      (∃ (F : Finset ℂ), (∀ w, w ∈ F ↔ w ∈ K_odd ∩ Metric.sphere z r) ∧
        (if z = p then Odd F.card else Even F.card)) ∧
      (∀ w ∈ K_odd ∩ Metric.sphere z r,
        ∀ (γ : ℝ → ℂ) (x_s a_l a_r : ℝ), x_s ∈ Set.Ioo a_l a_r →
          ContinuousOn γ (Set.Ioo a_l a_r) → Set.InjOn γ (Set.Ioo a_l a_r) →
          γ x_s = w → (∀ x ∈ Set.Ioo a_l a_r, γ x ∈ K_odd) →
          ∃ δ : ℝ, 0 < δ ∧ x_s - δ ∈ Set.Ioo a_l a_r ∧ x_s + δ ∈ Set.Ioo a_l a_r ∧
            (((∀ x ∈ Set.Ioo x_s (x_s + δ), dist (γ x) z < r) ∧
              (∀ x ∈ Set.Ioo (x_s - δ) x_s, r < dist (γ x) z)) ∨
             ((∀ x ∈ Set.Ioo x_s (x_s + δ), r < dist (γ x) z) ∧
              (∀ x ∈ Set.Ioo (x_s - δ) x_s, dist (γ x) z < r)))))

private lemma mv1_odd_ball_at_p_cross {Z' K_odd : Set ℂ} {z₀ p : ℂ} {θ₀ δ_p x₁ r_max r : ℝ}
    {t : ℝ → ℝ} (hr_pos : 0 < r) (hr_lt : r < r_max) (hK_sub_Z' : K_odd ⊆ Z')
    (hp_def : p = z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t x₁⟩)
    (hg_mono_p : StrictMonoOn (fun x : ℝ => ‖(z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t x⟩) - p‖ ^ 2)
      (Set.Icc x₁ (x₁ + δ_p / 2)))
    (hg_anti_p : StrictAntiOn (fun x : ℝ => ‖(z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t x⟩) - p‖ ^ 2)
      (Set.Icc (x₁ - δ_p / 2) x₁))
    (hball_eq_γ : ∀ w ∈ Metric.ball p r_max, w ∈ Z' →
      ∃ x ∈ Set.Ioo (x₁ - δ_p / 2) (x₁ + δ_p / 2), w = z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t x⟩) :
    ∀ w ∈ K_odd ∩ Metric.sphere p r,
      ∀ (γ : ℝ → ℂ) (x_s a_l a_r : ℝ), x_s ∈ Set.Ioo a_l a_r →
        ContinuousOn γ (Set.Ioo a_l a_r) → Set.InjOn γ (Set.Ioo a_l a_r) →
        γ x_s = w → (∀ x ∈ Set.Ioo a_l a_r, γ x ∈ K_odd) →
        ∃ δ : ℝ, 0 < δ ∧ x_s - δ ∈ Set.Ioo a_l a_r ∧ x_s + δ ∈ Set.Ioo a_l a_r ∧
          (((∀ x ∈ Set.Ioo x_s (x_s + δ), dist (γ x) p < r) ∧
            (∀ x ∈ Set.Ioo (x_s - δ) x_s, r < dist (γ x) p)) ∨
           ((∀ x ∈ Set.Ioo x_s (x_s + δ), r < dist (γ x) p) ∧
            (∀ x ∈ Set.Ioo (x_s - δ) x_s, dist (γ x) p < r))) := by
  let e₀ : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
  have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  let γ₁ : ℝ → ℂ := fun x => z₀ + e₀ * ⟨x, x * t x⟩
  let g : ℝ → ℝ := fun x => ‖γ₁ x - p‖ ^ 2
  intro w hws γ x_s a_l a_r hx_s hγ_c hγ_inj hγ_eq hγ_K
  have hwb : w ∈ Metric.ball p r_max := by
    rw [Metric.mem_ball, Metric.mem_sphere.mp hws.2]; exact hr_lt
  obtain ⟨x₀, hx₀, hw_eq⟩ := hball_eq_γ w hwb (hK_sub_Z' hws.1)
  have hgx₀ : g x₀ = r ^ 2 := by
    dsimp [g, γ₁]; rw [← hw_eq, ← dist_eq_norm, Metric.mem_sphere.mp hws.2]
  have hg0 : g x₁ = 0 := by simp [g, γ₁, hp_def, e₀]
  have hx₀_ne : x₀ ≠ x₁ := fun h => by subst h; rw [hg0] at hgx₀; nlinarith [hr_pos]
  let φ : ℝ → ℝ := fun x => (e₀⁻¹ * (γ x - z₀)).re
  have hφ_c : ContinuousOn φ (Set.Ioo a_l a_r) :=
    (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))).comp_continuousOn hγ_c
  have hφ_xs : φ x_s = x₀ := by
    dsimp [φ]; rw [hγ_eq, hw_eq]
    change (e₀⁻¹ * (z₀ + e₀ * ⟨x₀, x₀ * t x₀⟩ - z₀)).re = x₀
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
  have hγ_rp : ∀ᶠ x in 𝓝 x_s, γ x ∈ Metric.ball p r_max ∧ x ∈ Set.Ioo a_l a_r :=
    (hγ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s) |>.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds (by rwa [hγ_eq]))).and (isOpen_Ioo.mem_nhds hx_s)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hγ_rp
  set δ := min (δ₀ / 2) (min ((x_s - a_l) / 2) ((a_r - x_s) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (by linarith [hx_s.1]) (by linarith [hx_s.2]))
  have hδ_le0 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ_ler : δ ≤ min ((x_s - a_l) / 2) ((a_r - x_s) / 2) := min_le_right _ _
  have hδ_lel : δ ≤ (x_s - a_l) / 2 := le_trans hδ_ler (min_le_left _ _)
  have hδ_lea : δ ≤ (a_r - x_s) / 2 := le_trans hδ_ler (min_le_right _ _)
  have hsub_oo : Set.Icc (x_s - δ) (x_s + δ) ⊆ Set.Ioo a_l a_r := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hγ_eq_φ : ∀ x ∈ Set.Icc (x_s - δ) (x_s + δ),
      φ x ∈ Set.Ioo (x₁ - δ_p / 2) (x₁ + δ_p / 2) ∧ γ x = γ₁ (φ x) := fun x hx => by
    have hb := (hδ₀ (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_le0, hδ₀_pos])).1
    obtain ⟨u, hu, hequ⟩ := hball_eq_γ (γ x) hb (hK_sub_Z' (hγ_K x (hsub_oo hx)))
    have hφu : φ x = u := by
      dsimp [φ]; rw [hequ]
      change (e₀⁻¹ * (z₀ + e₀ * ⟨u, u * t u⟩ - z₀)).re = u
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
    rw [hφu]; exact ⟨hu, hequ⟩
  have hφ_inj : Set.InjOn φ (Set.Icc (x_s - δ) (x_s + δ)) := fun x hx y hy hxy =>
    hγ_inj (hsub_oo hx) (hsub_oo hy) (by rw [(hγ_eq_φ x hx).2, (hγ_eq_φ y hy).2, hxy])
  have hφ_mono_or := mv1_strictMono_or_anti_of_injOn (by linarith) (hφ_c.mono hsub_oo) hφ_inj
  have hside_ev : ∀ᶠ x in 𝓝 x_s, (x₁ < x₀ → x₁ < φ x) ∧ (x₀ < x₁ → φ x < x₁) := by
    by_cases h : x₁ < x₀
    · exact ((hφ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s)).tendsto.eventually
        (isOpen_Ioi.mem_nhds (by rwa [hφ_xs]))).mono fun x hx => ⟨fun _ => hx, fun h' => absurd h (not_lt_of_gt h')⟩
    · exact ((hφ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s)).tendsto.eventually
        (isOpen_Iio.mem_nhds (by rw [hφ_xs]; exact lt_of_le_of_ne (not_lt.mp h) hx₀_ne))).mono
        fun x hx => ⟨fun h' => absurd h' h, fun _ => hx⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hside_ev
  set δ' := min δ (δ₁ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hδ₁_pos)
  have hδ'_l : δ' ≤ δ := min_le_left _ _
  have hδ'_r : δ' ≤ δ₁ / 2 := min_le_right _ _
  have hsub' : Set.Icc (x_s - δ') (x_s + δ') ⊆ Set.Icc (x_s - δ) (x_s + δ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨δ', hδ'_pos, hsub_oo (hsub' ⟨le_rfl, by linarith⟩), hsub_oo (hsub' ⟨by linarith, le_rfl⟩), ?_⟩
  have hdist_lt : ∀ x ∈ Set.Icc (x_s - δ') (x_s + δ'), g (φ x) < g x₀ → dist (γ x) p < r := fun x hx h => by
    have hd : dist (γ x) p ^ 2 = g (φ x) := by rw [dist_eq_norm, (hγ_eq_φ x (hsub' hx)).2]
    exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le (by rw [hd, ← hgx₀]; exact h)
  have hdist_gt : ∀ x ∈ Set.Icc (x_s - δ') (x_s + δ'), g x₀ < g (φ x) → r < dist (γ x) p := fun x hx h => by
    have hd : dist (γ x) p ^ 2 = g (φ x) := by rw [dist_eq_norm, (hγ_eq_φ x (hsub' hx)).2]
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by rw [hd, ← hgx₀]; exact h)
  have hxs_m' : x_s ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨by linarith, by linarith⟩
  have hside_m : ∀ x ∈ Set.Icc (x_s - δ') (x_s + δ'),
      (x₁ < x₀ → x₁ < φ x) ∧ (x₀ < x₁ → φ x < x₁) := fun x hx =>
    hδ₁ (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ'_r, hδ₁_pos])
  rcases lt_or_gt_of_ne hx₀_ne with hlt0 | hgt0
  · rcases hφ_mono_or with hm | ha
    · left; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨by linarith [hx.1], hx.2.le⟩
        have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact hm (hsub' hxs_m') (hsub' hmem) hx.1
        exact hdist_lt x hmem (hg_anti_p ⟨hx₀.1.le, hlt0.le⟩
          ⟨(hγ_eq_φ x (hsub' hmem)).1.1.le, ((hside_m x hmem).2 hlt0).le⟩ hlt_φ)
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨hx.1.le, by linarith [hx.2]⟩
        have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact hm (hsub' hmem) (hsub' hxs_m') hx.2
        exact hdist_gt x hmem (hg_anti_p
          ⟨(hγ_eq_φ x (hsub' hmem)).1.1.le, ((hside_m x hmem).2 hlt0).le⟩ ⟨hx₀.1.le, hlt0.le⟩ hgt_φ)
    · right; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨by linarith [hx.1], hx.2.le⟩
        have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact ha (hsub' hxs_m') (hsub' hmem) hx.1
        exact hdist_gt x hmem (hg_anti_p
          ⟨(hγ_eq_φ x (hsub' hmem)).1.1.le, ((hside_m x hmem).2 hlt0).le⟩ ⟨hx₀.1.le, hlt0.le⟩ hgt_φ)
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨hx.1.le, by linarith [hx.2]⟩
        have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact ha (hsub' hmem) (hsub' hxs_m') hx.2
        exact hdist_lt x hmem (hg_anti_p ⟨hx₀.1.le, hlt0.le⟩
          ⟨(hγ_eq_φ x (hsub' hmem)).1.1.le, ((hside_m x hmem).2 hlt0).le⟩ hlt_φ)
  · rcases hφ_mono_or with hm | ha
    · right; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨by linarith [hx.1], hx.2.le⟩
        have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact hm (hsub' hxs_m') (hsub' hmem) hx.1
        exact hdist_gt x hmem (hg_mono_p ⟨hgt0.le, hx₀.2.le⟩
          ⟨((hside_m x hmem).1 hgt0).le, (hγ_eq_φ x (hsub' hmem)).1.2.le⟩ hlt_φ)
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨hx.1.le, by linarith [hx.2]⟩
        have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact hm (hsub' hmem) (hsub' hxs_m') hx.2
        exact hdist_lt x hmem (hg_mono_p
          ⟨((hside_m x hmem).1 hgt0).le, (hγ_eq_φ x (hsub' hmem)).1.2.le⟩ ⟨hgt0.le, hx₀.2.le⟩ hgt_φ)
    · left; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨by linarith [hx.1], hx.2.le⟩
        have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact ha (hsub' hxs_m') (hsub' hmem) hx.1
        exact hdist_lt x hmem (hg_mono_p
          ⟨((hside_m x hmem).1 hgt0).le, (hγ_eq_φ x (hsub' hmem)).1.2.le⟩ ⟨hgt0.le, hx₀.2.le⟩ hgt_φ)
      · have hmem : x ∈ Set.Icc (x_s - δ') (x_s + δ') := ⟨hx.1.le, by linarith [hx.2]⟩
        have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact ha (hsub' hmem) (hsub' hxs_m') hx.2
        exact hdist_gt x hmem (hg_mono_p ⟨hgt0.le, hx₀.2.le⟩
          ⟨((hside_m x hmem).1 hgt0).le, (hγ_eq_φ x (hsub' hmem)).1.2.le⟩ hlt_φ)

private lemma mv1_odd_ball_at_p {Z' K_odd : Set ℂ} {z₀ : ℂ} {θ₀ δ_x₀ x₁ r_p0 : ℝ}
    {m₀ M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) {t₀ : Fin m₀ → ℝ → ℝ} {j₁ : Fin m₀}
    {k_r k_l : ℤ}
    (ht₀_an : ∀ j : Fin m₀, AnalyticAt ℝ (t₀ j) 0 ∧ ContDiffOn ℝ sm (t₀ j) (Set.Ioo (-δ_x₀) δ_x₀))
    (hx₁ : x₁ ∈ Set.Ioo (-δ_x₀) δ_x₀)
    (hrp0_pos : 0 < r_p0)
    (hK_sub_Z' : K_odd ⊆ Z')
    (hrp0 : ∀ w ∈ Metric.ball (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩) r_p0,
      w ∈ Z' ↔ ((Complex.exp (Complex.I * (θ₀ : ℂ)))⁻¹ * (w - z₀)).im =
        ((Complex.exp (Complex.I * (θ₀ : ℂ)))⁻¹ * (w - z₀)).re * t₀ j₁ ((Complex.exp (Complex.I * (θ₀ : ℂ)))⁻¹ * (w - z₀)).re)
    (hK_def : ∀ w : ℂ, w ∈ K_odd ↔
      (w ∈ Z' ∧ w ≠ (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩) ∧
        ∃ k : ℤ, Odd k ∧ polyWinding hM v w = (k : ℝ)) ∨
      w = z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩)
    (hγ₁_Z : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀,
      z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t₀ j₁ x⟩ ∈ Z')
    (hγ₁_ne_p : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀, x ≠ x₁ →
      z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t₀ j₁ x⟩ ≠
        z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩)
    (hγ₁_not_Γ : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀, x ≠ x₁ →
      z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t₀ j₁ x⟩ ∉ polyImg hM v)
    (hk_r_ev : ∀ᶠ x in 𝓝[>] x₁,
      polyWinding hM v (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t₀ j₁ x⟩) = (k_r : ℝ))
    (hk_l_ev : ∀ᶠ x in 𝓝[<] x₁,
      polyWinding hM v (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x, x * t₀ j₁ x⟩) = (k_l : ℝ))
    (hkr_kl : k_r = k_l + 1) :
    mv1OddBallAt K_odd (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩)
      (z₀ + Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟨x₁, x₁ * t₀ j₁ x₁⟩) := by
  set e₀ : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [show Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  set p : ℂ := z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩
  let γ₁ : ℝ → ℂ := fun x => z₀ + e₀ * ⟨x, x * t₀ j₁ x⟩
  -- Near `p`, `K_odd` is `γ₁` on one side of `x₁` plus `{p}`!
  let g : ℝ → ℝ := fun x => ‖γ₁ x - p‖ ^ 2
  have hgd : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀,
      HasDerivAt g (2 * ((x - x₁) + (x * t₀ j₁ x - x₁ * t₀ j₁ x₁) *
        (t₀ j₁ x + x * deriv (t₀ j₁) x))) x := fun x hx => by
    have htd : HasDerivAt (t₀ j₁) (deriv (t₀ j₁) x) x :=
      (((ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt smTop_ne_zero).hasDerivAt
    have h1 : HasDerivAt (fun s => s - x₁) 1 x := (hasDerivAt_id x).sub_const x₁
    have h2 : HasDerivAt (fun s => s * t₀ j₁ s - x₁ * t₀ j₁ x₁) (t₀ j₁ x + x * deriv (t₀ j₁) x) x :=
      (((hasDerivAt_id x).mul htd).sub_const _).congr_deriv (by simp only [id]; ring)
    have hgeq : g = fun s => (s - x₁) ^ 2 + (s * t₀ j₁ s - x₁ * t₀ j₁ x₁) ^ 2 := funext fun s => by
      dsimp [g, γ₁, p]
      rw [show z₀ + e₀ * ⟨s, s * t₀ j₁ s⟩ - (z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩) =
            e₀ * ⟨s - x₁, s * t₀ j₁ s - x₁ * t₀ j₁ x₁⟩ by
            rw [show z₀ + e₀ * ⟨s, s * t₀ j₁ s⟩ - (z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩) = e₀ * (⟨s, s * t₀ j₁ s⟩ - ⟨x₁, x₁ * t₀ j₁ x₁⟩) by ring]; rfl,
          norm_mul, he₀_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hgeq]; exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
  -- Derivative at `x₁` is `0`; second derivative is `2 * (1 + (t₀ j₁ x₁ + x₁ * t')²) > 0`!
  -- Simply check `deriv g x` has same sign as `x - x₁` near `x₁` by `HasDerivAt` of `deriv g`!
  have hdg_sign : ∃ δ_g : ℝ, 0 < δ_g ∧
      (∀ x ∈ Set.Ioo (x₁ - δ_g) (x₁ + δ_g), x ∈ Set.Ioo (-δ_x₀) δ_x₀ ∧
        (x₁ < x → 0 < deriv g x) ∧ (x < x₁ → deriv g x < 0)) := by
    let q : ℝ → ℝ := fun x => (x - x₁) + (x * t₀ j₁ x - x₁ * t₀ j₁ x₁) * (t₀ j₁ x + x * deriv (t₀ j₁) x)
    have htd_cd : ContDiffOn ℝ sm (deriv (t₀ j₁)) (Set.Ioo (-δ_x₀) δ_x₀) := fun x hx => by
      have hcd : ContDiffAt ℝ sm (t₀ j₁) x := (ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hx)
      have hf : ContDiffAt ℝ sm (fun y => fderiv ℝ (t₀ j₁) y 1) x :=
        (hcd.fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const
      refine (hf.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => ?_)).contDiffWithinAt
      exact ((((ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt smTop_ne_zero).hasFDerivAt.hasDerivAt.deriv)
    have htd1 := ((ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hx₁)).differentiableAt smTop_ne_zero |>.hasDerivAt
    have htdd1 := (htd_cd.contDiffAt (isOpen_Ioo.mem_nhds hx₁)).differentiableAt smTop_ne_zero |>.hasDerivAt
    have hqd : HasDerivAt q (1 + (t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁) ^ 2) x₁ := by
      have h1 : HasDerivAt (fun x => x - x₁) 1 x₁ := (hasDerivAt_id x₁).sub_const x₁
      have h2 : HasDerivAt (fun x => x * t₀ j₁ x - x₁ * t₀ j₁ x₁) (t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁) x₁ :=
        (((hasDerivAt_id x₁).mul htd1).sub_const _).congr_deriv (by simp only [id]; ring)
      have h3 : HasDerivAt (fun x => t₀ j₁ x + x * deriv (t₀ j₁) x)
          (deriv (t₀ j₁) x₁ + (deriv (t₀ j₁) x₁ + x₁ * deriv (deriv (t₀ j₁)) x₁)) x₁ :=
        htd1.add ((hasDerivAt_id x₁).mul htdd1 |>.congr_deriv (by simp only [id]; ring))
      exact (h1.add (h2.mul h3)).congr_deriv (by simp; ring)
    have hq0 : q x₁ = 0 := by simp [q]
    have hpos_q : 0 < 1 + (t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁) ^ 2 := by positivity
    have hslope := hasDerivAt_iff_tendsto_slope.mp hqd
    have hev_p := hslope.eventually (Ioi_mem_nhds hpos_q)
    rw [eventually_nhdsWithin_iff] at hev_p
    obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.eventually_nhds_iff.mp (hev_p.and (isOpen_Ioo.mem_nhds hx₁))
    refine ⟨δ_g, hδg_pos, fun x hx => ?_⟩
    have hd := hδg (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    refine ⟨hd.2, fun hgt => ?_, fun hlt => ?_⟩
    · have hs := hd.1 hgt.ne'; rw [slope_def_field, hq0, sub_zero, div_pos_iff] at hs
      have hqx : 0 < q x := by rcases hs with ⟨h, _⟩ | ⟨_, h⟩; exact h; linarith
      rw [(hgd x hd.2).deriv]; dsimp [q] at hqx; linarith
    · have hs := hd.1 hlt.ne; rw [slope_def_field, hq0, sub_zero, div_pos_iff] at hs
      have hqx : q x < 0 := by rcases hs with ⟨_, h⟩ | ⟨h, _⟩; linarith; exact h
      rw [(hgd x hd.2).deriv]; dsimp [q] at hqx; linarith
  obtain ⟨δ_g, hδg_pos, hδg⟩ := hdg_sign
  have hnb_ev : ∀ᶠ x in 𝓝 x₁,
      (x₁ < x → (x₁ < x ∧ polyWinding hM v (γ₁ x) = (k_r : ℝ))) ∧
      (x < x₁ → (x < x₁ ∧ polyWinding hM v (γ₁ x) = (k_l : ℝ))) := by
    have h1 : ∀ᶠ x in 𝓝 x₁, x₁ < x → x₁ < x ∧ polyWinding hM v (γ₁ x) = (k_r : ℝ) := by
      rw [eventually_nhdsWithin_iff] at hk_r_ev
      filter_upwards [hk_r_ev] with x hx hgt; exact ⟨hgt, hx hgt⟩
    have h2 : ∀ᶠ x in 𝓝 x₁, x < x₁ → x < x₁ ∧ polyWinding hM v (γ₁ x) = (k_l : ℝ) := by
      rw [eventually_nhdsWithin_iff] at hk_l_ev
      filter_upwards [hk_l_ev] with x hx hlt; exact ⟨hlt, hx hlt⟩
    exact h1.and h2
  obtain ⟨δ_w, hδw_pos, hδw⟩ := Metric.eventually_nhds_iff.mp hnb_ev
  set δ_p : ℝ := min (min δ_g δ_w) (r_p0 / 2)
  have hδp_pos : 0 < δ_p := by dsimp [δ_p]; positivity
  have hδp_le_g : δ_p ≤ δ_g := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδp_le_w : δ_p ≤ δ_w := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδp_le_r : δ_p ≤ r_p0 / 2 := min_le_right _ _
  have hg_cont_p : ContinuousOn g (Set.Icc (x₁ - δ_p / 2) (x₁ + δ_p / 2)) := fun x hx =>
    (hgd x (hδg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1).continuousAt.continuousWithinAt
  have hg_mono_p : StrictMonoOn g (Set.Icc x₁ (x₁ + δ_p / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hg_cont_p.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => by rw [interior_Icc] at hx; exact (hδg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.1 hx.1)
  have hg_anti_p : StrictAntiOn g (Set.Icc (x₁ - δ_p / 2) x₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hg_cont_p.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (fun x hx => by rw [interior_Icc] at hx; exact (hδg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2 hx.2)
  set r_max : ℝ := min (δ_p / 4) (r_p0 / 2)
  have hrm_pos : 0 < r_max := by dsimp [r_max]; positivity
  have hball_eq_γ : ∀ w ∈ Metric.ball p r_max, w ∈ Z' →
      ∃ x ∈ Set.Ioo (x₁ - δ_p / 2) (x₁ + δ_p / 2), w = γ₁ x := fun w hw hwZ => by
    have hw_rp : w ∈ Metric.ball p r_p0 := Metric.ball_subset_ball (by
      dsimp [r_max]; linarith [min_le_right (δ_p / 4) (r_p0 / 2)]) hw
    have him := (hrp0 w hw_rp).mp hwZ
    set x := (e₀⁻¹ * (w - z₀)).re
    have hweq : w = γ₁ x := by
      have hy : e₀⁻¹ * (w - z₀) = ⟨x, x * t₀ j₁ x⟩ := Complex.ext rfl him
      dsimp [γ₁]; rw [← hy, ← mul_assoc, mul_inv_cancel₀ he₀_ne, one_mul]; ring
    have hx_dist : |x - x₁| < r_max := by
      have h1 : ‖w - p‖ < r_max := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h2 : |x - x₁| ≤ ‖e₀⁻¹ * (w - p)‖ := by
        have := Complex.abs_re_le_norm (e₀⁻¹ * (w - p))
        have hre : (e₀⁻¹ * (w - p)).re = x - x₁ := by
          rw [show w - p = (w - z₀) - (p - z₀) by ring, mul_sub]
          have hp_y : e₀⁻¹ * (p - z₀) = ⟨x₁, x₁ * t₀ j₁ x₁⟩ := by
            dsimp [p]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
          rw [hp_y]; simp [x]
        rwa [hre] at this
      rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul] at h2; linarith
    refine ⟨x, ⟨by linarith [(abs_lt.mp hx_dist).1, min_le_left (δ_p / 4) (r_p0 / 2)],
                by linarith [(abs_lt.mp hx_dist).2, min_le_left (δ_p / 4) (r_p0 / 2)]⟩, hweq⟩
  have hreg_of_side : ∀ w ∈ Metric.ball p r_max, w ∈ K_odd → w ≠ p → IsRegGraph K_odd w := by
    intro w hw hwK hwp
    obtain ⟨x, hx, rfl⟩ := hball_eq_γ w hw (hK_sub_Z' hwK)
    have hxn : x ≠ x₁ := fun h => hwp (by subst h; rfl)
    have hdist_w : ‖γ₁ x - p‖ < r_max := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    -- Pick tiny `a, b > 0` so the box around `γ₁ x` misses `p` and stays in `ball p r_max`,
    -- where `K_odd` matches `Z'` (since `polyWinding` is constant and odd at `γ₁ x`)!
    have hwΓ : γ₁ x ∉ polyImg hM v := hγ₁_not_Γ x (hδg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1 hxn
    have hodd_x : ∃ k : ℤ, Odd k ∧ polyWinding hM v (γ₁ x) = (k : ℝ) := by
      rcases (hK_def _).mp hwK with ⟨_, _, hk⟩ | heq; exact hk; exact absurd heq hwp
    obtain ⟨kx, hkx_odd, hkx⟩ := hodd_x
    have hloc_odd : ∀ᶠ y in 𝓝 (γ₁ x), y ∈ Z' → y ∈ K_odd := by
      have hnb := ((isCompact_polyImg hM v).isClosed.isOpen_compl.inter
        isClosed_singleton.isOpen_compl).mem_nhds ⟨hwΓ, hwp⟩
      filter_upwards [hnb, (continuousAt_polyWinding hM v hwΓ).tendsto.eventually
        (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hdist hyZ
      obtain ⟨ky, hky⟩ := exists_int_polyWinding hM v hy.1
      rw [Real.dist_eq, hkx, hky] at hdist
      have : ky = kx := by
        rw [abs_lt] at hdist
        have i1 : kx - 1 < ky := by exact_mod_cast (by linarith : (kx : ℝ) - 1 < ky)
        have i2 : ky < kx + 1 := by exact_mod_cast (by linarith : (ky : ℝ) < kx + 1)
        omega
      exact (hK_def _).mpr (Or.inl ⟨hyZ, hy.2, ky, this ▸ hkx_odd, hky⟩)
    let f : ℝ → ℝ := fun s => (x + s) * t₀ j₁ (x + s) - x * t₀ j₁ x
    have hx_in : x ∈ Set.Ioo (-δ_x₀) δ_x₀ := (hδg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    have hf_cd : ContDiffAt ℝ sm f 0 :=
      ((contDiffAt_const.add contDiffAt_id).mul
        ((show ContDiffAt ℝ sm (t₀ j₁) (x + (0 : ℝ)) by simpa using (ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hx_in)).comp 0 (contDiffAt_const.add contDiffAt_id))).sub
        contDiffAt_const
    obtain ⟨ρ_f, hρf_pos, hρf⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw) hloc_odd)
    have hbox_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ sm f s ∧ x + s ∈ Set.Ioo (-δ_x₀) δ_x₀ := by
      filter_upwards [(continuousAt_const.add continuousAt_id).tendsto.eventually (isOpen_Ioo.mem_nhds (show x + (0 : ℝ) ∈ Set.Ioo (-δ_x₀) δ_x₀ by rwa [add_zero]))]
        with s hs
      refine ⟨((contDiffAt_const.add contDiffAt_id).mul
        ((show ContDiffAt ℝ sm (t₀ j₁) (x + s) from (ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hs)).comp s
          (contDiffAt_const.add contDiffAt_id))).sub contDiffAt_const, hs⟩
    obtain ⟨a₀, ha₀_pos, ha₀⟩ := Metric.eventually_nhds_iff.mp hbox_ev
    set b : ℝ := ρ_f / 4
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hf_lt_ev : ∀ᶠ s in 𝓝 (0 : ℝ), |f s| < b :=
      (continuous_abs.continuousAt.comp hf_cd.continuousAt).tendsto.eventually
        (isOpen_Iio.mem_nhds (show |f 0| < b by rw [hf0, abs_zero]; exact hb_pos))
    obtain ⟨a₁, ha₁_pos, ha₁⟩ := Metric.eventually_nhds_iff.mp hf_lt_ev
    set a : ℝ := min (min (a₀ / 2) (a₁ / 2)) (ρ_f / 4)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hbox_sub : ∀ w' : ℂ,
        let y := e₀⁻¹ * (w' - γ₁ x)
        y.re ∈ Set.Icc (-a) a → y.im ∈ Set.Icc (-b) b → w' ∈ Metric.ball (γ₁ x) ρ_f := by
      intro w' y hy1 hy2
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖w' - γ₁ x‖ = ‖y‖ := by
        dsimp [y]; rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]
      rw [h1]
      have h2 := Complex.norm_le_abs_re_add_abs_im y
      have hr1 : |y.re| ≤ a := abs_le.mpr hy1
      have hr2 : |y.im| ≤ b := abs_le.mpr hy2
      have ha_le : a ≤ ρ_f / 4 := min_le_right _ _
      dsimp [b] at hr2; linarith
    refine ⟨θ₀, a, b, f, ha_pos, hb_pos, fun s hs => ?_, hf0, fun s hs => ?_, ?_, ?_⟩
    · have hs0 : dist s 0 < a₀ := by
        have ha_l : a ≤ min (a₀ / 2) (a₁ / 2) := min_le_left _ _
        have ha_0 : a ≤ a₀ / 2 := le_trans ha_l (min_le_left _ _)
        rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hs]
      exact (ha₀ hs0).1.contDiffWithinAt
    · have hs1 : dist s 0 < a₁ := by
        have ha_l : a ≤ min (a₀ / 2) (a₁ / 2) := min_le_left _ _
        have ha_1 : a ≤ a₁ / 2 := le_trans ha_l (min_le_right _ _)
        rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hs]
      exact ha₁ hs1
    · intro w' y hy1 hy2
      have hw'_b := hbox_sub w' ⟨hy1.1.le, hy1.2.le⟩ ⟨hy2.1.le, hy2.2.le⟩
      have hw'_rp : w' ∈ Metric.ball p r_p0 := Metric.ball_subset_ball (by
        dsimp [r_max]; linarith [min_le_right (δ_p / 4) (r_p0 / 2)]) (hρf (Metric.mem_ball.mp hw'_b)).1
      have hre_y : (e₀⁻¹ * (w' - z₀)).re = x + y.re := by
        rw [show w' - z₀ = (w' - γ₁ x) + (γ₁ x - z₀) by ring, mul_add]
        have h1 : e₀⁻¹ * (γ₁ x - z₀) = ⟨x, x * t₀ j₁ x⟩ := by
          dsimp [γ₁]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
        rw [h1, Complex.add_re]; change y.re + x = x + y.re; ring
      have him_y : (e₀⁻¹ * (w' - z₀)).im = x * t₀ j₁ x + y.im := by
        rw [show w' - z₀ = (w' - γ₁ x) + (γ₁ x - z₀) by ring, mul_add]
        have h1 : e₀⁻¹ * (γ₁ x - z₀) = ⟨x, x * t₀ j₁ x⟩ := by
          dsimp [γ₁]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
        rw [h1, Complex.add_im]; change y.im + x * t₀ j₁ x = x * t₀ j₁ x + y.im; ring
      constructor
      · intro hk'; have := (hrp0 w' hw'_rp).mp (hK_sub_Z' hk')
        rw [hre_y, him_y] at this; dsimp [f]; linarith
      · intro him_eq; refine (hρf (Metric.mem_ball.mp hw'_b)).2 ((hrp0 w' hw'_rp).mpr ?_)
        rw [hre_y, him_y]; dsimp [f] at him_eq; linarith
    · intro w' y hy1 hy2
      have hw'_b := hbox_sub w' hy1 hy2
      have hw'_rp : w' ∈ Metric.ball p r_p0 := Metric.ball_subset_ball (by
        dsimp [r_max]; linarith [min_le_right (δ_p / 4) (r_p0 / 2)]) (hρf (Metric.mem_ball.mp hw'_b)).1
      have hre_y : (e₀⁻¹ * (w' - z₀)).re = x + y.re := by
        rw [show w' - z₀ = (w' - γ₁ x) + (γ₁ x - z₀) by ring, mul_add]
        have h1 : e₀⁻¹ * (γ₁ x - z₀) = ⟨x, x * t₀ j₁ x⟩ := by
          dsimp [γ₁]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
        rw [h1, Complex.add_re]; change y.re + x = x + y.re; ring
      have him_y : (e₀⁻¹ * (w' - z₀)).im = x * t₀ j₁ x + y.im := by
        rw [show w' - z₀ = (w' - γ₁ x) + (γ₁ x - z₀) by ring, mul_add]
        have h1 : e₀⁻¹ * (γ₁ x - z₀) = ⟨x, x * t₀ j₁ x⟩ := by
          dsimp [γ₁]; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
        rw [h1, Complex.add_im]; change y.im + x * t₀ j₁ x = x * t₀ j₁ x + y.im; ring
      constructor
      · intro hk'; have := (hrp0 w' hw'_rp).mp (hK_sub_Z' hk')
        rw [hre_y, him_y] at this; dsimp [f]; linarith
      · intro him_eq; refine (hρf (Metric.mem_ball.mp hw'_b)).2 ((hrp0 w' hw'_rp).mpr ?_)
        rw [hre_y, him_y]; dsimp [f] at him_eq; linarith
  refine ⟨r_max, hrm_pos, hreg_of_side, fun r hr => ?_⟩
  have hg0 : g x₁ = 0 := by simp [g, γ₁, p]
  have hgp : r ^ 2 < g (x₁ + δ_p / 2) := by
    have h1 : (δ_p / 2) ^ 2 ≤ g (x₁ + δ_p / 2) := by
      dsimp [g, γ₁, p]
      rw [show z₀ + e₀ * ⟨x₁ + δ_p / 2, _⟩ - (z₀ + e₀ * ⟨x₁, _⟩) =
            e₀ * ⟨δ_p / 2, _⟩ by
            rw [show z₀ + e₀ * ⟨x₁ + δ_p / 2, (x₁ + δ_p / 2) * t₀ j₁ (x₁ + δ_p / 2)⟩ - (z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩) = e₀ * (⟨x₁ + δ_p / 2, (x₁ + δ_p / 2) * t₀ j₁ (x₁ + δ_p / 2)⟩ - ⟨x₁, x₁ * t₀ j₁ x₁⟩) by ring]; congr 1; apply Complex.ext
            · change (x₁ + δ_p / 2) - x₁ = δ_p / 2; ring
            · rfl,
          norm_mul, he₀_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]; nlinarith [sq_nonneg ((x₁ + δ_p / 2) * t₀ j₁ (x₁ + δ_p / 2) - x₁ * t₀ j₁ x₁)]
    nlinarith [hr.1, hr.2, min_le_left (δ_p / 4) (r_p0 / 2)]
  have hgn : r ^ 2 < g (x₁ - δ_p / 2) := by
    have h1 : (δ_p / 2) ^ 2 ≤ g (x₁ - δ_p / 2) := by
      dsimp [g, γ₁, p]
      rw [show z₀ + e₀ * ⟨x₁ - δ_p / 2, _⟩ - (z₀ + e₀ * ⟨x₁, _⟩) =
            e₀ * ⟨-(δ_p / 2), _⟩ by
            rw [show z₀ + e₀ * ⟨x₁ - δ_p / 2, (x₁ - δ_p / 2) * t₀ j₁ (x₁ - δ_p / 2)⟩ - (z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩) = e₀ * (⟨x₁ - δ_p / 2, (x₁ - δ_p / 2) * t₀ j₁ (x₁ - δ_p / 2)⟩ - ⟨x₁, x₁ * t₀ j₁ x₁⟩) by ring]; congr 1; apply Complex.ext
            · change (x₁ - δ_p / 2) - x₁ = -(δ_p / 2); ring
            · rfl,
          norm_mul, he₀_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]; nlinarith [sq_nonneg ((x₁ - δ_p / 2) * t₀ j₁ (x₁ - δ_p / 2) - x₁ * t₀ j₁ x₁)]
    nlinarith [hr.1, hr.2, min_le_left (δ_p / 4) (r_p0 / 2)]
  obtain ⟨xr, hxrI, hxr⟩ := intermediate_value_Icc (by linarith : x₁ ≤ x₁ + δ_p / 2)
    (hg_cont_p.mono (Set.Icc_subset_Icc (by linarith) le_rfl)) ⟨by nlinarith [hr.1, hg0], hgp.le⟩
  obtain ⟨xl, hxlI, hxl⟩ := intermediate_value_Icc' (by linarith : x₁ - δ_p / 2 ≤ x₁)
    (hg_cont_p.mono (Set.Icc_subset_Icc le_rfl (by linarith))) ⟨by nlinarith [hr.1, hg0], hgn.le⟩
  have hxr_gt : x₁ < xr := lt_of_le_of_ne hxrI.1 fun h => by rw [← h, hg0] at hxr; nlinarith [hr.1]
  have hxl_lt : xl < x₁ := lt_of_le_of_ne hxlI.2 fun h => by rw [h, hg0] at hxl; nlinarith [hr.1]
  have hxr_in : xr ∈ Set.Ioo (x₁ - δ_p / 2) (x₁ + δ_p / 2) :=
    ⟨by linarith, lt_of_le_of_ne hxrI.2 fun h => by rw [h] at hxr; linarith⟩
  have hxl_in : xl ∈ Set.Ioo (x₁ - δ_p / 2) (x₁ + δ_p / 2) :=
    ⟨lt_of_le_of_ne hxlI.1 fun h => by rw [← h] at hxl; linarith, by linarith⟩
  have hxr_W : polyWinding hM v (γ₁ xr) = (k_r : ℝ) :=
    ((hδw (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxr_gt)]; linarith [hxr_in.2])).1 hxr_gt).2
  have hxl_W : polyWinding hM v (γ₁ xl) = (k_l : ℝ) :=
    ((hδw (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxl_lt)]; linarith [hxl_in.1])).2 hxl_lt).2
  have hpair_eq : ∀ w : ℂ, w ∈ K_odd ∩ Metric.sphere p r ↔
      (Odd k_r ∧ w = γ₁ xr) ∨ (Odd k_l ∧ w = γ₁ xl) := fun w => by
    constructor
    · rintro ⟨hwK, hws⟩
      have hwb : w ∈ Metric.ball p r_max := by rw [Metric.mem_ball]; rw [Metric.mem_sphere.mp hws]; exact hr.2
      obtain ⟨x, hx, rfl⟩ := hball_eq_γ w hwb (hK_sub_Z' hwK)
      have hgx : g x = r ^ 2 := by
        dsimp [g]; rw [Metric.mem_sphere, dist_eq_norm] at hws; rw [hws]
      have hxn : x ≠ x₁ := fun h => by subst h; rw [hg0] at hgx; nlinarith [hr.1]
      rcases lt_or_gt_of_ne hxn with hlt | hgt
      · have hxeq : x = xl := hg_anti_p.injOn ⟨hx.1.le, hlt.le⟩ ⟨hxl_in.1.le, hxl_lt.le⟩ (hgx.trans hxl.symm)
        rw [hxeq] at hwK ⊢
        rcases (hK_def _).mp hwK with ⟨_, _, k, hk_odd, hk⟩ | heq
        · rw [hxl_W] at hk; have : k = k_l := by exact_mod_cast hk.symm
          exact Or.inr ⟨this ▸ hk_odd, rfl⟩
        · exact absurd heq (hγ₁_ne_p xl (hδg xl ⟨by linarith [hxl_in.1], by linarith [hxl_in.2]⟩).1 hxl_lt.ne)
      · have hxeq : x = xr := hg_mono_p.injOn ⟨hgt.le, hx.2.le⟩ ⟨hxr_gt.le, hxr_in.2.le⟩ (hgx.trans hxr.symm)
        rw [hxeq] at hwK ⊢
        rcases (hK_def _).mp hwK with ⟨_, _, k, hk_odd, hk⟩ | heq
        · rw [hxr_W] at hk; have : k = k_r := by exact_mod_cast hk.symm
          exact Or.inl ⟨this ▸ hk_odd, rfl⟩
        · exact absurd heq (hγ₁_ne_p xr (hδg xr ⟨by linarith [hxr_in.1], by linarith [hxr_in.2]⟩).1 hxr_gt.ne')
    · rintro (⟨hodd, rfl⟩ | ⟨hodd, rfl⟩)
      · refine ⟨(hK_def _).mpr (Or.inl ⟨hγ₁_Z xr (hδg xr ⟨by linarith [hxr_in.1], by linarith [hxr_in.2]⟩).1,
          hγ₁_ne_p xr (hδg xr ⟨by linarith [hxr_in.1], by linarith [hxr_in.2]⟩).1 hxr_gt.ne',
          k_r, hodd, hxr_W⟩), ?_⟩
        rw [Metric.mem_sphere, dist_eq_norm]
        have : ‖γ₁ xr - p‖ ^ 2 = r ^ 2 := hxr
        nlinarith [norm_nonneg (γ₁ xr - p), hr.1]
      · refine ⟨(hK_def _).mpr (Or.inl ⟨hγ₁_Z xl (hδg xl ⟨by linarith [hxl_in.1], by linarith [hxl_in.2]⟩).1,
          hγ₁_ne_p xl (hδg xl ⟨by linarith [hxl_in.1], by linarith [hxl_in.2]⟩).1 hxl_lt.ne,
          k_l, hodd, hxl_W⟩), ?_⟩
        rw [Metric.mem_sphere, dist_eq_norm]
        have : ‖γ₁ xl - p‖ ^ 2 = r ^ 2 := hxl
        nlinarith [norm_nonneg (γ₁ xl - p), hr.1]
  refine ⟨?_, ?_⟩
  · by_cases hodd_r : Odd k_r
    · have hev_l : ¬Odd k_l := fun h => by
        obtain ⟨a, ha⟩ := hodd_r; obtain ⟨b, hb⟩ := h; omega
      refine ⟨{γ₁ xr}, fun w => by simp [hpair_eq w, hodd_r, hev_l], by simp⟩
    · have hodd_l : Odd k_l := by
        have hev_r : Even k_r := Int.not_odd_iff_even.mp hodd_r
        obtain ⟨a, ha⟩ := hev_r; exact ⟨a - 1, by omega⟩
      refine ⟨{γ₁ xl}, fun w => by simp [hpair_eq w, hodd_r, hodd_l], by simp⟩
  -- Crosses `sphere p r` strictly along any injective continuous curve in `K_odd`!
  · exact mv1_odd_ball_at_p_cross hr.1 hr.2 hK_sub_Z' rfl hg_mono_p hg_anti_p hball_eq_γ

private lemma mv1_gj_cmp {t : ℝ → ℝ} {δ_x r_j r x₀ : ℝ}
    (_hδx : 0 < δ_x) (hr_pos : 0 < r) (hr_lt : r < r_j) (hrj_lt : 2 * r_j < δ_x)
    (ht_c : ContinuousOn t (Set.Ioo (-δ_x) δ_x))
    (huniq : ∀ r' ∈ Set.Ioo (0 : ℝ) r_j,
      (∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) (2 * r_j) ∧ x ^ 2 * (1 + t x ^ 2) = r' ^ 2) ∧
      (∃! x : ℝ, x ∈ Set.Ioo (-(2 * r_j)) (0 : ℝ) ∧ x ^ 2 * (1 + t x ^ 2) = r' ^ 2))
    (hx₀ : x₀ ∈ Set.Ioo (-δ_x) δ_x) (hx₀_bd : |x₀| < 2 * r_j)
    (hgj_0 : x₀ ^ 2 * (1 + t x₀ ^ 2) = r ^ 2)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(2 * r_j)) (2 * r_j)) :
    (0 < x₀ → 0 < u → (u ^ 2 * (1 + t u ^ 2) < r ^ 2 ↔ u < x₀) ∧ (r ^ 2 < u ^ 2 * (1 + t u ^ 2) ↔ x₀ < u)) ∧
    (x₀ < 0 → u < 0 → (u ^ 2 * (1 + t u ^ 2) < r ^ 2 ↔ x₀ < u) ∧ (r ^ 2 < u ^ 2 * (1 + t u ^ 2) ↔ u < x₀)) := by
  let gj : ℝ → ℝ := fun v => v ^ 2 * (1 + t v ^ 2)
  have hgj_cont : ContinuousOn gj (Set.Ioo (-δ_x) δ_x) :=
    (continuousOn_id.pow 2).mul (continuousOn_const.add (ht_c.pow 2))
  have hgj0 : gj 0 = 0 := by dsimp [gj]; ring
  have hgjx : gj x₀ = r ^ 2 := hgj_0
  constructor
  · intro hx0p hup
    have hlt_imp : u < x₀ → gj u < r ^ 2 := fun hux => by
      by_contra hge; push Not at hge
      obtain ⟨u', hu', hgu'⟩ := intermediate_value_Icc hup.le
        (hgj_cont.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hx₀.2]⟩)
        ⟨by rw [hgj0]; exact sq_nonneg r, hge⟩
      have hu'_pos : 0 < u' := lt_of_le_of_ne hu'.1 fun h => by
        rw [← h, hgj0] at hgu'; nlinarith
      have huniq_r := (huniq r ⟨hr_pos, hr_lt⟩).1
      have heq := huniq_r.unique
        ⟨⟨hu'_pos, lt_trans (lt_of_le_of_lt hu'.2 hux) (abs_lt.mp hx₀_bd).2⟩, hgu'⟩
        ⟨⟨hx0p, (abs_lt.mp hx₀_bd).2⟩, hgjx⟩
      linarith [hu'.2]
    have hgt_imp : x₀ < u → r ^ 2 < gj u := fun hxu => by
      by_contra hle; push Not at hle
      have hgu_pos : 0 < gj u := by dsimp [gj]; nlinarith [sq_nonneg (t u)]
      rcases hle.eq_or_lt with heq | hlt
      · have huniq_r := (huniq r ⟨hr_pos, hr_lt⟩).1
        have := huniq_r.unique ⟨⟨hup, hu.2⟩, heq⟩ ⟨⟨hx0p, (abs_lt.mp hx₀_bd).2⟩, hgjx⟩
        linarith
      · set r' := Real.sqrt (gj u)
        have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hgu_pos
        have hr'_sq : r' ^ 2 = gj u := Real.sq_sqrt hgu_pos.le
        have hr'_lt : r' < r_j := by
          have : r' < r := lt_of_pow_lt_pow_left₀ 2 hr_pos.le (by rw [hr'_sq]; exact hlt)
          exact lt_trans this hr_lt
        obtain ⟨u', hu', hgu'⟩ := intermediate_value_Icc (a := 0) (b := x₀) hx0p.le
          (hgj_cont.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2, hx₀.2]⟩)
          (show gj u ∈ Set.Icc (gj 0) (gj x₀) from ⟨by rw [hgj0]; exact hgu_pos.le, by rw [hgjx]; exact hlt.le⟩)
        have hu'_pos : 0 < u' := lt_of_le_of_ne hu'.1 fun h => by
          rw [← h, hgj0] at hgu'; linarith [hgu_pos]
        have huniq_r' := (huniq r' ⟨hr'_pos, hr'_lt⟩).1
        have := huniq_r'.unique
          ⟨⟨hu'_pos, lt_of_le_of_lt hu'.2 (abs_lt.mp hx₀_bd).2⟩, hgu'.trans hr'_sq.symm⟩
          ⟨⟨hup, hu.2⟩, hr'_sq.symm⟩
        linarith [hu'.2]
    exact ⟨⟨fun h => by rcases lt_trichotomy u x₀ with h1 | rfl | h1; exact h1; linarith [hgjx]; linarith [hgt_imp h1], hlt_imp⟩,
           ⟨fun h => by rcases lt_trichotomy u x₀ with h1 | rfl | h1; linarith [hlt_imp h1]; linarith [hgjx]; exact h1, hgt_imp⟩⟩
  · intro hx0n hun
    have hlt_imp : x₀ < u → gj u < r ^ 2 := fun hxu => by
      by_contra hge; push Not at hge
      obtain ⟨u', hu', hgu'⟩ := intermediate_value_Icc' hun.le
        (hgj_cont.mono fun v hv => ⟨by linarith [hv.1, hx₀.1], by linarith [hv.2]⟩)
        ⟨by rw [hgj0]; exact sq_nonneg r, hge⟩
      have hu'_neg : u' < 0 := lt_of_le_of_ne hu'.2 fun h => by
        rw [h, hgj0] at hgu'; nlinarith
      have huniq_r := (huniq r ⟨hr_pos, hr_lt⟩).2
      have heq := huniq_r.unique
        ⟨⟨lt_trans (abs_lt.mp hx₀_bd).1 (lt_of_lt_of_le hxu hu'.1), hu'_neg⟩, hgu'⟩
        ⟨⟨(abs_lt.mp hx₀_bd).1, hx0n⟩, hgjx⟩
      linarith [hu'.1]
    have hgt_imp : u < x₀ → r ^ 2 < gj u := fun hux => by
      by_contra hle; push Not at hle
      have hgu_pos : 0 < gj u := by dsimp [gj]; nlinarith [sq_nonneg (t u)]
      rcases hle.eq_or_lt with heq | hlt
      · have huniq_r := (huniq r ⟨hr_pos, hr_lt⟩).2
        have := huniq_r.unique ⟨⟨hu.1, hun⟩, heq⟩ ⟨⟨(abs_lt.mp hx₀_bd).1, hx0n⟩, hgjx⟩
        linarith
      · set r' := Real.sqrt (gj u)
        have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hgu_pos
        have hr'_sq : r' ^ 2 = gj u := Real.sq_sqrt hgu_pos.le
        have hr'_lt : r' < r_j := by
          have : r' < r := lt_of_pow_lt_pow_left₀ 2 hr_pos.le (by rw [hr'_sq]; exact hlt)
          exact lt_trans this hr_lt
        obtain ⟨u', hu', hgu'⟩ := intermediate_value_Icc' (a := x₀) (b := 0) hx0n.le
          (hgj_cont.mono fun v hv => ⟨by linarith [hv.1, hx₀.1], by linarith [hv.2]⟩)
          (show gj u ∈ Set.Icc (gj 0) (gj x₀) from ⟨by rw [hgj0]; exact hgu_pos.le, by rw [hgjx]; exact hlt.le⟩)
        have hu'_neg : u' < 0 := lt_of_le_of_ne hu'.2 fun h => by
          rw [h, hgj0] at hgu'; linarith [hgu_pos]
        have huniq_r' := (huniq r' ⟨hr'_pos, hr'_lt⟩).2
        have := huniq_r'.unique
          ⟨⟨lt_of_lt_of_le (abs_lt.mp hx₀_bd).1 hu'.1, hu'_neg⟩, hgu'.trans hr'_sq.symm⟩
          ⟨⟨hu.1, hun⟩, hr'_sq.symm⟩
        linarith [hu'.1]
    exact ⟨⟨fun h => by rcases lt_trichotomy u x₀ with h1 | rfl | h1; linarith [hgt_imp h1]; linarith [hgjx]; exact h1, hlt_imp⟩,
           ⟨fun h => by rcases lt_trichotomy u x₀ with h1 | rfl | h1; exact h1; linarith [hgjx]; linarith [hlt_imp h1], hgt_imp⟩⟩

private lemma mv1_odd_ball_ne_p {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hne : ¬(∀ z : ℂ, u z = 0))
    {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) {p z : ℂ}
    (hΓ_inter : polyImg hM v ∩ accumZeros u = {p})
    (hzp : z ≠ p)
    (hz : z ∈ ({w : ℂ | w ∈ accumZeros u ∧ w ≠ p ∧ ∃ k : ℤ, Odd k ∧ polyWinding hM v w = (k : ℝ)} ∪ {p})) :
    let Z' := accumZeros u
    let K_odd : Set ℂ := {w | w ∈ Z' ∧ w ≠ p ∧ ∃ k : ℤ, Odd k ∧ polyWinding hM v w = (k : ℝ)} ∪ {p}
    mv1OddBallAt K_odd p z := by
  intro Z' K_odd
  let Γ : Set ℂ := polyImg hM v
  have hK_sub_Z' : K_odd ⊆ Z' := fun w hw => by
    rcases hw with h | hwp
    · exact h.1
    · rw [Set.mem_singleton_iff.mp hwp]
      have : p ∈ Γ ∩ Z' := by rw [hΓ_inter]; exact Set.mem_singleton p
      exact this.2
  have hzZ : z ∈ Z' := hK_sub_Z' hz
  have hzΓ : z ∉ Γ := fun h => hzp (by have : z ∈ Γ ∩ Z' := ⟨h, hzZ⟩; rw [hΓ_inter] at this; exact this)
  obtain ⟨kz, hkz_odd, hkz⟩ := hz.elim (fun h => h.2.2) (fun h => absurd h hzp)
  have hnb_w := ((isCompact_polyImg hM v).isClosed.isOpen_compl.inter isClosed_singleton.isOpen_compl).mem_nhds
    ⟨hzΓ, hzp⟩
  obtain ⟨r_w, hrw_pos, hrw⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem hnb_w ((continuousAt_polyWinding hM v hzΓ).tendsto.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))))
  have hK_eq_Z : ∀ w ∈ Metric.ball z r_w, w ∈ K_odd ↔ w ∈ Z' := fun w hw => by
    refine ⟨fun h => hK_sub_Z' h, fun hwZ => ?_⟩
    obtain ⟨⟨hwΓ, hwp⟩, hdist⟩ := hrw hw
    obtain ⟨kw, hkw⟩ := exists_int_polyWinding hM v hwΓ
    change dist (polyWinding hM v w) (polyWinding hM v z) < 1 / 2 at hdist
    rw [Real.dist_eq, hkz, hkw] at hdist
    have : kw = kz := by
      rw [abs_lt] at hdist
      have i1 : kz - 1 < kw := by exact_mod_cast (by linarith : (kz : ℝ) - 1 < kw)
      have i2 : kw < kz + 1 := by exact_mod_cast (by linarith : (kw : ℝ) < kz + 1)
      omega
    exact Or.inl ⟨hwZ, hwp, kw, this ▸ hkz_odd, hkw⟩
  obtain ⟨θ, m, δ_x, δ_y, t, S, hm1, hδx, hδy, hS_ne, ht_an, ht_mono, ht_bd, _, hacc_iff, hgraph⟩ :=
    local_accumZeros_chart hc_pos hgl hne hzZ
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hrm_j : ∀ j : Fin m, ∃ r_j : ℝ, 0 < r_j ∧ 2 * r_j < δ_x ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) r_j,
        (∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) (2 * r_j) ∧ x ^ 2 * (1 + t j x ^ 2) = r ^ 2) ∧
        (∃! x : ℝ, x ∈ Set.Ioo (-(2 * r_j)) (0 : ℝ) ∧ x ^ 2 * (1 + t j x ^ 2) = r ^ 2) :=
    fun j => exists_unique_radius_crossing' hδx (ht_an j).2
  choose r_j hrj_pos hrj_lt hrj_uniq using hrm_j
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set r_min_j : ℝ := Finset.univ.inf' hfin_ne r_j
  have hrmin_pos : 0 < r_min_j := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ => hrj_pos j
  set r_max : ℝ := min (min (r_w / 2) (δ_y / 2)) (min (δ_x / 2) r_min_j)
  have hrm_pos : 0 < r_max := by dsimp [r_max]; positivity
  have hrm_le_w : r_max ≤ r_w / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hrm_le_y : r_max ≤ δ_y / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hrm_le_x : r_max ≤ δ_x / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrm_le_j : ∀ j : Fin m, r_max ≤ r_j j := fun j =>
    le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (Finset.inf'_le r_j (Finset.mem_univ j))
  have hball_box : ∀ w ∈ Metric.ball z r_max,
      let y := e⁻¹ * (w - z); y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y := fun w hw => by
    have hyn : ‖e⁻¹ * (w - z)‖ < r_max := by
      rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) (by linarith)),
           abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm _) (by linarith))⟩
  have hreg_z : ∀ w ∈ Metric.ball z r_max, w ∈ K_odd → w ≠ z → IsRegGraph K_odd w := by
    intro w hw hwK hwz
    have hw_box := hball_box w hw
    have hw_rw : w ∈ Metric.ball z r_w := Metric.ball_subset_ball (by linarith) hw
    rcases (hacc_iff w hw_box).mp (hK_sub_Z' hwK) with rfl | ⟨j, hjS, x, hx, rfl⟩
    · exact absurd rfl hwz
    have hxn : x ≠ 0 := fun h => hwz (by subst h; simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl])
    obtain ⟨_, hloc⟩ := hgraph j hjS x hx
    obtain ⟨ρ_0, hρ0_pos, hρ0⟩ := hloc hxn
    set ρ := min ρ_0 ((r_max - dist (z + e * ⟨x, x * t j x⟩) z) / 2)
    have hρ_pos : 0 < ρ := lt_min hρ0_pos (by
      have : dist (z + e * ⟨x, x * t j x⟩) z < r_max := Metric.mem_ball.mp hw; linarith)
    have hsub_rm : Metric.ball (z + e * ⟨x, x * t j x⟩) ρ ⊆ Metric.ball z r_max := fun w' hw' => by
      rw [Metric.mem_ball] at hw' ⊢
      have h1 := dist_triangle w' (z + e * ⟨x, x * t j x⟩) z
      have h2 : ρ ≤ (r_max - dist (z + e * ⟨x, x * t j x⟩) z) / 2 := min_le_right _ _
      have h3 : dist (z + e * ⟨x, x * t j x⟩) z < r_max := Metric.mem_ball.mp hw
      linarith
    let f : ℝ → ℝ := fun s => (x + s) * t j (x + s) - x * t j x
    have hbox_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ sm f s ∧ x + s ∈ Set.Ioo (-δ_x) δ_x := by
      filter_upwards [(continuousAt_const.add continuousAt_id).tendsto.eventually (isOpen_Ioo.mem_nhds (show x + (0 : ℝ) ∈ Set.Ioo (-δ_x) δ_x by rwa [add_zero]))]
        with s hs
      refine ⟨((contDiffAt_const.add contDiffAt_id).mul
        ((show ContDiffAt ℝ sm (t j) (x + s) from (ht_an j).2.contDiffAt (isOpen_Ioo.mem_nhds hs)).comp s
          (contDiffAt_const.add contDiffAt_id))).sub contDiffAt_const, hs⟩
    obtain ⟨a₀, ha₀_pos, ha₀⟩ := Metric.eventually_nhds_iff.mp hbox_ev
    set b : ℝ := ρ / 4
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hf_cd0 : ContDiffAt ℝ sm f 0 := (ha₀ (by simpa [Real.dist_eq] using ha₀_pos)).1
    obtain ⟨a₁, ha₁_pos, ha₁⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_abs.continuousAt.comp hf_cd0.continuousAt).tendsto.eventually
        (isOpen_Iio.mem_nhds (show |f 0| < b by rw [hf0, abs_zero]; exact hb_pos)))
    set a : ℝ := min (min (a₀ / 2) (a₁ / 2)) (ρ / 4)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hbox_sub : ∀ w' : ℂ,
        (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).re ∈ Set.Icc (-a) a →
        (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).im ∈ Set.Icc (-b) b →
        w' ∈ Metric.ball (z + e * ⟨x, x * t j x⟩) ρ := fun w' h1 h2 => by
      set y := e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))
      rw [Metric.mem_ball, dist_eq_norm, show ‖w' - (z + e * ⟨x, x * t j x⟩)‖ = ‖y‖ by
        dsimp only [y]; rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]]
      have hn := Complex.norm_le_abs_re_add_abs_im y
      have hr1 := abs_le.mpr h1; have hr2 := abs_le.mpr h2
      have : a ≤ ρ / 4 := min_le_right _ _
      dsimp [b] at hr2; linarith
    have hiff_box : ∀ w' : ℂ,
        (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).re ∈ Set.Icc (-a) a →
        (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).im ∈ Set.Icc (-b) b →
        (w' ∈ K_odd ↔ (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).im = f (e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))).re) := by
      intro w' h1 h2
      set y := e⁻¹ * (w' - (z + e * ⟨x, x * t j x⟩))
      have hw'b := hbox_sub w' h1 h2
      have hw'rm := hsub_rm hw'b
      rw [hK_eq_Z w' (Metric.ball_subset_ball (by linarith) hw'rm),
          hρ0 w' (Metric.ball_subset_ball (min_le_left _ _) hw'b)]
      have hre_y : (e⁻¹ * (w' - z)).re = x + y.re := by
        rw [show w' - z = (w' - (z + e * ⟨x, x * t j x⟩)) + e * ⟨x, x * t j x⟩ by ring, mul_add,
            ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]; simp [y, add_comm]
      have him_y : (e⁻¹ * (w' - z)).im = x * t j x + y.im := by
        rw [show w' - z = (w' - (z + e * ⟨x, x * t j x⟩)) + e * ⟨x, x * t j x⟩ by ring, mul_add,
            ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]; simp [y, add_comm]
      rw [hre_y, him_y]; dsimp [f]; constructor <;> intro h <;> linarith
    exact ⟨θ, a, b, f, ha_pos, hb_pos, fun s hs =>
        (ha₀ (by
          have ha_l : a ≤ min (a₀ / 2) (a₁ / 2) := min_le_left _ _
          have ha_0 : a ≤ a₀ / 2 := le_trans ha_l (min_le_left _ _)
          rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hs])).1.contDiffWithinAt,
      hf0, fun s hs => ha₁ (by
        have ha_l : a ≤ min (a₀ / 2) (a₁ / 2) := min_le_left _ _
        have ha_1 : a ≤ a₁ / 2 := le_trans ha_l (min_le_right _ _)
        rw [Real.dist_eq, sub_zero]; linarith [abs_le.mpr hs]),
      fun w' h1 h2 => hiff_box w' ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩, hiff_box⟩
  refine ⟨r_max, hrm_pos, hreg_z, fun r hr => ?_⟩
  have huniq_S : ∀ j ∈ S,
      (∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) (2 * r_j j) ∧ x ^ 2 * (1 + t j x ^ 2) = r ^ 2) ∧
      (∃! x : ℝ, x ∈ Set.Ioo (-(2 * r_j j)) (0 : ℝ) ∧ x ^ 2 * (1 + t j x ^ 2) = r ^ 2) :=
    fun j _ => hrj_uniq j r ⟨hr.1, lt_of_lt_of_le hr.2 (hrm_le_j j)⟩
  choose xp hxp_spec hxp_uniq using fun j : S => (huniq_S j.1 j.2).1
  choose xn hxn_spec hxn_uniq using fun j : S => (huniq_S j.1 j.2).2
  let pt : S × Bool → ℂ := fun q =>
    if q.2 then z + e * ⟨xp q.1, xp q.1 * t q.1.1 (xp q.1)⟩
    else z + e * ⟨xn q.1, xn q.1 * t q.1.1 (xn q.1)⟩
  have hpt_inj : Function.Injective pt := fun ⟨j₁', b₁⟩ ⟨j₂', b₂⟩ heq => by
    dsimp [pt] at heq
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
    · have hxn1 := hxn_spec j₁'
      have hxn2 := hxn_spec j₂'
      have hx_in : xn j₁' ∈ Set.Ioo (-δ_x) δ_x := ⟨by linarith [hxn1.1.1, hrj_lt j₁'.1], by linarith [hxn1.1.2]⟩
      have hc := mul_left_cancel₀ he_ne (add_left_cancel heq)
      have hxr : xn j₁' = xn j₂' := congrArg Complex.re hc
      have hym : xn j₁' * t j₁'.1 (xn j₁') = xn j₁' * t j₂'.1 (xn j₁') := by
        have := congrArg Complex.im hc; rwa [← hxr] at this
      have hj_eq : j₁'.1 = j₂'.1 := (ht_mono (xn j₁') hx_in).injective (mul_left_cancel₀ hxn1.1.2.ne hym)
      exact Prod.ext (Subtype.ext hj_eq) rfl
    · have hc := mul_left_cancel₀ he_ne (add_left_cancel heq)
      have hxr : xn j₁' = xp j₂' := congrArg Complex.re hc
      linarith [(hxn_spec j₁').1.2, (hxp_spec j₂').1.1]
    · have hc := mul_left_cancel₀ he_ne (add_left_cancel heq)
      have hxr : xp j₁' = xn j₂' := congrArg Complex.re hc
      linarith [(hxp_spec j₁').1.1, (hxn_spec j₂').1.2]
    · have hxp1 := hxp_spec j₁'
      have hx_in : xp j₁' ∈ Set.Ioo (-δ_x) δ_x := ⟨by linarith [hxp1.1.1], by linarith [hxp1.1.2, hrj_lt j₁'.1]⟩
      have hc := mul_left_cancel₀ he_ne (add_left_cancel heq)
      have hxr : xp j₁' = xp j₂' := congrArg Complex.re hc
      have hym : xp j₁' * t j₁'.1 (xp j₁') = xp j₁' * t j₂'.1 (xp j₁') := by
        have := congrArg Complex.im hc; rwa [← hxr] at this
      have hj_eq : j₁'.1 = j₂'.1 := (ht_mono (xp j₁') hx_in).injective (mul_left_cancel₀ hxp1.1.1.ne' hym)
      exact Prod.ext (Subtype.ext hj_eq) rfl
  let F : Finset ℂ := Finset.univ.image pt
  have hF_iff : ∀ w : ℂ, w ∈ F ↔ w ∈ K_odd ∩ Metric.sphere z r := fun w => by
    constructor
    · intro hwF; obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hwF
      cases b <;> simp only [pt, Bool.false_eq_true, ↓reduceIte]
      · have hs := hxn_spec j
        have hx_in : xn j ∈ Set.Ioo (-δ_x) δ_x := ⟨by linarith [hs.1.1, hrj_lt j.1], by linarith [hs.1.2]⟩
        have hnorm_sq : ‖z + e * ⟨xn j, xn j * t j.1 (xn j)⟩ - z‖ ^ 2 = r ^ 2 := by
          rw [add_sub_cancel_left, norm_mul, he_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have := hs.2; simp only [sq] at this ⊢; linarith
        have hdist : dist (z + e * ⟨xn j, xn j * t j.1 (xn j)⟩) z = r := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (z + e * ⟨xn j, xn j * t j.1 (xn j)⟩ - z), hr.1]
        have hwb : z + e * ⟨xn j, xn j * t j.1 (xn j)⟩ ∈ Metric.ball z r_w := by
          rw [Metric.mem_ball, hdist]; linarith [hr.2]
        exact ⟨(hK_eq_Z _ hwb).mpr ((hacc_iff _ (hgraph j.1 j.2 (xn j) hx_in).1).mpr
          (Or.inr ⟨j.1, j.2, xn j, hx_in, rfl⟩)), Metric.mem_sphere.mpr hdist⟩
      · have hs := hxp_spec j
        have hx_in : xp j ∈ Set.Ioo (-δ_x) δ_x := ⟨by linarith [hs.1.1], by linarith [hs.1.2, hrj_lt j.1]⟩
        have hnorm_sq : ‖z + e * ⟨xp j, xp j * t j.1 (xp j)⟩ - z‖ ^ 2 = r ^ 2 := by
          rw [add_sub_cancel_left, norm_mul, he_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have := hs.2; simp only [sq] at this ⊢; linarith
        have hdist : dist (z + e * ⟨xp j, xp j * t j.1 (xp j)⟩) z = r := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (z + e * ⟨xp j, xp j * t j.1 (xp j)⟩ - z), hr.1]
        have hwb : z + e * ⟨xp j, xp j * t j.1 (xp j)⟩ ∈ Metric.ball z r_w := by
          rw [Metric.mem_ball, hdist]; linarith [hr.2]
        exact ⟨(hK_eq_Z _ hwb).mpr ((hacc_iff _ (hgraph j.1 j.2 (xp j) hx_in).1).mpr
          (Or.inr ⟨j.1, j.2, xp j, hx_in, rfl⟩)), Metric.mem_sphere.mpr hdist⟩
    · rintro ⟨hwK, hws⟩
      have hw_rm : w ∈ Metric.ball z r_max := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere.mp hws]; exact hr.2
      rcases (hacc_iff w (hball_box w hw_rm)).mp (hK_sub_Z' hwK) with rfl | ⟨j, hjS, x, hx, rfl⟩
      · rw [Metric.mem_sphere, dist_self] at hws; linarith [hr.1]
      have hgx : x ^ 2 * (1 + t j x ^ 2) = r ^ 2 := by
        have h1 : ‖z + e * ⟨x, x * t j x⟩ - z‖ ^ 2 = r ^ 2 := by
          rw [Metric.mem_sphere, dist_eq_norm] at hws; rw [hws]
        rw [add_sub_cancel_left, norm_mul, he_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
        simp only [sq] at h1 ⊢; linarith
      have hx_bd : |x| ≤ r := by
        have : x ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (t j x), sq_nonneg x]
        rw [← sq_abs] at this; nlinarith [abs_nonneg x, hr.1]
      have hx_lt2 : |x| < 2 * r_j j := by linarith [hr.2, hrm_le_j j]
      have hxn : x ≠ 0 := fun h => by subst h; simp at hgx; nlinarith [hr.1]
      refine Finset.mem_image.mpr ?_
      rcases lt_or_gt_of_ne hxn with hlt | hgt
      · have heq := hxn_uniq ⟨j, hjS⟩ x ⟨⟨by linarith [(abs_lt.mp hx_lt2).1], hlt⟩, hgx⟩
        exact ⟨(⟨j, hjS⟩, false), Finset.mem_univ _, by simp [pt, heq]⟩
      · have heq := hxp_uniq ⟨j, hjS⟩ x ⟨⟨hgt, (abs_lt.mp hx_lt2).2⟩, hgx⟩
        exact ⟨(⟨j, hjS⟩, true), Finset.mem_univ _, by simp [pt, heq]⟩
  refine ⟨⟨F, hF_iff, ?_⟩, ?_⟩
  · rw [ite_eq_right hzp, Finset.card_image_of_injective _ hpt_inj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    exact ⟨Fintype.card S, by ring⟩
  · intro w hws γ x_s a_l a_r hx_s hγ_c hγ_inj hγ_eq hγ_K
    have hws_d : dist w z = r := Metric.mem_sphere.mp hws.2
    have hw_rm : w ∈ Metric.ball z r_max := by
      rw [Metric.mem_ball, hws_d]; exact hr.2
    rcases (hacc_iff w (hball_box w hw_rm)).mp (hK_sub_Z' hws.1) with rfl | ⟨j, hjS, x₀, hx₀, hw_eq⟩
    · rw [dist_self] at hws_d; linarith [hr.1]
    have hx₀_ne : x₀ ≠ 0 := fun h => by
      subst h; simp only [zero_mul] at hw_eq; rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, mul_zero, add_zero] at hw_eq
      rw [hw_eq, dist_self] at hws_d; linarith [hr.1]
    obtain ⟨_, hloc⟩ := hgraph j hjS x₀ hx₀
    obtain ⟨ρ_0, hρ0_pos, hρ0⟩ := hloc hx₀_ne
    set ρ := min (min ρ_0 (r_max - dist w z)) (min (r_w - dist w z) (r_j j))
    have hρ_pos : 0 < ρ :=
      lt_min (lt_min hρ0_pos (by linarith [hr.2])) (lt_min (by linarith [hr.2]) (hrj_pos j))
    let φ : ℝ → ℝ := fun x => (e⁻¹ * (γ x - z)).re
    have hφ_c : ContinuousOn φ (Set.Ioo a_l a_r) :=
      (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))).comp_continuousOn hγ_c
    have hφ_xs : φ x_s = x₀ := by
      dsimp [φ]; rw [hγ_eq, hw_eq, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    have hγ_nb : ∀ᶠ x in 𝓝 x_s, γ x ∈ Metric.ball w ρ ∧ x ∈ Set.Ioo a_l a_r :=
      (hγ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s) |>.tendsto.eventually
        (Metric.isOpen_ball.mem_nhds (by rw [hγ_eq]; exact Metric.mem_ball_self hρ_pos))).and (isOpen_Ioo.mem_nhds hx_s)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hγ_nb
    have hside_ev : ∀ᶠ x in 𝓝 x_s, (0 < x₀ → 0 < φ x) ∧ (x₀ < 0 → φ x < 0) := by
      by_cases h : 0 < x₀
      · exact ((hφ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s)).tendsto.eventually
          (isOpen_Ioi.mem_nhds (by rwa [hφ_xs]))).mono fun x hx => ⟨fun _ => hx, fun h' => absurd h (not_lt_of_gt h')⟩
      · exact ((hφ_c.continuousAt (isOpen_Ioo.mem_nhds hx_s)).tendsto.eventually
          (isOpen_Iio.mem_nhds (by rw [hφ_xs]; exact lt_of_le_of_ne (not_lt.mp h) hx₀_ne))).mono
          fun x hx => ⟨fun h' => absurd h' h, fun _ => hx⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hside_ev
    set δ := min (min (δ₀ / 2) (δ₁ / 2)) (min ((x_s - a_l) / 2) ((a_r - x_s) / 2))
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos))
      (lt_min (by linarith [hx_s.1]) (by linarith [hx_s.2]))
    have hδ_lel : δ ≤ (x_s - a_l) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_lea : δ ≤ (a_r - x_s) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub_oo : Set.Icc (x_s - δ) (x_s + δ) ⊆ Set.Ioo a_l a_r := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hδ_le0 : δ ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le1 : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hρ_l : ρ ≤ min ρ_0 (r_max - dist w z) := min_le_left _ _
    have hρ_0 : ρ ≤ ρ_0 := le_trans hρ_l (min_le_left _ _)
    have hρ_j : ρ ≤ r_j j := le_trans (min_le_right _ _) (min_le_right _ _)
    have hγ_eq_φ : ∀ x ∈ Set.Icc (x_s - δ) (x_s + δ),
        γ x = z + e * ⟨φ x, φ x * t j (φ x)⟩ ∧ dist (γ x) z ^ 2 = (φ x) ^ 2 * (1 + t j (φ x) ^ 2) := by
      intro x hx
      have hb := (hδ₀ (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_le0, hδ₀_pos])).1
      have hρ0_b : γ x ∈ Metric.ball w ρ_0 := Metric.ball_subset_ball hρ_0 hb
      have him := (hρ0 (γ x) (by rwa [← hw_eq])).mp (hK_sub_Z' (hγ_K x (hsub_oo hx)))
      have heq : γ x = z + e * ⟨φ x, φ x * t j (φ x)⟩ := by
        have hy : e⁻¹ * (γ x - z) = ⟨φ x, φ x * t j (φ x)⟩ := Complex.ext rfl him
        rw [← hy, ← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]; ring
      refine ⟨heq, ?_⟩
      rw [dist_eq_norm, heq, add_sub_cancel_left, norm_mul, he_norm, one_mul,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sq]; ring
    have hφ_inj : Set.InjOn φ (Set.Icc (x_s - δ) (x_s + δ)) := fun x hx y hy hxy =>
      hγ_inj (hsub_oo hx) (hsub_oo hy) (by rw [(hγ_eq_φ x hx).1, (hγ_eq_φ y hy).1, hxy])
    have hφ_mo := mv1_strictMono_or_anti_of_injOn (by linarith) (hφ_c.mono hsub_oo) hφ_inj
    -- Actually check `g_j(u) = u^2 * (1 + t j u^2)` is strictly monotone/antitone near `x₀` via `exists_unique_radius_crossing'`!
    have hx₀_bd : |x₀| < 2 * r_j j := by
      have h1 : x₀ ^ 2 * (1 + t j x₀ ^ 2) = r ^ 2 := by
        have := (hγ_eq_φ x_s ⟨by linarith, by linarith⟩).2
        rw [hγ_eq, hws.2, hφ_xs] at this; exact this.symm
      have : x₀ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (t j x₀), sq_nonneg x₀]
      rw [← sq_abs] at this
      have : |x₀| ≤ r := by nlinarith [abs_nonneg x₀, hr.1]
      linarith [hr.2, hrm_le_j j]
    -- Even simpler: compare `g_j(φ x)` vs `r^2` using `hrj_uniq j`!
    let gj : ℝ → ℝ := fun u => u ^ 2 * (1 + t j u ^ 2)
    have hgj_0 : gj x₀ = r ^ 2 := by
      have := (hγ_eq_φ x_s ⟨by linarith, by linarith⟩).2
      rw [hγ_eq, hws_d, hφ_xs] at this; exact this.symm
    have hgj_cmp : ∀ u ∈ Set.Ioo (-(2 * r_j j)) (2 * r_j j),
        (0 < x₀ → 0 < u → (gj u < r ^ 2 ↔ u < x₀) ∧ (r ^ 2 < gj u ↔ x₀ < u)) ∧
        (x₀ < 0 → u < 0 → (gj u < r ^ 2 ↔ x₀ < u) ∧ (r ^ 2 < gj u ↔ u < x₀)) :=
      fun _ hu => mv1_gj_cmp hδx hr.1 (lt_of_lt_of_le hr.2 (hrm_le_j j)) (hrj_lt j)
        (ht_an j).2.continuousOn (hrj_uniq j) hx₀ hx₀_bd hgj_0 hu
    refine ⟨δ, hδ_pos, hsub_oo ⟨by linarith, by linarith⟩, hsub_oo ⟨by linarith, by linarith⟩, ?_⟩
    have hdist_cmp : ∀ x ∈ Set.Icc (x_s - δ) (x_s + δ),
        (dist (γ x) z < r ↔ gj (φ x) < r ^ 2) ∧ (r < dist (γ x) z ↔ r ^ 2 < gj (φ x)) := fun x hx => by
      have hd2 := (hγ_eq_φ x hx).2
      have hnn := dist_nonneg (x := γ x) (y := z)
      exact ⟨⟨fun h => by dsimp [gj]; rw [← hd2]; exact pow_lt_pow_left₀ h hnn (by norm_num : 2 ≠ 0),
              fun h => lt_of_pow_lt_pow_left₀ 2 hr.1.le (by rw [hd2]; exact h)⟩,
             ⟨fun h => by dsimp [gj]; rw [← hd2]; exact pow_lt_pow_left₀ h hr.1.le (by norm_num : 2 ≠ 0),
              fun h => lt_of_pow_lt_pow_left₀ 2 hnn (by rw [hd2]; exact h)⟩⟩
    have hφ_bd : ∀ x ∈ Set.Icc (x_s - δ) (x_s + δ), φ x ∈ Set.Ioo (-(2 * r_j j)) (2 * r_j j) := fun x hx => by
      have hb := (hδ₀ (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_le0, hδ₀_pos])).1
      have hdw : dist (γ x) w < r_j j := lt_of_lt_of_le hb hρ_j
      have hdz : dist (γ x) z < 2 * r_j j := by
        have := dist_triangle (γ x) w z; rw [hws_d] at this; linarith [hr.2, hrm_le_j j]
      have h1 : |φ x| ≤ ‖e⁻¹ * (γ x - z)‖ := Complex.abs_re_le_norm _
      rw [norm_mul, norm_inv, he_norm, inv_one, one_mul, ← dist_eq_norm] at h1
      exact abs_lt.mp (lt_of_le_of_lt h1 hdz)
    have hφ_side : ∀ x ∈ Set.Icc (x_s - δ) (x_s + δ), (0 < x₀ → 0 < φ x) ∧ (x₀ < 0 → φ x < 0) := fun x hx =>
      hδ₁ (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hδ_le1, hδ₁_pos])
    have hxs_m : x_s ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hx₀_ne with hx0n | hx0p
    · rcases hφ_mo with hm | ha
      · left; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨by linarith [hx.1], hx.2.le⟩
          have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact hm hxs_m hmem hx.1
          exact (hdist_cmp x hmem).1.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).2 hx0n ((hφ_side x hmem).2 hx0n) |>.1 |>.mpr hlt_φ)
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨hx.1.le, by linarith [hx.2]⟩
          have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact hm hmem hxs_m hx.2
          exact (hdist_cmp x hmem).2.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).2 hx0n ((hφ_side x hmem).2 hx0n) |>.2 |>.mpr hgt_φ)
      · right; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨by linarith [hx.1], hx.2.le⟩
          have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact ha hxs_m hmem hx.1
          exact (hdist_cmp x hmem).2.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).2 hx0n ((hφ_side x hmem).2 hx0n) |>.2 |>.mpr hgt_φ)
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨hx.1.le, by linarith [hx.2]⟩
          have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact ha hmem hxs_m hx.2
          exact (hdist_cmp x hmem).1.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).2 hx0n ((hφ_side x hmem).2 hx0n) |>.1 |>.mpr hlt_φ)
    · rcases hφ_mo with hm | ha
      · right; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨by linarith [hx.1], hx.2.le⟩
          have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact hm hxs_m hmem hx.1
          exact (hdist_cmp x hmem).2.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).1 hx0p ((hφ_side x hmem).1 hx0p) |>.2 |>.mpr hlt_φ)
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨hx.1.le, by linarith [hx.2]⟩
          have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact hm hmem hxs_m hx.2
          exact (hdist_cmp x hmem).1.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).1 hx0p ((hφ_side x hmem).1 hx0p) |>.1 |>.mpr hgt_φ)
      · left; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨by linarith [hx.1], hx.2.le⟩
          have hgt_φ : φ x < x₀ := by rw [← hφ_xs]; exact ha hxs_m hmem hx.1
          exact (hdist_cmp x hmem).1.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).1 hx0p ((hφ_side x hmem).1 hx0p) |>.1 |>.mpr hgt_φ)
        · have hmem : x ∈ Set.Icc (x_s - δ) (x_s + δ) := ⟨hx.1.le, by linarith [hx.2]⟩
          have hlt_φ : x₀ < φ x := by rw [← hφ_xs]; exact ha hmem hxs_m hx.2
          exact (hdist_cmp x hmem).2.mpr ((hgj_cmp (φ x) (hφ_bd x hmem)).1 hx0p ((hφ_side x hmem).1 hx0p) |>.2 |>.mpr hlt_φ)

private lemma mv1_int_eq_round_of_dist {y : ℝ} {k : ℤ} (h : dist (k : ℝ) y < 1 / 4) :
    k = round y := by
  have h1 : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
  rw [Real.dist_eq] at h
  have h2 : |(k : ℝ) - (round y : ℝ)| < 1 := by
    have := abs_sub_le (k : ℝ) y (round y : ℝ); linarith
  rw [abs_lt] at h2
  have i1 : round y - 1 < k := by exact_mod_cast (by linarith : (round y : ℝ) - 1 < k)
  have i2 : k < round y + 1 := by exact_mod_cast (by linarith : (k : ℝ) < round y + 1)
  omega

lemma mv1_exists_odd_compact_branch_set {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hne : ¬(∀ z : ℂ, u z = 0))
    {z₀ : ℂ} (hz₀ : z₀ ∈ accumZeros u) :
    ∃ (p₁ p₂ : ℂ), p₁ ∉ accumZeros u ∧ p₂ ∉ accumZeros u ∧ u p₁ ≠ 0 ∧ u p₂ ≠ 0 ∧
      (p₂ ∈ connectedComponentIn (accumZeros u)ᶜ p₁ →
        ∃ (p : ℂ) (K_odd : Set ℂ), p ∈ K_odd ∧ IsClosed K_odd ∧ IsCompact K_odd ∧
      (∀ z ∈ K_odd, ∃ r_max : ℝ, 0 < r_max ∧
          (∀ w ∈ Metric.ball z r_max, w ∈ K_odd → w ≠ z → IsRegGraph K_odd w) ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) r_max,
            (∃ (F : Finset ℂ), (∀ w, w ∈ F ↔ w ∈ K_odd ∩ Metric.sphere z r) ∧
              (if z = p then Odd F.card else Even F.card)) ∧
            (∀ w ∈ K_odd ∩ Metric.sphere z r,
              ∀ (γ : ℝ → ℂ) (x_s a_l a_r : ℝ), x_s ∈ Set.Ioo a_l a_r →
                ContinuousOn γ (Set.Ioo a_l a_r) → Set.InjOn γ (Set.Ioo a_l a_r) →
                γ x_s = w → (∀ x ∈ Set.Ioo a_l a_r, γ x ∈ K_odd) →
                ∃ δ : ℝ, 0 < δ ∧ x_s - δ ∈ Set.Ioo a_l a_r ∧ x_s + δ ∈ Set.Ioo a_l a_r ∧
                  (((∀ x ∈ Set.Ioo x_s (x_s + δ), dist (γ x) z < r) ∧
                    (∀ x ∈ Set.Ioo (x_s - δ) x_s, r < dist (γ x) z)) ∨
                   ((∀ x ∈ Set.Ioo x_s (x_s + δ), r < dist (γ x) z) ∧
                    (∀ x ∈ Set.Ioo (x_s - δ) x_s, dist (γ x) z < r))))))) := by
  set Z' := accumZeros u
  have hZ'_cl : IsClosed Z' := isClosed_accumZeros hgl.1.continuous
  obtain ⟨θ₀, m₀, δ_x₀, δ_y₀, t₀, S₀, _, hδx₀, hδy₀, hS₀_ne, ht₀_an, _, ht₀_bd, hzero₀, hacc₀, hgraph₀⟩ :=
    local_accumZeros_chart hc_pos hgl hne hz₀
  set e₀ : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [show Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨j₁, hj₁⟩ := hS₀_ne
  set x₁ : ℝ := δ_x₀ / 2
  have hx₁ : x₁ ∈ Set.Ioo (-δ_x₀) δ_x₀ := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₁_ne : x₁ ≠ 0 := by dsimp [x₁]; linarith
  set p : ℂ := z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩
  obtain ⟨hp_box, hp_loc⟩ := hgraph₀ j₁ hj₁ x₁ hx₁
  obtain ⟨r_p0, hrp0_pos, hrp0⟩ := hp_loc hx₁_ne
  have hy₁_lt : |x₁ * t₀ j₁ x₁| < δ_y₀ := ht₀_bd j₁ x₁ hx₁
  set ε₀ : ℝ := min (r_p0 / 2) ((δ_y₀ - |x₁ * t₀ j₁ x₁|) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hrp0_pos) (by linarith)
  set p₁ : ℂ := p + e₀ * ⟨0, ε₀⟩
  set p₂ : ℂ := p + e₀ * ⟨0, -ε₀⟩
  have hseg_eq_set : closedSeg p₁ p₂ = {w : ℂ | ∃ s ∈ Set.Icc (-ε₀) ε₀, w = p + e₀ * ⟨0, s⟩} := by
    ext w; simp only [closedSeg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ε₀ - 2 * ε₀ * t, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, ?_⟩
      dsimp [p₁, p₂]
      have : (p + e₀ * ⟨0, -ε₀⟩) - (p + e₀ * ⟨0, ε₀⟩) = e₀ * ⟨0, -2 * ε₀⟩ := by
        rw [show p + e₀ * ⟨0, -ε₀⟩ - (p + e₀ * ⟨0, ε₀⟩) = e₀ * (⟨0, -ε₀⟩ - ⟨0, ε₀⟩) by ring]
        congr 1; apply Complex.ext <;> simp; ring
      rw [this, show p + e₀ * ⟨0, ε₀⟩ + (t : ℂ) * (e₀ * ⟨0, -2 * ε₀⟩) =
        p + e₀ * (⟨0, ε₀⟩ + (t : ℂ) * ⟨0, -2 * ε₀⟩) by ring]
      congr 2; apply Complex.ext
      · simp
      · simp; ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(ε₀ - s) / (2 * ε₀), ⟨by rw [div_nonneg_iff]; left; exact ⟨by linarith [hs.2], by positivity⟩,
        by rw [div_le_one (by positivity)]; linarith [hs.1]⟩, ?_⟩
      dsimp [p₁, p₂]
      rw [show p + e₀ * ⟨0, -ε₀⟩ - (p + e₀ * ⟨0, ε₀⟩) = e₀ * (⟨0, -ε₀⟩ - ⟨0, ε₀⟩) by ring,
          show p + e₀ * ⟨0, ε₀⟩ + (((ε₀ - s) / (2 * ε₀) : ℝ) : ℂ) * (e₀ * (⟨0, -ε₀⟩ - ⟨0, ε₀⟩)) =
            p + e₀ * (⟨0, ε₀⟩ + (((ε₀ - s) / (2 * ε₀) : ℝ) : ℂ) * (⟨0, -ε₀⟩ - ⟨0, ε₀⟩)) by ring]
      congr 2; apply Complex.ext
      · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
        change 0 = 0 + ((ε₀ - s) / (2 * ε₀) * (0 - 0) - 0 * (-ε₀ - ε₀)); ring
      · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
        change s = ε₀ + ((ε₀ - s) / (2 * ε₀) * (-ε₀ - ε₀) + 0 * (0 - 0))
        field_simp [hε₀_pos.ne']; ring
  have hseg_pt_box : ∀ s ∈ Set.Icc (-ε₀) ε₀,
      p + e₀ * ⟨0, s⟩ ∈ Metric.ball p r_p0 ∧
      (let y := e₀⁻¹ * (p + e₀ * ⟨0, s⟩ - z₀); y.re ∈ Set.Ioo (-δ_x₀) δ_x₀ ∧ y.im ∈ Set.Ioo (-δ_y₀) δ_y₀) := by
    intro s hs
    have hsa : |s| ≤ ε₀ := abs_le.mpr hs
    constructor
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, he₀_norm, one_mul]
      have : ‖(⟨0, s⟩ : ℂ)‖ = |s| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.sqrt_sq_eq_abs]
      rw [this]; linarith [min_le_left (r_p0 / 2) ((δ_y₀ - |x₁ * t₀ j₁ x₁|) / 2)]
    · have hy : e₀⁻¹ * (p + e₀ * ⟨0, s⟩ - z₀) = ⟨x₁, x₁ * t₀ j₁ x₁ + s⟩ := by
        dsimp [p]
        rw [show z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩ + e₀ * ⟨0, s⟩ - z₀ =
              e₀ * (⟨x₁, x₁ * t₀ j₁ x₁⟩ + ⟨0, s⟩) by ring,
            ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
        apply Complex.ext <;> simp
      change (e₀⁻¹ * _).re ∈ _ ∧ (e₀⁻¹ * _).im ∈ _; rw [hy]
      refine ⟨hx₁, abs_lt.mp ?_⟩
      have := abs_add_le (x₁ * t₀ j₁ x₁) s
      have hε_le : ε₀ ≤ (δ_y₀ - |x₁ * t₀ j₁ x₁|) / 2 := min_le_right _ _
      linarith
  have hseg_iff_Z' : ∀ s ∈ Set.Icc (-ε₀) ε₀, (p + e₀ * ⟨0, s⟩) ∈ Z' ↔ s = 0 := fun s hs => by
    rw [hrp0 _ (hseg_pt_box s hs).1]
    have hy : e₀⁻¹ * (p + e₀ * ⟨0, s⟩ - z₀) = ⟨x₁, x₁ * t₀ j₁ x₁ + s⟩ := by
      dsimp [p]
      rw [show z₀ + e₀ * ⟨x₁, x₁ * t₀ j₁ x₁⟩ + e₀ * ⟨0, s⟩ - z₀ =
            e₀ * (⟨x₁, x₁ * t₀ j₁ x₁⟩ + ⟨0, s⟩) by ring,
          ← mul_assoc, inv_mul_cancel₀ he₀_ne, one_mul]
      apply Complex.ext <;> simp
    rw [hy]; simp
  have hp₁_not : p₁ ∉ Z' := fun h => by have := (hseg_iff_Z' ε₀ ⟨by linarith, le_rfl⟩).mp h; linarith
  have hp₂_not : p₂ ∉ Z' := fun h => by have := (hseg_iff_Z' (-ε₀) ⟨le_rfl, by linarith⟩).mp h; linarith
  have hp₁_nz : u p₁ ≠ 0 := fun hu0 => hp₁_not
    ((hacc₀ p₁ (hseg_pt_box ε₀ ⟨by linarith, le_rfl⟩).2).mpr
      ((hzero₀ p₁ (hseg_pt_box ε₀ ⟨by linarith, le_rfl⟩).2).mp hu0))
  have hp₂_nz : u p₂ ≠ 0 := fun hu0 => hp₂_not
    ((hacc₀ p₂ (hseg_pt_box (-ε₀) ⟨le_rfl, by linarith⟩).2).mpr
      ((hzero₀ p₂ (hseg_pt_box (-ε₀) ⟨le_rfl, by linarith⟩).2).mp hu0))
  refine ⟨p₁, p₂, hp₁_not, hp₂_not, hp₁_nz, hp₂_nz, fun hconn => ?_⟩
  -- Build a closed polygonal loop `v : Fin (n + 2) → ℂ` going `p₂ → ... → p₁ → p₂`!
  have hp1_in_p2 : p₁ ∈ connectedComponentIn Z'ᶜ p₂ := by
    rw [← connectedComponentIn_eq hconn]; exact mem_connectedComponentIn hp₁_not
  obtain ⟨n, f, hf0, hfn, hsegs⟩ := exists_poly_chain_of_mem_comp hZ'_cl.isOpen_compl hp₂_not hp1_in_p2
  let M : ℕ := n + 1
  have hM : 0 < M := Nat.succ_pos n
  let v : Fin M → ℂ := f
  let Γ : Set ℂ := polyImg hM v
  have hp_in_Z' : p ∈ Z' := by
    have := (hseg_iff_Z' 0 ⟨by linarith, hε₀_pos.le⟩).mpr rfl
    simpa [show (⟨0, 0⟩ : ℂ) = 0 from rfl] using this
  have hΓ_inter : Γ ∩ Z' = {p} := by
    ext w; constructor
    · rintro ⟨hwΓ, hwZ⟩
      obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwΓ
      by_cases hi : i.val < n
      · have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : v i = f ⟨i.val, by omega⟩ := by rfl
        have h2 : v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ = f ⟨i.val + 1, by omega⟩ := by
          change f ⟨(i.val + 1) % M, _⟩ = _; congr 1; exact Fin.ext hmod
        rw [h1, h2] at hwi
        exact absurd hwZ (hsegs ⟨i.val, hi⟩ hwi)
      · have hi_lt := i.isLt; have hi_eq : i.val = n := by omega
        have hmod : (i.val + 1) % M = 0 := by simp [hi_eq, M]
        have h1 : v i = p₁ := by
          change f i = p₁
          have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi_eq
          rw [this]; exact hfn
        have h2 : v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ = p₂ := by
          change f ⟨(i.val + 1) % M, _⟩ = p₂
          have : (⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ : Fin (n + 1)) = 0 := Fin.ext hmod
          rw [this]; exact hf0
        rw [h1, h2, hseg_eq_set] at hwi
        obtain ⟨s, hs, rfl⟩ := hwi
        have hs0 : s = 0 := (hseg_iff_Z' s hs).mp hwZ
        simp [hs0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    · intro hwp; rw [Set.mem_singleton_iff.mp hwp]
      refine ⟨Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩, hp_in_Z'⟩
      have hmod : (n + 1) % M = 0 := by simp [M]
      have h1 : v ⟨n, Nat.lt_succ_self n⟩ = p₁ := hfn
      have h2 : v ⟨(n + 1) % M, Nat.mod_lt _ hM⟩ = p₂ := by
        change f ⟨(n + 1) % M, _⟩ = p₂
        have : (⟨(n + 1) % M, Nat.mod_lt _ hM⟩ : Fin (n + 1)) = 0 := Fin.ext hmod
        rw [this]; exact hf0
      rw [h1, h2, hseg_eq_set]
      exact ⟨0, ⟨by linarith, hε₀_pos.le⟩, by simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl]⟩
  -- Define the odd-winding subset `K_odd` and prove it is compact.
  let isOddZ : ℂ → Prop := fun z => z ∈ Z' ∧ z ≠ p ∧ ∃ k : ℤ, Odd k ∧ polyWinding hM v z = (k : ℝ)
  let K_odd : Set ℂ := {z | isOddZ z} ∪ {p}
  have hK_sub_Z' : K_odd ⊆ Z' := fun z hz => by
    rcases hz with h | rfl
    · exact h.1
    · exact hp_in_Z'
  have hK_cl : IsClosed K_odd := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro w hw
    by_cases hwZ : w ∈ Z'
    · have hwp : w ≠ p := fun h => hw (Or.inr h)
      have hwΓ : w ∉ Γ := fun h => hwp (by
        have : w ∈ Γ ∩ Z' := ⟨h, hwZ⟩; rw [hΓ_inter] at this; exact this)
      obtain ⟨k, hk⟩ := exists_int_polyWinding hM v hwΓ
      have hev : Even k := by
        by_contra hno
        exact hw (Or.inl ⟨hwZ, hwp, k, Int.not_even_iff_odd.mp hno, hk⟩)
      have hopen : IsOpen (Γᶜ ∩ ({p}ᶜ : Set ℂ)) :=
        (isCompact_polyImg hM v).isClosed.isOpen_compl.inter isClosed_singleton.isOpen_compl
      have hcw : ContinuousAt (polyWinding hM v) w := continuousAt_polyWinding hM v hwΓ
      have hnb := Filter.inter_mem (hopen.mem_nhds (show w ∈ Γᶜ ∩ ({p}ᶜ : Set ℂ) from ⟨hwΓ, hwp⟩))
        (hcw.tendsto.eventually (Metric.ball_mem_nhds (polyWinding hM v w) (by norm_num : (0 : ℝ) < 1 / 2)))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnb
      refine ⟨r, hr, fun y hy hyK => ?_⟩
      rcases hyK with ⟨_, hyp, k', hk'_odd, hk'⟩ | rfl
      · have hdist : dist (polyWinding hM v y) (polyWinding hM v w) < 1 / 2 := (hball hy).2
        rw [Real.dist_eq, hk, hk'] at hdist
        have heq_k : k' = k := by
          rw [abs_lt] at hdist
          have h1 : (k : ℝ) - 1 < (k' : ℝ) := by linarith
          have h2 : (k' : ℝ) < (k : ℝ) + 1 := by linarith
          have i1 : k - 1 < k' := by exact_mod_cast h1
          have i2 : k' < k + 1 := by exact_mod_cast h2
          omega
        subst heq_k; exact (Int.not_even_iff_odd.mpr hk'_odd) hev
      · exact (hball hy).1.2 rfl
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hZ'_cl.isOpen_compl w hwZ
      exact ⟨r, hr, fun y hy hyK => hball hy (hK_sub_Z' hyK)⟩
  obtain ⟨R_γ, hRγ_pos, hRγ⟩ := polyWinding_eq_zero_large hM v
  have hK_cpt : IsCompact K_odd :=
    (isCompact_closedBall (0 : ℂ) (max R_γ (‖p‖ + 1))).of_isClosed_subset hK_cl fun z hz => by
      rcases hz with ⟨_, _, k, hk_odd, hk⟩ | rfl
      · rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        have h0 := hRγ z (le_trans (le_max_left _ _) hgt.le)
        rw [hk] at h0
        have hk0 : k = 0 := by exact_mod_cast h0
        subst hk0; simp at hk_odd
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith [le_max_right R_γ (‖p‖ + 1)]
  -- Jump of `polyWinding` along `γ₁(x) = z₀ + e₀ * ⟨x, x * t₀ j₁ x⟩` at `x₁`!
  let γ₁ : ℝ → ℂ := fun x => z₀ + e₀ * ⟨x, x * t₀ j₁ x⟩
  have hγ₁_d : HasDerivAt γ₁ (e₀ * ⟨1, t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁⟩) x₁ := by
    have htd : HasDerivAt (t₀ j₁) (deriv (t₀ j₁) x₁) x₁ :=
      (((ht₀_an j₁).2.contDiffAt (isOpen_Ioo.mem_nhds hx₁)).differentiableAt smTop_ne_zero).hasDerivAt
    have him : HasDerivAt (fun x : ℝ => x * t₀ j₁ x) (t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁) x₁ :=
      ((hasDerivAt_id x₁).mul htd).congr_deriv (by dsimp only [id]; ring)
    have hpair : HasDerivAt (fun x : ℝ => (⟨x, x * t₀ j₁ x⟩ : ℂ))
        ⟨1, t₀ j₁ x₁ + x₁ * deriv (t₀ j₁) x₁⟩ x₁ := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₁ (hasDerivAt_id x₁)
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₁ him).mul_const Complex.I
      convert h1.add h2 using 1
      · funext x; apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    exact (hpair.const_mul e₀).const_add z₀
  have hp12_ne : p₁ ≠ p₂ := fun h => by
    have := congrArg Complex.im (mul_left_cancel₀ he₀_ne (add_left_cancel h)); simp at this; linarith
  have htrans : 0 < (deriv γ₁ x₁ / (p₂ - p₁)).im := by
    rw [hγ₁_d.deriv]
    have hd : p₂ - p₁ = e₀ * ⟨0, -2 * ε₀⟩ := by
      dsimp [p₁, p₂]; rw [show p + e₀ * ⟨0, -ε₀⟩ - (p + e₀ * ⟨0, ε₀⟩) = e₀ * (⟨0, -ε₀⟩ - ⟨0, ε₀⟩) by ring]
      congr 1; apply Complex.ext <;> simp; ring
    rw [hd, mul_div_mul_left _ _ he₀_ne, Complex.div_im, Complex.normSq_apply]
    have hpos : 0 < 2 * ε₀ := by linarith
    simp only [mul_zero, zero_div, zero_sub, zero_add, neg_mul, one_mul]
    rw [show -(-(2 * ε₀) / -(2 * ε₀ * -(2 * ε₀))) = (2 * ε₀) / (2 * ε₀ * (2 * ε₀)) by ring]
    exact div_pos hpos (mul_self_pos.mpr hpos.ne')
  have hjump := segAng_tendsto_across hp12_ne (by
    dsimp [p₁, p₂]; rw [show p + e₀ * ⟨0, ε₀⟩ + (p + e₀ * ⟨0, -ε₀⟩) = 2 * p + e₀ * (⟨0, ε₀⟩ + ⟨0, -ε₀⟩) by ring]
    have : (⟨0, ε₀⟩ : ℂ) + ⟨0, -ε₀⟩ = 0 := by apply Complex.ext <;> simp
    rw [this, mul_zero, add_zero]; ring) rfl (by rwa [hγ₁_d.deriv]) htrans
  have hrest_cont : ContinuousAt (fun x : ℝ => ∑ i ∈ Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩,
      segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) (γ₁ x)) x₁ := by
    refine ContinuousAt.comp (g := fun w : ℂ => ∑ i ∈ Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩,
      segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) ?_ hγ₁_d.continuousAt
    have haux : ∀ s : Finset (Fin M), (∀ i ∈ s, i ≠ ⟨n, Nat.lt_succ_self n⟩) →
        ContinuousAt (fun w : ℂ => ∑ i ∈ s, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) p)
      | @insert a s ha ih =>
        intro hs
        have hlt : a.val < n := by
          have hne_n : a.val ≠ n := fun h => hs a (Finset.mem_insert_self a s) (Fin.ext h)
          have := a.isLt; omega
        have hmod : (a.val + 1) % M = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ha_cont : ContinuousAt (fun w : ℂ => segAng (v a) (v ⟨(a.val + 1) % M, Nat.mod_lt _ hM⟩) w) p := by
          refine continuousAt_segAng fun hmem => ?_
          have h1 : v a = f ⟨a.val, by omega⟩ := rfl
          have h2 : v ⟨(a.val + 1) % M, Nat.mod_lt _ hM⟩ = f ⟨a.val + 1, by omega⟩ := by
            change f ⟨(a.val + 1) % M, _⟩ = _; congr 1; exact Fin.ext hmod
          rw [h1, h2] at hmem
          exact hsegs ⟨a.val, hlt⟩ hmem hp_in_Z'
        have htail := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
        rw [show (fun w : ℂ => ∑ i ∈ insert a s, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) =
          (fun w : ℂ => segAng (v a) (v ⟨(a.val + 1) % M, Nat.mod_lt _ hM⟩) w) +
          (fun w : ℂ => ∑ i ∈ s, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) from
          funext fun w => Finset.sum_insert ha]
        exact ha_cont.add htail
    exact haux _ fun i hi => (Finset.mem_erase.mp hi).1
  set L_rest : ℝ := ∑ i ∈ Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩,
      segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) p
  have hW_eq_split : ∀ x : ℝ, polyWinding hM v (γ₁ x) =
      (segAng p₁ p₂ (γ₁ x) + ∑ i ∈ Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩,
        segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) (γ₁ x)) / (2 * Real.pi) := fun x => by
    unfold polyWinding; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)]
    have hmod : (n + 1) % M = 0 := by simp [M]
    have h1 : v ⟨n, Nat.lt_succ_self n⟩ = p₁ := hfn
    have h2 : v ⟨(n + 1) % M, Nat.mod_lt _ hM⟩ = p₂ := by
      change f ⟨(n + 1) % M, _⟩ = p₂
      have : (⟨(n + 1) % M, Nat.mod_lt _ hM⟩ : Fin (n + 1)) = 0 := Fin.ext hmod
      rw [this]; exact hf0
    rw [h1, h2]
  have hW_rp : Tendsto (fun x => polyWinding hM v (γ₁ x)) (𝓝[>] x₁) (𝓝 ((Real.pi + L_rest) / (2 * Real.pi))) := by
    rw [funext hW_eq_split]
    exact (hjump.1.add hrest_cont.continuousWithinAt.tendsto).div_const _
  have hW_lm : Tendsto (fun x => polyWinding hM v (γ₁ x)) (𝓝[<] x₁) (𝓝 ((-Real.pi + L_rest) / (2 * Real.pi))) := by
    rw [funext hW_eq_split]
    exact (hjump.2.add hrest_cont.continuousWithinAt.tendsto).div_const _
  -- Extract integers `k_r` and `k_l` with `k_r - k_l = 1`, so exactly ONE side lies in `K_odd`!
  have hγ₁_Z : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀, γ₁ x ∈ Z' := fun x hx =>
    (hacc₀ _ (hgraph₀ j₁ hj₁ x hx).1).mpr (Or.inr ⟨j₁, hj₁, x, hx, rfl⟩)
  have hγ₁_ne_p : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀, x ≠ x₁ → γ₁ x ≠ p := fun x _ hxn heq => by
    have : x = x₁ := by
      simpa using congrArg Complex.re (mul_left_cancel₀ he₀_ne (add_left_cancel heq))
    exact hxn this
  have hγ₁_not_Γ : ∀ x ∈ Set.Ioo (-δ_x₀) δ_x₀, x ≠ x₁ → γ₁ x ∉ Γ := fun x hx hxn hmem => by
    have : γ₁ x ∈ Γ ∩ Z' := ⟨hmem, hγ₁_Z x hx⟩; rw [hΓ_inter] at this
    exact hγ₁_ne_p x hx hxn this
  set k_r : ℤ := round ((Real.pi + L_rest) / (2 * Real.pi))
  set k_l : ℤ := round ((-Real.pi + L_rest) / (2 * Real.pi))
  have hdiff_1 : (Real.pi + L_rest) / (2 * Real.pi) - (-Real.pi + L_rest) / (2 * Real.pi) = 1 := by
    field_simp [Real.pi_ne_zero]; ring
  have hk_r_ev : ∀ᶠ x in 𝓝[>] x₁, polyWinding hM v (γ₁ x) = (k_r : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₁), self_mem_nhdsWithin,
      hW_rp.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hgt hdist
    obtain ⟨k, hk⟩ := exists_int_polyWinding hM v (hγ₁_not_Γ x hx hgt.ne')
    have hdk : dist (k : ℝ) ((Real.pi + L_rest) / (2 * Real.pi)) < 1 / 4 := by
      simpa [hk] using hdist
    rw [hk, mv1_int_eq_round_of_dist hdk]
  have hk_l_ev : ∀ᶠ x in 𝓝[<] x₁, polyWinding hM v (γ₁ x) = (k_l : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₁), self_mem_nhdsWithin,
      hW_lm.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hlt hdist
    obtain ⟨k, hk⟩ := exists_int_polyWinding hM v (hγ₁_not_Γ x hx hlt.ne)
    have hdk : dist (k : ℝ) ((-Real.pi + L_rest) / (2 * Real.pi)) < 1 / 4 := by
      simpa [hk] using hdist
    rw [hk, mv1_int_eq_round_of_dist hdk]
  have hk_r_eq : ((Real.pi + L_rest) / (2 * Real.pi)) = (k_r : ℝ) :=
    tendsto_nhds_unique hW_rp (tendsto_const_nhds.congr' (hk_r_ev.mono fun _ h => h.symm))
  have hk_l_eq : ((-Real.pi + L_rest) / (2 * Real.pi)) = (k_l : ℝ) :=
    tendsto_nhds_unique hW_lm (tendsto_const_nhds.congr' (hk_l_ev.mono fun _ h => h.symm))
  have hkr_kl : k_r = k_l + 1 := by
    have : (k_r : ℝ) - (k_l : ℝ) = 1 := by rw [← hk_r_eq, ← hk_l_eq]; exact hdiff_1
    have : k_r - k_l = 1 := by exact_mod_cast this
    omega
  have hball_prop : ∀ z ∈ K_odd, mv1OddBallAt K_odd p z := fun z hz => by
    by_cases hzp : z = p
    · subst hzp
      exact mv1_odd_ball_at_p hM v ht₀_an hx₁ hrp0_pos hK_sub_Z' hrp0
        (fun _ => Iff.rfl) hγ₁_Z hγ₁_ne_p hγ₁_not_Γ hk_r_ev hk_l_ev hkr_kl
    · exact mv1_odd_ball_ne_p hc_pos hgl hne hM v hΓ_inter hzp hz
  exact ⟨p, K_odd, Or.inr rfl, hK_cl, hK_cpt, hball_prop⟩

end GeoMV1
