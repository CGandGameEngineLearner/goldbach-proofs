import Mathlib
import Conjectures.EdgePublic.GeoPotentialRangeGeometry
import Conjectures.EdgePublic.GeoLogarithmicCriticalCount
import Conjectures.EdgePublic.GeoSupercriticalWindows

open Finset Filter Topology Set Real
open scoped Classical

noncomputable section

namespace GeoAnnular

abbrev X := Fin 3 → ℝ

def dot (x y : X) : ℝ := ∑ i, x i * y i

def sphere (x : X) : Prop := dot x x = 1

def chord (x y : X) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

def good (n : ℕ) (x : Fin n → X) : Prop :=
  (∀ i, sphere (x i)) ∧ Function.Injective x

def kernel (s r : ℝ) : ℝ :=
  if 0 < s then r ^ (-s) else if s = 0 then -Real.log r else -(r ^ (-s))

def cost (s : ℝ) (n : ℕ) (x : Fin n → X) : ℝ :=
  ∑ i, ∑ j, if i = j then (0 : ℝ) else kernel s (chord (x i) (x j))

def opt (s : ℝ) (n : ℕ) (x : Fin n → X) : Prop :=
  good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

def proj (R : ℝ) (z : X) : ℂ :=
  (R : ℂ) * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ))

def lift (R : ℝ) (z : ℂ) : X :=
  fun i => match i with
  | 0 => z.re / R
  | 1 => z.im / R
  | 2 => Real.sqrt (1 - ‖z‖ ^ 2 / R ^ 2)

lemma sphere_iff_sq (x : X) : sphere x ↔ ∑ i, (x i) ^ 2 = 1 := by
  simp only [sphere, dot, sq]

lemma chord_symm (x y : X) : chord x y = chord y x := by
  unfold chord
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma chord_self (x : X) : chord x x = 0 := by
  simp [chord]

lemma chord_nonneg (x y : X) : 0 ≤ chord x y :=
  Real.sqrt_nonneg _

lemma abs_sub_le_chord (x y : X) (k : Fin 3) : |x k - y k| ≤ chord x y := by
  unfold chord
  refine (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
  rw [sq_abs]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ k)

lemma chord_pos_of_ne {x y : X} (h : x ≠ y) : 0 < chord x y := by
  by_contra hle
  push Not at hle
  apply h
  ext k
  have hk := (abs_sub_le_chord x y k).trans hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hk)

lemma chord_eq_zero_iff (x y : X) : chord x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact (chord_pos_of_ne hne).ne' h
  · rintro rfl
    exact chord_self x

lemma chord_triangle (x y z : X) : chord x z ≤ chord x y + chord y z := by
  have h1 : chord x z = dist (WithLp.toLp 2 x) (WithLp.toLp 2 z) := by
    simp [chord, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  have h2 : chord x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    simp [chord, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  have h3 : chord y z = dist (WithLp.toLp 2 y) (WithLp.toLp 2 z) := by
    simp [chord, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  rw [h1, h2, h3]
  exact dist_triangle _ _ _

lemma chord_sq (x y : X) : (chord x y) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma chord_le_two {x y : X} (hx : sphere x) (hy : sphere y) : chord x y ≤ 2 := by
  have hx' := (sphere_iff_sq x).mp hx
  have hy' := (sphere_iff_sq y).mp hy
  have h0 : chord x 0 = 1 := by
    simp [chord, hx']
  have h1 : chord 0 y = 1 := by
    rw [chord_symm]
    simp [chord, hy']
  linarith [chord_triangle x 0 y]

lemma chord_continuous : Continuous (fun p : X × X => chord p.1 p.2) := by
  unfold chord
  fun_prop

lemma kernel_neg_continuous {s : ℝ} (hs : s < 0) :
    ContinuousOn (kernel s) (Set.Ici 0) := by
  have hneg : ¬ 0 < s := not_lt.mpr hs.le
  have hne : s ≠ 0 := hs.ne
  have hpos : 0 ≤ -s := by linarith
  have heq : Set.EqOn (kernel s) (fun r => -(r ^ (-s))) (Set.Ici 0) := by
    intro r _
    simp [kernel, hneg, hne]
  exact (Real.continuous_rpow_const hpos).neg.continuousOn.congr heq

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma cost_neg_continuous {s : ℝ} (hs : s < 0) (n : ℕ) :
    Continuous (cost s n) := by
  unfold cost
  refine continuous_sum_finset _ _ fun i _ => continuous_sum_finset _ _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, continuous_const]
  · simp only [hij, ite_false]
    have hkc : ContinuousOn (kernel s) (Set.Ici 0) := kernel_neg_continuous hs
    have hch : Continuous (fun x : Fin n → X => chord (x i) (x j)) := by
      unfold chord
      refine Real.continuous_sqrt.comp (continuous_sum_finset _ _ fun k _ => ?_)
      have hi : Continuous (fun x : Fin n → X => x i k) := (continuous_apply k).comp (continuous_apply i)
      have hj : Continuous (fun x : Fin n → X => x j k) := (continuous_apply k).comp (continuous_apply j)
      exact (hi.sub hj).pow 2
    exact hkc.comp_continuous hch fun x => chord_nonneg (x i) (x j)

/-- Every unit vector in `ℝ³` admits an orthogonal unit vector. -/
lemma exists_orth_unit {u : X} (hu : sphere u) :
    ∃ v : X, sphere v ∧ dot u v = 0 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := (sphere_iff_sq u).mp hu
    simpa [Fin.sum_univ_three] using this
  by_cases h01 : u 0 ^ 2 + u 1 ^ 2 = 0
  · refine ⟨fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0, ?_, ?_⟩
    · simp [sphere, dot, Fin.sum_univ_three]
    · have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      simp [dot, Fin.sum_univ_three, h0]
  · have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    set r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨fun i => match i with | 0 => -u 1 / r | 1 => u 0 / r | 2 => 0, ?_, ?_⟩
    · simp only [sphere, dot, Fin.sum_univ_three, mul_zero, add_zero]
      have hrsq : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hr.ne']
      nlinarith
    · simp only [dot, Fin.sum_univ_three, mul_zero, add_zero]
      ring

/-- Near any point on `S²`, we can find a sphere point avoiding any finite set. -/
lemma exists_sphere_near_avoiding {u : X} (hu : sphere u) (F : Finset X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : X, sphere w ∧ w ∉ F ∧ ∀ k, |w k - u k| < δ := by
  obtain ⟨v, hv, huv⟩ := exists_orth_unit hu
  set θ := min (1 : ℝ) (δ / 4)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  let γ : ℝ → X := fun t k => Real.cos t * u k + Real.sin t * v k
  have hγ_sphere : ∀ t, sphere (γ t) := by
    intro t
    have hu' : ∑ k, u k * u k = 1 := hu
    have hv' : ∑ k, v k * v k = 1 := hv
    have huv' : ∑ k, u k * v k = 0 := huv
    unfold sphere dot
    have hexp : ∀ k, γ t k * γ t k =
        Real.cos t ^ 2 * (u k * u k) + 2 * Real.cos t * Real.sin t * (u k * v k) +
        Real.sin t ^ 2 * (v k * v k) := by
      intro k; dsimp [γ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hu', hv', huv']
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hγ_inj : Set.InjOn γ (Set.Ioo 0 θ) := by
    intro t1 ht1 t2 ht2 heq
    have hdot : ∀ t, dot (γ t) v = Real.sin t := by
      intro t
      have hv' : ∑ k, v k * v k = 1 := hv
      have huv' : ∑ k, u k * v k = 0 := huv
      unfold dot
      have hexp : ∀ k, γ t k * v k = Real.cos t * (u k * v k) + Real.sin t * (v k * v k) := by
        intro k; dsimp [γ]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hv', huv']
      ring
    have hsin : Real.sin t1 = Real.sin t2 := by
      rw [← hdot t1, ← hdot t2, heq]
    have hsub1 : t1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hθ1 : θ ≤ 1 := min_le_left _ _
      constructor <;> linarith [ht1.1, ht1.2, Real.pi_gt_three]
    have hsub2 : t2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hθ1 : θ ≤ 1 := min_le_left _ _
      constructor <;> linarith [ht2.1, ht2.2, Real.pi_gt_three]
    exact Real.injOn_sin hsub1 hsub2 hsin
  have hinf : (γ '' Set.Ioo 0 θ).Infinite :=
    (Set.Ioo_infinite hθ).image hγ_inj
  obtain ⟨w, ⟨t, ht, rfl⟩, hwF⟩ := hinf.exists_notMem_finset F
  refine ⟨γ t, hγ_sphere t, hwF, fun k => ?_⟩
  have huk : |u k| ≤ 1 := by
    have hsq : u k ^ 2 ≤ 1 := by
      rw [← (sphere_iff_sq u).mp hu]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ k)
    nlinarith [sq_abs (u k), abs_nonneg (u k)]
  have hvk : |v k| ≤ 1 := by
    have hsq : v k ^ 2 ≤ 1 := by
      rw [← (sphere_iff_sq v).mp hv]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ k)
    nlinarith [sq_abs (v k), abs_nonneg (v k)]
  have hcos : |Real.cos t - 1| ≤ t := by
    have h1 : 1 - Real.cos t ≤ t := by
      have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have hs2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        linarith
      have hsin_h : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
      have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
      nlinarith [ht.1]
    have h2 : Real.cos t ≤ 1 := Real.cos_le_one t
    rw [abs_le]
    constructor <;> linarith
  have hsin : |Real.sin t| ≤ t := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.le.trans ((min_le_left _ _).trans (by linarith [Real.pi_gt_three]))))]
    exact Real.sin_le ht.1.le
  have hsub : γ t k - u k = (Real.cos t - 1) * u k + Real.sin t * v k := by
    dsimp [γ]; ring
  calc |γ t k - u k|
      ≤ |(Real.cos t - 1) * u k| + |Real.sin t * v k| := by rw [hsub]; exact abs_add_le _ _
    _ = |Real.cos t - 1| * |u k| + |Real.sin t| * |v k| := by simp [abs_mul]
    _ ≤ t * 1 + t * 1 := by
        nlinarith [abs_nonneg (Real.cos t - 1), abs_nonneg (u k), abs_nonneg (Real.sin t), abs_nonneg (v k)]
    _ = 2 * t := by ring
    _ < 2 * θ := by linarith [ht.2]
    _ ≤ 2 * (δ / 4) := by linarith [min_le_right (1 : ℝ) (δ / 4)]
    _ < δ := by linarith

/-- Every tuple of sphere points can be perturbed arbitrarily closely to an injective tuple on `S²`. -/
lemma exists_good_near {n : ℕ} {y : Fin n → X} (hy : ∀ i, sphere (y i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y' : Fin n → X, good n y' ∧ ∀ i k, |y' i k - y i k| < δ := by
  induction n with
  | zero =>
    exact ⟨y, ⟨hy, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨z, ⟨hzs, hzi⟩, hzd⟩ := ih (fun i => hy i.castSucc)
    let F : Finset X := Finset.univ.image z
    obtain ⟨w, hws, hwF, hwd⟩ := exists_sphere_near_avoiding (hy (Fin.last m)) F hδ
    let y' : Fin (m + 1) → X := Fin.snoc z w
    refine ⟨y', ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [y'] using hws
      · intro j; simpa [y'] using hzs j
    · intro i j
      refine Fin.lastCases ?_ (fun i0 => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j0 h => ?_) j
        exfalso
        apply hwF
        simp only [y', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, h.symm⟩
      · refine Fin.lastCases (fun h => ?_) (fun j0 h => ?_) j
        · exfalso
          apply hwF
          simp only [y', Fin.snoc_last, Fin.snoc_castSucc] at h
          exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, h⟩
        · simp only [y', Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hzi h)
    · intro i k
      refine Fin.lastCases ?_ ?_ i
      · simpa [y'] using hwd k
      · intro j; simpa [y'] using hzd j k

/-- For `s < 0`, minimizing over injective sphere tuples implies minimizing over all sphere tuples. -/
lemma opt_imp_all_sphere_neg {s : ℝ} (hs : s < 0) {n : ℕ} {x : Fin n → X} (hx : opt s n x)
    (y : Fin n → X) (hy : ∀ i, sphere (y i)) : cost s n x ≤ cost s n y := by
  by_contra hlt
  push Not at hlt
  set ε := cost s n x - cost s n y
  have hε : 0 < ε := sub_pos.mpr hlt
  have hcont := (cost_neg_continuous hs n).continuousAt (x := y)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont ε hε
  obtain ⟨y', hy'good, hy'near⟩ := exists_good_near hy hδ
  have hdist : dist y' y < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro k
    simpa [Real.dist_eq] using hy'near i k
  have hcost_near : |cost s n y' - cost s n y| < ε := by
    simpa [Real.dist_eq] using hball hdist
  have hopt := hx.2 y' hy'good
  linarith [(abs_lt.mp hcost_near).2]

/-- Unified microscopic separation and covering on `S²` for all `-2 < s < ∞`. -/
theorem sep_cover_all_s {s : ℝ} (hs : -2 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → X, opt s n x →
        (∀ i j, i ≠ j → c / Real.sqrt (n : ℝ) ≤ chord (x i) (x j)) ∧
        (∀ z, sphere z → ∃ i, chord z (x i) ≤ C / Real.sqrt (n : ℝ)) := by
  have hrpow : ∀ (n : ℕ), (n : ℝ) ^ (-(1 : ℝ) / (2 : ℕ)) = 1 / Real.sqrt (n : ℝ) := by
    intro n
    rw [Nat.cast_ofNat, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
    congr 1; ring
  have hbridge : ∀ (n : ℕ) (x : Fin n → X), opt s n x →
      ((∀ i, ∑ k, (x i k) ^ 2 = 1) ∧ (0 ≤ s → Function.Injective x)) ∧
      ∀ y : Fin n → X, ((∀ i, ∑ k, (x i k) ^ 2 = 1) → True) →
        ((∀ i, ∑ k, (y i k) ^ 2 = 1) ∧ (0 ≤ s → Function.Injective y)) →
        cost s n x ≤ cost s n y := by
    intro n x hx
    refine ⟨⟨fun i => (sphere_iff_sq _).mp (hx.1.1 i), fun _ => hx.1.2⟩, fun y _ hy => ?_⟩
    by_cases hs0 : 0 ≤ s
    · exact hx.2 y ⟨fun i => (sphere_iff_sq _).mpr (hy.1 i), hy.2 hs0⟩
    · exact opt_imp_all_sphere_neg (lt_of_not_ge hs0) hx y (fun i => (sphere_iff_sq _).mpr (hy.1 i))
  rcases lt_trichotomy s 2 with hlt | rfl | hgt
  · have hgeo := Conjectures.EdgePublic.GeoPotentialRangeGeometry 2 le_rfl s hs (by norm_num; exact hlt)
    rcases hgeo with ⟨c, C, hc, hC, hmain⟩
    refine ⟨c, C, hc, hC, fun n hn x hx => ?_⟩
    have hb := hbridge n x hx
    have hres := hmain n hn x ⟨hb.1, fun y hy => hb.2 y (fun _ => trivial) hy⟩
    refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
    · have h1 := hres.1 i j hij
      dsimp only at h1
      rwa [hrpow n, mul_one_div] at h1
    · obtain ⟨i, hi⟩ := hres.2 z ((sphere_iff_sq z).mp hz)
      dsimp only at hi
      rw [hrpow n, mul_one_div] at hi
      exact ⟨i, hi⟩
  · have hgeo := Conjectures.EdgePublic.GeoLogarithmicCriticalCount 2 le_rfl
    rcases hgeo with ⟨c, C, hc, hC, hmain⟩
    refine ⟨c, C, hc, hC, fun n hn x hx => ?_⟩
    have hb := hbridge n x hx
    have hres := (hmain n hn x ⟨hb.1, fun y hy => hb.2 y (fun _ => trivial) hy⟩).1
    refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
    · have h1 := hres.1 i j hij
      dsimp only at h1
      rwa [hrpow n, mul_one_div] at h1
    · obtain ⟨i, hi⟩ := hres.2 z ((sphere_iff_sq z).mp hz)
      dsimp only at hi
      rw [hrpow n, mul_one_div] at hi
      exact ⟨i, hi⟩
  · have hgeo := (Conjectures.EdgePublic.GeoSupercriticalWindows 2 le_rfl s (by norm_num; exact hgt)).1
    rcases hgeo with ⟨c, C, hc, hC, hmain⟩
    refine ⟨c, C, hc, hC, fun n hn x hx => ?_⟩
    have hb := hbridge n x hx
    have hres := hmain n hn x ⟨hb.1, fun y hy => hb.2 y (fun _ => trivial) hy⟩
    refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
    · have h1 := hres.1 i j hij
      dsimp only at h1
      rwa [hrpow n, mul_one_div] at h1
    · obtain ⟨i, hi⟩ := hres.2 z ((sphere_iff_sq z).mp hz)
      dsimp only at hi
      rw [hrpow n, mul_one_div] at hi
      exact ⟨i, hi⟩

/-! ### Chart geometry (`proj`, `lift`) and bi-Lipschitz equivalence -/

lemma proj_re (R : ℝ) (z : X) : (proj R z).re = R * z 0 := by
  simp [proj]

lemma proj_im (R : ℝ) (z : X) : (proj R z).im = R * z 1 := by
  simp [proj]

lemma proj_norm_sq (R : ℝ) (z : X) :
    ‖proj R z‖ ^ 2 = R ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, proj_re, proj_im]
  ring

lemma proj_sub_norm_sq (R : ℝ) (u v : X) :
    ‖proj R u - proj R v‖ ^ 2 = R ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    proj_re, proj_re, proj_im, proj_im]
  ring

lemma lift_sphere {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : sphere (lift R z) := by
  rw [sphere_iff_sq, Fin.sum_univ_three]
  dsimp [lift]
  have h1 : ‖z‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hR)]
    nlinarith [norm_nonneg z]
  rw [Real.sq_sqrt (by linarith)]
  have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp [hR.ne']
  linarith

lemma lift_z2_pos {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) : 0 < lift R z 2 := by
  dsimp [lift]
  refine Real.sqrt_pos.mpr ?_
  have h1 : ‖z‖ ^ 2 / R ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hR)]
    nlinarith [norm_nonneg z]
  linarith

lemma proj_lift {R : ℝ} (hR : 0 < R) (z : ℂ) : proj R (lift R z) = z := by
  apply Complex.ext
  · rw [proj_re]; dsimp [lift]; exact mul_div_cancel₀ _ hR.ne'
  · rw [proj_im]; dsimp [lift]; exact mul_div_cancel₀ _ hR.ne'

lemma lift_proj {R : ℝ} (hR : 0 < R) {w : X} (hw : sphere w) (hw2 : 0 ≤ w 2) :
    lift R (proj R w) = w := by
  have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using (sphere_iff_sq w).mp hw
  ext k
  fin_cases k
  · dsimp [lift]; rw [proj_re, mul_div_cancel_left₀ _ hR.ne']
  · dsimp [lift]; rw [proj_im, mul_div_cancel_left₀ _ hR.ne']
  · dsimp [lift]; rw [proj_norm_sq, mul_div_cancel_left₀ _ (sq_pos_of_pos hR).ne']
    have hsub : 1 - (w 0 ^ 2 + w 1 ^ 2) = w 2 ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq hw2]

lemma proj_dist_le_R_chord {R : ℝ} (hR : 0 ≤ R) (u v : X) :
    ‖proj R u - proj R v‖ ≤ R * chord u v := by
  have hsq : ‖proj R u - proj R v‖ ^ 2 ≤ (R * chord u v) ^ 2 := by
    rw [proj_sub_norm_sq, mul_pow, chord_sq, Fin.sum_univ_three]
    have : 0 ≤ (u 2 - v 2) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg R]
  nlinarith [norm_nonneg (proj R u - proj R v), mul_nonneg hR (chord_nonneg u v)]

lemma R_chord_le_two_proj_dist {R : ℝ} (hR : 0 < R) {u v : X}
    (hu : sphere u) (hv : sphere v) (hu2 : 0 < u 2) (hv2 : 0 < v 2)
    (huR : ‖proj R u‖ ≤ R / 2) (hvR : ‖proj R v‖ ≤ R / 2) :
    R * chord u v ≤ 2 * ‖proj R u - proj R v‖ := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using (sphere_iff_sq u).mp hu
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using (sphere_iff_sq v).mp hv
  have hu01 : u 0 ^ 2 + u 1 ^ 2 ≤ 1 / 4 := by
    have h1 : ‖proj R u‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg (proj R u)]
    rw [proj_norm_sq] at h1
    nlinarith [sq_pos_of_pos hR]
  have hv01 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 / 4 := by
    have h1 : ‖proj R v‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg (proj R v)]
    rw [proj_norm_sq] at h1
    nlinarith [sq_pos_of_pos hR]
  have hu2_lo : (1 : ℝ) / 2 ≤ u 2 := by nlinarith
  have hv2_lo : (1 : ℝ) / 2 ≤ v 2 := by nlinarith
  have hsum_lo : 1 ≤ u 2 + v 2 := by linarith
  have hdiff : u 2 ^ 2 - v 2 ^ 2 = -((u 0 ^ 2 - v 0 ^ 2) + (u 1 ^ 2 - v 1 ^ 2)) := by linarith
  have hu2v2 : (u 2 - v 2) ^ 2 ≤ 3 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    have hfac : u 2 - v 2 = -((u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1)) / (u 2 + v 2) := by
      field_simp [show u 2 + v 2 ≠ 0 by linarith]
      linarith
    have hcs : ((u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1)) ^ 2 ≤
        ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * ((u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2) := by
      nlinarith [sq_nonneg ((u 0 - v 0) * (u 1 + v 1) - (u 1 - v 1) * (u 0 + v 0))]
    have hsum2 : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    have hdiv : (u 2 - v 2) ^ 2 ≤ ((u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1)) ^ 2 := by
      rw [hfac, div_pow, neg_sq]
      exact div_le_self (sq_nonneg _) (by nlinarith)
    nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  have hsq : (R * chord u v) ^ 2 ≤ (2 * ‖proj R u - proj R v‖) ^ 2 := by
    rw [mul_pow, mul_pow, chord_sq, proj_sub_norm_sq, Fin.sum_univ_three]
    nlinarith [sq_pos_of_pos hR]
  nlinarith [norm_nonneg (proj R u - proj R v), mul_nonneg hR.le (chord_nonneg u v)]

lemma lift_chord_eq {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    R * chord (lift R z) (lift R w) =
      Real.sqrt (‖z - w‖ ^ 2 + (Real.sqrt (R ^ 2 - ‖z‖ ^ 2) - Real.sqrt (R ^ 2 - ‖w‖ ^ 2)) ^ 2) := by
  have hsqrt : ∀ u : ℂ, ‖u‖ ≤ R → R * Real.sqrt (1 - ‖u‖ ^ 2 / R ^ 2) = Real.sqrt (R ^ 2 - ‖u‖ ^ 2) := by
    intro u hu
    have hsqR : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
    rw [← hsqR, ← Real.sqrt_mul (sq_nonneg R)]
    congr 1
    rw [hsqR]
    field_simp [hR.ne']
  have hsqR : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
  rw [← hsqR, chord, ← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  rw [hsqR, Fin.sum_univ_three]
  dsimp [lift]
  have hnsq : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hnsq, ← hsqrt z hz, ← hsqrt w hw]
  field_simp [hR.ne']

/-! ### Exact 2D packing bound `O((1 + r / δ)^2)` on `S²` and dyadic shell sum -/

/-- Planar grid packing: a `δ`-separated subset of `[-r, r]²` has at most `(⌊2r/δ_0⌋ + 1)²` points. -/
private lemma planar_packing {n : ℕ} {f : Fin n → ℝ × ℝ} {S : Finset (Fin n)}
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hbd : ∀ i ∈ S, |(f i).1| ≤ r ∧ |(f i).2| ≤ r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ Real.sqrt (((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2)) :
    (S.card : ℝ) ≤ (4 * r / δ + 1) ^ 2 := by
  let step := δ / 2
  have hstep : 0 < step := by dsimp [step]; linarith
  set K : ℕ := Nat.floor (2 * r / step) + 1
  let box : Fin n → ℕ × ℕ := fun i =>
    (Nat.floor (((f i).1 + r) / step), Nat.floor (((f i).2 + r) / step))
  have hinj : Set.InjOn box S := by
    intro i hi j hj heq
    by_contra hne
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [box] at h1 h2
    have hnn_i1 : 0 ≤ ((f i).1 + r) / step := div_nonneg (by linarith [(abs_le.mp (hbd i hi).1).1]) hstep.le
    have hnn_j1 : 0 ≤ ((f j).1 + r) / step := div_nonneg (by linarith [(abs_le.mp (hbd j hj).1).1]) hstep.le
    have hnn_i2 : 0 ≤ ((f i).2 + r) / step := div_nonneg (by linarith [(abs_le.mp (hbd i hi).2).1]) hstep.le
    have hnn_j2 : 0 ≤ ((f j).2 + r) / step := div_nonneg (by linarith [(abs_le.mp (hbd j hj).2).1]) hstep.le
    have hd1 : |(f i).1 - (f j).1| < step := by
      have hi_lo := Nat.floor_le hnn_i1
      have hi_hi := Nat.lt_floor_add_one (((f i).1 + r) / step)
      have hj_lo := Nat.floor_le hnn_j1
      have hj_hi := Nat.lt_floor_add_one (((f j).1 + r) / step)
      rw [h1] at hi_lo hi_hi
      have hdiv : |((f i).1 - (f j).1) / step| < 1 := by
        rw [abs_lt]
        have : ((f i).1 - (f j).1) / step = ((f i).1 + r) / step - ((f j).1 + r) / step := by ring
        rw [this]
        constructor <;> linarith
      rwa [abs_div, abs_of_pos hstep, div_lt_one hstep] at hdiv
    have hd2 : |(f i).2 - (f j).2| < step := by
      have hi_lo := Nat.floor_le hnn_i2
      have hi_hi := Nat.lt_floor_add_one (((f i).2 + r) / step)
      have hj_lo := Nat.floor_le hnn_j2
      have hj_hi := Nat.lt_floor_add_one (((f j).2 + r) / step)
      rw [h2] at hi_lo hi_hi
      have hdiv : |((f i).2 - (f j).2) / step| < 1 := by
        rw [abs_lt]
        have : ((f i).2 - (f j).2) / step = ((f i).2 + r) / step - ((f j).2 + r) / step := by ring
        rw [this]
        constructor <;> linarith
      rwa [abs_div, abs_of_pos hstep, div_lt_one hstep] at hdiv
    have hs := hsep i hi j hj hne
    have hsq : δ ^ 2 ≤ ((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ ((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2 by positivity)
      nlinarith
    have h1sq : ((f i).1 - (f j).1) ^ 2 < step ^ 2 := by nlinarith [sq_abs ((f i).1 - (f j).1), abs_nonneg ((f i).1 - (f j).1)]
    have h2sq : ((f i).2 - (f j).2) ^ 2 < step ^ 2 := by nlinarith [sq_abs ((f i).2 - (f j).2), abs_nonneg ((f i).2 - (f j).2)]
    dsimp [step] at h1sq h2sq
    nlinarith
  have hmaps : Set.MapsTo box (S : Set (Fin n)) ((Finset.range K ×ˢ Finset.range K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, box]
    constructor
    · exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbd i hi).1).2]) hstep.le))
    · exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbd i hi).2).2]) hstep.le))
  have hcard : S.card ≤ (Finset.range K ×ˢ Finset.range K).card :=
    Finset.card_le_card_of_injOn box hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcard
  have hK : (K : ℝ) ≤ 4 * r / δ + 1 := by
    have hfl : (Nat.floor (2 * r / step) : ℝ) ≤ 2 * r / step :=
      Nat.floor_le (div_nonneg (by linarith) hstep.le)
    have : 2 * r / step = 4 * r / δ := by dsimp [step]; ring
    push_cast [K]
    linarith
  calc (S.card : ℝ)
      ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (K : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (4 * r / δ + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ K by positivity]

/-- On any of the 6 coordinate caps `σ * u k ≥ 1/2` of `S²`, projection to the other two coordinates
satisfies `‖π(u) - π(v)‖ ≥ (1/3) * chord u v`. -/
private lemma cap_proj_biLip {u v : X} (hu : sphere u) (hv : sphere v)
    (k a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (huk : (1 : ℝ) / 2 ≤ σ * u k) (hvk : (1 : ℝ) / 2 ≤ σ * v k) :
    chord u v / 3 ≤ Real.sqrt ((u a - v a) ^ 2 + (u b - v b) ^ 2) := by
  have huniv : Finset.univ = ({k, a, b} : Finset (Fin 3)) := by
    ext j; fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
  have hsum3 : ∀ f : Fin 3 → ℝ, ∑ i : Fin 3, f i = f k + f a + f b := by
    intro f
    rw [huniv, Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton]
    ring
  have hu' : u k ^ 2 + u a ^ 2 + u b ^ 2 = 1 := by
    have := (sphere_iff_sq u).mp hu; rwa [hsum3] at this
  have hv' : v k ^ 2 + v a ^ 2 + v b ^ 2 = 1 := by
    have := (sphere_iff_sq v).mp hv; rwa [hsum3] at this
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsum_pos : 1 ≤ σ * (u k + v k) := by linarith
  have hdiff_k : (u k - v k) ^ 2 ≤ 8 * ((u a - v a) ^ 2 + (u b - v b) ^ 2) := by
    have hfac : (u k - v k) * (σ * (u k + v k)) = -σ * ((u a - v a) * (u a + v a) + (u b - v b) * (u b + v b)) := by
      have hdiff : u k ^ 2 - v k ^ 2 = -((u a ^ 2 - v a ^ 2) + (u b ^ 2 - v b ^ 2)) := by linarith
      calc (u k - v k) * (σ * (u k + v k))
          = σ * (u k ^ 2 - v k ^ 2) := by ring
        _ = σ * -((u a ^ 2 - v a ^ 2) + (u b ^ 2 - v b ^ 2)) := by rw [hdiff]
        _ = -σ * ((u a - v a) * (u a + v a) + (u b - v b) * (u b + v b)) := by ring
    have hcs : ((u a - v a) * (u a + v a) + (u b - v b) * (u b + v b)) ^ 2 ≤
        ((u a - v a) ^ 2 + (u b - v b) ^ 2) * ((u a + v a) ^ 2 + (u b + v b) ^ 2) := by
      nlinarith [sq_nonneg ((u a - v a) * (u b + v b) - (u b - v b) * (u a + v a))]
    have hab_bd : (u a + v a) ^ 2 + (u b + v b) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (u a - v a), sq_nonneg (u b - v b), sq_nonneg (u k), sq_nonneg (v k)]
    have h1 : (u k - v k) ^ 2 ≤ ((u k - v k) * (σ * (u k + v k))) ^ 2 := by
      rw [mul_pow]
      have hs1 : 1 ≤ (σ * (u k + v k)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u k - v k)]
    have h2 : ((u k - v k) * (σ * (u k + v k))) ^ 2 =
        ((u a - v a) * (u a + v a) + (u b - v b) * (u b + v b)) ^ 2 := by
      rw [hfac]; nlinarith [hσ2]
    nlinarith [sq_nonneg (u a - v a), sq_nonneg (u b - v b)]
  have hsq : (chord u v / 3) ^ 2 ≤ (u a - v a) ^ 2 + (u b - v b) ^ 2 := by
    rw [div_pow, chord_sq, hsum3]
    nlinarith
  have hnn : 0 ≤ (u a - v a) ^ 2 + (u b - v b) ^ 2 := by positivity
  exact (Real.le_sqrt (div_nonneg (chord_nonneg u v) (by norm_num)) hnn).2 hsq

/-- Exact 2D packing bound on `S²`: a `(δ/R)`-separated configuration on `S²` has at most
`6 * (12 * r / δ + 1)²` points inside any ball of scaled radius `r`. -/
theorem card_ball_sphere_le {n : ℕ} {x : Fin n → X} (hxs : ∀ i, sphere (x i))
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ R * chord (x i) (x j))
    (w : X) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.univ.filter fun i => R * chord w (x i) ≤ r).card : ℝ) ≤
      6 * (12 * r / δ + 1) ^ 2 := by
  set B := Finset.univ.filter fun i => R * chord w (x i) ≤ r
  let cap (k : Fin 3) (σ : ℝ) := B.filter fun i => (1 : ℝ) / 2 ≤ σ * x i k
  have hcov : B ⊆ cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1 ∪ cap 1 (-1) ∪ cap 2 1 ∪ cap 2 (-1) := by
    intro i hi
    simp only [Finset.mem_union, cap, Finset.mem_filter]
    have hsq : x i 0 ^ 2 + x i 1 ^ 2 + x i 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using (sphere_iff_sq (x i)).mp (hxs i)
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨⟨⟨⟨⟨h0p, h0m⟩, h1p⟩, h1m⟩, h2p⟩, h2m⟩
    have h0 : x i 0 ^ 2 < 1 / 4 := by nlinarith [h0p hi, h0m hi]
    have h1 : x i 1 ^ 2 < 1 / 4 := by nlinarith [h1p hi, h1m hi]
    have h2 : x i 2 ^ 2 < 1 / 4 := by nlinarith [h2p hi, h2m hi]
    linarith
  have hcap_le : ∀ (k a b : Fin 3) (σ : ℝ), k ≠ a → k ≠ b → a ≠ b → (σ = 1 ∨ σ = -1) →
      ((cap k σ).card : ℝ) ≤ (12 * r / δ + 1) ^ 2 := by
    intro k a b σ hka hkb hab hσ
    let f : Fin n → ℝ × ℝ := fun i => (R * (x i a - w a), R * (x i b - w b))
    have hpack := planar_packing (f := f) (S := cap k σ) (r := r) (δ := δ / 3) hr (by linarith)
      (fun i hi => by
        have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
        have hch : R * chord w (x i) ≤ r := (Finset.mem_filter.mp hiB).2
        dsimp [f]
        constructor
        · rw [abs_mul, abs_of_pos hR, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left (abs_sub_le_chord w (x i) a) hR.le).trans hch
        · rw [abs_mul, abs_of_pos hR, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left (abs_sub_le_chord w (x i) b) hR.le).trans hch)
      (fun i hi j hj hne => by
        have hbi := cap_proj_biLip (hxs i) (hxs j) k a b hka hkb hab σ hσ
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        have hs := hsep i j hne
        have heq : Real.sqrt (((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2) =
            R * Real.sqrt ((x i a - x j a) ^ 2 + (x i b - x j b) ^ 2) := by
          dsimp [f]
          have hsqR : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
          rw [← hsqR, ← Real.sqrt_mul (sq_nonneg R)]
          congr 1; rw [hsqR]; ring
        rw [heq]
        nlinarith)
    have : 4 * r / (δ / 3) + 1 = 12 * r / δ + 1 := by ring
    rwa [this] at hpack
  have hcard_u : B.card ≤ (cap 0 1).card + (cap 0 (-1)).card + (cap 1 1).card +
      (cap 1 (-1)).card + (cap 2 1).card + (cap 2 (-1)).card := by
    calc B.card
        ≤ (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1 ∪ cap 1 (-1) ∪ cap 2 1 ∪ cap 2 (-1)).card :=
          Finset.card_le_card hcov
      _ ≤ (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1 ∪ cap 1 (-1) ∪ cap 2 1).card + (cap 2 (-1)).card :=
          Finset.card_union_le _ _
      _ ≤ (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1 ∪ cap 1 (-1)).card + (cap 2 1).card + (cap 2 (-1)).card := by
          linarith [Finset.card_union_le (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1 ∪ cap 1 (-1)) (cap 2 1)]
      _ ≤ (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1).card + (cap 1 (-1)).card + (cap 2 1).card + (cap 2 (-1)).card := by
          linarith [Finset.card_union_le (cap 0 1 ∪ cap 0 (-1) ∪ cap 1 1) (cap 1 (-1))]
      _ ≤ (cap 0 1 ∪ cap 0 (-1)).card + (cap 1 1).card + (cap 1 (-1)).card + (cap 2 1).card + (cap 2 (-1)).card := by
          linarith [Finset.card_union_le (cap 0 1 ∪ cap 0 (-1)) (cap 1 1)]
      _ ≤ _ := by linarith [Finset.card_union_le (cap 0 1) (cap 0 (-1))]
  have h1 := hcap_le 0 1 2 1 (by decide) (by decide) (by decide) (Or.inl rfl)
  have h2 := hcap_le 0 1 2 (-1) (by decide) (by decide) (by decide) (Or.inr rfl)
  have h3 := hcap_le 1 0 2 1 (by decide) (by decide) (by decide) (Or.inl rfl)
  have h4 := hcap_le 1 0 2 (-1) (by decide) (by decide) (by decide) (Or.inr rfl)
  have h5 := hcap_le 2 0 1 1 (by decide) (by decide) (by decide) (Or.inl rfl)
  have h6 := hcap_le 2 0 1 (-1) (by decide) (by decide) (by decide) (Or.inr rfl)
  have hcast : (B.card : ℝ) ≤ (cap 0 1).card + (cap 0 (-1)).card + (cap 1 1).card +
      (cap 1 (-1)).card + (cap 2 1).card + (cap 2 (-1)).card := by exact_mod_cast hcard_u
  linarith

/-- Dyadic shell sum bound on `S²`: for `p > 2` and `r₀ ≥ δ`, the sum of `(R * chord w (x i))^(-p)`
over all `i` with `R * chord w (x i) ≥ r₀` is bounded by `C(p, δ) * r₀^(2 - p)`. -/
theorem dyadic_shell_sum {n : ℕ} {x : Fin n → X} (hxs : ∀ i, sphere (x i))
    {R δ p r₀ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hp : 2 < p) (hr₀ : δ ≤ r₀)
    (hsep : ∀ i j, i ≠ j → δ ≤ R * chord (x i) (x j)) (w : X) :
    ∑ i ∈ Finset.univ.filter (fun i => r₀ ≤ R * chord w (x i)),
      (R * chord w (x i)) ^ (-p) ≤
      (6 * (25 / δ) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * r₀ ^ (2 - p) := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hδ hr₀
  set S := Finset.univ.filter (fun i => r₀ ≤ R * chord w (x i))
  -- Choose M large enough that every point in S lies in some shell k < M.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ S, R * chord w (x i) < r₀ * (2 : ℝ) ^ M := by
    by_cases hne : S.Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := S.exists_max_image (fun i => R * chord w (x i)) hne
      set M : ℕ := Nat.floor ((R * chord w (x i₀)) / r₀) + 1
      have hMgt : (R * chord w (x i₀)) / r₀ < (2 : ℝ) ^ M := by
        have h1 : (R * chord w (x i₀)) / r₀ < (M : ℝ) := by
          push_cast [M]; exact Nat.lt_floor_add_one _
        have h2 : M < 2 ^ M := Nat.lt_two_pow_self
        have h3 : (M : ℝ) < ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h3
        linarith
      refine ⟨M, fun i hi => ?_⟩
      have h1 : R * chord w (x i) ≤ R * chord w (x i₀) := hi₀ i hi
      have h2 : R * chord w (x i₀) < r₀ * (2 : ℝ) ^ M := (div_lt_iff₀' hr₀_pos).mp hMgt
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun i hi => by simp [hne] at hi⟩
  let shell (k : ℕ) : Finset (Fin n) :=
    S.filter fun i => r₀ * (2 : ℝ) ^ k ≤ R * chord w (x i) ∧ R * chord w (x i) < r₀ * (2 : ℝ) ^ (k + 1)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint shell := by
    intro k1 _ k2 _ hne
    show Disjoint (shell k1) (shell k2)
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k1 + 1) ≤ (2 : ℝ) ^ k2 :=
        pow_le_pow_right₀ (by norm_num) hlt
      nlinarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ (k2 + 1) ≤ (2 : ℝ) ^ k1 :=
        pow_le_pow_right₀ (by norm_num) hgt
      nlinarith [h2.2, h1.1]
  have hsub : S ⊆ (Finset.range M).biUnion shell := by
    intro i hi
    have hi_lo : r₀ ≤ R * chord w (x i) := (Finset.mem_filter.mp hi).2
    have hi_hi : R * chord w (x i) < r₀ * (2 : ℝ) ^ M := hM i hi
    set q := (R * chord w (x i)) / r₀
    have hq1 : 1 ≤ q := (one_le_div hr₀_pos).mpr hi_lo
    set k := Nat.log 2 (Nat.floor q)
    have hk_pow_le : (2 : ℝ) ^ k ≤ q := by
      have h1 : 2 ^ k ≤ Nat.floor q := Nat.pow_log_le_self 2 (by
        have : 1 ≤ Nat.floor q := Nat.le_floor hq1
        omega)
      have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2.trans (Nat.floor_le (by linarith))
    have hk_lt : q < (2 : ℝ) ^ (k + 1) := by
      have h1 : Nat.floor q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (Nat.floor q : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
      push_cast at h2
      linarith
    have hkM : k < M := by
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
      have hqM : q < (2 : ℝ) ^ M := (div_lt_iff₀' hr₀_pos).mpr hi_hi
      linarith
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkM, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
    · exact (le_div_iff₀' hr₀_pos).mp hk_pow_le
    · exact (div_lt_iff₀' hr₀_pos).mp hk_lt
  have hsum_eq : ∑ i ∈ S, (R * chord w (x i)) ^ (-p) ≤
      ∑ k ∈ Finset.range M, ∑ i ∈ shell k, (R * chord w (x i)) ^ (-p) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      Real.rpow_nonneg (mul_nonneg hR.le (chord_nonneg w (x i))) _
  have hshell_le : ∀ k, ∑ i ∈ shell k, (R * chord w (x i)) ^ (-p) ≤
      6 * (25 / δ) ^ 2 * r₀ ^ (2 - p) * ((2 : ℝ) ^ (2 - p)) ^ k := by
    intro k
    set rk := r₀ * (2 : ℝ) ^ k
    have hrk_pos : 0 < rk := by positivity
    have hcard_le : ((shell k).card : ℝ) ≤ 6 * (25 * rk / δ) ^ 2 := by
      have hsubB : shell k ⊆ Finset.univ.filter (fun i => R * chord w (x i) ≤ 2 * rk) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt := (Finset.mem_filter.mp hi).2.2
        have : r₀ * (2 : ℝ) ^ (k + 1) = 2 * rk := by dsimp [rk]; rw [pow_succ]; ring
        linarith
      have hc := card_ball_sphere_le hxs hR hδ hsep w (r := 2 * rk) (by positivity)
      have h1 : ((shell k).card : ℝ) ≤ ((Finset.univ.filter (fun i => R * chord w (x i) ≤ 2 * rk)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubB
      have hδ_le : δ ≤ rk := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : 12 * (2 * rk) / δ + 1 ≤ 25 * rk / δ := by
        have hdiv1 : 1 ≤ rk / δ := (one_le_div hδ).mpr hδ_le
        have : 12 * (2 * rk) / δ + 1 = 24 * (rk / δ) + 1 := by ring
        have : 25 * rk / δ = 25 * (rk / δ) := by ring
        linarith
      calc ((shell k).card : ℝ)
          ≤ 6 * (12 * (2 * rk) / δ + 1) ^ 2 := h1.trans hc
        _ ≤ 6 * (25 * rk / δ) ^ 2 := by nlinarith [show 0 ≤ 12 * (2 * rk) / δ + 1 by positivity]
    have hterm : ∀ i ∈ shell k, (R * chord w (x i)) ^ (-p) ≤ rk ^ (-p) := by
      intro i hi
      have hge := (Finset.mem_filter.mp hi).2.1
      exact Real.rpow_le_rpow_of_nonpos hrk_pos hge (by linarith)
    calc ∑ i ∈ shell k, (R * chord w (x i)) ^ (-p)
        ≤ ∑ _i ∈ shell k, rk ^ (-p) := Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * rk ^ (-p) := by simp
      _ ≤ (6 * (25 * rk / δ) ^ 2) * rk ^ (-p) := by gcongr
      _ = 6 * (25 / δ) ^ 2 * (rk ^ (2 : ℝ) * rk ^ (-p)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = 6 * (25 / δ) ^ 2 * rk ^ (2 - p) := by
          rw [← Real.rpow_add hrk_pos]; ring_nf
      _ = 6 * (25 / δ) ^ 2 * r₀ ^ (2 - p) * ((2 : ℝ) ^ (2 - p)) ^ k := by
          dsimp [rk]
          rw [Real.mul_rpow hr₀_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm (k : ℝ) (2 - p), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_natCast]
          ring
  have hr_lt : (2 : ℝ) ^ (2 - p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (2 - p) := by positivity
  have hgeom : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ (2 - p)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (2 - p)) := by
    rw [geom_sum_eq hr_lt.ne]
    have h1 : 1 - (2 : ℝ) ^ (2 - p) > 0 := by linarith
    have hne : (2 : ℝ) ^ (2 - p) - 1 ≠ 0 := by linarith
    have hrew : (((2 : ℝ) ^ (2 - p)) ^ M - 1) / ((2 : ℝ) ^ (2 - p) - 1) =
        (1 - ((2 : ℝ) ^ (2 - p)) ^ M) / (1 - (2 : ℝ) ^ (2 - p)) := by
      rw [div_eq_div_iff hne h1.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn M]) h1.le
  calc ∑ i ∈ S, (R * chord w (x i)) ^ (-p)
      ≤ ∑ k ∈ Finset.range M, (6 * (25 / δ) ^ 2 * r₀ ^ (2 - p) * ((2 : ℝ) ^ (2 - p)) ^ k) :=
        hsum_eq.trans (Finset.sum_le_sum fun k _ => hshell_le k)
    _ = 6 * (25 / δ) ^ 2 * r₀ ^ (2 - p) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ (2 - p)) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ 6 * (25 / δ) ^ 2 * r₀ ^ (2 - p) * (1 / (1 - (2 : ℝ) ^ (2 - p))) := by
        gcongr
    _ = (6 * (25 / δ) ^ 2 / (1 - (2 : ℝ) ^ (2 - p))) * r₀ ^ (2 - p) := by ring

/-! ### Scaled single-particle potential and first-order stationarity -/

def scaledPot (s R : ℝ) {n : ℕ} (x : Fin n → X) (k : Fin n) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, kernel s (R * chord (lift R z) (x j))

lemma kernel_scale (s : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (0 < s → kernel s (R * r) = R ^ (-s) * kernel s r) ∧
    (s = 0 → kernel s (R * r) = -Real.log R + kernel s r) ∧
    (s < 0 → kernel s (R * r) = R ^ (-s) * kernel s r) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · simp [kernel, hs, Real.mul_rpow hR.le hr.le]
  · simp only [kernel, hs, lt_irrefl, ite_false, ite_true, Real.log_mul hR.ne' hr.ne']
    ring
  · have h1 : ¬ 0 < s := not_lt.mpr hs.le
    simp only [kernel, h1, hs.ne, ite_false, Real.mul_rpow hR.le hr.le]
    ring

/-- Moving particle `k` of a minimizer `x` to `lift R z` (avoiding other particles) cannot lower
`scaledPot s R x k`. -/
lemma scaledPot_le_of_opt {s R : ℝ} (hR : 0 < R) {n : ℕ} {x : Fin n → X} (hx : opt s n x)
    (k : Fin n) (hk2 : 0 ≤ x k 2) {z : ℂ} (hzR : ‖z‖ ≤ R)
    (havoid : ∀ j ∈ Finset.univ.erase k, lift R z ≠ x j) :
    scaledPot s R x k (proj R (x k)) ≤ scaledPot s R x k z := by
  let y : Fin n → X := Function.update x k (lift R z)
  have hy_good : good n y := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i = k
      · subst hi; simp [y, lift_sphere hR hzR]
      · simp [y, hi, hx.1.1 i]
    · by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]
      · subst hi; exfalso
        simp only [y, Function.update_self, Function.update_of_ne hj] at hij
        exact havoid j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hij
      · subst hj; exfalso
        simp only [y, Function.update_self, Function.update_of_ne hi] at hij
        exact havoid i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) hij.symm
      · simp only [y, Function.update_of_ne hi, Function.update_of_ne hj] at hij
        exact hx.1.2 hij
  have hcost : cost s n x ≤ cost s n y := hx.2 y hy_good
  -- Extract the `k`-dependent part of `cost s n y - cost s n x`.
  have hsplit : ∀ (u : Fin n → X),
      cost s n u =
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          if i = j then (0 : ℝ) else kernel s (chord (u i) (u j))) +
        2 * ∑ j ∈ Finset.univ.erase k, kernel s (chord (u k) (u j)) := by
    intro u
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrow : (∑ j : Fin n, if k = j then (0 : ℝ) else kernel s (chord (u k) (u j))) =
        ∑ j ∈ Finset.univ.erase k, kernel s (chord (u k) (u j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    have hrest : (∑ i ∈ Finset.univ.erase k, ∑ j : Fin n,
        if i = j then (0 : ℝ) else kernel s (chord (u i) (u j))) =
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          if i = j then (0 : ℝ) else kernel s (chord (u i) (u j))) +
        ∑ i ∈ Finset.univ.erase k, kernel s (chord (u k) (u i)) := by
      have hinner : ∀ i ∈ Finset.univ.erase k,
          (∑ j : Fin n, if i = j then (0 : ℝ) else kernel s (chord (u i) (u j))) =
          (∑ j ∈ Finset.univ.erase k, if i = j then (0 : ℝ) else kernel s (chord (u i) (u j))) +
          kernel s (chord (u k) (u i)) := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [(Finset.mem_erase.mp hi).1, ite_false, chord_symm (u i) (u k), add_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [hrow, hrest]; ring
  rw [hsplit x, hsplit y] at hcost
  have hsame : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
      if i = j then (0 : ℝ) else kernel s (chord (y i) (y j))) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
        if i = j then (0 : ℝ) else kernel s (chord (x i) (x j)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [y, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1]
  rw [hsame] at hcost
  have hunscaled : ∑ j ∈ Finset.univ.erase k, kernel s (chord (x k) (x j)) ≤
      ∑ j ∈ Finset.univ.erase k, kernel s (chord (lift R z) (x j)) := by
    have hyk : ∀ j ∈ Finset.univ.erase k, chord (y k) (y j) = chord (lift R z) (x j) := by
      intro j hj
      simp [y, (Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl fun j hj => congrArg (kernel s) (hyk j hj)] at hcost
    linarith
  have hlp : lift R (proj R (x k)) = x k := lift_proj hR (hx.1.1 k) hk2
  unfold scaledPot
  rw [hlp]
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hpos : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
    have h1 : ∀ j ∈ Finset.univ.erase k,
        kernel s (R * chord (x k) (x j)) = R ^ (-s) * kernel s (chord (x k) (x j)) := by
      intro j hj
      exact (kernel_scale s hR (chord_pos_of_ne (hx.1.2.ne (Finset.mem_erase.mp hj).1.symm))).2.2 hlt
    have h2 : ∀ j ∈ Finset.univ.erase k,
        kernel s (R * chord (lift R z) (x j)) = R ^ (-s) * kernel s (chord (lift R z) (x j)) := by
      intro j hj
      exact (kernel_scale s hR (chord_pos_of_ne (havoid j hj))).2.2 hlt
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hunscaled hpos.le
  · have h1 : ∀ j ∈ Finset.univ.erase k,
        kernel 0 (R * chord (x k) (x j)) = -Real.log R + kernel 0 (chord (x k) (x j)) := by
      intro j hj
      exact (kernel_scale 0 hR (chord_pos_of_ne (hx.1.2.ne (Finset.mem_erase.mp hj).1.symm))).2.1 rfl
    have h2 : ∀ j ∈ Finset.univ.erase k,
        kernel 0 (R * chord (lift R z) (x j)) = -Real.log R + kernel 0 (chord (lift R z) (x j)) := by
      intro j hj
      exact (kernel_scale 0 hR (chord_pos_of_ne (havoid j hj))).2.1 rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    linarith
  · have hpos : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
    have h1 : ∀ j ∈ Finset.univ.erase k,
        kernel s (R * chord (x k) (x j)) = R ^ (-s) * kernel s (chord (x k) (x j)) := by
      intro j hj
      exact (kernel_scale s hR (chord_pos_of_ne (hx.1.2.ne (Finset.mem_erase.mp hj).1.symm))).1 hgt
    have h2 : ∀ j ∈ Finset.univ.erase k,
        kernel s (R * chord (lift R z) (x j)) = R ^ (-s) * kernel s (chord (lift R z) (x j)) := by
      intro j hj
      exact (kernel_scale s hR (chord_pos_of_ne (havoid j hj))).1 hgt
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hunscaled hpos.le

/-- First-order stationarity: `fderiv ℝ (scaledPot s R x k) (proj R (x k)) = 0`. -/
theorem fderiv_scaledPot_eq_zero {s R : ℝ} (hR : 0 < R) {n : ℕ} {x : Fin n → X} (hx : opt s n x)
    (k : Fin n) (hk2 : 0 < x k 2) (hkR : ‖proj R (x k)‖ < R) :
    fderiv ℝ (scaledPot s R x k) (proj R (x k)) = 0 := by
  have hmin : IsLocalMin (scaledPot s R x k) (proj R (x k)) := by
    -- Pick a small ball around `proj R (x k)` inside `{‖z‖ < R}` where `lift R z ≠ x j` for all `j ≠ k`.
    have hcont_lift : ContinuousAt (lift R) (proj R (x k)) := by
      unfold lift
      rw [continuousAt_pi]
      intro m
      fin_cases m
      · dsimp; fun_prop
      · dsimp; fun_prop
      · dsimp; fun_prop
    have hopen1 : ∀ᶠ z in 𝓝 (proj R (x k)), ‖z‖ < R :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds hkR)
    have hopen2 : ∀ᶠ z in 𝓝 (proj R (x k)), ∀ j ∈ Finset.univ.erase k, lift R z ≠ x j := by
      rw [Filter.eventually_all_finset]
      intro j hj
      have hne : lift R (proj R (x k)) ≠ x j := by
        rw [lift_proj hR (hx.1.1 k) hk2.le]
        exact hx.1.2.ne (Finset.mem_erase.mp hj).1.symm
      exact hcont_lift.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [hopen1, hopen2] with z hzR havoid
    exact scaledPot_le_of_opt hR hx k hk2.le hzR.le havoid
  exact hmin.fderiv_eq_zero

end GeoAnnular
end
