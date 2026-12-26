import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part068
import Conjectures.Erdos.P99.Part073
import Conjectures.Erdos.P99.Part075
import Conjectures.Erdos.P99.Part080

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Wall.HalfCell
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
open E99.DensityBound (cellSet nsq tdot mem_cellSet_ray measurableSet_cellSet)
namespace E99Hoop.WallPack
noncomputable section
theorem two_owner {a₁ b₁ a₂ b₂ c s r : ℝ} (hs : 0 ≤ s) (hsc : √3 * s ≤ c) (hr : 0 ≤ r)
    (h1 : 1 ≤ a₁ ^ 2 + b₁ ^ 2) (h2 : 1 ≤ a₂ ^ 2 + b₂ ^ 2) (h12 : 1 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2)
    (m1 : a₁ ^ 2 + b₁ ^ 2 ≤ 2 * r * (c * a₁ - s * b₁)) (m2 : a₂ ^ 2 + b₂ ^ 2 ≤ 2 * r * (c * a₂ + s * b₂)) :
    1 ≤ r * (√3 * c + s) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 ≤ c := (mul_nonneg h3.le hs).trans hsc
  by_contra hlt
  rw [not_le] at hlt
  set k := √3 * c + s with hk
  have hk0 : 0 ≤ k := by positivity
  have p1 : 0 < c * a₁ - s * b₁ := by
    by_contra h
    nlinarith [mul_nonneg hr (neg_nonneg.2 (not_lt.1 h))]
  have p2 : 0 < c * a₂ + s * b₂ := by
    by_contra h
    nlinarith [mul_nonneg hr (neg_nonneg.2 (not_lt.1 h))]
  have q1 : k * (a₁ ^ 2 + b₁ ^ 2) < 2 * (c * a₁ - s * b₁) := by
    have h4 := mul_le_mul_of_nonneg_left m1 hk0
    have h5 := mul_lt_mul_of_pos_right hlt p1
    nlinarith
  have q2 : k * (a₂ ^ 2 + b₂ ^ 2) < 2 * (c * a₂ + s * b₂) := by
    have h4 := mul_le_mul_of_nonneg_left m2 hk0
    have h5 := mul_lt_mul_of_pos_right hlt p2
    nlinarith
  have hμ : 0 ≤ √3 * c / 3 + s := by positivity
  have hν : 0 ≤ √3 * c / 3 - s := by nlinarith
  have r1 := mul_nonneg hμ (show 0 ≤ (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) - 2 by linarith)
  have r2 := mul_nonneg hν (show 0 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 - 1 by linarith)
  have key : (2 * (c * a₁ - s * b₁) - k * (a₁ ^ 2 + b₁ ^ 2)) + (2 * (c * a₂ + s * b₂) - k * (a₂ ^ 2 + b₂ ^ 2)) +
      (√3 * c / 3 + s) * ((a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) - 2) + (√3 * c / 3 - s) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 - 1) =
      -(√3 * c / 3 * ((a₁ + a₂ - √3) ^ 2 + (b₁ + b₂) ^ 2) + s * ((a₂ - a₁) ^ 2 + (b₂ - b₁ - 1) ^ 2)) := by
    rw [hk]
    linear_combination (√3 * c / 3 - 2 * c / 3 * (a₁ + a₂)) * h33
  have r3 : 0 ≤ √3 * c / 3 * ((a₁ + a₂ - √3) ^ 2 + (b₁ + b₂) ^ 2) + s * ((a₂ - a₁) ^ 2 + (b₂ - b₁ - 1) ^ 2) := by positivity
  linarith
theorem same_owner {a b c s r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h1 : 1 ≤ a ^ 2 + b ^ 2)
    (m1 : a ^ 2 + b ^ 2 ≤ 2 * r * (c * a - s * b)) (m2 : a ^ 2 + b ^ 2 ≤ 2 * r * (c * a + s * b)) : 1 ≤ 2 * r * c := by
  set n := a ^ 2 + b ^ 2 with hn
  have h2 : n ≤ 2 * r * c * a := by linarith
  have h3 : n ^ 2 ≤ (2 * r * c) ^ 2 * n := by
    have h4 : n ^ 2 ≤ (2 * r * c * a) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h5 : (2 * r * c) ^ 2 * a ^ 2 ≤ (2 * r * c) ^ 2 * n := mul_le_mul_of_nonneg_left (by rw [hn]; nlinarith [sq_nonneg b]) (sq_nonneg _)
    nlinarith
  have h6 : 1 ≤ (2 * r * c) ^ 2 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  exact (one_le_sq_iff₀ (by positivity)).1 h6
theorem volume_le_of_owners {ι : Type*} {S : Set ℝ} {a L g : ℝ} (hg : 0 ≤ g) (hS : S ⊆ Set.Icc a (a + L)) (own : ℝ → ι → Prop)
    (hown : ∀ x ∈ S, ∃ i, own x i) (same : ∀ x ∈ S, ∀ y ∈ S, ∀ i, own x i → own y i → |x - y| ≤ L - g)
    (diff : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, i ≠ j → own x i → own y j → g ≤ |x - y|) : volume S ≤ ENNReal.ofReal (L - g) := by
  by_cases h : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ L - g
  · refine (Real.volume_le_diam S).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  have h' : ∃ x ∈ S, ∃ y ∈ S, x ≤ y ∧ L - g < |x - y| := by
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    rcases le_total x y with hle | hle
    · exact ⟨x, hx, y, hy, hle, hxy⟩
    · exact ⟨y, hy, x, hx, hle, by rwa [abs_sub_comm]⟩
  obtain ⟨x, hx, y, hy, hxy, hbig⟩ := h'
  obtain ⟨i, hi⟩ := hown x hx
  obtain ⟨j, hj⟩ := hown y hy
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (same x hx y hy i hi hj) (not_le.2 hbig)
  set A : Set ℝ := {t | t ∈ S ∧ t ≤ y ∧ own t i} with hA
  have hxA : x ∈ A := ⟨hx, hxy, hi⟩
  have hbdd : BddAbove A := ⟨y, fun t ht => ht.2.1⟩
  set t := sSup A with ht
  have hty : t + g ≤ y := by
    have h1 : t ≤ y - g := csSup_le ⟨x, hxA⟩ fun u hu => by
      have h2 := diff u hu.1 y hy i j hij hu.2.2 hj
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2.1])] at h2
      linarith
    linarith
  have hxt : x ≤ t := le_csSup hbdd hxA
  have hsub : S ⊆ Set.Icc a (a + L) \ Set.Ioo t (t + g) := by
    intro z hz
    refine ⟨hS hz, fun hz' => ?_⟩
    obtain ⟨u, hu, hzu⟩ := exists_lt_of_lt_csSup ⟨x, hxA⟩ (show z - g < sSup A by linarith [hz'.2])
    have hut : u ≤ t := le_csSup hbdd hu
    obtain ⟨m, hm⟩ := hown z hz
    have him : i = m := by
      by_contra hne
      have h2 := diff u hu.1 z hz i m hne hu.2.2 hm
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hz'.1])] at h2
      linarith
    subst him
    have hzA : z ∈ A := ⟨hz, by linarith [hz'.2], hm⟩
    exact absurd (le_csSup hbdd hzA) (not_le.2 hz'.1)
  have hin : Set.Ioo t (t + g) ⊆ Set.Icc a (a + L) := fun z hz => ⟨by linarith [(hS hx).1, hz.1], by linarith [(hS hy).2, hz.2]⟩
  calc volume S ≤ volume (Set.Icc a (a + L) \ Set.Ioo t (t + g)) := measure_mono hsub
    _ = ENNReal.ofReal L - ENNReal.ofReal g := by
        rw [measure_sdiff hin measurableSet_Ioo.nullMeasurableSet (by simp), Real.volume_Icc, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left]
    _ = ENNReal.ofReal (L - g) := (ENNReal.ofReal_sub _ hg).symm
def psi (r : ℝ) : ℝ := Real.arccos (2 * r)⁻¹
theorem psi_nonneg (r : ℝ) : 0 ≤ psi r := Real.arccos_nonneg _
theorem psi_le {r : ℝ} (hr : 0 < r) (hr3 : r ^ 2 ≤ 1 / 3) : psi r ≤ π / 6 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : √3 * r ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h2 : √3 / 2 ≤ (2 * r)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, le_div_iff₀ h3]
    linarith
  have h4 := Real.arccos_le_arccos h2
  rwa [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h4
theorem le_psi {r δ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ) (hπ : δ ≤ π) (h : 1 ≤ 2 * r * Real.cos δ) : δ ≤ psi r := by
  have h1 : (2 * r)⁻¹ ≤ Real.cos δ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have h2 := Real.arccos_le_arccos h1
  rwa [Real.arccos_cos h0 hπ] at h2
def bad (Y : Finset (ℝ × ℝ)) (r : ℝ) : Set ℝ := {θ | ∃ y ∈ Y, nsq y ≤ 2 * r * tdot θ y}
theorem tdot_mid (θ₁ θ₂ : ℝ) (y : ℝ × ℝ) :
    tdot θ₁ y = Real.cos ((θ₂ - θ₁) / 2) * tdot ((θ₁ + θ₂) / 2) y -
      Real.sin ((θ₂ - θ₁) / 2) * (-Real.sin ((θ₁ + θ₂) / 2) * y.1 + Real.cos ((θ₁ + θ₂) / 2) * y.2) ∧
    tdot θ₂ y = Real.cos ((θ₂ - θ₁) / 2) * tdot ((θ₁ + θ₂) / 2) y +
      Real.sin ((θ₂ - θ₁) / 2) * (-Real.sin ((θ₁ + θ₂) / 2) * y.1 + Real.cos ((θ₁ + θ₂) / 2) * y.2) := by
  have h1 : θ₁ = (θ₁ + θ₂) / 2 - (θ₂ - θ₁) / 2 := by ring
  have h2 : θ₂ = (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 := by ring
  constructor
  · conv_lhs => rw [h1]
    simp only [tdot]
    rw [Real.cos_sub, Real.sin_sub]
    ring
  · conv_lhs => rw [h2]
    simp only [tdot]
    rw [Real.cos_add, Real.sin_add]
    ring
theorem nsq_turn (m : ℝ) (y : ℝ × ℝ) : nsq y = tdot m y ^ 2 + (-Real.sin m * y.1 + Real.cos m * y.2) ^ 2 := by
  simp only [nsq, tdot]
  linear_combination (-(y.1 ^ 2 + y.2 ^ 2)) * Real.sin_sq_add_cos_sq m
theorem nsq_turn_sub (m : ℝ) (y z : ℝ × ℝ) : nsq (y - z) = (tdot m y - tdot m z) ^ 2 +
    ((-Real.sin m * y.1 + Real.cos m * y.2) - (-Real.sin m * z.1 + Real.cos m * z.2)) ^ 2 := by
  simp only [nsq, tdot, Prod.fst_sub, Prod.snd_sub]
  linear_combination (-((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2)) * Real.sin_sq_add_cos_sq m
variable {Y : Finset (ℝ × ℝ)}
theorem volume_bad_le (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) {r : ℝ} (hr : 0 < r)
    (hr3 : r ^ 2 ≤ 1 / 3) (a : ℝ) : volume (bad Y r ∩ Set.Icc a (a + π / 3)) ≤ ENNReal.ofReal (2 * psi r) := by
  have hπ := Real.pi_pos
  have hψ := psi_le hr hr3
  have e1 : 2 * psi r = π / 3 - (π / 3 - 2 * psi r) := by ring
  rw [e1]
  have S : ∀ x ∈ Set.Icc a (a + π / 3), ∀ y ∈ Set.Icc a (a + π / 3), x ≤ y → ∀ i ∈ Y, nsq i ≤ 2 * r * tdot x i → nsq i ≤ 2 * r * tdot y i →
      y - x ≤ 2 * psi r := by
    intro x hx y hy hxy i hi h1 h2
    have hδ : (y - x) / 2 ≤ π / 6 := by linarith [hx.1, hy.2]
    obtain ⟨t1, t2⟩ := tdot_mid x y i
    rw [t1, nsq_turn ((x + y) / 2) i] at h1
    rw [t2, nsq_turn ((x + y) / 2) i] at h2
    have h3 := hY1 i hi
    rw [nsq_turn ((x + y) / 2) i] at h3
    have h4 := same_owner (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hr.le h3 h1 h2
    linarith [le_psi hr (by linarith) (by linarith) h4]
  have D : ∀ x ∈ Set.Icc a (a + π / 3), ∀ y ∈ Set.Icc a (a + π / 3), x ≤ y → ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → nsq i ≤ 2 * r * tdot x i →
      nsq j ≤ 2 * r * tdot y j → π / 3 - 2 * psi r ≤ y - x := by
    intro x hx y hy hxy i hi j hj hij h1 h2
    have hδ : (y - x) / 2 ≤ π / 6 := by linarith [hx.1, hy.2]
    have hδ0 : 0 ≤ (y - x) / 2 := by linarith
    rw [(tdot_mid x y i).1, nsq_turn ((x + y) / 2) i] at h1
    rw [(tdot_mid x y j).2, nsq_turn ((x + y) / 2) j] at h2
    have h3 := hY1 i hi
    have h4 := hY1 j hj
    have h5 := hY2 i hi j hj hij
    rw [nsq_turn ((x + y) / 2)] at h3 h4
    rw [nsq_turn_sub ((x + y) / 2)] at h5
    have hs0 : 0 ≤ Real.sin ((y - x) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
    have hsc : √3 * Real.sin ((y - x) / 2) ≤ Real.cos ((y - x) / 2) := by
      have h6 : Real.sin ((y - x) / 2) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hδ
      have h7 : √3 / 2 ≤ Real.cos ((y - x) / 2) := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) hδ
      nlinarith [Real.sqrt_nonneg 3]
    have h8 := two_owner hs0 hsc hr.le h3 h4 h5 h1 h2
    have h9 : 1 ≤ 2 * r * Real.cos (π / 6 - (y - x) / 2) := by
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      linarith
    linarith [le_psi hr (by linarith) (by linarith) h9]
  refine volume_le_of_owners (by linarith) Set.inter_subset_right (fun θ y => y ∈ Y ∧ nsq y ≤ 2 * r * tdot θ y) (fun x hx => hx.1) ?_ ?_
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ i ⟨hi, h1⟩ ⟨-, h2⟩
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [S x hx y hy h i hi h1 h2]
    · rw [abs_of_nonneg (by linarith)]
      linarith [S y hy x hx h i hi h2 h1]
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ i j hij ⟨hi, h1⟩ ⟨hj, h2⟩
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact D x hx y hy h i hi j hj hij h1 h2
    · rw [abs_of_nonneg (by linarith)]
      exact D y hy x hx h j hj i hi (Ne.symm hij) h2 h1
theorem volume_good_ge (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) {r : ℝ} (hr : 0 < r)
    (hr3 : r ^ 2 ≤ 1 / 3) : ENNReal.ofReal (π - 6 * psi r) ≤ volume (Set.Ioo (-π) 0 \ bad Y r) := by
  have hψ := psi_nonneg r
  have b := volume_bad_le hY1 hY2 hr hr3
  have h1 : volume (Set.Ioo (-π) 0) ≤ volume (Set.Ioo (-π) 0 \ bad Y r) + ENNReal.ofReal (6 * psi r) := by
    have hsub : Set.Ioo (-π) 0 ⊆ (Set.Ioo (-π) 0 \ bad Y r) ∪ ((bad Y r ∩ Set.Icc (-π) (-π + π / 3)) ∪
        ((bad Y r ∩ Set.Icc (-π + π / 3) (-π + π / 3 + π / 3)) ∪ (bad Y r ∩ Set.Icc (-(π / 3)) (-(π / 3) + π / 3)))) := by
      intro x hx
      by_cases hb : x ∈ bad Y r
      · right
        rcases le_total x (-π + π / 3) with h | h
        · exact Or.inl ⟨hb, hx.1.le, h⟩
        rcases le_total x (-(π / 3)) with h' | h'
        · exact Or.inr (Or.inl ⟨hb, h, by linarith⟩)
        · exact Or.inr (Or.inr ⟨hb, h', by linarith [hx.2]⟩)
      · exact Or.inl ⟨hx, hb⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measure_union_le _ _).trans ((add_le_add (b _) ((measure_union_le _ _).trans (add_le_add (b _) (b _)))).trans ?_)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [Real.volume_Ioo, zero_sub, neg_neg] at h1
  rw [ENNReal.ofReal_sub _ (by linarith)]
  exact tsub_le_iff_right.2 h1
theorem psi_of_le_half {r : ℝ} (hr : 0 < r) (h : r ≤ 1 / 2) : psi r = 0 := by
  rw [psi, Real.arccos_eq_zero, one_le_inv₀ (by positivity)]
  linarith
theorem hasDerivAt_prim {r : ℝ} (hr : 1 / 2 < r) :
    HasDerivAt (fun r => r ^ 2 * (π - 6 * psi r) / 2 + 3 * √(4 * r ^ 2 - 1) / 4) (r * (π - 6 * psi r)) r := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < 4 * r ^ 2 - 1 := by nlinarith
  have hsq : 0 < √(4 * r ^ 2 - 1) := Real.sqrt_pos.2 hq
  have hi1 : (2 * r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hi0 : 0 < (2 * r)⁻¹ := by positivity
  have h1 : HasDerivAt (fun r : ℝ => (2 * r)⁻¹) (-2 / (2 * r) ^ 2) r := by
    exact HasDerivAt.inv (c := fun r : ℝ => 2 * r) (c' := 2) (by simpa using (hasDerivAt_id r).const_mul 2) (by positivity)
  have h2 : HasDerivAt psi (-(1 / √(1 - ((2 * r)⁻¹) ^ 2)) * (-2 / (2 * r) ^ 2)) r :=
    (Real.hasDerivAt_arccos (by linarith) hi1.ne).comp r h1
  have h3 : √(1 - ((2 * r)⁻¹) ^ 2) = √(4 * r ^ 2 - 1) / (2 * r) := by
    rw [show 1 - ((2 * r)⁻¹) ^ 2 = (4 * r ^ 2 - 1) / (2 * r) ^ 2 by field_simp; ring, Real.sqrt_div hq.le, Real.sqrt_sq (by positivity)]
  have h4 : HasDerivAt (fun r : ℝ => √(4 * r ^ 2 - 1)) (4 * (2 * r) / (2 * √(4 * r ^ 2 - 1))) r := by
    have h := (((hasDerivAt_pow 2 r).const_mul 4).sub_const 1).sqrt hq.ne'
    simpa using h
  have h5 := (((hasDerivAt_pow 2 r).mul ((h2.const_mul 6).const_sub π)).div_const 2).add ((h4.const_mul 3).div_const 4)
  refine h5.congr_deriv ?_
  rw [h3]
  field_simp
  ring
theorem integral_radius : ∫ r in (1 / 2 : ℝ)..(1 / √3), r * (π - 6 * psi r) = √3 / 4 - π / 8 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle : (1 / 2 : ℝ) ≤ 1 / √3 := by
    apply one_div_le_one_div_of_le h3
    nlinarith
  have hψc : ContinuousOn psi (Set.Icc (1 / 2) (1 / √3)) := by
    refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun x hx => ?_)
    exact (show (0 : ℝ) < 2 * x by linarith [hx.1]).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => r ^ 2 * (π - 6 * psi r) / 2 + 3 * √(4 * r ^ 2 - 1) / 4) hle
    (by fun_prop) (fun r hr => hasDerivAt_prim hr.1)
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; fun_prop))]
  have e1 : psi (1 / √3) = π / 6 := by
    rw [psi, show (2 * (1 / √3))⁻¹ = √3 / 2 by field_simp, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have e2 : psi (1 / 2) = 0 := psi_of_le_half (by norm_num) le_rfl
  have e3 : √(4 * (1 / √3) ^ 2 - 1) = 1 / √3 := by
    rw [show 4 * (1 / √3) ^ 2 - 1 = (1 / √3) ^ 2 by rw [div_pow, h33]; norm_num, Real.sqrt_sq (by positivity)]
  have e4 : √(4 * (1 / 2 : ℝ) ^ 2 - 1) = 0 := by norm_num
  have e5 : 1 / √3 = √3 / 3 := by
    rw [div_eq_div_iff h3.ne' (by norm_num)]
    nlinarith
  simp only [e1, e2, e3, e4]
  rw [e5]
  ring
theorem radius_nonneg {r : ℝ} (hr : 0 < r) (hr3 : r ^ 2 ≤ 1 / 3) : 0 ≤ r * (π - 6 * psi r) :=
  mul_nonneg hr.le (by linarith [psi_le hr hr3])
theorem lintegral_radius : ENNReal.ofReal (√3 / 4) ≤ ∫⁻ r in Set.Ioc 0 (1 / √3), ENNReal.ofReal (r * (π - 6 * psi r)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hπ := Real.pi_pos
  have hle : (1 / 2 : ℝ) ≤ 1 / √3 := by
    apply one_div_le_one_div_of_le h3
    nlinarith
  have hsq : ∀ r : ℝ, 0 < r → r ≤ 1 / √3 → r ^ 2 ≤ 1 / 3 := by
    intro r h0 h1
    calc r ^ 2 ≤ (1 / √3) ^ 2 := pow_le_pow_left₀ h0.le h1 2
      _ = 1 / 3 := by rw [div_pow, h33]; norm_num
  have hψc : ContinuousOn psi (Set.Icc (1 / 2) (1 / √3)) := by
    refine Real.continuous_arccos.comp_continuousOn (ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun x hx => ?_)
    exact (show (0 : ℝ) < 2 * x by linarith [hx.1]).ne'
  have h1 : ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * (π - 6 * psi r)) = ENNReal.ofReal (π / 8) := by
    have e : ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * (π - 6 * psi r)) = ∫⁻ r in Set.Ioc 0 (1 / 2 : ℝ), ENNReal.ofReal (r * π) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [psi_of_le_half hr.1 hr.2, mul_zero, sub_zero]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const, integral_id]
      congr 1
      ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg hr.1.le hπ.le
  have h2 : ∫⁻ r in Set.Ioc (1 / 2) (1 / √3), ENNReal.ofReal (r * (π - 6 * psi r)) = ENNReal.ofReal (√3 / 4 - π / 8) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hle, integral_radius]
    · exact (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h0 : 0 < r := by linarith [hr.1]
      exact radius_nonneg h0 (hsq r h0 hr.2)
  have hpos : 0 ≤ √3 / 4 - π / 8 := by
    rw [← integral_radius]
    refine intervalIntegral.integral_nonneg hle fun r hr => ?_
    have h0 : 0 < r := by linarith [hr.1]
    exact radius_nonneg h0 (hsq r h0 hr.2)
  rw [← Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 1 / 2 by norm_num) hle, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), h1, h2,
    ← ENNReal.ofReal_add (by positivity) hpos]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem volume_halfCell_ge (hY1 : ∀ y ∈ Y, 1 ≤ nsq y) (hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂)) :
    ENNReal.ofReal (√3 / 4) ≤ volume (cellSet Y ∩ {z | z.2 < 0}) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmeas : MeasurableSet (cellSet Y ∩ {z : ℝ × ℝ | z.2 < 0}) := (measurableSet_cellSet Y).inter (measurableSet_lt measurable_snd measurable_const)
  set H := cellSet Y ∩ {z : ℝ × ℝ | z.2 < 0} with hH
  have hmeas2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact (measurable_one.indicator hmeas).comp (by fun_prop)
  have hpolar : volume H = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-π) π,
      ENNReal.ofReal r * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * Real.cos θ, r * Real.sin θ) := by
    rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have e : (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)) =
        fun q : ℝ × ℝ => ENNReal.ofReal q.1 * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := by
      funext p
      rw [polarCoord_symm_apply, smul_eq_mul]
    rw [e, lintegral_prod _ hmeas2.aemeasurable]
  rw [hpolar]
  refine lintegral_radius.trans ((lintegral_mono_ae ?_).trans (lintegral_mono_set (Set.Ioc_subset_Ioi_self)))
  have hne : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 (1 / √3))), r ≠ 1 / √3 := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hr1
  have hr0 : 0 < r := hr.1
  have hlt : r < 1 / √3 := lt_of_le_of_ne hr.2 hr1
  have hr3 : r ^ 2 < 1 / 3 := by
    calc r ^ 2 < (1 / √3) ^ 2 := pow_lt_pow_left₀ hlt hr0.le two_ne_zero
      _ = 1 / 3 := by rw [div_pow, h33]; norm_num
  have hbm : MeasurableSet (bad Y r) := by
    have : bad Y r = ⋃ y ∈ Y, {θ | nsq y ≤ 2 * r * tdot θ y} := by
      ext θ
      simp [bad]
    rw [this]
    exact Finset.measurableSet_biUnion Y fun y _ => measurableSet_le measurable_const (by unfold E99.DensityBound.tdot; fun_prop)
  rw [ENNReal.ofReal_mul hr0.le]
  calc ENNReal.ofReal r * ENNReal.ofReal (π - 6 * psi r) ≤ ENNReal.ofReal r * volume (Set.Ioo (-π) 0 \ bad Y r) :=
        mul_le_mul_right (volume_good_ge hY1 hY2 hr0 hr3.le) _
    _ = ∫⁻ θ in Set.Ioo (-π) 0 \ bad Y r, ENNReal.ofReal r := by rw [setLIntegral_const]
    _ ≤ ∫⁻ θ in Set.Ioo (-π) 0 \ bad Y r, ENNReal.ofReal r * H.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * Real.cos θ, r * Real.sin θ) := by
        refine setLIntegral_mono' (measurableSet_Ioo.diff hbm) fun θ hθ => ?_
        have hin : (r * Real.cos θ, r * Real.sin θ) ∈ H := by
          refine ⟨(mem_cellSet_ray Y r θ).2 ⟨hr3, fun y hy => ?_⟩, ?_⟩
          · by_contra h
            exact hθ.2 ⟨y, hy, not_lt.1 h⟩
          · exact mul_neg_of_pos_of_neg hr0 (Real.sin_neg_of_neg_of_neg_pi_lt hθ.1.2 hθ.1.1)
        rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
    _ ≤ _ := by
        refine lintegral_mono_set ?_
        rintro θ hθ
        exact ⟨hθ.1.1, hθ.1.2.trans Real.pi_pos⟩
end
end E99Hoop.WallPack
end

section -- E99Hoop.Wall.LatSumCell
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
namespace E99Hoop
noncomputable section
namespace LatK
def cu (τ : ℝ) (w : R2d) : ℝ := cross w (e (τ + π / 3)) / (√3 / 2)
def cv (τ : ℝ) (w : R2d) : ℝ := cross (e τ) w / (√3 / 2)
theorem expand (τ : ℝ) (w : R2d) : cu τ w • e τ + cv τ w • e (τ + π / 3) = w := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : cross (e τ) (e (τ + π / 3)) • w = cross w (e (τ + π / 3)) • e τ + cross (e τ) w • e (τ + π / 3) := by
    apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [cross_basis] at h1
  have h4 : w = (√3 / 2)⁻¹ • ((√3 / 2) • w) := (inv_smul_smul₀ (by positivity) _).symm
  rw [h1, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div] at h4
  exact h4.symm
theorem coord_comb (τ a b : ℝ) : cu τ (a • e τ + b • e (τ + π / 3)) = a ∧ cv τ (a • e τ + b • e (τ + π / 3)) = b :=
  lat_coord_unique (expand τ _)
theorem cu_sub (τ : ℝ) (v w : R2d) : cu τ (v - w) = cu τ v - cu τ w := by
  simp only [cu, cross, PiLp.sub_apply]
  ring
theorem cv_sub (τ : ℝ) (v w : R2d) : cv τ (v - w) = cv τ v - cv τ w := by
  simp only [cv, cross, PiLp.sub_apply]
  ring
theorem cu_neg (τ : ℝ) (w : R2d) : cu τ (-w) = -cu τ w := by
  simp only [cu, cross, PiLp.neg_apply]
  ring
theorem cv_neg (τ : ℝ) (w : R2d) : cv τ (-w) = -cv τ w := by
  simp only [cv, cross, PiLp.neg_apply]
  ring
theorem measurable_cu (τ : ℝ) : Measurable (cu τ) := by
  have : Continuous (cu τ) := by unfold cu cross; fun_prop
  exact this.measurable
theorem measurable_cv (τ : ℝ) : Measurable (cv τ) := by
  have : Continuous (cv τ) := by unfold cv cross; fun_prop
  exact this.measurable
def box (τ : ℝ) (I : Set ℝ) : Set R2d := {w | cu τ w ∈ I ∧ cv τ w ∈ I}
theorem measurableSet_box (τ : ℝ) {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet (box τ I) :=
  (measurable_cu τ hI).inter (measurable_cv τ hI)
theorem volume_box (τ : ℝ) {I : Set ℝ} (hI : MeasurableSet I) (h1 : volume I = 1) : volume (box τ I) = ENNReal.ofReal (√3 / 2) := by
  have hbox : box τ I = Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' {v : R2d | v 0 ∈ I ∧ v 1 ∈ I} := by
    ext w
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨!₂[cu τ w, cv τ w], ⟨by simpa using ha, by simpa using hb⟩, ?_⟩
      rw [Erdos99Lean.fanLin_apply]
      simpa using expand τ w
    · rintro ⟨v, ⟨ha, hb⟩, rfl⟩
      rw [Erdos99Lean.fanLin_apply]
      obtain ⟨h2, h3⟩ := coord_comb τ (v 0) (v 1)
      exact ⟨by rw [h2]; exact ha, by rw [h3]; exact hb⟩
  have c0 : Measurable fun z : R2d => z 0 := by fun_prop
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  have hm : MeasurableSet {v : R2d | v 0 ∈ I ∧ v 1 ∈ I} := (c0 hI).inter (c1 hI)
  have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' {v : R2d | v 0 ∈ I ∧ v 1 ∈ I} = I ×ˢ I := by
    ext p
    simp
  have hv : volume {v : R2d | v 0 ∈ I ∧ v 1 ∈ I} = 1 := by
    rw [← mp_coords.measure_preimage hm.nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod, h1, one_mul]
  have hc := cross_basis τ
  rw [cross] at hc
  rw [hbox, Measure.addHaar_image_linearMap, Erdos99Lean.det_fanLin, hv, hc, mul_one, abs_of_nonneg (by positivity)]
def Tile (I : Set ℝ) : Prop := ∀ s : ℝ, ∃ n : ℤ, ∀ m : ℤ, s - m ∈ I ↔ m = n
theorem tile_Ico : Tile (Set.Ico (-(1 / 2)) (1 / 2)) := by
  intro s
  refine ⟨⌊s + 1 / 2⌋, fun m => ?_⟩
  rw [eq_comm, Int.floor_eq_iff, Set.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
theorem tile_Ioc : Tile (Set.Ioc (-(1 / 2)) (1 / 2)) := by
  intro s
  refine ⟨⌈s - 1 / 2⌉, fun m => ?_⟩
  rw [eq_comm, Int.ceil_eq_iff, Set.mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
theorem Tile.exists_site {I : Set ℝ} (hI : Tile I) (τ : ℝ) (o z : R2d) :
    ∃ p ∈ unitLattice τ o, ∀ q ∈ unitLattice τ o, z - q ∈ box τ I ↔ q = p := by
  obtain ⟨n, hn⟩ := hI (cu τ (z - o))
  obtain ⟨m, hm⟩ := hI (cv τ (z - o))
  refine ⟨o + ((n : ℝ) • e τ + (m : ℝ) • e (τ + π / 3)), ⟨n, m, rfl⟩, ?_⟩
  rintro q ⟨a, b, rfl⟩
  have h1 : z - (o + ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3))) = z - o - ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) := by abel
  obtain ⟨h2, h3⟩ := coord_comb τ a b
  rw [h1, box, Set.mem_ofPred_eq, cu_sub, cv_sub, h2, h3, hn, hm]
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    have := lat_coord_unique (add_left_cancel h)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
theorem norm_le_of_mem_box {τ : ℝ} {w : R2d} (h : w ∈ box τ (Set.Icc (-(1 / 2)) (1 / 2))) : ‖w‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h5 := norm_sq_lat τ (cu τ w) (cv τ w)
  rw [expand] at h5
  have h6 : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
    rw [h5]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h6
def PL (τ : ℝ) : Set R2d := box τ (Set.Ico (-(1 / 2)) (1 / 2))
def PR (τ : ℝ) : Set R2d := box τ (Set.Ioc (-(1 / 2)) (1 / 2))
theorem volume_PL (τ : ℝ) : volume (PL τ) = ENNReal.ofReal (√3 / 2) :=
  volume_box τ measurableSet_Ico (by rw [Real.volume_Ico]; norm_num)
theorem volume_PR (τ : ℝ) : volume (PR τ) = ENNReal.ofReal (√3 / 2) :=
  volume_box τ measurableSet_Ioc (by rw [Real.volume_Ioc]; norm_num)
theorem neg_mem_PL {τ : ℝ} {w : R2d} : -w ∈ PL τ ↔ w ∈ PR τ := by
  simp only [PL, PR, box, Set.mem_ofPred_eq, cu_neg, cv_neg, Set.mem_Ico, Set.mem_Ioc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem neg_mem_PR {τ : ℝ} {w : R2d} : -w ∈ PR τ ↔ w ∈ PL τ := by rw [← neg_mem_PL, neg_neg]
theorem measurableSet_PL (τ : ℝ) : MeasurableSet (PL τ) := measurableSet_box τ measurableSet_Ico
theorem measurableSet_PR (τ : ℝ) : MeasurableSet (PR τ) := measurableSet_box τ measurableSet_Ioc
def ker (τ : ℝ) (w : R2d) : ℝ := ((PL τ).indicator (fun _ => (1 : ℝ)) w + (PR τ).indicator (fun _ => (1 : ℝ)) w) / 2
open Classical in
theorem ker_apply (τ : ℝ) (w : R2d) : ker τ w = ((if w ∈ PL τ then 1 else 0) + (if w ∈ PR τ then 1 else 0)) / 2 := by
  simp only [ker, Set.indicator_apply]
theorem ker_neg (τ : ℝ) (w : R2d) : ker τ (-w) = ker τ w := by
  classical
  rw [ker_apply, ker_apply, add_comm]
  simp only [neg_mem_PL, neg_mem_PR]
theorem ker_nonneg (τ : ℝ) (w : R2d) : 0 ≤ ker τ w := by
  classical
  rw [ker_apply]
  split_ifs <;> norm_num
theorem ker_le_one (τ : ℝ) (w : R2d) : ker τ w ≤ 1 := by
  classical
  rw [ker_apply]
  split_ifs <;> norm_num
theorem ker_eq_zero {τ : ℝ} {w : R2d} (h : 1 < ‖w‖) : ker τ w = 0 := by
  have h1 : w ∉ PL τ := fun hw => absurd (norm_le_of_mem_box ⟨Set.Ico_subset_Icc_self hw.1, Set.Ico_subset_Icc_self hw.2⟩) (not_le.2 h)
  have h2 : w ∉ PR τ := fun hw => absurd (norm_le_of_mem_box ⟨Set.Ioc_subset_Icc_self hw.1, Set.Ioc_subset_Icc_self hw.2⟩) (not_le.2 h)
  simp [ker, h1, h2]
theorem ker_eq_indicator (τ : ℝ) : ker τ = fun w => ((PL τ).indicator (fun _ => (1 : ℝ)) w + (PR τ).indicator (fun _ => (1 : ℝ)) w) / 2 := by
  rfl
theorem integrable_PL (τ : ℝ) : Integrable ((PL τ).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_PL τ)).2 (integrableOn_const (by rw [volume_PL]; exact ENNReal.ofReal_ne_top))
theorem integrable_PR (τ : ℝ) : Integrable ((PR τ).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_PR τ)).2 (integrableOn_const (by rw [volume_PR]; exact ENNReal.ofReal_ne_top))
theorem integrable_ker (τ : ℝ) : Integrable (ker τ) := by
  rw [ker_eq_indicator]
  exact ((integrable_PL τ).add (integrable_PR τ)).div_const 2
theorem measurable_ker (τ : ℝ) : Measurable (ker τ) := by
  rw [ker_eq_indicator]
  exact ((measurable_const.indicator (measurableSet_PL τ)).add (measurable_const.indicator (measurableSet_PR τ))).div_const 2
theorem integral_ker (τ : ℝ) : ∫ w, ker τ w = √3 / 2 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have h1 : ∫ w, (PL τ).indicator (fun _ => (1 : ℝ)) w = √3 / 2 := by
    rw [integral_indicator (measurableSet_PL τ), setIntegral_const, measureReal_def]
    change (volume (PL τ)).toReal • (1 : ℝ) = _
    rw [volume_PL, ENNReal.toReal_ofReal h3, smul_eq_mul, mul_one]
  have h2 : ∫ w, (PR τ).indicator (fun _ => (1 : ℝ)) w = √3 / 2 := by
    rw [integral_indicator (measurableSet_PR τ), setIntegral_const, measureReal_def]
    change (volume (PR τ)).toReal • (1 : ℝ) = _
    rw [volume_PR, ENNReal.toReal_ofReal h3, smul_eq_mul, mul_one]
  rw [ker_eq_indicator, integral_div, integral_add (integrable_PL τ) (integrable_PR τ), h1, h2]
  ring
open Classical in
theorem ksum_formula (τ : ℝ) (o z : R2d) : ∃ p ∈ unitLattice τ o, ∃ p' ∈ unitLattice τ o, ‖z - p‖ ≤ 1 ∧ ‖z - p'‖ ≤ 1 ∧
    ∀ S : Finset R2d, (∀ q ∈ S, q ∈ unitLattice τ o) →
      ∑ q ∈ S, ker τ (z - q) = ((if p ∈ S then 1 else 0) + (if p' ∈ S then 1 else 0)) / 2 := by
  obtain ⟨p, hp, h1⟩ := tile_Ico.exists_site τ o z
  obtain ⟨p', hp', h2⟩ := tile_Ioc.exists_site τ o z
  have m1 := (h1 p hp).2 rfl
  have m2 := (h2 p' hp').2 rfl
  refine ⟨p, hp, p', hp', norm_le_of_mem_box ⟨Set.Ico_subset_Icc_self m1.1, Set.Ico_subset_Icc_self m1.2⟩,
    norm_le_of_mem_box ⟨Set.Ioc_subset_Icc_self m2.1, Set.Ioc_subset_Icc_self m2.2⟩, fun S hS => ?_⟩
  have h3 : ∀ q ∈ S, ker τ (z - q) = ((if q = p then 1 else 0) + (if q = p' then 1 else 0)) / 2 := by
    intro q hq
    have e1 : z - q ∈ PL τ ↔ q = p := h1 q (hS q hq)
    have e2 : z - q ∈ PR τ ↔ q = p' := h2 q (hS q hq)
    simp only [ker_apply, e1, e2]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
theorem ksum_nonneg (τ : ℝ) (S : Finset R2d) (z : R2d) : 0 ≤ ∑ q ∈ S, ker τ (z - q) := Finset.sum_nonneg fun _ _ => ker_nonneg _ _
theorem ksum_le_one {τ : ℝ} {o : R2d} {S : Finset R2d} (hS : ∀ q ∈ S, q ∈ unitLattice τ o) (z : R2d) : ∑ q ∈ S, ker τ (z - q) ≤ 1 := by
  classical
  obtain ⟨p, -, p', -, -, -, h⟩ := ksum_formula τ o z
  rw [h S hS]
  split_ifs <;> norm_num
theorem ksum_eq_one {τ : ℝ} {o : R2d} {S : Finset R2d} (hS : ∀ q ∈ S, q ∈ unitLattice τ o) {z : R2d}
    (hz : ∀ q ∈ unitLattice τ o, ‖z - q‖ ≤ 1 → q ∈ S) : ∑ q ∈ S, ker τ (z - q) = 1 := by
  classical
  obtain ⟨p, hp, p', hp', h1, h2, h⟩ := ksum_formula τ o z
  rw [h S hS, if_pos (hz p hp h1), if_pos (hz p' hp' h2)]
  norm_num
theorem ksum_eq_zero {τ : ℝ} {S : Finset R2d} {z : R2d} (hz : ∀ q ∈ S, 1 < ‖z - q‖) : ∑ q ∈ S, ker τ (z - q) = 0 :=
  Finset.sum_eq_zero fun q hq => ker_eq_zero (hz q hq)
theorem abs_coord_le (w : R2d) : |w 0| ≤ ‖w‖ ∧ |w 1| ≤ ‖w‖ := by
  have h := norm_sq_eq w
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 1)]) (norm_nonneg _), abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0)]) (norm_nonneg _)⟩
theorem integrable_ker_mul (τ : ℝ) {g : R2d → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ w, ‖w‖ ≤ 1 → |g w| ≤ c) : Integrable fun w => ker τ w * g w := by
  refine ((integrable_ker τ).mul_const c).mono' ((measurable_ker τ).mul hg).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _)]
  rcases le_or_gt ‖w‖ 1 with h | h
  · exact mul_le_mul_of_nonneg_left (hc w h) (ker_nonneg _ _)
  · rw [ker_eq_zero h, zero_mul, zero_mul]
theorem integral_ker_height (τ a : ℝ) : ∫ w, ker τ w * (a * w 1) = 0 := by
  have h := integral_neg_eq_self (fun w : R2d => ker τ w * (a * w 1)) volume
  have h2 : (fun w : R2d => ker τ (-w) * (a * (-w) 1)) = fun w => -(ker τ w * (a * w 1)) := by
    funext w
    rw [ker_neg, PiLp.neg_apply]
    ring
  rw [h2, integral_neg] at h
  linarith
theorem abs_mean_sub_le (τ : ℝ) {φ : ℝ → ℝ} {L : ℝ} (hφ : Continuous φ) (hL : ∀ y z, |φ y - φ z| ≤ L * |y - z|) (hL0 : 0 ≤ L) (y : ℝ) :
    |√3 / 2 * φ y - ∫ w, ker τ w * φ (y + w 1)| ≤ √3 / 2 * L := by
  have c1 : Continuous fun z : R2d => z 1 := by fun_prop
  have hd : ∀ w : R2d, ‖w‖ ≤ 1 → |φ (y + w 1) - φ y| ≤ L := fun w hw => by
    refine (hL _ _).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_of_le_one_right hL0 ((abs_coord_le w).2.trans hw)
  have hm : Measurable fun w : R2d => φ (y + w 1) := (hφ.comp (continuous_const.add c1)).measurable
  have i1 : Integrable fun w => ker τ w * (φ (y + w 1) - φ y) := integrable_ker_mul τ (hm.sub_const _) hd
  have h1 : ∫ w, ker τ w * φ (y + w 1) = √3 / 2 * φ y + ∫ w, ker τ w * (φ (y + w 1) - φ y) := by
    rw [← integral_ker τ, ← integral_mul_const, ← integral_add ((integrable_ker τ).mul_const _) i1]
    congr 1
    funext w
    ring
  rw [h1, sub_add_cancel_left, abs_neg, ← integral_ker τ, ← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_ker τ).mul_const L) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _)]
  rcases le_or_gt ‖w‖ 1 with h | h
  · exact mul_le_mul_of_nonneg_left (hd w h) (ker_nonneg _ _)
  · rw [ker_eq_zero h, zero_mul, zero_mul]
theorem mean_eq (τ : ℝ) {φ : ℝ → ℝ} {y a b : ℝ} (h : ∀ z, |z - y| ≤ 2 → φ z = a * z + b) :
    ∫ w, ker τ w * φ (y + w 1) = √3 / 2 * φ y := by
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  have i1 : Integrable fun w : R2d => ker τ w * (a * w 1) :=
    integrable_ker_mul τ (c1.const_mul a) (c := |a|) fun w hw => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((abs_coord_le w).2.trans hw)
  have h1 : (fun w : R2d => ker τ w * φ (y + w 1)) = fun w => ker τ w * φ y + ker τ w * (a * w 1) := by
    funext w
    rcases le_or_gt ‖w‖ 1 with hw | hw
    · have h2 := (abs_coord_le w).2.trans hw
      rw [h (y + w 1) (by rw [add_sub_cancel_left]; linarith), h y (by simp)]
      ring
    · rw [ker_eq_zero hw]
      ring
  rw [h1, integral_add ((integrable_ker τ).mul_const _) i1, integral_ker_height, integral_mul_const, integral_ker, add_zero]
end LatK
end
end E99Hoop
end

section -- E99Hoop.Wall.Near30Ramp
open Real
namespace E99Hoop.Near30
noncomputable section
theorem ramp_mid {T K d : ℝ} (hK : 0 < K) (h1 : T ≤ d) (h2 : d ≤ T + K) : ramp T K d = (T + K - d) / K := by
  have h3 : (T + K - d) / K ≤ 1 := by
    rw [div_le_one hK]
    linarith
  have h4 : 0 ≤ (T + K - d) / K := div_nonneg (by linarith) hK.le
  rw [ramp, min_eq_right h3, max_eq_right h4]
theorem ramp_anti {T K d d' : ℝ} (hK : 0 < K) (h : d ≤ d') : ramp T K d' ≤ ramp T K d := by
  unfold ramp
  gcongr
def pLo (T K d : ℝ) : ℝ :=
  if d ≤ T then 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) else if d ≤ T + K then ((T + K - d) ^ 2 + (T + K - d) / 2) / K else 0
def pUp (T K d : ℝ) : ℝ :=
  if d ≤ T then 2 * (T - d) + K + 1 / 2 + 1 / (16 * K) else if d ≤ T + K then ((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K) else 0
theorem pLo_step {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : pLo T K d - pLo T K (d + 1 / 2) ≤ ramp T K d := by
  have hK0 : 0 < K := by linarith
  unfold pLo
  by_cases h1 : d + 1 / 2 ≤ T
  · rw [if_pos (by linarith), if_pos h1, ramp_eq_one hK0 (by linarith)]
    linarith
  by_cases h2 : d ≤ T
  · rw [if_pos h2, if_neg h1, if_pos (by linarith), ramp_eq_one hK0 h2]
    have e1 : 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) - ((T + K - (d + 1 / 2)) ^ 2 + (T + K - (d + 1 / 2)) / 2) / K =
        1 - (T - d - 1 / 4) ^ 2 / K := by
      field_simp
      ring
    rw [e1]
    have : 0 ≤ (T - d - 1 / 4) ^ 2 / K := by positivity
    linarith
  rw [if_neg h2, if_neg h1]
  by_cases h3 : d + 1 / 2 ≤ T + K
  · rw [if_pos (by linarith), if_pos h3, ramp_mid hK0 (by linarith) (by linarith), ← sub_div]
    refine div_le_div_of_nonneg_right (le_of_eq ?_) hK0.le
    ring
  by_cases h4 : d ≤ T + K
  · rw [if_pos h4, if_neg h3, ramp_mid hK0 (by linarith) h4, sub_zero]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    nlinarith
  · rw [if_neg h4, if_neg h3, sub_zero]
    exact ramp_nonneg _ _ _
theorem pUp_step {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : ramp T K d ≤ pUp T K d - pUp T K (d + 1 / 2) := by
  have hK0 : 0 < K := by linarith
  unfold pUp
  by_cases h1 : d + 1 / 2 ≤ T
  · rw [if_pos (by linarith), if_pos h1, ramp_eq_one hK0 (by linarith)]
    linarith
  by_cases h2 : d ≤ T
  · rw [if_pos h2, if_neg h1, if_pos (by linarith), ramp_eq_one hK0 h2]
    have e1 : 2 * (T - d) + K + 1 / 2 + 1 / (16 * K) - (((T + K - (d + 1 / 2)) ^ 2 + (T + K - (d + 1 / 2)) / 2) / K + 1 / (16 * K)) =
        1 + (T - d) * (1 / 2 - (T - d)) / K := by
      field_simp
      ring
    rw [e1]
    have : 0 ≤ (T - d) * (1 / 2 - (T - d)) / K := div_nonneg (mul_nonneg (by linarith) (by linarith)) hK0.le
    linarith
  rw [if_neg h2, if_neg h1]
  by_cases h3 : d + 1 / 2 ≤ T + K
  · rw [if_pos (by linarith), if_pos h3, ramp_mid hK0 (by linarith) (by linarith), add_sub_add_right_eq_sub, ← sub_div]
    refine div_le_div_of_nonneg_right (le_of_eq ?_) hK0.le
    ring
  by_cases h4 : d ≤ T + K
  · rw [if_pos h4, if_neg h3, ramp_mid hK0 (by linarith) h4, sub_zero]
    have e1 : ((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K) - (T + K - d) / K = (T + K - d - 1 / 4) ^ 2 / K := by
      field_simp
      ring
    have : 0 ≤ (T + K - d - 1 / 4) ^ 2 / K := by positivity
    linarith
  · rw [if_neg h4, if_neg h3, sub_zero, ramp_eq_zero hK0 (by linarith)]
theorem pUp_nonneg {T K : ℝ} (hK : 1 ≤ K) (d : ℝ) : 0 ≤ pUp T K d := by
  have hK0 : 0 < K := by linarith
  have h0 : 0 < 1 / (16 * K) := by positivity
  unfold pUp
  split_ifs with h1 h2
  · linarith
  · have : 0 ≤ ((T + K - d) ^ 2 + (T + K - d) / 2) / K := div_nonneg (by nlinarith) hK0.le
    linarith
  · exact le_rfl
theorem sum_ramp_ge {T K d : ℝ} (hK : 1 ≤ K) (hd : d ≤ T) {I : ℕ} (hI : 2 * (T + K - d) < I) :
    2 * (T - d) + K + 1 / 2 - 1 / (16 * K) ≤ ∑ i ∈ Finset.range I, ramp T K (d + i / 2) := by
  have h1 : ∀ n : ℕ, pLo T K d - pLo T K (d + n / 2) ≤ ∑ i ∈ Finset.range n, ramp T K (d + i / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := pLo_step (T := T) hK (d + n / 2)
      rw [show d + (n : ℝ) / 2 + 1 / 2 = d + ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h2
      linarith
  have h2 := h1 I
  have h3 : pLo T K (d + I / 2) = 0 := by
    unfold pLo
    rw [if_neg (by linarith), if_neg (by linarith)]
  have h4 : pLo T K d = 2 * (T - d) + K + 1 / 2 - 1 / (16 * K) := by
    unfold pLo
    rw [if_pos hd]
  linarith
theorem sum_ramp_le {T K d : ℝ} (hK : 1 ≤ K) (hT : 0 ≤ T) (hd0 : 0 ≤ d) (hd : d ≤ T + K) (I : ℕ) :
    ∑ i ∈ Finset.range I, ramp T K (d + i / 2) ≤ 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K := by
  have hK0 : 0 < K := by linarith
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, ramp T K (d + i / 2) ≤ pUp T K d - pUp T K (d + n / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := pUp_step (T := T) hK (d + n / 2)
      rw [show d + (n : ℝ) / 2 + 1 / 2 = d + ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h2
      linarith
  have h2 := h1 I
  have h3 := pUp_nonneg (T := T) hK (d + I / 2)
  have h4 : pUp T K d ≤ 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K := by
    unfold pUp
    split_ifs with h5
    · have : 1 / (16 * K) ≤ (1 + d ^ 2) / K := by
        rw [div_le_div_iff₀ (by positivity) hK0]
        nlinarith [sq_nonneg d]
      linarith
    · have e1 : 2 * (T - d) + K + 1 / 2 + (1 + d ^ 2) / K - (((T + K - d) ^ 2 + (T + K - d) / 2) / K + 1 / (16 * K)) =
          (15 / 16 + d ^ 2 - (d - T) ^ 2 + (d - T) / 2) / K := by
        field_simp
        ring
      have : 0 ≤ (15 / 16 + d ^ 2 - (d - T) ^ 2 + (d - T) / 2) / K := div_nonneg (by nlinarith) hK0.le
      linarith
  linarith
end
end E99Hoop.Near30
end

section -- E99Hoop.Wall.Statements
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def latStretch (τ : ℝ) (o : R2d) (s N : ℝ) : Set R2d := {p ∈ unitLattice τ o | s ≤ p 0 ∧ p 0 < s + N}
def LatSum : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : R2d) (φ : ℝ → ℝ) (L A B : ℝ) (kinks : Finset ℝ) (s N : ℝ), 0 ≤ L → A ≤ B → 0 ≤ N →
    (∀ y z, |φ y - φ z| ≤ L * |y - z|) → (∀ y, |φ y| ≤ 1) → (∀ y, y ∉ Set.Icc A B → φ y = 0) →
    (∀ y, (∀ k ∈ kinks, 2 < |y - k|) → ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → φ z = a * z + b) →
    |√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y| ≤ C * (L * kinks.card * (N + 1) + (B - A + 1))
def StretchChange : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (o : R2d) (X : Set R2d) (T₀ T K T' K' s N : ℝ), IsWallBelow (unitLattice τ o) X T₀ → 0 ≤ T₀ → T₀ ≤ T → T₀ ≤ T' → 1 ≤ K → 1 ≤ K' →
    0 ≤ N → |stretchCost X T K s N - stretchCost X T' K' s N| ≤ C * (N * (1 / K + 1 / K') + (T + K + T' + K' + 1))
def depthSites (τ : ℝ) (o : R2d) (s N lo hi : ℝ) : Set R2d := {p ∈ latStretch τ o s N | lo < -p 1 ∧ -p 1 ≤ hi}
def Equidist : Prop :=
  ∀ τ : ℝ, GoodTilt τ → ∀ lo hi : ℝ, lo ≤ hi → ∀ ε > 0, ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ (o : R2d) (s : ℝ),
    |√3 / 2 * ((depthSites τ o s N lo hi).ncard : ℝ) - (hi - lo) * N| ≤ ε * N
def site0 (c : ℤ × ℤ) : R2d := (c.1 : ℝ) • e 0 + (c.2 : ℝ) • e (0 + π / 3)
def ht (τ : ℝ) (v : R2d) : ℝ := v 0 * Real.sin τ + v 1 * Real.cos τ
theorem rot_one (τ : ℝ) (v : R2d) : (rot τ v) 1 = ht τ v := by
  simp only [rot, ht, PiLp.add_apply, PiLp.smul_apply, J_one_coord, smul_eq_mul]
  ring
structure Tmpl where
  Z : Finset (ℤ × ℤ)
  A : Finset R2d
  lo : ℝ
  hi : ℝ
def Tmpl.gain (t : Tmpl) : ℝ := (t.A.card : ℝ) - t.Z.card
structure ListValid {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Prop where
  sep : ∀ i, Sep ((W i).A : Set R2d)
  lo_nonneg : ∀ i, 0 ≤ (W i).lo
  lo_le : ∀ i, (W i).lo ≤ (W i).hi
  low : ∀ i, ∀ a ∈ (W i).A, ht τ a ≤ (W i).lo
  high : ∀ i, ∀ a ∈ (W i).A, ∀ c : ℤ × ℤ, c ∉ (W i).Z → dist a (site0 c) < 1 → (W i).hi ≤ ht τ (site0 c)
  apart : ∀ i i', ∀ c : ℤ × ℤ, (i = i' → c ≠ 0) → ∀ a ∈ (W i).A, ∀ a' ∈ (W i').A, dist (a - a') (site0 c) < 1 →
    (W i).hi - ht τ (site0 c) ≤ (W i').lo ∨ (W i').hi ≤ (W i).lo - ht τ (site0 c)
def ListBound : Prop :=
  ∀ (n : ℕ) (τ : ℝ) (W : Fin n → Tmpl), GoodTilt τ → ListValid τ W →
    √3 / 4 - ∑ i, (W i).gain * ((W i).hi - (W i).lo) ∈ wallCosts τ
def RepeatWall : Prop :=
  ∀ τ₀ : ℝ, GoodTilt τ₀ → ∃ C : ℝ, ∀ ε > 0, ∃ S : ℝ, 0 ≤ S ∧ ∀ (T K N c : ℝ) (o : R2d) (X : Set R2d), 0 ≤ T → 10 ≤ K → 1 ≤ N → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ p : R2d, 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ₀ o)) → stretchCost X T K 0 N ≤ c * N →
    ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → ∃ c' ∈ wallCosts τ, c' ≤ c + ε + C / K + S * (T + K + 1) / N
theorem w_le_of_mem (hb : WallPacking) {τ c : ℝ} (h : c ∈ wallCosts τ) : w τ ≤ c := csInf_le (hb.bddBelow τ) h
end
end E99Hoop
end

section -- E99Hoop.Poly.RoundOpt
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
theorem bonnesenRHull_holds : Erdos99Lean.BonnesenRHull :=
  Erdos99Lean.bonnesenRHull_of_solid (Erdos99Lean.bonnesenRSolid_of_centred
    (Erdos99Lean.bonnesenRCentred_of_supportArea
      (Erdos99Lean.supportAreaBound_of_interior Erdos99Lean.supportAreaInterior_holds)))
theorem smallDisk_of_isOptimal {n : ℕ} {A : Finset R2d} (hA : Erdos99Lean.IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    SmallDisk A := hA.s0a_hull_pos_bon_R bonnesenRHull_holds hD
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d}
theorem Hoop.exists_roundAt_opt (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    ∃ o, RoundAt A o := h.exists_roundAt (smallDisk_of_isOptimal hA (by linarith)) hD
theorem Hoop.round_hoop_opt (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    ∃ o, RoundAt A o ∧
      (∀ i, |dist (v i) o - Metric.diam (A : Set R2d) / 2| ≤ 11 / 10 * √(Metric.diam (A : Set R2d))) ∧
      ∀ i, (1 - 22 / 5 / √(Metric.diam (A : Set R2d))) * ‖midpoint ℝ (v i) (v (i + 1)) - o‖ ≤
        inner ℝ (-J (v (i + 1) - v i)) (midpoint ℝ (v i) (v (i + 1)) - o) :=
  h.round_hoop (smallDisk_of_isOptimal hA (by linarith)) hD
end E99Hoop
end

section -- E99Hoop.SecOne.HullRound
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsOptimal IsLexMinimalOptimum diamPoints hullCentre
  hullRadius)
namespace E99Hoop.SecOne
theorem bonnesenRHull_holds : Erdos99Lean.BonnesenRHull :=
  Erdos99Lean.bonnesenRHull_of_solid (Erdos99Lean.bonnesenRSolid_of_supportArea
    (Erdos99Lean.supportAreaBound_of_interior Erdos99Lean.supportAreaInterior_holds))
theorem dist_centre_le {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d))
    {x : R2d} (hx : x ∈ A) :
    dist x (hullCentre A) ≤ Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  obtain ⟨-, -, -, -, hsub, hball⟩ := Erdos99Lean.hull_facts (Erdos99Lean.nonempty_of_diam_pos hD)
  have h1 := Metric.mem_closedBall.1 (hball (hsub (Finset.mem_coe.2 hx)))
  have h2 := hA.s0a_hull_pos_bon_R bonnesenRHull_holds hD
  linarith
theorem two_div_sqrt_three_le {D : ℝ} (hD : 0 ≤ D) : 2 * D / Real.sqrt 3 ≤ 6 / 5 * D := by
  have hs : (5 : ℝ) / 3 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith
theorem closedBall_subset_of_support {A : Finset R2d} {o : R2d} {r : ℝ}
    (h : ∀ ν : R2d, ‖ν‖ = 1 → ∃ x ∈ A, r ≤ inner ℝ (x - o) ν) :
    Metric.closedBall o r ⊆ convexHull ℝ (A : Set R2d) := by
  intro p hp
  by_contra hcon
  have hcl : IsClosed (convexHull ℝ (A : Set R2d)) := (A.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hcon
  set m : R2d := (InnerProductSpace.toDual ℝ R2d).symm f with hm
  have hfm : ∀ y : R2d, f y = inner ℝ y m := by
    intro y
    rw [real_inner_comm, hm, InnerProductSpace.toDual_symm_apply]
  have hr : ‖p - o‖ ≤ r := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.1 hp
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨x, hx, -⟩ := h (e 0) (norm_e 0)
    have h1 := hf x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    rw [hfm, h0, inner_zero_right] at h1
    rw [hfm, h0, inner_zero_right] at hu
    linarith
  have hn : 0 < ‖m‖ := norm_pos_iff.2 hm0
  obtain ⟨x, hx, hxr⟩ := h (‖m‖⁻¹ • m) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hn] at hxr
  have h1 := hf x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
  have h2 := real_inner_le_norm (p - o) m
  have h3 : ‖p - o‖ * ‖m‖ ≤ r * ‖m‖ := mul_le_mul_of_nonneg_right hr hn.le
  rw [hfm] at h1 hu
  rw [inner_sub_left] at hxr h2
  linarith
theorem not_collinear_of_support {A : Finset R2d} {o : R2d} {r : ℝ} (hr : 0 < r)
    (h : ∀ ν : R2d, ‖ν‖ = 1 → ∃ x ∈ A, r ≤ inner ℝ (x - o) ν) : ¬ Collinear ℝ (A : Set R2d) := by
  intro hc
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) (A : Set R2d)).1 hc
  obtain ⟨ν, hν, hvν⟩ : ∃ ν : R2d, ‖ν‖ = 1 ∧ inner ℝ v ν = 0 := by
    by_cases h0 : v = 0
    · exact ⟨e 0, norm_e 0, by rw [h0, inner_zero_left]⟩
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖v‖⁻¹ • J v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, norm_J, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_right, inner_eq, J_zero_coord, J_one_coord]
        ring
  have hconst : ∀ x ∈ A, inner ℝ (x - o) ν = inner ℝ (p - o) ν := by
    intro x hx
    obtain ⟨t, ht⟩ := hv x (Finset.mem_coe.2 hx)
    have : x - o = t • v + (p - o) := by
      rw [ht, vadd_eq_add]
      abel
    rw [this, inner_add_left, real_inner_smul_left, hvν, mul_zero, zero_add]
  obtain ⟨x, hx, h1⟩ := h ν hν
  obtain ⟨y, hy, h2⟩ := h (-ν) (by rw [norm_neg, hν])
  rw [hconst x hx] at h1
  rw [inner_neg_right, hconst y hy] at h2
  linarith
theorem support_ge {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hD : 750 ≤ δ ^ 3 * Metric.diam (A : Set R2d)) {ν : R2d} (hν : ‖ν‖ = 1) :
    ∃ x ∈ A, Metric.diam (A : Set R2d) / 2 - δ * Metric.diam (A : Set R2d) ≤ inner ℝ (x - hullCentre A) ν := by
  set D := Metric.diam (A : Set R2d) with hDdef
  have hδ3 : 0 < δ ^ 3 := by positivity
  have hD0 : 0 < D := by
    by_contra hc
    push Not at hc
    nlinarith
  have hδ31 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
  have hD1 : 750 ≤ D := by nlinarith
  have hs : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
  set η := δ * Real.sqrt δ / 25 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : (η * D) ^ 2 = δ ^ 3 * D * D / 625 := by
    rw [hη]
    linear_combination (δ ^ 2 * D ^ 2 / 625) * hs
  have hη3 : 6 / 5 * D ≤ (η * D) ^ 2 := by
    rw [hη2]
    nlinarith
  have hηD : 1 ≤ η * D := by
    by_contra hc
    push Not at hc
    have h0 : 0 < η * D := by positivity
    nlinarith
  have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ η * D :=
    Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans hη3⟩
  have hlat : Real.pi * D ^ 2 / 4 ≤ A.card * (Real.sqrt 3 / 2) + 0 := by
    have h1 := pow_le_pow_left₀ hD0.le hA.diam_le_sharp 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ Real.pi_pos] at h1
    rw [hA.1]
    linarith
  exact Erdos99.exists_support_ge_sharp (X := A) (fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq) hν hD0 hδ0 hδ1
    (le_of_eq hη) hηD (by positivity) hlat
    (fun x hx => (dist_centre_le hA hD0 hx).trans (by linarith))
theorem inConvexPosition_hullVertices (A : Finset R2d) : InConvexPosition (Erdos99.hullVertices A) := by
  intro x hx
  rw [Erdos99.convexHull_hullVertices]
  exact Erdos99.extreme_of_mem_hullVertices hx
theorem nearRound_of_optimal {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200)
    (hD : 750 ≤ δ ^ 3 * Metric.diam (A : Set R2d)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set R2d) / 2)
      (δ * Metric.diam (A : Set R2d)) := by
  have hsup := fun (ν : R2d) (hν : ‖ν‖ = 1) => support_ge hA hδ0 (by linarith) hD hν
  set D := Metric.diam (A : Set R2d) with hDdef
  have hδ3 : 0 < δ ^ 3 := by positivity
  have hD0 : 0 < D := by
    by_contra hc
    push Not at hc
    nlinarith
  have hr : 0 < D / 2 - δ * D := by nlinarith
  refine ⟨inConvexPosition_hullVertices A, Erdos99.three_le_card_hullVertices (not_collinear_of_support hr hsup),
    by positivity, by nlinarith, by positivity, ?_, ?_⟩
  · rw [Erdos99.convexHull_hullVertices]
    exact closedBall_subset_of_support hsup
  · intro x hx
    refine (dist_centre_le hA hD0 (Erdos99.mem_of_mem_hullVertices hx)).trans ?_
    have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ δ * D := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans ?_⟩
      have h1 : δ ^ 3 * D ≤ δ ^ 2 * D := by
        have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
        exact mul_le_mul_of_nonneg_right this hD0.le
      nlinarith
    linarith
theorem NearRound.mono {X : Finset R2d} {o : R2d} {R δ δ' : ℝ} (h : NearRound X o R δ) (h1 : δ ≤ δ') (h2 : 100 * δ' ≤ R) :
    NearRound X o R δ' :=
  ⟨h.conv, h.three, h.nonneg.trans h1, h2, h.pos,
    (Metric.closedBall_subset_closedBall (by linarith)).trans h.inner, fun x hx => (h.outer x hx).trans (by linarith)⟩
theorem nearRound_rpow {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) (hD : 8 * 10 ^ 9 ≤ Metric.diam (A : Set R2d)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set R2d) / 2)
      (10 * Metric.diam (A : Set R2d) ^ ((2 : ℝ) / 3)) := by
  set D := Metric.diam (A : Set R2d) with hDdef
  have hD0 : 0 < D := by linarith
  set t := D ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hD0 _
  have ht3 : t ^ 3 = D := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    norm_num
  have ht2 : D ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    norm_num
  have h2000 : 2000 ≤ t := by
    by_contra hc
    push Not at hc
    have : t ^ 3 < 2000 ^ 3 := pow_lt_pow_left₀ hc ht0.le (by norm_num)
    rw [ht3] at this
    linarith
  have h := nearRound_of_optimal hA (δ := 10 / t) (by positivity)
    (by rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith)
    (by
      rw [← hDdef, ← ht3]
      have : (10 / t) ^ 3 * t ^ 3 = 1000 := by
        field_simp
        norm_num
      rw [this]
      norm_num)
  have e : 10 / t * D = 10 * D ^ ((2 : ℝ) / 3) := by
    rw [ht2, ← ht3]
    field_simp
  rw [← hDdef, e] at h
  exact h
theorem norm_partner_le {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD : 100 ≤ κ ^ 4 * Metric.diam (A : Set R2d)) {v w : R2d} (hv : v ∈ A) (hw : w ∈ A)
    (hvw : dist v w = Metric.diam (A : Set R2d)) :
    ‖(v - hullCentre A) + (w - hullCentre A)‖ ≤ κ * Metric.diam (A : Set R2d) := by
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set R2d) := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1 := dist_centre_le hA hD0 hv
  have h2 := dist_centre_le hA hD0 hw
  set D := Metric.diam (A : Set R2d) with hDdef
  set o := hullCentre A
  set M := Real.sqrt (2 * D / Real.sqrt 3) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 ≤ 6 / 5 * D := by
    rw [hM, Real.sq_sqrt (by positivity)]
    exact two_div_sqrt_three_le hD0.le
  have hκ2 : κ ^ 4 ≤ κ ^ 2 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  have hκD : 100 ≤ κ ^ 2 * D := hD.trans (mul_le_mul_of_nonneg_right hκ2 hD0.le)
  have hM9 : 9 * M ≤ κ ^ 2 * D := by
    have h3 : (9 * M) ^ 2 ≤ (κ ^ 2 * D) ^ 2 := by
      have e : (κ ^ 2 * D) ^ 2 = κ ^ 4 * D * D := by ring
      rw [e]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3
  rw [dist_eq_norm] at h1 h2 hvw
  have hpar := parallelogram_law_with_norm ℝ (v - o) (w - o)
  have e : v - o - (w - o) = v - w := by abel
  rw [e, hvw] at hpar
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 : ‖(v - o) + (w - o)‖ ^ 2 ≤ (κ * D) ^ 2 := by
    have h4 : M * D * 9 ≤ κ ^ 2 * D * D := by nlinarith
    have h5 : 100 * D ≤ κ ^ 2 * D * D := mul_le_mul_of_nonneg_right hκD hD0.le
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
theorem corner_dist {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD : 100 ≤ κ ^ 4 * Metric.diam (A : Set R2d)) {v : R2d} (hv : v ∈ diamPoints A) :
    (1 / 2 - κ) * Metric.diam (A : Set R2d) ≤ dist v (hullCentre A) ∧
      dist v (hullCentre A) ≤ (1 / 2 + κ) * Metric.diam (A : Set R2d) := by
  obtain ⟨hvA, w, hw, hvw⟩ := Finset.mem_filter.1 hv
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set R2d) := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1 := dist_centre_le hA hD0 hvA
  have h2 := dist_centre_le hA hD0 hw
  have h3 := dist_triangle_right v w (hullCentre A)
  set D := Metric.diam (A : Set R2d) with hDdef
  have hκ2 : κ ^ 4 ≤ κ ^ 2 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  have hκD : 100 ≤ κ ^ 2 * D := hD.trans (mul_le_mul_of_nonneg_right hκ2 hD0.le)
  have hM : Real.sqrt (2 * D / Real.sqrt 3) ≤ κ * D :=
    Real.sqrt_le_iff.2 ⟨by positivity, (two_div_sqrt_three_le hD0.le).trans (by nlinarith)⟩
  constructor <;> linarith
theorem norm_sub_J_le {p u : R2d} {τ : ℝ} (hu : ‖u‖ = 1) (hp : 0 < ‖p‖) (hτ : 0 ≤ τ)
    (h1 : |inner ℝ p u| ≤ τ * ‖p‖) (h2 : 0 ≤ cross p u) : ‖u - J (‖p‖⁻¹ • p)‖ ≤ 3 / 2 * τ := by
  set q := ‖p‖⁻¹ • p with hq
  have hqn : ‖q‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have h3 : (inner ℝ q u) ^ 2 ≤ τ ^ 2 := by
    rw [hq, real_inner_smul_left, ← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_eq_div]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).2 h1) 2
  have h4 : 0 ≤ cross q u := by
    rw [hq, cross_smul_left]
    positivity
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by rw [← norm_sq_eq, hqn, one_pow]
  have h5 : cross q u ^ 2 + (inner ℝ q u) ^ 2 = 1 := by
    rw [inner_eq, cross]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * hq2 + hu2
  have h6 : ‖u - J q‖ ^ 2 = 2 - 2 * cross q u := by
    rw [norm_sq_eq, cross]
    simp only [PiLp.sub_apply, J_zero_coord, J_one_coord]
    linear_combination hu2 + hq2
  have h7 : cross q u ≤ 1 := by nlinarith [sq_nonneg (inner ℝ q u)]
  have h8 : ‖u - J q‖ ^ 2 ≤ (3 / 2 * τ) ^ 2 := by
    rw [h6]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h8
theorem inner_partner_nonneg {A : Finset R2d} {v w w' : R2d} (hv : v ∈ A) (hw' : w' ∈ A)
    (hd : dist w w' = Metric.diam (A : Set R2d)) : 0 ≤ inner ℝ (w - w') (w - v) := by
  have h1 : dist v w' ≤ dist w w' := by
    rw [hd]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hw')
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq_eq, norm_sq_eq] at h2
  rw [inner_eq]
  simp only [PiLp.sub_apply] at h2 ⊢
  nlinarith [sq_nonneg (w 0 - v 0), sq_nonneg (w 1 - v 1)]
theorem side_dir_le {A : Finset R2d} {o : R2d} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 8)
    (hD : 0 < Metric.diam (A : Set R2d))
    (hopp : ∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set R2d) →
      ‖(v - o) + (w - o)‖ ≤ κ * Metric.diam (A : Set R2d))
    (hfar : ∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set R2d) ≤ dist v o)
    {v w x : R2d} (hs : IsSide (diamPoints A) v w) (hvw : dist v w ≤ κ * Metric.diam (A : Set R2d))
    (hx : x ∈ segment ℝ v w) : ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ 9 * κ := by
  set D := Metric.diam (A : Set R2d) with hDdef
  obtain ⟨hvA, v', hv', hvd⟩ := Finset.mem_filter.1 hs.1
  obtain ⟨hwA, w', hw', hwd⟩ := Finset.mem_filter.1 hs.2.1
  have hv'F : v' ∈ diamPoints A := Finset.mem_filter.2 ⟨hv', v, hvA, by rw [dist_comm]; exact hvd⟩
  set u := sideDir v w with hu
  have hu1 : ‖u‖ = 1 := norm_sideDir hs.2.2.1
  have hl : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hlu : w - v = dist v w • u := (dist_smul_sideDir hs.2.2.1).symm
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v + t • (w - v) = x := by
    rw [segment_eq_image'] at hx
    exact hx
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu1, one_pow]
  have hv1 : inner ℝ (v - o) u ≤ κ * D / 2 := by
    have h1 := inner_partner_nonneg (v := w) hwA hv' hvd
    have e1 : v - w = (-dist v w) • u := by rw [neg_smul, ← hlu, neg_sub]
    rw [e1, real_inner_smul_right] at h1
    have h2 : inner ℝ (v - v') u ≤ 0 := by nlinarith
    have e2 : v - v' = (2 : ℝ) • (v - o) - ((v - o) + (v' - o)) := by
      rw [two_smul]
      abel
    rw [e2, inner_sub_left, real_inner_smul_left] at h2
    have h3 := real_inner_le_norm ((v - o) + (v' - o)) u
    rw [hu1, mul_one] at h3
    linarith [hopp v hvA v' hv' hvd]
  have hw1 : -(κ * D / 2) ≤ inner ℝ (w - o) u := by
    have h1 := inner_partner_nonneg (v := v) hvA hw' hwd
    rw [hlu, real_inner_smul_right] at h1
    have h2 : 0 ≤ inner ℝ (w - w') u := by
      by_contra hc
      push Not at hc
      nlinarith
    have e2 : w - w' = (2 : ℝ) • (w - o) - ((w - o) + (w' - o)) := by
      rw [two_smul]
      abel
    rw [e2, inner_sub_left, real_inner_smul_left] at h2
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm ((w - o) + (w' - o)) u)
    rw [hu1, mul_one] at h3
    linarith [hopp w hwA w' hw' hwd]
  have hwv : inner ℝ (w - o) u = inner ℝ (v - o) u + dist v w := by
    have e : w - o = (v - o) + dist v w • u := by
      rw [← hlu]
      abel
    rw [e, inner_add_left, real_inner_smul_left, huu, mul_one]
  have hxe : v + t • (w - v) - o = (v - o) + (t * dist v w) • u := by
    rw [mul_smul, ← hlu]
    abel
  have ht1 : 0 ≤ t * dist v w := mul_nonneg ht.1 hl.le
  have ht2 : t * dist v w ≤ dist v w := mul_le_of_le_one_left hl.le ht.2
  set p := v + t • (w - v) - o with hp
  have hpu : inner ℝ p u = inner ℝ (v - o) u + t * dist v w := by
    rw [hxe, inner_add_left, real_inner_smul_left, huu, mul_one]
  have hin : |inner ℝ p u| ≤ 3 / 2 * κ * D := by
    rw [abs_le, hpu]
    constructor <;> linarith
  have hpn : D / 4 ≤ ‖p‖ := by
    have h1 := hfar v hs.1
    rw [dist_eq_norm] at h1
    have e : v - o = p - (t * dist v w) • u := by
      rw [hxe]
      abel
    have h2 := norm_sub_le p ((t * dist v w) • u)
    rw [← e, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg ht1] at h2
    nlinarith
  have hcr : cross p u = cross (v - o) u := by
    rw [hxe, cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero]
  have hc1 : -(κ * D / 2) ≤ cross p u := by
    have h1 : 0 ≤ cross (w - v) (v' - v) := hs.2.2.2 v' hv'F
    rw [hlu, cross_smul_left] at h1
    have h2 : 0 ≤ cross u (v' - v) := by
      by_contra hc
      push Not at hc
      nlinarith
    have e2 : cross u (v' - v) = 2 * cross (v - o) u + inner ℝ ((v - o) + (v' - o)) (-J u) * (-1) := by
      rw [inner_neg_J]
      simp only [cross, PiLp.sub_apply, PiLp.add_apply]
      ring
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm ((v - o) + (v' - o)) (-J u))
    rw [norm_neg, norm_J, hu1, mul_one] at h3
    rw [hcr]
    linarith [hopp v hvA v' hv' hvd]
  have hc2 : 0 ≤ cross p u := by
    by_contra hc
    push Not at hc
    have h1 := norm_sq_split p hu1
    rw [inner_neg_J] at h1
    have h2 : (cross p u) ^ 2 ≤ (κ * D / 2) ^ 2 := by nlinarith
    have h3 : (inner ℝ p u) ^ 2 ≤ (3 / 2 * κ * D) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    have h4 := pow_le_pow_left₀ (by positivity) hpn 2
    have h5 : (κ * D) ^ 2 ≤ (D / 8) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith [sq_pos_of_pos hD]
  have hfin := norm_sub_J_le hu1 (by linarith : 0 < ‖p‖) (by positivity : 0 ≤ 6 * κ)
    (hin.trans (by nlinarith)) hc2
  linarith
theorem round_of_optimal {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200)
    (hD : 750 ≤ κ ^ 4 * Metric.diam (A : Set R2d)) :
    NearRound (Erdos99.hullVertices A) (hullCentre A) (Metric.diam (A : Set R2d) / 2)
        (κ * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set R2d) ≤ dist v (hullCentre A) ∧
        dist v (hullCentre A) ≤ (1 / 2 + κ) * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set R2d) →
        ‖(v - hullCentre A) + (w - hullCentre A)‖ ≤ κ * Metric.diam (A : Set R2d)) ∧
      (∀ v w, IsSide (diamPoints A) v w → dist v w ≤ κ * Metric.diam (A : Set R2d) → ∀ x ∈ segment ℝ v w,
        ‖sideDir v w - J (‖x - hullCentre A‖⁻¹ • (x - hullCentre A))‖ ≤ 9 * κ) := by
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hD0 : 0 < Metric.diam (A : Set R2d) := by
    by_contra hc
    push Not at hc
    nlinarith
  have hκ3 : κ ^ 4 ≤ κ ^ 3 := pow_le_pow_of_le_one hκ0.le (by linarith) (by norm_num)
  have h100 : 100 ≤ κ ^ 4 * Metric.diam (A : Set R2d) := by linarith
  have h1 := fun v (hv : v ∈ diamPoints A) => corner_dist hA hκ0 (by linarith) h100 hv
  have h2 := fun v (hv : v ∈ A) w (hw : w ∈ A) (h : dist v w = Metric.diam (A : Set R2d)) =>
    norm_partner_le hA hκ0 (by linarith) h100 hv hw h
  exact ⟨nearRound_of_optimal hA hκ0 hκ1 (hD.trans (mul_le_mul_of_nonneg_right hκ3 hD0.le)), h1, h2,
    fun v w hs hvw x hx => side_dir_le hκ0.le (by linarith) hD0 h2 (fun v hv => (h1 v hv).1) hs hvw hx⟩
theorem exists_diam_ge (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsOptimal n A → M ≤ Metric.diam (A : Set R2d) := by
  have hD : ∀ᶠ n : ℕ in Filter.atTop, M + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    have hc : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by positivity
    have ht : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt 3 * (n : ℝ) / Real.pi) Filter.atTop Filter.atTop := by
      refine ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).congr (fun n => ?_)
      ring
    exact (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (M + 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hD
  refine ⟨N, fun n hn A hA => ?_⟩
  have h1 := hA.sqrt_sub_two_le_diam
  linarith [hN n hn]
theorem exists_round {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 200) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, IsOptimal n A → ∃ o : R2d,
      NearRound (Erdos99.hullVertices A) o (Metric.diam (A : Set R2d) / 2) (ε * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ diamPoints A, (1 / 2 - ε) * Metric.diam (A : Set R2d) ≤ dist v o ∧
        dist v o ≤ (1 / 2 + ε) * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ A, ∀ w ∈ A, dist v w = Metric.diam (A : Set R2d) →
        ‖(v - o) + (w - o)‖ ≤ ε * Metric.diam (A : Set R2d)) ∧
      (∀ v w, IsSide (diamPoints A) v w → dist v w ≤ c * Metric.diam (A : Set R2d) → ∀ x ∈ segment ℝ v w,
        ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ ε) := by
  have hκ : 0 < ε / 9 := by positivity
  obtain ⟨N, hN⟩ := exists_diam_ge (750 / (ε / 9) ^ 4)
  refine ⟨ε / 9, hκ, N, fun n hn A hA => ⟨hullCentre A, ?_⟩⟩
  have h1 := hN n hn A hA
  rw [div_le_iff₀ (by positivity), mul_comm] at h1
  obtain ⟨a, b, c, d⟩ := round_of_optimal hA hκ (by linarith) h1
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have h2 : ε / 9 * Metric.diam (A : Set R2d) ≤ ε * Metric.diam (A : Set R2d) :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  refine ⟨a.mono h2 (by nlinarith), fun v hv => ⟨?_, ?_⟩, fun v hv w hw h => (c v hv w hw h).trans h2,
    fun v w hs hvw x hx => (d v w hs hvw x hx).trans (by linarith)⟩
  · linarith [(b v hv).1]
  · linarith [(b v hv).2]
theorem sum_ccwSides_dist_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ Real.pi * Metric.diam (X : Set R2d) := by
  rw [sum_ccwSides hX h3]
  refine le_trans (le_of_eq ?_) (Erdos99Lean.cornerPerimeter_le_pi_mul_diam hX h3)
  unfold Erdos99Lean.cornerPerimeter
  exact Finset.sum_congr rfl fun a _ => by rw [dist_comm, dist_eq_norm]
theorem sum_sides_le {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 ≤ Real.pi * Metric.diam (A : Set R2d) := by
  refine (sum_ccwSides_dist_le (inConvexPosition_diamPoints h) (h.three_le_card_diamPoints hn)).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    A.finite_toSet.isBounded) Real.pi_pos.le
theorem card_long_sides_le {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (((ccwSides (diamPoints A)).filter (fun p => ε * Metric.diam (A : Set R2d) < dist p.1 p.2)).card : ℝ) ≤
      Real.pi / ε := by
  have h1 := sum_sides_le h hn
  set D := Metric.diam (A : Set R2d) with hDdef
  set S := (ccwSides (diamPoints A)).filter (fun p => ε * D < dist p.1 p.2) with hS
  have hD0 : 0 < D := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by have := h.three_le_card_diamPoints hn; omega : 0 < (diamPoints A).card)
    have hs := isSide_polySucc (inConvexPosition_diamPoints h) (h.three_le_card_diamPoints hn) hv
    refine lt_of_lt_of_le (dist_pos.2 hs.2.2.1) (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ?_ ?_)
    · exact Finset.mem_coe.2 (Finset.mem_filter.1 hs.1).1
    · exact Finset.mem_coe.2 (Finset.mem_filter.1 hs.2.1).1
  have h2 : (S.card : ℝ) * (ε * D) ≤ ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 := by
    calc (S.card : ℝ) * (ε * D) = ∑ p ∈ S, ε * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, dist p.1 p.2 := Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => dist_nonneg
  rw [le_div_iff₀ hε]
  have h3 : (S.card : ℝ) * ε * D ≤ Real.pi * D := by linarith
  exact le_of_mul_le_mul_right h3 hD0
theorem card_corners_ball_le {X : Finset R2d} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : R2d) {s : ℝ} (hs : 0 ≤ s) :
    ((X.filter (fun x => dist x y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  set Y := X.filter (fun x => dist x y ≤ s) with hY
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hpi := Real.pi_pos
  by_cases h2 : 2 ≤ Y.card
  · have hYc : InConvexPosition Y := fun x hx =>
      inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (Finset.coe_subset.2 hYX))
        ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), hX x (hYX hx)⟩
    have h1 := Erdos99.hullVertices_card_le_pi_mul_diam (X := Y)
      (fun p hp q hq hpq => hsep p (hYX hp) q (hYX hq) hpq) h2
    rw [Erdos99Lean.hullVertices_eq hYc] at h1
    have hd : Metric.diam (Y : Set R2d) ≤ 2 * s := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun p hp q hq => ?_
      have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
      have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      linarith [dist_triangle_right p q y]
    have h3 : Real.pi * Metric.diam (Y : Set R2d) ≤ Real.pi * (2 * s) := mul_le_mul_of_nonneg_left hd hpi.le
    have h4 : (Y.card : ℝ) ≤ Real.pi * Metric.diam (Y : Set R2d) := h1
    linarith
  · have h3 : (Y.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : Y.card ≤ 1)
    have h4 : 0 ≤ 2 * Real.pi * s := by positivity
    linarith
theorem card_sides_ball_le {X : Finset R2d} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : R2d) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides X).filter (fun p => dist p.1 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  refine le_trans ?_ (card_corners_ball_le hX hsep y hs)
  have h : ((ccwSides X).filter (fun p => dist p.1 y ≤ s)).card ≤ (X.filter (fun x => dist x y ≤ s)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_ccwSides.1 h1).1, h2⟩)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      have h3 : p.1 = q.1 := hpq
      rw [← h3] at h2
      exact Prod.ext h3 (h1.succ_unique hX h2)
  exact_mod_cast h
theorem card_sides_ball_le' {X : Finset R2d} (hX : InConvexPosition X)
    (hsep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) (y : R2d) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides X).filter (fun p => dist p.2 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 := by
  refine le_trans ?_ (card_corners_ball_le hX hsep y hs)
  have h : ((ccwSides X).filter (fun p => dist p.2 y ≤ s)).card ≤ (X.filter (fun x => dist x y ≤ s)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_ccwSides.1 h1).2.1, h2⟩)
    · have h1 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      have h2 := mem_ccwSides.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      have h3 : p.2 = q.2 := hpq
      rw [← h3] at h2
      exact Prod.ext (h1.pred_unique hX h2) h3
  exact_mod_cast h
theorem card_sides_diam_ball_le {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (y : R2d) {s : ℝ} (hs : 0 ≤ s) :
    (((ccwSides (diamPoints A)).filter (fun p => dist p.1 y ≤ s)).card : ℝ) ≤ 2 * Real.pi * s + 1 :=
  card_sides_ball_le (inConvexPosition_diamPoints h)
    (fun p hp q hq hpq => lex_sep h p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq) y hs
end E99Hoop.SecOne
end

section -- E99Hoop.Delaunay.Lattice
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
noncomputable section
def lv (θ : ℝ) (i j : ℤ) : R2d := (i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3)
def nn (i j : ℤ) : ℤ := i ^ 2 + i * j + j ^ 2
theorem norm_lv_sq (θ : ℝ) (i j : ℤ) : ‖lv θ i j‖ ^ 2 = (nn i j : ℝ) := by
  rw [lv, norm_sq_lat, nn]
  push_cast
  ring
theorem lv_sub (θ : ℝ) (i j k l : ℤ) : lv θ k l - lv θ i j = lv θ (k - i) (l - j) := by
  simp only [lv]
  push_cast
  module
theorem dist_lv (θ : ℝ) (a : R2d) (i j k l : ℤ) : dist (a + lv θ i j) (a + lv θ k l) ^ 2 = (nn (k - i) (l - j) : ℝ) := by
  rw [dist_comm, dist_add_left, dist_eq_norm, lv_sub, norm_lv_sq]
theorem lv_mem (θ : ℝ) (a : R2d) (i j : ℤ) : a + lv θ i j ∈ unitLattice θ a := ⟨i, j, rfl⟩
theorem lv_turn (θ : ℝ) (i j : ℤ) {α : ℝ} (h : lv θ i j = e α) : lv θ (-j) (i + j) = e (α + π / 3) := by
  have h1 : ∀ β, rot (π / 3) (e β) = e (β + π / 3) := fun β => rot_e _ _
  rw [← h1, ← h, lv, lv, rot_add, rot_smul, rot_smul, h1, h1, e_add_two_pi_div_three]
  push_cast
  module
theorem cross_lv (θ : ℝ) (i j k l : ℤ) : cross (lv θ i j) (lv θ k l) = ((i * l - j * k : ℤ) : ℝ) * (√3 / 2) := by
  have h := cross_e_e θ (θ + π / 3)
  rw [add_sub_cancel_left, Real.sin_pi_div_three] at h
  rw [← h]
  simp only [lv, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring
theorem nn_bound {i j : ℤ} (h : nn i j ≤ 4) : i ∈ Finset.Icc (-2 : ℤ) 2 ∧ j ∈ Finset.Icc (-2 : ℤ) 2 := by
  rw [nn] at h
  have h1 : i ^ 2 < 3 ^ 2 := by nlinarith [sq_nonneg (i + 2 * j)]
  have h2 : j ^ 2 < 3 ^ 2 := by nlinarith [sq_nonneg (j + 2 * i)]
  have h3 := abs_lt_of_sq_lt_sq' h1 (by norm_num)
  have h4 := abs_lt_of_sq_lt_sq' h2 (by norm_num)
  rw [Finset.mem_Icc, Finset.mem_Icc]
  omega
set_option maxRecDepth 100000 in
theorem triples : ∀ i ∈ Finset.Icc (-2 : ℤ) 2, ∀ j ∈ Finset.Icc (-2 : ℤ) 2, ∀ k ∈ Finset.Icc (-2 : ℤ) 2, ∀ l ∈ Finset.Icc (-2 : ℤ) 2,
    1 ≤ nn i j → nn i j ≤ 4 → 1 ≤ nn k l → nn k l ≤ 4 → 1 ≤ nn (k - i) (l - j) → nn (k - i) (l - j) ≤ 4 →
    (nn i j = 4 ∧ i % 2 = 0 ∧ j % 2 = 0) ∨ (nn k l = 4 ∧ k % 2 = 0 ∧ l % 2 = 0) ∨
      (nn (k - i) (l - j) = 4 ∧ (i + k) % 2 = 0 ∧ (j + l) % 2 = 0) ∨
      (nn i j = 1 ∧ k = -j ∧ l = i + j) ∨ (nn k l = 1 ∧ i = -l ∧ j = k + l) ∨
      (nn i j = 1 ∧ nn k l = 1 ∧ nn (k - i) (l - j) = 3) ∨ (nn i j = 1 ∧ nn k l = 3 ∧ nn (k - i) (l - j) = 1) ∨
      (nn i j = 3 ∧ nn k l = 1 ∧ nn (k - i) (l - j) = 1) ∨
      (nn i j = 3 ∧ nn k l = 3 ∧ nn (k - i) (l - j) = 3 ∧ (i + k) % 3 = 0 ∧ (j + l) % 3 = 0) := by
  decide
theorem side_near {P Q P' Q' : R2d} {N : ℝ} (hP : dist P P' ≤ 1 / 100) (hQ : dist Q Q' ≤ 1 / 100) (hN : dist P' Q' ^ 2 = N) (h4 : N ≤ 4) :
    |dist P Q ^ 2 - N| ≤ 1 / 10 := by
  have h1 : |dist P Q - dist P' Q'| ≤ 1 / 50 := by
    have := dist_dist_dist_le P Q P' Q'
    rw [Real.dist_eq] at this
    linarith
  have h2 : dist P' Q' ≤ 2 := by
    by_contra h
    have : (2 : ℝ) ^ 2 < dist P' Q' ^ 2 := by
      rw [not_le] at h
      gcongr
    linarith
  have h3 := dist_nonneg (x := P') (y := Q')
  have h5 := dist_nonneg (x := P) (y := Q)
  rw [← hN, sq_sub_sq, abs_mul]
  obtain ⟨h6, h7⟩ := abs_le.1 h1
  have h8 : |dist P Q + dist P' Q'| ≤ 5 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |dist P Q + dist P' Q'| * |dist P Q - dist P' Q'| ≤ 5 * (1 / 50) := by gcongr
    _ = 1 / 10 := by norm_num
theorem no_site {P Q R P' Q' R' O y : R2d} {ρ s t u : ℝ} (hρ : ρ ≤ 1) (hP : dist P O = ρ) (hQ : dist Q O = ρ) (hR : dist R O = ρ)
    (hP' : dist P P' ≤ 1 / 100) (hQ' : dist Q Q' ≤ 1 / 100) (hR' : dist R R' ≤ 1 / 100) (h : s + t + u = 1) (ha : |s| + |t| + |u| ≤ 3)
    (hy : dist y (s • P' + t • Q' + u • R') ≤ 1 / 100) (hyO : ρ ≤ dist y O)
    (hV : 1 / 10 < s * t * dist P Q ^ 2 + t * u * dist Q R ^ 2 + u * s * dist R P ^ 2) : False := by
  set X := s • P + t • Q + u • R with hX
  have hρ0 : 0 ≤ ρ := by rw [← hP]; exact dist_nonneg
  have h1 : dist X O ^ 2 = ρ ^ 2 - (s * t * dist P Q ^ 2 + t * u * dist Q R ^ 2 + u * s * dist R P ^ 2) := by
    rw [hX, dist_sq_comb3 O P Q R h, hP, hQ, hR]
    linear_combination ρ ^ 2 * h
  have h2 : dist X (s • P' + t • Q' + u • R') ≤ 3 / 100 := by
    have e : X - (s • P' + t • Q' + u • R') = s • (P - P') + t • (Q - Q') + u • (R - R') := by
      rw [hX]
      module
    rw [dist_eq_norm, e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 := mul_le_mul_of_nonneg_left hP' (abs_nonneg s)
    have k2 := mul_le_mul_of_nonneg_left hQ' (abs_nonneg t)
    have k3 := mul_le_mul_of_nonneg_left hR' (abs_nonneg u)
    linarith
  have h3 : ρ - 4 / 100 ≤ dist X O := by
    have k1 := dist_triangle y (s • P' + t • Q' + u • R') O
    have k2 := dist_triangle (s • P' + t • Q' + u • R') X O
    rw [dist_comm _ X] at k2
    linarith
  rcases le_or_gt ρ (4 / 100) with h5 | h5
  · have h6 : ρ ^ 2 ≤ (4 / 100) ^ 2 := by gcongr
    norm_num at h6
    linarith [sq_nonneg (dist X O)]
  · have h6 : (ρ - 4 / 100) ^ 2 ≤ dist X O ^ 2 := by
      have : 0 ≤ ρ - 4 / 100 := by linarith
      gcongr
    have h7 : (ρ - 4 / 100) ^ 2 = ρ ^ 2 - 8 / 100 * ρ + 16 / 10000 := by ring
    linarith
theorem abs_cross_le (v w : R2d) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  rw [← inner_J_left, ← norm_J v]
  exact abs_real_inner_le_norm _ _
theorem ori_near {a y₀ p q : R2d} {θ : ℝ} {i j k l : ℤ} (h0 : dist y₀ a ≤ 1 / 100) (hp : dist p (a + lv θ i j) ≤ 1 / 100)
    (hq : dist q (a + lv θ k l) ≤ 1 / 100) (h1 : nn i j = 1) (h2 : nn k l = 1) :
    |ori y₀ p q - ((i * l - j * k : ℤ) : ℝ) * (√3 / 2)| ≤ 1 / 20 := by
  have n1 : ‖lv θ i j‖ = 1 := by
    have := norm_lv_sq θ i j
    rw [h1, Int.cast_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have n2 : ‖lv θ k l‖ = 1 := by
    have := norm_lv_sq θ k l
    rw [h2, Int.cast_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  set δ := p - (a + lv θ i j) - (y₀ - a) with hδ
  set ε := q - (a + lv θ k l) - (y₀ - a) with hε
  have d1 : ‖δ‖ ≤ 1 / 50 := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have d2 : ‖ε‖ ≤ 1 / 50 := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have e1 : p - y₀ = lv θ i j + δ := by rw [hδ]; abel
  have e2 : q - y₀ = lv θ k l + ε := by rw [hε]; abel
  have e3 : ori y₀ p q - ((i * l - j * k : ℤ) : ℝ) * (√3 / 2) = cross (lv θ i j) ε + cross δ (lv θ k l) + cross δ ε := by
    rw [ori, e1, e2, cross_add_left, cross_add_right, cross_add_right, cross_lv]
    ring
  rw [e3]
  have c1 := abs_cross_le (lv θ i j) ε
  have c2 := abs_cross_le δ (lv θ k l)
  have c3 := abs_cross_le δ ε
  rw [n1, one_mul] at c1
  rw [n2, mul_one] at c2
  have c4 : ‖δ‖ * ‖ε‖ ≤ 1 / 50 * (1 / 50) := by gcongr
  refine (abs_add_three _ _ _).trans ?_
  linarith
theorem TriOf.unique_first {T : Finset R2d} {a b c p q : R2d} (h : TriOf T a b c) (h' : TriOf T a p q) : p = b ∧ q = c := by
  obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos h'.2
  have h3 := h'.2
  have h4 := h.2
  rcases h.mem_iff.1 h'.hb with e | e | e
  · exact absurd e.symm n1
  · rcases h.mem_iff.1 h'.hc with e' | e' | e'
    · exact absurd e' n3
    · exact absurd (e.trans e'.symm) n2
    · exact ⟨e, e'⟩
  · rcases h.mem_iff.1 h'.hc with e' | e' | e'
    · exact absurd e' n3
    · exfalso
      rw [e, e', ori_swap, ori_rotate'] at h3
      linarith
    · exact absurd (e.trans e'.symm) n2
def nbr (θ : ℝ) (a : R2d) (k : ℕ) : R2d := a + e (θ + k * (π / 3))
theorem nbr_mem (θ : ℝ) (a : R2d) (k : ℕ) : nbr θ a k ∈ unitLattice θ a := by
  have h := e_mem_latVec θ (k : ℤ)
  rw [Int.cast_natCast] at h
  exact add_mem_unitLattice (self_mem_unitLattice θ a) h
theorem dist_nbr (θ : ℝ) (a : R2d) (k : ℕ) : dist (nbr θ a k) a = 1 := by
  rw [nbr, dist_eq_norm, add_sub_cancel_left, norm_e]
theorem nbr_add_six (θ : ℝ) (a : R2d) (k : ℕ) : nbr θ a (k + 6) = nbr θ a k := by
  rw [nbr, nbr]
  apply congrArg (a + ·)
  rw [← e_add_two_pi (θ + k * (π / 3))]
  apply congrArg e
  push_cast
  ring
theorem nbr_add_six_mul (θ : ℝ) (a : R2d) (k m : ℕ) : nbr θ a (k + 6 * m) = nbr θ a k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show k + 6 * (m + 1) = (k + 6 * m) + 6 by ring, nbr_add_six, ih]
structure Match (Y : Finset R2d) (θ : ℝ) (a : R2d) (σ : ℝ) : Prop where
  small : σ ≤ 1 / 100
  site : ∀ y ∈ Y, dist y a ≤ 3 → ∃ x ∈ unitLattice θ a, dist y x ≤ σ
  point : ∀ x ∈ unitLattice θ a, dist x a ≤ 2 → ∃ y ∈ Y, dist y x ≤ σ
theorem Match.exists_lv {Y : Finset R2d} {θ : ℝ} {a : R2d} {σ : ℝ} (hm : Match Y θ a σ) {i j : ℤ} (h : nn i j ≤ 4) :
    ∃ y ∈ Y, dist y (a + lv θ i j) ≤ 1 / 100 := by
  have h1 : dist (a + lv θ i j) a ≤ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have h2 := norm_lv_sq θ i j
    have h3 : (nn i j : ℝ) ≤ 4 := by exact_mod_cast h
    by_contra h4
    rw [not_le] at h4
    have : (2 : ℝ) ^ 2 < ‖lv θ i j‖ ^ 2 := by gcongr
    linarith
  obtain ⟨y, hy, hd⟩ := hm.point _ (lv_mem θ a i j) h1
  exact ⟨y, hy, hd.trans hm.small⟩
theorem DTri.triangle_at_site {Y T : Finset R2d} {θ : ℝ} {a y₀ : R2d} {σ : ℝ} (hT : DTri Y T) (hm : Match Y θ a σ)
    (h0 : dist y₀ a ≤ σ) (hyT : y₀ ∈ T) (hA : AdmissibleF T) :
    ∃ k : ℕ, k < 6 ∧ ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a k) ≤ σ ∧ dist q (nbr θ a (k + 1)) ≤ σ := by
  have hσ := hm.small
  obtain ⟨a', b', c', hT'⟩ := hT.exists_triOf
  obtain ⟨p, q, hT0⟩ := exists_triOf_first hT' hyT
  obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos hT0.2
  obtain ⟨O, ρ, hρ, hO⟩ : ∃ (O : R2d) (ρ : ℝ), ρ ≤ 1 ∧ ∀ t ∈ T, dist t O = ρ := by
    obtain ⟨p', q', r', hTe, -, -, -, O, ρ, hρ, h1, h2, h3⟩ := hA
    refine ⟨O, ρ, hρ, fun t ht => ?_⟩
    rw [← Finset.mem_coe, hTe] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hOe := hT.2 O ρ hO
  have side1 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t := by
    obtain ⟨p', q', r', hTe, h1, h2, h3, -⟩ := hA
    intro s hs t ht hst
    rw [← Finset.mem_coe, hTe] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hst | assumption | (rw [dist_comm]; assumption)
  have h2p := hA.dist_le_two hT0.hb hT0.ha
  have h2q := hA.dist_le_two hT0.hc hT0.ha
  obtain ⟨x₁, ⟨i, j, hx₁⟩, hp⟩ := hm.site p (hT.sub hT0.hb) (by linarith [dist_triangle p y₀ a])
  obtain ⟨x₂, ⟨k, l, hx₂⟩, hq⟩ := hm.site q (hT.sub hT0.hc) (by linarith [dist_triangle q y₀ a])
  have hx₁' : x₁ = a + lv θ i j := hx₁
  have hx₂' : x₂ = a + lv θ k l := hx₂
  subst hx₁' hx₂'
  have g0 := h0.trans hσ
  have gp := hp.trans hσ
  have gq := hq.trans hσ
  have ha0 : a = a + lv θ 0 0 := by simp [lv]
  have rng : ∀ (s t : R2d) (N : ℤ) (s' t' : R2d), s ∈ T → t ∈ T → s ≠ t → dist s s' ≤ 1 / 100 → dist t t' ≤ 1 / 100 →
      dist s' t' ^ 2 = (N : ℝ) → 1 ≤ N ∧ N ≤ 4 := by
    intro s t N s' t' hs ht hst h1 h2 h3
    have k1 := side1 s hs t ht hst
    have k2 := hA.dist_le_two hs ht
    have k3 := dist_dist_dist_le s t s' t'
    rw [Real.dist_eq] at k3
    obtain ⟨k4, k5⟩ := abs_le.1 k3
    have k6 : (0 : ℝ) < N := by
      rw [← h3]
      have : 0 < dist s' t' := by linarith
      positivity
    have k7 : (N : ℝ) < 5 := by
      rw [← h3]
      have m1 : dist s' t' ≤ 2 + 1 / 50 := by linarith
      have m2 : dist s' t' ^ 2 ≤ (2 + 1 / 50) ^ 2 := by gcongr
      norm_num at m2 ⊢
      linarith
    have k8 : 0 < N := by exact_mod_cast k6
    have k9 : N < 5 := by exact_mod_cast k7
    omega
  have e0p : dist a (a + lv θ i j) ^ 2 = (nn i j : ℝ) := by
    have := dist_lv θ a 0 0 i j
    rwa [← ha0, sub_zero, sub_zero] at this
  have e0q : dist a (a + lv θ k l) ^ 2 = (nn k l : ℝ) := by
    have := dist_lv θ a 0 0 k l
    rwa [← ha0, sub_zero, sub_zero] at this
  have epq := dist_lv θ a i j k l
  obtain ⟨r1, r2⟩ := rng y₀ p _ _ _ hT0.ha hT0.hb n1 g0 gp e0p
  obtain ⟨r3, r4⟩ := rng y₀ q _ _ _ hT0.ha hT0.hc n3.symm g0 gq e0q
  obtain ⟨r5, r6⟩ := rng p q _ _ _ hT0.hb hT0.hc n2 gp gq epq
  have c4 : ∀ {N : ℤ}, N ≤ 4 → (N : ℝ) ≤ 4 := fun h => by exact_mod_cast h
  have s1 := abs_le.1 (side_near g0 gp e0p (c4 r2))
  have s2 := abs_le.1 (side_near gp gq epq (c4 r6))
  have s3 := abs_le.1 (side_near g0 gq e0q (c4 r4))
  rw [dist_comm y₀ q] at s3
  obtain ⟨bi, bj⟩ := nn_bound r2
  obtain ⟨bk, bl⟩ := nn_bound r4
  have hOy := hO y₀ hT0.ha
  have hOp := hO p hT0.hb
  have hOq := hO q hT0.hc
  have bad : ∀ (i' j' : ℤ) (s t u : ℝ), nn i' j' ≤ 4 → s + t + u = 1 → |s| + |t| + |u| ≤ 3 →
      a + lv θ i' j' = s • a + t • (a + lv θ i j) + u • (a + lv θ k l) →
      1 / 10 < s * t * dist y₀ p ^ 2 + t * u * dist p q ^ 2 + u * s * dist q y₀ ^ 2 → False := by
    intro i' j' s t u hn hs habs he hV
    obtain ⟨y, hy, hd⟩ := hm.exists_lv hn
    rw [he] at hd
    exact no_site hρ hOy hOp hOq g0 gp gq hs habs hd (hOe y hy) hV
  have comb : ∀ (i' j' : ℤ) (s t u : ℝ), s + t + u = 1 → (i' : ℝ) = t * i + u * k → (j' : ℝ) = t * j + u * l →
      a + lv θ i' j' = s • a + t • (a + lv θ i j) + u • (a + lv θ k l) := by
    intro i' j' s t u hs h1 h2
    obtain rfl : s = 1 - t - u := by linarith
    rw [lv, lv, lv, h1, h2]
    module
  have small : ∀ i' j' : ℤ, ∀ N : ℤ, nn i' j' = N → N ≤ 4 → nn i' j' ≤ 4 := fun i' j' N h1 h2 => h1 ▸ h2
  rcases triples i bi j bj k bk l bl r1 r2 r3 r4 r5 r6 with ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ | ⟨h, m1, m2⟩ |
    ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h'', m1, m2⟩
  ·
    exfalso
    obtain ⟨i', rfl⟩ : ∃ i', i = 2 * i' := ⟨i / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' := ⟨j / 2, by omega⟩
    refine bad i' j' (1 / 2) (1 / 2) 0 (by simp only [nn] at h ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    norm_num at s1 ⊢
    linarith
  · exfalso
    obtain ⟨i', rfl⟩ : ∃ i', k = 2 * i' := ⟨k / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', l = 2 * j' := ⟨l / 2, by omega⟩
    refine bad i' j' (1 / 2) 0 (1 / 2) (by simp only [nn] at h ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s3
    norm_num at s3 ⊢
    linarith
  · exfalso
    obtain ⟨i', hi'⟩ : ∃ i', i + k = 2 * i' := ⟨(i + k) / 2, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j', j + l = 2 * j' := ⟨(j + l) / 2, by omega⟩
    have hi'' : (i : ℝ) + k = 2 * i' := by exact_mod_cast hi'
    have hj'' : (j : ℝ) + l = 2 * j' := by exact_mod_cast hj'
    have hn4 : nn (2 * i') (2 * j') + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
      rw [← hi', ← hj']
      simp only [nn]
      ring
    refine bad i' j' 0 (1 / 2) (1 / 2) (by rw [h] at hn4; simp only [nn] at hn4 r2 r4 ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by linarith) (by linarith)) ?_
    rw [h] at s2
    norm_num at s2 ⊢
    linarith
  ·
    have hl1 : ‖lv θ i j‖ = 1 := by
      have := norm_lv_sq θ i j
      rw [h, Int.cast_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    obtain ⟨m, hm6, hme⟩ := exists_e_of_mem_latVec (θ := θ) ⟨i, j, rfl⟩ hl1
    have hme' : lv θ i j = e (θ + m * (π / 3)) := hme
    have hturn := lv_turn θ i j hme'
    refine ⟨m, hm6, p, q, hT0, ?_, ?_⟩
    · rw [nbr, ← hme']
      exact hp
    · rw [nbr]
      have e1 : θ + ((m + 1 : ℕ) : ℝ) * (π / 3) = θ + m * (π / 3) + π / 3 := by
        push_cast
        ring
      rw [e1, ← hturn, ← m1, ← m2]
      exact hq
  ·
    exfalso
    have hij : nn i j = 1 := by
      rw [← h, m1, m2]
      simp only [nn]
      ring
    have h5 := (abs_le.1 (ori_near g0 gp gq hij h)).2
    have h6 : i * l - j * k = -1 := by
      rw [← h, m1, m2]
      simp only [nn]
      ring
    rw [h6] at h5
    have h7 := hT0.2
    have h8 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    push_cast at h5
    linarith
  ·
    exfalso
    have hn : nn (i + k) (j + l) = 1 := by
      have : nn (i + k) (j + l) + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
        simp only [nn]
        ring
      omega
    refine bad (i + k) (j + l) (-1) 1 1 (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    refine bad (k - i) (l - j) 1 (-1) 1 (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    have hn : nn (i - k) (j - l) = nn (k - i) (l - j) := by
      simp only [nn]
      ring
    refine bad (i - k) (j - l) 1 1 (-1) (by omega) (by norm_num) (by norm_num) (comb _ _ _ _ _ (by norm_num) (by push_cast; ring) (by push_cast; ring)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
  · exfalso
    obtain ⟨i', hi'⟩ : ∃ i', i + k = 3 * i' := ⟨(i + k) / 3, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j', j + l = 3 * j' := ⟨(j + l) / 3, by omega⟩
    have hi'' : (i : ℝ) + k = 3 * i' := by exact_mod_cast hi'
    have hj'' : (j : ℝ) + l = 3 * j' := by exact_mod_cast hj'
    have hn4 : nn (3 * i') (3 * j') + nn (k - i) (l - j) = 2 * nn i j + 2 * nn k l := by
      rw [← hi', ← hj']
      simp only [nn]
      ring
    refine bad i' j' (1 / 3) (1 / 3) (1 / 3) (by rw [h, h', h''] at hn4; simp only [nn] at hn4 ⊢; nlinarith) (by norm_num) (by norm_num [abs_of_pos])
      (comb _ _ _ _ _ (by norm_num) (by linarith) (by linarith)) ?_
    rw [h] at s1
    rw [h'] at s3
    rw [h''] at s2
    norm_num at s1 s2 s3 ⊢
    linarith
theorem IsDelaunay.six_triangles {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) {θ : ℝ} {a y₀ : R2d} {σ : ℝ}
    (hm : Match Y θ a σ) (hy₀ : y₀ ∈ Y) (h0 : dist y₀ a ≤ σ) (hA : ∀ T ∈ 𝒯, y₀ ∈ T → AdmissibleF T) (k : ℕ) :
    ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a k) ≤ σ ∧ dist q (nbr θ a (k + 1)) ≤ σ := by
  have hσ := hm.small
  obtain ⟨T, hT, hzT⟩ := h.exists_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy₀))
  have hyT := (h.dtri hT).corner_of_mem hy₀ hzT
  obtain ⟨k₀, -, p₀, q₀, hT0, hp0, hq0⟩ := (h.dtri hT).triangle_at_site hm h0 hyT (hA T hT hyT)
  have step : ∀ m : ℕ, (∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a m) ≤ σ ∧ dist q (nbr θ a (m + 1)) ≤ σ) →
      ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a (m + 1)) ≤ σ ∧ dist q (nbr θ a (m + 1 + 1)) ≤ σ := by
    rintro m ⟨T, hT, p, q, hT0, hp, hq⟩
    obtain ⟨y, hy, hyd⟩ := hm.point _ (nbr_mem θ a (m + 2)) (by rw [dist_nbr]; norm_num)
    have hside : ori q y₀ y < 0 := by
      rw [ori_swap]
      obtain ⟨i, j, hij⟩ := nbr_mem θ a (m + 1)
      have hij' : nbr θ a (m + 1) = a + lv θ i j := hij
      have hlv : lv θ i j = e (θ + ((m + 1 : ℕ) : ℝ) * (π / 3)) := by
        rw [nbr] at hij'
        exact (add_left_cancel hij').symm
      have h1 : nn i j = 1 := by
        have := norm_lv_sq θ i j
        rw [hlv, norm_e, one_pow] at this
        exact_mod_cast this.symm
      have hturn := lv_turn θ i j hlv
      have hy2 : nbr θ a (m + 2) = a + lv θ (-j) (i + j) := by
        rw [hturn, nbr]
        congr 2
        push_cast
        ring
      have h2 : nn (-j) (i + j) = 1 := by
        rw [← h1]
        simp only [nn]
        ring
      rw [hij'] at hq
      rw [hy2] at hyd
      have h3 := (abs_le.1 (ori_near (h0.trans hσ) (hq.trans hσ) (hyd.trans hσ) h1 h2)).1
      have h4 : i * (i + j) - j * -j = 1 := by
        rw [← h1]
        simp only [nn]
        ring
      rw [h4] at h3
      have h8 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
      push_cast at h3
      linarith
    obtain ⟨T', hT', d, hd⟩ := h.exists_across hT hT0.rotate.rotate ⟨y, subset_convexHull ℝ _ (Finset.mem_coe.2 hy), hside⟩
    obtain ⟨n, -, p', q', hT1, hp', hq'⟩ := (h.dtri hT').triangle_at_site hm h0 hd.ha (hA T' hT' hd.ha)
    obtain ⟨rfl, rfl⟩ := hd.unique_first hT1
    have hnn : nbr θ a n = nbr θ a (m + 1) := by
      refine (sep_unitLattice θ a).eq_of_dist_lt (nbr_mem _ _ _) (nbr_mem _ _ _) ?_
      have := dist_triangle_left (nbr θ a n) (nbr θ a (m + 1)) p'
      linarith
    have hnn' : nbr θ a (n + 1) = nbr θ a (m + 1 + 1) := by
      have e1 : e (θ + n * (π / 3)) = e (θ + ((m + 1 : ℕ) : ℝ) * (π / 3)) := by
        rw [nbr, nbr] at hnn
        exact add_left_cancel hnn
      have e2 := congrArg (rot (π / 3)) e1
      rw [rot_e, rot_e] at e2
      rw [nbr, nbr]
      apply congrArg (a + ·)
      have a1 : θ + ((n + 1 : ℕ) : ℝ) * (π / 3) = θ + n * (π / 3) + π / 3 := by
        push_cast
        ring
      have a2 : θ + ((m + 1 + 1 : ℕ) : ℝ) * (π / 3) = θ + ((m + 1 : ℕ) : ℝ) * (π / 3) + π / 3 := by
        push_cast
        ring
      rw [a1, a2, e2]
    exact ⟨T', hT', p', q', hT1, by rw [← hnn]; exact hp', by rw [← hnn']; exact hq'⟩
  have all : ∀ m : ℕ, ∃ T ∈ 𝒯, ∃ p q, TriOf T y₀ p q ∧ dist p (nbr θ a (k₀ + m)) ≤ σ ∧ dist q (nbr θ a (k₀ + m + 1)) ≤ σ := by
    intro m
    induction m with
    | zero => exact ⟨T, hT, p₀, q₀, hT0, hp0, hq0⟩
    | succ m ih => exact step _ ih
  obtain ⟨T', hT', p, q, h1, h2, h3⟩ := all (k + 5 * k₀)
  refine ⟨T', hT', p, q, h1, ?_, ?_⟩
  · rwa [show k₀ + (k + 5 * k₀) = k + 6 * k₀ by ring, nbr_add_six_mul] at h2
  · rwa [show k₀ + (k + 5 * k₀) + 1 = k + 1 + 6 * k₀ by ring, nbr_add_six_mul] at h3
end
end E99Hoop
end

section -- E99Hoop.Box.VertLevel
open scoped EuclideanGeometry Topology ContDiff
open Real Filter MeasureTheory Set
namespace E99Hoop.Box.Ve
noncomputable section
open Dens
variable {m : Measure R2d}
theorem exists_Icc {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K) (h : K ⊆ Ioo a b) : ∃ c d, a < c ∧ d < b ∧ K ⊆ Icc c d := by
  have h1 : IsCompact (insert ((a + b) / 2) K) := hK.insert _
  have h2 : insert ((a + b) / 2) K ⊆ Ioo a b := insert_subset ⟨by linarith, by linarith⟩ h
  obtain ⟨c, hc, hc'⟩ := h1.exists_isLeast (insert_nonempty _ _)
  obtain ⟨d, hd, hd'⟩ := h1.exists_isGreatest (insert_nonempty _ _)
  exact ⟨c, d, (h2 hc).1, (h2 hd).2, fun x hx => ⟨hc' (mem_insert_of_mem _ hx), hd' (mem_insert_of_mem _ hx)⟩⟩
theorem exists_cut : ∃ χ : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ 1 (χ k)) ∧ (∀ k, tsupport (χ k) ⊆ Ioo 0 1) ∧ (∀ k x, 0 ≤ χ k x) ∧ (∀ k x, χ k x ≤ 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, χ k x = 1 := by
  have h : ∀ k : ℕ, ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ tsupport χ ⊆ Ioo 0 1 ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      ∀ x ∈ Icc (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 1)), χ x = 1 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨φ, h1, _, h3, h4, h5, h6⟩ := exists_bump_line (K := Icc (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 1)))
      (U := Ioo (1 / ((k : ℝ) + 1) / 2) (1 - 1 / ((k : ℝ) + 1) / 2)) isCompact_Icc isOpen_Ioo
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    refine ⟨φ, h1, ?_, h4, h5, h6⟩
    have h7 : tsupport φ ⊆ Icc (1 / ((k : ℝ) + 1) / 2) (1 - 1 / ((k : ℝ) + 1) / 2) :=
      closure_minimal (fun x hx => by_contra fun h8 => hx (h3 x fun h9 => h8 (Ioo_subset_Icc_self h9))) isClosed_Icc
    exact h7.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  choose χ h1 h2 h3 h4 h5 using h
  refine ⟨χ, h1, h2, h3, h4, fun x hx => ?_⟩
  have hh0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hh0.eventually_lt_const hx.1, hh0.eventually_lt_const (show 0 < 1 - x by linarith [hx.2])] with k h6 h7
  exact h5 k x ⟨h6.le, by linarith⟩
theorem prod_test {Hb : ℝ} {χ η : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hη : ContDiff ℝ 1 η) (hχs : tsupport χ ⊆ Ioo 0 1) (hηs : tsupport η ⊆ Ioo 0 Hb) :
    IsTest (rect Hb) (fun z => χ (z 0) * η (z 1)) ∧ ∀ z, fderiv ℝ (fun z : R2d => χ (z 0) * η (z 1)) z (pt 0 1) = χ (z 0) * deriv η (z 1) := by
  have h0 : ∀ k : Fin 2, ContDiff ℝ 1 fun z : R2d => z k := fun k => (EuclideanSpace.proj k : R2d →L[ℝ] ℝ).contDiff
  have hsub : tsupport (fun z : R2d => χ (z 0) * η (z 1)) ⊆ rect Hb := by
    have h1 : tsupport (fun z : R2d => χ (z 0) * η (z 1)) ⊆ (fun z : R2d => z 0) ⁻¹' tsupport χ ∩ (fun z : R2d => z 1) ⁻¹' tsupport η := by
      refine closure_minimal (fun z hz => ⟨subset_tsupport _ fun h => hz ?_, subset_tsupport _ fun h => hz ?_⟩)
        (((isClosed_tsupport χ).preimage (continuous_coord 0)).inter ((isClosed_tsupport η).preimage (continuous_coord 1)))
      · change χ (z 0) * η (z 1) = 0
        rw [h, zero_mul]
      · change χ (z 0) * η (z 1) = 0
        rw [h, mul_zero]
    rw [rect_eq, band_eq]
    exact h1.trans (inter_subset_inter (preimage_mono hχs) (preimage_mono hηs))
  refine ⟨⟨(hχ.comp (h0 0)).mul (hη.comp (h0 1)), ?_, hsub⟩, fun z => ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((isBounded_band 0 Hb).subset hsub)
  · have a1 : HasFDerivAt (fun z : R2d => χ (z 0)) (deriv χ (z 0) • (EuclideanSpace.proj 0 : R2d →L[ℝ] ℝ)) z :=
      HasDerivAt.comp_hasFDerivAt z (hχ.differentiable one_ne_zero (z 0)).hasDerivAt (EuclideanSpace.proj 0 : R2d →L[ℝ] ℝ).hasFDerivAt
    have a2 : HasFDerivAt (fun z : R2d => η (z 1)) (deriv η (z 1) • (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ)) z :=
      HasDerivAt.comp_hasFDerivAt z (hη.differentiable one_ne_zero (z 1)).hasDerivAt (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ).hasFDerivAt
    refine (congrArg (fun L : R2d →L[ℝ] ℝ => L (pt 0 1)) (a1.mul a2).fderiv).trans ?_
    simp [pt_zero, pt_one]
theorem flux_level [IsFiniteMeasure m] {Hb : ℝ} {A : Set R2d} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {g : R2d → R2d} (hgi : Integrable g m)
    (hg : HasFlux (rect Hb) m A g) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Ioo 0 Hb) (hηc : HasCompactSupport η) :
    ∫ z in A, deriv η (z 1) = ∫ z in rect Hb, η (z 1) * g z 1 ∂m := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_cut
  have hR : MeasurableSet (rect Hb) := (isOpen_band 0 Hb).measurableSet
  have hAf : volume A ≠ ⊤ := ((measure_mono hAs).trans_lt (isBounded_band 0 Hb).measure_lt_top).ne
  have hk : ∀ k, ∫ z in A, χ k (z 0) * deriv η (z 1) = ∫ z, χ k (z 0) * η (z 1) * g z 1 ∂m := fun k => by
    obtain ⟨a1, a2⟩ := prod_test (h1 k) hη (h2 k) hηs
    have a3 := hg _ (pt 0 1) a1
    simp only [a2] at a3
    rw [a3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [inner_eq_sum, pt_zero, pt_one, zero_mul, one_mul, zero_add]
  have hd : Continuous (deriv η) := hη.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := hηc.deriv.exists_bound_of_continuous hd
  obtain ⟨M, hM⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hc0 := continuous_coord 0
  have hc1 := continuous_coord 1
  have hg1 : Integrable (fun z => g z 1) m := (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ).integrable_comp hgi
  have L1 : Tendsto (fun k => ∫ z in A, χ k (z 0) * deriv η (z 1)) atTop (𝓝 (∫ z in A, deriv η (z 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D) (fun k => ?_) (integrableOn_const hAf) (fun k => ae_of_all _ fun z => ?_) ?_
    · exact (((h1 k).continuous.comp hc0).mul (hd.comp hc1)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (h3 k _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h4 k _)).trans (hD _)
    · refine (ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => ?_)
      have h6 := hAs hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h5 (z 0) ⟨h6.1, h6.2.1⟩] with k h7
      rw [h7, one_mul]
  have L2 : Tendsto (fun k => ∫ z, χ k (z 0) * η (z 1) * g z 1 ∂m) atTop (𝓝 (∫ z in rect Hb, η (z 1) * g z 1 ∂m)) := by
    rw [← integral_indicator hR]
    refine tendsto_integral_of_dominated_convergence (fun z => M * ‖g z 1‖) (fun k => ?_) (hg1.norm.const_mul M) (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · exact (((h1 k).continuous.comp hc0).mul (hη.continuous.comp hc1)).aestronglyMeasurable.mul hg1.1
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (h3 k _)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (h4 k _)).trans (hM _)) (norm_nonneg _)
    · by_cases hz0 : z 0 ∈ Ioo (0 : ℝ) 1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h5 (z 0) hz0] with k h7
        rw [h7, one_mul]
        by_cases hz1 : z 1 ∈ Ioo 0 Hb
        · rw [indicator_of_mem (show z ∈ rect Hb from ⟨hz0.1, hz0.2, hz1.1, hz1.2⟩)]
        · rw [indicator_of_notMem (fun h : z ∈ rect Hb => hz1 ⟨h.2.2.1, h.2.2.2⟩), image_eq_zero_of_notMem_tsupport fun h => hz1 (hηs h), zero_mul]
      · rw [indicator_of_notMem (fun h : z ∈ rect Hb => hz0 ⟨h.1, h.2.1⟩)]
        refine tendsto_const_nhds.congr fun k => ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hz0 (h2 k h), zero_mul, zero_mul]
  simp only [hk] at L1
  exact tendsto_nhds_unique L1 L2
theorem primitive {Hb : ℝ} (hHb : 0 < Hb) {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ioo 0 Hb) (h0 : ∫ t, w t = 0) :
    ContDiff ℝ 1 (fun y => ∫ t in Iic y, w t) ∧ tsupport (fun y => ∫ t in Iic y, w t) ⊆ Ioo 0 Hb ∧ HasCompactSupport (fun y => ∫ t in Iic y, w t) ∧
      ∀ y, deriv (fun y => ∫ t in Iic y, w t) y = w y := by
  have hi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hd : ∀ y, HasDerivAt (fun y => ∫ t in Iic y, w t) (w y) y := fun y => by
    have h1 : (fun y => ∫ t in Iic y, w t) = fun y => (∫ t in Iic 0, w t) + ∫ t in (0 : ℝ)..y, w t := by
      funext y
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      ring
    rw [h1]
    exact (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).const_add _
  have hd' : deriv (fun y => ∫ t in Iic y, w t) = w := funext fun y => (hd y).deriv
  obtain ⟨c, d, hc, hd1, hcd⟩ := exists_Icc hHb hwc hws
  have hz : ∀ t, t ∉ Icc c d → w t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hcd h)
  have hs : tsupport (fun y => ∫ t in Iic y, w t) ⊆ Icc c d := by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    by_contra h1
    refine hy ?_
    change ∫ t in Iic y, w t = 0
    rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1
    · exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz t fun h2 => absurd (h2.1.trans ht) (not_le.2 h1)
    · have h3 : ∫ t in Iic y, w t = ∫ t, w t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hz t fun h2 => ht (mem_Iic.2 (h2.2.trans h1.le))
      rw [h3, h0]
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, by rw [hd']; exact hw⟩, hs.trans fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd1⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, fun y => (hd y).deriv⟩
theorem integral_level {Hb : ℝ} {A : Set R2d} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) :
    ∫ z in A, w (z 1) = ∫ y, w y * volume.real (slice A y) := by
  have hAf : volume A ≠ ⊤ := ((measure_mono hAs).trans_lt (isBounded_band 0 Hb).measure_lt_top).ne
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw
  have h1 : Integrable (A.indicator fun z : R2d => w (z 1)) := by
    rw [integrable_indicator_iff hA]
    exact (integrableOn_const (C := M) hAf).mono' (hw.comp (continuous_coord 1)).aestronglyMeasurable (ae_of_all _ fun z => hM _)
  have h2 : Integrable (fun p : ℝ × ℝ => A.indicator (fun z : R2d => w (z 1)) (pt p.1 p.2)) (volume.prod volume) := (mp_pt.integrable_comp h1.1).2 h1
  rw [← integral_indicator hA]
  have h3 : ∫ z, A.indicator (fun z : R2d => w (z 1)) z = ∫ p : ℝ × ℝ, A.indicator (fun z : R2d => w (z 1)) (pt p.1 p.2) ∂(volume.prod volume) := by
    rw [← integral_map mp_pt.measurable.aemeasurable (by rw [mp_pt.map_eq]; exact h1.1), mp_pt.map_eq]
  rw [h3, integral_prod_symm _ h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  have h4 : (fun x => A.indicator (fun z : R2d => w (z 1)) (pt x y)) = (slice A y).indicator fun _ => w y := by
    funext x
    by_cases hx : pt x y ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ slice A y from hx), pt_one]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ slice A y from hx)]
  rw [h4, integral_indicator (measurableSet_slice hA y), setIntegral_const, smul_eq_mul, mul_comm]
theorem integral_primitive [IsFiniteMeasure m] {R : Set R2d} {f : R2d → ℝ} (hf : Integrable f m) {w : ℝ → ℝ} (hw : Integrable w) :
    ∫ z in R, (∫ t in Iic (z 1), w t) * f z ∂m = ∫ y, w y * ∫ z in R, {z : R2d | y ≤ z 1}.indicator f z ∂m := by
  have hS : MeasurableSet {p : R2d × ℝ | p.2 ≤ p.1 1} := (isClosed_le continuous_snd ((continuous_coord 1).comp continuous_fst)).measurableSet
  have h1 : Integrable (fun p : R2d × ℝ => f p.1 * w p.2) ((m.restrict R).prod volume) := hf.integrableOn.mul_prod hw
  have h2 := h1.indicator hS
  have h3 := integral_integral_swap (f := fun (z : R2d) (y : ℝ) => {p : R2d × ℝ | p.2 ≤ p.1 1}.indicator (fun p : R2d × ℝ => f p.1 * w p.2) (z, y)) h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h3.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp only
    rw [← integral_indicator measurableSet_Iic, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    by_cases ht : t ≤ z 1
    · rw [indicator_of_mem (mem_Iic.2 ht), indicator_of_mem (show (z, t) ∈ {p : R2d × ℝ | p.2 ≤ p.1 1} from ht), mul_comm]
    · rw [indicator_of_notMem (fun h => ht (mem_Iic.1 h)), indicator_of_notMem (show (z, t) ∉ {p : R2d × ℝ | p.2 ≤ p.1 1} from ht), zero_mul]
  · simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    by_cases ht : y ≤ z 1
    · rw [indicator_of_mem (show z ∈ {z : R2d | y ≤ z 1} from ht), indicator_of_mem (show (z, y) ∈ {p : R2d × ℝ | p.2 ≤ p.1 1} from ht), mul_comm]
    · rw [indicator_of_notMem (show z ∉ {z : R2d | y ≤ z 1} from ht), indicator_of_notMem (show (z, y) ∉ {p : R2d × ℝ | p.2 ≤ p.1 1} from ht), mul_zero]
theorem level_formula [IsFiniteMeasure m] {Hb : ℝ} (hHb : 0 < Hb) {A : Set R2d} (hAs : A ⊆ rect Hb) (hA : MeasurableSet A) {g : R2d → R2d}
    (hgm : Measurable g) (hgi : Integrable g m) (hg : HasFlux (rect Hb) m A g) :
    ∃ c : ℝ, ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → volume.real (slice A y) = c + ∫ z in rect Hb, {z : R2d | y ≤ z 1}.indicator (fun z => g z 1) z ∂m := by
  set N : ℝ → ℝ := fun y => ∫ z in rect Hb, {z : R2d | y ≤ z 1}.indicator (fun z => g z 1) z ∂m with hN
  have hg1 : Integrable (fun z => g z 1) m := (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ).integrable_comp hgi
  have hg1m : Measurable fun z => g z 1 := (continuous_coord 1).measurable.comp hgm
  have hNm : StronglyMeasurable N := by
    have hS : MeasurableSet {p : ℝ × R2d | p.1 ≤ p.2 1} := (isClosed_le continuous_fst ((continuous_coord 1).comp continuous_snd)).measurableSet
    have h1 : Measurable ({p : ℝ × R2d | p.1 ≤ p.2 1}.indicator fun p => g p.2 1) := (hg1m.comp measurable_snd).indicator hS
    exact h1.stronglyMeasurable.integral_prod_right' (ν := m.restrict (rect Hb))
  have hNb : ∀ y, ‖N y‖ ≤ ∫ z in rect Hb, ‖g z 1‖ ∂m := fun y =>
    norm_integral_le_of_norm_le hg1.norm.integrableOn (ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
  have hsl : ∀ y, slice A y ⊆ Ioo 0 1 := fun y x hx => by
    have h1 := hAs hx
    rw [← pt_zero x y]
    exact ⟨h1.1, h1.2.1⟩
  have hMb : ∀ y, ‖volume.real (slice A y)‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_mono (hsl y) measure_Ioo_lt_top.ne).trans (le_of_eq ?_)
    simp
  have hMm : Measurable fun y => volume.real (slice A y) := (measurable_slice hA).ennreal_toReal
  set f : ℝ → ℝ := fun y => volume.real (slice A y) - N y with hf
  have hfm : AEStronglyMeasurable f volume := (hMm.stronglyMeasurable.sub hNm).aestronglyMeasurable
  set C := 1 + ∫ z in rect Hb, ‖g z 1‖ ∂m with hC
  have hfb : ∀ y, ‖f y‖ ≤ C := fun y => (norm_sub_le _ _).trans (add_le_add (hMb y) (hNb y))
  have key : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ioo 0 Hb → ∫ t, w t = 0 → ∫ y, w y * f y = 0 := by
    intro w h1 h2 h3 h4
    obtain ⟨p1, p2, p3, p4⟩ := primitive hHb h1 h2 h3 h4
    have h5 := flux_level hAs hA hgi hg p1 p2 p3
    simp only [p4] at h5
    have hwi : Integrable w := h1.integrable_of_hasCompactSupport h2
    rw [integral_level hAs hA h1 h2, integral_primitive hg1 hwi] at h5
    have i1 : Integrable fun y => w y * volume.real (slice A y) := hwi.mul_bdd (c := 1) hMm.aestronglyMeasurable (ae_of_all _ hMb)
    have i2 : Integrable fun y => w y * N y := hwi.mul_bdd (c := _) hNm.aestronglyMeasurable (ae_of_all _ hNb)
    simp only [hf, mul_sub]
    rw [integral_sub i1 i2, h5, sub_self]
  let ρ : ContDiffBump (Hb / 2) := ⟨Hb / 8, Hb / 4, by positivity, by linarith⟩
  have hρs : tsupport (ρ.normed volume) ⊆ Ioo 0 Hb := by
    rw [ρ.tsupport_normed_eq]
    intro x hx
    change x ∈ Metric.closedBall (Hb / 2) (Hb / 4) at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨∫ y, ρ.normed volume y * f y, ?_⟩
  set c := ∫ y, ρ.normed volume y * f y with hc
  have hmain : ∀ᵐ y : ℝ, y ∈ Ioo 0 Hb → f y - c = 0 := by
    have hli : LocallyIntegrable (fun y => f y - c) volume :=
      (locallyIntegrable_const (C + ‖c‖)).mono (hfm.sub aestronglyMeasurable_const) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ C + ‖c‖)]
        exact (norm_sub_le _ _).trans (add_le_add (hfb y) le_rfl))
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo (hli.locallyIntegrableOn _) fun ψ h1 h2 h3 => ?_
    have hψi : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h2
    have hρi : Integrable (ρ.normed volume) := ρ.integrable_normed
    have h4 := key (fun y => ψ y - (∫ t, ψ t) * ρ.normed volume y) (h1.continuous.sub (continuous_const.mul ρ.continuous_normed))
      (h2.sub ρ.hasCompactSupport_normed.mul_left)
      ((tsupport_sub _ _).trans (union_subset h3 ((closure_mono (Function.support_mul_subset_right _ _)).trans hρs)))
      (by rw [integral_sub hψi (hρi.const_mul _), integral_const_mul, ρ.integral_normed, mul_one, sub_self])
    have i1 : Integrable fun y => ψ y * f y := hψi.mul_bdd (c := C) hfm (ae_of_all _ hfb)
    have i2 : Integrable fun y => ρ.normed volume y * f y := hρi.mul_bdd (c := C) hfm (ae_of_all _ hfb)
    simp only [sub_mul, mul_assoc] at h4
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, ← hc] at h4
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub i1 (hψi.mul_const _), integral_mul_const]
    exact h4
  filter_upwards [hmain] with y h1 h2
  have h3 := h1 h2
  simp only [hf] at h3
  linarith
end
end E99Hoop.Box.Ve
end

section -- E99Hoop.Exchange.Assembly
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
def badArea (A : Finset R2d) (θ : ℝ) (o : R2d) (P : Set R2d) (W : Finset R2d) : Set R2d :=
  {z ∈ convexHull ℝ (A : Set R2d) | ∃ x ∈ unitLattice θ o, z - x ∈ P ∧ (x ∉ interior (convexHull ℝ (A : Set R2d)) ∨ ∃ p ∈ W, dist x p < 1)}
theorem dist_lt_of_interior {K : Set R2d} {D : ℝ} (hD : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D) (hD0 : 0 < D) {p q : R2d} (hp : p ∈ interior K) (hq : q ∈ interior K) :
    dist p q < D := by
  rcases eq_or_ne p q with rfl | hne
  · simpa using hD0
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hn : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t := r / (2 * ‖p - q‖) with ht
  have ht0 : 0 < t := by positivity
  have h1 : p + t • (p - q) ∈ K := by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 := hD _ h1 _ (interior_subset hq)
  have h3 : p + t • (p - q) - q = (1 + t) • (p - q) := by module
  rw [dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (by linarith)] at h2
  rw [dist_eq_norm]
  nlinarith
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d}
theorem card_lt_of_interior {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {X : Finset R2d} (hs : Sep (X : Set R2d))
    (hi : ∀ p ∈ X, p ∈ interior (convexHull ℝ (A : Set R2d))) : X.card < A.card := by
  by_contra hc
  rw [not_lt, hA.1] at hc
  obtain ⟨B, hBX, hBn⟩ := Finset.exists_subset_card_eq hc
  have hD0 : 0 < Metric.diam (A : Set R2d) := by
    have h1 := h.side 0
    have h2 := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.2 (h.mem 0)) (Finset.mem_coe.2 (h.mem (0 + 1)))
    linarith
  have h1 : Metric.diam (A : Set R2d) ≤ Metric.diam (B : Set R2d) :=
    hA.diam_le_of_separated hBn fun p hp q hq hne => hs p (hBX hp) q (hBX hq) hne
  have hne : B.Nonempty := by
    rw [← Finset.card_pos, hBn, ← hA.1]
    exact Finset.card_pos.2 ⟨_, h.mem 0⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (B ×ˢ B) (fun x => dist x.1 x.2) (hne.product hne)
  have h2 : Metric.diam (B : Set R2d) ≤ dist x.1 x.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun p hp q hq => hmax (p, q) (Finset.mk_mem_product hp hq)
  have hx' := Finset.mem_product.1 hx
  have h3 := dist_lt_of_interior (fun p hp q hq => h.dist_le_diam hp hq) hD0 (hi _ (hBX hx'.1)) (hi _ (hBX hx'.2))
  linarith
theorem assembly {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯) {θ : ℝ} {P : Set R2d} (hP : Tile θ P)
    (o : R2d) {W : Finset R2d} (hs : Sep (W : Set R2d)) (hi : ∀ p ∈ W, p ∈ interior (convexHull ℝ (A : Set R2d))) :
    Ex 𝒯 ≤ volume.real (badArea A θ o P W) - √3 / 2 * W.card + √3 / 4 * (k + 2) := by
  classical
  set F := convexHull ℝ (A : Set R2d) with hF
  have hFb : Bornology.IsBounded F := isBounded_convexHull.2 A.finite_toSet.isBounded
  have hfin : {x ∈ unitLattice θ o | x ∈ interior F ∧ ∀ p ∈ W, 1 ≤ dist x p}.Finite := by
    refine ((sep_unitLattice θ o).finite_inter (hFb.subset interior_subset)).subset ?_
    rintro x ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  set Y := hfin.toFinset with hY
  have mY : ∀ {x}, x ∈ Y ↔ x ∈ unitLattice θ o ∧ x ∈ interior F ∧ ∀ p ∈ W, 1 ≤ dist x p := fun {x} => hfin.mem_toFinset
  have hdis : Disjoint Y W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    have := (mY.1 hx).2.2 x hxW
    rw [dist_self] at this
    linarith
  have hsep : Sep ((Y ∪ W : Finset R2d) : Set R2d) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact sep_unitLattice θ o p (mY.1 hp).1 q (mY.1 hq).1 hne
    · exact (mY.1 hp).2.2 q hq
    · rw [dist_comm]
      exact (mY.1 hq).2.2 p hp
    · exact hs p hp q hq hne
  have hcard := card_lt_of_interior h hA hsep fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (mY.1 hp).2.1
    · exact hi p hp
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hcard' : (Y.card : ℝ) + W.card + 1 ≤ A.card := by exact_mod_cast hcard
  have hcell : ∀ x : R2d, volume {z | z - x ∈ P} = ENNReal.ofReal (√3 / 2) := fun x => by
    rw [← hP.vol]
    have : {z | z - x ∈ P} = (fun z => z - x) ⁻¹' P := rfl
    rw [this, (measurePreserving_sub_right volume x).measure_preimage hP.meas.nullMeasurableSet]
  have hbt : volume (badArea A θ o P W) ≠ ⊤ := ((measure_mono (fun _ hz => hz.1 : badArea A θ o P W ⊆ F)).trans_lt hFb.measure_lt_top).ne
  have hsub : F ⊆ (⋃ x ∈ Y, {z | z - x ∈ P}) ∪ badArea A θ o P W := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := hP.cover o z
    by_cases hxY : x ∈ Y
    · exact Or.inl (Set.mem_biUnion hxY hzx)
    · refine Or.inr ⟨hz, x, hx, hzx, ?_⟩
      by_contra hc
      push Not at hc
      exact hxY (mY.2 ⟨hx, hc.1, hc.2⟩)
  have harea : (volume F).toReal ≤ √3 / 2 * Y.card + volume.real (badArea A θ o P W) := by
    have h1 : volume F ≤ ENNReal.ofReal (√3 / 2 * Y.card) + volume (badArea A θ o P W) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
      refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl fun x _ => hcell x, Finset.sum_const, nsmul_eq_mul, mul_comm (√3 / 2), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hbt⟩) h1
    have h3 : 0 ≤ √3 / 2 * (Y.card : ℝ) := mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) two_pos.le) (Nat.cast_nonneg _)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hbt, ENNReal.toReal_ofReal h3] at h2
    exact h2
  rw [h.Ex_eq h𝒯, ← hF]
  have h3 := mul_le_mul_of_nonneg_left hcard' (Real.sqrt_nonneg 3)
  generalize volume.real (badArea A θ o P W) = b at *
  generalize (volume F).toReal = f at *
  generalize (Y.card : ℝ) = y at *
  generalize (W.card : ℝ) = w at *
  generalize (A.card : ℝ) = a at *
  have h4 : √3 * (y + w + 1) = √3 * y + √3 * w + √3 := by ring
  have h5 : √3 / 4 * (2 * a - k - 2) = √3 * a / 2 - √3 / 4 * (k + 2) := by ring
  have h6 : √3 / 2 * y = √3 * y / 2 := by ring
  have h7 : √3 / 2 * w = √3 * w / 2 := by ring
  have h8 := Real.sqrt_nonneg 3
  rw [h5, h7]
  rw [h6] at harea
  rw [h4] at h3
  linarith
end
end E99Hoop.Exchange
end
