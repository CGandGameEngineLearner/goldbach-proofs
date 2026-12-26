import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part102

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

section -- E99Hoop.Box.BoxLimitArea
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Cl
theorem sum_card_le {β : Type*} (J : Finset β) {D : β → Set R2d} (hD : (J : Set β).PairwiseDisjoint D) (B : Finset R2d) [∀ j, DecidablePred (· ∈ D j)] :
    ∑ j ∈ J, ((B.filter (· ∈ D j)).card : ℝ) ≤ B.card := by
  classical
  have h1 : (J : Set β).PairwiseDisjoint fun j => B.filter (· ∈ D j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    exact Set.disjoint_left.1 (hD hi hj hij) (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have h2 := Finset.card_biUnion h1
  have h3 : (J.biUnion fun j => B.filter (· ∈ D j)).card ≤ B.card := Finset.card_le_card fun z hz => by
    obtain ⟨j, -, h⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 h).1
  rw [h2] at h3
  exact_mod_cast h3
theorem tendsto_of_near {R d d' t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 ≤ R n) (h : Limit.Near R d d')
    (h' : Tendsto (fun n => R n * tiltDist (d' n) (t n)) atTop atTop) : Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := by
  obtain ⟨C, hC⟩ := h
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C) h')
  filter_upwards [hR, hC] with n h0 h1
  have h2 := mul_le_mul_of_nonneg_left (tiltDist_triangle (d' n) (d n) (t n)) h0
  rw [tiltDist_comm (d' n) (d n)] at h2
  linarith
theorem area_far : ∃ σa > 0, ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {μ : Measure R2d} (K : Classes G R Y o μ), Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set R2d)) → ∀ {U : Set R2d}, IsOpen U → ∀ {V : ℕ → Set R2d}, (∀ y s, Metric.closedBall y s ⊆ U → ∀ᶠ n in atTop, disk (R n) (o n) y s ⊆ V n) →
      ∀ {t : ℕ → ℝ} {A σ m : ℝ}, σ ≤ σa →
        (∀ n, ∃ (θ : ℝ) (oL : R2d), tiltDist θ (t n) ≤ A / R n ∧ Fits (unitLattice θ oL) (Y n : Set R2d) (V n) σ (m * R n ^ 2)) →
        volume {z | z ∈ U ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal (200 * π * m) := by
  classical
  obtain ⟨σa, hσa, Ha, C, hD⟩ := latticeUnique
  refine ⟨σa, hσa, fun {G R Y o μ} K hR hsep {U} hU {V} hV {t A σ m} hσ hfit => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set S : Set R2d := {z | z ∈ U ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} with hS
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  let S' : Set R2d := {z | ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧
    ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z s ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop}
  have hSS' : volume S ≤ volume S' := by
    refine measure_mono_ae ?_
    filter_upwards [K.fits] with z hz
    rintro ⟨hzU, i, hi, hfar⟩
    obtain ⟨s₀, hs₀, h1⟩ := hz i hi σa hσa (1 / 100) (by norm_num)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hU z hzU
    refine ⟨min s₀ δ, lt_min hs₀ hδ, fun s hs hsm => ⟨?_, ?_⟩⟩
    · exact (Metric.closedBall_subset_ball (hsm.trans_le (min_le_right _ _))).trans h2
    · obtain ⟨d, h3, h4⟩ := h1 s hs (hsm.le.trans (min_le_left _ _))
      exact ⟨d, h3, tendsto_of_near hR0 h4 hfar⟩
  have hS'ex : ∀ z ∈ S', ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧
    ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z s ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := fun z hz => hz
  choose! δ hδ hball using hS'ex
  obtain ⟨T, r, hTc, hTS, hr, hcov, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure R2d) (fun _ => Set.univ) S'
    (fun z _ ε hε => ⟨ε / 2, Set.mem_univ _, by constructor <;> linarith⟩) δ hδ
  have hr0 : ∀ z ∈ T, 0 < r z := fun z hz => (hr z hz).2.1
  have hrδ : ∀ z ∈ T, r z < δ z := fun z hz => (hr z hz).2.2
  have : Countable T := hTc.to_subtype
  have h1 : volume S' ≤ ∑' z : T, volume (Metric.closedBall (z : R2d) (r z)) := by
    calc volume S' ≤ volume (S' \ ⋃ z ∈ T, Metric.closedBall z (r z)) + volume (⋃ z ∈ T, Metric.closedBall z (r z)) :=
          (measure_mono (by intro z hz; by_cases h : z ∈ ⋃ z ∈ T, Metric.closedBall z (r z); exacts [Or.inr h, Or.inl ⟨hz, h⟩])).trans (measure_union_le _ _)
      _ ≤ _ := by
          rw [hcov, zero_add]
          exact measure_biUnion_le _ hTc _
  have h2 := hcon.trans_le (hSS'.trans h1)
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h2
  obtain ⟨J, hJ⟩ := h2
  have hJ' : 200 * π * m < ∑ z ∈ J, π * r z ^ 2 := by
    have h3 : ∑ z ∈ J, volume (Metric.closedBall (z : R2d) (r z)) = ENNReal.ofReal (∑ z ∈ J, π * r z ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ofReal_measureReal measure_closedBall_lt_top.ne, Dens.volume_real_closedBall _ (hr0 z z.2).le]
    rw [h3] at hJ
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hJ).1
  have hex : ∀ z : T, ∃ d : ℕ → ℝ, FitsAt R Y o σa (1 / 100) d z (r z) ∧ Tendsto (fun n => R n * tiltDist (d n) (t n)) atTop atTop := fun z =>
    (hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).2
  choose d hdfit hdfar using hex
  have hev : ∀ᶠ n in atTop, ∀ z ∈ J, (∃ oL : R2d, Fits (unitLattice (d z n) oL) (Y n : Set R2d) (disk (R n) (o n) z (r z)) σa (1 / 100 * (R n * r z) ^ 2)) ∧
      C * σa / r z + A < R n * tiltDist (d z n) (t n) ∧ disk (R n) (o n) z (r z) ⊆ V n ∧ Ha / r z ≤ R n := by
    refine (Finset.eventually_all J).2 fun z _ => ?_
    exact (hdfit z).and (((hdfar z).eventually_gt_atTop _).and
      ((hV z (r z) (hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).1).and (hR.eventually_ge_atTop _)))
  obtain ⟨n, hn, hRn⟩ := (hev.and (hR.eventually_gt_atTop 0)).exists
  obtain ⟨θ, oL, hθ, B, B', hB, hB', hYL, hLY⟩ := hfit n
  let D : T → Set R2d := fun z => disk (R n) (o n) z (r z)
  have hDd : (J : Set T).PairwiseDisjoint D := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun p h1 h2 => ?_
    exact Set.disjoint_left.1 (hdisj z.2 w.2 fun h => hzw (Subtype.ext h)) ((mem_disk hRn).1 h1) ((mem_disk hRn).1 h2)
  obtain ⟨z, hz, h3, h4⟩ : ∃ z ∈ J, ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 ∧ ((B'.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 := by
    by_contra! hno
    have h5 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 ≤ ∑ z ∈ J, (((B.filter (· ∈ D z)).card : ℝ) + ((B'.filter (· ∈ D z)).card : ℝ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have h6 : (0 : ℝ) ≤ (B.filter (· ∈ D z)).card := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ (B'.filter (· ∈ D z)).card := Nat.cast_nonneg _
      by_cases h8 : ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100
      · linarith [hno z hz h8]
      · linarith [not_le.1 h8]
    rw [Finset.sum_add_distrib] at h5
    have h6 := sum_card_le J hDd B
    have h7 := sum_card_le J hDd B'
    have h8 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 = R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have h9 : R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) ≤ 2 * (m * R n ^ 2) := by linarith
    rw [div_le_iff₀ (by positivity)] at h9
    have h10 := mul_lt_mul_of_pos_left hJ' (show 0 < R n ^ 2 by positivity)
    linarith
  obtain ⟨⟨oL', h5⟩, h6, h7, h8⟩ := hn z hz
  have hrz := hr0 z z.2
  have h9 : Fits (unitLattice θ oL) (Y n : Set R2d) (disk (R n) (o n) z (r z)) σa ((R n * r z) ^ 2 / 100) := by
    refine ⟨B.filter (· ∈ D z), B'.filter (· ∈ D z), h3, h4, fun y hy hyB => ?_, fun y hy hyB => ?_⟩
    · obtain ⟨p, hp, hp'⟩ := hYL y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
      exact ⟨p, hp, hp'.trans hσ⟩
    · obtain ⟨p, hp, hp'⟩ := hLY y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
      exact ⟨p, hp, hp'.trans hσ⟩
  have h10 := hD (Y n) (o n + R n • (z : R2d)) (R n * r z) σa (d z n) θ oL' oL ((div_le_iff₀ hrz).1 h8) (by positivity) hσa.le le_rfl (hsep n)
    (h5.mono subset_rfl le_rfl (by linarith)) h9
  have h11 := mul_le_mul_of_nonneg_left ((tiltDist_triangle (d z n) θ (t n)).trans (add_le_add h10 hθ)) hRn.le
  have h12 : R n * (C * σa / (R n * r z) + A / R n) = C * σa / r z + A := by field_simp
  rw [h12] at h11
  exact absurd h6 (not_lt.2 h11)
end Cl
end
end E99Hoop.Box
end

section -- E99Hoop.Box.SideFits
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
open Price
theorem FitsSlab.weaken {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {x : R2d} {φ l a c c' ρ : ℝ} (hR : Tendsto R atTop atTop)
    (h : FitsSlab R Y o σ ε d x φ l a c ρ) (hρ : 0 ≤ ρ) (hσ : σ ≤ σ') (hε : ε ≤ ε') (hc : c' ≤ c) : FitsSlab R Y o σ' ε' d x φ l a c' ρ := by
  filter_upwards [h, hR.eventually_ge_atTop 0] with n ⟨oL, hn⟩ hRn
  exact ⟨oL, hn.mono (slab_mono le_rfl le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hρ) hRn)) hσ
    (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩
theorem fitsSlab_flip {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε : ℝ} {d : ℕ → ℝ} {x : R2d} {φ l a c ρ : ℝ} :
    FitsSlab R Y o σ ε d x (φ + π) l (-c) (-a) ρ ↔ FitsSlab R Y o σ ε d x φ l a c ρ := by
  have h : ∀ n, slab (o n + R n • x) (φ + π) (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) =
      slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (a * ρ)) (R n * (c * ρ)) := fun n => by
    rw [← slab_flip (o n + R n • x) φ, neg_mul, neg_mul, mul_neg, mul_neg]
  unfold FitsSlab
  simp only [h]
theorem flatAt_neg {m : Measure R2d} {x c : R2d} (h : Dens.FlatAt m x c) : Dens.FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun k hk => ?_⟩
  have := h.off k hk
  simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using this
theorem normal_neg {c : R2d} {φ : ℝ} (h : ‖c‖⁻¹ • c = e (φ + π / 2)) : ‖-c‖⁻¹ • -c = e (φ + π + π / 2) := by
  rw [norm_neg, smul_neg, h, show φ + π + π / 2 = φ + π / 2 + π by ring, e_add_pi]
namespace Co
theorem fitsAt_of_fitsSlab {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {σ ε : ℝ} {d : ℕ → ℝ} {x w : R2d} {φ l a c ρ r : ℝ} (hR : Tendsto R atTop atTop)
    (h : FitsSlab R Y o σ ε d x φ l a c ρ) (hr : 0 < r) (hw : Metric.closedBall w r ⊆ slab x φ (l * ρ) (a * ρ) (c * ρ)) :
    FitsAt R Y o σ (ε * ρ ^ 2 / r ^ 2) d w r := by
  filter_upwards [h, hR.eventually_gt_atTop 0] with n ⟨oL, hn⟩ hRn
  refine ⟨oL, hn.mono (fun z hz => ?_) le_rfl (le_of_eq (by field_simp))⟩
  have h1 := hw ((mem_disk hRn).1 hz)
  rw [mem_slab] at h1 ⊢
  rw [pos_scale hRn.ne', lvl_scale hRn.ne', abs_mul, abs_of_pos hRn]
  exact ⟨mul_le_mul_of_nonneg_left h1.1 hRn.le, mul_le_mul_of_nonneg_left h1.2.1 hRn.le, mul_le_mul_of_nonneg_left h1.2.2 hRn.le⟩
theorem common_disk {l a c t ρ₁ ρ₂ : ℝ} (hl : 0 < l) (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ l / 2) (ht2 : t ≤ (c / 2 - a) / 2) (hρ : 0 < ρ₁) (h1 : ρ₁ ≤ 2 * ρ₂)
    (h2 : ρ₂ ≤ ρ₁) (x : R2d) (φ : ℝ) :
    Metric.closedBall (pt x φ 0 ((a + c / 2) / 2 * ρ₁)) (t * ρ₁) ⊆ slab x φ (l * ρ₁) (a * ρ₁) (c * ρ₁) ∩ slab x φ (l * ρ₂) (a * ρ₂) (c * ρ₂) := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have h3 := (abs_pos_sub_le x φ _ _).trans hz
  have h4 := (abs_lvl_sub_le x φ _ _).trans hz
  rw [pos_pt, sub_zero] at h3
  rw [lvl_pt, abs_le] at h4
  have hc : 0 < c := by linarith
  have e1 : t * ρ₁ ≤ l / 2 * ρ₁ := mul_le_mul_of_nonneg_right ht1 hρ.le
  have e2 : t * ρ₁ ≤ (c / 2 - a) / 2 * ρ₁ := mul_le_mul_of_nonneg_right ht2 hρ.le
  have e3 : l * ρ₁ ≤ l * (2 * ρ₂) := mul_le_mul_of_nonneg_left h1 hl.le
  have e4 : c * ρ₁ ≤ c * (2 * ρ₂) := mul_le_mul_of_nonneg_left h1 hc.le
  have e5 : a * ρ₂ ≤ a * ρ₁ := mul_le_mul_of_nonneg_left h2 ha.le
  have e6 : 0 < l * ρ₁ := mul_pos hl hρ
  have e7 : 0 < c * ρ₁ := mul_pos hc hρ
  refine ⟨(mem_slab ..).2 ⟨?_, ?_, ?_⟩, (mem_slab ..).2 ⟨?_, ?_, ?_⟩⟩ <;> linarith [h4.1, h4.2]
theorem step (D5 : LatticeUnique) {l a c : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : 2 * a < c) : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₁ > 0,
    ∀ {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d}, Tendsto R atTop atTop → (∀ n, Sep (Y n : Set R2d)) →
      ∀ {σ : ℝ} {d₁ d₂ : ℕ → ℝ} {x : R2d} {φ ρ₁ ρ₂ : ℝ}, 0 ≤ σ → σ ≤ σa → 0 < ρ₁ → ρ₁ ≤ 2 * ρ₂ → ρ₂ ≤ ρ₁ →
        FitsSlab R Y o σ ε₁ d₁ x φ l a c ρ₁ → FitsSlab R Y o σ ε₁ d₂ x φ l a c ρ₂ →
        ∀ᶠ n in atTop, R n * tiltDist (d₂ n) (d₁ n) ≤ C * σ / ρ₁ := by
  obtain ⟨σa, hσa, C, hC, hD⟩ := exists_near_const D5
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t > 0, t ≤ l / 2 ∧ t ≤ (c / 2 - a) / 2 := ⟨min (l / 2) ((c / 2 - a) / 2), lt_min (by positivity) (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨σa, hσa, C / t, by positivity, t ^ 2 / 100, by positivity, fun {R Y o} hR hsep {σ d₁ d₂ x φ ρ₁ ρ₂} hσ0 hσ hρ h1 h2 f1 f2 => ?_⟩
  have hd := common_disk hl ha ht ht1 ht2 hρ h1 h2 x φ
  have hr : 0 < t * ρ₁ := mul_pos ht hρ
  have g1 := fitsAt_of_fitsSlab hR f1 hr (hd.trans Set.inter_subset_left)
  have g2 := fitsAt_of_fitsSlab hR f2 hr (hd.trans Set.inter_subset_right)
  have hρ2 : ρ₂ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  refine (hD hR hsep hσ0 hσ g2 g1 hr subset_rfl subset_rfl ?_ ?_).mono fun n hn => hn.trans (le_of_eq (by field_simp))
  · rw [div_mul_cancel₀ _ (by positivity)]
    calc t ^ 2 / 100 * ρ₂ ^ 2 ≤ t ^ 2 / 100 * ρ₁ ^ 2 := mul_le_mul_of_nonneg_left hρ2 (by positivity)
      _ = (t * ρ₁) ^ 2 / 100 := by ring
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)
theorem halving {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {Q : ℝ → (ℕ → ℝ) → Prop} {D : ℕ → ℝ} {ρ₀ B K₀ : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d)
    (hstep : ∀ ρ₁ ρ₂ d₁ d₂, 0 < ρ₁ → ρ₁ ≤ ρ₀ → ρ₁ ≤ 2 * ρ₂ → ρ₂ ≤ ρ₁ → Q ρ₁ d₁ → Q ρ₂ d₂ → ∀ᶠ n in atTop, R n * tiltDist (d₂ n) (d₁ n) ≤ B / ρ₁)
    {d₀ : ℕ → ℝ} (h0 : Q ρ₀ d₀) (hd₀ : ∀ᶠ n in atTop, R n * tiltDist (d₀ n) (D n) ≤ K₀) {ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
  have tri : ∀ {d d' : ℕ → ℝ} {u v : ℝ}, (∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ u) → (∀ᶠ n in atTop, R n * tiltDist (d' n) (D n) ≤ v) →
      ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ v + u := by
    intro d d' u v h1 h2
    filter_upwards [h1, h2, hR.eventually_ge_atTop 0] with n h1 h2 h3
    have := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) (d' n) (D n)) h3
    rw [mul_add] at this
    linarith
  have base : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ₀ ≤ 2 * ρ → ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
    intro ρ hρ h1 h2
    obtain ⟨d, hd⟩ := hQ ρ hρ h1
    refine ⟨d, hd, (tri (hstep ρ₀ ρ d₀ d (hρ.trans_le h1) le_rfl h2 h1 h0 hd) hd₀).mono fun n hn => hn.trans ?_⟩
    have := div_le_div_of_nonneg_left hB hρ h1
    linarith
  have key : ∀ m : ℕ, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ₀ ≤ 2 ^ (m + 1) * ρ → ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
    intro m
    induction m with
    | zero => exact fun ρ hρ h1 h2 => base ρ hρ h1 (by simpa using h2)
    | succ m ih =>
      intro ρ hρ h1 h2
      rcases le_total ρ₀ (2 * ρ) with h3 | h3
      · exact base ρ hρ h1 h3
      obtain ⟨d', hd', h4⟩ := ih (2 * ρ) (by positivity) h3 (h2.trans (le_of_eq (by ring)))
      obtain ⟨d, hd⟩ := hQ ρ hρ h1
      refine ⟨d, hd, (tri (hstep (2 * ρ) ρ d' d (by positivity) h3 le_rfl (by linarith) hd' hd) h4).mono fun n hn => hn.trans (le_of_eq ?_)⟩
      field_simp
      ring
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ₀ / ρ)
  refine key m ρ hρ hρ₀ ?_
  rw [← div_le_iff₀ hρ]
  have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h10 : (0 : ℝ) < 2 ^ m := by positivity
  rw [pow_succ]
  linarith
theorem side_small {G : Set R2d} (hG : IsOpen G) {m : Measure R2d} [IsFiniteMeasure m] {E : Set R2d} {x c : R2d} {φ : ℝ} (hx : x ∈ G) (hc : c ≠ 0)
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hflat : Dens.FlatAt m x c) (hE : Dens.FillsHalf E x c) {l a c' ϑ : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c') (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆ G ∧
      m.real (slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (a * ρ) (c' * ρ) \ E) ≤ l * (c' - a) * ρ ^ 2 := by
  have hc0 := norm_pos_iff.2 hc
  obtain ⟨k, hk⟩ : ∃ k, k = l + c' + a := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; linarith
  have hca : 0 < c' - a := by linarith
  have h2 := tendsto_mul_nhdsGT (k := k) hk0
  have e1 := ((hflat.off (a / 2 / k) (by positivity)).comp h2).eventually_lt_const (show 0 < ϑ / k by positivity)
  have e2 := (hE.comp h2).eventually_lt_const (show 0 < l * (c' - a) / k ^ 2 by positivity)
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 hG x hx
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < s / k := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  have hinner : ∀ z, (inner ℝ (z - x) c : ℝ) = ‖c‖ * lvl x φ z := by
    intro z
    have h3 : c = ‖c‖ • e (φ + π / 2) := by
      rw [← hν, smul_inv_smul₀ hc0.ne']
    conv_lhs => rw [h3]
    rw [inner_smul_right, lvl]
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ρ h3 h4 h5 hρ
  have hρ : 0 < ρ := hρ
  have haρ : 0 < a * ρ := mul_pos ha hρ
  have hkρ : k * ρ = l * ρ + c' * ρ + a * ρ := by rw [hk]; ring
  have hcρ : 0 < c' * ρ := mul_pos (by linarith) hρ
  have hkpos : 0 < k * ρ := mul_pos hk0 hρ
  have hsub : slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆ Metric.closedBall x (k * ρ) := fun z hz =>
    mem_ball_of_slab hz (k := (c' + a / 2) * ρ) (by linarith) le_rfl (by linarith)
  refine ⟨hsub.trans (Metric.closedBall_subset_ball ?_ |>.trans hsG), ?_, ?_⟩
  · rw [lt_div_iff₀ hk0] at h5
    linarith
  · rw [Function.comp_apply, div_lt_iff₀ hkpos] at h3
    suffices h5 : slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆
        {z ∈ Metric.closedBall x (k * ρ) | a / 2 / k * (k * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} from
      lt_of_le_of_lt (measureReal_mono h5) (h3.trans_le (le_of_eq (by field_simp)))
    intro z hz
    refine ⟨hsub hz, ?_⟩
    rw [hν]
    change _ ≤ |lvl x φ z|
    rw [mem_slab] at hz
    have h6 : a / 2 / k * (k * ρ) = a / 2 * ρ := by field_simp
    rw [h6]
    exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h5 : slab x φ (l * ρ) (a * ρ) (c' * ρ) ⊆ {z | z ∈ Metric.ball x (k * ρ) ∧ 0 < (inner ℝ (z - x) c : ℝ)} from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans (show {z | z ∈ Metric.ball x (k * ρ) ∧ 0 < (inner ℝ (z - x) c : ℝ)} ⊆ Metric.ball x (k * ρ) from fun _ hz => hz.1))).trans_lt (measure_ball_lt_top (x := x) (r := k * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by field_simp)))
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball (show l * ρ + c' * ρ < k * ρ by linarith) (mem_ball_of_slab hz (k := c' * ρ) (by linarith) le_rfl le_rfl)
    · rw [hinner]
      rw [mem_slab] at hz
      exact mul_pos hc0 (by linarith [hz.2.1])
end Co
open Co
theorem sideFits_of (hcol : CollarFits) (D5 : LatticeUnique) : SideFits := by
  intro G R Y o tri μ _ h K j x c φ hx hc hν hflat hE l a c' σ ε η hl ha hac hσ hε hη
  obtain ⟨b, hb1, hb2⟩ : ∃ b, c' ≤ b ∧ 2 * a < b := ⟨max c' (3 * a), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := step D5 hl ha hb2
  obtain ⟨σ₁, hσ₁, hs1, hs2, hs3⟩ : ∃ σ₁ > 0, σ₁ ≤ σ ∧ σ₁ ≤ σa ∧ C * σ₁ ≤ η / 2 := by
    refine ⟨min (min σ σa) (η / (2 * (C + 1))), lt_min (lt_min hσ hσa) (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min σ σa) (η / (2 * (C + 1))) ≤ η / (2 * (C + 1)) := min_le_right _ _
    calc C * min (min σ σa) (η / (2 * (C + 1))) ≤ (C + 1) * (η / (2 * (C + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  have hε₂ : 0 < min ε ε₁ := lt_min hε hε₁
  obtain ⟨ϑ, hϑ, hfit⟩ := hcol l a b (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) hε₂
  obtain ⟨ρ₀, hρ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (side_small h.isOpen hx hc hν hflat hE hl ha (show a < b by linarith) hϑ)
  have hρ₀ : 0 < ρ₀ := hρ₀
  let Q : ℝ → (ℕ → ℝ) → Prop := fun ρ d => FitsSlab R Y o σ₁ (min ε ε₁) d x φ l a b ρ
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d ∧ Limit.Near R d (K.dir j) := by
    intro ρ hρ h1
    obtain ⟨g1, g2, g3⟩ := hsmall ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, hn j g3⟩
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  have hhalf := fun {ρ : ℝ} => halving (ρ := ρ) h.top (Q := Q) (D := K.dir j) (ρ₀ := ρ₀) (B := C * σ₁) (K₀ := K₀) (by positivity)
    (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le hs2 g1 g3 g4
      (q1.weaken h.top g1.le le_rfl (min_le_right _ _) le_rfl) (q2.weaken h.top (by linarith) le_rfl (min_le_right _ _) le_rfl)) h0 hK₀
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < η / (2 * (|K₀| + 1)) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hρ₀, e1] with ρ hρ h2
  obtain ⟨d, hd, hd'⟩ := hhalf hρ.1 hρ.2
  have hρ0 : 0 < ρ := hρ.1
  refine ⟨d, hd'.mono fun n hn => ?_, FitsSlab.weaken h.top hd hρ0.le hs1 (min_le_left _ _) hb1⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ0.le
  have h4 : ρ * (K₀ + C * σ₁ / ρ) = ρ * K₀ + C * σ₁ := by field_simp
  rw [lt_div_iff₀ (by positivity)] at h2
  have h5 : ρ * K₀ ≤ ρ * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le
  rw [h4] at h3
  calc R n * ρ * tiltDist (d n) (K.dir j n) = ρ * (R n * tiltDist (d n) (K.dir j n)) := by ring
    _ ≤ η := by linarith
theorem sideFits : SideFits := sideFits_of collarFits latticeUnique
theorem sideFits_below {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (hs : SideFits) (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (i : K.ι) {x c : R2d} {φ : ℝ} (hx : x ∈ G) (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2))
    (hflat : Dens.FlatAt μ x c) (hE : Dens.FillsHalf (K.E i) x (-c)) {l a c' σ ε η : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c') (hσ : 0 < σ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir i n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l (-c') (-a) ρ := by
  filter_upwards [hs h K i x (-c) (φ + π) hx (neg_ne_zero.2 hc) (normal_neg hν) (flatAt_neg hflat) hE l a c' σ ε η hl ha hac hσ hε hη] with ρ ⟨d, h1, h2⟩
  refine ⟨d, h1, fitsSlab_flip.1 ?_⟩
  rwa [neg_neg, neg_neg]
end
end E99Hoop.Box
end

section -- E99Hoop.Rim.RunLattice
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
noncomputable section
open St
theorem St.disk_in_strip {A : Finset R2d} (H : RimData A) {ι : ℝ} (h0 : 0 < ι) (h1 : ι ≤ 1 / 100) (a : ℤ) {N : ℕ} (hN : 200 ≤ N) (hND : (N : ℝ) ≤ H.D / 1000) :
    ∃ c : R2d, Metric.closedBall c (ι * N / 4) ⊆ H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N := by
  have hD := D_pos H
  have hN' : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have g1 : ι * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right h1 (by linarith)
  have g0 : 0 < ι * N := by positivity
  have g2 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
  have g3 : (N : ℝ) / 2 - 1 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N / 2) + 1 := by omega
    have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have e1 : (((a + (N / 2 : ℕ) : ℤ)) : ℝ) = a + ((N / 2 : ℕ) : ℝ) := by push_cast; rfl
  refine ⟨W H (a + (N / 2 : ℕ)) (17 / 10 * (ι * N)), fun z hz => ?_⟩
  have hz' := Metric.mem_closedBall.1 hz
  constructor
  · refine mem_band_W H (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith) (by linarith) ?_ hz'
    · rw [e1]
      linarith
    · rw [e1]
      linarith
    · exact ball_W H _ (by linarith) (by linarith [radius_lo H (a + (N / 2 : ℕ))]) (Metric.closedBall_subset_closedBall (by linarith) hz)
  · refine mem_ends_W H (by linarith) (by linarith) (by linarith) ?_ ?_ hz'
    · rw [e1]
      linarith
    · rw [e1]
      linarith
theorem runLattice : RunLattice := by
  obtain ⟨σa, hσa, Ha, C, huniq⟩ := latticeUnique
  obtain ⟨c₁, hc0, hc1, hc2, hc3⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ c₁ ≤ σa ∧ 8 * |C| * c₁ ≤ 1 := by
    have h0 : 0 < 8 * (|C| + 1) := by positivity
    refine ⟨min 1 (min σa (1 / (8 * (|C| + 1)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min 1 (min σa (1 / (8 * (|C| + 1)))) ≤ 1 / (8 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ h0] at h1
    have h2 : 0 < min 1 (min σa (1 / (8 * (|C| + 1)))) := by positivity
    linarith
  refine ⟨c₁, hc0, hc1, fun ι hι hι' η hη hη' => ?_⟩
  have hσ : 0 < c₁ * ι * η := by positivity
  obtain ⟨ϑ, hϑ, N₀, hstrip⟩ := stripLattice ι (2 * ι) hι (by linarith) (by linarith) (c₁ * ι * η) hσ (c₁ * ι * η * ι ^ 2) (by positivity)
  refine ⟨ϑ, hϑ, max N₀ (max 200 (4 * Ha / ι)), fun A H a N hN hND => ⟨fun hcl => ?_, fun θ θ' p p' hf hf' => ?_⟩⟩
  · have h1 : 3 / 2 * (2 * ι) * (N : ℝ) = 3 * ι * N := by ring
    have h2 := hstrip A H a N ((le_max_left _ _).trans hN) hND
    rw [h1] at h2
    exact h2 hcl
  · have h200 : (200 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hHa : Ha ≤ ι * N / 4 := by
      have := (div_le_iff₀ hι).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      linarith
    obtain ⟨c, hc⟩ := disk_in_strip H hι hι' a (by exact_mod_cast h200) hND
    have hιη : ι * η ≤ 1 / 10000 := by
      have := mul_le_mul hι' hη'.le hη.le (by norm_num)
      linarith
    have hσ1 : c₁ * ι * η ≤ 1 / 10000 := by
      rw [mul_assoc]
      have := mul_le_mul hc1 hιη (by positivity) zero_le_one
      linarith
    have hσ2 : c₁ * ι * η ≤ σa := by
      rw [mul_assoc]
      have := mul_le_mul_of_nonneg_left (hιη.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1)) hc0.le
      linarith
    have hm : c₁ * ι * η * ι ^ 2 * (N : ℝ) ^ 2 ≤ (ι * N / 4) ^ 2 / 100 := by
      have := mul_le_mul_of_nonneg_right hσ1 (sq_nonneg (ι * N))
      nlinarith [sq_nonneg (ι * N)]
    have h1 := huniq A c (ι * N / 4) (c₁ * ι * η) θ θ' p p' hHa (by positivity) hσ.le hσ2 H.hoop.sep (hf.mono hc le_rfl hm) (hf'.mono hc le_rfl hm)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : C * c₁ ≤ |C| * c₁ := mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    have h3 := mul_le_mul_of_nonneg_right (show 8 * (C * c₁) ≤ 1 by linarith) (show 0 ≤ ι * η * N by positivity)
    linarith
end
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.StripMain
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.ShortRun
noncomputable section
namespace St
structure Data (b σ₀ : ℝ) (K : ℕ) (p₁ p₂ q₁ q₂ κ : ℝ) (W : Finset ℕ) (M : ℝ) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (S θ : ℝ) (θW : ℕ → ℝ) : Prop where
  sep : Sep (Y : Set R2d)
  del : IsDelaunay Y 𝒯
  adm : ∀ T ∈ 𝒯, AdmissibleF T
  sub : cbox 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y
  fitQ : ∃ o : R2d, Fits (unitLattice θ o) (Y : Set R2d) (cbox (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2)
  exQ : exIn 𝒯 (cbox (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S
  fitP : ∀ k ∈ W, ∃ o : R2d, Fits (unitLattice (θW k) o) (Y : Set R2d) (cbox ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2)
  exP : ∀ k ∈ W, exIn 𝒯 (cbox ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S
  far : ∀ k ∈ W, M ≤ S * tiltDist (θW k) θ
theorem FluxLe.mono {b : ℝ} {G U : Set R2d} {μ : Measure R2d} {E : Set R2d} (h : FluxLe b G μ E) (hU : U ⊆ G) : FluxLe b U μ E :=
  fun f hf hf0 v hv => h f ⟨hf.smooth, hf.compact, hf.supp.trans hU⟩ hf0 v hv
theorem exIn_scaled_le {𝒯 : Finset (Finset R2d)} (ha : ∀ T ∈ 𝒯, AdmissibleF T) {S : ℝ} (hS : 0 < S) (t₁ t₂ y₁ y₂ : ℝ) :
    exIn 𝒯 (scaled S (box t₁ t₂ y₁ y₂)) ≤ exIn 𝒯 (cbox (t₁ * S) (t₂ * S) (y₁ * S) (y₂ * S)) :=
  exIn_mono (scaled_box_subset hS _ _ _ _) fun T hT _ => (ha T hT).exF_nonneg
theorem mass_le {μ : Measure R2d} {G : Set R2d} {R : ℕ → ℝ} {𝒯 : ℕ → Finset (Finset R2d)} (hR : ∀ n, 0 < R n) (ha : ∀ n, ∀ T ∈ 𝒯 n, AdmissibleF T)
    (hlsc : ∀ U : Set R2d, IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * R n ≤ exIn (𝒯 n) (scaled (R n) U)) {t₁ t₂ y₁ y₂ c : ℝ}
    (hU : box t₁ t₂ y₁ y₂ ⊆ G) (hc : ∀ n, exIn (𝒯 n) (cbox (t₁ * R n) (t₂ * R n) (y₁ * R n) (y₂ * R n)) ≤ c * R n) : μ.real (box t₁ t₂ y₁ y₂) ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n, hn⟩ := (hlsc _ (isOpen_box t₁ t₂ y₁ y₂) hU δ hδ).exists
  have h1 := le_of_mul_le_mul_right (hn.trans ((exIn_scaled_le (ha n) (hR n) _ _ _ _).trans (hc n))) (hR n)
  linarith
theorem numbers {b h w K : ℝ} (hb : 0 < b) (hh : 0 < h) (hw : K / 2 ≤ w) (hK : 0 < K) : b * h / 4 < b * (h - 200 * π * (K * h / 4000) / w) := by
  have hw0 : 0 < w := by linarith
  have h1 : 200 * π * (K * h / 4000) / w ≤ 0.32 * h := by
    rw [div_le_iff₀ hw0]
    have h2 : 200 * π * (K * h / 4000) ≤ 0.16 * (K * h) := by nlinarith [Real.pi_lt_d2, mul_pos hK hh]
    nlinarith [mul_le_mul_of_nonneg_left hw hh.le]
  nlinarith [mul_pos hb hh, mul_le_mul_of_nonneg_left h1 hb.le]
theorem limit_cost {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : ∃ σa > 0, ∀ {K : ℕ} {p₁ p₂ q₁ q₂ κ : ℝ} {W : Finset ℕ}, 0 < κ → κ < 1 / 4 →
    p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → (∀ k ∈ W, k < K) → 0 < K →
    ∀ {M S θ : ℕ → ℝ} {Y : ℕ → Finset R2d} {𝒯 : ℕ → Finset (Finset R2d)} {θW : ℕ → ℕ → ℝ} {B : ℝ}, Tendsto M atTop atTop → Tendsto S atTop atTop → (∀ n, 0 < S n) →
      (∀ n, Data b σa K p₁ p₂ q₁ q₂ κ W (M n) (Y n) (𝒯 n) (S n) (θ n) (θW n)) → (∀ n, exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) ≤ B * S n) →
      ∀ δ > 0, ∃ n, (b * (1 - 2 * κ) * W.card - δ) * S n ≤ exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) := by
  obtain ⟨σa, hσa, c, harea⟩ := area_le
  refine ⟨σa, hσa, fun {K p₁ p₂ q₁ q₂ κ W} hκ hκ4 hp hpq hq hW hK {M S θ Y 𝒯 θW B} hM hS hS0 hD hB δ hδ => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcb : ∀ n, scaled (S n) (box 0 K p₁ q₂) ⊆ cbox 0 (K * S n) (p₁ * S n) (q₂ * S n) := fun n => by
    have h := scaled_box_subset (hS0 n) 0 K p₁ q₂
    rwa [zero_mul] at h
  have hex : ∀ n, exIn (𝒯 n) (scaled (S n) (box 0 K p₁ q₂)) ≤ exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) := fun n =>
    exIn_mono (hcb n) fun T hT _ => ((hD n).adm T hT).exF_nonneg
  obtain ⟨ψ, hψ, μ, hμ, E, hE, -, hflux, hlsc, hnear, hfar⟩ := h1 Y 𝒯 S θ (box 0 K p₁ q₂) B (isOpen_box _ _ _ _) (isBounded_box _ _ _ _) (fun n => (hD n).sep)
    (fun n => (hD n).del) (fun n => (hD n).adm) hS (fun n => (hcb n).trans (hD n).sub) fun n => (hex n).trans (hB n)
  have hRt : Tendsto (fun n => S (ψ n)) atTop atTop := hS.comp hψ.tendsto_atTop
  have hMt : Tendsto (fun n => M (ψ n)) atTop atTop := hM.comp hψ.tendsto_atTop
  have hR0 : ∀ n, 0 < S (ψ n) := fun n => hS0 _
  have hQG : box κ (K - κ) q₁ q₂ ⊆ box 0 K p₁ q₂ := box_subset hκ.le (by linarith) (by linarith) le_rfl
  have aQ : volume (box κ (K - κ) q₁ q₂ \ E) ≤ ENNReal.ofReal (200 * π * (K * (q₂ - q₁) / 4000)) := by
    refine harea (R := fun n => S (ψ n)) (Y := fun n => Y (ψ n)) (t := fun n => θ (ψ n))
      (V := fun n => cbox (κ * S (ψ n)) ((K - κ) * S (ψ n)) (q₁ * S (ψ n)) (q₂ * S (ψ n))) hRt (fun n => (hD _).sep) (isOpen_box κ (K - κ) q₁ q₂)
      (fun z hz => hz.1) (fun n => scaled_box_subset (hR0 n) _ _ _ _) (fun n => (hD _).fitQ) ?_
    filter_upwards [hfar] with z hz hzP
    obtain ⟨s₀, hs₀, h3⟩ := hz ⟨hQG hzP.1, hzP.2⟩ σa hσa (1 / 100) (by norm_num)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    filter_upwards [h3 s hs hss (c / s + 1)] with n hn
    obtain ⟨θ', o, h4, h5⟩ := hn
    exact ⟨θ', o, h4, by linarith⟩
  have mQ : μ.real (box κ (K - κ) q₁ q₂) ≤ b * (q₂ - q₁) / 4 := mass_le hR0 (fun n => (hD _).adm) hlsc hQG fun n => (hD _).exQ
  have hkK : ∀ k ∈ W, (k : ℝ) + 1 ≤ K := fun k hk => by exact_mod_cast hW k hk
  have hPG : ∀ k ∈ W, box (k + κ) (k + 1 - κ) p₁ p₂ ⊆ box 0 K p₁ q₂ := fun k hk =>
    box_subset (by positivity) (by linarith [hkK k hk]) le_rfl (by linarith)
  have aP : ∀ k ∈ W, volume (box (k + κ) (k + 1 - κ) p₁ p₂ \ Eᶜ) ≤ ENNReal.ofReal (200 * π * (1 * (p₂ - p₁) / 4000)) := by
    intro k hk
    refine harea (R := fun n => S (ψ n)) (Y := fun n => Y (ψ n)) (t := fun n => θW (ψ n) k)
      (V := fun n => cbox ((k + κ) * S (ψ n)) ((k + 1 - κ) * S (ψ n)) (p₁ * S (ψ n)) (p₂ * S (ψ n))) hRt (fun n => (hD _).sep)
      (isOpen_box (k + κ) (k + 1 - κ) p₁ p₂) (fun z hz => hz.1) (fun n => scaled_box_subset (hR0 n) _ _ _ _)
      (fun n => by rw [one_mul]; exact (hD _).fitP k hk) ?_
    filter_upwards [hnear] with z hz hzP
    obtain ⟨s₀, hs₀, h3⟩ := hz (not_not.1 hzP.2) σa hσa (1 / 100) (by norm_num)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨C, h4⟩ := h3 s hs hss
    filter_upwards [h4, hMt.eventually_gt_atTop (c / s + C)] with n hn hMn
    obtain ⟨θ', o, h5, h6⟩ := hn
    refine ⟨θ', o, h5, ?_⟩
    have h7 := (hD (ψ n)).far k hk
    have h8 := mul_le_mul_of_nonneg_left (tiltDist_triangle (θW (ψ n) k) θ' (θ (ψ n))) (hR0 n).le
    rw [tiltDist_comm (θW (ψ n) k) θ'] at h8
    linarith
  have mP : ∀ k ∈ W, μ.real (box (k + κ) (k + 1 - κ) p₁ p₂) ≤ b * (p₂ - p₁) / 4 := fun k hk =>
    mass_le hR0 (fun n => (hD _).adm) hlsc (hPG k hk) fun n => (hD _).exP k hk
  have hI : ∀ k : ℕ, MeasurableSet (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ)) := fun k => measurableSet_Ioo
  have c1 : ∀ k ∈ W, volume (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : R2d) ∈ E} = 0}) = 0 := by
    intro k hk
    by_contra hne
    have h3 := level_cost h2 hb hμ hE (Or.inl rfl) (a := 200 * π * (K * (q₂ - q₁) / 4000)) (show κ < K - κ by linarith) hq (FluxLe.mono hflux hQG)
      (by have := sub_pos.2 hq; positivity) aQ ((hI k).inter (measurable_col hE p₁ q₂ (measurableSet_singleton 0)))
      (fun t ht => ⟨by linarith [ht.1.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith [ht.1.2, hkK k hk]⟩) hne
      fun t ht => measure_mono_null (fun y hy => by exact ⟨⟨by linarith [hy.1.1], hy.1.2⟩, hy.2⟩) ht.2
    have h4 := numbers (w := K - κ - κ) hb (sub_pos.2 hq) (by linarith) (by linarith : (0 : ℝ) < K)
    linarith
  have c2 : ∀ k ∈ W, volume (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : R2d) ∈ Eᶜ} = 0}) = 0 := by
    intro k hk
    by_contra hne
    have h3 := level_cost h2 hb hμ hE (Or.inr rfl) (a := 200 * π * (1 * (p₂ - p₁) / 4000)) (show (k : ℝ) + κ < k + 1 - κ by linarith) hp
      (FluxLe.mono hflux (hPG k hk)) (by have := sub_pos.2 hp; positivity) (aP k hk) ((hI k).inter (measurable_col hE.compl p₁ q₂ (measurableSet_singleton 0)))
      (fun t ht => ht.1) hne fun t ht => measure_mono_null (fun y hy => by exact ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, hy.2⟩) ht.2
    have h4 := numbers (w := k + 1 - κ - (k + κ)) hb (sub_pos.2 hp) (by linarith) one_pos
    linarith [mP k hk]
  set T : Set ℝ := ⋃ k ∈ W, Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) with hT
  have hTm : MeasurableSet T := W.measurableSet_biUnion fun k _ => hI k
  have hTs : T ⊆ Set.Ioo 0 (K : ℝ) := by
    intro t ht
    obtain ⟨k, hk, h3⟩ := Set.mem_iUnion₂.1 ht
    exact ⟨by linarith [h3.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith [h3.2, hkK k hk]⟩
  have hTv : volume.real T = (1 - 2 * κ) * W.card := by
    rw [hT, measureReal_biUnion_finset ?_ (fun k _ => hI k) fun k _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top]
    · have h3 : ∀ k ∈ W, volume.real (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ)) = 1 - 2 * κ := fun k _ => by
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun t h3 h4 => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · have h5 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [h3.2, h4.1]
      · have h5 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith [h4.2, h3.1]
  have hae : ∀ᵐ t, ∀ k ∈ W, t ∉ Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : R2d) ∈ E} = 0} ∧
      t ∉ Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : R2d) ∈ Eᶜ} = 0} :=
    (Finset.eventually_all W).2 fun k hk => (measure_eq_zero_iff_ae_notMem.1 (c1 k hk)).and (measure_eq_zero_iff_ae_notMem.1 (c2 k hk))
  have h3 := (h2 b μ E 0 K p₁ q₂ hb hμ hE (by linarith) (by linarith) hflux).1 T hTm hTs (by
    filter_upwards [hae] with t ht htT
    obtain ⟨k, hk, h3⟩ := Set.mem_iUnion₂.1 htT
    exact ⟨fun h => (ht k hk).1 ⟨h3, h⟩, fun h => (ht k hk).2 ⟨h3, h⟩⟩)
  rw [hTv] at h3
  obtain ⟨n, hn⟩ := (hlsc _ (isOpen_box 0 K p₁ q₂) subset_rfl δ hδ).exists
  refine ⟨ψ n, le_trans (mul_le_mul_of_nonneg_right ?_ (hR0 n).le) (hn.trans (hex _))⟩
  linarith
theorem core {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : ∃ σ₀ > 0, ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ) (W : Finset ℕ), 0 < κ → κ < 1 / 4 →
    p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ, 0 < S₀ ∧ ((∀ k ∈ W, k < K) →
      ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (S θ : ℝ) (θW : ℕ → ℝ), S₀ ≤ S → Data b σ₀ K p₁ p₂ q₁ q₂ κ W M Y 𝒯 S θ θW →
        (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S))) := by
  classical
  obtain ⟨σa, hσa, hlim⟩ := limit_cost hb h1 h2
  refine ⟨σa, hσa, fun K p₁ p₂ q₁ q₂ κ δ W hκ hκ4 hp hpq hq hδ => ?_⟩
  by_cases hW : ∀ k ∈ W, k < K
  swap
  · exact ⟨0, 1, one_pos, fun h => absurd h hW⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · refine ⟨0, 1, one_pos, fun _ Y 𝒯 S θ θW hS hD => ?_⟩
    have hW0 : W = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
      have := hW k hk
      omega
    have h3 : 0 ≤ exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S)) := by
      unfold exIn
      exact Finset.sum_nonneg fun T hT => (hD.adm T (Finset.mem_filter.1 hT).1).exF_nonneg
    refine le_trans ?_ h3
    rw [hW0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
    nlinarith
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (S θ : ℝ) (θW : ℕ → ℝ), (n : ℝ) + 1 ≤ S ∧ Data b σa K p₁ p₂ q₁ q₂ κ W n Y 𝒯 S θ θW ∧
      exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S)) < (b * (1 - 2 * κ) * W.card - δ) * S := by
    intro n
    by_contra hno
    refine hcon ⟨n, n + 1, by positivity, fun _ Y 𝒯 S θ θW hS hD => ?_⟩
    by_contra hlt
    exact hno ⟨Y, 𝒯, S, θ, θW, hS, hD, not_le.1 hlt⟩
  choose Y 𝒯 S θ θW hS hD hlt using hex
  have hSt : Tendsto S atTop atTop := tendsto_atTop_mono (fun n => by linarith [hS n]) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := hlim hκ hκ4 hp hpq hq hW hK tendsto_natCast_atTop_atTop hSt (fun n => by linarith [hS n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hD
    (fun n => (hlt n).le) δ hδ
  exact absurd (hlt n) (not_lt.2 hn)
end St
theorem stripPrice_of {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : StripPrice b := by
  classical
  obtain ⟨σ₀, hσ₀, hcore⟩ := St.core hb h1 h2
  refine ⟨σ₀, hσ₀, fun K p₁ p₂ q₁ q₂ κ δ hκ hκ4 _ hp hpq hq hδ => ?_⟩
  choose M S₀ hS₀ hcost using fun W : Finset ℕ => hcore K p₁ p₂ q₁ q₂ κ δ W hκ hκ4 hp hpq hq hδ
  refine ⟨∑ W ∈ (Finset.range K).powerset, |M W|, ∑ W ∈ (Finset.range K).powerset, S₀ W, fun Y 𝒯 z₀ φ S θ o W θW oW hS hsep hdel hadm hsub hfit hex hW => ?_⟩
  have hWK : W ∈ (Finset.range K).powerset := Finset.mem_powerset.2 fun k hk => Finset.mem_range.2 (hW k hk).1
  have hM' : M W ≤ ∑ W ∈ (Finset.range K).powerset, |M W| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun W => |M W|) (fun _ _ => abs_nonneg _) hWK)
  have hS' : S₀ W ≤ S := (Finset.single_le_sum (f := S₀) (fun W _ => (hS₀ W).le) hWK).trans hS
  have h3 := hcost W (fun k hk => (hW k hk).1) (Box.Mo.mv (St.fr z₀ φ) Y) (Box.Mo.mvT (St.fr z₀ φ) 𝒯) S (θ - φ) (fun k => θW k - φ) hS'
    { sep := Box.Mo.sep_mv hsep
      del := Box.Mo.isDelaunay_mv hdel
      adm := St.fr_admissible z₀ φ hadm
      sub := St.fr_hull hsub
      fitQ := ⟨_, St.fr_fits hfit⟩
      exQ := by rw [St.fr_exIn hdel]; exact hex
      fitP := fun k hk => ⟨_, St.fr_fits (hW k hk).2.1⟩
      exP := fun k hk => by rw [St.fr_exIn hdel]; exact (hW k hk).2.2.1
      far := fun k hk => by
        rw [sub_eq_add_neg, sub_eq_add_neg, Box.Mo.tiltDist_add_right]
        exact hM'.trans (hW k hk).2.2.2 }
  rwa [St.fr_exIn hdel] at h3
end
end E99Hoop.ShortRun
end

section -- E99Hoop.Exchange.RimBound
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop.Exchange
noncomputable section
def cellOf (α : ℤ → ℝ) (N Q j : ℕ) : ℕ := ⌊(bd α N j - α 0) / (2 * π / Q)⌋₊
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {N Q : ℕ}
theorem cellOf_spec (hα : IsAngles k v α) (hQ : 0 < Q) {j : ℕ} (hj : j < k / N) : cellOf α N Q j < Q ∧
    α 0 + cellOf α N Q j * (2 * π / Q) ≤ bd α N j ∧ bd α N j < α 0 + (cellOf α N Q j + 1) * (2 * π / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by have := Real.pi_pos; positivity
  obtain ⟨h1, h2⟩ := bd_mem_round hα hj
  have h0 : 0 ≤ (bd α N j - α 0) / (2 * π / Q) := div_nonneg (by linarith) hL.le
  refine ⟨?_, ?_, ?_⟩
  · rw [cellOf, Nat.floor_lt h0, div_lt_iff₀ hL, mul_div_cancel₀ _ hQ'.ne']
    linarith
  · have := (le_div_iff₀ hL).1 (Nat.floor_le h0)
    rw [cellOf]
    linarith
  · have := (div_lt_iff₀ hL).1 (Nat.lt_floor_add_one ((bd α N j - α 0) / (2 * π / Q)))
    rw [cellOf]
    linarith
def CellWalls (a θ : ℝ) (N Q : ℕ) (B η : ℝ) (c : ℕ → ℝ) (g : ℕ → Prop) : Prop :=
  ∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ (o : R2d) (P : Set R2d), Tile (θ - (x + π)) P →
    ∃ V : Finset R2d, InBox N B V ∧ volume.real (blockBad (θ - (x + π)) o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)
def perCell (D : ℝ) (N Q : ℕ) : ℝ := (D / 2 * (2 * π / Q) + 10 * (D / √√D)) / N + 1
theorem rim_bound {n : ℕ} {o : R2d} {B η β θ : ℝ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯)
    (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set R2d)) {P : Set R2d} (hP : Tile θ P) (o₀ : R2d)
    (hN : 4 ≤ N) (hB0 : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hβ : 0 < β) (hB : Blocks A v α N B η β) (hQ : 0 < Q)
    {c : ℕ → ℝ} {g : ℕ → Prop} (hc : ∀ q, 0 ≤ c q ∧ c q ≤ 9) (hc9 : ∀ q < Q, ¬ g q → c q = 9) (hw : CellWalls (α 0) θ N Q B η c g)
    {U M In : Finset ℕ} (hIn : ∀ j < k / N, j ∈ In ∨ cellOf α N Q j ∈ U ∨ cellOf α N Q j ∈ M)
    {K : Finset R2d} (hKs : Sep (K : Set R2d)) (hKi : ∀ p ∈ K, p ∈ interior (convexHull ℝ (A : Set R2d)))
    (hKw : ∀ j < k / N, cellOf α N Q j ∈ U → ∀ p, 1 ≤ bf v α N η j p 0 → bf v α N η j p 0 ≤ N - 1 → -B ≤ bf v α N η j p 1 → bf v α N η j p 1 ≤ 0 →
      ∀ q ∈ K, 1 ≤ dist p q) {Kb : Set R2d} (hKb : volume Kb ≠ ⊤)
    (hK1 : ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∈ unitLattice θ o₀, z - x ∈ P → (∃ p ∈ K, dist x p < 1) → z ∈ Kb)
    (hK2 : ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∈ unitLattice θ o₀, z - x ∈ P → x ∉ interior (convexHull ℝ (A : Set R2d)) → ∀ j ∈ In, j < k / N →
      dist z (bv v N j) ≤ N + 8 → z ∈ Kb) :
    Ex 𝒯 ≤ N * perCell (Metric.diam (A : Set R2d)) N Q * (∑ q ∈ U, c q + 9 * M.card) + 5 * (N + 8) ^ 2 * (2 * π / β + 1) +
      (volume.real Kb - √3 / 2 * K.card + √3 / 4 * (N * In.card)) + 1 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set m := perCell (Metric.diam (A : Set R2d)) N Q with hm
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 < 2 * π / Q := by positivity
  set J := Finset.range (k / N) with hJ
  have hcount : ∀ q, q < Q → ((J.filter fun j => cellOf α N Q j = q).card : ℝ) ≤ m := by
    intro q hq
    have h1 := card_block_directions_le h hα hφ hD (N := N) (by omega) (a := α 0 + q * (2 * π / Q)) (b := α 0 + (q + 1) * (2 * π / Q))
      (by nlinarith) (by
        have : 2 * π / Q ≤ 2 * π := div_le_self (by positivity) (by exact_mod_cast hQ)
        nlinarith)
    have h2 : α 0 + (q + 1) * (2 * π / Q) - (α 0 + q * (2 * π / Q)) = 2 * π / Q := by ring
    rw [h2] at h1
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      obtain ⟨-, h3, h4⟩ := cellOf_spec hα hQ (Finset.mem_range.1 hj1)
      rw [hj2] at h3 h4
      exact Finset.mem_filter.2 ⟨hj1, h3, h4⟩
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans (hcount 0 hQ)
  set G := J.filter fun j => (Flat α N β j ∧ j ∉ In) ∧ cellOf α N Q j ∈ U ∧ g (cellOf α N Q j) with hG
  have mG : ∀ {j}, j ∈ G → j < k / N ∧ (Flat α N β j ∧ j ∉ In) ∧ cellOf α N Q j ∈ U ∧ g (cellOf α N Q j) := fun hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact ⟨Finset.mem_range.1 h1, h2⟩
  have hV : ∀ j, ∃ V : Finset R2d, j ∈ G → InBox N B V ∧
      volume.real (jBad v α N B η θ o₀ P V j) ≤ √3 / 2 * (V.card : ℝ) + N * (c (cellOf α N Q j) - √3 / 4) := by
    intro j
    by_cases hj : j ∈ G
    · obtain ⟨h1, -, -, h4⟩ := mG hj
      obtain ⟨h5, h6, h7⟩ := cellOf_spec hα hQ h1
      have ht : Tile (θ - (bd α N j + π)) (rot (-(bd α N j + π)) '' P) := by
        rw [sub_eq_add_neg]
        exact hP.rot _
      obtain ⟨V, h8, h9⟩ := hw _ h5 h4 _ h6 h7.le (bf v α N η j o₀) _ ht
      exact ⟨V, fun _ => ⟨h8, h9⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose V hV using hV
  set Ba := J.filter fun j => (cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) ∨ cellOf α N Q j ∈ M with hBa
  set St := J.filter fun j => ¬ Flat α N β j with hSt
  have hStc : (St.card : ℝ) ≤ 2 * π / β := card_not_flat_le hα N hβ
  have hmain := rim_sum h hA h𝒯 hP o₀ hN hB0 hη0 hη hB (G := G) (V := V) (fun j hj => ⟨(mG hj).1, (mG hj).2.1.1⟩) (fun j hj => (hV j hj).1)
    (r := fun j => c (cellOf α N Q j)) (fun j hj => (hV j hj).2) (Ba := Ba) (St := St) (In := In)
    (fun j hj => by
      have hjJ : j ∈ J := Finset.mem_range.2 hj
      by_cases h1 : j ∈ In
      · exact Or.inr (Or.inr (Or.inr h1))
      by_cases h2 : Flat α N β j
      · rcases hIn j hj with h3 | h3 | h3
        · exact absurd h3 h1
        · by_cases h4 : g (cellOf α N Q j)
          · exact Or.inl (Finset.mem_filter.2 ⟨hjJ, ⟨h2, h1⟩, h3, h4⟩)
          · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, Or.inl ⟨h3, h4⟩⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, Or.inr h3⟩))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨hjJ, h2⟩))))
    (fun j hj h2 => Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2⟩)) hKs hKi
    (fun p hp q hq => by
      obtain ⟨j, hj, q', hq', rfl⟩ := mem_walls.1 hq
      obtain ⟨h1, -, h3, -⟩ := mG hj
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV j hj).1.2 q' hq'
      rw [dist_comm]
      exact hKw j h1 h3 _ (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) p hp) hKb hK1
    (fun z hz x hx hzx hxi j hj _ hjk hd => hK2 z hz x hx hzx hxi j hj hjk hd)
  have s1 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + 9 * N * Ba.card ≤ N * m * (∑ q ∈ U, c q + 9 * M.card) := by
    have e1 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + 9 * N * Ba.card ≤
        ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U), (N : ℝ) * c (cellOf α N Q j) + 9 * N * (J.filter fun j => cellOf α N Q j ∈ M).card := by
      have b1 : Ba ⊆ (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) ∪ J.filter fun j => cellOf α N Q j ∈ M := by
        intro j hj
        obtain ⟨h1, h2 | h2⟩ := Finset.mem_filter.1 hj
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)
      have b2 : (Ba.card : ℝ) ≤ (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)).card + (J.filter fun j => cellOf α N Q j ∈ M).card := by
        exact_mod_cast (Finset.card_le_card b1).trans (Finset.card_union_le _ _)
      have b3 : ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)), (N : ℝ) * c (cellOf α N Q j) =
          9 * N * (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)).card := by
        rw [Finset.sum_congr rfl (g := fun _ => (N : ℝ) * 9) fun j hj => ?_, Finset.sum_const, nsmul_eq_mul]
        · ring
        · obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hj
          rw [hc9 _ (cellOf_spec hα hQ (Finset.mem_range.1 h1)).1 h3]
      have b4 : Disjoint G (J.filter fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.1 h2).2.2 (mG h1).2.2.2
      have b5 : ∑ j ∈ G, (N : ℝ) * c (cellOf α N Q j) + ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U ∧ ¬ g (cellOf α N Q j)), (N : ℝ) * c (cellOf α N Q j) ≤
          ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ U), (N : ℝ) * c (cellOf α N Q j) := by
        rw [← Finset.sum_union b4]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => mul_nonneg hN0.le (hc _).1
        rcases Finset.mem_union.1 hj with h1 | h1
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (mG h1).1, (mG h1).2.2.1⟩
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2.1⟩
      have b6 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 9 * N by positivity)
      rw [mul_add] at b6
      linarith
    have cell : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ q, 0 ≤ f q) → ∑ j ∈ J.filter (fun j => cellOf α N Q j ∈ S), f (cellOf α N Q j) ≤ m * ∑ q ∈ S, f q := by
      intro S f hf
      rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun j => cellOf α N Q j) (fun j hj => (Finset.mem_filter.1 hj).2), Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => f q) fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hf q)
      by_cases hq : q < Q
      · refine le_trans ?_ (hcount q hq)
        refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
      · rw [Finset.card_eq_zero.2, Nat.cast_zero]
        · exact hm0
        · refine Finset.eq_empty_of_forall_notMem fun j hj => hq ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
          rw [← h2]
          exact (cellOf_spec hα hQ (Finset.mem_range.1 (Finset.mem_filter.1 h1).1)).1
    have e2 := cell U (fun q => N * c q) fun q => mul_nonneg hN0.le (hc q).1
    have e3 := cell M (fun _ => 1) fun _ => zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e3
    have e5 : m * ∑ q ∈ U, (N : ℝ) * c q = N * m * ∑ q ∈ U, c q := by
      rw [← Finset.mul_sum]
      ring
    rw [e5] at e2
    have e4 := mul_le_mul_of_nonneg_left e3 (show (0 : ℝ) ≤ 9 * N by positivity)
    refine e1.trans ((add_le_add e2 e4).trans (le_of_eq (by ring)))
  have s2 : 5 * ((N : ℝ) + 8) ^ 2 * (St.card + 1) ≤ 5 * (N + 8) ^ 2 * (2 * π / β + 1) := by gcongr
  linarith
end
end E99Hoop.Exchange
end

section -- E99Hoop.ShortRun.FewSides
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim
noncomputable section
theorem turn_run {A : Finset R2d} (H : RimData A) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : ((7 / ρ) ^ 2) ^ 2 ≤ H.D) (a : ℤ) {N : ℕ} (hN : ρ / 2 * H.D ≤ N) :
    7 / ρ ≤ √H.D ∧ H.α (a + N) - H.α a ≤ 5 * N / H.D := by
  have h1 : 7 / ρ ≤ √√H.D := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le hD)
  have h7 : 7 ≤ 7 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have h2 : √√H.D ^ 2 = √H.D := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : 7 / ρ ≤ √H.D := by
    rw [← h2]
    nlinarith
  refine ⟨h3, (H.turn_le a N).trans ?_⟩
  have h4 : 2 * (33 / 10 / √√H.D) ≤ ρ := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hρ] at h1
    linarith
  have h5 : ρ ≤ 2 * N / H.D := by
    rw [le_div_iff₀ hD0]
    linarith
  have h6 : 9 / √H.D ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h8 : 2 * (N : ℝ) / H.D * (1 + 9 / √H.D) ≤ 2 * N / H.D * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : 5 * (N : ℝ) / H.D = 5 / 2 * (2 * N / H.D) := by ring
  rw [h9]
  linarith
end
end Fr
end ShortRun
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.ShortRun
open E99Hoop.ShortRun.Fr
open Rim
theorem E99Hoop.ShortRun.sharpFew : SharpFew := by
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K, K = 8 / ε := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨2 * K, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N hD hN1 hN2 => ?_⟩⟩
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hN : 1 ≤ N := by exact_mod_cast hN0
  refine ⟨sharpSides H.α (K / (H.D / 2)) a (a + N - 1), ?_, fun a' N' h1 h2 h3 => ?_⟩
  · refine (H.hoop.sharp_sides_le H.angles hK0 (by omega)).trans ?_
    have h1 := (turn_run H hρ (by linarith) hD a hN1).2
    have h2 : H.α (a + N - 1) ≤ H.α (a + N) := H.α_mono.monotone (by omega)
    have h3 : 3 * (H.D / 2 / K) * (H.α (a + N - 1) - H.α a) ≤ 3 * (H.D / 2 / K) * (5 * N / H.D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans ?_
    have h4 : 3 * (H.D / 2 / K) * (5 * N / H.D) = 15 / 16 * (ε * N) := by
      rw [hK]
      field_simp
      ring
    rw [h4]
    have : 0 < ε * N := by positivity
    linarith
  · by_cases h : H.turn a' N' ≤ 2 * K * N' / H.D
    · exact Or.inl h
    · refine Or.inr fun j hj1 hj2 => mem_sharpSides.2 ⟨a', a' + N' - 1, h2, hj1, by omega, by omega, ?_⟩
      rw [not_le, RimData.turn] at h
      refine lt_of_eq_of_lt ?_ h
      push_cast
      field_simp
      ring
end
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim
noncomputable section
theorem count_short {A : Finset R2d} (H : RimData A) {i j : ℤ} (hij : i ≤ j) (h : H.α j - H.α i ≤ 1 / √H.D) : (j : ℝ) - i + 1 ≤ 3 * √H.D := by
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have h1 : 1 / √H.D ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) q1
  have h0 : 0 ≤ 1 / √H.D := by positivity
  have h2 := H.hoop.flat_run H.angles hij (by linarith) h
  change _ ≤ 2 + H.D * (1 / √H.D) / Real.cos (1 / √H.D) at h2
  have h3 : H.D * (1 / √H.D) = √H.D := by
    rw [mul_one_div, Real.div_sqrt]
  have h4 : 1 / 2 ≤ Real.cos (1 / √H.D) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1 / √H.D)
    nlinarith
  rw [h3] at h2
  have h5 : √H.D / Real.cos (1 / √H.D) ≤ 2 * √H.D := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
theorem common_turn {A : Finset R2d} (H : RimData A) {ρ τ₀ θr : ℝ} (hρ1 : ρ ≤ 1 / 100) {a : ℤ} {N : ℕ} (hN : 0 < N) (hturn : H.α (a + N) - H.α a ≤ 5 * ρ)
    (h : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) :
    ∃ k : ℤ, ∀ j, a ≤ j → j < a + N → |H.α j - θr - k * (π / 3) - τ₀| ≤ 3 * ρ := by
  obtain ⟨x, k, h1, h2⟩ := exists_offset (H.α a - θr) τ₀
  have h3 := h a le_rfl (by omega)
  rw [h2] at h3
  refine ⟨k, fun j hj1 hj2 => ?_⟩
  obtain ⟨y, l, h4, h5⟩ := exists_offset (H.α j - θr) τ₀
  have h6 := h j hj1 hj2
  rw [h5] at h6
  have m1 := H.α_mono.monotone hj1
  have m2 := H.α_mono.monotone hj2.le
  have a1 := abs_le.1 h3
  have a2 := abs_le.1 h6
  have hpi := Real.pi_gt_three
  have hkl : l = k := by
    have e1 : ((l : ℝ) - k) * (π / 3) = H.α j - H.α a - y + x := by linarith
    have b1 : ((l : ℝ) - k) * (π / 3) < 1 * (π / 3) := by linarith
    have b2 : -1 * (π / 3) < ((l : ℝ) - k) * (π / 3) := by linarith
    have c1 := lt_of_mul_lt_mul_right b1 (by positivity)
    have c2 := lt_of_mul_lt_mul_right b2 (by positivity)
    have d1 : l - k < 1 := by exact_mod_cast c1
    have d2 : -1 < l - k := by exact_mod_cast c2
    omega
  rw [← hkl, show H.α j - θr - l * (π / 3) - τ₀ = y by linarith]
  exact h6
end
end Fr
end ShortRun
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.ShortRun
open E99Hoop.ShortRun.Fr
open Rim
theorem E99Hoop.ShortRun.excFew : ExcFew := by
  classical
  filter_upwards [countable_not_goodTilt.ae_notMem volume, ae_noCoincidence, ae_density] with τ₀ g1 g2 g3
  refine ⟨not_not.1 g1, g2, fun ε hε => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w τ₀ - ε < w τ₀ by linarith)
  obtain ⟨r₁, hr₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (g3 q hq2.le (ε / 24) (by positivity))
  have hr₁ : 0 < r₁ := hr₁
  refine ⟨min (r₁ / 4) (1 / 100), by positivity, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N θr hD hN1 hN2 htilt => ?_⟩⟩
  have hρ2 : ρ ≤ r₁ / 4 := hρ1.trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 100 := hρ1.trans (min_le_right _ _)
  have hG : volume.real (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ≤ ε / 24 * (4 * ρ) := h1 (show 4 * ρ ∈ Set.Ioc 0 r₁ from ⟨by positivity, by linarith⟩)
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨t1, t2⟩ := turn_run H hρ (by linarith) hD a hN1
  have t3 : 5 * (N : ℝ) / H.D ≤ 5 * ρ := by
    rw [div_le_iff₀ hD0]
    linarith
  obtain ⟨k, hk⟩ := common_turn H hρ3 (by exact_mod_cast hN0) (t2.trans t3) htilt
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / √H.D := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhs : √H.D * h = 1 := by rw [hh, mul_one_div, div_self (by linarith)]
  have hhρ : h ≤ ρ := by
    rw [div_le_iff₀ hρ] at t1
    refine le_of_mul_le_mul_left ?_ (show 0 < √H.D by linarith)
    rw [hhs]
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = (Finset.Ico a (a + N)).filter fun j => ¬ ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w τ₀ - ε ≤ w τ := ⟨_, rfl⟩
  refine ⟨V, ?_, fun j hj1 hj2 hj => ?_⟩
  · obtain ⟨G, hGe⟩ : ∃ G, G = (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ∪ {τ | ¬ GoodTilt τ} := ⟨_, rfl⟩
    have hnull : volume {τ : ℝ | ¬ GoodTilt τ} = 0 := countable_not_goodTilt.measure_zero volume
    have hfin : volume (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    have hGv : volume G = volume (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) := by
      rw [hGe]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono Set.subset_union_left)
    have hcount := card_mul_le (f := fun j => H.α j - θr - k * (π / 3)) (V := V) (c := 3 * √H.D) hh0 (by positivity)
      (fun i _ j _ hij hd => count_short H hij (by rw [← hh]; linarith)) (G := G) (by rw [hGv]; exact hfin) (fun j hj τ hτ => by
        rw [hV, Finset.mem_filter, Finset.mem_Ico] at hj
        rw [hGe]
        by_cases hgt : GoodTilt τ
        · refine Or.inl ?_
          rw [Metric.mem_closedBall, Real.dist_eq] at hτ
          have b1 := abs_le.1 hτ
          have b2 := abs_le.1 (hk j hj.1.1 hj.1.2)
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, Real.dist_eq]
            exact abs_le.2 ⟨by linarith, by linarith⟩
          · by_contra hw
            have hw : (q : ℝ) ≤ w τ := not_lt.1 hw
            refine hj.2 ⟨τ, hgt, ?_, by linarith⟩
            have b3 : tiltDist τ (H.α j - θr) ≤ h := by
              have b4 := tiltDist_le_abs τ (H.α j - θr - k * (π / 3))
              have b5 := tiltDist_add_int (H.α j - θr - k * (π / 3)) τ k
              rw [sub_add_cancel] at b5
              rw [tiltDist_comm, b5, tiltDist_comm]
              exact b4.trans hτ
            rw [← hhs]
            exact mul_le_mul_of_nonneg_left b3 (Real.sqrt_nonneg _)
        · exact Or.inr hgt)
    rw [measureReal_def, hGv, ← measureReal_def] at hcount
    have c1 : (V.card : ℝ) * h ≤ 3 * √H.D * (ε / 24 * (4 * ρ)) := hcount.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have c2 := mul_le_mul_of_nonneg_left c1 (Real.sqrt_nonneg H.D)
    have c3 : √H.D * ((V.card : ℝ) * h) = V.card := by
      rw [mul_left_comm, hhs, mul_one]
    have c4 : √H.D * (3 * √H.D * (ε / 24 * (4 * ρ))) = ε * (ρ / 2 * H.D) := by
      calc _ = √H.D ^ 2 * (ε * (ρ / 2)) := by ring
        _ = _ := by rw [q2]; ring
    rw [c3, c4] at c2
    exact c2.trans (mul_le_mul_of_nonneg_left hN1 hε.le)
  · by_contra hcon
    exact hj (by rw [hV]; exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj1, hj2⟩, hcon⟩)
end
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim
noncomputable section
end
end Fr
end ShortRun
end E99Hoop
end

section -- E99Hoop.Corner.GlueDiam
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition diamPoints supportFn)
namespace E99Hoop.Corner
namespace Glue
open E99Hoop.SecOne E99Hoop.Close
noncomputable section
theorem unif {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω > (0 : ℝ), ∀ x y, |x - y| < ω → |g x - g y| < ε := by
  have h1 : UniformContinuousOn g (Set.Icc (-1) (2 * Real.pi + 1)) := isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨d, hd, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  refine ⟨min d 1, lt_min hd one_pos, ?_⟩
  intro x y hxy
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x 0
  have hxy1 := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy2 := abs_lt.1 (lt_of_lt_of_le hxy (min_le_right _ _))
  have h3 := h2 (x + n • (2 * Real.pi)) ⟨by linarith, by linarith⟩ (y + n • (2 * Real.pi)) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; exact hxy1)
  have h4 := hp.zsmul n x
  have h5 := hp.zsmul n y
  rw [h4, h5, Real.dist_eq] at h3
  exact h3
theorem bdd {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) : ∃ G : ℝ, 0 ≤ G ∧ ∀ x, |g x| ≤ G := by
  obtain ⟨G, hG⟩ := isBounded_iff_forall_norm_le.1 (hp.isBounded_of_continuous Real.two_pi_pos.ne' hg)
  have h : ∀ x, |g x| ≤ G := fun x => hG _ ⟨x, rfl⟩
  exact ⟨G, (abs_nonneg _).trans (h 0), h⟩
theorem near_or_cos_le {ω : ℝ} (hω : 0 ≤ ω) (t : ℝ) : (∃ k : ℤ, |t + k * (2 * Real.pi)| < ω) ∨ Real.cos t ≤ Real.cos ω := by
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-Real.pi)
  rw [zsmul_eq_mul] at hn1 hn2
  rcases lt_or_ge |t + n * (2 * Real.pi)| ω with h | h
  · exact Or.inl ⟨n, h⟩
  · right
    rw [← Real.cos_add_int_mul_two_pi t n, ← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hω (abs_le.2 ⟨hn1, by linarith⟩) h
theorem one_sub_abs_le_cos (t : ℝ) : 1 - |t| ≤ Real.cos t := by
  rcases le_or_gt |t| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    rw [← sq_abs t] at h1
    nlinarith [abs_nonneg t]
  · linarith [Real.neg_one_le_cos t]
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem inner_le_support_of_hull {X : Finset R2d} {z : R2d} (hz : z ∈ convexHull ℝ (X : Set R2d)) (u : R2d) :
    inner ℝ z u ≤ supportFn (X : Set R2d) u := by
  have hlin : IsLinearMap ℝ (fun z : R2d => inner ℝ z u) :=
    ⟨fun x y => inner_add_left x y u, fun c x => by rw [real_inner_smul_left, smul_eq_mul]⟩
  have h : convexHull ℝ (X : Set R2d) ⊆ {z : R2d | inner ℝ z u ≤ supportFn (X : Set R2d) u} :=
    convexHull_min (fun x hx => Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded hx u) (convex_halfSpace_le hlin _)
  exact h hz
theorem corner_le_support (w : Walk X o R ε v φ) (i : ℕ) (u : R2d) : inner ℝ (v i) u ≤ supportFn (X : Set R2d) u :=
  Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded (Finset.mem_coe.2 (v_mem w i)) u
theorem near_angle (w : Walk X o R ε v φ) (hR : 0 < R) (θ : ℝ) : ∃ j, ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ j| ≤ 1 / R + ε := by
  have hcard : 1 ≤ X.card := Finset.card_pos.2 ⟨_, v_mem w 0⟩
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (φ 0)
  rw [zsmul_eq_mul] at hn1 hn2
  have hex : ∃ j, θ + n * (2 * Real.pi) < φ j := ⟨0 + X.card, by rw [w.per_φ]; exact hn2⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h1
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : φ j ≤ θ + n * (2 * Real.pi) := not_lt.1 (Nat.find_min hex (by omega))
  rw [hj] at h1
  have h4 := turn_le w hR (le_refl 1) hcard j
  rw [Nat.cast_one] at h4
  refine ⟨j, n, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  have h5 := (abs_le.1 h4).2
  have h6 : φ (j + 1) = φ j.succ := rfl
  linarith
theorem inner_place (w : Walk X o R ε v φ) (i : ℕ) (θ : ℝ) :
    |inner ℝ (v i) (e θ) - (inner ℝ o (e θ) + R * Real.cos (θ - φ i))| ≤ ε * R := by
  have h1 : inner ℝ (v i) (e θ) - (inner ℝ o (e θ) + R * Real.cos (θ - φ i)) = inner ℝ (v i - o - R • e (φ i)) (e θ) := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, inner_e_e, ← Real.cos_neg (φ i - θ), neg_sub]
    ring
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, mul_one]
  exact w.pos i
theorem support_ge (w : Walk X o R ε v φ) (hR : 0 < R) (θ : ℝ) :
    inner ℝ o (e θ) + R - 1 - 2 * ε * R ≤ supportFn (X : Set R2d) (e θ) := by
  obtain ⟨j, k, hj⟩ := near_angle w hR θ
  have h1 := (abs_le.1 (inner_place w j θ)).1
  have h2 := one_sub_abs_le_cos (θ + k * (2 * Real.pi) - φ j)
  have h3 : Real.cos (θ + k * (2 * Real.pi) - φ j) = Real.cos (θ - φ j) := by
    rw [← Real.cos_add_int_mul_two_pi (θ - φ j) k]
    congr 1
    ring
  rw [h3] at h2
  have h4 : R * (1 - (1 / R + ε)) ≤ R * Real.cos (θ - φ j) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  have h5 : R * (1 - (1 / R + ε)) = R - 1 - ε * R := by
    field_simp
    ring
  have h6 := corner_le_support w j (e θ)
  linarith
theorem new_near (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : B ≤ X.card) {σ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (i : ℕ)
    {c : ℝ × ℝ} (h0 : 0 ≤ c.1) (h1 : c.1 + 1 ≤ B) (h2 : 0 ≤ c.2) (θ : ℝ) :
    inner ℝ (pt v φ i c) (e θ) ≤ supportFn (X : Set R2d) (e θ) + σ + c.2 := by
  have hj1 := Nat.floor_le h0
  have hj2 := Nat.lt_floor_add_one c.1
  have hjB : ⌊c.1⌋₊ + 1 ≤ B := by
    have : ((⌊c.1⌋₊ + 1 : ℕ) : ℝ) ≤ B := by push_cast; linarith
    exact_mod_cast this
  have key : ∀ j ≤ B, inner ℝ (v i) (e θ) + j * inner ℝ (J (e (φ i))) (e θ) ≤ supportFn (X : Set R2d) (e θ) + σ := by
    intro j hj
    have h3 := foot' w hR hε hB hσ i hj
    have h4' := abs_real_inner_le_norm (v (i + j) - v i - (j : ℝ) • J (e (φ i))) (e θ)
    rw [norm_e, mul_one] at h4'
    have h4 := (abs_le.1 (h4'.trans h3)).1
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left] at h4
    have h5 := corner_le_support w (i + j) (e θ)
    linarith
  have k1 := key ⌊c.1⌋₊ (by omega)
  have k2 := key (⌊c.1⌋₊ + 1) hjB
  push_cast at k2
  have h6 : inner ℝ (pt v φ i c) (e θ) = inner ℝ (v i) (e θ) + c.1 * inner ℝ (J (e (φ i))) (e θ) + c.2 * Real.cos (φ i - θ) := by
    unfold pt
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e]
  have h7 : c.2 * Real.cos (φ i - θ) ≤ c.2 := mul_le_of_le_one_right h2 (Real.cos_le_one _)
  rw [h6]
  generalize inner ℝ (J (e (φ i))) (e θ) = q at *
  generalize inner ℝ (v i) (e θ) = p at *
  have h8 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ (⌊c.1⌋₊ : ℝ) + 1 - c.1)
  have h9 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ c.1 - (⌊c.1⌋₊ : ℝ))
  have h10 : p + c.1 * q ≤ supportFn (X : Set R2d) (e θ) + σ := by linarith
  linarith
theorem new_far (w : Walk X o R ε v φ) (i : ℕ) (c : ℝ × ℝ) (θ : ℝ) :
    inner ℝ (pt v φ i c) (e θ) ≤ inner ℝ o (e θ) + R * Real.cos (θ - φ i) + ε * R + (|c.1| + |c.2|) := by
  have h1 := (abs_le.1 (inner_place w i θ)).2
  have h2 := real_inner_le_norm (pt v φ i c - v i) (e θ)
  have h3 := norm_pt_sub_le v φ i c
  rw [norm_e, mul_one, inner_sub_left] at h2
  linarith
theorem diamPoints_nonempty {A : Finset R2d} (hA : A.Nonempty) : (diamPoints A).Nonempty := by
  obtain ⟨p, hp, q, hq, h⟩ := Erdos99Lean.exists_dist_eq_diam A hA
  exact ⟨p, (Erdos99Lean.mem_diamPoints A p).2 ⟨hp, q, hq, h⟩⟩
theorem diam_lt_of_support {A A' : Finset R2d} (hA : A.Nonempty) {f : ℝ → ℝ} (hf : ∀ θ, f (θ + Real.pi) = -f θ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hD : ε₀ ≤ Metric.diam (A : Set R2d))
    (h : ∀ x ∈ A', ∀ θ, inner ℝ x (e θ) ≤ supportFn (diamPoints A : Set R2d) (e θ) + f θ - ε₀ / 2) :
    Metric.diam (A' : Set R2d) < Metric.diam (A : Set R2d) := by
  have hF : (diamPoints A : Set R2d).Nonempty := Finset.coe_nonempty.2 (diamPoints_nonempty hA)
  have hFb : Bornology.IsBounded (diamPoints A : Set R2d) := (diamPoints A).finite_toSet.isBounded
  have hFA : Metric.diam (diamPoints A : Set R2d) ≤ Metric.diam (A : Set R2d) :=
    Metric.diam_mono (Finset.coe_subset.2 (Erdos99Lean.diamPoints_subset A)) A.finite_toSet.isBounded
  suffices hle : Metric.diam (A' : Set R2d) ≤ Metric.diam (A : Set R2d) - ε₀ by linarith
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self]
    linarith
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨θ, -, hθ⟩ := exists_e_eq (v := ‖x - y‖⁻¹ • (x - y)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne'])
  have h1 : inner ℝ (x - y) (e θ) = ‖x - y‖ := by
    rw [← hθ, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left] at h1
  have h2 := h x hx θ
  have h3 := h y hy (θ + Real.pi)
  rw [e_add_pi, inner_neg_right, hf] at h3
  have h4 := Erdos99Lean.dirWidth_le_diam hF hFb (norm_e θ)
  rw [Erdos99Lean.dirWidth_eq_supportFn_add hF hFb] at h4
  rw [dist_eq_norm]
  linarith
end
end Glue
open Glue in
theorem glue : Glue := by
  intro H f hH hHp hf hfp hodd ε₀ hε₀ hHf B Y ρ hρ
  obtain ⟨ω₁, hω₁, hu₁⟩ := unif hH hHp (by linarith : 0 < ε₀ / 8)
  obtain ⟨ω₂, hω₂, hu₂⟩ := unif hf hfp (by linarith : 0 < ε₀ / 8)
  obtain ⟨G₁, hG₁, hb₁⟩ := bdd hH hHp
  obtain ⟨G₂, hG₂, hb₂⟩ := bdd hf hfp
  obtain ⟨ω, hω, hω1, hωa, hωb⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ω ≤ ω₁ ∧ ω ≤ ω₂ :=
    ⟨min 1 (min ω₁ ω₂), lt_min one_pos (lt_min hω₁ hω₂), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < 1 - Real.cos t := by
    intro t ht ht1
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_gt_three]) ht
    rw [Real.cos_zero] at this
    linarith
  have hBpos : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  obtain ⟨ψ, hψ0, hψ1, hψB⟩ : ∃ ψ : ℝ, 0 < ψ ∧ ψ ≤ 1 ∧ ((B : ℝ) + 3) * ψ ^ 2 ≤ 10 := by
    have h1 : 1 / ((B : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine ⟨1 / ((B : ℝ) + 3), by positivity, h1, ?_⟩
    have : ((B : ℝ) + 3) * (1 / ((B : ℝ) + 3)) ^ 2 = 1 / ((B : ℝ) + 3) := by field_simp
    rw [this]
    linarith
  have hc₀ := hcos ω hω hω1
  have hc₁ := hcos ψ hψ0 hψ1
  set c₀ := 1 - Real.cos ω with hc₀def
  set c₁ := 1 - Real.cos ψ with hc₁def
  obtain ⟨σ, hσ0, hσ1, hσρ, hσε⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 20 ∧ σ ≤ ρ ∧ σ ≤ ε₀ / 8 :=
    ⟨min (1 / 20) (min ρ (ε₀ / 8)), lt_min (by norm_num) (lt_min hρ (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ σ / (2 * (B + 1)) ∧ η ≤ ε₀ / 8 ∧ η ≤ c₀ / 8 ∧ η ≤ c₁ / 4 :=
    ⟨min (σ / (2 * (B + 1))) (min (ε₀ / 8) (min (c₀ / 8) (c₁ / 4))),
      lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith) (by linarith))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hYpos := abs_nonneg Y
  have hR1 : 0 ≤ 2 * ((B : ℝ) + 1) ^ 2 / σ := by positivity
  have hR2 : 0 ≤ 2 * (1 + 2 * ((B : ℝ) + |Y|)) / c₁ := by positivity
  have hR3 : 0 ≤ 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) / c₀ := by positivity
  refine ⟨η, hη0, 1 + ε₀ + 2 * ((B : ℝ) + 1) ^ 2 / σ + 2 * (1 + 2 * ((B : ℝ) + |Y|)) / c₁ + 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) / c₀, ?_⟩
  intro A X o R K v φ r hM hR hthick T Q hT hQ hQh
  have hRpos : 0 < R := by linarith
  have w := hM.walk
  have hσB : B * (B / R + η) ≤ σ := by
    have h1 : 2 * ((B : ℝ) + 1) ^ 2 ≤ R * σ := by
      rw [← div_le_iff₀ hσ0]
      linarith
    have h2 : (B : ℝ) * (B / R) ≤ σ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hRpos]
      nlinarith
    have h3 : (B : ℝ) * η ≤ σ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hη1
      nlinarith
    linarith
  have hbig : 1 + 2 * ((B : ℝ) + |Y|) ≤ R * (1 - Real.cos ψ - 2 * η) := by
    have h1 : 2 * (1 + 2 * ((B : ℝ) + |Y|)) ≤ R * c₁ := by
      rw [← div_le_iff₀ hc₁]
      linarith
    have h2 : R * (c₁ / 2) ≤ R * (1 - Real.cos ψ - 2 * η) := mul_le_mul_of_nonneg_left (by linarith) hRpos.le
    linarith
  have hfar : 4 + B + |Y| + G₁ + G₂ + 2 * ε₀ ≤ R * (c₀ - 3 * η) := by
    have h1 : 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) ≤ R * c₀ := by
      rw [← div_le_iff₀ hc₀]
      linarith
    have h2 : R * (c₀ / 2) ≤ R * (c₀ - 3 * η) := mul_le_mul_of_nonneg_left (by linarith) hRpos.le
    linarith
  obtain ⟨A', hcard, hsep, hmem⟩ :=
    exists_newSet w hRpos hη0.le hM.sub hM.sep hσB hσ1 hσρ hρ hψ0.le hψ1 hψB hbig T Q hT hQ
  refine ⟨A', hcard, hsep, ?_⟩
  refine diam_lt_of_support ⟨_, hM.sub (v_mem w 0)⟩ hodd hε₀ (by rw [hM.diam]; linarith) ?_
  intro x hx θ
  have hS : supportFn (X : Set R2d) (e θ) ≤ supportFn (diamPoints A : Set R2d) (e θ) - H θ + η := by
    have h1 := (abs_le.1 (hthick θ)).1
    unfold thick at h1
    linarith
  have hHfθ := hHf θ
  rcases hmem x hx with hx | ⟨t, ht, c, hc, rfl⟩
  · have h1 := inner_le_support_of_hull hx (e θ)
    linarith
  · obtain ⟨h1, h2, h3, h4, -⟩ := (hQ t ht).1 c hc
    have h5 := hQh t ht c hc
    have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
    have h6 : 0 ≤ c.2 := by linarith
    have hBX : B ≤ X.card := le_trans (by nlinarith) (hT t ht)
    rcases near_or_cos_le hω.le (θ - φ (t * B)) with ⟨k, hk⟩ | hk
    · have h7 := new_near w hRpos hη0.le hBX hσB (t * B) (by linarith) (by linarith) h6 θ
      have h8 : θ - φ (t * B) + k * (2 * Real.pi) = θ + k * (2 * Real.pi) - φ (t * B) := by ring
      rw [h8] at hk
      have h9 := (abs_lt.1 (hu₁ _ _ (lt_of_lt_of_le hk hωa))).1
      have h10 := (abs_lt.1 (hu₂ _ _ (lt_of_lt_of_le hk hωb))).1
      have h11 : H (θ + k * (2 * Real.pi)) = H θ := hHp.int_mul k θ
      have h12 : f (θ + k * (2 * Real.pi)) = f θ := hfp.int_mul k θ
      rw [h11] at h9
      rw [h12] at h10
      linarith
    · have h7 := new_far w (t * B) c θ
      have h8 := support_ge w hRpos θ
      have h9 : R * Real.cos (θ - φ (t * B)) ≤ R * Real.cos ω := mul_le_mul_of_nonneg_left hk hRpos.le
      have h10 : |c.1| + |c.2| ≤ B + |Y| := by
        rw [abs_of_nonneg h6, abs_of_nonneg (by linarith : 0 ≤ c.1)]
        linarith [le_abs_self Y]
      have h11 := (abs_le.1 (hb₁ θ)).1
      have h12 := (abs_le.1 (hb₂ θ)).1
      have h13 : R * (c₀ - 3 * η) = R - R * Real.cos ω - 3 * (η * R) := by
        rw [hc₀def]
        ring
      rw [h13] at hfar
      have h14 : η ≤ 1 := by
        have : σ / (2 * ((B : ℝ) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      linarith
end E99Hoop.Corner
end

section -- E99Hoop.Corner.StripsBetween
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn primeEdges)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace StripsBetween
open StripsThick StripsRev
theorem frame (α : ℝ) (w : R2d) : w = (inner ℝ (e α) w : ℝ) • e α + (inner ℝ (J (e α)) w : ℝ) • J (e α) := by
  have h := Real.sin_sq_add_cos_sq α
  apply ext2
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
    linear_combination (-(w 0)) * h
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
    linear_combination (-(w 1)) * h
theorem cross_J_e (α : ℝ) (w : R2d) : cross (J (e α)) w = -(inner ℝ (e α) w : ℝ) := by
  rw [← inner_J_left, J_J, inner_neg_left]
theorem cos_ge {x : ℝ} (hx : |x| ≤ Real.pi / 6) : √3 / 2 ≤ Real.cos x := by
  rw [← Real.cos_pi_div_six, ← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx
theorem sin_le {x : ℝ} (hx : |x| ≤ Real.pi / 6) : |Real.sin x| ≤ 1 / 2 := by
  have h1 := cos_ge hx
  have h2 := Real.sin_sq_add_cos_sq x
  have h3 : (√3 / 2) ^ 2 ≤ Real.cos x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (√3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
theorem curve_mem {S : Set R2d} (hS : Convex ℝ S) {z : ℕ → R2d} {a b : ℕ} (hz : ∀ k, a ≤ k → k ≤ b → z k ∈ S) {τ : ℝ}
    (h1 : (a : ℝ) ≤ τ) (h2 : τ ≤ b) : curve z τ ∈ S := by
  rcases param_cases (a.cast_nonneg.trans h1) h2 with ⟨k, hk, rfl⟩ | ⟨k, hk, h3, h4⟩
  · rw [curve_natCast]
    exact hz k (by exact_mod_cast h1) hk
  · have hak : a ≤ k := by
      have h5 : (a : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h6 : a < k + 1 := by exact_mod_cast h5
      omega
    rw [curve_of_mem z h3.le h4.le]
    have h5 := hS (hz k hak hk.le) (hz (k + 1) (by omega) hk) (show 0 ≤ 1 - (τ - k) by linarith) (show 0 ≤ τ - k by linarith) (by ring)
    convert h5 using 1
    module
theorem convex_inner_gt (v : R2d) (r : ℝ) : Convex ℝ {z : R2d | r < inner ℝ v z} :=
  convex_halfSpace_gt (IsLinearMap.mk (fun x y => inner_add_right v x y) (fun t x => real_inner_smul_right v x t)) r
theorem toC_mem_cInterior {X : Finset R2d} {y : R2d} (hi : y ∈ interior (convexHull ℝ (X : Set R2d))) :
    Erdos99.toC y ∈ Erdos99.cInterior X := by
  have h2 : (Erdos99.toC.toHomeomorph : R2d → ℂ) '' interior (convexHull ℝ (X : Set R2d)) =
      interior ((Erdos99.toC.toHomeomorph : R2d → ℂ) '' convexHull ℝ (X : Set R2d)) := Homeomorph.image_interior _ _
  have h3 : (Erdos99.toC.toHomeomorph : R2d → ℂ) '' convexHull ℝ (X : Set R2d) = convexHull ℝ (Erdos99.toC '' (X : Set R2d)) :=
    LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
  unfold Erdos99.cInterior
  rw [← h3, ← h2]
  exact ⟨y, hi, rfl⟩
theorem paraOpen_subset_hull (a u w : R2d) :
    Erdos99.paraOpen a u w ⊆ convexHull ℝ (({a, a + u, a + w, a + u + w} : Finset R2d) : Set R2d) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩
  set S := convexHull ℝ (({a, a + u, a + w, a + u + w} : Finset R2d) : Set R2d) with hSdef
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have m : ∀ x ∈ ({a, a + u, a + w, a + u + w} : Finset R2d), x ∈ S := fun x hx => subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  have g1 := hS (m a (by simp)) (m (a + u) (by simp)) (show 0 ≤ 1 - s by linarith) h1.le (by ring)
  have g2 := hS (m (a + w) (by simp)) (m (a + u + w) (by simp)) (show 0 ≤ 1 - s by linarith) h1.le (by ring)
  have g3 := hS g1 g2 (show 0 ≤ 1 - t by linarith) h3.le (by ring)
  convert g3 using 1
  module
section Sep
variable {Y : Finset R2d} (hS : Erdos99.IsSeparated Y) (ht : ¬ Erdos99.HasUnitTriangle Y)
include hS ht
theorem inside_interior {p q : R2d × R2d} (h : LeftStep Y p q) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    midpt p + s • (midpt q - midpt p) ∈ interior (convexHull ℝ (rhomb p q : Set R2d)) := by
  have h2 := inside_mem h h0 h1
  have h3 := (leftStep_geom hS ht h).2.2.2
  have h4 : Erdos99.cr (p.2 - p.1) (q.1 - p.1) ≠ 0 := by
    have h5 : 0 < cross (p.2 - p.1) (q.1 - p.1) := lt_trans (by positivity) h3
    exact h5.ne'
  refine interior_maximal ?_ (Erdos99.isOpen_paraOpen h4) h2
  rw [rhomb_eq h]
  exact paraOpen_subset_hull _ _ _
theorem step_of_share {p q : R2d × R2d} (hp : IsStrip Y p) (hq : IsStrip Y q) (hne : stripEdges Y p ≠ stripEdges Y q) {k l : ℕ}
    (hk : k < hopLen Y p) (hl : l < hopLen Y q) (he : rhombAt Y p k = rhombAt Y q l) :
    mids Y p (k + 1) - mids Y p k = q.2 - q.1 ∨ mids Y p (k + 1) - mids Y p k = -(q.2 - q.1) := by
  obtain ⟨q₀, l₀, hq₀, hl₀, he₀, hd₀⟩ := exists_crossing hS ht hk
  have hne₀ := (crossing_facts hS ht hp hq₀ hk hl₀ he₀ hd₀).2.2.2
  obtain ⟨T, -, T', -, -, hT⟩ := Erdos99.rhombus_two_tracks_of_separated hS ht (rhombAt_mem hk)
  have h1 := (hT _ (hp.stripEdges_mem hS ht)).1 (crosses_rhombAt p hk)
  have h2 := (hT _ (hq₀.stripEdges_mem hS ht)).1 (he₀ ▸ crosses_rhombAt q₀ hl₀)
  have h3 := (hT _ (hq.stripEdges_mem hS ht)).1 (he ▸ crosses_rhombAt q hl)
  have h4 : stripEdges Y q₀ = stripEdges Y q := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact h2.trans h3.symm
    · exact absurd (h1.trans h2.symm) hne₀
    · exact absurd (h1.trans h3.symm) hne
    · exact h2.trans h3.symm
    · exact h2.trans h3.symm
    · exact absurd (h1.trans h3.symm) hne
    · exact absurd (h1.trans h2.symm) hne₀
    · exact h2.trans h3.symm
  have h5 : s(q.1, q.2) ∈ stripEdges Y q₀ := by
    rw [h4]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  rw [hd₀]
  rcases hq₀.eq_or_eq_rev hq h5 with h6 | h6
  · left
    rw [h6]
  · right
    rw [h6, rev_dir, neg_neg]
end Sep
section InRing
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem not_mem_interior {q : R2d × R2d} (hq : IsStrip (core A) q) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ hopLen (core A) q) :
    midline (dart (core A) q) τ ∉ interior (convexHull ℝ (X : Set R2d)) := by
  intro hi
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hX := toC_mem_cInterior hi
  rcases param_cases h0 h1 with ⟨k, -, rfl⟩ | ⟨k, hk, h3, h4⟩
  · unfold midline at hX
    rw [curve_natCast] at hX
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 (dart_mem hq.mem k)
    have hd : dist (dart (core A) q k).1 (dart (core A) q k).2 = 1 := by
      rw [dist_comm, dist_eq_norm, dart_sub]
      exact hq.norm_dir hS ht
    have he : s(Erdos99.toC (dart (core A) q k).1, Erdos99.toC (dart (core A) q k).2) ∈ primeEdges A :=
      (mk_mem_primeEdges h.lex).2 (Or.inl ⟨m1, m2, hd⟩)
    refine Erdos99Lean.face_subset_compl' h.cell.2.2 hX (Or.inr (Set.mem_iUnion₂.2 ⟨_, he, ?_⟩))
    rw [EstablishedExternalResults.edgeSeg_mk]
    obtain ⟨s, t, hs, ht', hst, e1⟩ := Close.midpt_mem_segment (dart (core A) q k)
    exact ⟨s, t, hs, ht', hst, by rw [← e1, map_add, map_smul, map_smul]⟩
  · have hstep := leftStep_dart hk
    have hY : midline (dart (core A) q) τ ∈ interior (convexHull ℝ (rhomb (dart (core A) q k) (dart (core A) q (k + 1)) : Set R2d)) := by
      unfold midline
      rw [curve_of_mem _ h3.le h4.le]
      exact inside_interior hS ht hstep (by linarith) (by linarith)
    have hc := isCell_of_mem_rhombi h.lex hstep.1
    have hf := Erdos99Lean.face_eq_of_mem h.cell.2.2 hc.2.2 hX (toC_mem_cInterior hY)
    have hXe := h.cell.unique hc hf
    have h4 : X.card = 4 := by
      rw [hXe]
      exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hstep.1).1).2
    have h5 := h.card_ge
    rw [h4] at h5
    push_cast at h5
    linarith [h.round.big]
theorem mem_interior_of_below {z y : R2d} {α : ℝ} (hz : z ∈ convexHull ℝ (X : Set R2d)) (hside : |inner ℝ (J (e α)) (z - o)| < R - δ)
    (hv : (inner ℝ (J (e α)) y : ℝ) = inner ℝ (J (e α)) z) (h0 : 0 < inner ℝ (e α) (y - o)) (h1 : inner ℝ (e α) y < (inner ℝ (e α) z : ℝ)) :
    y ∈ interior (convexHull ℝ (X : Set R2d)) := by
  set b : ℝ := inner ℝ (J (e α)) (z - o) with hb
  set s : ℝ := inner ℝ (e α) (y - o) with hs
  set H : ℝ := inner ℝ (e α) (z - o) with hH
  have hsH : s < H := by
    rw [hs, hH, inner_sub_right, inner_sub_right]
    linarith
  have hH0 : 0 < H := h0.trans hsH
  have hby : inner ℝ (J (e α)) (y - o) = b := by rw [hb, inner_sub_right, inner_sub_right, hv]
  have hf : o + b • J (e α) ∈ interior (convexHull ℝ (X : Set R2d)) := by
    refine interior_maximal (Metric.ball_subset_closedBall.trans h.round.inner) Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_e, mul_one, Real.norm_eq_abs]
    exact hside
  have ey := frame α (y - o)
  have ez := frame α (z - o)
  rw [hby, ← hs] at ey
  rw [← hb, ← hH] at ez
  have ey' : y = o + (s • e α + b • J (e α)) := by rw [← ey]; abel
  have ez' : z = o + (H • e α + b • J (e α)) := by rw [← ez]; abel
  have h2 := (convex_convexHull ℝ (X : Set R2d)).combo_interior_self_mem_interior hf hz (show 0 < 1 - s / H by
    rw [sub_pos, div_lt_one hH0]; exact hsH) (show 0 ≤ s / H by positivity) (by ring)
  convert h2 using 1
  rw [ez', ey']
  have e1 : s • e α = (s / H) • (H • e α) := by rw [smul_smul, div_mul_cancel₀ _ hH0.ne']
  rw [e1]
  module
theorem side_lt {p : R2d × R2d} (hp : IsConn A X p) {φ α : ℝ} (hφ : p.1 - p.2 = J (e φ)) (hα : |φ - α| ≤ Real.pi / 6) :
    |inner ℝ (J (e α)) (mids (core A) p 0 - o)| < R - δ := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hu := hp.1.norm_dir hS ht
  have h1 := h.tan_le hp.1 (Or.inl (Or.inr hp.2.1)) (Nat.zero_le _)
  have h2 := (h.mids_ring hp.1 0).2.1
  set x := mids (core A) p 0 - o
  have h3 := abs_cross_le (p.2 - p.1) x
  rw [hu, one_mul] at h3
  have h4 : |cross (p.2 - p.1) (J (e α))| ≤ 1 / 2 := by
    rw [E99Hoop.Corner.StripsThick.cross_dir hφ, real_inner_comm, inner_J_left, cross_e_e]
    exact sin_le hα
  have h5 : |inner ℝ (p.2 - p.1) (J (e α))| ≤ 1 := by
    have h6 := abs_real_inner_le_norm (p.2 - p.1) (J (e α))
    rwa [hu, norm_J, norm_e, one_mul] at h6
  rw [real_inner_comm, inner_split hu x (J (e α))]
  have h6 : |inner ℝ x (p.2 - p.1) * inner ℝ (p.2 - p.1) (J (e α))| ≤ tanB R δ * 1 := by
    rw [abs_mul]
    exact mul_le_mul h1 h5 (abs_nonneg _) (tanB_nonneg h)
  have h7 : |cross (p.2 - p.1) x * cross (p.2 - p.1) (J (e α))| ≤ (R + δ) * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (h3.trans h2) h4 (abs_nonneg _) (by linarith [h.round.big, h.round.nonneg])
  have h8 := h.tanB_le
  refine (abs_add_le _ _).trans_lt ?_
  linarith [h.round.big, h.round.small, h.round.nonneg]
theorem midline_mem_hull {q : R2d × R2d} (hq : IsStrip (core A) q) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ hopLen (core A) q) :
    midline (dart (core A) q) τ ∈ convexHull ℝ (diamPoints A : Set R2d) := by
  rw [← h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)]
  refine curve_mem (convex_convexHull ℝ _) (a := 0) (fun k _ _ => ?_) (by exact_mod_cast h0) h1
  obtain ⟨m1, m2⟩ := Finset.mem_product.1 (dart_mem hq.mem k)
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 m1)) (subset_convexHull ℝ _ (Finset.mem_coe.2 m2))
    (Close.midpt_mem_segment _)
theorem near_corner {p : R2d × R2d} (hp : IsConn A X p) {K : ℕ} (hK : hopLen (core A) p ≤ K) {σ : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ hopLen (core A) p) : ‖midline (dart (core A) p) σ - p.2‖ ≤ K + 1 / 2 := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hd : dist p.1 p.2 = 1 := by
    rw [dist_comm, dist_eq_norm]
    exact hp.1.norm_dir hS ht
  have h2 : midline (dart (core A) p) σ ∈ Metric.closedBall p.2 ((K : ℝ) + 1 / 2) := by
    refine curve_mem (convex_closedBall _ _) (a := 0) (fun k _ hk => ?_) (by exact_mod_cast h0) h1
    have h3 := norm_mids_sub_le h.lex p k hk
    have h4 := (abs_dist_midpt_le p hd).2
    have h5 : (k : ℝ) ≤ K := by exact_mod_cast hk.trans hK
    rw [Metric.mem_closedBall]
    have h6 := dist_triangle (mids (core A) p k) (mids (core A) p 0) p.2
    rw [dist_eq_norm (mids (core A) p k) (mids (core A) p 0)] at h6
    have h7 : dist (mids (core A) p 0) p.2 = 1 / 2 := h4
    change dist (mids (core A) p k) p.2 ≤ _
    linarith
  rwa [Metric.mem_closedBall, dist_eq_norm] at h2
theorem share {p q : R2d × R2d} (hp : IsConn A X p) (hq : IsStrip (core A) q) {φ α : ℝ} (hφ : p.1 - p.2 = J (e φ)) (hα : |φ - α| ≤ Real.pi / 6)
    (hd : q.2 - q.1 = e α) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ hopLen (core A) q)
    (hover : ∀ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), (inner ℝ (J (e α)) (midline (dart (core A) p) σ) : ℝ) ∈
      Set.Icc (inner ℝ (J (e α)) (mids (core A) q l₁) : ℝ) (inner ℝ (J (e α)) (mids (core A) q l₂)))
    (hhigh : ∀ j, l₁ ≤ j → j ≤ l₂ → 0 < inner ℝ (mids (core A) q j - o) (q.2 - q.1)) :
    ShareRhombus (dart (core A) p) (hopLen (core A) p) (dart (core A) q) (hopLen (core A) q) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hc : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]
  have hl' : (l₁ : ℝ) ≤ l₂ := by exact_mod_cast hl
  have hl₂' : (l₂ : ℝ) ≤ hopLen (core A) q := by exact_mod_cast hl₂
  have hm0 : (0 : ℝ) ≤ hopLen (core A) p := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l₁ := Nat.cast_nonneg _
  by_cases hmeet : ∃ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), ∃ τ ∈ Set.Icc (0 : ℝ) (hopLen (core A) q),
      midline (dart (core A) p) σ = midline (dart (core A) q) τ
  · obtain ⟨σ, hσ, τ, hτ, he⟩ := hmeet
    exact IsStrip.share_of_meet hS ht hp.1 hq hσ hτ he
  have hno : ∀ σ ∈ Set.Icc (0 : ℝ) (hopLen (core A) p), ∀ τ ∈ Set.Icc (l₁ : ℝ) l₂,
      (inner ℝ (J (e α)) (midline (dart (core A) q) τ) : ℝ) = inner ℝ (J (e α)) (midline (dart (core A) p) σ) →
      (inner ℝ (e α) (midline (dart (core A) q) τ) : ℝ) ≠ inner ℝ (e α) (midline (dart (core A) p) σ) := by
    intro σ hσ τ hτ h1 h2
    refine hmeet ⟨σ, hσ, τ, ⟨hl0.trans hτ.1, hτ.2.trans hl₂'⟩, ?_⟩
    rw [frame α (midline (dart (core A) p) σ), frame α (midline (dart (core A) q) τ), h1, h2]
  have hq0 : midline (dart (core A) p) 0 = mids (core A) p 0 := by
    have := curve_natCast (fun k => midpt (dart (core A) p k)) 0
    rwa [Nat.cast_zero] at this
  have hqm : midline (dart (core A) p) (hopLen (core A) p) = mids (core A) p (hopLen (core A) p) :=
    curve_natCast (fun k => midpt (dart (core A) p k)) _
  have hq1 : midline (dart (core A) q) l₁ = mids (core A) q l₁ := curve_natCast (fun k => midpt (dart (core A) q k)) _
  have hq2 : midline (dart (core A) q) l₂ = mids (core A) q l₂ := curve_natCast (fun k => midpt (dart (core A) q k)) _
  refine IsStrip.share_of_over hS ht hq le_rfl hm0 le_rfl hl0 hl' hl₂' hc ?_ ?_ ?_ ?_
  · refine (strictMonoOn_midline (J (e α)) (dart (core A) q) (hopLen (core A) q) fun k hk => ?_).mono (Set.Icc_subset_Icc hl0 hl₂')
    have h1 := (mids_step hS ht hk).2.2
    rw [hd, ← inner_J_left] at h1
    exact lt_trans (by positivity) h1
  · rw [hq1, hq2]
    exact hover
  · intro τ hτ h1
    rw [cross_J_e, cross_J_e, neg_lt_neg_iff]
    by_contra hcon
    have h2 := lt_of_le_of_ne (not_lt.1 hcon) (hno 0 ⟨le_rfl, hm0⟩ τ hτ h1)
    refine not_mem_interior h hq (hl0.trans hτ.1) (hτ.2.trans hl₂') ?_
    rw [hq0] at h1 h2
    refine mem_interior_of_below h ?_ (side_lt h hp hφ hα) h1 ?_ h2
    · have h3 : mids (core A) p 0 ∈ segment ℝ p.2 p.1 := by
        rw [segment_symm]
        exact Close.midpt_mem_segment p
      exact NearRound.segment_subset hp.2.1 h3
    · have h3 : midline (dart (core A) q) τ ∈ {z : R2d | (inner ℝ (e α) o : ℝ) < inner ℝ (e α) z} := by
        refine curve_mem (convex_inner_gt (e α) _) (fun j hj1 hj2 => ?_) hτ.1 hτ.2
        have h4 := hhigh j hj1 hj2
        rw [hd, real_inner_comm, inner_sub_right] at h4
        exact sub_pos.1 h4
      rw [inner_sub_right]
      exact sub_pos.2 h3
  · intro τ hτ h1
    rw [cross_J_e, cross_J_e, neg_lt_neg_iff]
    by_contra hcon
    have h2 := lt_of_le_of_ne (not_lt.1 hcon) (hno _ ⟨hm0, le_rfl⟩ τ hτ h1).symm
    rw [hqm] at h1 h2
    have he' : IsSide (diamPoints A) (hopEnd (core A) p).2 (hopEnd (core A) p).1 := hp.2.2
    have hd' : (hopEnd (core A) p).1 - (hopEnd (core A) p).2 = J (e φ) := by
      rw [← neg_sub (hopEnd (core A) p).2, hopEnd_sub, neg_sub, hφ]
    obtain ⟨-, b2, b3⟩ := supportFn_side he' hd'
    have c2 : inner ℝ (e φ) (mids (core A) p (hopLen (core A) p)) = (inner ℝ (e φ) (hopEnd (core A) p).2 : ℝ) := by
      unfold mids
      rw [hp.1.dart_hopLen]
      exact inner_midpt b2
    have h3 := b3 _ (midline_mem_hull h hq (hl0.trans hτ.1) (hτ.2.trans hl₂'))
    rw [← c2] at h3
    set y := midline (dart (core A) q) τ
    set z := mids (core A) p (hopLen (core A) p)
    have h4 := frame α (y - z)
    have h5 : inner ℝ (J (e α)) (y - z) = (0 : ℝ) := by rw [inner_sub_right, h1, sub_self]
    rw [h5, zero_smul, add_zero] at h4
    have h6 : inner ℝ (e φ) (y - z) = (inner ℝ (e α) (y - z) : ℝ) * Real.cos (φ - α) := by
      conv_lhs => rw [h4]
      rw [real_inner_smul_right, inner_e_e]
    have h7 : 0 < Real.cos (φ - α) := lt_of_lt_of_le (by positivity) (cos_ge hα)
    have h8 : (0 : ℝ) < inner ℝ (e α) (y - z) := by
      rw [inner_sub_right]
      linarith
    have h9 := mul_pos h8 h7
    rw [← h6, inner_sub_right] at h9
    linarith
theorem place_near {p q : R2d × R2d} (hp : IsConn A X p) (hq : IsStrip (core A) q) {K k l : ℕ} (hK : hopLen (core A) p ≤ K)
    (hk : k < hopLen (core A) p) (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) : ‖mids (core A) q l - p.2‖ ≤ K + 3 / 2 := by
  have h1 := (crossing_facts (lex_sepCore h.lex) (lex_triCore h.lex) hp.1 hq hk hl he hd).2.1
  have h2 := near_corner h hp hK (σ := k) (Nat.cast_nonneg _) (by exact_mod_cast hk.le)
  have h3 : midline (dart (core A) p) k = mids (core A) p k := curve_natCast (fun k => midpt (dart (core A) p k)) _
  rw [h3] at h2
  rw [norm_sub_rev] at h1
  have h4 := norm_add_le (mids (core A) q l - mids (core A) p k) (mids (core A) p k - p.2)
  rw [sub_add_sub_cancel] at h4
  linarith
end InRing
theorem corners_advance {X : Finset R2d} {o : R2d} {R ε α : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ} (hW : Walk X o R ε v φ) {i₁ i₂ : ℕ}
    (h1 : |φ i₁ - α| ≤ Real.pi / 6) (h2 : |φ i₂ - α| ≤ Real.pi / 6) {i : ℕ} (hi : i₁ ≤ i) : ∀ j, i ≤ j → j ≤ i₂ →
      17 / 20 * ((j : ℝ) - i) ≤ inner ℝ (J (e α)) (v j) - inner ℝ (J (e α)) (v i) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, sub_self, mul_zero]
  | succ j hij ih =>
    intro hj
    have h3 := ih (by omega)
    have h4 := hW.mono (hi.trans hij)
    have h5 := hW.mono (show j ≤ i₂ by omega)
    have h6 : |φ j - α| ≤ Real.pi / 6 := abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h2).2]⟩
    have h7 : (inner ℝ (J (e α)) (v (j + 1) - v j) : ℝ) = Real.cos (φ j - α) := by
      rw [hW.dir j, inner_J_J, real_inner_comm, inner_e_e]
    rw [inner_sub_right] at h7
    have h8 := cos_ge h6
    have h9 := sqrt_three_gt
    push_cast
    linarith
end StripsBetween
open StripsThick StripsRev StripsBetween in
theorem stripBetween : StripBetween := by
  obtain ⟨R₁, hT⟩ := stripThick
  intro K
  refine ⟨4 * K + 20, max R₁ (2 * K + 10), 1, one_pos, ?_⟩
  intro n A X o R δ ε v φ h hR _ _ hK hW q α i₁ i i₂ hd hi₁ hi₂ hα₁ hα₂ hq₁ hq₂ hp
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 2 * (K : ℝ) + 10 ≤ R := (le_max_right _ _).trans hR
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlen : ∀ j, IsConn A X (v (j + 1), v j) → hopLen (core A) (v (j + 1), v j) ≤ K := by
    intro j hj
    rw [← (hT n A X o R δ h hR₁ _ (φ j) hj (hW.dir j)).2.2]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hK
  obtain ⟨hqi, c₁, -, k₁, hk₁, l₁, hl₁, he₁, hd₁⟩ := Finset.mem_filter.1 hq₁
  obtain ⟨-, c₂, -, k₂, hk₂, l₂, hl₂, he₂, hd₂⟩ := Finset.mem_filter.1 hq₂
  have hq := (mem_innerStrips.1 hqi).1
  have hJ : ‖J (e α)‖ = 1 := by rw [norm_J, norm_e]
  have hproj : ∀ {x y : R2d} {r : ℝ}, ‖x - y‖ ≤ r → |(inner ℝ (J (e α)) x : ℝ) - inner ℝ (J (e α)) y| ≤ r := by
    intro x y r hxy
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hJ, one_mul]
    exact hxy
  have n₁ := abs_le.1 (hproj (place_near h c₁ hq (hlen _ c₁) hk₁ hl₁ he₁ hd₁))
  have n₂ := abs_le.1 (hproj (place_near h c₂ hq (hlen _ c₂) hk₂ hl₂ he₂ hd₂))
  have a₁ := corners_advance hW hα₁ hα₂ le_rfl i (by omega) (by omega)
  have a₂ := corners_advance hW hα₁ hα₂ (show i₁ ≤ i by omega) i₂ (by omega) le_rfl
  have b₁ : (i₁ : ℝ) + (4 * K + 20) ≤ i := by exact_mod_cast hi₁
  have b₂ : (i : ℝ) + (4 * K + 20) ≤ i₂ := by exact_mod_cast hi₂
  simp only at n₁ n₂
  have hl : l₁ ≤ l₂ := by
    by_contra hcon
    push Not at hcon
    have h1 := cross_mids_lt hS ht hcon hl₁.le
    rw [hd, ← inner_J_left, inner_sub_right] at h1
    have h2 : (l₂ : ℝ) < l₁ := by exact_mod_cast hcon
    have h3 : 0 < ((l₁ : ℝ) - l₂) * (√3 / 2) := mul_pos (by linarith) (by positivity)
    linarith [n₁.1, n₁.2, n₂.1, n₂.2]
  have hα : |φ i - α| ≤ Real.pi / 6 := by
    have h1 := hW.mono (show i₁ ≤ i by omega)
    have h2 := hW.mono (show i ≤ i₂ by omega)
    exact abs_le.2 ⟨by linarith [(abs_le.1 hα₁).1], by linarith [(abs_le.1 hα₂).2]⟩
  have hhigh : ∀ j, l₁ ≤ j → j ≤ l₂ → 0 < inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
    intro j h1 h2
    have h3 := height_stays h hq hK (by linarith) hl₂.le (pos_high h c₁ hq hk₁ hl₁ he₁ hd₁) j h1 h2
    linarith
  have hshare := share h hp hq (hW.dir i) hα hd hl hl₂.le (fun σ hσ => by
    have h1 := abs_le.1 (hproj (near_corner h hp (hlen _ hp) hσ.1 hσ.2))
    simp only at h1
    constructor <;> linarith [h1.1, h1.2, n₁.1, n₁.2, n₂.1, n₂.2]) hhigh
  obtain ⟨k, hk, l, hl', he⟩ := hshare
  have he' : rhombAt (core A) (v (i + 1), v i) k = rhombAt (core A) q l := he
  have hcos : √3 / 2 ≤ inner ℝ (e (φ i)) (q.2 - q.1) := by
    rw [hd, inner_e_e]
    exact cos_ge hα
  have hs0 : (0 : ℝ) < √3 / 2 := by positivity
  have hstep := (mids_step hS ht hk).2.2
  rw [E99Hoop.Corner.StripsThick.cross_dir (hW.dir i)] at hstep
  have hne : stripEdges (core A) (v (i + 1), v i) ≠ stripEdges (core A) q := by
    intro hee
    have h1 := abs_inner_eq_one hS ht hp.1 hq hee
    have h2 : (v (i + 1), v i).2 - (v (i + 1), v i).1 = -J (e (φ i)) := by rw [← hW.dir i, neg_sub]
    rw [h2, hd, inner_neg_left, abs_neg, inner_J_left, cross_e_e, ← neg_sub, Real.sin_neg, abs_neg] at h1
    have h3 := sin_le hα
    linarith
  have hdir : mids (core A) (v (i + 1), v i) (k + 1) - mids (core A) (v (i + 1), v i) k = q.2 - q.1 := by
    rcases step_of_share hS ht hp.1 hq hne hk hl' he' with h1 | h1
    · exact h1
    · exfalso
      rw [h1, inner_neg_right] at hstep
      linarith
  exact Finset.mem_filter.2 ⟨hqi, hp, hqi, k, hk, l, hl', he', hdir⟩
end E99Hoop.Corner
end
