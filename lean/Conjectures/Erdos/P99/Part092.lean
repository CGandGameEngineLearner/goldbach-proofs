import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part082
import Conjectures.Erdos.P99.Part083
import Conjectures.Erdos.P99.Part086
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part090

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

section -- E99Hoop.Price.Collar
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
noncomputable section
namespace Col
open Limit
theorem chain_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (N : ℕ) :
    ∃ ϑ > 0, ∀ {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], LimData A o tri μ →
      ∀ (y : ℕ → R2d) (r : ℝ), 0 < r → (∀ j < N, Metric.closedBall (y j) r ⊆ Metric.ball 0 1) →
      (∀ j < N, 0 < j → ∃ i < j, dist (y i) (y j) ≤ r / 2) → (∀ j < N, μ.real (Metric.closedBall (y j) r) < ϑ * r) →
      ∃ d : ℕ → ℝ, ∀ᶠ n in atTop, ∃ oL : R2d,
        Fits (unitLattice (d n) oL) (A n : Set R2d) (⋃ j < N, bigDisk A o n (y j) r) σ (ε * (radius (A n) * r) ^ 2) := by
  obtain ⟨ϑ, hϑ, hD⟩ := D3 σ hσ ε hε (1 / 2) (by norm_num) N
  refine ⟨ϑ, hϑ, fun {A o tri μ} _ h y r hr hG hch hm => ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ Set.Iio N, CleanOn (tri n) (bigDisk A o n (y j) r) ∧
      exMeet (tri n) (bigDisk A o n (y j) r) ≤ ϑ * (radius (A n) * r) := by
    refine (eventually_all_finite (Set.finite_Iio N)).2 fun j hj => ?_
    filter_upwards [h.cleanOn hr.le (hG j hj), h.exMeet_lt (y := y j) hr.le (sub_pos.2 (hm j hj))] with n h2 h3
    refine ⟨h2, h3.le.trans (le_of_eq ?_)⟩
    ring
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : R2d),
      Fits (unitLattice θ oL) (A n : Set R2d) (⋃ j < N, bigDisk A o n (y j) r) σ (ε * (radius (A n) * r) ^ 2) := by
    filter_upwards [h1, h.top.eventually_ge_atTop (1 / ϑ / r), h.top.eventually_gt_atTop 0] with n h2 h3 hR
    have hH : 0 < radius (A n) * r := mul_pos hR hr
    refine hD (A n) (tri n) (fun j => o n + radius (A n) • y j) (fun _ => radius (A n) * r) (radius (A n) * r) ((div_le_iff₀ hr).1 h3)
      (h.sep n) (h.del n) (fun j _ => ⟨by linarith, le_rfl⟩) (fun j hj hj0 => ?_) fun j hj => h2 j hj
    obtain ⟨i, hi, hd⟩ := hch j hj hj0
    refine ⟨i, hi, o n + radius (A n) • y j, Set.subset_inter (Metric.closedBall_subset_closedBall' ?_)
      (Metric.closedBall_subset_closedBall (by linarith))⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le, dist_comm]
    have := mul_le_mul_of_nonneg_left hd hR.le
    linarith
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : R2d),
      Fits (unitLattice θ oL) (A n : Set R2d) (⋃ j < N, bigDisk A o n (y j) r) σ (ε * (radius (A n) * r) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec
theorem disk_fits (D3 : OneLatticeChain) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ {A : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], LimData A o tri μ →
      ∀ (y : R2d) (r : ℝ), 0 < r → Metric.closedBall y r ⊆ Metric.ball 0 1 → μ.real (Metric.closedBall y r) < ϑ * r →
      ∃ d : ℕ → ℝ, FitsAt A o σ ε d y r := by
  obtain ⟨ϑ, hϑ, hc⟩ := chain_fits D3 hσ hε 1
  refine ⟨ϑ, hϑ, fun {A o tri μ} _ h y r hr hG hm => ?_⟩
  obtain ⟨d, hd⟩ := hc h (fun _ => y) r hr (fun _ _ => hG) (fun j hj hj0 => absurd hj (by omega)) fun _ _ => hm
  exact ⟨d, hd.mono fun n ⟨oL, hn⟩ =>
    ⟨oL, hn.mono (fun w hw => Set.mem_iUnion₂.2 ⟨0, one_pos, hw⟩) le_rfl le_rfl⟩⟩
theorem near_class (D3 : OneLatticeChain) (D5 : LatticeUnique) : ∃ σa > 0, ∃ k > 0, ∀ {A : ℕ → Finset R2d}, HoopSeq A → ∀ (L : HoopLimit A)
    (i : L.ι) {z y : R2d} {r s ε : ℝ} {d : ℕ → ℝ}, 0 < r → Metric.closedBall z r ⊆ Metric.ball 0 1 →
    (∀ t, 0 < t → t ≤ r → L.μ.real (Metric.closedBall z t) < k * t) →
    (∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ d', FitsAt A L.o σa (1 / 1000) d' z s ∧ Near (fun n => radius (A n)) d' (L.dir i)) →
    FitsAt A L.o σa ε d y s → Metric.closedBall z r ⊆ Metric.closedBall y s → ε * s ^ 2 ≤ r ^ 2 / 100 →
    Near (fun n => radius (A n)) d (L.dir i) := by
  obtain ⟨σa, hσa, hnear⟩ := E99Hoop.Limit.exists_near D5
  obtain ⟨k, hk, hfit⟩ := disk_fits D3 hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨σa, hσa, k, hk, fun {A} hA L i {z y r s ε d} hr hG hlight hcl hd hsub hε => ?_⟩
  have h := hA.limData L
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (fun n => radius (A n)) n := hA.radius_top.eventually_ge_atTop 0
  have hzG : ∀ t ≤ r, Metric.closedBall z t ⊆ Metric.ball 0 1 := fun t ht => (Metric.closedBall_subset_closedBall ht).trans hG
  have hhalf : ∀ m : ℕ, ∃ d', FitsAt A L.o σa (1 / 1000) d' z (r / 2 ^ m) ∧ Near (fun n => radius (A n)) d d' := by
    intro m
    induction m with
    | zero =>
      obtain ⟨d', hd'⟩ := hfit h z r hr hG (hlight r hr le_rfl)
      refine ⟨d', by simpa using hd', ?_⟩
      exact hnear h hd hd' hr hsub subset_rfl hε (by nlinarith)
    | succ m ih =>
      obtain ⟨d₁, hd₁, hDd⟩ := ih
      have h3 : 0 < r / 2 ^ (m + 1) := by positivity
      have h4 : r / 2 ^ (m + 1) ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
      have h5 : r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
      obtain ⟨d', hd'⟩ := hfit h z _ h3 (hzG _ h4) (hlight _ h3 h4)
      refine ⟨d', hd', hDd.trans hR0 ?_⟩
      refine hnear h hd₁ hd' h3 (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl ?_ (by nlinarith)
      rw [h5]
      nlinarith
  obtain ⟨s₀, hs₀, h6⟩ := hcl
  obtain ⟨m, hm⟩ := exists_nat_gt (r / s₀)
  have h7 : 0 < r / 2 ^ m := by positivity
  have h8 : r / 2 ^ m ≤ s₀ := by
    have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hs₀).1 (hm.trans h9)
    linarith
  obtain ⟨d₁, hd₁, hDd⟩ := hhalf m
  obtain ⟨d₂, hd₂, hdi⟩ := h6 _ h7 h8
  exact (hDd.trans hR0 (hnear h hd₁ hd₂ h7 subset_rfl subset_rfl (by nlinarith) (by nlinarith))).trans hR0 hdi
end Col
open Col Limit
theorem collar_of (D3 : OneLatticeChain) (D5 : LatticeUnique) : Collar := by
  intro l a c κ hl hac hκ σ hσ ε hε
  obtain ⟨σa, hσa, k, hk, hnear⟩ := near_class D3 D5
  obtain ⟨N, hgrid⟩ := exists_grid hl hac hκ
  have hσ₁ : 0 < min σ σa := lt_min hσ hσa
  have hε₁ : 0 < min (ε / κ ^ 2) (1 / 1000) := lt_min (by positivity) (by norm_num)
  obtain ⟨ϑ₃, hϑ₃, hchain⟩ := chain_fits D3 hσ₁ hε₁ N
  have hpi := Real.pi_pos
  have hV : 0 < l * (c - a) := mul_pos hl (by linarith)
  refine ⟨min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))), lt_min (by positivity) (lt_min one_pos (by positivity)), ?_⟩
  set ϑ := min (ϑ₃ * κ) (min 1 (k ^ 2 * (l * (c - a)) / (25 * π))) with hϑdef
  have hϑ0 : 0 < ϑ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hϑ1 : ϑ ≤ ϑ₃ * κ := min_le_left _ _
  have hϑ2 : ϑ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ3 : 25 * π / k ^ 2 * ϑ ≤ l * (c - a) := by
    have h1 : ϑ ≤ k ^ 2 * (l * (c - a)) / (25 * π) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  clear_value ϑ
  intro A hA L i x φ ρ hρ hB hM hE
  have h := hA.limData L
  set S := slab x φ (l * ρ) (a * ρ) (c * ρ) with hS
  set W := slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) with hW
  obtain ⟨y, hy1, hy2, hy3⟩ := hgrid x φ ρ hρ
  have hr : 0 < κ * ρ := mul_pos hκ hρ
  have hdisk : ∀ z ∈ S, ∃ j < N, Metric.closedBall z (κ * ρ / 2) ⊆ Metric.closedBall (y j) (κ * ρ) := by
    intro z hz
    obtain ⟨j, hj, hd⟩ := hy3 z hz
    exact ⟨j, hj, Metric.closedBall_subset_closedBall' (by linarith)⟩
  obtain ⟨d, hd⟩ := hchain h y (κ * ρ) hr (fun j hj => (hy1 j hj).trans hB) hy2 fun j hj => by
    refine lt_of_le_of_lt (measureReal_mono (hy1 j hj) (measure_ne_top _ _)) (hM.trans_le ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hϑ1 hρ.le
  refine ⟨d, ?_, ?_⟩
  swap
  · filter_upwards [hd, h.top.eventually_gt_atTop 0] with n ⟨oL, hn⟩ hR
    refine ⟨oL, hn.mono (fun w hw => ?_) (min_le_left _ _) ?_⟩
    · obtain ⟨j, hj, hj'⟩ := hdisk _ (inv_smul_mem_slab hR hw)
      exact Set.mem_iUnion₂.2 ⟨j, hj, (mem_bigDisk hR).2 (hj' (Metric.mem_closedBall_self (by positivity)))⟩
    · have h1 : min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      calc min (ε / κ ^ 2) (1 / 1000) * (radius (A n) * (κ * ρ)) ^ 2 = min (ε / κ ^ 2) (1 / 1000) * κ ^ 2 * (radius (A n) * ρ) ^ 2 := by ring
        _ ≤ ε * (radius (A n) * ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  let T : Set R2d := {z | ∃ t, 0 < t ∧ t ≤ κ * ρ / 2 ∧ Metric.closedBall z t ⊆ W ∧ k * t ≤ L.μ.real (Metric.closedBall z t)}
  have hT : volume T ≤ ENNReal.ofReal (25 * π / k ^ 2 * L.μ.real W ^ 2) := Dens.area_heavy_le hk fun z hz => hz
  have hTlt : volume.real T < l * (c - a) * ρ ^ 2 := by
    refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) hT) ?_
    have h1 : L.μ.real W ^ 2 < (ϑ * ρ) ^ 2 := pow_lt_pow_left₀ hM measureReal_nonneg two_ne_zero
    have h2 : (ϑ * ρ) ^ 2 ≤ ϑ * ρ ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    calc 25 * π / k ^ 2 * L.μ.real W ^ 2 < 25 * π / k ^ 2 * (ϑ * ρ ^ 2) := mul_lt_mul_of_pos_left (h1.trans_le h2) (by positivity)
      _ = 25 * π / k ^ 2 * ϑ * ρ ^ 2 := by ring
      _ ≤ l * (c - a) * ρ ^ 2 := mul_le_mul_of_nonneg_right hϑ3 (sq_nonneg _)
  obtain ⟨z, hzS, hzT, hzc⟩ : ∃ z ∈ S, z ∉ T ∧ ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ →
      ∃ d', FitsAt A L.o σa (1 / 1000) d' z s ∧ Near (fun n => radius (A n)) d' (L.dir i) := by
    by_contra hcon
    push Not at hcon
    have hTtop : volume T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    have hStop : volume S ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : R2d)) (r := 1)).ne (measure_mono ((slab_mono ?_ ?_ ?_).trans hB)) <;> nlinarith
    have h1 : volume S ≤ volume (S \ L.E i ∪ T) := by
      refine measure_mono_ae ?_
      filter_upwards [L.exists_fitsAt_class hσa (show (0 : ℝ) < 1 / 1000 by norm_num)] with z hz
      intro hzS
      by_contra hz₀
      have hz' : z ∉ S \ L.E i ∧ z ∉ T := not_or.1 hz₀
      have hzE : z ∈ L.E i := by
        by_contra hzE
        exact hz'.1 ⟨hzS, hzE⟩
      obtain ⟨s₀, hs₀, h2⟩ := hz i hzE
      obtain ⟨s, hs, hs', h3⟩ := hcon z hzS hz'.2 s₀ hs₀
      obtain ⟨d', hd1, hd2⟩ := h2 s hs hs'
      exact h3 d' hd1 hd2
    have h2 : volume (S \ L.E i) ≠ ⊤ := ne_top_of_le_ne_top hStop (measure_mono Set.sdiff_subset)
    have h3 : volume.real S ≤ volume.real (S \ L.E i) + volume.real T := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add h2 hTtop]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h2, hTtop⟩) (h1.trans (measure_union_le _ _))
    rw [hS, volume_slab x φ (by positivity) (mul_le_mul_of_nonneg_right hac.le hρ.le), ← hS] at h3
    have h4 : 2 * (l * ρ) * (c * ρ - a * ρ) = 2 * (l * (c - a) * ρ ^ 2) := by ring
    rw [h4] at h3
    linarith
  obtain ⟨j, hj, hj'⟩ := hdisk z hzS
  have hfit : FitsAt A L.o σa (min (ε / κ ^ 2) (1 / 1000)) d (y j) (κ * ρ) :=
    hd.mono fun n ⟨oL, hn⟩ => ⟨oL, hn.mono (Set.subset_iUnion₂ (s := fun j (_ : j < N) => bigDisk A L.o n (y j) (κ * ρ)) j hj) (min_le_right _ _) le_rfl⟩
  refine hnear hA L i (r := κ * ρ / 2) (by positivity) (hj'.trans ((hy1 j hj).trans hB)) (fun t ht0 ht => ?_) hzc hfit hj' ?_
  · by_contra hcon
    exact hzT ⟨t, ht0, ht, (Metric.closedBall_subset_closedBall ht).trans (hj'.trans (hy1 j hj)), not_lt.1 hcon⟩
  · have h1 : min (ε / κ ^ 2) (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (κ * ρ)), sq_nonneg (κ * ρ)]
end
end E99Hoop.Price
end

section -- E99Hoop.Zigzag.Cheap
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Ch
def seed (α t : ℝ) : Set R2d :=
  {p | p ∈ unitLattice 0 0 ∧ 1 / 2 ≤ lvl 0 α p} ∪ {q | q ∈ unitLattice t 0 ∧ lvl 0 α q ≤ -(1 / 2)}
theorem sep_seed (α t : ℝ) : Sep (seed α t) := by
  have key : ∀ p q : R2d, 1 / 2 ≤ lvl 0 α p → lvl 0 α q ≤ -(1 / 2) → 1 ≤ dist p q := fun p q h1 h2 => by
    linarith [(abs_le.1 (abs_lvl_sub_le 0 α p q)).2]
  rintro p (⟨hp, hp'⟩ | ⟨hp, hp'⟩) q (⟨hq, hq'⟩ | ⟨hq, hq'⟩) hne
  · exact sep_unitLattice 0 0 p hp q hq hne
  · exact key p q hp' hq'
  · rw [dist_comm]
    exact key q p hq' hp'
  · exact sep_unitLattice t 0 p hp q hq hne
theorem exists_saturated {S : Set R2d} (hS : Sep S) : ∃ Z : Set R2d, S ⊆ Z ∧ Sep Z ∧ ∀ x : R2d, ∃ y ∈ Z, dist x y < 1 := by
  obtain ⟨M, hSM, hM⟩ := zorn_subset_nonempty {Z : Set R2d | Sep Z} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hsc => Set.subset_sUnion_of_mem hsc⟩
    rintro p ⟨s, hsc, hps⟩ q ⟨t, htc, hqt⟩ hpq
    rcases hchain.total hsc htc with hst | hst
    · exact hc htc p (hst hps) q hqt hpq
    · exact hc hsc p hps q (hst hqt) hpq) S hS
  have hMs : Sep M := hM.prop
  refine ⟨M, hSM, hMs, fun x => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : Sep (insert x M) := by
    rintro p (rfl | hp) q (rfl | hq) hne
    · exact absurd rfl hne
    · exact hcon q hq
    · rw [dist_comm]
      exact hcon p hp
    · exact hMs p hp q hq hne
  have hx : x ∈ M := hM.le_of_ge hins (Set.subset_insert x M) (Set.mem_insert x M)
  have h1 := hcon x hx
  rw [dist_self] at h1
  linarith
theorem exF_eq_zero {Y T : Finset R2d} (hd : DTri Y T) (hA : AdmissibleF T) {θ : ℝ} {a : R2d} (haT : a ∈ T)
    (hsite : ∀ y ∈ Y, dist y a ≤ 3 → y ∈ unitLattice θ a) (hpt : ∀ x ∈ unitLattice θ a, dist x a ≤ 2 → x ∈ Y) : exF T = 0 := by
  have hm : Match Y θ a 0 :=
    ⟨by norm_num, fun y hy h => ⟨y, hsite y hy h, (dist_self y).le⟩, fun x hx h => ⟨x, hpt x hx h, (dist_self x).le⟩⟩
  obtain ⟨k, -, p, q, hT, hp, hq⟩ := hd.triangle_at_site hm (dist_self a).le haT hA
  have hp' := dist_le_zero.1 hp
  have hq' := dist_le_zero.1 hq
  have h1 : ori a p q = √3 / 2 := by
    rw [ori, hp', hq', nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, cross_e_e, ← Real.sin_pi_div_three]
    congr 1
    push_cast
    ring
  rw [exF, hT.triVol_eq_ori, h1]
  ring
theorem convex_level (α K : ℝ) : Convex ℝ {z : R2d | |lvl 0 α z| ≤ K} := by
  have hl : IsLinearMap ℝ fun z : R2d => (inner ℝ z (e (α + π / 2)) : ℝ) :=
    ⟨fun x y => inner_add_left _ _ _, fun c x => by rw [real_inner_smul_left, smul_eq_mul]⟩
  have h1 := (convex_halfSpace_ge hl (-K)).inter (convex_halfSpace_le hl K)
  have h2 : {z : R2d | |lvl 0 α z| ≤ K} = {w : R2d | -K ≤ (inner ℝ w (e (α + π / 2)) : ℝ)} ∩ {w | (inner ℝ w (e (α + π / 2)) : ℝ) ≤ K} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lvl, sub_zero, abs_le]
  rw [h2]
  exact h1
theorem dist_zero_le (α : ℝ) (z : R2d) : dist z 0 ≤ |pos 0 α z| + |lvl 0 α z| := by
  have h := dist_sq_pos_lvl 0 α z 0
  have e1 : pos 0 α (0 : R2d) = 0 := by rw [pos, sub_self, inner_zero_left]
  have e2 : lvl 0 α (0 : R2d) = 0 := by rw [lvl, sub_self, inner_zero_left]
  rw [e1, e2, sub_zero, sub_zero, ← sq_abs (pos 0 α z), ← sq_abs (lvl 0 α z)] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  nlinarith [mul_nonneg (abs_nonneg (pos 0 α z)) (abs_nonneg (lvl 0 α z))]
theorem sum_exF_le {Y : Finset R2d} {𝒯 𝒢 : Finset (Finset R2d)} (hd : IsDelaunay Y 𝒯) (hG : 𝒢 ⊆ 𝒯) {α ℓ K : ℝ} (hℓ : 0 ≤ ℓ) (hK : 0 < K)
    (hA : ∀ T ∈ 𝒢, AdmissibleF T) (hc : ∀ T ∈ 𝒢, |pos 0 α (centroid T)| ≤ ℓ / 2) (hl : ∀ T ∈ 𝒢, ∀ v ∈ T, |lvl 0 α v| ≤ K) :
    ∑ T ∈ 𝒢, exF T ≤ 2 * K * (ℓ + 4) := by
  have h1 : ∑ T ∈ 𝒢, exF T ≤ ∑ T ∈ 𝒢, triVol T := Finset.sum_le_sum fun T _ => by
    rw [exF]
    linarith [Real.sqrt_nonneg 3]
  have hv := Price.Col.volume_slab 0 α (l := ℓ / 2 + 2) (a := -K) (c := K) (by linarith) (by linarith)
  have hfin : volume (slab 0 α (ℓ / 2 + 2) (-K) K) ≠ ⊤ := by
    intro h
    rw [Measure.real, h, ENNReal.toReal_top] at hv
    have : 0 < 2 * (ℓ / 2 + 2) * (K - -K) := by
      have : 0 < K - -K := by linarith
      positivity
    linarith
  have h2 : (⋃ T ∈ 𝒢, convexHull ℝ (T : Set R2d)) ⊆ slab 0 α (ℓ / 2 + 2) (-K) K := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    have k1 : |lvl 0 α z| ≤ K := convexHull_min (fun v hv => hl T hT v (Finset.mem_coe.1 hv)) (convex_level α K) hzT
    have k2 := (hA T hT).dist_le_two_of_mem hzT (Cut.centroid_mem (hd.triple T (hG hT)).2.1)
    have k3 := abs_le.1 ((abs_pos_sub_le 0 α z (centroid T)).trans k2)
    have k4 := abs_le.1 (hc T hT)
    exact mem_slab.2 ⟨abs_le.2 ⟨by linarith [k3.1, k4.1], by linarith [k3.2, k4.2]⟩, abs_le.1 k1⟩
  have h3 : (volume (⋃ T ∈ 𝒢, convexHull ℝ (T : Set R2d))).toReal ≤ volume.real (slab 0 α (ℓ / 2 + 2) (-K) K) :=
    measureReal_mono h2 hfin
  rw [← hd.sum_triVol_sub hG, hv] at h3
  linarith
end Ch
open Ch in
theorem cheapWindow : ∃ C L : ℝ, 0 ≤ C ∧ ∀ (α ℓ h η t : ℝ), 0 < h → 0 ≤ η → 1 ≤ ℓ → L ≤ h * ℓ →
    ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), IsWindow Y 𝒯 α ℓ h η t ∧ windowEx 𝒯 α ℓ h ≤ C * ℓ := by
  classical
  refine ⟨45, 3, by norm_num, fun α ℓ h η t hh hη hℓ hL => ?_⟩
  obtain ⟨Z, hSZ, hZ, hsat⟩ := exists_saturated (sep_seed α t)
  have up : ∀ z ∈ Z, 3 / 2 ≤ lvl 0 α z → z ∈ unitLattice 0 0 := by
    intro z hz h1
    obtain ⟨s, hs, hd⟩ := Floor.exists_site_lt 0 0 z
    have h2 := (abs_le.1 (abs_lvl_sub_le 0 α z s)).2
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inl ⟨hs, by linarith⟩)) hd]
  have low : ∀ z ∈ Z, lvl 0 α z ≤ -(3 / 2) → z ∈ unitLattice t 0 := by
    intro z hz h1
    obtain ⟨s, hs, hd⟩ := Floor.exists_site_lt t 0 z
    have h2 := (abs_le.1 (abs_lvl_sub_le 0 α z s)).1
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inr ⟨hs, by linarith⟩)) hd]
  set U := slab 0 α (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10) with hU
  set ρ : ℝ := ℓ / 2 + 10 + (4 * h * ℓ + 10) with hρ
  have hUb : U ⊆ Metric.closedBall 0 ρ := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
    have h4 : |lvl 0 α z| ≤ 4 * h * ℓ + 10 := abs_le.2 ⟨by linarith, h3⟩
    exact Metric.mem_closedBall.2 ((dist_zero_le α z).trans (add_le_add h1 h4))
  have h0U : (0 : R2d) ∈ U := by
    refine mem_slab.2 ⟨?_, ?_, ?_⟩ <;> simp only [pos, lvl, sub_self, inner_zero_left, abs_zero] <;> nlinarith
  have hcov : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Z, dist x y ≤ 1 := fun _ _ x _ => by
    obtain ⟨y, hy, hd⟩ := hsat x
    exact ⟨y, hy, hd.le⟩
  have hR : ρ + 3 ≤ ρ + 4 := by linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region hZ ⟨0, h0U⟩ hUb hR hcov
  have hreg := hd.region hZ hUb hR hcov hY
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => ((hY y).1 hy).1
  have hUY : ∀ z ∈ Z, z ∈ U → z ∈ Y := fun z hz hzU => (hY z).2 ⟨hz, by linarith [Metric.mem_closedBall.1 (hUb hzU)]⟩
  have hm0 : 0 ≤ η * h * ℓ ^ 2 := by positivity
  have hηℓ : 0 ≤ η / ℓ := by positivity
  refine ⟨Y, 𝒯, ⟨hZ.mono fun y hy => hYZ y (Finset.mem_coe.1 hy), hd, ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨T, hT, hzT⟩ := hreg.1 z hz
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  ·
    refine ⟨0, 0, by rwa [tiltDist_self], ∅, ∅, by simpa using hm0, by simpa using hm0, fun y hy _ => ?_, fun x hx _ => ?_⟩
    · obtain ⟨-, h2, -⟩ := mem_slab.1 hy.2
      exact ⟨y, up y (hYZ y (Finset.mem_coe.1 hy.1)) (by linarith), by rwa [dist_self]⟩
    · obtain ⟨h1, h2, h3⟩ := mem_slab.1 hx.2
      refine ⟨x, Finset.mem_coe.2 (hUY x (hSZ (Or.inl ⟨hx.1, by linarith⟩)) (mem_slab.2 ⟨h1, by linarith, by linarith⟩)), by rwa [dist_self]⟩
  ·
    refine ⟨t, 0, by rwa [tiltDist_self], ∅, ∅, by simpa using hm0, by simpa using hm0, fun y hy _ => ?_, fun x hx _ => ?_⟩
    · obtain ⟨-, -, h3⟩ := mem_slab.1 hy.2
      exact ⟨y, low y (hYZ y (Finset.mem_coe.1 hy.1)) (by linarith), by rwa [dist_self]⟩
    · obtain ⟨h1, h2, h3⟩ := mem_slab.1 hx.2
      refine ⟨x, Finset.mem_coe.2 (hUY x (hSZ (Or.inr ⟨hx.1, by linarith⟩)) (mem_slab.2 ⟨h1, by linarith, by linarith⟩)), by rwa [dist_self]⟩
  have hcU : ∀ T, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → centroid T ∈ U := by
    intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hT
    exact mem_slab.2 ⟨by linarith, by linarith, by linarith⟩
  have hadm : ∀ T ∈ 𝒯, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → AdmissibleF T := fun T hT hc =>
    (hreg.2 T hT ⟨centroid T, Cut.centroid_mem (hd.triple T hT).2.1, hcU T hc⟩).1
  have zero : ∀ T ∈ 𝒯, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → (¬ ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2) → exF T = 0 := by
    intro T hT hc hv
    push Not at hv
    obtain ⟨a, haT, ha⟩ := hv
    have hA := hadm T hT hc
    have haZ := hYZ a ((hd.triple T hT).1 haT)
    have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 haT)) (Cut.centroid_mem (hd.triple T hT).2.1)
    have h2 := Metric.mem_closedBall.1 (hUb (hcU T hc))
    have near : ∀ x : R2d, dist x a ≤ 2 → dist x 0 ≤ ρ + 4 := fun x hx => by
      linarith [dist_triangle x a 0, dist_triangle a (centroid T) 0]
    rcases lt_abs.1 ha with h3 | h3
    · have haP := up a haZ (by linarith)
      refine exF_eq_zero (θ := 0) (hd.dtri hT) hA haT (fun y hy hya => ?_) (fun x hx hxa => ?_)
      · rw [unitLattice_eq_of_mem haP]
        exact up y (hYZ y hy) (by linarith [(abs_le.1 (abs_lvl_sub_le 0 α y a)).1])
      · rw [unitLattice_eq_of_mem haP] at hx
        exact (hY x).2 ⟨hSZ (Or.inl ⟨hx, by linarith [(abs_le.1 (abs_lvl_sub_le 0 α x a)).1]⟩), near x hxa⟩
    · have haP := low a haZ (by linarith)
      refine exF_eq_zero (θ := t) (hd.dtri hT) hA haT (fun y hy hya => ?_) (fun x hx hxa => ?_)
      · rw [unitLattice_eq_of_mem haP]
        exact low y (hYZ y hy) (by linarith [(abs_le.1 (abs_lvl_sub_le 0 α y a)).2])
      · rw [unitLattice_eq_of_mem haP] at hx
        exact (hY x).2 ⟨hSZ (Or.inr ⟨hx, by linarith [(abs_le.1 (abs_lvl_sub_le 0 α x a)).2]⟩), near x hxa⟩
  unfold windowEx exIn
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset R2d => ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2),
    Finset.sum_eq_zero (s := Finset.filter (fun T : Finset R2d => ¬ ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2) _) fun T hT => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact zero T h3 h4 h2, add_zero]
  refine (sum_exF_le hd (α := α) (ℓ := ℓ) (K := 9 / 2) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (by linarith) (by norm_num)
    (fun T hT => ?_) (fun T hT => ?_) (fun T hT => (Finset.mem_filter.1 hT).2)).trans (by linarith)
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hT).1
    exact hadm T h3 h4
  · exact (mem_slab.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).2).1
end
end Zigzag
end E99Hoop
end

section -- E99Hoop.Price.Ends
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
noncomputable section
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
theorem E99Hoop.Cut.Above.hp_lv_ge {Q : Cut} {p : R2d} (h : Q.Above p) (hσ : Q.σ ≤ 1 / 100) : Q.c - 1 / 100 ≤ Q.lv p := by
  rcases h with h | ⟨x, -, h1, h2⟩
  · linarith
  · have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p x)).1
    simp only [Cut.lv] at *
    linarith
end
namespace E99Hoop.Price
noncomputable section
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
theorem E99Hoop.Cut.hp_lv_le_of_not {Q : Cut} {p : R2d} (h : ¬ Q.Above p) : Q.lv p ≤ Q.c + 3 := not_lt.1 fun h1 => h (Or.inl h1)
end
namespace E99Hoop.Price
noncomputable section
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
theorem card_dE_le (hd : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) : (dE T).card ≤ 3 := by
  classical
  obtain ⟨a, b, c, h⟩ := hd.exists_triOf hT
  rw [h.dE_eq]
  exact Finset.card_le_three
theorem end_sum (hd : IsDelaunay Y 𝒯) (hC : 0 ≤ C) (hΦ : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C) (z₀ : R2d) (φ ℓ a H : ℝ) (hH : 0 ≤ H)
    (R : Finset (R2d × R2d))
    (hR : ∀ e ∈ R, ∃ T ∈ 𝒯, AdmissibleF T ∧ e ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
      a ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ a + H) :
    |∑ e ∈ R, Φ e.1 e.2| ≤ C * (15552 * (H / 8 + 1)) := by
  classical
  let 𝒮 : ℝ → Finset (Finset R2d) := fun p₀ => 𝒯.filter fun T => AdmissibleF T ∧ |pos z₀ φ (centroid T) - p₀| ≤ 8 ∧
    a ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ a + H
  have h1 : ∀ p₀, ((𝒮 p₀).card : ℝ) ≤ 2592 * (H / 8 + 1) := fun p₀ =>
    card_near_le hd (Finset.filter_subset _ _) (fun T hT => (Finset.mem_filter.1 hT).2.1) z₀ φ p₀ a H hH
      fun T hT => ⟨centroid T, centroid_mem_hull (hd.triple T (Finset.mem_filter.1 hT).1).2.1, (Finset.mem_filter.1 hT).2.2⟩
  have h2 : R ⊆ (𝒮 (ℓ / 2) ∪ 𝒮 (-(ℓ / 2))).biUnion dE := by
    intro e he
    obtain ⟨T, hT, hA, h3, h4, h5⟩ := hR e he
    refine Finset.mem_biUnion.2 ⟨T, ?_, h3⟩
    rw [Finset.mem_union]
    rcases h4 with h4 | h4
    · exact Or.inl (Finset.mem_filter.2 ⟨hT, hA, h4, h5⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hT, hA, h4, h5⟩)
  have h3 : (R.card : ℝ) ≤ 15552 * (H / 8 + 1) := by
    have h4 : R.card ≤ (𝒮 (ℓ / 2) ∪ 𝒮 (-(ℓ / 2))).card * 3 := by
      refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le_card_mul _ _ _ fun T hT => card_dE_le hd ?_)
      rcases Finset.mem_union.1 hT with hT | hT <;> exact (Finset.mem_filter.1 hT).1
    have h5 := h4.trans (Nat.mul_le_mul_right 3 (Finset.card_union_le _ _))
    have h6 : (R.card : ℝ) ≤ ((𝒮 (ℓ / 2)).card + (𝒮 (-(ℓ / 2))).card) * 3 := by exact_mod_cast h5
    linarith [h1 (ℓ / 2), h1 (-(ℓ / 2))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun e he => ?_).trans ?_)
  · obtain ⟨T, hT, hA, h4, -⟩ := hR e he
    obtain ⟨x, y, w, hx⟩ := hd.exists_triOf hT
    obtain ⟨d, h5⟩ := hx.mem_dE.1 h4
    exact hΦ _ _ (hA.dist_le_two h5.ha h5.hb)
  · rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h3 hC
theorem ori_behind (a b : R2d) (h : a ≠ b) : ori a b (a + (-(1 / 2 : ℝ)) • J (b - a)) < 0 := by
  rw [ori_add_smul, ori_left]
  have := cross_sub_J_pos h
  linarith
theorem dist_behind (a b : R2d) : dist (a + (-(1 / 2 : ℝ)) • J (b - a)) a = dist a b / 2 := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, norm_neg, dist_comm a b, dist_eq_norm]
  norm_num
  ring
theorem exists_across_clean (hd : IsDelaunay Y 𝒯) {U : Set R2d} (hU : CleanOn 𝒯 U) {T : Finset R2d} (hT : T ∈ 𝒯) (hA : AdmissibleF T) {a b c : R2d}
    (h : TriOf T a b c) (hball : Metric.closedBall a 1 ⊆ U) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d ∧ AdmissibleF T' := by
  have hab := (ne_of_ori_pos h.2).1
  have h1 : a + (-(1 / 2 : ℝ)) • J (b - a) ∈ U := by
    apply hball
    rw [Metric.mem_closedBall, dist_behind]
    linarith [hA.dist_le_two h.ha h.hb]
  have h2 := hU.2 h1
  rw [hd.cover] at h2
  obtain ⟨T', hT', d, h3⟩ := hd.exists_across hT h ⟨_, h2, ori_behind a b hab⟩
  exact ⟨T', hT', d, h3, hU.1 T' hT' ⟨a, subset_convexHull ℝ _ h3.hb, hball (Metric.mem_closedBall_self zero_le_one)⟩⟩
theorem closedBall_subset_slab {z₀ a : R2d} {φ l x y : ℝ} (h1 : |pos z₀ φ a| + 1 ≤ l) (h2 : x + 1 ≤ lvl z₀ φ a) (h3 : lvl z₀ φ a + 1 ≤ y) :
    Metric.closedBall a 1 ⊆ slab z₀ φ l x y := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have h4 := abs_le.1 ((abs_pos_sub_le z₀ φ z a).trans hz)
  have h5 := abs_le.1 ((abs_lvl_sub_le z₀ φ z a).trans hz)
  rw [mem_slab]
  refine ⟨?_, by linarith, by linarith⟩
  have h6 := abs_add_le (pos z₀ φ a) (pos z₀ φ z - pos z₀ φ a)
  rw [add_sub_cancel] at h6
  linarith [abs_le.2 h4]
theorem mem_lowEdges_of (hd : IsDelaunay Y 𝒯) {Q : Cut} {T T' : Finset R2d} {a b c d : R2d} (hT : T ∈ Q.up 𝒯) (h : TriOf T a b c) (hT' : T' ∈ 𝒯)
    (h' : TriOf T' b a d) (hno : ∀ p ∈ T', ¬ Q.Above p) : (a, b) ∈ Q.lowEdges 𝒯 := by
  classical
  refine Finset.mem_filter.2 ⟨(hd.mem_bdry (Finset.filter_subset _ _)).2 ⟨⟨T, hT, c, h⟩, fun S hS w hw hSu => ?_⟩, hno a h'.hb, hno b h'.ha⟩
  obtain rfl := hd.edge_unique hS hT' hw h'
  obtain ⟨p, hp, h1⟩ := (Finset.mem_filter.1 hSu).2.2.2
  exact hno p hp h1
structure Facing (𝒯 : Finset (Finset R2d)) (z₀ : R2d) (φ ℓ c₁ c₂ : ℝ) (Q₁ Q₂ : Cut) : Prop where
  m1 : ∀ {T}, T ∈ Q₁.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q₁.Above p
  m2 : ∀ {T}, T ∈ Q₂.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos z₀ φ (centroid T)| ≤ ℓ / 2 ∧ ∃ p ∈ T, Q₂.Above p
  a1 : ∀ {p}, Q₁.Above p → c₁ - 1 / 100 ≤ lvl z₀ φ p
  a2 : ∀ {p}, Q₂.Above p → lvl z₀ φ p ≤ -c₂ + 1 / 100
  n1 : ∀ {p}, ¬ Q₁.Above p → lvl z₀ φ p ≤ c₁ + 3
  n2 : ∀ {p}, ¬ Q₂.Above p → -c₂ - 3 ≤ lvl z₀ φ p
end
end E99Hoop.Price
noncomputable section
open E99Hoop.Price
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
theorem E99Hoop.Cut.hp_mem_up {Q : Cut} {T : Finset R2d} :
    T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ |pos Q.z₀ Q.φ (centroid T)| ≤ Q.ℓ / 2 ∧ ∃ p ∈ T, Q.Above p := by
  classical
  exact Finset.mem_filter
end
namespace E99Hoop.Price
noncomputable section
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {Φ : R2d → R2d → ℝ} {C : ℝ}
theorem facing_of {z₀ : R2d} {φ ℓ c₁ c₂ : ℝ} (Q₁ Q₂ : Cut) (e1 : Q₁.z₀ = z₀) (e2 : Q₁.φ = φ) (e3 : Q₁.ℓ = ℓ) (e4 : Q₁.c = c₁) (e5 : Q₁.σ ≤ 1 / 100)
    (f1 : Q₂.z₀ = z₀) (f2 : Q₂.φ = φ + π) (f3 : Q₂.ℓ = ℓ) (f4 : Q₂.c = c₂) (f5 : Q₂.σ ≤ 1 / 100) (𝒯 : Finset (Finset R2d)) :
    Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    rw [Cut.hp_mem_up, e1, e2, e3]
  · intro T
    rw [Cut.hp_mem_up, f1, f2, f3, pos_flip, abs_neg]
  · intro p h
    have h5 := h.hp_lv_ge e5
    rwa [Cut.lv, e1, e2, e4] at h5
  · intro p h
    have h5 := h.hp_lv_ge f5
    rw [Cut.lv, f1, f2, f4, lvl_flip] at h5
    linarith
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rwa [Cut.lv, e1, e2, e4] at h5
  · intro p h
    have h5 := Cut.hp_lv_le_of_not h
    rw [Cut.lv, f1, f2, f4, lvl_flip] at h5
    linarith
theorem mem_hull_of_mem {T : Finset R2d} {p : R2d} (h : p ∈ T) : p ∈ hull T := subset_convexHull ℝ _ h
namespace Facing
variable {z₀ : R2d} {φ ℓ c₁ c₂ H : ℝ} {Q₁ Q₂ : Cut}
theorem lvl_mem (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (h1 : -H + 20 ≤ c₁) (h3 : -H + 20 ≤ c₂) {T : Finset R2d} (hT1 : T ∈ Q₁.up 𝒯) (hT2 : T ∈ Q₂.up 𝒯)
    {x : R2d} (hx : x ∈ hull T) : -H + 17 ≤ lvl z₀ φ x ∧ lvl z₀ φ x ≤ H - 17 := by
  obtain ⟨-, hA, -, p, hp, h5⟩ := F.m1.1 hT1
  obtain ⟨-, -, -, q, hq, h6⟩ := F.m2.1 hT2
  have h7 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hp))
  have h8 := abs_le.1 (abs_lvl_sub_le_two (z₀ := z₀) (φ := φ) hA hx (mem_hull_of_mem hq))
  have := F.a1 h5
  have := F.a2 h6
  constructor <;> linarith
variable [DecidableEq (Finset R2d)]
theorem low₁_subset (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Q₁.lowEdges 𝒯 ⊆ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯) := by
  classical
  have hsub1 : Q₁.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 hT).1
  intro e he
  obtain ⟨h5, h6, -⟩ := Finset.mem_filter.1 he
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub1).1 h5
  refine (hd.mem_bdry (Finset.inter_subset_left.trans hsub1)).2
    ⟨⟨T, ?_, d, hTd⟩, fun S hS w hw hSu => h7 S hS w hw (Finset.mem_inter.1 hSu).1⟩
  obtain ⟨h8, h9, h10, -⟩ := F.m1.1 hT
  refine Finset.mem_inter.2 ⟨hT, F.m2.2 ⟨h8, h9, h10, e.1, hTd.ha, ?_⟩⟩
  by_contra h11
  linarith [F.n1 h6, F.n2 h11]
theorem low₂_subset (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Q₂.lowEdges 𝒯 ⊆ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯) := by
  classical
  have hsub2 : Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m2.1 hT).1
  intro e he
  obtain ⟨h5, h6, -⟩ := Finset.mem_filter.1 he
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub2).1 h5
  refine (hd.mem_bdry (Finset.inter_subset_right.trans hsub2)).2
    ⟨⟨T, ?_, d, hTd⟩, fun S hS w hw hSu => h7 S hS w hw (Finset.mem_inter.1 hSu).2⟩
  obtain ⟨h8, h9, h10, -⟩ := F.m2.1 hT
  refine Finset.mem_inter.2 ⟨F.m1.2 ⟨h8, h9, h10, e.1, hTd.ha, ?_⟩, hT⟩
  by_contra h11
  linarith [F.n2 h6, F.n1 h11]
omit [DecidableEq (Finset R2d)] in
theorem low_disjoint (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (h2 : c₁ ≤ -20) (h4 : c₂ ≤ -20) :
    Disjoint (Q₁.lowEdges 𝒯) (Q₂.lowEdges 𝒯) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  linarith [F.n1 (Finset.mem_filter.1 he).2.1, F.n2 (Finset.mem_filter.1 he').2.1]
theorem near_end (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (hU : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-H - 10) (H + 10)))
    (h1 : -H + 20 ≤ c₁) (h3 : -H + 20 ≤ c₂) {e : R2d × R2d} (he : e ∈ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯)) (he1 : e ∉ Q₁.lowEdges 𝒯) (he2 : e ∉ Q₂.lowEdges 𝒯) :
    ∃ T ∈ 𝒯, AdmissibleF T ∧ e ∈ dE T ∧ (|pos z₀ φ (centroid T) - ℓ / 2| ≤ 8 ∨ |pos z₀ φ (centroid T) - -(ℓ / 2)| ≤ 8) ∧
      -H ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ -H + 2 * H := by
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  obtain ⟨⟨T, hT, d, hTd⟩, h7⟩ := (hd.mem_bdry hsub).1 he
  obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
  obtain ⟨h8, hA, h10, -⟩ := F.m1.1 hT1
  have hc := hcen T h8
  have hl := F.lvl_mem h1 h3 hT1 hT2 hc
  have hl1 := F.lvl_mem h1 h3 hT1 hT2 (mem_hull_of_mem hTd.ha)
  have hp1 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA (mem_hull_of_mem hTd.ha) hc)
  have h10' := abs_le.1 h10
  have hp3 : |pos z₀ φ e.1| ≤ ℓ / 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨T', hT', d', hTd', hA'⟩ := exists_across_clean hd hU h8 hA hTd
    (closedBall_subset_slab (by linarith) (by linarith) (by linarith))
  refine ⟨T, h8, hA, hTd.mem_dE.2 ⟨d, hTd⟩, ?_, by linarith, by linarith⟩
  have hp2 := abs_le.1 (abs_pos_sub_le_two (z₀ := z₀) (φ := φ) hA' (mem_hull_of_mem hTd'.hb) (hcen T' hT'))
  by_cases hcol : |pos z₀ φ (centroid T')| ≤ ℓ / 2
  · exfalso
    apply h7 T' hT' d' hTd'
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · by_contra h11
      exact he1 (mem_lowEdges_of hd hT1 hTd hT' hTd' fun p hp h12 => h11 (F.m1.2 ⟨hT', hA', hcol, p, hp, h12⟩))
    · by_contra h11
      exact he2 (mem_lowEdges_of hd hT2 hTd hT' hTd' fun p hp h12 => h11 (F.m2.2 ⟨hT', hA', hcol, p, hp, h12⟩))
  · rw [not_le, lt_abs] at hcol
    rcases hcol with h11 | h11
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
theorem between_sum (F : Facing 𝒯 z₀ φ ℓ c₁ c₂ Q₁ Q₂) (hd : IsDelaunay Y 𝒯) (hC : 0 ≤ C) (hΦ : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C)
    (hU : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-H - 10) (H + 10))) (h1 : -H + 20 ≤ c₁) (h2 : c₁ ≤ -20) (h3 : -H + 20 ≤ c₂) (h4 : c₂ ≤ -20) :
    |∑ e ∈ bdry (Q₁.up 𝒯 ∩ Q₂.up 𝒯), Φ e.1 e.2 - (∑ e ∈ Q₁.lowEdges 𝒯, Φ e.1 e.2 + ∑ e ∈ Q₂.lowEdges 𝒯, Φ e.1 e.2)| ≤
        C * (15552 * (2 * H / 8 + 1)) := by
  classical
  rw [← Finset.sum_union (F.low_disjoint h2 h4), ← Finset.sum_sdiff (Finset.union_subset (F.low₁_subset hd h2 h4) (F.low₂_subset hd h2 h4)), add_sub_cancel_right]
  refine end_sum hd hC hΦ z₀ φ ℓ (-H) (2 * H) (by linarith) _ fun e he => ?_
  obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 he
  rw [Finset.mem_union, not_or] at h6
  exact F.near_end hd hU h1 h3 h5 h6.1 h6.2
end Facing
end
end E99Hoop.Price
end

section -- E99Hoop.Price.RimChain
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem exists_Icc_eq (J : Finset ℤ) (hJ : J.Nonempty) (hc : ∀ a ∈ J, ∀ b ∈ J, ∀ i, a ≤ i → i ≤ b → i ∈ J) : ∃ a b, a ≤ b ∧ J = Finset.Icc a b := by
  refine ⟨J.min' hJ, J.max' hJ, J.min'_le _ (J.max'_mem hJ), ?_⟩
  ext i
  rw [Finset.mem_Icc]
  exact ⟨fun h => ⟨J.min'_le _ h, J.le_max' _ h⟩, fun h => hc _ (J.min'_mem hJ) _ (J.max'_mem hJ) i h.1 h.2⟩
end E99Hoop.Price
section
open E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem E99Hoop.IsAngles.hp_succ_eq (hα : IsAngles k v α) (i : ℤ) : v ((i : ZMod k) + 1) = v (i : ZMod k) + e (α i) := by
  have := hα.dir i
  push_cast at this
  rw [← this]
  abel
end
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
end E99Hoop.Price
section
open E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem E99Hoop.IsAngles.hp_pos_succ (hα : IsAngles k v α) (z₀ : R2d) (φ : ℝ) (i : ℤ) :
    pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) = pos z₀ φ (v (i : ZMod k)) + Real.cos (α i - φ) := by
  push_cast
  rw [hα.hp_succ_eq, pos_add_e]
end
namespace E99Hoop.Price
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem exists_chain (h : Hoop A k v) (z₀ : R2d) (φ B : ℝ) : ∃ R : Finset (R2d × R2d),
    (∀ e' : R2d × R2d, e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ B ∧ -B ≤ pos z₀ φ (v (i + 1))) ∧
    ∀ {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C ζ : ℝ}, Wave θ o Φ P C → 0 < ζ →
      (∀ (i : ZMod k) (β : ℝ), v (i + 1) = v i + e β → (v i, v (i + 1)) ∈ R → ζ ≤ tiltDist β θ) → |∑ e' ∈ R, Φ e'.1 e'.2| ≤ C / ζ := by
  classical
  obtain ⟨α, hα⟩ := h.exists_angles
  have hπ := Real.pi_pos
  have hk : 0 < k := by have := h.three; omega
  haveI := h.neZero
  set u := φ + π / 2 with hu
  obtain ⟨m, n, -, hnk, hmn, -⟩ := exists_run hα.strictMono hα.period (a := u) (b := u + π) (by linarith) (by linarith)
  have hcos : ∀ i, m ≤ i → i < n → Real.cos (α i - φ) ≤ 0 := by
    intro i h1 h2
    obtain ⟨h3, h4⟩ := (hmn i).2 ⟨h1, h2⟩
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos' : ∀ i, m ≤ i → i < n → u < α i → Real.cos (α i - φ) < 0 := by
    intro i h1 h2 h5
    obtain ⟨h3, h4⟩ := (hmn i).2 ⟨h1, h2⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hdec : ∀ i j : ℤ, m ≤ i → i ≤ j → j ≤ n → pos z₀ φ (v (j : ZMod k)) ≤ pos z₀ φ (v (i : ZMod k)) := by
    intro i j h1 h2 h3
    have hstep : ∀ d : ℕ, i + d ≤ n → pos z₀ φ (v ((i + d : ℤ) : ZMod k)) ≤ pos z₀ φ (v (i : ZMod k)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [show i + ((d + 1 : ℕ) : ℤ) = i + d + 1 by omega, hα.hp_pos_succ]
        linarith [ih (by omega), hcos (i + d) (by omega) (by omega)]
    have hj : j = i + (j - i).toNat := by omega
    rw [hj]
    exact hstep (j - i).toNat (by omega)
  set J : Finset ℤ := (Finset.Ico m n).filter fun i => u < α i ∧ pos z₀ φ (v (i : ZMod k)) ≤ B ∧ -B ≤ pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) with hJ
  have mJ : ∀ {i}, i ∈ J ↔ (m ≤ i ∧ i < n) ∧ u < α i ∧ pos z₀ φ (v (i : ZMod k)) ≤ B ∧ -B ≤ pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) := by
    intro i
    rw [hJ, Finset.mem_filter, Finset.mem_Ico]
  have hstrict : ∀ i ∈ J, ∀ j ∈ J, i < j → pos z₀ φ (v (j : ZMod k)) < pos z₀ φ (v (i : ZMod k)) := by
    intro i hi j hj hij
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := mJ.1 hi
    have h4 := hdec (i + 1) j (by omega) (by omega) (mJ.1 hj).1.2.le
    rw [hα.hp_pos_succ] at h4
    linarith [hcos' i h1 h2 h3]
  let f : ℤ → R2d × R2d := fun i => (v (i : ZMod k), v ((i : ZMod k) + 1))
  have hinj : Set.InjOn f J := by
    intro i hi j hj hij
    have h1 : v (i : ZMod k) = v (j : ZMod k) := congrArg Prod.fst hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := hstrict i hi j hj h2
      rw [h1] at this
      exact absurd this (lt_irrefl _)
    · exact h2
    · have := hstrict j hj i hi h2
      rw [h1] at this
      exact absurd this (lt_irrefl _)
  refine ⟨J.image f, fun e' => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mJ.1 hi
      have h6 := hα.hp_pos_succ z₀ φ i
      push_cast at h5 h6
      exact ⟨i, rfl, by linarith [hcos' i h1 h2 h3], h4, h5⟩
    · rintro ⟨i, rfl, h1, h2, h3⟩
      obtain ⟨n₀, rfl⟩ := ZMod.intCast_surjective i
      have h4 := hα.hp_pos_succ z₀ φ n₀
      push_cast at h4
      obtain ⟨l, h5, h6⟩ := exists_turn_of_cos_neg (x := α n₀ - φ) (by linarith)
      have h7 := shift_int hα.period n₀ l
      have h8 : ((n₀ + k * l : ℤ) : ZMod k) = (n₀ : ZMod k) := by
        push_cast
        rw [ZMod.natCast_self, zero_mul, add_zero]
      have h9 := (hmn (n₀ + k * l)).1 ⟨by rw [h7]; linarith, by rw [h7]; linarith⟩
      refine ⟨n₀ + k * l, mJ.2 ⟨h9, by rw [h7]; linarith, by rw [h8]; exact h2, ?_⟩, ?_⟩
      · rw [Int.cast_add, h8]
        simpa using h3
      · simp only [f, h8]
  · intro θ o Φ P C ζ hw hζ hsides
    rw [Finset.sum_image hinj]
    rcases J.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty, abs_zero]
      exact div_nonneg ((abs_nonneg _).trans (hw.bdd 0 0 (by simp))) hζ.le
    obtain ⟨a, b, hab, hJab⟩ := exists_Icc_eq J hne fun a ha b hb i hai hib => by
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mJ.1 ha
      obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := mJ.1 hb
      exact mJ.2 ⟨⟨by omega, by omega⟩, h3.trans_le (hα.strictMono.monotone hai), (hdec a i h1 hai (by omega)).trans h4,
        h5'.trans (hdec (i + 1) (b + 1) (by omega) (by omega) (by omega))⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, b + 1 = a + N := ⟨(b + 1 - a).toNat, by omega⟩
    have hmem : ∀ j : ℕ, j < N → a + j ∈ J := by
      intro j hj
      rw [hJab, Finset.mem_Icc]
      omega
    have hsum : ∑ i ∈ J, Φ (f i).1 (f i).2 = ∑ j ∈ Finset.range N, Φ (v ((a + j : ℤ) : ZMod k)) (v ((a + (j + 1 : ℕ) : ℤ) : ZMod k)) := by
      refine (Finset.sum_bij (fun (j : ℕ) _ => a + (j : ℤ)) (fun j hj => hmem j (Finset.mem_range.1 hj)) (fun i _ j _ hij => by omega)
        (fun i hi => ?_) fun j _ => ?_).symm
      · rw [hJab, Finset.mem_Icc] at hi
        exact ⟨(i - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      · simp only [f]
        push_cast
        rw [add_assoc]
    rw [hsum]
    have hch := hw.chain (fun j => v ((a + j : ℤ) : ZMod k)) (fun j => α (a + j)) N ζ hζ (fun j _ => ?_)
      (fun i j hij _ => hα.strictMono.monotone (by omega)) (fun j hj => ?_) (fun j hj => ?_) fun _ => 1
    · simpa using hch
    · have h1 := hα.hp_succ_eq (a + j)
      push_cast at h1 ⊢
      rw [← h1, add_assoc]
    · have h1 := (mJ.1 (hmem j hj)).1
      have h2 := (mJ.1 (hmem 0 (by omega))).1
      have h3 : a + (j : ℤ) ≤ a + k := by push_cast at h2; omega
      have h4 := hα.strictMono.monotone h3
      rw [hα.period] at h4
      simpa using h4
    · refine hsides ((a + j : ℤ) : ZMod k) _ (hα.hp_succ_eq _) (Finset.mem_image.2 ⟨a + j, hmem j hj, rfl⟩)
end E99Hoop.Price
end

section -- E99Hoop.Price.RimTilt
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Price
theorem tilt_small_of_cos {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ} (hx : 1 - τ ^ 2 / 5 ≤ Real.cos x) : tiltDist x 0 ≤ τ := by
  have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
  have h2 : toIocMod Real.two_pi_pos (-π) x = x + (-toIocDiv Real.two_pi_pos (-π) x : ℤ) * (2 * π) := by
    rw [toIocMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  set l := -toIocDiv Real.two_pi_pos (-π) x
  have h3 : tiltDist x 0 = tiltDist (x + l * (2 * π)) 0 := by
    rw [← tiltDist_add_int x 0 (6 * l)]
    congr 1
    push_cast
    ring
  have h4 : |x + l * (2 * π)| ≤ π := abs_le.2 ⟨h1.1.le, by linarith [h1.2]⟩
  have h5 := Real.cos_le_one_sub_mul_cos_sq h4
  rw [Real.cos_add_int_mul_two_pi] at h5
  rw [h3]
  refine (tiltDist_le_abs _ _).trans ?_
  rw [sub_zero]
  refine abs_le_of_sq_le_sq ?_ hτ
  have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have h6 : 2 / π ^ 2 * (x + l * (2 * π)) ^ 2 ≤ τ ^ 2 / 5 := by linarith
  have h7 : (x + l * (2 * π)) ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * (x + l * (2 * π)) ^ 2) := by
    have := Real.pi_pos
    field_simp
  rw [h7]
  calc π ^ 2 / 2 * (2 / π ^ 2 * (x + l * (2 * π)) ^ 2) ≤ π ^ 2 / 2 * (τ ^ 2 / 5) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 10 / 2 * (τ ^ 2 / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = τ ^ 2 := by ring
theorem abs_cross_le (v w : R2d) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  rw [← inner_J_left, ← norm_J v]
  exact abs_real_inner_le_norm _ _
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d}
theorem side_tilt_aux (h : Hoop A k v) {o p : R2d} {R ε δ α γ τ : ℝ} (hR : 0 < R) (hε : ε ≤ 1) (hin : Metric.closedBall o ((1 - ε) * R) ⊆ hull A) (i : ZMod k)
    (hγ : v (i + 1) - v i = e γ) (hp : p = v i ∨ p = v (i + 1)) (hd : dist p (o + R • e α) ≤ δ * R) (hτ : 0 ≤ τ) (hs : ε + δ ≤ τ ^ 2 / 5) :
    tiltDist γ (α + π / 2) ≤ τ := by
  have h1 : o - ((1 - ε) * R) • J (e γ) ∈ hull A := by
    apply hin
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_J, norm_e, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hR.le)]
  have h2 := h.hull_left i h1
  rw [hγ] at h2
  have hJJ : cross (e γ) (J (e γ)) = 1 := by
    rw [J_e, cross_e_e, add_sub_cancel_left, Real.sin_pi_div_two]
  have hcp : cross (e γ) (p - v i) = 0 := by
    rcases hp with rfl | rfl
    · rw [sub_self]
      simp [cross]
    · rw [hγ, cross_self]
  have e1 : o - ((1 - ε) * R) • J (e γ) - v i = (-((1 - ε) * R)) • J (e γ) + ((p - v i) + ((-R) • e α + (-1 : ℝ) • (p - (o + R • e α)))) := by module
  rw [e1, cross_add_right, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, hJJ, hcp, cross_e_e] at h2
  have h3 := abs_cross_le (e γ) (p - (o + R • e α))
  rw [norm_e, one_mul, ← dist_eq_norm] at h3
  have h4 := (abs_le.1 (h3.trans hd)).1
  have h5 : (1 - ε - δ) * R ≤ -Real.sin (α - γ) * R := by linarith
  have h6 := le_of_mul_le_mul_right h5 hR
  have h7 : tiltDist γ (α + π / 2) = tiltDist (γ - (α + π / 2)) 0 := by rw [tiltDist, tiltDist, sub_zero]
  rw [h7]
  refine tilt_small_of_cos hτ ?_
  rw [show γ - (α + π / 2) = -(α - γ) - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_neg]
  linarith
theorem side_tilt (h : Hoop A k v) {o p : R2d} {R ε δ α β τ : ℝ} (hR : 0 < R) (hε : ε ≤ 1) (hin : Metric.closedBall o ((1 - ε) * R) ⊆ hull A) (hpA : p ∈ A)
    (hqA : p + e β ∈ A) (hd : dist p (o + R • e α) ≤ δ * R) (hτ : 0 ≤ τ) (hs : ε + δ ≤ τ ^ 2 / 5) : tiltDist β (α + π / 2) ≤ τ := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.only p hpA (p + e β) hqA (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_e])
  · exact side_tilt_aux h hR hε hin i (by rw [← h2, ← h1, add_sub_cancel_left]) (Or.inl h1) hd hτ hs
  · have h3 := side_tilt_aux h hR hε hin i (γ := β + π) (by rw [← h2, ← h1, sub_add_cancel_left, e_add_pi]) (Or.inr h2) hd hτ hs
    have h4 := tiltDist_add_int β (α + π / 2) 3
    rw [show β + ((3 : ℤ) : ℝ) * (π / 3) = β + π by push_cast; ring] at h4
    rwa [h4] at h3
theorem inner_mass_zero (μ : Measure R2d) [IsFiniteMeasure μ] : ∀ᵐ α,
    Tendsto (fun r : ℝ => (μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  have hsing : (μ.restrict (Metric.ball (0 : R2d) 1)).MutuallySingular arcLen := by
    refine ⟨(Metric.ball (0 : R2d) 1)ᶜ, Metric.isOpen_ball.measurableSet.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl, Set.compl_inter_self, measure_empty]
    · rw [compl_compl, arcLen, Measure.map_apply continuous_e.measurable Metric.isOpen_ball.measurableSet]
      convert measure_empty (μ := volume.restrict turn)
      ext α
      simp
  have h1 := Limit.tendsto_rim_density (μ.restrict (Metric.ball (0 : R2d) 1))
  have h2 : ∀ᵐ α ∂(volume.restrict turn), (μ.restrict (Metric.ball (0 : R2d) 1)).rnDeriv arcLen (e α) = 0 :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (hsing.rnDeriv_ae_eq_zero)
  refine Limit.ae_of_ae_turn (p := fun x => Tendsto (fun r : ℝ => (μ.restrict (Metric.ball 0 1)).real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 0)) ?_
  filter_upwards [h1, h2] with α h1 h2
  rwa [h2, ENNReal.toReal_zero] at h1
theorem ae_tilt_ne {ι : Type} [Countable ι] (θ : ι → ℝ) : ∀ᵐ α : ℝ, ∀ i, 0 < tiltDist (α + π / 2) (θ i) := by
  rw [ae_all_iff]
  intro i
  have h1 : {α : ℝ | tiltDist α (θ i - π / 2) = 0}.Countable := countable_tiltDist_zero _
  filter_upwards [h1.ae_notMem volume] with α hα
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h2 => hα ?_
  have h3 : tiltDist (α + π / 2) (θ i) = tiltDist α (θ i - π / 2) := by
    rw [tiltDist, tiltDist]
    congr 2
    ring
  change tiltDist α (θ i - π / 2) = 0
  rw [← h3, ← h2]
end E99Hoop.Price
end

section -- E99Hoop.Exchange.Choice
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
namespace Choice
structure Good (μ : Measure R2d) (a f : ℝ → ℝ) (P : ℝ → ℝ → Prop) (lam ε δ x ρ : ℝ) : Prop where
  P : P x ρ
  le : ρ ≤ ε
  lo : 0 < x - ρ / 2
  hi : x + ρ / 2 < 2 * π
  mass : μ.real (Metric.closedBall (e x) (lam * ρ)) ≤ (a x + δ) * (2 * (lam * ρ))
  int : a x * ρ ≤ (∫ y in Metric.closedBall x (ρ / 2), f y) + δ * ρ
theorem tendsto_mul_right {k : ℝ} (hk : 0 < k) : Tendsto (fun ρ : ℝ => k * ρ) (𝓝[>] 0) (𝓝[>] 0) := Price.tendsto_mul_nhdsGT hk
theorem good_eventually {μ : Measure R2d} {a : ℝ → ℝ}
    (ha : ∀ᵐ x : ℝ, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a x))) {S : Set ℝ} (hS : S ⊆ turn)
    (hf : Integrable (S.indicator a)) {P : ℝ → ℝ → Prop} (hP : ∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P x ρ) {lam ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hδ : 0 < δ) : ∀ᵐ x : ℝ, x ∈ S → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good μ a (S.indicator a) P lam ε δ x ρ := by
  have hne : ∀ᵐ x : ℝ, x ≠ 2 * π := by
    rw [ae_iff]
    simp
  filter_upwards [ha, hP, hne, (Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average hf.locallyIntegrable] with x h1 h2 h3 h4 hx
  have h5 : 0 < x := (hS hx).1
  have h6 : x < 2 * π := lt_of_le_of_ne (hS hx).2 h3
  have e1 := (h1.comp (tendsto_mul_right hlam)).eventually_lt_const (show a x < a x + δ by linarith)
  have e2 := ((h4.comp (Besicovitch.tendsto_filterAt volume x)).comp (tendsto_mul_right (k := 1 / 2) (by norm_num))).eventually_const_lt
    (show S.indicator a x - δ < S.indicator a x by linarith)
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min ε (min x (2 * π - x)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hε (lt_min h5 (by linarith))))
  filter_upwards [h2 hx, e1, e2, e3, self_mem_nhdsWithin] with ρ g1 g2 g3 g4 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨g5, g6⟩ := lt_min_iff.1 g4
  obtain ⟨g6, g7⟩ := lt_min_iff.1 g6
  refine ⟨g1, g5.le, by linarith, by linarith, ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at g2
    exact g2.le
  · simp only [Function.comp_apply] at g3
    rw [show 1 / 2 * ρ = ρ / 2 by ring, setAverage_eq, Real.volume_real_closedBall (by positivity), Set.indicator_of_mem hx, smul_eq_mul,
      show 2 * (ρ / 2) = ρ by ring, inv_mul_eq_div, lt_div_iff₀ hρ] at g3
    linarith
theorem exists_finite {S t : Set ℝ} (hS : MeasurableSet S) (hS1 : volume S ≠ ⊤) (ht : t.Countable) (r : ℝ → ℝ)
    (h0 : volume (S \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset t, volume (S \ ⋃ x ∈ F, Metric.closedBall (x : ℝ) (r x)) ≤ ENNReal.ofReal ε := by
  have := ht.to_subtype
  let U : Finset t → Set ℝ := fun F => S \ ⋃ x ∈ F, Metric.closedBall (x : ℝ) (r x)
  have hU : ∀ F, MeasurableSet (U F) := fun F => hS.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall)
  have hanti : Antitone U := fun F G hFG => Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left hFG)
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun F => (hU F).nullMeasurableSet) hanti
    ⟨∅, ne_top_of_le_ne_top hS1 (measure_mono Set.sdiff_subset)⟩
  have h1 : volume (⋂ F, U F) = 0 := by
    refine measure_mono_null (fun z hz => ?_) h0
    rw [Set.mem_iInter] at hz
    refine ⟨(hz ∅).1, fun hzt => ?_⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hzt
    exact (hz {⟨x, hx⟩}).2 (Set.mem_iUnion₂.2 ⟨⟨x, hx⟩, Finset.mem_singleton_self _, hzx⟩)
  rw [h1] at hlim
  obtain ⟨F, hF⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨F, hF.le⟩
end Choice
open Choice
theorem windowChoice : WindowChoice := by
  intro μ _ a ha hint S hSm hS P hP lam hlam ε hε
  have hpi := Real.pi_pos
  set f := S.indicator a with hfd
  have hf : Integrable f := (hint.mono_set hS).integrable_indicator hSm
  have hf0 : 0 ≤ᵐ[volume] f := by
    filter_upwards [ha] with x hx
    have h1 : 0 ≤ a x := ge_of_tendsto hx (eventually_mem_nhdsWithin.mono fun r hr => by
      have hr : 0 < r := hr
      positivity)
    rw [hfd, Pi.zero_apply]
    by_cases hx : x ∈ S
    · rwa [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = ε / (8 * π * lam) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hgood := good_eventually ha hS hf hP hlam hε hδ
  set s : Set ℝ := {x | x ∈ S ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good μ a f P lam ε δ x ρ} with hs
  have hsS : volume (S \ s) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
    exact fun h => hx.2 ⟨hx.1, h hx.1⟩
  obtain ⟨t, r, htc, hts, hr, hcov, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure ℝ)
    (fun x => {r | Good μ a f P lam ε δ x (2 * r)}) s (fun x hx η hη => by
      have h1 := (tendsto_mul_right (k := 2) two_pos).eventually hx.2
      obtain ⟨r, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hη)).exists
      exact ⟨r, h2, h3⟩) (fun _ => 1) (fun _ _ => one_pos)
  have hSt : volume (S \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hsS hcov)
    by_cases h : x ∈ s
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have hStop : volume S ≠ ⊤ := ne_top_of_le_ne_top (by rw [turn, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)
  obtain ⟨F, hF⟩ := exists_finite hSm hStop htc r hSt hε
  let E := F.equivFin.symm
  let y : Fin F.card → ℝ := fun l => ((E l : t) : ℝ)
  have hy : ∀ l, y l ∈ t := fun l => (E l : t).2
  have hyi : Function.Injective y := Subtype.val_injective.comp (Subtype.val_injective.comp E.injective)
  have hI : ∀ l, Set.Icc (y l - 2 * r (y l) / 2) (y l + 2 * r (y l) / 2) = Metric.closedBall (y l) (r (y l)) := fun l => by
    rw [Real.closedBall_eq_Icc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  have hG : ∀ l, Good μ a f P lam ε δ (y l) (2 * r (y l)) := fun l => (hr _ (hy l)).1
  have hr0 : ∀ l, 0 < r (y l) := fun l => (hr _ (hy l)).2.1
  have hpd : Pairwise fun l l' => Disjoint (Metric.closedBall (y l) (r (y l))) (Metric.closedBall (y l') (r (y l'))) :=
    fun l l' hl => hdisj (hy l) (hy l') (hyi.ne hl)
  refine ⟨F.card, y, fun l => 2 * r (y l), fun l => ⟨by linarith [hr0 l], (hG l).le, (hG l).P, (hG l).lo, (hG l).hi⟩, ?_, ?_, ?_⟩
  · intro l l' hl
    simp only [hI]
    exact hpd hl
  · simp only [hI]
    refine (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans hF
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
    refine Set.mem_iUnion.2 ⟨F.equivFin ⟨x, hx⟩, ?_⟩
    simpa [y, E] using hzx
  ·
    have h1 : ∑ l, ∫ z in Metric.closedBall (y l) (r (y l)), f z ≤ ∫ z in S, a z := by
      rw [← integral_iUnion_fintype (fun _ => measurableSet_closedBall) hpd fun _ => hf.integrableOn, ← integral_indicator hSm]
      exact setIntegral_le_integral hf hf0
    have h2 : ∑ l, 2 * r (y l) ≤ 2 * π := by
      have h3 := sum_measureReal_le_measureReal_univ (μ := (volume : Measure ℝ).restrict turn) (s := Finset.univ)
        (t := fun l => Metric.closedBall (y l) (r (y l))) (fun _ _ => measurableSet_closedBall) fun l _ l' _ hl => hpd hl
      have h4 : ((volume : Measure ℝ).restrict turn).real Set.univ = 2 * π := by
        rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
      rw [h4] at h3
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) h3
      rw [measureReal_restrict_apply measurableSet_closedBall, Set.inter_eq_left.2, Real.volume_real_closedBall (hr0 l).le]
      rw [← hI l]
      exact fun z hz => ⟨(hG l).lo.trans_le hz.1, hz.2.trans (hG l).hi.le⟩
    calc ∑ l, μ.real (Metric.closedBall (e (y l)) (lam * (2 * r (y l))))
        ≤ ∑ l, (2 * lam * (∫ z in Metric.closedBall (y l) (r (y l)), f z) + 4 * lam * δ * (2 * r (y l))) := by
          refine Finset.sum_le_sum fun l _ => (hG l).mass.trans ?_
          have h3 := (hG l).int
          rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * lam by positivity)
          linarith
      _ = 2 * lam * (∑ l, ∫ z in Metric.closedBall (y l) (r (y l)), f z) + 4 * lam * δ * ∑ l, 2 * r (y l) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * lam * (∫ z in S, a z) + 4 * lam * δ * (2 * π) := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 2 * lam * (∫ z in S, a z) + ε := by
          rw [hδd]
          field_simp
          ring
end
end E99Hoop.Exchange
end

section -- E99Hoop.Rim.FlatGeom
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace Fr
noncomputable section
theorem exists_step {f : ℕ → ℝ} {N : ℕ} {x : ℝ} (hN1 : 1 ≤ N) (h0 : x ≤ f 0) (hN : f N ≤ x) : ∃ j < N, f (j + 1) ≤ x ∧ x ≤ f j := by
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ N, x ≤ f j := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      by_contra h
      exact absurd (hc j (by omega) (not_le.1 h).le) (not_lt.2 (ih (by omega)))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact absurd (hc M (by omega) hN) (not_lt.2 (key M (by omega)))
theorem steps_le {f : ℕ → ℝ} {N : ℕ} (hs : ∀ j < N, f j - 1 ≤ f (j + 1)) (hm : ∀ j < N, f (j + 1) ≤ f j) (j m : ℕ) (h : j + m ≤ N) :
    f (j + m) ≤ f j ∧ f j - m ≤ f (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hs (j + m) (by omega)
    have h4 := hm (j + m) (by omega)
    rw [show j + (m + 1) = j + m + 1 by ring]
    push_cast
    constructor <;> linarith
theorem exists_window {f : ℕ → ℝ} {N : ℕ} {l : ℝ} (hl : 0 ≤ l) (hs : ∀ j < N, f j - 1 ≤ f (j + 1)) (hm : ∀ j < N, f (j + 1) ≤ f j)
    (h0 : l < f 0) (hN : f N < -l) :
    ∃ j₀ j₁ : ℕ, j₀ ≤ j₁ ∧ j₁ ≤ N ∧ (∀ j, j₀ ≤ j → j < j₁ → |f j| ≤ l) ∧ 2 * l - 1 ≤ (j₁ : ℝ) - j₀ := by
  classical
  have e0 : ∃ j, f j ≤ l := ⟨N, by linarith⟩
  have e1 : ∃ j, f j < -l := ⟨N, hN⟩
  have a1 : Nat.find e1 ≤ N := Nat.find_min' e1 hN
  have a2 : f (Nat.find e1) < -l := Nat.find_spec e1
  have a3 : f (Nat.find e0) ≤ l := Nat.find_spec e0
  have a4 : Nat.find e0 ≤ Nat.find e1 := Nat.find_min' e0 (by linarith)
  have a5 : ∀ j < Nat.find e0, l < f j := fun j hj => not_le.1 (Nat.find_min e0 hj)
  have a6 : ∀ j < Nat.find e1, -l ≤ f j := fun j hj => not_lt.1 (Nat.find_min e1 hj)
  generalize Nat.find e0 = j₀ at *
  generalize Nat.find e1 = j₁ at *
  refine ⟨j₀, j₁, a4, a1, fun j h1 h2 => abs_le.2 ⟨a6 j h2, ?_⟩, ?_⟩
  · have := (steps_le hs hm j₀ (j - j₀) (by omega)).1
    rw [show j₀ + (j - j₀) = j by omega] at this
    linarith
  · have h1 : l - 1 ≤ f j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h | h
      · rw [h]
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, j₀ = m + 1 := ⟨j₀ - 1, by omega⟩
        linarith [a5 m (by omega), hs m (by omega)]
    have h2 := (steps_le hs hm j₀ (j₁ - j₀) (by omega)).2
    rw [show j₀ + (j₁ - j₀) = j₁ by omega, Nat.cast_sub a4] at h2
    linarith
theorem pos_sub_pos (z₀ : R2d) (β : ℝ) (z z' : R2d) : pos z₀ (β - π) z - pos z₀ (β - π) z' = -inner ℝ (z - z') (e β) := by
  simp only [Price.pos_eq, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_sub_pi, Real.sin_sub_pi]
  ring
theorem lvl_sub_lvl (z₀ : R2d) (β : ℝ) (z z' : R2d) : lvl z₀ (β - π) z - lvl z₀ (β - π) z' = -inner ℝ (z - z') (e (β + π / 2)) := by
  simp only [Price.lvl_eq, inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring
theorem inner_normal (β : ℝ) (u : R2d) : inner ℝ u (e (β + π / 2)) = cross (e β) u := by
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring
theorem inner_out (z₀ : R2d) (β α : ℝ) {z x : R2d} (h : pos z₀ (β - π) z = pos z₀ (β - π) x) :
    inner ℝ (z - x) (e (α - π / 2)) = (lvl z₀ (β - π) z - lvl z₀ (β - π) x) * Real.cos (α - β) := by
  have h1 : inner ℝ (z - x) (e β) = 0 := by linarith [pos_sub_pos z₀ β z x]
  rw [lvl_sub_lvl, Real.cos_sub]
  have hs := Real.sin_sq_add_cos_sq β
  simp only [inner_eq, PiLp.sub_apply, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two] at h1 ⊢
  linear_combination (-(z 0 - x 0) * Real.sin α + (z 1 - x 1) * Real.cos α) * hs + (Real.cos β * Real.sin α - Real.sin β * Real.cos α) * h1
variable {A : Finset R2d}
def mid (H : RimData A) (a : ℤ) (β d : ℝ) : R2d := H.c a + (d / 2) • e β
structure Flat (H : RimData A) (a : ℤ) (N : ℕ) (β d η : ℝ) : Prop where
  η0 : 0 < η
  η1 : η ≤ 1 / 1000
  d0 : 0 < d
  N1 : 1 ≤ N
  ND : (N : ℝ) ≤ H.D / 4
  chord : H.c (a + N) - H.c a = d • e β
  lev : ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η
  ang : ∀ i, a ≤ i → i < a + N → |H.α i - β| ≤ 4 * η
  near : 33 / 10 / √√H.D ≤ 1 / 100
theorem small_of_sin {x : ℝ} {η : ℝ} (h1 : |x| ≤ π / 2) (h2 : |Real.sin x| ≤ 2 * η) : |x| ≤ 4 * η := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h3 := Real.mul_abs_le_abs_sin h1
  have h4 : 1 / 2 * |x| ≤ 2 / π * |x| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  linarith
theorem exists_dir (H : RimData A) {a : ℤ} {N : ℕ} {β d η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 1000) (hd : 0 < d) (hN1 : 1 ≤ N) (hND : (N : ℝ) ≤ H.D / 4)
    (hc : H.c (a + N) - H.c a = d • e β) (hl : ∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) (hn : 33 / 10 / √√H.D ≤ 1 / 100) :
    ∃ m : ℤ, Flat H a N (β + m * (2 * π)) d η := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  obtain ⟨m, ⟨m1, m2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (Real.two_pi_pos) β (H.α a - π)
  rw [zsmul_eq_mul] at m1 m2
  refine ⟨m, ?_⟩
  have he : e (β + m * (2 * π)) = e β := e_add_int_two_pi β m
  set γ := β + m * (2 * π) with hγ
  rw [← he] at hc hl
  have hD := H.D_ge
  obtain ⟨q1, q2⟩ := sqrt_facts hD
  have hturn : ∀ i, a ≤ i → i < a + N → 0 ≤ H.α i - H.α a ∧ H.α i - H.α a ≤ 1 := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = a + n := ⟨(i - a).toNat, by omega⟩
    refine ⟨by linarith [H.α_mono.monotone h1], (H.turn_le a n).trans ?_⟩
    have h3 : (n : ℝ) ≤ H.D / 4 := le_trans (by exact_mod_cast (by omega : n ≤ N)) hND
    have h4 : 2 * n / H.D ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h5 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) q1
    have h6 : 2 * n / H.D * (1 + 9 / √H.D) ≤ 1 / 2 * (1 + 9 / 20) := mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    linarith
  have hsin : ∀ i, a ≤ i → i < a + N → |Real.sin (H.α i - γ)| ≤ 2 * η := by
    intro i h1 h2
    have h3 : Real.sin (H.α i - γ) = cross (e γ) (H.c (i + 1) - H.c a) - cross (e γ) (H.c i - H.c a) := by
      rw [← cross_e_e, ← H.c_step i]
      simp only [cross, PiLp.sub_apply]
      ring
    have h4 := abs_le.1 (hl i h1 h2.le)
    have h5 := abs_le.1 (hl (i + 1) (by omega) (by omega))
    rw [h3, abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have ha0 := hsin a le_rfl (by omega)
  have ha1 : |H.α a - γ| ≤ π := by
    rw [abs_le]
    constructor <;> linarith
  have hcos : 0 < Real.cos (H.α a - γ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := Real.sin_sq_add_cos_sq (H.α a - γ)
    have h2 := abs_le.1 ha0
    have h3 : Real.cos (H.α a - γ) ≤ -(99 / 100) := by nlinarith [h2.1, h2.2]
    have h4 := H.angles.le_inner_chord (-e γ) 0 a N fun i i1 i2 => by
      obtain ⟨t0, t1⟩ := hturn i i1 i2
      rw [inner_neg_right, inner_e_e, show H.α i - γ = (H.α a - γ) + (H.α i - H.α a) by ring, Real.cos_add]
      have h5 : 1 / 2 ≤ Real.cos (H.α i - H.α a) := by
        have := Real.one_sub_sq_div_two_le_cos (x := H.α i - H.α a)
        nlinarith
      have h6 := abs_le.1 (Real.abs_sin_le_one (H.α i - H.α a))
      nlinarith [h2.1, h2.2, h6.1, h6.2]
    change _ ≤ inner ℝ (H.c (a + N) - H.c a) (-e γ) at h4
    rw [hc, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h4
    simp at h4
    linarith
  have ha2 : |H.α a - γ| ≤ π / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon.le (by linarith)
    rw [Real.cos_abs] at this
    linarith
  have ha3 := abs_le.1 (small_of_sin ha2 ha0)
  exact ⟨hη0, hη1, hd, hN1, hND, hc, hl, fun i i1 i2 => small_of_sin (by
    obtain ⟨t0, t1⟩ := hturn i i1 i2
    rw [abs_le]
    constructor <;> linarith [ha3.1, ha3.2]) (hsin i i1 i2), hn⟩
namespace Flat
variable {H : RimData A} {a : ℤ} {N : ℕ} {β d η : ℝ} (F : Flat H a N β d η)
theorem pos_c (i : ℤ) : pos (mid H a β d) (β - π) (H.c i) = d / 2 - inner ℝ (H.c i - H.c a) (e β) := by
  have h := pos_sub_pos (mid H a β d) β (H.c i) (mid H a β d)
  have h0 : pos (mid H a β d) (β - π) (mid H a β d) = 0 := by simp [pos]
  rw [h0, sub_zero, show H.c i - mid H a β d = (H.c i - H.c a) - (d / 2) • e β by rw [mid]; abel, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, norm_e] at h
  rw [h]
  simp
theorem lvl_c (i : ℤ) : lvl (mid H a β d) (β - π) (H.c i) = -cross (e β) (H.c i - H.c a) := by
  have h := lvl_sub_lvl (mid H a β d) β (H.c i) (mid H a β d)
  have h0 : lvl (mid H a β d) (β - π) (mid H a β d) = 0 := by simp [lvl]
  rw [h0, sub_zero, inner_normal, show H.c i - mid H a β d = (H.c i - H.c a) + (-(d / 2)) • e β by rw [mid]; module, cross_add_right, cross_smul_right,
    cross_self, mul_zero, add_zero] at h
  exact h
theorem pos_a : pos (mid H a β d) (β - π) (H.c a) = d / 2 := by
  rw [pos_c, sub_self, inner_zero_left, sub_zero]
theorem lvl_a : lvl (mid H a β d) (β - π) (H.c a) = 0 := by
  rw [lvl_c, sub_self]
  simp [cross]
include F
theorem pos_b : pos (mid H a β d) (β - π) (H.c (a + N)) = -(d / 2) := by
  rw [pos_c, F.chord, inner_smul_left, real_inner_self_eq_norm_sq, norm_e]
  simp
  ring
theorem lvl_b : lvl (mid H a β d) (β - π) (H.c (a + N)) = 0 := by
  rw [lvl_c, F.chord, cross_smul_right, cross_self, mul_zero, neg_zero]
theorem abs_lvl_c {i : ℤ} (h1 : a ≤ i) (h2 : i ≤ a + N) : |lvl (mid H a β d) (β - π) (H.c i)| ≤ η := by
  rw [lvl_c, abs_neg]
  exact F.lev i h1 h2
theorem cos_ge {i : ℤ} (h1 : a ≤ i) (h2 : i < a + N) : 1 - 8 * η ^ 2 ≤ Real.cos (H.α i - β) := by
  have h3 := Real.one_sub_sq_div_two_le_cos (x := H.α i - β)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (F.ang i h1 h2) 2
  rw [sq_abs] at h4
  linarith
theorem sq_small : 8 * η ^ 2 ≤ 1 / 100 := by nlinarith [F.η0, F.η1]
omit F in
theorem pos_step {i : ℤ} : pos (mid H a β d) (β - π) (H.c (i + 1)) = pos (mid H a β d) (β - π) (H.c i) - Real.cos (H.α i - β) := by
  have h := pos_sub_pos (mid H a β d) β (H.c (i + 1)) (H.c i)
  rw [H.c_step, inner_e_e] at h
  linarith
theorem d_bounds : N * (1 - 8 * η ^ 2) ≤ d ∧ d ≤ N := by
  have h1 := H.angles.le_inner_chord (e β) (1 - 8 * η ^ 2) a N fun i i1 i2 => by
    rw [inner_e_e]
    exact F.cos_ge i1 i2
  have h2 := H.angles.le_inner_chord (-e β) (-1) a N fun i i1 i2 => by
    rw [inner_neg_right, inner_e_e]
    linarith [Real.cos_le_one (H.α i - β)]
  change _ ≤ inner ℝ (H.c (a + N) - H.c a) _ at h1 h2
  rw [F.chord, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h1
  rw [F.chord, inner_neg_right, inner_smul_left, real_inner_self_eq_norm_sq, norm_e] at h2
  simp only [one_pow, mul_one, conj_trivial] at h1 h2
  constructor <;> linarith
theorem lvl_le {z : R2d} (hz : z ∈ hull A) (hp : |pos (mid H a β d) (β - π) z| ≤ d / 2) : lvl (mid H a β d) (β - π) z ≤ η := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨j, hj, j1, j2⟩ := exists_step (f := fun j : ℕ => pos (mid H a β d) (β - π) (H.c (a + j))) (x := pos (mid H a β d) (β - π) z) F.N1
    (by simpa [pos_a] using p2) (by simpa [F.pos_b] using p1)
  have hj1 : a ≤ a + (j : ℤ) := by omega
  have hj2 : a + (j : ℤ) < a + N := by omega
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at j1 j2
  obtain ⟨t, t0, t1, ht, htp⟩ := exists_at_pos (convex_segment (H.c (a + j + 1)) (H.c (a + j))) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) j1 j2
  set x := (1 - t) • H.c (a + j + 1) + t • H.c (a + j) with hx
  have h1 := H.side_normal (a + j) (x := x) (by rw [segment_symm]; exact ht) hz
  rw [inner_out (mid H a β d) β _ htp.symm] at h1
  have h2 := F.cos_ge hj1 hj2
  have h3 : lvl (mid H a β d) (β - π) x ≤ η := by
    rw [hx, lvl_comb]
    have h4 := (abs_le.1 (F.abs_lvl_c hj1 hj2.le)).2
    have h5 := (abs_le.1 (F.abs_lvl_c (i := a + j + 1) (by omega) (by omega))).2
    nlinarith
  have h6 := F.sq_small
  by_contra hc
  have h7 : 0 < lvl (mid H a β d) (β - π) z - lvl (mid H a β d) (β - π) x := by linarith
  have := mul_pos h7 (by linarith : 0 < Real.cos (H.α (a + j) - β))
  linarith
theorem angle_a : |H.φ a - (β - π / 2)| ≤ 1 / 50 := by
  have h1 := abs_le.1 ((H.polar.near a).trans F.near)
  have h2 := abs_le.1 (F.ang a le_rfl (by have := F.N1; omega))
  have := F.η1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem angle_b : |H.φ (a + N) - (β - π / 2)| ≤ 1 / 50 := by
  have hN := F.N1
  have h1 := abs_le.1 ((H.polar.near_next (a + N - 1)).trans F.near)
  have h2 := abs_le.1 (F.ang (a + N - 1) (by omega) (by omega))
  rw [sub_add_cancel] at h1
  have := F.η1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
omit F in
theorem centre_coord (i : ℤ) : pos (mid H a β d) (β - π) H.o = pos (mid H a β d) (β - π) (H.c i) + ‖H.c i - H.o‖ * Real.sin (H.φ i - (β - π / 2)) ∧
    lvl (mid H a β d) (β - π) H.o = lvl (mid H a β d) (β - π) (H.c i) - ‖H.c i - H.o‖ * Real.cos (H.φ i - (β - π / 2)) := by
  have h1 := pos_sub_pos (mid H a β d) β (H.c i) H.o
  have h2 := lvl_sub_lvl (mid H a β d) β (H.c i) H.o
  rw [H.c_polar i, inner_smul_left, inner_e_e] at h1 h2
  rw [show H.φ i - (β + π / 2) = (H.φ i - (β - π / 2)) - π by ring, Real.cos_sub_pi] at h2
  rw [show H.φ i - β = (H.φ i - (β - π / 2)) - π / 2 by ring, Real.cos_sub_pi_div_two] at h1
  simp only [conj_trivial] at h1 h2
  constructor <;> linarith
omit F in
theorem radius (H : RimData A) (i : ℤ) : 2 / 5 * H.D ≤ ‖H.c i - H.o‖ ∧ ‖H.c i - H.o‖ ≤ 3 / 5 * H.D := by
  obtain ⟨h1, h2⟩ := H.radius_bounds i
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have : 20 * √H.D ≤ H.D := by nlinarith
  constructor <;> linarith
theorem centre : |pos (mid H a β d) (β - π) H.o| ≤ H.D / 50 ∧ lvl (mid H a β d) (β - π) H.o ≤ -(H.D / 3) ∧ d ≤ H.D / 10 := by
  have hD := H.D_ge
  have hd := F.d0
  obtain ⟨a1, a2⟩ := centre_coord (H := H) (a := a) (β := β) (d := d) a
  obtain ⟨b1, -⟩ := centre_coord (H := H) (a := a) (β := β) (d := d) (a + N)
  rw [pos_a] at a1
  rw [lvl_a] at a2
  rw [F.pos_b] at b1
  obtain ⟨r1, r2⟩ := radius H a
  obtain ⟨r3, r4⟩ := radius H (a + N)
  have s1 := abs_le.1 ((Real.abs_sin_le_abs).trans F.angle_a)
  have s2 := abs_le.1 ((Real.abs_sin_le_abs).trans F.angle_b)
  have c1 := Real.one_sub_sq_div_two_le_cos (x := H.φ a - (β - π / 2))
  have c2 := pow_le_pow_left₀ (abs_nonneg _) F.angle_a 2
  rw [sq_abs] at c2
  have m1 : -(3 / 5 * H.D * (1 / 50)) ≤ ‖H.c a - H.o‖ * Real.sin (H.φ a - (β - π / 2)) := by nlinarith [s1.1]
  have m2 : ‖H.c (a + N) - H.o‖ * Real.sin (H.φ (a + N) - (β - π / 2)) ≤ 3 / 5 * H.D * (1 / 50) := by nlinarith [s2.2]
  have m3 : 2 / 5 * H.D * (99 / 100) ≤ ‖H.c a - H.o‖ * Real.cos (H.φ a - (β - π / 2)) := mul_le_mul r1 (by linarith) (by norm_num) (by positivity)
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem mem_hull {G : ℝ} (hG0 : 0 ≤ G) {z : R2d} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ 0)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G) : z ∈ hull A := by
  have hD := H.D_ge
  obtain ⟨o1, o2, o3⟩ := F.centre
  obtain ⟨o4, o5⟩ := abs_le.1 o1
  obtain ⟨p1, p2⟩ := abs_le.1 h3
  obtain ⟨s, s0, s1, hw, hwp⟩ := exists_at_pos (z₀ := mid H a β d) (φ := β - π) (x := pos (mid H a β d) (β - π) z) (convex_convexHull ℝ (A : Set R2d))
    (H.c_mem_hull (a + N)) (H.c_mem_hull a) (by rw [F.pos_b]; linarith) (by rw [pos_a]; linarith)
  have ht : 3 * G / H.D * H.D = 3 * G := div_mul_cancel₀ _ (by linarith)
  have ht0 : 0 ≤ 3 * G / H.D := div_nonneg (by linarith) (by linarith)
  have ht1 : 3 * G / H.D ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set t := 3 * G / H.D
  refine mem_of_under (convex_convexHull ℝ (A : Set R2d)) H.o_mem_hull (H.c_mem_hull (a + N)) (H.c_mem_hull a) hw ht0 ht1 hwp ?_ ?_ ?_ ?_ ?_
  · rw [lvl_comb, F.lvl_b, lvl_a]
    linarith
  · rw [F.pos_b]
    have : t * (d / 2 + pos (mid H a β d) (β - π) H.o) ≤ t * (H.D / 3) := mul_le_mul_of_nonneg_left (by linarith) ht0
    linarith
  · rw [F.lvl_b]
    have : t * lvl (mid H a β d) (β - π) H.o ≤ t * -(H.D / 3) := mul_le_mul_of_nonneg_left o2 ht0
    linarith
  · rw [pos_a]
    have : t * (d / 2 - pos (mid H a β d) (β - π) H.o) ≤ t * (H.D / 3) := mul_le_mul_of_nonneg_left (by linarith) ht0
    linarith
  · rw [lvl_a]
    have : t * lvl (mid H a β d) (β - π) H.o ≤ t * -(H.D / 3) := mul_le_mul_of_nonneg_left o2 ht0
    linarith
omit F in
theorem turned {ξ x y G : ℝ} (hξ : |ξ| ≤ 1 / 50) (hG : 0 ≤ G) (hx : G + 30 ≤ x) (hy : |y| ≤ G + 1) : 10 ≤ Real.cos ξ * x + Real.sin ξ * y := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := ξ)
  have c2 := pow_le_pow_left₀ (abs_nonneg _) hξ 2
  rw [sq_abs] at c2
  have c3 : 99 / 100 * (G + 30) ≤ Real.cos ξ * x := mul_le_mul (by linarith) hx (by linarith) (by linarith)
  have c4 : |Real.sin ξ * y| ≤ 1 / 50 * (G + 1) := by
    rw [abs_mul]
    exact mul_le_mul ((Real.abs_sin_le_abs).trans hξ) hy (abs_nonneg _) (by norm_num)
  linarith [(abs_le.1 c4).1]
theorem cross_ends {G : ℝ} (hG0 : 0 ≤ G) {z : R2d} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : 10 ≤ cross (e (H.φ a)) (z - H.o) ∧ 10 ≤ -cross (e (H.φ (a + N))) (z - H.o) := by
  obtain ⟨p1, p2⟩ := abs_le.1 h3
  have hη := F.η1
  have e1 := pos_sub_pos (mid H a β d) β z (H.c a)
  have e2 := lvl_sub_lvl (mid H a β d) β z (H.c a)
  have e3 := pos_sub_pos (mid H a β d) β z (H.c (a + N))
  have e4 := lvl_sub_lvl (mid H a β d) β z (H.c (a + N))
  rw [pos_a] at e1
  rw [lvl_a] at e2
  rw [F.pos_b] at e3
  rw [F.lvl_b] at e4
  have k1 := Exchange.RimBlock.cross_corner H.polar a β z
  have k2 := Exchange.RimBlock.cross_corner H.polar (a + N) β z
  change _ = _ * inner ℝ (z - H.c a) _ + _ * inner ℝ (z - H.c a) _ at k1
  change _ = _ * inner ℝ (z - H.c (a + N)) _ + _ * inner ℝ (z - H.c (a + N)) _ at k2
  constructor
  · rw [k1]
    exact turned F.angle_a hG0 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  · rw [k2]
    have := turned (x := -inner ℝ (z - H.c (a + N)) (e β)) (y := -inner ℝ (z - H.c (a + N)) (e (β + π / 2))) F.angle_b hG0 (by linarith)
      (by rw [abs_le]; constructor <;> linarith)
    linarith
theorem sector {G : ℝ} (hG0 : 0 ≤ G) {z : R2d} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : z ∈ Rim.sector H.o (H.φ a) (H.φ (a + N)) := by
  obtain ⟨k1, k2⟩ := F.cross_ends hG0 h1 h2 h3
  have a1 := abs_le.1 F.angle_a
  have a2 := abs_le.1 F.angle_b
  have hpi := Real.pi_gt_three
  have hN := F.N1
  refine mem_sector (H.φ_mono (by omega)) (by linarith [a1.1, a2.2]) (by linarith) ?_
  rw [cross_swap]
  linarith
theorem ends {G : ℝ} (hG0 : 0 ≤ G) {z : R2d} (h1 : -G ≤ lvl (mid H a β d) (β - π) z) (h2 : lvl (mid H a β d) (β - π) z ≤ η)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30) : z ∈ H.ends a N := by
  obtain ⟨k1, k2⟩ := F.cross_ends hG0 h1 h2 h3
  exact ⟨le_infDist_ray (H.c_polar a) (k1.trans (le_abs_self _)), le_infDist_ray (H.c_polar (a + N)) (k2.trans (neg_le_abs _))⟩
theorem depth_le {z : R2d} (hz : z ∈ hull A) (hp : |pos (mid H a β d) (β - π) z| ≤ d / 2) : depth A z ≤ η - lvl (mid H a β d) (β - π) z := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h0 := F.lvl_le hz hp
  set w := Price.pt (mid H a β d) (β - π) (pos (mid H a β d) (β - π) z) (η + δ) with hw
  have w1 : pos (mid H a β d) (β - π) w = pos (mid H a β d) (β - π) z := Price.pos_pt _ _ _ _
  have w2 : lvl (mid H a β d) (β - π) w = η + δ := Price.lvl_pt _ _ _ _
  have h1 : w ∉ hull A := fun h => by
    have := F.lvl_le h (by rw [w1]; exact hp)
    linarith
  refine (Rim.depth_le hz h1).trans ((Price.dist_le_pos_lvl (mid H a β d) (β - π) z w).trans ?_)
  rw [w1, w2, sub_self, abs_zero, zero_add, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith
theorem le_depth {G : ℝ} (hG0 : 0 ≤ G) {z : R2d} (h1 : -G ≤ lvl (mid H a β d) (β - π) z)
    (h3 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - 3 * G) : -lvl (mid H a β d) (β - π) z ≤ depth A z := by
  refine Rim.le_depth H.frontier_nonempty fun y hy => ?_
  rw [Metric.mem_ball] at hy
  have k1 := abs_le.1 ((Price.abs_pos_sub_le (mid H a β d) (β - π) y z).trans hy.le)
  have k2 := abs_le.1 ((Price.abs_lvl_sub_le (mid H a β d) (β - π) y z).trans hy.le)
  have k3 := abs_le.1 h3
  exact F.mem_hull (G := 2 * G) (by linarith) (by linarith [k2.1]) (by linarith [k2.2])
    (by rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k3.1, k3.2])
omit F in
theorem c_inj (H : RimData A) {N : ℕ} (hN : (N : ℝ) ≤ H.D / 4) (a : ℤ) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N) (h : H.c (a + j) = H.c (a + j')) : j = j' := by
  have hk : N < H.k := by
    have h1 := H.polar.le_card H.hoop H.big
    change π * H.D - 9 * π * √H.D ≤ H.k at h1
    obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
    have h2 : 20 * √H.D ≤ H.D := by nlinarith
    have hpi := Real.pi_gt_three
    have h3 : 3 * (11 / 20 * H.D) ≤ π * (11 / 20 * H.D) := mul_le_mul_of_nonneg_right hpi.le (by linarith [H.D_ge])
    have h4 : π * (20 * √H.D) ≤ π * H.D := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    have h5 : (N : ℝ) < H.k := by linarith [H.D_ge]
    exact_mod_cast h5
  have h1 := H.hoop.inj h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : m = 0 := by
    by_contra hm0
    have h3 : (H.k : ℤ) ≤ |(H.k : ℤ) * m| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hm0)
    rw [← hm] at h3
    have h4 : |a + (j' : ℤ) - (a + j)| ≤ N := by
      rw [abs_le]
      omega
    omega
  rw [h2, mul_zero] at hm
  omega
open Classical in
theorem count {ℓ : ℝ} (hℓ : ℓ < d) {n : ℕ} (hn : (n : ℝ) ≤ ℓ - 1) :
    n ≤ (A.filter fun p => |pos (mid H a β d) (β - π) p| ≤ ℓ / 2 ∧ p ∈ frontier (hull A) ∧ -η ≤ lvl (mid H a β d) (β - π) p).card := by
  have hs : ∀ j < N, 0 ≤ Real.cos (H.α (a + (j : ℕ)) - β) := fun j hj => by
    linarith [F.cos_ge (i := a + j) (by omega) (by omega), F.sq_small]
  have hstep : ∀ j : ℕ, pos (mid H a β d) (β - π) (H.c (a + (j + 1 : ℕ))) = pos (mid H a β d) (β - π) (H.c (a + j)) - Real.cos (H.α (a + j) - β) := fun j => by
    rw [← pos_step]
    push_cast
    rw [add_assoc]
  obtain ⟨j₀, j₁, h1, h2, h3, h4⟩ := exists_window (f := fun j : ℕ => pos (mid H a β d) (β - π) (H.c (a + j))) (N := N) (l := ℓ / 2) (by linarith)
    (fun j hj => by simp only [hstep]; linarith [Real.cos_le_one (H.α (a + j) - β)])
    (fun j hj => by simp only [hstep]; linarith [hs j hj])
    (by simp only [Nat.cast_zero, add_zero, pos_a]; linarith) (by simp only [F.pos_b]; linarith)
  have h5 : n ≤ j₁ - j₀ := by
    have : (n : ℝ) ≤ ((j₁ - j₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1]
      linarith
    exact_mod_cast this
  refine h5.trans ?_
  rw [← Nat.card_Ico, ← Finset.card_image_of_injOn (s := Finset.Ico j₀ j₁) (f := fun j : ℕ => H.c (a + j))]
  · refine Finset.card_le_card fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_filter.2 ⟨H.c_mem _, h3 j hj.1 hj.2, H.c_frontier _, (abs_le.1 (F.abs_lvl_c (by omega) (by omega))).1⟩
  · intro j hj j' hj' h
    rw [Finset.mem_coe, Finset.mem_Ico] at hj hj'
    exact c_inj H F.ND a (by omega) (by omega) h
end Flat
end
end Fr
end Rim
end E99Hoop
end

section -- E99Hoop.Rim.StripGeom
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace St
noncomputable section
variable {A : Finset R2d} (H : RimData A)
def W (i : ℤ) (s : ℝ) : R2d := H.c i - s • e (H.φ i)
theorem D_pos : 0 < H.D := by linarith [H.D_ge]
theorem sqrt_D_le : √H.D ≤ H.D / 20 := by
  obtain ⟨h1, h2⟩ := sqrt_facts H.D_ge
  nlinarith
theorem radius_lo (i : ℤ) : 445 / 1000 * H.D ≤ ‖H.c i - H.o‖ := by
  linarith [(H.radius_bounds i).1, sqrt_D_le H]
theorem radius_hi (i : ℤ) : ‖H.c i - H.o‖ ≤ 555 / 1000 * H.D := by
  linarith [(H.radius_bounds i).2, sqrt_D_le H]
theorem ball_o : Metric.closedBall H.o (445 / 1000 * H.D) ⊆ hull A := by
  refine (Metric.closedBall_subset_closedBall ?_).trans H.round.inside
  have h := sqrt_D_le H
  change _ ≤ H.D / 2 - 11 / 10 * √H.D
  linarith
theorem dist_o_le {z : R2d} (hz : z ∈ hull A) : dist z H.o ≤ 555 / 1000 * H.D := by
  have h := H.round.outer z hz
  change _ ≤ H.D / 2 + 11 / 10 * √H.D at h
  linarith [sqrt_D_le H]
theorem angle_bounds {i j : ℤ} (hij : i ≤ j) : 11 / 10 * ((j : ℝ) - i) / H.D ≤ H.φ j - H.φ i ∧ H.φ j - H.φ i ≤ 29 / 10 * ((j : ℝ) - i) / H.D := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have hD := D_pos H
  have h1 := abs_le.1 (H.φ_sub_le i n)
  have h2 : 9 / √H.D ≤ 9 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sqrt_facts H.D_ge).1
  have h3 : 2 * (n : ℝ) / H.D * (9 / √H.D) ≤ 2 * n / H.D * (9 / 20) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e1 : 11 / 10 * (((i + n : ℤ) : ℝ) - i) / H.D = 2 * n / H.D - 2 * n / H.D * (9 / 20) := by
    push_cast
    ring
  have e2 : 29 / 10 * (((i + n : ℤ) : ℝ) - i) / H.D = 2 * n / H.D + 2 * n / H.D * (9 / 20) := by
    push_cast
    ring
  rw [e1, e2]
  constructor <;> linarith [h1.1, h1.2]
theorem abs_angle_le (i j : ℤ) : |H.φ i - H.φ j| ≤ 29 / 10 * |(i : ℝ) - j| / H.D := by
  have hD := D_pos H
  rcases le_total i j with h | h
  · obtain ⟨h1, h2⟩ := angle_bounds H h
    have h3 : (i : ℝ) ≤ j := by exact_mod_cast h
    have h4 := H.φ_mono.monotone h
    rwa [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
  · obtain ⟨h1, h2⟩ := angle_bounds H h
    have h3 : (j : ℝ) ≤ i := by exact_mod_cast h
    have h4 := H.φ_mono.monotone h
    rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
theorem norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  rw [← dist_eq_norm, dist_e_e]
  have h := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_two] at h
  linarith
theorem norm_c_sub_le (i j : ℤ) : ‖H.c i - H.c j‖ ≤ |(i : ℝ) - j| := by
  have key : ∀ (i : ℤ) (n : ℕ), ‖H.c (i + n) - H.c i‖ ≤ n := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (i + (n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring,
        show H.c (i + n + 1) - H.c i = (H.c (i + n + 1) - H.c (i + n)) + (H.c (i + n) - H.c i) by abel, H.c_step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_e]
      push_cast
      linarith
  rcases le_total i j with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    rw [norm_sub_rev, abs_sub_comm]
    refine (key i n).trans ?_
    push_cast
    rw [add_sub_cancel_left]
    exact le_abs_self _
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = j + n := ⟨(i - j).toNat, by omega⟩
    refine (key j n).trans ?_
    push_cast
    rw [add_sub_cancel_left]
    exact le_abs_self _
theorem dist_c_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) : dist (W H i s) (H.c i) = s := by
  rw [dist_eq_norm, W, sub_sub_cancel_left, norm_neg, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hs]
theorem W_sub_o (i : ℤ) (s : ℝ) : W H i s - H.o = (‖H.c i - H.o‖ - s) • e (H.φ i) := by
  rw [sub_smul, ← H.c_polar, W]
  abel
theorem cone {z : R2d} (hz : z ∈ hull A) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {q : R2d} (hq : dist q ((1 - t) • z + t • H.o) ≤ t * (445 / 1000 * H.D)) :
    q ∈ hull A := by
  rcases h0.eq_or_lt with h | h
  · subst h
    rw [zero_mul] at hq
    have := dist_le_zero.1 hq
    rw [this]
    simpa using hz
  · have h2 : H.o + t⁻¹ • (q - ((1 - t) • z + t • H.o)) ∈ hull A := by
      refine ball_o H ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg h0, ← dist_eq_norm, inv_mul_le_iff₀ h]
      exact hq
    have h3 := comb_mem (convex_convexHull ℝ (A : Set R2d)) hz h2 h0 h1
    convert h3 using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    abel
theorem ball_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ‖H.c i - H.o‖) : Metric.closedBall (W H i s) (4 / 5 * s) ⊆ hull A := by
  intro q hq
  have hD := D_pos H
  have h1 := radius_lo H i
  have h2 := radius_hi H i
  set R := ‖H.c i - H.o‖ with hR
  have hR0 : 0 < R := by linarith
  refine cone H (H.c_mem_hull i) (t := s / R) (by positivity) ((div_le_one hR0).2 hs') ?_
  have h3 : (1 - s / R) • H.c i + (s / R) • H.o = W H i s := by
    have h4 : (s / R) • (H.c i - H.o) = s • e (H.φ i) := by
      conv_lhs => rw [H.c_polar i]
      rw [← hR, smul_smul, div_mul_cancel₀ _ hR0.ne']
    rw [W, ← h4]
    module
  rw [h3]
  refine (Metric.mem_closedBall.1 hq).trans ?_
  rw [div_mul_eq_mul_div s R, le_div_iff₀ hR0]
  nlinarith
theorem depth_W (i : ℤ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ ‖H.c i - H.o‖) : 4 / 5 * s ≤ depth A (W H i s) ∧ depth A (W H i s) ≤ s := by
  refine ⟨le_depth H.frontier_nonempty (Metric.ball_subset_closedBall.trans (ball_W H i hs hs')), ?_⟩
  exact (Metric.infDist_le_dist_of_mem (H.c_frontier i)).trans (dist_c_W H i hs).le
theorem dist_W_W (i j : ℤ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H.D / 40) : dist (W H i s) (W H j t) ≤ 2 * |(i : ℝ) - j| + |s - t| := by
  have hD := D_pos H
  have h1 : W H i s - W H j t = (H.c i - H.c j) - (s - t) • e (H.φ i) - t • (e (H.φ i) - e (H.φ j)) := by
    rw [W, W]
    module
  rw [dist_eq_norm, h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg ht]
  have h2 := norm_c_sub_le H i j
  have h3 := (norm_e_sub_le (H.φ i) (H.φ j)).trans (abs_angle_le H i j)
  have h4 : t * ‖e (H.φ i) - e (H.φ j)‖ ≤ H.D / 40 * (29 / 10 * |(i : ℝ) - j| / H.D) := mul_le_mul ht' h3 (norm_nonneg _) (by positivity)
  have h5 : H.D / 40 * (29 / 10 * |(i : ℝ) - j| / H.D) = 29 / 400 * |(i : ℝ) - j| := by
    field_simp
    ring
  linarith [abs_nonneg ((i : ℝ) - j)]
theorem exists_index {a : ℤ} {N : ℕ} {ψ : ℝ} (h1 : H.φ a < ψ) (h2 : ψ ≤ H.φ (a + N)) : ∃ i, a ≤ i ∧ i < a + N ∧ H.φ i < ψ ∧ ψ ≤ H.φ (i + 1) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h2
    exact absurd h1 (not_lt.2 h2)
  | succ n ih =>
    by_cases h : ψ ≤ H.φ (a + n)
    · obtain ⟨i, h3, h4, h5⟩ := ih h
      exact ⟨i, h3, by push_cast; omega, h5⟩
    · refine ⟨a + n, by omega, by push_cast; omega, not_le.1 h, ?_⟩
      rwa [show (a + n + 1 : ℤ) = a + (n + 1 : ℕ) by push_cast; ring]
theorem exists_W {a : ℤ} {N : ℕ} {z : R2d} (hz : z ∈ hull A) (hs : z ∈ sector H.o (H.φ a) (H.φ (a + N))) :
    ∃ i, a ≤ i ∧ i < a + N ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ ‖H.c i - H.o‖ ∧ dist z (W H i u) ≤ 5 := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := hs
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_index H h1 h2
  have hD := D_pos H
  refine ⟨i, hi1, hi2, ?_⟩
  set R := ‖H.c i - H.o‖ with hR
  have hR1 := radius_lo H i
  have hρ' : ρ ≤ 555 / 1000 * H.D := by
    have := dist_o_le H hz
    rwa [h3, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hρ.le] at this
  have h4 : W H i (R - ρ) = H.o + ρ • e (H.φ i) := by
    rw [← sub_eq_iff_eq_add', W_sub_o, ← hR, sub_sub_cancel]
  have h5 : dist z (W H i (R - ρ)) ≤ 2 := by
    rw [h4, h3, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
    have h6 := norm_e_sub_le ψ (H.φ i)
    rw [abs_of_pos (by linarith)] at h6
    have h7 := (angle_bounds H (show i ≤ i + 1 by omega)).2
    push_cast at h7
    rw [add_sub_cancel_left, mul_one] at h7
    calc ρ * ‖e ψ - e (H.φ i)‖ ≤ 555 / 1000 * H.D * (29 / 10 / H.D) := mul_le_mul hρ' (by linarith) (norm_nonneg _) (by positivity)
      _ = 555 / 1000 * (29 / 10) := by field_simp
      _ ≤ 2 := by norm_num
  rcases le_total 0 (R - ρ) with h6 | h6
  · exact ⟨R - ρ, h6, by linarith, by linarith⟩
  · have h7 : ρ - R ≤ 5 / 2 := by
      by_contra hc
      rw [not_le] at hc
      have t0 : 0 ≤ (ρ - R) / ρ := by
        have : 0 ≤ ρ - R := by linarith
        positivity
      have t1 : (ρ - R) / ρ ≤ 1 := by
        rw [div_le_one hρ]
        linarith
      have hR0 : 0 < R := by linarith
      have h8 : (1 - (ρ - R) / ρ) • (H.o + ρ • e (H.φ i)) + ((ρ - R) / ρ) • H.o = H.c i := by
        have h9 : H.c i = H.o + R • e (H.φ i) := by
          rw [← H.c_polar]
          abel
        have h10 : 1 - (ρ - R) / ρ = R / ρ := by field_simp; ring
        have h11 : (ρ - R) / ρ = 1 - R / ρ := by field_simp
        rw [h9, h10, h11, smul_add, smul_smul, div_mul_cancel₀ _ hρ.ne']
        module
      have h9 : dist (H.c i) ((1 - (ρ - R) / ρ) • z + ((ρ - R) / ρ) • H.o) ≤ 2 := by
        conv_lhs => rw [← h8]
        rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg (by linarith)]
        rw [h4, dist_comm] at h5
        nlinarith [dist_nonneg (x := H.o + ρ • e (H.φ i)) (y := z)]
      have h10 : 2 < (ρ - R) / ρ * (445 / 1000 * H.D) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hρ]
        nlinarith
      refine (H.c_frontier i).2 (mem_interior.2 ⟨Metric.ball ((1 - (ρ - R) / ρ) • z + ((ρ - R) / ρ) • H.o) ((ρ - R) / ρ * (445 / 1000 * H.D)),
        fun q hq => cone H hz t0 t1 (Metric.mem_ball.1 hq).le, Metric.isOpen_ball, Metric.mem_ball.2 (by linarith)⟩)
    refine ⟨0, le_rfl, norm_nonneg _, ?_⟩
    have h8 : dist (W H i (R - ρ)) (W H i 0) ≤ 5 / 2 := by
      have := dist_W_W H i i (R - ρ) le_rfl (by positivity)
      rw [sub_self, abs_zero, mul_zero, zero_add, sub_zero, abs_of_nonpos h6] at this
      linarith
    linarith [dist_triangle z (W H i (R - ρ)) (W H i 0)]
theorem abs_cross_e_le (x : ℝ) (v : R2d) : |cross (e x) v| ≤ ‖v‖ := by
  rw [← inner_J_left, J_e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, one_mul]
theorem sin_lo {i j : ℤ} (hij : i ≤ j) (hN : (j : ℝ) - i ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) (l : ℤ) :
    ((j : ℝ) - i) / 4 ≤ (‖H.c l - H.o‖ - s) * Real.sin (H.φ j - H.φ i) := by
  have hD := D_pos H
  obtain ⟨h1, h2⟩ := angle_bounds H hij
  have h0 : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  set x := H.φ j - H.φ i
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  have hx1 : x ≤ 1 := by
    refine h2.trans ?_
    rw [div_le_one hD]
    linarith
  have h3 : 3 / 4 * x ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have := Real.sin_gt_sub_cube h
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hx1)]
  have h4 := radius_lo H l
  have h5 : 42 / 100 * H.D ≤ ‖H.c l - H.o‖ - s := by linarith
  calc ((j : ℝ) - i) / 4 ≤ 42 / 100 * H.D * (3 / 4 * (11 / 10 * ((j : ℝ) - i) / H.D)) := by
        have : 42 / 100 * H.D * (3 / 4 * (11 / 10 * ((j : ℝ) - i) / H.D)) = 3465 / 10000 * ((j : ℝ) - i) := by
          field_simp
          ring
        rw [this]
        linarith
    _ ≤ _ := mul_le_mul h5 (by linarith) (by positivity) (by linarith)
theorem cross_lo {a i : ℤ} (h : a ≤ i) (hN : (i : ℝ) - a ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) {z : R2d} {r : ℝ} (hz : dist z (W H i s) ≤ r) :
    ((i : ℝ) - a) / 4 - r ≤ cross (e (H.φ a)) (z - H.o) := by
  have h1 : z - H.o = (W H i s - H.o) + (z - W H i s) := by abel
  rw [h1, cross_add_right, W_sub_o, cross_smul_right, cross_e_e]
  have h2 := sin_lo H h hN hs' i
  have h3 := abs_le.1 ((abs_cross_e_le (H.φ a) (z - W H i s)).trans ((dist_eq_norm _ _).symm.le.trans hz))
  linarith [h3.1]
theorem cross_hi {i b : ℤ} (h : i ≤ b) (hN : (b : ℝ) - i ≤ H.D / 100) {s : ℝ} (hs' : s ≤ H.D / 40) {z : R2d} {r : ℝ} (hz : dist z (W H i s) ≤ r) :
    ((b : ℝ) - i) / 4 - r ≤ cross (z - H.o) (e (H.φ b)) := by
  have h1 : z - H.o = (W H i s - H.o) + (z - W H i s) := by abel
  rw [h1, cross_add_left, W_sub_o, cross_smul_left, cross_e_e]
  have h2 := sin_lo H h hN hs' i
  have h3 := abs_le.1 ((abs_cross_e_le (H.φ b) (z - W H i s)).trans ((dist_eq_norm _ _).symm.le.trans hz))
  rw [cross_swap (e (H.φ b))]
  linarith [h3.2]
theorem mem_sector_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r : ℝ} (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r < (i : ℝ) - a)
    (h2 : 4 * r < (a : ℝ) + N - i) {z : R2d} (hz : dist z (W H i s) ≤ r) : z ∈ sector H.o (H.φ a) (H.φ (a + N)) := by
  have h3 : a < i := by
    have : (a : ℝ) < i := by linarith
    exact_mod_cast this
  have h4 : i < a + N := by
    have : (i : ℝ) < ((a + N : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hD := D_pos H
  have h5 := cross_lo H h3.le (by linarith) hs' hz
  have h6 := cross_hi H h4.le (by push_cast; linarith) hs' hz
  push_cast at h6
  refine mem_sector (H.φ_mono (by omega)) ?_ (by linarith) (by linarith)
  have h7 := (angle_bounds H (show a ≤ a + N by omega)).2
  push_cast at h7
  rw [add_sub_cancel_left] at h7
  have h8 : 29 / 10 * (N : ℝ) / H.D ≤ 1 := by
    rw [div_le_one hD]
    linarith
  linarith [Real.pi_gt_three]
theorem mem_ends_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r : ℝ} (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r + 40 ≤ (i : ℝ) - a)
    (h2 : 4 * r + 40 ≤ (a : ℝ) + N - i) {z : R2d} (hz : dist z (W H i s) ≤ r) : z ∈ H.ends a N := by
  have h3 : a < i := by
    have : (a : ℝ) < i := by linarith
    exact_mod_cast this
  have h4 : i < a + N := by
    have : (i : ℝ) < ((a + N : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h5 := cross_lo H h3.le (by linarith) hs' hz
  have h6 := cross_hi H h4.le (by push_cast; linarith) hs' hz
  push_cast at h6
  refine ⟨le_infDist_ray (H.c_polar a) (le_trans ?_ (le_abs_self _)), le_infDist_ray (H.c_polar (a + N)) ?_⟩
  · linarith
  · rw [cross_swap, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)
theorem card_frame_le {F : Finset R2d} (hF : Sep (F : Set R2d)) (z₀ : R2d) (γ : ℝ) {a b P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ p ∈ F, a ≤ pos z₀ γ p ∧ pos z₀ γ p ≤ a + P ∧ b ≤ lvl z₀ γ p ∧ lvl z₀ γ p ≤ b + Q) : (F.card : ℝ) ≤ 4 * (P + 1) * (Q + 1) := by
  classical
  let f : R2d → R2d := fun z => !₂[pos z₀ γ z, lvl z₀ γ z]
  have hd : ∀ p q, dist (f p) (f q) = dist p q := by
    intro p q
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, Price.dist_sq_pos_lvl z₀ γ p q]
    simp [f]
  have hi : Function.Injective f := fun p q hpq => by
    rw [← dist_eq_zero, ← hd, hpq, dist_self]
  rw [← Finset.card_image_of_injective F hi]
  refine Rep.card_le (a := a) (b := b) ?_ hP hQ fun p hp => ?_
  · rw [Finset.coe_image]
    exact hF.image hd
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact h q hq
theorem card_end_le {F : Finset R2d} (hF : Sep (F : Set R2d)) (j : ℤ) {m U : ℝ} (hm : 0 ≤ m) (hU : 0 ≤ U) (hU' : U ≤ H.D / 40)
    (h : ∀ p ∈ F, ∃ i : ℤ, |(i : ℝ) - j| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist p (W H i u) ≤ 5) :
    (F.card : ℝ) ≤ 4 * (4 * m + 11) * (U + 4 * m + 11) := by
  have hD := D_pos H
  have key : ∀ p ∈ F, -(U + 2 * m + 5) ≤ pos (H.c j) (H.φ j) p ∧ pos (H.c j) (H.φ j) p ≤ -(U + 2 * m + 5) + (U + 4 * m + 10) ∧
      -(2 * m + 5) ≤ lvl (H.c j) (H.φ j) p ∧ lvl (H.c j) (H.φ j) p ≤ -(2 * m + 5) + (4 * m + 10) := by
    intro p hp
    obtain ⟨i, hi, u, hu0, hu1, hd⟩ := h p hp
    have h1 : dist p (W H j u) ≤ 2 * m + 5 := by
      have h2 := dist_W_W H i j u hu0 (hu1.trans hU')
      rw [sub_self, abs_zero, add_zero] at h2
      linarith [dist_triangle p (W H i u) (W H j u)]
    have h2 := abs_le.1 ((Price.abs_pos_sub_le (H.c j) (H.φ j) p (W H j u)).trans h1)
    have h3 := abs_le.1 ((Price.abs_lvl_sub_le (H.c j) (H.φ j) p (W H j u)).trans h1)
    have h4 : pos (H.c j) (H.φ j) (W H j u) = -u := by
      rw [pos, W, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
    have h5 : lvl (H.c j) (H.φ j) (W H j u) = 0 := by
      rw [lvl, W, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two,
        mul_zero, neg_zero]
    rw [h4] at h2
    rw [h5] at h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h1 := card_frame_le hF (H.c j) (H.φ j) (by positivity) (by positivity) key
  exact h1.trans (le_of_eq (by ring))
end
end St
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.Assembly
open scoped EuclideanGeometry
open Real MeasureTheory Filter
namespace E99Hoop
namespace ShortRun
open Rim Price
noncomputable section
namespace As
variable {A : Finset R2d}
theorem tiltDist_sub_left (x θ θ' : ℝ) : tiltDist (x - θ) (x - θ') = tiltDist θ θ' := by
  rw [tiltDist_comm θ θ', tiltDist, tiltDist]
  congr 2
  ring
theorem cost_nonneg (H : RimData A) (ι : ℝ) (a : ℤ) (N : ℕ) : 0 ≤ H.cost ι a N := by
  classical
  unfold RimData.cost exIn
  exact Finset.sum_nonneg fun T hT => (H.adm T (Finset.mem_filter.1 hT).1).exF_nonneg
theorem share_nonneg (V : Finset ℤ) (a : ℤ) (N : ℕ) : 0 ≤ share V a N := Nat.cast_nonneg _
theorem share_le (V : Finset ℤ) (a : ℤ) (N : ℕ) : share V a N ≤ V.card := Nat.cast_le.2 (Finset.card_filter_le _ _)
theorem share_full {V : Finset ℤ} {a : ℤ} {N : ℕ} (h : ∀ j, a ≤ j → j < a + N → j ∈ V) : (N : ℝ) ≤ share V a N := by
  have h1 : Finset.Ico a (a + N) ⊆ V.filter fun j => a ≤ j ∧ j < a + N := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_filter.2 ⟨h j hj.1 hj.2, hj⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at h2
  exact Nat.cast_le.2 h2
theorem fitsStrip_mono {H : RimData A} {ι σ σ' : ℝ} {a : ℤ} {N : ℕ} {θ : ℝ} {p : R2d} (h : H.FitsStrip ι σ a N θ p) (hσ : σ ≤ σ') :
    H.FitsStrip ι σ' a N θ p :=
  Fits.mono h subset_rfl hσ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (sq_nonneg _)) (sq_nonneg _))
theorem clean_mono {H : RimData A} {ι ϑ ϑ' : ℝ} {a : ℤ} {N : ℕ} (h : H.Clean ι ϑ a N) (hϑ : ϑ ≤ ϑ') : H.Clean ι ϑ' a N :=
  le_trans h (mul_le_mul_of_nonneg_right hϑ (Nat.cast_nonneg _))
theorem no_bad {H : RimData A} {ι σ ϑ η θr g m ε s Λ B K r τ₀ N₀ : ℝ} {V V₁ V₂ : Finset ℤ} {a : ℤ} {N : ℕ} (hD : 0 < √H.D) (hη : 0 < η) (hs : 0 < s) (hsη : s ≤ η)
    (hΛ : 1 / s ≤ Λ) (hB : B = 1 + 4 * η / s) (hg1 : g < 1) (hε : 0 < ε) (hg : g = m - 3 * ε) (hV₁ : V₁ ⊆ V) (hV₂ : V₂ ⊆ V) (hN₀ : 1 ≤ N₀) (hr : 4 * η / N₀ ≤ r / 2)
    (htilt : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ r / 2)
    (hexc : ∀ j, a ≤ j → j < a + N → j ∉ V₁ → ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ m - ε ≤ w τ)
    (hsharp : ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N → H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V₂)
    (hF : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : R2d), N₀ ≤ N' → (N' : ℝ) ≤ s * √H.D → H.turn a' N' ≤ K * N' / H.D → H.FitsStrip ι σ a' N' θ p → a' ≤ i →
      i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → tiltDist τ (H.α i - θ) ≤ 5 * η / N' → (w τ - ε) * N' ≤ H.cost ι a' N')
    (hH : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : R2d), √H.D ≤ Λ * N' → (N' : ℝ) ≤ Λ * √H.D → H.turn a' N' ≤ K * N' / H.D → H.Clean ι ϑ a' N' →
      H.FitsStrip ι σ a' N' θ p → a' ≤ i → i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → √H.D * tiltDist τ (H.α i - θ) ≤ B → m - ε ≤ w τ →
      (m - ε - ε) * N' ≤ H.cost ι a' N')
    (hT : ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → Λ * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' →
      (∀ (a'' : ℤ) (N'' : ℕ), a' ≤ a'' → a'' + N'' ≤ a' + N' → N'' < N' → N₀ ≤ N'' → Right H ι σ ϑ η θr a'' N'' → NotBad H ι g V a'' N'') → NotBad H ι g V a' N') :
    ∀ (N' : ℕ) (a' : ℤ), a ≤ a' → a' + N' ≤ a + N → N₀ ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N' := by
  intro N'
  induction N' using Nat.strong_induction_on with
  | _ N' ih =>
  intro a' ha1 ha2 hN hQ
  have hN1 : (1 : ℝ) ≤ N' := hN₀.trans hN
  have hN0 : (0 : ℝ) < N' := by linarith
  have hN1' : 1 ≤ N' := by exact_mod_cast hN1
  by_cases hall : ∀ j, a' ≤ j → j < a' + N' → j ∈ V
  · have h1 := share_full hall
    have h2 := cost_nonneg H ι a' N'
    unfold NotBad
    nlinarith
  push Not at hall
  obtain ⟨i, hi1, hi2, hiV⟩ := hall
  have hturn : H.turn a' N' ≤ K * N' / H.D := (hsharp a' N' hN1' ha1 ha2).resolve_right fun h => hiV (hV₂ (h i hi1 hi2))
  obtain ⟨θ, p, hfit, hθ⟩ := hQ.lat
  obtain ⟨τ, hτ, hτi, hwτ⟩ := hexc i (by omega) (by omega) fun h => hiV (hV₁ h)
  have hθr : tiltDist (H.α i - θ) (H.α i - θr) ≤ 4 * η / N' := by rwa [tiltDist_sub_left]
  have h4 : 4 * η / N' ≤ r / 2 := (div_le_div_of_nonneg_left (by positivity) (by linarith) hN).trans hr
  have hnear : tiltDist (H.α i - θ) τ₀ ≤ r := by
    have h5 := tiltDist_triangle (H.α i - θ) (H.α i - θr) τ₀
    have h6 := htilt i (by omega) (by omega)
    linarith
  have hττ : tiltDist τ (H.α i - θ) ≤ tiltDist τ (H.α i - θr) + 4 * η / N' := by
    have h5 := tiltDist_triangle τ (H.α i - θr) (H.α i - θ)
    rw [tiltDist_comm (H.α i - θr)] at h5
    linarith
  have hsh := share_nonneg V a' N'
  by_cases h1 : (N' : ℝ) ≤ s * √H.D
  · have h2 : tiltDist τ (H.α i - θr) ≤ η / N' := by
      have h3 : tiltDist τ (H.α i - θr) ≤ 1 / √H.D := by rw [le_div_iff₀ hD, mul_comm]; exact hτi
      refine h3.trans ((div_le_div_iff₀ hD hN0).2 ?_)
      rw [one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right hsη hD.le)
    have h3 := hF a' N' i θ τ p hN h1 hturn hfit hi1 hi2 hnear hτ (hττ.trans (by
      have : 5 * η / (N' : ℝ) = η / N' + 4 * η / N' := by ring
      linarith))
    unfold NotBad
    have h5 : g * N' < (w τ - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  rw [not_le] at h1
  have hsD : √H.D ≤ 1 / s * N' := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_comm]
    exact h1.le
  by_cases h2 : (N' : ℝ) ≤ Λ * √H.D
  · have h3 : √H.D * (4 * η / N') ≤ 4 * η / s := by
      calc √H.D * (4 * η / N') ≤ 1 / s * N' * (4 * η / N') := mul_le_mul_of_nonneg_right hsD (by positivity)
        _ = 4 * η / s := by field_simp
    have h4 := hH a' N' i θ τ p (hsD.trans (mul_le_mul_of_nonneg_right hΛ hN0.le)) h2 hturn hQ.clean hfit hi1 hi2 hnear hτ (by
      have h5 := mul_le_mul_of_nonneg_left hττ hD.le
      rw [mul_add] at h5
      rw [hB]
      linarith) hwτ
    unfold NotBad
    have h5 : g * N' < (m - ε - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  · exact hT a' N' ha1 ha2 (not_le.1 h2).le hQ fun a'' N'' h3 h4 h5 h6 h7 => ih N'' h5 a'' (by omega) (by omega) h6 h7
end As
open As
set_option maxHeartbeats 1600000 in
theorem rimPrice_of_parts {b : ℝ} (hb : 0 < b) (hb1 : √3 * b < 1) (hFR : FirstRun) (hEF : ExcFew) (hSF : SharpFew) (hRL : Rim.RunLattice) (hSR : Rim.ShortRun)
    (hBP : Rim.BlockPrice b) (hLS : LongStep b) : RimPrice b := by
  obtain ⟨σ₀, hσ₀, hFR⟩ := hFR
  obtain ⟨c₁, hc₁, hc₁1, hRL⟩ := hRL
  obtain ⟨CS, ηS, hηS, hSR⟩ := hSR
  obtain ⟨CB, hBP⟩ := hBP
  obtain ⟨ι₀, hι₀, hLS⟩ := hLS
  intro A hA L i
  have hae : ∀ᵐ α : ℝ, GoodTilt (L.tilt i α) ∧ NoCoincidence (L.tilt i α) ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
      ∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
        (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ) →
        ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
          ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w (L.tilt i α) - ε ≤ w τ := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ) (π / 2 - L.θ i)).quasiMeasurePreserving.ae hEF
    filter_upwards [h1] with α h
    have h2 : L.tilt i α = α + (π / 2 - L.θ i) := by rw [HoopLimit.tilt]; ring
    rw [h2]
    exact h
  filter_upwards [hFR A hA L i, hae, L.a_lim] with α h1 h2 h3 hα
  obtain ⟨hgood, hnoc, h2⟩ := h2
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  by_contra hcon
  rw [not_le] at hcon
  set τ₀ := L.tilt i α with hτ₀
  set m := min (w τ₀) (√3 * b) with hm
  have hm1 : m ≤ √3 * b := min_le_right _ _
  have hm2 : m ≤ w τ₀ := min_le_left _ _
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ L.a α ≤ m - 20 * ε := ⟨(m - L.a α) / 20, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := hSF ε hε
  set C := |CS| + |CB| + 1 with hC
  have hC1 : 1 ≤ C := by have := abs_nonneg CS; have := abs_nonneg CB; linarith
  have hCS : CS ≤ C := by have := le_abs_self CS; have := abs_nonneg CB; linarith
  have hCB : CB ≤ C := by have := le_abs_self CB; have := abs_nonneg CS; linarith
  obtain ⟨ι, hι, hι1, hι2, hι3, hι4⟩ : ∃ ι : ℝ, 0 < ι ∧ ι ≤ ι₀ ∧ ι ≤ 1 / 100 ∧ ι ≤ ε / 10 ∧ ι ≤ ε / (2 * C) :=
    ⟨min (min ι₀ (1 / 100)) (min (ε / 10) (ε / (2 * C))), lt_min (lt_min hι₀ (by norm_num)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ηB, hηB, hBP⟩ := hBP ι hι hι2
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧ η ≤ ηS ∧ η ≤ ηB ∧ η ≤ σ₀ ∧ η ≤ ι₀ ∧ η ≤ (ε / (2 * C)) ^ 2 :=
    ⟨min (min (1 / 200) ηS) (min (min ηB σ₀) (min ι₀ ((ε / (2 * C)) ^ 2))),
      lt_min (lt_min (by norm_num) hηS) (lt_min (lt_min hηB hσ₀) (lt_min hι₀ (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsq : √η ≤ ε / (2 * C) := (Real.sqrt_le_sqrt hη6).trans (by rw [Real.sqrt_sq (by positivity)])
  have herr : ∀ C' : ℝ, C' ≤ C → C' * (ι + √η) ≤ ε := by
    intro C' hC'
    calc C' * (ι + √η) ≤ C * (ι + √η) := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ C * (ε / (2 * C) + ε / (2 * C)) := mul_le_mul_of_nonneg_left (add_le_add hι4 hsq) (by linarith)
      _ = ε := by field_simp; ring
  have hη7 : η < 1 / 100 := by linarith
  obtain ⟨ϑR, hϑR, NR, hRL⟩ := hRL ι hι hι2 η hη hη7
  obtain ⟨rS, hrS, NS, hSR⟩ := hSR ι hι hι2 η hη hη2 τ₀ hgood
  obtain ⟨rB, hrB, ϑB, hϑB, hBP⟩ := hBP η hη hη3 τ₀ hgood hnoc
  set σ := c₁ * ι * η with hσ
  have hσ1 : 0 < σ := by positivity
  have hσ2 : σ ≤ ι * η := by rw [hσ, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc₁1
  have hση : σ ≤ η := hσ2.trans (mul_le_of_le_one_left hη.le (by linarith))
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ rS ∧ r ≤ rB := ⟨min rS rB, lt_min hrS hrB, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2, hϑ3⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑR ∧ ϑ ≤ ϑB ∧ ϑ ≤ ι * b / 8 :=
    ⟨min (min ϑR ϑB) (ι * b / 8), lt_min (lt_min hϑR hϑB) (by positivity), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨N₀, hN₀1, hN₀2, hN₀3, hN₀4⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ NR ≤ N₀ ∧ NS ≤ N₀ ∧ 8 * η / r ≤ N₀ :=
    ⟨max (max 1 NR) (max NS (8 * η / r)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hU : Unique ι σ η N₀ := fun A' H a N hN hN' θ θ' p p' hθ hθ' => (hRL A' H a N (hN₀2.trans hN) hN').2 θ θ' p p' hθ hθ'
  obtain ⟨ΛL, ρL, hρL, DL, hLS⟩ := hLS ι hι hι1 η σ ϑ N₀ hη hη7 hσ1 (hση.trans hη5) hϑ hϑ3 hU
  obtain ⟨s₀, hs₀, hSR⟩ := hSR K
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ s ≤ η := ⟨min s₀ η, lt_min hs₀ hη, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨DB, hBP⟩ := hBP K (max ΛL (1 / s)) (1 + 4 * η / s)
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 hα ι σ ϑ N₀ hι hι2 hσ1 (hση.trans hη4) hϑ
    (fun A' H a N hN hN' hcl => (hRL A' H a N (hN₀2.trans hN) hN').1 (clean_mono hcl hϑ1)) ε hε
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 ε hε
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρL ∧ ρ ≤ 1 / 1000 ∧ ρ ≤ r / 6 :=
    ⟨min (min ρ₁ ρ₂) (min (min ρL (1 / 1000)) (r / 6)), lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min hρL (by norm_num)) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨De, h2⟩ := h2 ρ hρ hρ2
  obtain ⟨Ds, hK⟩ := hK ρ hρ (by linarith)
  have hev := hA.diam.eventually_ge_atTop (max (max (max De Ds) (max DL DB)) (2 * N₀ / ρ))
  obtain ⟨n, ⟨H, a, N, θr, p, hN1, hN2, hcl, hfit, hcost, htilt⟩, hD⟩ := ((h1 ρ hρ hρ1).and hev).exists
  have hD : max (max (max De Ds) (max DL DB)) (2 * N₀ / ρ) ≤ H.D := hD
  have hDe : De ≤ H.D := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDs : Ds ≤ H.D := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDL : DL ≤ H.D := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDB : DB ≤ H.D := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDN : N₀ ≤ N := by
    have h4 : 2 * N₀ / ρ ≤ H.D := (le_max_right _ _).trans hD
    rw [div_le_iff₀ hρ] at h4
    linarith
  have hD0 : 0 < H.D := by have := H.big; rw [RimData.D]; linarith
  have hsD : 0 < √H.D := Real.sqrt_pos.2 hD0
  obtain ⟨V₁, hV₁, hexc⟩ := h2 (A n) H a N θr hDe hN1 hN2 htilt
  obtain ⟨V₂, hV₂, hsharp⟩ := hK (A n) H a N hDs hN1 hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := hN2.trans (by have := mul_le_mul_of_nonneg_right hρ4 hD0.le; linarith)
  have key := no_bad (H := H) (ι := ι) (σ := σ) (ϑ := ϑ) (η := η) (θr := θr) (g := m - 3 * ε) (m := m) (ε := ε) (s := s) (Λ := max ΛL (1 / s))
    (B := 1 + 4 * η / s) (K := K) (r := r) (τ₀ := τ₀) (N₀ := N₀) (V := V₁ ∪ V₂) (V₁ := V₁) (V₂ := V₂) (a := a) (N := N) hsD hη hs hs2 (le_max_right _ _) rfl
    (by linarith) hε rfl Finset.subset_union_left Finset.subset_union_right hN₀1
    (by
      rw [div_le_iff₀ hr] at hN₀4
      rw [div_le_iff₀ (by linarith)]
      linarith)
    (fun j h4 h5 => (htilt j h4 h5).trans (by linarith))
    (fun j h4 h5 h6 => by
      obtain ⟨τ, h7, h8, h9⟩ := hexc j h4 h5 h6
      exact ⟨τ, h7, h8, by linarith⟩)
    hsharp
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
      have h13 := hSR (A n) H a' N' i θ τ p (hN₀3.trans h4) (h5.trans (mul_le_mul_of_nonneg_right hs1 hsD.le)) h6 (fitsStrip_mono h7 hσ2) h8 h9 (h10.trans hr1) h11 h12
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h13
      linarith [herr CS hCS])
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      have h15 := hBP (A n) H a' N' i θ τ p hDB h4 h5 h6 (clean_mono h7 hϑ2) (fitsStrip_mono h8 hσ2) h9 h10 (h11.trans hr2) h12 h13
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h15
      have h16 : m - ε ≤ min (w τ) (√3 * b) := le_min h14 (by linarith)
      linarith [herr CB hCB])
    (fun a' N' h4 h5 h6 h7 h8 => by
      have h9 : (N' : ℝ) ≤ N := by
        have : (N' : ℤ) ≤ N := by omega
        exact_mod_cast this
      exact hLS (A n) H (m - 3 * ε) θr (V₁ ∪ V₂) a' N' (by linarith) (by linarith) hDL ((mul_le_mul_of_nonneg_right (le_max_left _ _) hsD.le).trans h6)
        (h9.trans (hN2.trans (mul_le_mul_of_nonneg_right hρ3 hD0.le))) h7 h8)
  have hQ : Right H ι σ ϑ η θr a N := ⟨hcl, θr, p, hfit, by rw [tiltDist_self]; positivity⟩
  have hbad := key N a le_rfl le_rfl hDN hQ
  unfold NotBad at hbad
  have h4 : share (V₁ ∪ V₂) a N ≤ 2 * ε * N := by
    refine (share_le _ _ _).trans ?_
    have h5 : ((V₁ ∪ V₂).card : ℝ) ≤ V₁.card + V₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have h5 : L.a α * (1 + 10 * ι) + ε ≤ m - 18 * ε := by
    have h6 : L.a α * (10 * ι) ≤ 1 * ε := mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN0.le
  have h7 : 0 < ε * N := mul_pos hε hN0
  nlinarith
end
end ShortRun
end E99Hoop
end
