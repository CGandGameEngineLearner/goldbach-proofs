import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part091
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part100
import Conjectures.Erdos.P99.Part101
import Conjectures.Erdos.P99.Part103
import Conjectures.Erdos.P99.Part104
import Conjectures.Erdos.P99.Part106
import Conjectures.Erdos.P99.Part107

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

section -- E99Hoop.Exchange.Main
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop
noncomputable section
namespace Exchange
theorem mass_le {A : ℕ → Finset R2d} (hA : HoopSeq A) (L : HoopLimit A) {T : ℝ} (h : ∀ᶠ n in atTop, Ex (L.tri n) ≤ T * radius (A n)) : L.mass ≤ T := by
  let f : R2d → ℝ := fun x => max 0 (min 1 (2 - ‖x‖))
  have hf : Continuous f := by
    change Continuous fun x : R2d => max 0 (min 1 (2 - ‖x‖))
    fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : R2d) 2) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have h1 : L.mass ≤ ∫ x, f x ∂L.μ := by
    rw [HoopLimit.mass, ← MeasureTheory.integral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet) (hf.integrable_of_hasCompactSupport hfc) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : R2d) 1
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · rw [Set.indicator_of_notMem hx]
      exact hf0 x
  refine h1.trans (le_of_tendsto (L.weak f hf hfc) ?_)
  filter_upwards [h, hA.radius_top.eventually_gt_atTop 0] with n hn hR
  rw [inv_mul_le_iff₀ hR]
  refine le_trans ?_ (hn.trans (le_of_eq (mul_comm _ _)))
  exact Finset.sum_le_sum fun T' hT' => mul_le_of_le_one_right ((hA.limData L).adm n T' hT').exF_nonneg (hf1 _)
theorem exists_dir {A : ℕ → Finset R2d} (L : HoopLimit A) (i : L.ι) : ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (L.θ i)) ∧ ∀ n, tiltDist (θ n) (L.dir i n) = 0 := by
  choose y k h1 h2 using fun n => exists_offset (L.dir i n) (L.θ i)
  refine ⟨fun n => L.θ i + y n, ?_, fun n => ?_⟩
  · have h3 : Tendsto y atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact (L.dir_lim i).congr h2
    simpa using h3.const_add (L.θ i)
  · rw [tiltDist_comm]
    nth_rewrite 1 [h1 n]
    rw [tiltDist_add_int, tiltDist_self]
theorem w_tilt (θ y : ℝ) : w (θ - (y + π)) = w (y - π / 2 + π / 2 - θ) := by
  rw [← w_neg, ← w_add_int (y - π / 2 + π / 2 - θ) 3]
  congr 1
  push_cast
  ring
theorem exchange_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, (∀ᶠ n in atTop, RoundAt (A n) (L.o n)) → ∀ (i : L.ι) (S : Set ℝ),
    MeasurableSet S → S ⊆ turn → S ⊆ L.K i → ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      L.mass ≤ (∫ α in S, L.a α) + (∫ α in turn \ S, w (L.tilt i α)) + (16 * |∫ α in S, L.a α| + C) * h := by
  classical
  obtain ⟨C, hC, hW⟩ := windowAt
  refine ⟨2 * π * C + 1816, by positivity, fun A hA L hround i S hS hSt hSK h hh hh8 => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, hθd⟩ := exists_dir L i
  obtain ⟨M, x, r, hx, hdis, hvol, hmu⟩ := windowChoice L.μ L.a L.a_lim (rimMass A L).1 S hS hSt
    (fun x ρ => ρ ≤ h / 10 ∧ ∃ S' : ℝ, 0 ≤ S' ∧ ∀ᶠ n in atTop,
      WindowStep (A n) (L.o n) x ρ h S' (θ n) (L.μ.real (Metric.closedBall (e x) ((1 / 2 + 8 * h) * ρ)) + C * h * ρ))
    (by
      filter_upwards [hW h hh hh8 A hA L hround i θ hθ hθd] with y hy hyS
      filter_upwards [hy (hSK hyS), Ioc_mem_nhdsGT (show 0 < h / 10 by positivity)] with ρ h1 h2
      exact ⟨h2.2, h1⟩) (1 / 2 + 8 * h) (by positivity) h hh
  have hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π := fun l => ⟨(hx l).1, (hx l).2.2.2⟩
  have hr10 : ∀ l, r l ≤ h / 10 := fun l => (hx l).2.2.1.1
  choose S' hS' hstep using fun l => (hx l).2.2.1.2
  have hSle : ∀ l, S' l ≤ ∑ l, S' l := fun l => Finset.single_le_sum (fun l _ => hS' l) (Finset.mem_univ l)
  obtain ⟨N, B, ρ, hN, hB, hρ, HT⟩ := tiltRates4 (L.θ i) h hh
  obtain ⟨η, hη⟩ : ∃ η, η = min h (1 / 4) / 2 := ⟨_, rfl⟩
  rw [← hη] at HT
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 8 := by
    have := min_le_left h (1 / 4)
    rw [hη]
    linarith
  obtain ⟨β, hβ, D₀, hD₀, hgeo⟩ := exists_blocks hN hB hη0 hη1
  obtain ⟨Q₀, HQ⟩ := cellCount M x r h hh hh8 hr hdis h hh
  obtain ⟨Q₁, hQ1⟩ := exists_nat_gt (2 * π / ρ)
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = max Q₀ Q₁ := ⟨_, rfl⟩
  have hQQ : 2 * π / ρ < Q := lt_of_lt_of_le hQ1 (by rw [hQd]; exact_mod_cast le_max_right _ _)
  have hQ' : (0 : ℝ) < Q := lt_trans (by positivity) hQQ
  have hQ : 0 < Q := by exact_mod_cast hQ'
  have hQρ : 2 * π / Q ≤ ρ := by
    rw [div_lt_iff₀ hρ] at hQQ
    rw [div_le_iff₀ hQ']
    linarith
  have HQ := HQ Q (by rw [hQd]; exact le_max_left _ _) hQ
  obtain ⟨D₁, hD₁, hfin⟩ := exists_finite hN hB (Finset.sum_nonneg fun l _ => hS' l) hh hh8 hη0 hη1 hβ x r hr hr10 hdis
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine mass_le hA L ?_
  filter_upwards [hround, hA.diam.eventually_ge_atTop D₀, hA.diam.eventually_ge_atTop D₁, eventually_all.2 hstep, Metric.tendsto_nhds.1 hθ ρ hρ,
    hA.diam.eventually (err_small (180 * Q) (18 * Q * N + 5 * (N + 8) ^ 2 * (2 * π / β + 1) + 1) hh)] with n ho hn0 hn1 hwin hθn herr
  rw [Real.dist_eq] at hθn
  obtain ⟨k, v, hH⟩ := isBareHoop_iff.1 (hA.bare n)
  obtain ⟨α, φ, hα, hφ, ha0, ha1, hBl⟩ := hgeo _ k v _ hH ho hn0
  obtain ⟨c, g, hc, hc9, hw, hsum⟩ := HT (α 0) ha0 ha1 Q hQ hQρ
  obtain ⟨hcount, hint⟩ := HQ (α 0) ha0 ha1
  have hb := hfin _ (A n) k v α φ (L.o n) (L.tri n) hH (hA.opt n).1 (L.del n) hα ho hφ hBl hn1 (θ n) Q hQ c g hc hc9
    (fun q hq hg y h1 h2 o' P' hP' => by
      obtain ⟨V, h3, h4, h5⟩ := hw q hq hg y h1 h2 (θ n) hθn.le o' P' hP'
      exact ⟨V, ⟨h3, h4⟩, h5⟩) _ fun l => (hwin l).mono (hSle l)
  have hU := hsum ((Finset.range Q).filter (farCell (α 0) Q x r)) (Finset.filter_subset _ _)
  have hF := hint (fun t => w (L.tilt i t)) (wallBasics_holds.1.comp (by unfold HoopLimit.tilt; fun_prop))
    (fun t => by
      change w (t + 2 * π + π / 2 - L.θ i) = w (t + π / 2 - L.θ i)
      rw [← w_two_pi (t + π / 2 - L.θ i)]
      congr 1
      ring) (fun t => w_bound _) S hS hSt hvol
  have hUF : ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.θ i - (y + π)) =
      ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.tilt i (y - π / 2)) := by
    simp only [w_tilt, HoopLimit.tilt]
  rw [hUF, ← Finset.mul_sum] at hU
  have hK : ∑ l, (L.μ.real (Metric.closedBall (e (x l)) ((1 / 2 + 8 * h) * r l)) + C * h * r l) ≤ 2 * (1 / 2 + 8 * h) * (∫ t in S, L.a t) + h + C * h * (2 * π) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add hmu (mul_le_mul_of_nonneg_left (Cells.sum_r_le x r hr hdis) (by positivity))
  have hKR := mul_le_mul_of_nonneg_right hK (show 0 ≤ radius (A n) from div_nonneg Metric.diam_nonneg two_pos.le)
  have hsc : ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q ≤ 9 * Q := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => (hc q).1).trans ?_
    refine (Finset.sum_le_sum fun q _ => (hc q).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hmc : (((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card : ℝ) ≤ Q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range Q).le
  have hW' : (∫ t in turn \ S, w (L.tilt i t)) = ∫ α in turn \ S, w (L.tilt i α) := rfl
  generalize ((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card = m at hb hcount hmc
  generalize ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q = s at hb hU hsc
  generalize ∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r),
      ∫ y in Set.Ioc (α 0 + q * (2 * π / Q)) (α 0 + (q + 1) * (2 * π / Q)), w (L.tilt i (y - π / 2)) = u at hU hF
  generalize ∑ l, (L.μ.real (Metric.closedBall (e (x l)) ((1 / 2 + 8 * h) * r l)) + C * h * r l) = κ at hb hKR
  generalize (∫ t in turn \ S, w (L.tilt i t)) = W at hF ⊢
  generalize (∫ t in S, L.a t) = I at hKR ⊢
  have hR : radius (A n) = Metric.diam (A n : Set R2d) / 2 := rfl
  have hD4 : 400 ≤ Metric.diam (A n : Set R2d) := hD₀.trans hn0
  rw [hR] at hb hKR ⊢
  generalize Metric.diam (A n : Set R2d) = D at hb hKR herr hD4 ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = D / √√D := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at herr
  have e0 : N * perCell D N Q = D / 2 * (2 * π / Q) + 10 * y + N := by
    rw [perCell, ← hy, mul_add, mul_div_cancel₀ _ hN0.ne', mul_one]
  have e1 : N * perCell D N Q * (s + 9 * m) = D / 2 * (2 * π / Q * s + 9 * (2 * π / Q * m)) + (10 * y + N) * (s + 9 * m) := by
    rw [e0]
    ring
  have e2 : D / 2 * (2 * π / Q * s + 9 * (2 * π / Q * m)) ≤ D / 2 * (W + h + 4 * h + 9 * (200 * h + h)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (10 * y + N) * (s + 9 * m) ≤ (10 * y + N) * (18 * Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : I * h * (D / 2) ≤ |I| * h * (D / 2) := by
    have := le_abs_self I
    gcongr
  have e5 : (I + W + (16 * |I| + (2 * π * C + 1816)) * h) * (D / 2) =
      D / 2 * (W + h + 4 * h + 9 * (200 * h + h)) + (I + h + C * h * (2 * π)) * (D / 2) + 16 * (|I| * h * (D / 2)) + h * (D / 2) := by ring
  have e6 : (2 * (1 / 2 + 8 * h) * I + h + C * h * (2 * π)) * (D / 2) = (I + h + C * h * (2 * π)) * (D / 2) + 16 * (I * h * (D / 2)) := by ring
  rw [e1] at hb
  rw [e6] at hKR
  rw [e5]
  linarith
end Exchange
open Exchange
theorem exchange_holds : Exchange := by
  obtain ⟨C, hC, H⟩ := exchange_step
  intro A hA L i S hS hSK
  obtain ⟨L', hround, hmass, ha, f, hf⟩ := recenter A hA L
  obtain ⟨hK, hθ⟩ := hf i
  have key := H A hA L' hround (f i) (turn ∩ S) (measurableSet_Ioc.inter hS) Set.inter_subset_left (Set.inter_subset_right.trans (hSK.trans hK.ge))
  have ht : ∀ α, L'.tilt (f i) α = L.tilt i α := fun α => by rw [HoopLimit.tilt, HoopLimit.tilt, hθ]
  simp only [hmass, ha, ht, Set.sdiff_self_inter] at key
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h0 : 0 < 16 * |∫ α in turn ∩ S, L.a α| + C + 1 := by positivity
  have h1 := key (min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1))) (lt_min (by norm_num) (div_pos hδ h0)) (min_le_left _ _)
  have h2 : (16 * |∫ α in turn ∩ S, L.a α| + C) * min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1)) ≤ δ := by
    have h3 := min_le_right (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1))
    rw [le_div_iff₀ h0] at h3
    have h4 : 0 < min (1 / 8) (δ / (16 * |∫ α in turn ∩ S, L.a α| + C + 1)) := lt_min (by norm_num) (div_pos hδ h0)
    linarith
  linarith
end
end E99Hoop
end

section -- E99Hoop.Block.Vector
open scoped EuclideanGeometry Topology
open Real Filter
namespace E99Hoop.Block
noncomputable section
namespace Ve
variable {F : R2d → ℝ} {a C m : ℝ}
def IsCost (F : R2d → ℝ) (x : R2d) (c : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (ν : Fin k → R2d), (∀ i, 0 ≤ lam i) ∧ (∀ i, ‖ν i‖ = 1) ∧ ∑ i, lam i • ν i = x ∧ ∑ i, lam i * F (ν i) = c
def cone (F : R2d → ℝ) (x : R2d) : ℝ := sInf {c | IsCost F x c}
theorem isCost_single {x : R2d} : ∃ c, IsCost F x c := by
  by_cases hx : x = 0
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [hx], by simp⟩
  · have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine ⟨‖x‖ * F (‖x‖⁻¹ • x), 1, fun _ => ‖x‖, fun _ => ‖x‖⁻¹ • x, fun _ => norm_nonneg _, fun _ => ?_, ?_, by simp⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
    · simp [smul_inv_smul₀ h]
theorem IsCost.nonneg {x : R2d} {c : ℝ} (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) (h : IsCost F x c) : 0 ≤ c := by
  obtain ⟨k, lam, ν, h1, h2, -, rfl⟩ := h
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h1 i) (hF _ (h2 i))
theorem bdd (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) (x : R2d) : BddBelow {c | IsCost F x c} := ⟨0, fun _ hc => hc.nonneg hF⟩
theorem IsCost.smul {x : R2d} {c t : ℝ} (ht : 0 ≤ t) (h : IsCost F x c) : IsCost F (t • x) (t * c) := by
  obtain ⟨k, lam, ν, h1, h2, rfl, rfl⟩ := h
  refine ⟨k, fun i => t * lam i, ν, fun i => mul_nonneg ht (h1 i), h2, ?_, ?_⟩
  · simp only [mul_smul, Finset.smul_sum]
  · simp only [mul_assoc, Finset.mul_sum]
theorem IsCost.add {x y : R2d} {c d : ℝ} (h : IsCost F x c) (h' : IsCost F y d) : IsCost F (x + y) (c + d) := by
  obtain ⟨k, lam, ν, h1, h2, rfl, rfl⟩ := h
  obtain ⟨k', lam', ν', h1', h2', rfl, rfl⟩ := h'
  refine ⟨k + k', Fin.append lam lam', Fin.append ν ν', fun i => ?_, fun i => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact h2' i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
theorem cone_smul_le (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) {t : ℝ} (ht : 0 < t) (x : R2d) : cone F (t • x) ≤ t * cone F x := by
  rw [← div_le_iff₀' ht]
  refine le_csInf isCost_single fun c hc => ?_
  rw [div_le_iff₀' ht]
  exact csInf_le (bdd hF _) (IsCost.smul ht.le hc)
theorem cone_smul (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) {t : ℝ} (ht : 0 < t) (x : R2d) : cone F (t • x) = t * cone F x := by
  refine le_antisymm (cone_smul_le hF ht x) ?_
  have h := cone_smul_le hF (inv_pos.2 ht) (t • x)
  rw [inv_smul_smul₀ ht.ne', ← div_eq_inv_mul, le_div_iff₀' ht] at h
  exact h
theorem cone_add (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) (x y : R2d) : cone F (x + y) ≤ cone F x + cone F y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, h1⟩ := exists_lt_of_csInf_lt (show Set.Nonempty {c | IsCost F x c} from isCost_single) (show cone F x < cone F x + ε / 2 by linarith)
  obtain ⟨d, hd, h2⟩ := exists_lt_of_csInf_lt (show Set.Nonempty {c | IsCost F y c} from isCost_single) (show cone F y < cone F y + ε / 2 by linarith)
  have h3 := csInf_le (bdd hF _) (IsCost.add hc hd)
  change cone F (x + y) ≤ c + d at h3
  linarith
theorem exists_under (hF : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν) (hm : 0 ≤ m) (h : ∀ c, IsCost F (e (π / 2)) c → m ≤ c) :
    ∃ v : R2d, (inner ℝ v (e (π / 2)) : ℝ) = m ∧ ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν := by
  have hy : e (π / 2) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_e]; norm_num)
  let f : R2d →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (e (π / 2)) m hy
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear f (cone F) (fun c hc x => cone_smul hF hc x) (cone_add hF) (by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 : f ⟨t • e (π / 2), hx⟩ = t * m := by
      exact (LinearPMap.mkSpanSingleton'_apply (e (π / 2)) m _ t hx).trans (smul_eq_mul _ _)
    rw [h1]
    rcases le_or_gt t 0 with ht | ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht hm).trans (le_csInf isCost_single fun c hc => hc.nonneg hF)
    · change t * m ≤ cone F (t • e (π / 2))
      rw [cone_smul hF ht]
      exact mul_le_mul_of_nonneg_left (le_csInf isCost_single h) ht.le)
  let v : R2d := (InnerProductSpace.toDual ℝ R2d).symm (LinearMap.toContinuousLinearMap g)
  have hv : ∀ x, (inner ℝ v x : ℝ) = g x := fun x => by
    simp only [v, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  refine ⟨v, ?_, fun ν hν => ?_⟩
  · rw [hv]
    have h1 := hg1 ⟨e (π / 2), Submodule.mem_span_singleton_self _⟩
    rw [h1]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hy m
  · rw [hv]
    refine (hg2 ν).trans (csInf_le (bdd hF _) ⟨1, fun _ => 1, fun _ => ν, fun _ => zero_le_one, fun _ => hν, by simp, by simp⟩)
theorem inner_rot_left (β : ℝ) (v w : R2d) : (inner ℝ (rot β v) w : ℝ) = inner ℝ v (rot (-β) w) := by
  simp only [inner_eq, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
  ring
theorem inner_y (v : R2d) : (inner ℝ v (e (π / 2)) : ℝ) = v 1 := by
  simp [inner_eq]
end Ve
open Ve
theorem vectorExists : VectorExists := by
  intro F a C m ha hF hrot hm hsum
  have hF0 : ∀ ν : R2d, ‖ν‖ = 1 → 0 ≤ F ν := fun ν hν => ha.le.trans (hF ν hν).1
  obtain ⟨v₀, h1, h2⟩ := exists_under hF0 hm fun c ⟨k, lam, ν, g1, g2, g3, g4⟩ => g4 ▸ hsum k lam ν g1 g2 g3
  let 𝒦 : Set R2d := {v | ∀ ν : R2d, ‖ν‖ = 1 → (inner ℝ v ν : ℝ) ≤ F ν}
  have hKc : IsCompact 𝒦 := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : 𝒦 = ⋂ ν : R2d, ⋂ _ : ‖ν‖ = 1, {v : R2d | (inner ℝ v ν : ℝ) ≤ F ν} := by
        ext v
        simp [𝒦]
      rw [this]
      exact isClosed_iInter fun ν => isClosed_iInter fun _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := max C 0)).subset fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases h0 : v = 0
      · rw [h0, norm_zero]
        exact le_max_right _ _
      · have h3 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have h4 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3]
        have h5 := (hv _ h4).trans (hF _ h4).2
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at h5
        refine le_trans (le_of_eq ?_) (h5.trans (le_max_left _ _))
        field_simp
  obtain ⟨v₁, hv₁, hmax⟩ := hKc.exists_isMaxOn ⟨v₀, h2⟩ (f := fun v : R2d => v 1) (by fun_prop)
  have hmax : ∀ v ∈ 𝒦, v 1 ≤ v₁ 1 := fun v hv => hmax hv
  have h3 : m ≤ v₁ 1 := by
    rw [← h1, inner_y]
    exact hmax v₀ h2
  have hrot' : ∀ ν, F (rot (-(π / 3)) ν) = F ν := fun ν => by
    rw [← hrot (rot (-(π / 3)) ν)]
    congr 1
    apply ext2 <;> simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg] <;>
      linear_combination (ν _) * Real.sin_sq_add_cos_sq (π / 3)
  have hnr : ∀ β (ν : R2d), ‖ν‖ = 1 → ‖rot β ν‖ = 1 := fun β ν hν => by rw [norm_rot, hν]
  have k1 := hmax (rot (π / 3) v₁) fun ν hν => by
    rw [inner_rot_left, ← hrot' ν]
    exact hv₁ _ (hnr _ _ hν)
  have k2 := hmax (rot (-(π / 3)) v₁) fun ν hν => by
    rw [inner_rot_left, neg_neg, ← hrot ν]
    exact hv₁ _ (hnr _ _ hν)
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at k1 k2
  have s3 : (0 : ℝ) < √3 := by positivity
  have s3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : 0 ≤ v₁ 1 := hm.trans h3
  have h5 : ‖v₁‖ ≤ 2 / √3 * v₁ 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_eq, mul_pow, div_pow, s3']
    have h6 : (√3 * v₁ 0) ^ 2 ≤ (v₁ 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [mul_pow, s3'] at h6
    linarith
  rcases h4.eq_or_lt with h6 | h6
  · refine ⟨v₁, ?_, ?_, hv₁⟩
    · rw [inner_y]
      linarith
    · rw [← h6, mul_zero] at h5
      exact h5.trans (by positivity)
  · refine ⟨(m / v₁ 1) • v₁, ?_, ?_, fun ν hν => ?_⟩
    · rw [inner_y, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h6.ne']
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc m / v₁ 1 * ‖v₁‖ ≤ m / v₁ 1 * (2 / √3 * v₁ 1) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 / √3 * m := by field_simp
    · rw [real_inner_smul_left]
      have h7 : m / v₁ 1 ≤ 1 := (div_le_one h6).2 h3
      calc m / v₁ 1 * (inner ℝ v₁ ν : ℝ) ≤ m / v₁ 1 * F ν := mul_le_mul_of_nonneg_left (hv₁ ν hν) (by positivity)
        _ ≤ 1 * F ν := mul_le_mul_of_nonneg_right h7 (hF0 ν hν)
        _ = F ν := one_mul _
theorem mir_latVec {τ : ℝ} {v : R2d} (h : v ∈ latVec τ) : mir v ∈ latVec (-τ) := by
  rw [mem_latVec] at h ⊢
  obtain ⟨x, y, rfl⟩ := h
  have h1 : (x : ℝ) • e τ + (y : ℝ) • e (τ + π / 3) ∈ unitLattice τ 0 := ⟨x, y, by rw [zero_add]⟩
  obtain ⟨x', y', h2⟩ := mir_mem h1
  have h3 : mir 0 = 0 := by apply ext2 <;> simp
  rw [h3, zero_add] at h2
  exact ⟨x', y', h2⟩
theorem mir_dual {τ : ℝ} {q : R2d} (h : q ∈ dualLat τ) : mir q ∈ dualLat (-τ) := by
  rw [mem_dualLat] at h ⊢
  intro v hv
  have h1 := mir_latVec hv
  rw [neg_neg] at h1
  obtain ⟨n, hn⟩ := h _ h1
  refine ⟨n, ?_⟩
  rw [← hn, inner_eq, inner_eq]
  simp only [mir_zero_coord, mir_one_coord]
  ring
theorem noCoincidence_neg {τ : ℝ} (h : NoCoincidence τ) : NoCoincidence (-τ) := by
  intro q h1 h2
  have h3 := h (mir q) (by simpa using mir_dual h1) (by simpa using mir_dual h2)
  rw [← mir_mir q, h3]
  apply ext2 <;> simp
end
end E99Hoop.Block
end

section -- E99Hoop.Block.Exists
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Block
noncomputable section
namespace Ex
variable (S : Runs)
theorem strip_area {ι : ℝ} (hι : 0 < ι) : ENNReal.ofReal (ι * S.lam ^ 2 / 4) ≤ volume (S.strip ι) := by
  have hl := S.lam_pos
  have h0 := mul_pos hι hl
  let x := Price.pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
  have h1 : volume.real (slab x S.φ (S.lam / 4) (-(ι * S.lam / 4)) (ι * S.lam / 4)) = ι * S.lam ^ 2 / 4 := by
    rw [Price.Col.volume_slab x S.φ (by linarith) (by linarith)]
    ring
  have h2 : slab x S.φ (S.lam / 4) (-(ι * S.lam / 4)) (ι * S.lam / 4) ⊆ S.strip ι := by
    intro z hz
    rw [mem_slab] at hz
    obtain ⟨h3, h4, h5⟩ := hz
    have h6 : pos x S.φ z = pos 0 S.φ z - S.lam / 2 := by
      have h := Price.pos_pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
      change pos 0 S.φ x = _ at h
      rw [← h]
      simp only [pos, ← inner_sub_left]
      congr 1
      abel
    have h7 : lvl x S.φ z = lvl 0 S.φ z + 3 / 2 * (ι * S.lam) := by
      have h := Price.lvl_pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
      change lvl 0 S.φ x = _ at h
      rw [← sub_neg_eq_add, ← h]
      simp only [lvl, ← inner_sub_left]
      congr 1
      abel
    rw [h6] at h3
    rw [h7] at h4 h5
    obtain ⟨h8, h9⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← h1, measureReal_def]
  exact ENNReal.ofReal_toReal_le.trans (measure_mono h2)
theorem exists_class {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {μ : Measure R2d} (K : Box.Classes G R Y o μ) (hR : Tendsto R atTop atTop)
    {t : ℕ → ℝ} (hdich : ∀ i, Limit.Near R (K.dir i) t ∨ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop) {V : Set R2d} (hG : V ⊆ G) {v : ℝ}
    (hv : 0 ≤ v) (hvV : ENNReal.ofReal v < volume V)
    (hfar : volume {z | z ∈ V ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal v) :
    ∃ P, Limit.Near R (K.dir P) t ∧ volume.real (V \ K.E P) ≤ v := by
  set F := {z | z ∈ V ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop}
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  have hnull : volume (F ∪ (G \ ⋃ i, K.E i)) ≤ ENNReal.ofReal v := by
    refine (measure_union_le _ _).trans ?_
    rw [K.part.cover, add_zero]
    exact hfar
  obtain ⟨P, hP⟩ : ∃ P, Limit.Near R (K.dir P) t := by
    by_contra! hno
    refine absurd ((measure_mono (fun z hz => ?_)).trans hnull) (not_le.2 hvV)
    by_cases h : z ∈ ⋃ i, K.E i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact Or.inl ⟨hz, i, hi, (hdich i).resolve_left (hno i)⟩
    · exact Or.inr ⟨hG hz, h⟩
  refine ⟨P, hP, ENNReal.toReal_le_of_le_ofReal hv ((measure_mono ?_).trans hnull)⟩
  rintro z ⟨hz, hzP⟩
  by_cases h : z ∈ ⋃ i, K.E i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    refine Or.inl ⟨hz, i, hi, (hdich i).resolve_left fun hn => ?_⟩
    have hne : i ≠ P := fun hiP => hzP (hiP ▸ hi)
    exact (hn.trans hR0 hP.symm).not_tendsto (K.far i P hne)
  · exact Or.inr ⟨hG hz, h⟩
theorem strip_far (h1 : HullLocal) (h2 : Column) : ∃ σa > 0, ∀ (S : Runs) (ι η : ℝ) (θ : ℕ → ℝ) (p : ℕ → R2d) (μ : Measure R2d) (K : Box.Classes (S.G ι) S.R S.A S.o μ),
    0 < ι → 0 < η → ι * η ≤ σa → (∀ n, (S.H n).FitsStrip ι (ι * η) (S.a n) (S.N n) (θ n) (p n)) →
      volume {z | z ∈ S.strip ι ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => S.R n * tiltDist (K.dir i n) (θ n)) atTop atTop} ≤
        ENNReal.ofReal (200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2)) := by
  classical
  obtain ⟨σa, hσa, harea⟩ := Box.Cl.area_far
  refine ⟨σa, hσa, fun S ι η θ p μ K hι hη hσ hfit => ?_⟩
  let W : ℕ → Set R2d := fun n => (S.H n).band (S.a n) (S.N n) (ι * S.N n) (2 * ι * S.N n) ∩ (S.H n).ends (S.a n) (S.N n)
  let V : ℕ → Set R2d := fun n => if (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2 then W n else ∅
  have hl := S.lam_pos
  have hN : ∀ᶠ n in atTop, (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2 := by
    filter_upwards [len_mul S 1 (show 0 < 2 / 5 * S.lam by linarith)] with n hn
    have h3 : (S.N n : ℝ) ≤ 7 / 5 * S.lam * S.R n := by linarith [hn.2]
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    have h5 : 0 ≤ S.lam ^ 2 * S.R n ^ 2 := by positivity
    calc (S.N n : ℝ) ^ 2 ≤ (7 / 5 * S.lam * S.R n) ^ 2 := h4
      _ = 49 / 25 * (S.lam ^ 2 * S.R n ^ 2) := by ring
      _ ≤ 2 * (S.lam ^ 2 * S.R n ^ 2) := by linarith
      _ = _ := by ring
  refine harea K (R_top S) (fun n => (S.H n).hoop.sep) (isOpen_strip S ι) (V := V) (fun y s hys => ?_) (t := θ) (A := 0) hσ fun n => ⟨θ n, p n, ?_, ?_⟩
  · filter_upwards [hN, near_strip S h1 h2 hι (isCompact_closedBall y s) hys] with n h3 h4 z hz
    simp only [V, if_pos h3]
    exact h4 z ((Box.mem_disk (R_pos S n)).1 hz)
  · rw [tiltDist_self, zero_div]
  · by_cases h3 : (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2
    · simp only [V, if_pos h3]
      refine (hfit n).mono subset_rfl le_rfl ?_
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ι * η * ι ^ 2 by positivity)
      linarith
    · simp only [V, if_neg h3]
      have h4 : 0 ≤ 2 * (ι * η) * ι ^ 2 * S.lam ^ 2 * S.R n ^ 2 := by positivity
      exact ⟨∅, ∅, by simpa using h4, by simpa using h4, fun y hy => hy.2.elim, fun y hy => hy.2.elim⟩
end Ex
theorem blockExists_of (h1 : HullLocal) (h2 : Column) : BlockExists := by
  obtain ⟨σa, hσa, harea⟩ := Ex.strip_far h1 h2
  refine ⟨σa, hσa, 400 * π, by positivity, ?_⟩
  intro S ι η c θ p hι hι1 hη hη1 hσ hfit hcost
  have hl := S.lam_pos
  obtain ⟨φ, hφ, μ, hμ, hpre⟩ := Ex.exists_pre S hι hcost
  have hne : (S.G ι).Nonempty := by
    have h3 : volume (S.strip ι) ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (Ex.strip_area S hι))
      exact ENNReal.ofReal_pos.2 (by positivity)
    exact (nonempty_of_measure_ne_zero h3).mono (Ex.strip_sub S hι)
  obtain ⟨ψ, hψ, ⟨K₀⟩⟩ := Box.classesExist (G := S.G ι) hne (hpre.lim h1 h2 hι)
  have hcount := K₀.countable
  obtain ⟨χ, hχ, -, hdich⟩ := Limit.exists_extraction ((S.R ∘ φ) ∘ ψ)
    (Sum.elim K₀.dir (Sum.elim (fun _ : Unit => (S.β ∘ φ) ∘ ψ) fun _ : Unit => (θ ∘ φ) ∘ ψ))
  have hω : StrictMono (φ ∘ ψ ∘ χ) := hφ.comp (hψ.comp hχ)
  let S' : Runs := S.comp hω
  have hp : Ex.Pre S' ι μ := (hpre.comp hψ).comp hχ
  let K : Box.Classes (S'.G ι) S'.R S'.A S'.o (μ.restrict (S'.G ι)) := Box.Cl.classesComp K₀ hχ
  have hsmall : 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) < ι * S.lam ^ 2 / 4 := by
    have h3 : 0 < ι * S.lam ^ 2 := by positivity
    have h4 : η * ι ^ 2 ≤ 1 * (1 / 100) ^ 2 := mul_le_mul hη1 (pow_le_pow_left₀ hι.le hι1 2) (by positivity) zero_le_one
    have h5 : 400 * π * (η * ι ^ 2) ≤ 400 * 3.15 * (1 * (1 / 100) ^ 2) :=
      mul_le_mul (by linarith [Real.pi_lt_d2]) h4 (by positivity) (by norm_num)
    calc 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) = 400 * π * (η * ι ^ 2) * (ι * S.lam ^ 2) := by ring
      _ ≤ 400 * 3.15 * (1 * (1 / 100) ^ 2) * (ι * S.lam ^ 2) := mul_le_mul_of_nonneg_right h5 h3.le
      _ < ι * S.lam ^ 2 / 4 := by linarith
  have hv : 0 < 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) := by positivity
  obtain ⟨P, hP, haP⟩ := Ex.exists_class K (Ex.R_top S') (t := θ ∘ φ ∘ ψ ∘ χ) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inr ()))) (Ex.strip_sub S' hι) hv.le
    (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hsmall).trans_le (Ex.strip_area S' hι))
    (harea S' ι η (θ ∘ φ ∘ ψ ∘ χ) (p ∘ φ ∘ ψ ∘ χ) _ K hι hη hσ fun n => hfit _)
  refine ⟨φ ∘ ψ ∘ χ, hω, {
    μ := μ
    fin := hμ
    weak := hp.weak h2 hι
    mass := hp.mass
    lim := hp.lim h1 h2 hι
    K := K
    p := P
    near := hP
    along := fun j => hdich (Sum.inl j) (Sum.inr (Sum.inl ())) }, haP.trans ?_⟩
  have h3 : ι ^ 2 ≤ 1 := pow_le_one₀ hι.le (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 400 * π * η * ι * S.lam ^ 2 by positivity)
  calc 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) = 400 * π * η * ι * S.lam ^ 2 * ι ^ 2 := by ring
    _ ≤ 400 * π * η * ι * S.lam ^ 2 * 1 := h4
    _ = _ := mul_one _
end
end E99Hoop.Block
end

section -- E99Hoop.Box.Halve
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Ha
def zone (a : R2d) (ℓ y₁ y₂ : ℝ) : Set R2d := {z | 0 ≤ z 0 - a 0 ∧ z 0 - a 0 ≤ ℓ ∧ y₁ * ℓ ≤ z 1 - a 1 ∧ z 1 - a 1 ≤ y₂ * ℓ}
theorem count_rect {X : Set R2d} (hX : Sep X) {p q A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ S : Finset R2d, (S.card : ℝ) ≤ (4 * A + 3) * (4 * H + 3) ∧ ∀ z ∈ X, |z 0 - p| ≤ A → |z 1 - q| ≤ H → z ∈ S := by
  have hb : Bornology.IsBounded {z : R2d | |z 0 - p| ≤ A ∧ |z 1 - q| ≤ H} := by
    refine (Metric.isBounded_closedBall (x := (!₂[p, q] : R2d)) (r := A + H)).subset fun z hz => ?_
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq]
    have h1 := sq_le_sq' (abs_le.1 hz.1).1 (abs_le.1 hz.1).2
    have h2 := sq_le_sq' (abs_le.1 hz.2).1 (abs_le.1 hz.2).2
    simp
    nlinarith [mul_nonneg hA hH]
  have hf := hX.finite_inter hb
  refine ⟨hf.toFinset, ?_, fun z hz h1 h2 => hf.mem_toFinset.2 ⟨hz, h1, h2⟩⟩
  refine card_sep_rect_le (z₀ := 0) (φ := 0) (p₀ := p) (l₀ := q) (hX.mono fun z hz => (hf.mem_toFinset.1 hz).1) hA hH fun z hz => ?_
  have h1 := (hf.mem_toFinset.1 hz).2
  simpa [Price.pos_eq, Price.lvl_eq] using h1
theorem fits_extend {L Y W V Z : Set R2d} {σ m m₁ : ℝ} (h : Fits L Y W σ m) (hV : V ⊆ W ∪ Z) (hY : ∃ S : Finset R2d, (S.card : ℝ) ≤ m₁ ∧ Y ∩ Z ⊆ S)
    (hL : ∃ S : Finset R2d, (S.card : ℝ) ≤ m₁ ∧ L ∩ Z ⊆ S) : Fits L Y V σ (m + m₁) := by
  classical
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  obtain ⟨S, s1, s2⟩ := hY
  obtain ⟨S', t1, t2⟩ := hL
  have hc : ∀ {P Q : Finset R2d}, (P.card : ℝ) ≤ m → (Q.card : ℝ) ≤ m₁ → ((P ∪ Q).card : ℝ) ≤ m + m₁ := fun {P Q} hP hQ => by
    have : ((P ∪ Q).card : ℝ) ≤ P.card + Q.card := by exact_mod_cast Finset.card_union_le P Q
    linarith
  refine ⟨B ∪ S, B' ∪ S', hc h1 s1, hc h2 t1, fun y hy hyB => ?_, fun x hx hxB => ?_⟩
  · rw [Finset.mem_union, not_or] at hyB
    rcases hV hy.2 with h5 | h5
    · exact h3 y ⟨hy.1, h5⟩ hyB.1
    · exact absurd (s2 ⟨hy.1, h5⟩) hyB.2
  · rw [Finset.mem_union, not_or] at hxB
    rcases hV hx.2 with h5 | h5
    · exact h4 x ⟨hx.1, h5⟩ hxB.1
    · exact absurd (t2 ⟨hx.1, h5⟩) hxB.2
def margin (a : R2d) (ℓ y₁ y₂ δ : ℝ) : Set R2d :=
  {z | |z 0 - (a 0 + δ * ℓ)| ≤ δ * ℓ ∧ |z 1 - (a 1 + 100 * ℓ)| ≤ 101 * ℓ} ∪ {z | |z 0 - (a 0 + (1 - δ) * ℓ)| ≤ δ * ℓ ∧ |z 1 - (a 1 + 100 * ℓ)| ≤ 101 * ℓ} ∪
    ({z | |z 0 - (a 0 + ℓ / 2)| ≤ ℓ / 2 ∧ |z 1 - (a 1 + (y₁ + δ) * ℓ)| ≤ δ * ℓ} ∪ {z | |z 0 - (a 0 + ℓ / 2)| ≤ ℓ / 2 ∧ |z 1 - (a 1 + y₂ * ℓ)| ≤ 2 * δ * ℓ})
theorem count_margin {X : Set R2d} (hX : Sep X) (a : R2d) (y₁ y₂ : ℝ) {ℓ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : 3 ≤ δ * ℓ) :
    ∃ S : Finset R2d, (S.card : ℝ) ≤ 5000 * δ * ℓ ^ 2 ∧ X ∩ margin a ℓ y₁ y₂ δ ⊆ S := by
  classical
  have hℓ0 : 0 < ℓ := pos_of_mul_pos_right (by linarith) hδ.le
  have hℓ3 : 3 ≤ ℓ := hℓ.trans (mul_le_of_le_one_left hℓ0.le hδ1)
  have hd : 0 ≤ δ * ℓ := by linarith
  obtain ⟨S₁, c₁, h₁⟩ := count_rect hX (p := a 0 + δ * ℓ) (q := a 1 + 100 * ℓ) hd (show 0 ≤ 101 * ℓ by linarith)
  obtain ⟨S₂, c₂, h₂⟩ := count_rect hX (p := a 0 + (1 - δ) * ℓ) (q := a 1 + 100 * ℓ) hd (show 0 ≤ 101 * ℓ by linarith)
  obtain ⟨S₃, c₃, h₃⟩ := count_rect hX (p := a 0 + ℓ / 2) (q := a 1 + (y₁ + δ) * ℓ) (show 0 ≤ ℓ / 2 by linarith) hd
  obtain ⟨S₄, c₄, h₄⟩ := count_rect hX (p := a 0 + ℓ / 2) (q := a 1 + y₂ * ℓ) (show 0 ≤ ℓ / 2 by linarith) (show 0 ≤ 2 * δ * ℓ by linarith)
  refine ⟨S₁ ∪ S₂ ∪ (S₃ ∪ S₄), ?_, ?_⟩
  · have e1 : ((S₁ ∪ S₂ ∪ (S₃ ∪ S₄)).card : ℝ) ≤ S₁.card + S₂.card + (S₃.card + S₄.card) := by
      have := (Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)).trans (add_le_add (Finset.card_union_le S₁ S₂) (Finset.card_union_le S₃ S₄))
      exact_mod_cast this
    have e2 : (4 * (δ * ℓ) + 3) * (4 * (101 * ℓ) + 3) ≤ 5 * (δ * ℓ) * (405 * ℓ) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e3 : (4 * (ℓ / 2) + 3) * (4 * (δ * ℓ) + 3) ≤ 3 * ℓ * (5 * (δ * ℓ)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e4 : (4 * (ℓ / 2) + 3) * (4 * (2 * δ * ℓ) + 3) ≤ 3 * ℓ * (9 * (δ * ℓ)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e5 : 0 ≤ δ * ℓ ^ 2 := by positivity
    nlinarith
  · rintro z ⟨hz, (h | h) | (h | h)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (h₁ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h₂ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (h₃ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_right _ (h₄ z hz h.1 h.2)))
variable {κ b M Hb : ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {a : ℕ → R2d} {ℓ H x : ℕ → ℝ} {μ : Measure R2d} [IsFiniteMeasure μ]
theorem one_lattice (hcol : CollarFits) (hL : Lim (rect Hb) ℓ Y a tri μ) (K : Classes (rect Hb) ℓ Y a μ) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) (h2 : y₂ ≤ Hb)
    (hHb : Hb ≤ 200) (hμ : μ (band y₁ y₂) = 0) {δs : ℕ → ℝ} (hδs : Tendsto δs atTop (𝓝 0)) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ d : ℕ → ℝ, ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (Y n : Set R2d) (zone (a n) (ℓ n) y₁ (y₂ + δs n)) σ (ε * ℓ n ^ 2) := by
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ 1 / 16 ∧ δ ≤ (y₂ - y₁) / 8 ∧ δ ≤ ε / 10000 :=
    ⟨min (1 / 16) (min ((y₂ - y₁) / 8) (ε / 10000)), lt_min (by norm_num) (lt_min (by linarith) (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ϑ, hϑ, h3⟩ := hcol (1 / 2 - 2 * δ) (2 * δ) (y₂ - y₁ - 2 * δ) δ (by linarith) (by linarith) hδ σ hσ (ε / 2) (by positivity)
  have hsub : slab !₂[1 / 2, y₁] 0 ((1 / 2 - 2 * δ + δ) * 1) ((2 * δ - δ) * 1) ((y₂ - y₁ - 2 * δ + δ) * 1) ⊆ band y₁ y₂ := by
    intro z hz
    rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le] at hz
    simp at hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hband : band y₁ y₂ ⊆ rect Hb := fun z hz => ⟨hz.1, hz.2.1, h0.trans_lt hz.2.2.1, hz.2.2.2.trans_le h2⟩
  obtain ⟨d, hd, -⟩ := h3 hL K !₂[1 / 2, y₁] 0 1 one_pos (hsub.trans hband) (by
    rw [measureReal_def, measure_mono_null hsub hμ]
    simpa using hϑ)
  refine ⟨d, ?_⟩
  filter_upwards [hd, hL.top.eventually_ge_atTop (3 / δ), hδs.eventually (Metric.ball_mem_nhds 0 hδ)] with n ⟨oL, hn⟩ h4 h5
  rw [Real.dist_eq, sub_zero, abs_lt] at h5
  rw [div_le_iff₀ hδ, mul_comm] at h4
  have hℓ : 0 < ℓ n := pos_of_mul_pos_right (by linarith) hδ.le
  have h6 := fits_extend hn (V := zone (a n) (ℓ n) y₁ (y₂ + δs n)) (Z := margin (a n) (ℓ n) y₁ y₂ δ) ?_
    (count_margin (hL.sep n) (a n) y₁ y₂ hδ (by linarith) h4) (count_margin (sep_unitLattice _ _) (a n) y₁ y₂ hδ (by linarith) h4)
  · refine ⟨oL, h6.mono subset_rfl le_rfl ?_⟩
    have := mul_le_mul_of_nonneg_right hδ3 (sq_nonneg (ℓ n))
    nlinarith
  · intro z hz
    obtain ⟨a1, a2, a3, a4⟩ := hz
    have k1 : 0 < δ * ℓ n := by linarith
    have k2 : δs n * ℓ n ≤ δ * ℓ n := mul_le_mul_of_nonneg_right h5.2.le hℓ.le
    have k3 : 0 ≤ y₁ * ℓ n := mul_nonneg h0 hℓ.le
    have k4 : y₂ * ℓ n ≤ 200 * ℓ n := mul_le_mul_of_nonneg_right (h2.trans hHb) hℓ.le
    have k5 : δ * ℓ n ≤ 1 / 16 * ℓ n := mul_le_mul_of_nonneg_right hδ1 hℓ.le
    rw [add_mul] at a4
    by_cases b1 : z 0 - a n 0 ≤ 2 * (δ * ℓ n)
    · exact Or.inr (Or.inl (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b2 : ℓ n - 2 * (δ * ℓ n) ≤ z 0 - a n 0
    · exact Or.inr (Or.inl (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b3 : z 1 - a n 1 ≤ y₁ * ℓ n + 2 * (δ * ℓ n)
    · exact Or.inr (Or.inr (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b4 : y₂ * ℓ n - 2 * (δ * ℓ n) ≤ z 1 - a n 1
    · exact Or.inr (Or.inr (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    left
    rw [not_le] at b1 b2 b3 b4
    rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem zone_small (BL : BoxLim κ b M Hb Y tri a ℓ H x μ) (hadm : ∀ n, ∀ T ∈ tri n, centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n) → AdmissibleF T) {y₁ y₂ : ℝ}
    (hμ : μ {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂} = 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ U ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) y₁ y₂, exIn (tri n) U ≤ t * ℓ n := by
  classical
  set S : Set R2d := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂} with hS
  have hcl : IsClosed S := (isClosed_le continuous_const (Cl.continuous_coord 0)).inter ((isClosed_le (Cl.continuous_coord 0) continuous_const).inter
    ((isClosed_le continuous_const (Cl.continuous_coord 1)).inter (isClosed_le (Cl.continuous_coord 1) continuous_const)))
  have hSc : IsCompact S := by
    refine (isCompact_closedBall (0 : R2d) (1 + (|y₁| + |y₂|))).of_isClosed_subset hcl fun z hz => ?_
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq]
    have h1 : z 0 ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2.1]
    have h2 : |z 1| ≤ |y₁| + |y₂| := abs_le.2 ⟨by linarith [hz.2.2.1, neg_abs_le y₁, abs_nonneg y₂], by linarith [hz.2.2.2, le_abs_self y₂, abs_nonneg y₁]⟩
    have h3 : z 1 ^ 2 ≤ (|y₁| + |y₂|) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    simp
    nlinarith [abs_nonneg y₁, abs_nonneg y₂]
  obtain ⟨V, hSV, hV, hVlt⟩ := S.exists_isOpen_lt_add (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 ht).ne'
  rw [hμ, zero_add] at hVlt
  obtain ⟨f, hf, hfc, hfV, hf1, hf01⟩ := Cl.exists_test hSc hV hSV
  have hint : ∫ z, f z ∂μ < t := by
    have h1 : ∫ z, f z ∂μ ≤ μ.real V := by
      rw [← MeasureTheory.integral_indicator_one hV.measurableSet]
      refine integral_mono (hf.integrable_of_hasCompactSupport hfc) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun z => ?_
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz]
        exact (hf01 z).2
      · rw [Set.indicator_of_notMem hz]
        by_contra hcon
        exact hz (hfV (subset_tsupport f fun h0 => hcon h0.le))
    exact h1.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hVlt)
  filter_upwards [(BL.weakBox f hf hfc).eventually_lt_const hint, BL.lim.pos] with n h1 hR U hU
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine le_trans ?_ h1.le
  rw [exIn, exWith, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases hc : centroid T ∈ U
  · have h2 := hU hc
    have h3 : (ℓ n)⁻¹ • (centroid T - a n) ∈ S := by
      obtain ⟨a1, a2, a3, a4⟩ := h2.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div]
      · positivity
      · rwa [div_le_one hR]
      · rwa [le_div_iff₀ hR]
      · rwa [div_le_iff₀ hR]
    rw [if_pos hc, if_pos h2.1, hf1 _ h3, mul_one]
  · rw [if_neg hc]
    split_ifs with h2
    · exact mul_nonneg (hadm n T hT h2).exF_nonneg (hf01 _).1
    · exact le_rfl
omit [IsFiniteMeasure μ] in
theorem dir_close {σa C : ℝ}
    (hnear : ∀ {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d}, Tendsto R atTop atTop →
      (∀ n, Sep (Y n : Set R2d)) → ∀ {σ ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : R2d} {s s' t : ℝ}, 0 ≤ σ → σ ≤ σa → FitsAt R Y o σ ε d y s → FitsAt R Y o σ ε' d' y' s' →
        0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
        ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C * σ / t)
    (hL : Lim (rect Hb) ℓ Y a tri μ) {η η₂ : ℝ} (hκ : 0 < κ) (hη₂ : 0 < η₂) (hη₂a : η₂ ≤ σa) (hη₂1 : η₂ ≤ 9 / 10000) (hC : C * η₂ ≤ 3 / 10 * κ * η)
    {d d' : ℕ → ℝ} {Z V : ℕ → Set R2d} (hd : ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (Y n : Set R2d) (Z n) η₂ (η₂ * κ ^ 2 / 4 * ℓ n ^ 2))
    (hd' : ∀ n, ∃ oL : R2d, Fits (unitLattice (d' n) oL) (Y n : Set R2d) (V n) η₂ (η₂ * κ ^ 2 * ℓ n ^ 2)) {y : R2d}
    (hZ : ∀ᶠ n in atTop, disk (ℓ n) (a n) y (3 / 10 * κ) ⊆ Z n) (hV : ∀ᶠ n in atTop, disk (ℓ n) (a n) y (3 / 10 * κ) ⊆ V n) :
    ∀ᶠ n in atTop, ℓ n * tiltDist (d n) (d' n) ≤ η := by
  have hs : 0 < 3 / 10 * κ := by positivity
  have hκ2 : 0 < κ ^ 2 := by positivity
  have f1 : FitsAt ℓ Y a η₂ (η₂ * κ ^ 2 / 4 / (3 / 10 * κ) ^ 2) d y (3 / 10 * κ) := by
    filter_upwards [hd, hZ] with n ⟨oL, h1⟩ h2
    exact ⟨oL, h1.mono h2 le_rfl (le_of_eq (by field_simp))⟩
  have f2 : FitsAt ℓ Y a η₂ (η₂ * κ ^ 2 / (3 / 10 * κ) ^ 2) d' y (3 / 10 * κ) := by
    filter_upwards [hV] with n h2
    obtain ⟨oL, h1⟩ := hd' n
    exact ⟨oL, h1.mono h2 le_rfl (le_of_eq (by field_simp))⟩
  have h1 := hnear hL.top hL.sep hη₂.le hη₂a f1 f2 hs subset_rfl subset_rfl
    (by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith) (by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith)
  filter_upwards [h1] with n h1
  refine h1.trans ?_
  rw [div_le_iff₀ hs]
  linarith
theorem mem_half {a z : R2d} {p u r y₁ y₂ : ℝ} : z ∈ boxPart (a + !₂[p, u]) 0 r y₁ y₂ ↔
    p ≤ z 0 - a 0 ∧ z 0 - a 0 < p + r ∧ y₁ + u ≤ z 1 - a 1 ∧ z 1 - a 1 < y₂ + u := by
  have h0 : (inner ℝ (z - (a + !₂[p, u])) (e 0) : ℝ) = z 0 - a 0 - p := by
    simp [inner_eq]
    ring
  have h1 : (inner ℝ (z - (a + !₂[p, u])) (e (0 + π / 2)) : ℝ) = z 1 - a 1 - u := by
    simp [inner_eq]
    ring
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
theorem mem_whole {a z : R2d} {r y₁ y₂ : ℝ} : z ∈ boxPart a 0 r y₁ y₂ ↔ 0 ≤ z 0 - a 0 ∧ z 0 - a 0 < r ∧ y₁ ≤ z 1 - a 1 ∧ z 1 - a 1 < y₂ := by
  have h0 : (inner ℝ (z - a) (e 0) : ℝ) = z 0 - a 0 := by simp [inner_eq]
  have h1 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = z 1 - a 1 := by simp [inner_eq]
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]
theorem coord_of_disk {R : ℝ} {o y z : R2d} {s : ℝ} (hz : z ∈ disk R o y s) (i : Fin 2) : |z i - o i - R * y i| ≤ R * s := by
  rw [disk, Metric.mem_closedBall, dist_eq_norm] at hz
  have h := (PiLp.norm_apply_le (z - (o + R • y)) i).trans hz
  simpa [sub_sub] using h
end Ha
open Ha
theorem halves (hcol : CollarFits) (D5 : LatticeUnique) : ∃ c₃ > 0, ∀ {κ b M Hb : ℝ} {Y : ℕ → Finset R2d} {tri : ℕ → Finset (Finset R2d)} {a : ℕ → R2d} {ℓ H x : ℕ → ℝ}
    {μ : Measure R2d} [IsFiniteMeasure μ] (_ : BoxLim κ b M Hb Y tri a ℓ H x μ) {η η₂ lo hi : ℝ}, 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 < η → η ≤ 1 → 0 < η₂ → η₂ ≤ c₃ * κ * η →
    (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) → 3 * κ / 4 ≤ lo → lo ≤ hi → hi ≤ Hb - 3 * κ / 4 → hi - lo ≤ 2 →
    μ (band 0 lo) = 0 → μ (band hi Hb) = 0 → μ (rect Hb)ᶜ = 0 →
    ∀ᶠ n in atTop, ∃ u w : ℝ, 0 ≤ u ∧ w ≤ H n ∧ ∀ p : ℝ, p = 0 ∨ p = ℓ n / 2 →
      GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n + !₂[p, u]) 0 (ℓ n / 2) (w - u) := by
  obtain ⟨σa, hσa, C, hC, hnear⟩ := exists_near_const D5
  refine ⟨min σa (min (9 / 10000) (3 / 10 / (C + 1))), by positivity, ?_⟩
  intro κ b M Hb Y tri a ℓ H x μ _ BL η η₂ lo hi hκ hκ1 hb hη hη1 hη₂ hη₂c hgood hlo hlh hhi hgap hm1 hm2 hout
  have hκη : κ * η ≤ 1 := by nlinarith
  have hκη0 : 0 < κ * η := mul_pos hκ hη
  have q1 : η₂ ≤ σa := by
    refine hη₂c.trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hκη0.le).trans (mul_le_of_le_one_right hσa.le hκη)
  have q2 : η₂ ≤ 9 / 10000 := by
    refine hη₂c.trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hκη0.le).trans (mul_le_of_le_one_right (by norm_num) hκη)
  have q3 : C * η₂ ≤ 3 / 10 * κ * η := by
    have h1 : η₂ ≤ 3 / 10 / (C + 1) * (κ * η) := by
      refine hη₂c.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hκη0.le
    calc C * η₂ ≤ (C + 1) * (3 / 10 / (C + 1) * (κ * η)) := mul_le_mul (by linarith) h1 hη₂.le (by linarith)
      _ = 3 / 10 * κ * η := by field_simp
  have hL := BL.lim
  have hadm : ∀ n, ∀ T ∈ tri n, centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n) → AdmissibleF T := fun n T hT hc =>
    (hgood n).clean.1 T hT ⟨_, Price.centroid_mem_hull ((hL.del n).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩
  have hεε : 0 < η₂ * κ ^ 2 / 4 := by positivity
  have hδs : Tendsto (fun n => H n / ℓ n - Hb) atTop (𝓝 0) := by simpa using BL.height.sub_const Hb
  obtain ⟨d₁, hd₁⟩ := one_lattice hcol hL BL.K (y₁ := hi) (y₂ := Hb) (by linarith) (by linarith) le_rfl BL.Hb_le hm2 hδs hη₂ hεε
  obtain ⟨d₂, hd₂⟩ := one_lattice hcol hL BL.K (y₁ := 0) (y₂ := lo) le_rfl (by linarith) (by linarith) BL.Hb_le hm1 (tendsto_const_nhds (x := (0 : ℝ))) hη₂ hεε
  choose θ₁ o₁ tθ₁ fθ₁ using fun n => (hgood n).top
  choose θ₂ o₂ tθ₂ fθ₂ using fun n => (hgood n).bot
  have hnearH : ∀ᶠ n in atTop, |H n / ℓ n - Hb| < κ / 16 := by
    have := hδs.eventually (Metric.ball_mem_nhds 0 (show 0 < κ / 16 by positivity))
    simpa [Metric.mem_ball, Real.dist_eq] using this
  have hHb4 := BL.Hb_ge
  have hH : ∀ᶠ n in atTop, 0 < ℓ n ∧ (Hb - κ / 16) * ℓ n ≤ H n ∧ H n ≤ (Hb + κ / 16) * ℓ n := by
    filter_upwards [hnearH, hL.pos] with n h1 h2
    rw [abs_lt] at h1
    refine ⟨h2, ?_, ?_⟩
    · rw [← le_div_iff₀ h2]
      linarith
    · rw [← div_le_iff₀ h2]
      linarith
  have e1 := dir_close (Z := fun n => zone (a n) (ℓ n) hi (Hb + (H n / ℓ n - Hb))) (V := fun n => boxPart (a n) 0 (ℓ n) (H n - κ * ℓ n) (H n)) hnear hL hκ hη₂ q1 q2 q3 hd₁
    (fun n => ⟨o₁ n, fθ₁ n⟩) (y := !₂[1 / 2, Hb - 2 / 5 * κ])
    (by
      filter_upwards [hH] with n ⟨h1, h2, h3⟩ z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      have k3 : hi * ℓ n ≤ (Hb - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hhi h1.le
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [add_sub_cancel, div_mul_cancel₀ _ h1.ne']
      linarith)
    (by
      filter_upwards [hH] with n ⟨h1, h2, h3⟩ z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have e2 := dir_close (Z := fun n => zone (a n) (ℓ n) 0 (lo + 0)) (V := fun n => boxPart (a n) 0 (ℓ n) 0 (κ * ℓ n)) hnear hL hκ hη₂ q1 q2 q3 hd₂
    (fun n => ⟨o₂ n, fθ₂ n⟩) (y := !₂[1 / 2, 2 / 5 * κ])
    (by
      filter_upwards [hL.pos] with n h1 z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      have k3 : 3 * κ / 4 * ℓ n ≤ lo * ℓ n := mul_le_mul_of_nonneg_right hlo h1.le
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (by
      filter_upwards [hL.pos] with n h1 z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have m1 := zone_small BL hadm (y₁ := hi + κ / 8) (y₂ := 201) (measure_mono_null (t := band hi Hb ∪ (rect Hb)ᶜ) (fun z hz => by
      by_cases h1 : z ∈ rect Hb
      · exact Or.inl ⟨h1.1, h1.2.1, by linarith [hz.2.2.1], h1.2.2.2⟩
      · exact Or.inr h1) (measure_union_null hm2 hout)) (show 0 < κ * b / 32 by positivity)
  have m2 := zone_small BL hadm (y₁ := 0) (y₂ := lo - κ / 8) (measure_mono_null (t := band 0 lo ∪ (rect Hb)ᶜ) (fun z hz => by
      by_cases h1 : z ∈ rect Hb
      · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, by linarith [hz.2.2.2]⟩
      · exact Or.inr h1) (measure_union_null hm1 hout)) (show 0 < κ * b / 32 by positivity)
  filter_upwards [hH, hd₁, hd₂, e1, e2, m1, m2] with n ⟨h1, h2, h3⟩ ⟨oL₁, f₁⟩ ⟨oL₂, f₂⟩ e1 e2 m1 m2
  obtain ⟨u₀, hu₀, hu0, hu1, hu2⟩ : ∃ u₀ : ℝ, (u₀ = 0 ∨ u₀ = lo - 1) ∧ 0 ≤ u₀ ∧ lo - 1 ≤ u₀ ∧ u₀ ≤ lo - 3 * κ / 4 := by
    rcases le_total 0 (lo - 1) with h | h
    · exact ⟨lo - 1, Or.inr rfl, h, le_rfl, by linarith⟩
    · exact ⟨0, Or.inl rfl, le_rfl, h, by linarith⟩
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ : ∃ w : ℝ, w ≤ H n ∧ w ≤ (hi + 1) * ℓ n ∧ (hi + 11 / 16 * κ) * ℓ n ≤ w ∧
      ((Hb - κ / 16) * ℓ n ≤ w ∨ (hi + 1) * ℓ n ≤ w) := by
    refine ⟨min (H n) ((hi + 1) * ℓ n), min_le_left _ _, min_le_right _ _, le_min (le_trans ?_ h2) ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) h1.le
    · exact mul_le_mul_of_nonneg_right (by linarith) h1.le
    · rcases min_choice (H n) ((hi + 1) * ℓ n) with h | h <;> rw [h]
      · exact Or.inl h2
      · exact Or.inr le_rfl
  have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
  have k2 : 0 < κ * ℓ n := mul_pos hκ h1
  have k3 : 0 ≤ u₀ * ℓ n := mul_nonneg hu0 h1.le
  have k4 : u₀ * ℓ n ≤ (lo - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hu2 h1.le
  have k5 : (lo - 1) * ℓ n ≤ u₀ * ℓ n := mul_le_mul_of_nonneg_right hu1 h1.le
  have k6 : lo * ℓ n ≤ hi * ℓ n := mul_le_mul_of_nonneg_right hlh h1.le
  have k7 : (hi - lo) * ℓ n ≤ 2 * ℓ n := mul_le_mul_of_nonneg_right hgap h1.le
  have k8 : H n ≤ 200 * ℓ n := (hgood n).high
  have k9 : 3 * κ / 4 * ℓ n ≤ lo * ℓ n := mul_le_mul_of_nonneg_right hlo h1.le
  have hlow : 2 * (κ * ℓ n) ≤ w - u₀ * ℓ n := by
    have k10 : 4 * κ * ℓ n ≤ Hb * ℓ n := mul_le_mul_of_nonneg_right hHb4 h1.le
    have k11 : hi * ℓ n ≤ (Hb - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hhi h1.le
    rcases hw4 with h | h
    · rcases hu₀ with rfl | rfl <;> linarith
    · linarith
  refine ⟨u₀ * ℓ n, w, k3, hw1, fun p hp => ?_⟩
  have hp0 : 0 ≤ p ∧ p + ℓ n / 2 ≤ ℓ n := by rcases hp with rfl | rfl <;> constructor <;> linarith
  have hsub : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) 0 (w - u₀ * ℓ n) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have htop : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) (w - u₀ * ℓ n - κ * (ℓ n / 2)) (w - u₀ * ℓ n) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) (hi + κ / 8) 201 := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact ⟨mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  have hbot : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) 0 (κ * (ℓ n / 2)) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) 0 (lo - κ / 8) := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact ⟨mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  have hmis : η₂ * κ ^ 2 / 4 * ℓ n ^ 2 ≤ η₂ * κ ^ 2 * (ℓ n / 2) ^ 2 := le_of_eq (by ring)
  have htilt : ∀ {s s' t : ℝ}, ℓ n * tiltDist s s' ≤ η → tiltDist s' t ≤ 4 * η / ℓ n → tiltDist s t ≤ 4 * η / (ℓ n / 2) := by
    intro s s' t g1 g2
    rw [le_div_iff₀ h1] at g2
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (tiltDist_triangle s s' t) h1.le
    linarith
  exact {
    low := by linarith
    high := by linarith
    clean := cleanOn_mono (hgood n).clean (Metric.cthickening_subset_of_subset 10 hsub)
    exTop := (m1 _ htop).trans (le_of_eq (by ring))
    exBot := (m2 _ hbot).trans (le_of_eq (by ring))
    top := ⟨d₁ n, oL₁, htilt e1 (tθ₁ n), f₁.mono (fun z hz => by
      obtain ⟨a1, a2, a3, a4⟩ := (htop hz).2
      have a5 := (mem_whole.1 (htop hz).1).2.2.2
      refine ⟨a1, a2, by linarith, ?_⟩
      rw [add_sub_cancel, div_mul_cancel₀ _ h1.ne']
      exact a5.le) le_rfl hmis⟩
    bot := ⟨d₂ n, oL₂, htilt e2 (tθ₂ n), f₂.mono (fun z hz => by
      obtain ⟨a1, a2, a3, a4⟩ := (hbot hz).2
      exact ⟨a1, a2, a3, by linarith⟩) le_rfl hmis⟩ }
end
end E99Hoop.Box
end

section -- E99Hoop.Box.SmallBox
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
theorem Lim.adm_compact {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d}
    (h : Lim G R Y o tri μ) {S : Set R2d} (hS : IsCompact S) (hG : S ⊆ G) :
    ∀ᶠ n in atTop, ∀ T ∈ tri n, (R n)⁻¹ • (centroid T - o n) ∈ S → AdmissibleF T := by
  have h1 : ∀ x ∈ S, ∃ s > 0, Metric.closedBall x s ⊆ G := fun x hx => by
    obtain ⟨s, hs, h2⟩ := Metric.isOpen_iff.1 h.isOpen x (hG hx)
    exact ⟨s / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans h2⟩
  choose! s hs hsG using h1
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun x => Metric.closedBall x (s x)) fun x hx => Metric.closedBall_mem_nhds x (hs x hx)
  have h2 : ∀ᶠ n in atTop, ∀ x ∈ t, CleanOn (tri n) (disk (R n) (o n) x (s x)) :=
    (Filter.eventually_all_finset t).2 fun x hx => h.clean x (s x) (hs x (htS x hx)).le (hsG x (htS x hx))
  filter_upwards [h2, h.pos] with n h2 hR T hT hc
  obtain ⟨x, hx, hxc⟩ := Set.mem_iUnion₂.1 (ht hc)
  exact (h2 x hx).1 T hT ⟨_, Price.centroid_mem_hull ((h.del n).triple T hT).2.1, (mem_disk hR).2 hxc⟩
theorem Lim.exIn_lt_compact {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (h : Lim G R Y o tri μ) {S : Set R2d} (hS : IsCompact S) (hG : S ⊆ G) {η : ℝ} (hη : 0 < η) {U : ℕ → Set R2d}
    (hU : ∀ᶠ n in atTop, ∀ z ∈ U n, (R n)⁻¹ • (z - o n) ∈ S) : ∀ᶠ n in atTop, exIn (tri n) (U n) < (μ.real S + η) * R n := by
  classical
  obtain ⟨V, hSV, hV, hVlt⟩ := S.exists_isOpen_lt_add (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨f, hf, hfc, hfV, hf1, hf01⟩ := Cl.exists_test hS (hV.inter h.isOpen) (Set.subset_inter hSV hG)
  have hint : ∫ x, f x ∂μ < μ.real S + η := by
    have h1 : ∫ x, f x ∂μ ≤ μ.real V := by
      rw [← MeasureTheory.integral_indicator_one hV.measurableSet]
      refine integral_mono (hf.integrable_of_hasCompactSupport hfc) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x => ?_
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx]
        exact (hf01 x).2
      · rw [Set.indicator_of_notMem hx]
        by_contra hcon
        exact hx (hfV (subset_tsupport f fun h0 => hcon h0.le)).1
    refine h1.trans_lt ?_
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).2 hVlt
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h2
  filter_upwards [hU, (h.weak f hf hfc (hfV.trans Set.inter_subset_right)).eventually_lt_const hint, h.pos,
    h.adm_compact hfc (hfV.trans Set.inter_subset_right)] with n h1 h2 hR h3
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h2
  refine lt_of_le_of_lt ?_ h2
  rw [exIn, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  split_ifs with hc
  · rw [hf1 _ (h1 _ hc), mul_one]
  · by_cases h0 : f ((R n)⁻¹ • (centroid T - o n)) = 0
    · rw [h0, mul_zero]
    · exact mul_nonneg (h3 T hT (subset_tsupport f h0)).exF_nonneg (hf01 _).1
namespace Sb
def cbox (x : R2d) (ρ : ℝ) : Set R2d := {z | |z 0 - x 0| ≤ ρ / 2 ∧ |z 1 - x 1| ≤ 4 * ρ}
theorem isClosed_cbox (x : R2d) (ρ : ℝ) : IsClosed (cbox x ρ) :=
  (isClosed_le ((Cl.continuous_coord 0).sub continuous_const).abs continuous_const).inter
    (isClosed_le ((Cl.continuous_coord 1).sub continuous_const).abs continuous_const)
theorem dist_le_coord (z x : R2d) : dist z x ≤ |z 0 - x 0| + |z 1 - x 1| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [dist_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (z 0 - x 0)) (abs_nonneg (z 1 - x 1))]
theorem cbox_subset (x : R2d) {ρ : ℝ} (hρ : 0 < ρ) : cbox x ρ ⊆ Metric.closedBall x (5 * ρ) := fun z hz => by
  rw [Metric.mem_closedBall]
  linarith [dist_le_coord z x, hz.1, hz.2]
theorem isCompact_cbox (x : R2d) {ρ : ℝ} (hρ : 0 < ρ) : IsCompact (cbox x ρ) :=
  (isCompact_closedBall x (5 * ρ)).of_isClosed_subset (isClosed_cbox x ρ) (cbox_subset x hρ)
theorem price_of_box {μ : Measure R2d} [IsFiniteMeasure μ] {x c : R2d} {φ B : ℝ} (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ)
    (hflat : Dens.FlatAt μ x c) (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), B * ρ ≤ μ.real (cbox x ρ)) : B * (‖c‖ * Real.cos φ) ≤ 1 := by
  have hc0 := norm_pos_iff.2 hc
  have key : ∀ t : ℝ, 0 < t → B ≤ 5 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * Real.cos φ) + 15 * t)) := by
    intro t ht
    set s := 1 / (2 * Real.cos φ) + 15 * t with hs
    have hs0 : 0 < s := by positivity
    have h1 := ((hflat.off t ht).comp (Price.tendsto_mul_nhdsGT (k := 5) (by norm_num))).eventually_lt_const ht
    have h2 := (hflat.dens.comp (Price.tendsto_mul_nhdsGT hs0)).eventually_lt_const (show 1 / ‖c‖ < 1 / ‖c‖ + t by linarith)
    obtain ⟨ρ, h, h1, h2, hρ⟩ := (h.and (h1.and (h2.and self_mem_nhdsWithin))).exists
    have hρ : 0 < ρ := hρ
    rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1 h2
    have hsub : cbox x ρ ⊆ {z ∈ Metric.closedBall x (5 * ρ) | t * (5 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} ∪ Metric.closedBall x (s * ρ) := by
      intro z hz
      by_cases h3 : t * (5 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|
      · exact Or.inl ⟨cbox_subset x hρ hz, h3⟩
      · right
        rw [hν] at h3
        have h3 : |lvl x φ z| < t * (5 * ρ) := not_le.1 h3
        have h4 : z 0 - x 0 = pos x φ z * Real.cos φ - lvl x φ z * Real.sin φ := by
          rw [Price.pos_eq, Price.lvl_eq]
          linear_combination -(z 0 - x 0) * Real.sin_sq_add_cos_sq φ
        have h5 : |pos x φ z| * Real.cos φ ≤ ρ / 2 + t * (5 * ρ) := by
          have h6 : pos x φ z * Real.cos φ = (z 0 - x 0) + lvl x φ z * Real.sin φ := by linarith
          rw [← abs_of_nonneg (show 0 ≤ Real.cos φ by linarith), ← abs_mul, h6]
          refine (abs_add_le _ _).trans (add_le_add hz.1 ?_)
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ)).trans h3.le
        have h7 : |pos x φ z| ≤ ρ / (2 * Real.cos φ) + 10 * t * ρ := by
          have h8 : 0 < Real.cos φ := by linarith
          have h9 : t * (5 * ρ) ≤ 10 * t * ρ * Real.cos φ := by nlinarith [mul_pos ht hρ]
          have h10 : (ρ / (2 * Real.cos φ) + 10 * t * ρ) * Real.cos φ = ρ / 2 + 10 * t * ρ * Real.cos φ := by field_simp
          exact le_of_mul_le_mul_right (by rw [h10]; linarith) h8
        have h8 := Price.dist_le_pos_lvl x φ z x
        rw [Price.pos_self, Price.lvl_self, sub_zero, sub_zero] at h8
        rw [Metric.mem_closedBall]
        have h9 : s * ρ = ρ / (2 * Real.cos φ) + 15 * t * ρ := by rw [hs]; ring
        rw [h9]
        linarith
    have h3 := h.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
    have h4 : B * ρ ≤ (5 * t + (1 / ‖c‖ + t) * (2 * s)) * ρ := by nlinarith
    exact le_of_mul_le_mul_right h4 hρ
  have hlim : Tendsto (fun t : ℝ => 5 * t + (1 / ‖c‖ + t) * (2 * (1 / (2 * Real.cos φ) + 15 * t))) (𝓝[>] 0)
      (𝓝 (5 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * Real.cos φ) + 15 * 0)))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h1 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)
  have h2 : 5 * 0 + (1 / ‖c‖ + 0) * (2 * (1 / (2 * Real.cos φ) + 15 * 0)) = 1 / (‖c‖ * Real.cos φ) := by
    have : Real.cos φ ≠ 0 := by linarith
    field_simp
    ring
  rw [h2, le_div_iff₀ (by positivity)] at h1
  exact h1
def corner (z₀ : R2d) (r : ℝ) : R2d := z₀ + !₂[-(r / 2), -(4 * r)]
theorem mem_box {z₀ z : R2d} {r y₁ y₂ : ℝ} : z ∈ boxPart (corner z₀ r) 0 r y₁ y₂ ↔
    -(r / 2) ≤ z 0 - z₀ 0 ∧ z 0 - z₀ 0 < r / 2 ∧ y₁ - 4 * r ≤ z 1 - z₀ 1 ∧ z 1 - z₀ 1 < y₂ - 4 * r := by
  have h0 : (inner ℝ (z - corner z₀ r) (e 0) : ℝ) = z 0 - z₀ 0 + r / 2 := by
    simp [inner_eq, corner]
    ring
  have h1 : (inner ℝ (z - corner z₀ r) (e (0 + π / 2)) : ℝ) = z 1 - z₀ 1 + 4 * r := by
    simp [inner_eq, corner]
    ring
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
theorem slab_of_high {z₀ z : R2d} {φ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos φ) (h0 : |z 0 - z₀ 0| ≤ r / 2) (h1 : 39 / 10 * r ≤ z 1 - z₀ 1) (h2 : z 1 - z₀ 1 ≤ 4 * r) :
    z ∈ slab z₀ φ (5 * r) (1 * r) (5 * r) := by
  have hs := abs_le.1 (Real.abs_sin_le_one φ)
  have hc1 := Real.cos_le_one φ
  have h0' := abs_le.1 h0
  have a1 : |(z 0 - z₀ 0) * Real.sin φ| ≤ r / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ)).trans h0
  have a2 : |(z 0 - z₀ 0) * Real.cos φ| ≤ r / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans h0
  have hv : 0 ≤ z 1 - z₀ 1 := by linarith
  have a3 : |(z 1 - z₀ 1) * Real.sin φ| ≤ 4 * r := by
    rw [abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_right hv (Real.abs_sin_le_one φ)).trans h2
  have a4 : (z 1 - z₀ 1) * Real.cos φ ≤ 4 * r := (mul_le_of_le_one_right hv hc1).trans h2
  have a5 : 39 / 20 * r ≤ (z 1 - z₀ 1) * Real.cos φ := by nlinarith
  rw [abs_le] at a1 a2 a3
  rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem slab_of_low {z₀ z : R2d} {φ r : ℝ} (hr : 0 < r) (hφ : 1 / 2 ≤ Real.cos φ) (h0 : |z 0 - z₀ 0| ≤ r / 2) (h1 : z 1 - z₀ 1 ≤ -(39 / 10 * r)) (h2 : -(4 * r) ≤ z 1 - z₀ 1) :
    z ∈ slab z₀ φ (5 * r) (-(5 * r)) (-(1 * r)) := by
  have h := slab_of_high (z₀ := z₀) (z := z₀ + z₀ - z) hr hφ (by
    simp only [PiLp.sub_apply, PiLp.add_apply]
    rwa [show z₀ 0 + z₀ 0 - z 0 - z₀ 0 = -(z 0 - z₀ 0) by ring, abs_neg]) (by simp only [PiLp.sub_apply, PiLp.add_apply]; linarith)
    (by simp only [PiLp.sub_apply, PiLp.add_apply]; linarith)
  rw [mem_slab, Price.pos_eq, Price.lvl_eq] at h ⊢
  simp only [PiLp.sub_apply, PiLp.add_apply] at h
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, by linarith, by linarith⟩
  rw [← abs_neg]
  refine le_trans (le_of_eq ?_) a
  congr 1
  ring
theorem good_small (hs : SideFits) {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} {x c : R2d} (hx : x ∈ G) (hc : c ≠ 0) {xs : ℕ → ℝ} (hdP : Limit.Near R (K.dir P) fun _ => 0)
    (hdL : Limit.Near R (K.dir L) fun n => π / 6 + xs n) (hflat : Dens.FlatAt μ x c) (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ) {κ ϑ η₂ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) (8 * (R n * ρ)) := by
  obtain ⟨CP, hCP⟩ := hdP
  obtain ⟨CL, hCL⟩ := hdL
  have s1 := hs hL K P x c φ hx hc hν hflat hfP 5 1 5 η₂ (η₂ * κ ^ 2) (2 * η) (by norm_num) one_pos (by norm_num) hη₂ (by positivity) (by positivity)
  have s2 := sideFits_below hs hL K L hx hc hν hflat hfL (l := 5) (a := 1) (c' := 5) (σ := η₂) (ε := η₂ * κ ^ 2) (η := 2 * η) (by norm_num) one_pos (by norm_num) hη₂
    (by positivity) (by positivity)
  have small : ∀ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ≤ 2 * η := fun C => by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_le_const (by positivity))
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (8 * ρ) ⊆ G := by
    obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 8 by positivity)] with ρ hρ
    exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
  have s6 := ((hflat.off (1 / 8) (by norm_num)).comp (Price.tendsto_mul_nhdsGT (k := 8) (by norm_num))).eventually_lt_const (show 0 < ϑ / 16 by positivity)
  filter_upwards [s1, s2, small CP, small CL, s3, s6, self_mem_nhdsWithin] with ρ s1 s2 s4 s5 s3 s6 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d₁, t₁, f₁⟩ := s1
  obtain ⟨d₂, t₂, f₂⟩ := s2
  rw [Function.comp_apply, div_lt_iff₀ (by positivity), hν] at s6
  let S : Set R2d := {z ∈ Metric.closedBall x (8 * ρ) | 1 / 8 * (8 * ρ) ≤ |(inner ℝ (z - x) (e (φ + π / 2)) : ℝ)|}
  have hSc : IsCompact S := (isCompact_closedBall x (8 * ρ)).inter_right
    (isClosed_le (f := fun _ : R2d => 1 / 8 * (8 * ρ)) (g := fun z : R2d => |(inner ℝ (z - x) (e (φ + π / 2)) : ℝ)|) continuous_const (by fun_prop))
  have hSm : μ.real S + ϑ / 2 * ρ ≤ ϑ * ρ := by
    have : μ.real S < ϑ / 16 * (8 * ρ) := s6
    linarith
  have hslab : ∀ n, 0 < R n → ∀ z, z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∨
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) → |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 →
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) → (R n)⁻¹ • (z - o n) ∈ S := by
    intro n hR z hz h0 h1
    have hr : 0 < R n * ρ := mul_pos hR hρ
    have e1 : lvl x φ ((R n)⁻¹ • (z - o n)) = (R n)⁻¹ * lvl (o n + R n • x) φ z := by
      rw [Price.lvl_scale hR.ne', inv_mul_cancel_left₀ hR.ne']
    refine ⟨?_, ?_⟩
    · rw [← mem_disk hR, disk, Metric.mem_closedBall]
      linarith [dist_le_coord z (o n + R n • x)]
    · change _ ≤ |lvl x φ ((R n)⁻¹ • (z - o n))|
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hR), le_inv_mul_iff₀ hR]
      rcases hz with hz | hz <;> rw [mem_slab] at hz
      · exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
      · exact le_abs.2 (Or.inr (by linarith [hz.2.2]))
  have hκr : ∀ r : ℝ, 0 < r → κ * r ≤ 1 / 100 * r := fun r hr => mul_le_mul_of_nonneg_right hκ1 hr.le
  have htop : ∀ n, 0 < R n → ∀ z ∈ boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) (8 * (R n * ρ) - κ * (R n * ρ)) (8 * (R n * ρ)),
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (1 * (R n * ρ)) (5 * (R n * ρ)) ∧ |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 ∧
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := by
    intro n hR z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
    have := hκr _ hr
    exact ⟨slab_of_high hr hφ (abs_le.2 ⟨a1, a2.le⟩) (by linarith) (by linarith), abs_le.2 ⟨a1, a2.le⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hbot : ∀ n, 0 < R n → ∀ z ∈ boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (κ * (R n * ρ)),
      z ∈ slab (o n + R n • x) φ (5 * (R n * ρ)) (-(5 * (R n * ρ))) (-(1 * (R n * ρ))) ∧ |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 ∧
      |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := by
    intro n hR z hz
    have hr : 0 < R n * ρ := mul_pos hR hρ
    obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
    have := hκr _ hr
    exact ⟨slab_of_low hr hφ (abs_le.2 ⟨a1, a2.le⟩) (by linarith) (by linarith), abs_le.2 ⟨a1, a2.le⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hSG : S ⊆ G := (Set.sep_subset _ _).trans s3
  have m1 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) (hL.pos.mono fun n hR z hz =>
    hslab n hR z (Or.inl (htop n hR z hz).1) (htop n hR z hz).2.1 (htop n hR z hz).2.2)
  have m2 := hL.exIn_lt_compact hSc hSG (η := ϑ / 2 * ρ) (by positivity) (hL.pos.mono fun n hR z hz =>
    hslab n hR z (Or.inr (hbot n hR z hz).1) (hbot n hR z hz).2.1 (hbot n hR z hz).2.2)
  filter_upwards [t₁, f₁, t₂, f₂, hCP, hCL, hL.clean x (8 * ρ) (by positivity) s3, hL.pos, m1, m2, hL.top.eventually_ge_atTop (10 / ρ)] with
    n t₁ f₁ t₂ f₂ hP hQ hcl hR m1 m2 hbig
  obtain ⟨o₁, f₁⟩ := f₁
  obtain ⟨o₂, f₂⟩ := f₂
  rw [div_le_iff₀ hρ] at hbig
  have hr : 0 < R n * ρ := mul_pos hR hρ
  have hmass : (μ.real S + ϑ / 2 * ρ) * R n ≤ ϑ * (R n * ρ) := by
    have := mul_le_mul_of_nonneg_right hSm hR.le
    linarith
  have tilt : ∀ {u v w : ℝ}, u ≤ v + w → R n * ρ * v ≤ 2 * η → R n * w * ρ ≤ 2 * η → u ≤ 4 * η / (R n * ρ) := by
    intro u v w h1 h2 h3
    rw [le_div_iff₀ hr]
    have := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have g1 := tilt (tiltDist_triangle (d₁ n) (K.dir P n) 0) t₁ ((mul_le_mul_of_nonneg_right hP hρ.le).trans s4)
  have g2 := tilt (tiltDist_triangle (d₂ n) (K.dir L n) (π / 6 + xs n)) t₂ ((mul_le_mul_of_nonneg_right hQ hρ.le).trans s5)
  have r1 : R n * (5 * ρ) = 5 * (R n * ρ) := by ring
  have r2 : R n * (1 * ρ) = 1 * (R n * ρ) := by ring
  have r3 : R n * (-5 * ρ) = -(5 * (R n * ρ)) := by ring
  have r4 : R n * (-1 * ρ) = -(1 * (R n * ρ)) := by ring
  rw [r1, r2] at f₁
  rw [r1, r3, r4] at f₂
  refine ⟨?_, by linarith, ?_, m1.le.trans hmass, m2.le.trans hmass, ⟨d₁ n, o₁, g1, f₁.mono (fun z hz => (htop n hR z hz).1) le_rfl le_rfl⟩,
    ⟨d₂ n, o₂, by simpa only [zero_add] using g2, f₂.mono (fun z hz => (hbot n hR z hz).1) le_rfl le_rfl⟩⟩
  · have := hκr _ hr
    linarith
  · refine cleanOn_mono hcl ?_
    have hsub : boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (8 * (R n * ρ)) ⊆ Metric.closedBall (o n + R n • x) (5 * (R n * ρ)) := by
      intro z hz
      obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
      rw [Metric.mem_closedBall]
      have b1 : |z 0 - (o n + R n • x) 0| ≤ R n * ρ / 2 := abs_le.2 ⟨a1, a2.le⟩
      have b2 : |z 1 - (o n + R n • x) 1| ≤ 4 * (R n * ρ) := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [dist_le_coord z (o n + R n • x)]
    refine (Metric.cthickening_subset_of_subset 10 hsub).trans ?_
    rw [cthickening_closedBall (by norm_num) (by positivity)]
    exact Metric.closedBall_subset_closedBall (by linarith)
end Sb
open Sb
theorem small_price (hs : SideFits) {b : ℝ} (hb : PairFloor b) {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)}
    {μ : Measure R2d} [IsFiniteMeasure μ] (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} (hPL : P ≠ L) {x c : R2d} (hx : x ∈ G) (hc : c ≠ 0) {xs : ℕ → ℝ}
    (hdP : Limit.Near R (K.dir P) fun _ => 0) (hdL : Limit.Near R (K.dir L) fun n => π / 6 + xs n) (hflat : Dens.FlatAt μ x c)
    (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {κ ϑ η₂ η B : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hϑ : 0 < ϑ) (hη₂ : 0 < η₂)
    (hη : 0 < η) (hB : 0 ≤ B) (hBb : B ≤ 2 * b)
    (hsmall : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∀ᶠ n in atTop, ∀ a : R2d, GoodBox κ ϑ η₂ η (xs n) (Y n) (tri n) a 0 (R n * ρ) (8 * (R n * ρ)) →
      B * (R n * ρ) ≤ exIn (tri n) (boxPart a 0 (R n * ρ) 0 (8 * (R n * ρ)))) : B * c 1 ≤ 1 := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : R2d => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rw [hc1]
  rcases le_total (Real.cos φ) (1 / 2) with hlow | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : B * (‖c‖ * Real.cos φ) ≤ B * (‖c‖ * (1 / 2)) := by gcongr
    have h3 : B * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hBb hc0.le
    linarith
  · refine price_of_box hc hν hbig hflat ?_
    have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (5 * ρ) ⊆ G := by
      obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 5 by positivity)] with ρ hρ
      exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
    filter_upwards [good_small hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hκ hκ1 hϑ hη₂ hη, s3, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ρ h1 h2 hρ
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h3 := hL.exIn_lt_compact (isCompact_cbox x hρ.1) ((cbox_subset x hρ.1).trans h2) hδ
      (U := fun n => boxPart (corner (o n + R n • x) (R n * ρ)) 0 (R n * ρ) 0 (8 * (R n * ρ))) (hL.pos.mono fun n hR z hz => by
        obtain ⟨a1, a2, a3, a4⟩ := mem_box.1 hz
        have e0 : ∀ i, ((R n)⁻¹ • (z - o n)) i - x i = (R n)⁻¹ * (z i - (o n + R n • x) i) := fun i => by
          simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
          field_simp
          ring
        refine ⟨?_, ?_⟩ <;> rw [e0, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, abs_le] <;> constructor <;> linarith)
    obtain ⟨n, h4, h5, h6, hR⟩ := (h1.and ((hsmall ρ hρ.1 hρ.2.le).and (h3.and hL.pos))).exists
    have h7 : B * ρ * R n ≤ (μ.real (cbox x ρ) + δ) * R n := by
      have := (h5 _ h4).trans h6.le
      linarith
    exact le_of_mul_le_mul_right h7 hR
end
end E99Hoop.Box
end

section -- E99Hoop.Slim.S12.Lower
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S12
noncomputable section
open E99Hoop.Price in
theorem windowLower_of {b : ℝ} {S : ℝ → ℝ → Prop}
    (hwave : ∃ C, ∀ (θ φ : ℝ) (o : R2d), S θ φ → ∃ (Φ : R2d → R2d → ℝ) (P : R2d), Wave θ o Φ P C ∧ b ≤ inner ℝ P (e (φ + π / 2))) :
    ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : R2d) (φ ℓ h σ m θ θ' : ℝ) (o o' : R2d), S θ' φ → 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  classical
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C, hwave⟩ := hwave
  refine ⟨1 / 100, by norm_num, 100000 * (1 + |b| + C) * (1 + |K|), ?_⟩
  intro Y 𝒯 hs hd z₀ φ ℓ h σ m θ θ' o o' hS hℓ hh hh8 hhℓ hσ hσ1 hm hω hU hfit hfit'
  set X := h * ℓ with hX
  have hX5 : 4 * h * ℓ = 4 * X := by rw [hX]; ring
  rw [hX5] at hU hfit hfit' ⊢
  obtain ⟨Φ, P, hw, hP⟩ := hwave θ' φ o' hS
  have hC := hw.hp_C_nonneg
  obtain ⟨c₁, h1, h2, hc₁⟩ := hcut Y 𝒯 hs hd z₀ φ ℓ (-(4 * X)) (-X) σ m θ' o' hℓ (by linarith) hσ hσ1 hm
    (hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) hfit'
  have hfl : slab z₀ (φ + π) (ℓ / 2 + 10) (-(4 * X)) (-X) = slab z₀ φ (ℓ / 2 + 10) X (4 * X) := slab_flip _ _ _ _ _
  obtain ⟨c₂, h3, h4, hc₂⟩ := hcut Y 𝒯 hs hd z₀ (φ + π) ℓ (-(4 * X)) (-X) σ m θ o hℓ (by linarith) hσ hσ1 hm
    (by rw [hfl]; exact hU.hp_mono (slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit)
  set E := K * (σ * ℓ + m / (-X - -(4 * X)) + 1) with hE
  have F := facing_of (Cut.mk θ' o' z₀ φ ℓ σ c₁) (Cut.mk θ o z₀ (φ + π) ℓ σ c₂) rfl rfl rfl rfl hσ1 rfl rfl rfl rfl hσ1 𝒯
  set Q₁ := Cut.mk θ' o' z₀ φ ℓ σ c₁ with hQ₁
  set Q₂ := Cut.mk θ o z₀ (φ + π) ℓ σ c₂ with hQ₂
  obtain ⟨z, n, hz, hs1⟩ := hc₁.hp_low_sum hd hw hσ hσ1
  obtain ⟨z', n', hz', hs2⟩ := hc₂.hp_low_sum hd hw hσ hσ1
  have hp1 : b * ℓ - 2 * |b| - 2 * C ≤ _ := hz.hp_frame_le (Φ := Φ) (P := P) (C := C) hw hP
  have hp2 : _ ≤ 2 * (C / tiltDist θ θ') := hz'.hp_turned_le hw hω
  have hsum := F.between_sum (Φ := Φ) (H := 4 * X) hd hC hw.bdd hU (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : Q₁.up 𝒯 ∩ Q₂.up 𝒯 ⊆ 𝒯 := fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).1
  have hex := hw.sum_bdry_le hd hsub fun T hT => (F.m1.1 (Finset.mem_inter.1 hT).1).2.1
  have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => centroid_mem_hull (hd.triple T hT).2.1
  have hexIn : Ex (Q₁.up 𝒯 ∩ Q₂.up 𝒯) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * X)) (4 * X)) := by
    refine Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hU.1 T hT ⟨_, hcen T hT, slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h5, -, h6, -⟩ := F.m1.1 hT1
    have h7 : -(4 * X) + 17 ≤ lvl z₀ φ (centroid T) ∧ lvl z₀ φ (centroid T) ≤ 4 * X - 17 :=
      F.lvl_mem (H := 4 * X) (by linarith) (by linarith) hT1 hT2 (hcen T h5)
    exact ⟨h5, mem_slab.2 ⟨h6, by linarith [h7.1], by linarith [h7.2]⟩⟩
  have q1 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs1).1
  have q2 : -(C * (4 * σ * ℓ + 2 * E)) ≤ _ := (abs_le.1 hs2).1
  have q3 := (abs_le.1 hp2).1
  have q4 := (abs_le.1 hsum).1
  have q6 : C * (15552 * (2 * (4 * X) / 8 + 1)) ≤ C * (90000 * (X + 1)) := mul_le_mul_of_nonneg_left (by linarith) hC
  refine price_numbers (E := E) hC (mul_nonneg hσ (by linarith)) (div_nonneg hm (by linarith)) (by linarith) (by positivity)
    (err_le (mul_nonneg hσ (by linarith)) hm (by linarith) (by linarith)) ?_
  have e1 : C * (1 / tiltDist θ θ') = C / tiltDist θ θ' := by ring
  have e2 : 4 * σ * ℓ = 4 * (σ * ℓ) := by ring
  rw [e2] at q1 q2
  rw [e1]
  clear_value E
  clear hs1 hs2 hp2 hsum hcut hwave
  linarith
theorem windowLower {b : ℝ} (hwave : ExistsWave b) : Zigzag.WindowLower b := by
  obtain ⟨C, h⟩ := hwave
  obtain ⟨σ₀, h0, C', h'⟩ := windowLower_of (S := fun _ _ => True) ⟨C, fun θ φ o _ => h θ o _ (norm_e _)⟩
  exact ⟨σ₀, h0, C', fun Y 𝒯 a1 a2 z₀ φ ℓ h σ m θ θ' o o' => h' Y 𝒯 a1 a2 z₀ φ ℓ h σ m θ θ' o o' trivial⟩
def RowWave (c : ℝ) : Prop := ∃ C, ∀ (θ : ℝ) (o : R2d), ∃ (Φ : R2d → R2d → ℝ) (P : R2d), Wave θ o Φ P C ∧ c ≤ inner ℝ P (e (θ + π / 2))
theorem RowWave.of {b : ℝ} (h : ExistsWave b) : RowWave b := h.imp fun _ h θ o => h θ o _ (norm_e _)
theorem fits_exact {L U V : Set R2d} {Y : Finset R2d} (h : ∀ y ∈ V, y ∈ Y ↔ y ∈ L) (hU : U ⊆ V) {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) : Fits L Y U σ m :=
  ⟨∅, ∅, by simpa, by simpa, fun y hy _ => ⟨y, (h y (hU hy.2)).1 hy.1, by simpa⟩, fun y hy _ => ⟨y, (h y (hU hy.2)).2 hy.1, by simpa⟩⟩
theorem eRim_ge (h : WallWindow) {c : ℝ} (hw : RowWave c) {τ : ℝ} (hτ : 0 < tiltDist τ 0) : c ≤ eRim τ := by
  obtain ⟨C, hw⟩ := hw
  obtain ⟨σ₀, hσ₀, C, hW⟩ := windowLower_of (b := c) (S := fun θ φ => φ = θ) ⟨C, fun θ φ o h => by rw [h]; exact hw θ o⟩
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro a ⟨o, X, hr, hX⟩
  by_contra hlt
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, c = a + d := ⟨c - a, by linarith, by ring⟩
  have ht : tiltDist τ (0 + (3 : ℤ) * (π / 3)) = tiltDist τ 0 := by rw [tiltDist_comm, tiltDist_add_int, tiltDist_comm]
  have hπ : (0 : ℝ) + (3 : ℤ) * (π / 3) = 0 + π := by push_cast; ring
  rw [hπ] at ht
  have hL := hπ ▸ unitLattice_add_int_mul 0 0 3
  have fl : ∀ z₀ l a c, slab z₀ (0 + π) l a c = slab z₀ 0 l (-c) (-a) := fun z₀ l a c => by
    have h := Price.slab_flip z₀ 0 l (-c) (-a)
    rwa [neg_neg, neg_neg] at h
  set A := 1 / tiltDist τ 0 with hA
  have hA0 : 0 < A := by positivity
  set κ := min (1 / 8) (d / (4 * (|C| + 1))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : |C| * κ ≤ d / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (d / (4 * (|C| + 1)))) (by positivity : 0 ≤ |C| + 1)
    rw [show (|C| + 1) * (d / (4 * (|C| + 1))) = d / 4 by field_simp] at h1
    linarith
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, -, hex⟩ :=
    h τ a o X hr hX (d / 4) κ (4 * κ) (100 / κ + 2 * (|C| * (A + 1) + 1) / d) (by linarith) hκ0 (by linarith)
  have hM1 : 100 ≤ κ * ℓ := by
    rw [← div_le_iff₀' hκ0]
    exact (le_add_of_nonneg_right (by positivity)).trans hM
  have hM2 : 2 * (|C| * (A + 1) + 1) ≤ d * ℓ := by
    rw [← div_le_iff₀' hd]
    exact (le_add_of_nonneg_left (by positivity)).trans hM
  have key := hW Y 𝒯 hs hD z₀ (0 + π) ℓ κ 0 0 τ (0 + π) o 0 rfl hℓ hκ0 (min_le_left _ _) hM1 le_rfl hσ₀.le le_rfl (ht ▸ hτ)
    (by rw [fl]; exact hcl.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith)))
    (by rw [fl]; exact fits_exact hlow (Price.slab_mono le_rfl (by linarith) le_rfl) le_rfl le_rfl)
    (by rw [fl, hL]; exact fits_exact hup (Price.slab_mono le_rfl (by linarith) (by linarith)) le_rfl le_rfl)
  rw [ht, fl, neg_neg, ← hA, zero_mul, zero_div] at key
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ A + 0 + 0 + κ * ℓ + 1)
  have h2 := mul_le_mul_of_nonneg_right hκC (by linarith : 0 ≤ ℓ)
  nlinarith
theorem cStarFloor_row (h : WallWindow) {b : ℝ} (hw : ExistsWave b) : CStarFloor b :=
  eRim_ge h (.of hw) (by rw [tiltDist_comm]; linarith [add_zero (π / 6) ▸ Box.Cl.tiltDist_thirty (x := 0) (by norm_num)])
end
end E99Hoop.Slim.S12
end

section -- E99Hoop.Slim.S12.Star
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S12
namespace St
theorem fits {L U V : Set R2d} {Y : Finset R2d} (h : ∀ y ∈ V, y ∈ Y ↔ y ∈ L) (hU : U ⊆ V) {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) : Fits L Y U σ m :=
  ⟨∅, ∅, by simpa, by simpa, fun y hy _ => ⟨y, (h y (hU hy.2)).1 hy.1, by simpa⟩, fun y hy _ => ⟨y, (h y (hU hy.2)).2 hy.1, by simpa⟩⟩
end St
theorem cStarFloor_of (h : WallWindow) {b : ℝ} (_ : 0 < b) (hw : ExistsWave b) : CStarFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := Zigzag.windowLower hw
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c ⟨o, X, hr, hX⟩
  by_contra hlt
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, b = c + d := ⟨b - c, by linarith, by ring⟩
  have hC := abs_nonneg C
  have ht : 0 < tiltDist 0 (π / 6) := by linarith [add_zero (π / 6) ▸ Box.Cl.tiltDist_thirty (x := 0) (by norm_num)]
  set A := 1 / tiltDist 0 (π / 6) with hA
  have hA0 : 0 < A := by positivity
  set κ := min (1 / 8) (d / (4 * (|C| + 1))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : |C| * κ ≤ d / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (d / (4 * (|C| + 1)))) (by linarith : 0 ≤ |C| + 1)
    rw [show (|C| + 1) * (d / (4 * (|C| + 1))) = d / 4 by field_simp] at h1
    linarith
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, -, hex⟩ :=
    h (π / 6) c o X hr hX (d / 4) κ (4 * κ) (100 / κ + 2 * (|C| * (A + 1) + 1) / d) (by linarith) hκ0 (by linarith)
  have hM1 : 100 ≤ κ * ℓ := by
    rw [← div_le_iff₀' hκ0]
    exact (le_add_of_nonneg_right (by positivity)).trans hM
  have hM2 : 2 * (|C| * (A + 1) + 1) ≤ d * ℓ := by
    rw [← div_le_iff₀' hd]
    exact (le_add_of_nonneg_left (by positivity)).trans hM
  have key := hW Y 𝒯 hs hD z₀ 0 ℓ κ 0 0 0 (π / 6) 0 o hℓ hκ0 (min_le_left _ _) hM1 le_rfl hσ₀.le le_rfl ht hcl
    (St.fits hup (Price.slab_mono le_rfl le_rfl (by linarith)) le_rfl le_rfl) (St.fits hlow (Price.slab_mono le_rfl (by linarith) le_rfl) le_rfl le_rfl)
  rw [← hA, zero_mul, zero_div] at key
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ A + 0 + 0 + κ * ℓ + 1)
  have h2 := mul_le_mul_of_nonneg_right hκC (by linarith : 0 ≤ ℓ)
  nlinarith
theorem eAt30_of (h : WallWindow) {b : ℝ} (hb : 0 < b) (hB : BoxPrice b) : EAt30 := by
  classical
  intro ε hε
  obtain ⟨c₁, hc₁, hB⟩ := hB
  obtain ⟨η, hη, hB⟩ := hB (1 / 100) (by norm_num) le_rfl (min ε (1 / 200)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨N₀, x₀, hx₀, hB⟩ := hB η hη le_rfl
  refine ⟨x₀, hx₀, fun x hx => le_csInf (rimCosts_nonempty _) ?_⟩
  rintro c ⟨o, X, hr, hX⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, h0, hex⟩ := h (π / 6 + x) c o X hr hX δ (1 / 100) (1 / 50) N₀ hδ (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = z₀ + !₂[-(ℓ / 2), -(ℓ / 50)] := ⟨_, rfl⟩
  have mem : ∀ {z : R2d} {y₁ y₂ : ℝ}, z ∈ boxPart a 0 ℓ y₁ y₂ ↔
      (-(ℓ / 2) ≤ pos z₀ 0 z ∧ pos z₀ 0 z < ℓ / 2) ∧ y₁ ≤ lvl z₀ 0 z + ℓ / 50 ∧ lvl z₀ 0 z + ℓ / 50 < y₂ := by
    intro z y₁ y₂
    have e1 : (inner ℝ (z - a) (e 0) : ℝ) = pos z₀ 0 z + ℓ / 2 := by simp [ha, Price.pos_eq, inner_eq]; ring
    have e2 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = lvl z₀ 0 z + ℓ / 50 := by simp [ha, Price.lvl_eq, inner_eq]; ring
    simp only [boxPart, Set.mem_ofPred_eq, e1, e2, ← and_assoc, neg_le_iff_add_nonneg, ← lt_sub_iff_add_lt, sub_half]
  have sub : ∀ {l d c y₁ y₂ : ℝ}, ℓ / 2 ≤ l → d ≤ y₁ - ℓ / 50 → y₂ - ℓ / 50 ≤ c → boxPart a 0 ℓ y₁ y₂ ⊆ slab z₀ 0 l d c := fun h1 h2 h3 z hz => by
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := mem.1 hz
    exact mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have zero : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₂ ≤ ℓ / 25 → (y₂ ≤ ℓ / 100 ∨ 3 * ℓ / 100 ≤ y₁) → exIn 𝒯 (boxPart a 0 ℓ y₁ y₂) ≤ 1 / 100 * b / 16 * ℓ := fun y₁ y₂ h1 h2 h3 => by
    refine (Finset.sum_eq_zero fun T hT => ?_).trans_le (by positivity)
    obtain ⟨hT, hc⟩ := Finset.mem_filter.1 hT
    obtain ⟨-, h6, h7⟩ := mem.1 hc
    refine h0 T hT (sub le_rfl (by linarith) (by linarith) hc) (le_abs'.2 (h3.imp (fun h => ?_) fun h => ?_)) <;> linarith
  have thick : Metric.cthickening 10 (boxPart a 0 ℓ 0 (ℓ / 25)) ⊆ slab z₀ 0 (ℓ / 2 + 10) (-(1 / 50 * ℓ) - 10) (1 / 50 * ℓ + 10) := by
    intro z hz
    have near : ∀ r > 0, |pos z₀ 0 z| ≤ ℓ / 2 + 10 + r ∧ |lvl z₀ 0 z| ≤ 1 / 50 * ℓ + 10 + r := fun r hr => by
      obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.1 (Metric.cthickening_subset_iUnion_closedBall_of_lt _ (by linarith : 0 < 10 + r) (by linarith) hz)
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := mem.1 hy
      have h8 := abs_le.1 ((abs_pos_sub_le z₀ 0 z y).trans (Metric.mem_closedBall.1 hd))
      have h9 := abs_le.1 ((abs_lvl_sub_le z₀ 0 z y).trans (Metric.mem_closedBall.1 hd))
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have h2 := abs_le.1 (le_of_forall_pos_le_add fun r hr => (near r hr).2)
    exact mem_slab.2 ⟨le_of_forall_pos_le_add fun r hr => (near r hr).1, by linarith, h2.2⟩
  have hm : 0 ≤ c₁ * (1 / 100) * η * (1 / 100) ^ 2 * ℓ ^ 2 := by positivity
  have key := hB Y 𝒯 a 0 ℓ (ℓ / 25) x hs hD hℓ hM hx
    { low := by linarith
      high := by linarith
      clean := hcl.hp_mono thick
      exTop := zero _ _ (by linarith) le_rfl (Or.inr (by linarith))
      exBot := zero _ _ le_rfl (by linarith) (Or.inl (by linarith))
      top := ⟨0, 0, by rw [tiltDist_self]; positivity, St.fits hup (sub (by linarith) (by linarith) (by linarith)) (by positivity) hm⟩
      bot := ⟨π / 6 + x, o, by rw [zero_add, tiltDist_self]; positivity, St.fits hlow (sub (by linarith) (by linarith) (by linarith)) (by positivity) hm⟩ }
  have h1 := exIn_mono (𝒯 := 𝒯) (sub (l := ℓ / 2) (d := -(1 / 50 * ℓ)) (c := 1 / 50 * ℓ) (y₁ := 0) (y₂ := ℓ / 25) le_rfl (by linarith) (by linarith))
    fun T hT hc => (hcl.1 T hT ⟨_, Price.centroid_mem_hull (hD.triple T hT).2.1, Price.slab_mono (by linarith) (by linarith) (by linarith) hc⟩).exF_nonneg
  have h2 := lt_of_mul_lt_mul_right (key.trans_le (h1.trans hex)) (by linarith)
  linarith [min_le_left ε (1 / 200)]
end E99Hoop.Slim.S12
end

section -- E99Hoop.Corner.Main
namespace E99Hoop.Corner
theorem commonCorner : CommonCorner := commonCorner_of layerExists arcLimit rebuild
theorem section1_of_oneLargeCell (h : OneLargeCell) : Section1 := section1_of_parts h commonCorner Close.hoopOfCommonCorner
end E99Hoop.Corner
end

section -- E99Hoop.Rim.Slab
namespace E99Hoop.Rim
theorem flatSlab : FlatSlab := flatSlab_of wallOfPieces
end E99Hoop.Rim
end

section -- E99Hoop.Zigzag.CopyMain
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Zigzag
namespace Cp
noncomputable section
theorem volume_mid (Q : Cut) {t : ℝ} (ht : 0 ≤ t) (hℓ : 0 ≤ Q.ℓ) : volume {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ |Q.lv z| ≤ t} = ENNReal.ofReal (2 * t * Q.ℓ) := by
  have h1 : {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ |Q.lv z| ≤ t} =
      {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ -t ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ t} := by
    ext z
    exact and_congr abs_le abs_le
  rw [h1, rect_area _ _ (by linarith) (by linarith)]
  congr 1
  ring
theorem area_split (Q : Cut) {A M S N₁ N₂ : Set R2d} {t a : ℝ} (ht : 0 ≤ t) (hℓ : 0 ≤ Q.ℓ) (ha : 0 ≤ a) (hMf : volume M ≠ ⊤) (hMc : ∀ z ∈ M, |Q.ps z| ≤ Q.ℓ / 2)
    (hS : volume S ≤ ENNReal.ofReal a) (hN₁ : volume N₁ = 0) (hN₂ : volume N₂ = 0) {f g : R2d → R2d} (hf : ∀ s, volume (f ⁻¹' s) = volume s)
    (hg : ∀ s, volume (g ⁻¹' s) = volume s)
    (h : ∀ z ∈ A, f z ∈ (M ∩ {x | Q.lv x ≤ t}) ∪ (S ∪ N₁) ∨ g z ∈ (M ∩ {x | -t ≤ Q.lv x}) ∪ (S ∪ N₂)) :
    volume.real A ≤ volume.real M + (2 * t * Q.ℓ + 2 * a) := by
  have hm : MeasurableSet {x | -t ≤ Q.lv x} := measurableSet_le measurable_const (continuous_lvl Q.z₀ Q.φ).measurable
  have h1 : volume A ≤ volume (M ∩ {x | Q.lv x ≤ t}) + ENNReal.ofReal a + (volume (M ∩ {x | -t ≤ Q.lv x}) + ENNReal.ofReal a) := by
    have h2 : A ⊆ f ⁻¹' ((M ∩ {x | Q.lv x ≤ t}) ∪ (S ∪ N₁)) ∪ g ⁻¹' ((M ∩ {x | -t ≤ Q.lv x}) ∪ (S ∪ N₂)) := fun z hz => h z hz
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [hf, hg]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_)))
      ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_)))
    · rw [hN₁, add_zero]
      exact hS
    · rw [hN₂, add_zero]
      exact hS
  have h3 : volume (M ∩ {x | Q.lv x ≤ t}) ≤ volume (M \ {x | -t ≤ Q.lv x}) + ENNReal.ofReal (2 * t * Q.ℓ) := by
    rw [← volume_mid Q ht hℓ]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro z ⟨hz, hz1⟩
    by_cases hz2 : -t ≤ Q.lv z
    · exact Or.inr ⟨hMc z hz, abs_le.2 ⟨hz2, hz1⟩⟩
    · exact Or.inl ⟨hz, hz2⟩
  have h4 := measure_inter_add_sdiff (μ := volume) M hm
  have h5 : volume A ≤ volume M + ENNReal.ofReal (2 * t * Q.ℓ + 2 * a) := by
    rw [← h4, show 2 * t * Q.ℓ + 2 * a = 2 * t * Q.ℓ + (a + a) by ring, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha ha]
    refine h1.trans ((add_le_add (add_le_add h3 le_rfl) le_rfl).trans (le_of_eq ?_))
    ring
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hMf, ENNReal.ofReal_ne_top⟩) h5
  rw [ENNReal.toReal_add hMf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h6
  exact h6
theorem volume_reg_ne_top (Q Q' : Cut) (d : R2d) : volume (reg Q Q' d) ≠ ⊤ :=
  ne_top_of_le_ne_top (Cut.volume_strip_ne_top (Q := Q) (Q.c - 10) (-Q'.c + 10)) (measure_mono Set.sdiff_subset)
theorem shift_ps (φ : ℝ) (z v : R2d) : pos 0 φ (z - v) = pos v φ z := by rw [pos, pos, sub_zero]
theorem shift_lv (φ : ℝ) (z v : R2d) : lvl 0 φ (z - v) = lvl v φ z := by rw [lvl, lvl, sub_zero]
theorem copy_numbers {K C₂ s u k ℓ' A M v ex E E' H a : ℝ} (hC : 0 ≤ C₂) (hs : 0 ≤ s) (hus : u ≤ s) (hk : k ≤ u) (hE : E ≤ |K| * (2 * u + 1))
    (hE' : E' ≤ |K| * (2 * u + 1)) (hH : H ≤ 8 * k) (h1 : A ≤ M + (ℓ' + 2 * a)) (h2 : M - v ≤ ex + C₂ * (E + E' + H + 1)) (h3 : ℓ' ≤ 24 * s) (h4 : 2 * a ≤ 8 * k + 2) : A ≤ v + (ex + (34 + C₂ * (4 * |K| + 9)) * (s + 1)) := by
  have hK := abs_nonneg K
  have h5 : E + E' + H + 1 ≤ (4 * |K| + 9) * (s + 1) := by nlinarith [mul_nonneg hK hs]
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  nlinarith
open Classical in
end
end Cp
end Zigzag
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.Zigzag
open E99Hoop.Zigzag.Cp
open Classical in
theorem E99Hoop.Zigzag.copyCount : CopyCount := by
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C₂, hC₂, hcount⟩ := IsCut.count_two
  refine ⟨1 / 4096, by norm_num, 1000, 34 + C₂ * (4 * |K| + 9), by positivity, ?_⟩
  intro Y 𝒯 φ ℓ h η τ hh hhη hη1 hℓ hL hW
  have hη : 0 < η := hh.trans_le hhη
  set k := h * ℓ with hk
  have hkη : k ≤ η * ℓ := mul_le_mul_of_nonneg_right hhη (by linarith)
  have hηℓ : η * ℓ ≤ ℓ / 4096 := by nlinarith
  have hℓb : 4096000 ≤ ℓ := by linarith
  have hs4 : 4 * h * ℓ = 4 * k := by rw [hk]; ring
  obtain ⟨θ₁, w₁, hθ₁, hfit₁⟩ := hW.up
  obtain ⟨θ₂, w₂, hθ₂, hfit₂⟩ := hW.low
  have hclean := hW.clean
  rw [hs4] at hfit₁ hfit₂ hclean
  obtain ⟨x₁, o₁, hx₁, ho₁, hL₁⟩ := Cp.recenter w₁ hθ₁
  obtain ⟨x₂, o₂, hx₂, ho₂, hL₂⟩ := Cp.recenter w₂ hθ₂
  rw [hL₁] at hfit₁
  rw [hL₂] at hfit₂
  have hm : 0 ≤ η * h * ℓ ^ 2 := by positivity
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hW.sep hW.del 0 φ ℓ (-(4 * k)) (-k) η (η * h * ℓ ^ 2) (τ + x₂) o₂ hℓ (by linarith) hη.le (by linarith) hm
    (hclean.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith))) hfit₂
  have hfl : slab 0 (φ + π) (ℓ / 2 + 10) (-(4 * k)) (-k) = slab 0 φ (ℓ / 2 + 10) k (4 * k) := Price.slab_flip _ _ _ _ _
  obtain ⟨c', hc1', hc2', hQ'⟩ := hcut Y 𝒯 hW.sep hW.del 0 (φ + π) ℓ (-(4 * k)) (-k) η (η * h * ℓ ^ 2) (0 + x₁) o₁ hℓ (by linarith) hη.le (by linarith) hm
    (by rw [hfl]; exact hclean.hp_mono (Price.slab_mono le_rfl (by linarith) (by linarith))) (by rw [hfl]; exact hfit₁)
  set E := K * (η * ℓ + η * h * ℓ ^ 2 / (-k - -(4 * k)) + 1) with hE
  have hE1 : E ≤ |K| * (2 * (η * ℓ) + 1) := by
    have h1 : η * h * ℓ ^ 2 / (-k - -(4 * k)) = η * ℓ / 3 := by
      have hk0 : 0 < k := by linarith
      rw [show η * h * ℓ ^ 2 = η * ℓ * k by rw [hk]; ring, show -k - -(4 * k) = 3 * k by ring]
      field_simp
    have h2 : 0 ≤ η * ℓ := by positivity
    rw [hE, h1]
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
  set Q := Cut.mk (τ + x₂) o₂ 0 φ ℓ η c with hQd
  set Q' := Cut.mk (0 + x₁) o₁ 0 (φ + π) ℓ η c' with hQd'
  have hf : Q.Faces Q' := ⟨rfl, rfl, rfl, rfl, show c + 20 ≤ -c' by linarith⟩
  set δ := 8 * √η with hδ
  have hsq : √η ^ 2 = η := Real.sq_sqrt hη.le
  have hsη0 : 0 ≤ √η := Real.sqrt_nonneg η
  have hsη : √η ≤ 1 / 64 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hηs : η ≤ √η := by nlinarith
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ^ 2 = 64 * η := by rw [hδ, mul_pow, hsq]; norm_num
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; linarith
  refine ⟨{p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p}, δ • e (Q'.φ + π / 2) - Q'.o, δ • e (Q.φ + π / 2) - Q.o, Finset.filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
    have h4 := h2.lv_gt (show Q.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h5 := h3.lv_gt (show Q'.σ ≤ 1 / 100 by change η ≤ _; linarith)
    rw [hf.lv] at h5
    change c - 1 / 100 < lvl 0 φ p at h4
    change c' - 1 / 100 < -lvl 0 φ p at h5
    exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  intro d hd0 hdτ hgen v ⟨p, hp, hvp⟩ ⟨q, hq, hvq⟩
  set V : Finset R2d := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q'.Above p} with hV
  have hside : Side Q τ q v V δ (4 * η) (2 * ℓ) := mkSide rfl rfl rfl ho₂ hη hη1 (by linarith) hx₂ hδ0 hδ2 hδ1 hq hvq
    fun w hw => (Finset.mem_filter.1 hw).2.2.1
  have hside' : Side Q' 0 p v V δ (4 * η) (2 * ℓ) := mkSide rfl rfl rfl ho₁ hη hη1 (by linarith) hx₁ hδ0 hδ2 hδ1 hp hvp
    fun w hw => (Finset.mem_filter.1 hw).2.2.2
  have hf' : ∀ z, Q.lv z = -Q'.lv z := fun z => by rw [hf.lv, neg_neg]
  have ht : δ + 4 * η ≤ 1 / 2 := by linarith
  have hA := area_split Q (A := badSet τ (cellD 0 d) (cellD τ d) φ ℓ k V v) (M := reg Q Q' d) (S := ends Q (4 * η) k) (N₁ := Exchange.Mv.highD Q d) (N₂ := Exchange.Mv.highD Q' d)
    (t := δ + 4 * η) (a := 2 * (4 * η * (8 * k + 2))) (f := Exchange.Blk.mo Q.o (Q.θ - τ) q) (g := Exchange.Blk.mo Q'.o (Q'.θ - 0) p) (by positivity) (by change 0 ≤ ℓ; linarith)
    (by have : 0 ≤ k := by linarith
        positivity)
    (volume_reg_ne_top Q Q' d) (fun z hz => hz.1.1) (volume_ends Q (by positivity) (by linarith)) (Exchange.Mv.volume_highD Q d) (Exchange.Mv.volume_highD Q' d)
    (Exchange.Blk.vol_mo_preimage _ _ _) (Exchange.Blk.vol_mo_preimage _ _ _) (by
      rintro z ⟨⟨h1, h2, h3⟩, h4, h5⟩
      change |pos v φ z| ≤ ℓ / 2 at h1
      change -(4 * k) ≤ lvl v φ z at h2
      change lvl v φ z ≤ 4 * k at h3
      have e1 : ∀ s : R2d, Q.lv (s - v) = lvl v φ s := fun s => shift_lv φ s v
      have e2 : ∀ s : R2d, Q'.lv (s - v) = -lvl v φ s := fun s => by rw [hf.lv, e1]
      have e3 : Q.ps (z - v) = pos v φ z := shift_ps φ z v
      rcases le_total (lvl v φ z) 0 with h6 | h6
      · refine Or.inl (hside.half hf.lv hdτ (k := k) (by linarith) (by change ℓ / 2 + 4 * k + 1 ≤ 2 * ℓ; linarith) (by change c + 20 ≤ _; linarith)
          (by change c' + 20 ≤ _; linarith) ht (by rw [e3]; exact h1) (by rw [e1]; exact h2) (by rw [e1]; exact h6) fun s hs hs1 hs2 => ?_)
        rw [e1] at hs1
        exact h5 s hs hs1 hs2
      · have h7 := hside'.half hf' hd0 (z := z) (k := k) (by linarith) (by change ℓ / 2 + 4 * k + 1 ≤ 2 * ℓ; linarith) (by change c' + 20 ≤ _; linarith)
          (by change c + 20 ≤ _; linarith) ht (by rw [hf.symm, e3]; exact h1) (by rw [e2]; linarith) (by rw [e2]; linarith) fun s hs hs1 hs2 => by
            rw [e2] at hs1
            exact h4 s hs (by linarith) hs2
        refine Or.inr ?_
        rw [reg_swap hf] at h7
        rcases h7 with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h7
        · refine Or.inl ⟨h7, ?_⟩
          rw [Set.mem_ofPred_eq, hf.lv] at h8
          rw [Set.mem_ofPred_eq]
          linarith
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [hf.symm] at h7
            exact h7
          · rwa [hf.lv, abs_neg] at h8
        · exact Or.inr (Or.inr h7))
  have hskew : Q.Skew d := far_skew hdτ Q hside.small
  have hskew' : Q'.Skew d := far_skew hd0 Q' hside'.small
  have hN := hcount Y 𝒯 Q Q' E E hW.sep hW.del hℓ hη.le (by change η ≤ _; linarith) hf hQ hQ'
    (hclean.hp_mono (by
      rintro z ⟨h1, h2, h3⟩
      change |pos 0 φ z| ≤ ℓ / 2 at h1
      change c - 10 ≤ lvl 0 φ z at h2
      change lvl 0 φ z ≤ -c' + 10 at h3
      exact mem_slab.2 ⟨by linarith, by linarith, by linarith⟩)) d hskew hskew' hgen
  have hex : ∑ T ∈ Q.up 𝒯 ∩ Q'.up 𝒯, exF T ≤ windowEx 𝒯 φ ℓ h := by
    rw [windowEx, hs4]
    have hcen : ∀ T ∈ 𝒯, centroid T ∈ hull T := fun T hT => Cut.centroid_mem (hW.del.triple T hT).2.1
    refine Price.Ex_le_exIn (fun T hT => ?_) fun T hT hTU => hclean.1 T hT ⟨_, hcen T hT, Price.slab_mono (by linarith) (by linarith) (by linarith) hTU⟩
    obtain ⟨hT1, hT2⟩ := Finset.mem_inter.1 hT
    obtain ⟨h1, h2, h3, s, hs, hsa⟩ := Cut.mem_up.1 hT1
    obtain ⟨-, -, -, s', hs', hsa'⟩ := Cut.mem_up.1 hT2
    have h4 := hsa.lv_gt (show Q.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h5 := hsa'.lv_gt (show Q'.σ ≤ 1 / 100 by change η ≤ _; linarith)
    have h6 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hs)) (hcen T h1)
    have h7 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hs')) (hcen T h1)
    have h8 := Cut.lv_sub_le (Q := Q) s (centroid T)
    have h9 := Cut.lv_sub_le (Q := Q') s' (centroid T)
    rw [hf.lv (centroid T)] at h9
    change c - 1 / 100 < _ at h4
    change c' - 1 / 100 < _ at h5
    exact ⟨h1, mem_slab.2 ⟨h3, by change _ ≤ Q.lv _; linarith, by change Q.lv _ ≤ _; linarith⟩⟩
  have hN' : volume.real (reg Q Q' d) - √3 / 2 * (V.card : ℝ) ≤ windowEx 𝒯 φ ℓ h + C₂ * (E + E + (-c' - c) + 1) := hN.trans (by
    change _ + C₂ * (E + E + (-c' - c) + 1) ≤ _
    linarith)
  refine copy_numbers (K := K) (C₂ := C₂) (s := √η * ℓ) (u := η * ℓ) (k := k) (a := 2 * (4 * η * (8 * k + 2))) hC₂ (by positivity)
    (mul_le_mul_of_nonneg_right hηs (by linarith)) hkη hE1 hE1 (by linarith) hA hN' ?_ ?_
  · change 2 * (δ + 4 * η) * ℓ ≤ _
    have h1 : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hηs (by linarith)
    have h2 : 2 * (δ + 4 * η) * ℓ = 16 * (√η * ℓ) + 8 * (η * ℓ) := by rw [hδ]; ring
    rw [h2]
    linarith
  · have h1 : 16 * η * (8 * k + 2) ≤ 1 * (8 * k + 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 2 * (2 * (4 * η * (8 * k + 2))) = 16 * η * (8 * k + 2) := by ring
    rw [h2]
    linarith
end
namespace E99Hoop
namespace Zigzag
namespace Cp
noncomputable section
open Classical in
end
end Cp
end Zigzag
end E99Hoop
end
