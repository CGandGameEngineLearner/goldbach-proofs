import Mathlib
import Conjectures.Erdos.P99.Part001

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

section -- E99Hoop.Lattice.Grid
open Real
namespace E99Hoop.Lat
noncomputable section
abbrev G := ℤ × ℤ
def E : Fin 3 → G := ![(1, 0), (0, 1), (-1, -1)]
@[simp] theorem E_zero : E 0 = (1, 0) := rfl
@[simp] theorem E_one : E 1 = (0, 1) := rfl
@[simp] theorem E_two : E 2 = (-1, -1) := rfl
theorem E_sum : E 0 + E 1 + E 2 = 0 := by decide
def hN (n : G) : ℤ := max |2 * n.1 - n.2| (max |2 * n.2 - n.1| |n.1 + n.2|)
theorem hN_le {n : G} {r : ℤ} : hN n ≤ r ↔ |2 * n.1 - n.2| ≤ r ∧ |2 * n.2 - n.1| ≤ r ∧ |n.1 + n.2| ≤ r := by
  rw [hN, max_le_iff, max_le_iff]
theorem hN_nonneg (n : G) : 0 ≤ hN n := (abs_nonneg _).trans (le_max_left _ _)
theorem hN_add (n h : G) : hN (n + h) ≤ hN n + hN h := by
  obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
  obtain ⟨b1, b2, b3⟩ := hN_le.1 (le_refl (hN h))
  rw [hN_le]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [abs_le] at *
  rw [abs_le] at *
  rw [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
theorem hN_neg (n : G) : hN (-n) = hN n := by
  simp only [hN, Prod.fst_neg, Prod.snd_neg]
  rw [show 2 * -n.1 - -n.2 = -(2 * n.1 - n.2) by ring, show 2 * -n.2 - -n.1 = -(2 * n.2 - n.1) by ring,
    show -n.1 + -n.2 = -(n.1 + n.2) by ring, abs_neg, abs_neg, abs_neg]
theorem hN_zsmul_E (t : ℤ) (j : Fin 3) : hN (t • E j) = 2 * |t| := by
  have h2 : |2 * t| = 2 * |t| := by rw [abs_mul, abs_two]
  have h0 := abs_nonneg t
  fin_cases j <;> simp [hN, h2, abs_neg]
  · linarith
  · linarith
  · rw [show -(2 * t) + t = -t by ring, show -t + -t = -(2 * t) by ring, abs_neg, abs_neg, h2]
    simp
    linarith
theorem hN_smul_E (t : ℕ) (j : Fin 3) : hN (t • E j) = 2 * t := by
  rw [← natCast_zsmul, hN_zsmul_E, Nat.abs_cast]
def HX (r : ℝ) : Finset G := ((Finset.Icc (-⌊r⌋) ⌊r⌋) ×ˢ (Finset.Icc (-⌊r⌋) ⌊r⌋)).filter fun n => (hN n : ℝ) ≤ r
theorem mem_HX {r : ℝ} {n : G} : n ∈ HX r ↔ (hN n : ℝ) ≤ r := by
  rw [HX, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : hN n ≤ ⌊r⌋ := Int.le_floor.2 h
  obtain ⟨a1, a2, a3⟩ := hN_le.1 h1
  rw [abs_le] at a1 a2 a3
  have h0 := (hN_nonneg n).trans h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
theorem HX_mono {r s : ℝ} (h : r ≤ s) : HX r ⊆ HX s := fun _ hn => mem_HX.2 ((mem_HX.1 hn).trans h)
theorem add_mem_HX {r s : ℝ} {n h : G} (hn : n ∈ HX r) (hh : (hN h : ℝ) ≤ s) : n + h ∈ HX (r + s) := by
  rw [mem_HX] at *
  have : (hN (n + h) : ℝ) ≤ hN n + hN h := by exact_mod_cast hN_add n h
  linarith
theorem add_smul_E_mem {r : ℝ} {n : G} (hn : n ∈ HX r) (t : ℕ) (j : Fin 3) : n + t • E j ∈ HX (r + 2 * t) := add_mem_HX hn (by rw [hN_smul_E]; push_cast; exact le_rfl)
theorem HX_coord {r : ℝ} {n : G} (hn : n ∈ HX r) : |(n.1 : ℝ)| ≤ 2 * r / 3 ∧ |(n.2 : ℝ)| ≤ 2 * r / 3 := by
  rw [mem_HX] at hn
  obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
  have a1' : |2 * (n.1 : ℝ) - n.2| ≤ r := le_trans (by exact_mod_cast a1) hn
  have a2' : |2 * (n.2 : ℝ) - n.1| ≤ r := le_trans (by exact_mod_cast a2) hn
  have a3' : |(n.1 : ℝ) + n.2| ≤ r := le_trans (by exact_mod_cast a3) hn
  simp only [abs_le] at *
  exact ⟨⟨by linarith [a1'.1, a3'.1], by linarith [a1'.2, a3'.2]⟩, by linarith [a2'.1, a3'.1], by linarith [a2'.2, a3'.2]⟩
theorem mem_HX_iff {r : ℝ} {n : G} :
    n ∈ HX r ↔ |2 * (n.1 : ℝ) - n.2| ≤ r ∧ |2 * (n.2 : ℝ) - n.1| ≤ r ∧ |(n.1 : ℝ) + n.2| ≤ r := by
  rw [mem_HX]
  constructor
  · intro hn
    obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
    exact ⟨le_trans (by exact_mod_cast a1) hn, le_trans (by exact_mod_cast a2) hn, le_trans (by exact_mod_cast a3) hn⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hN]
    push_cast
    exact max_le h1 (max_le h2 h3)
theorem HX_between {r : ℝ} {n : G} {j : Fin 3} {s t : ℤ} (hn : n ∈ HX r) (ht : n + t • E j ∈ HX r) (h0 : 0 ≤ s) (h1 : s ≤ t) :
    n + s • E j ∈ HX r := by
  rw [mem_HX_iff] at *
  have h0' : (0 : ℝ) ≤ s := by exact_mod_cast h0
  have h1' : (s : ℝ) ≤ t := by exact_mod_cast h1
  obtain ⟨a1, a2, a3⟩ := hn
  obtain ⟨b1, b2, b3⟩ := ht
  fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, E_zero, E_one, E_two, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one, mul_zero, mul_neg,
      Int.cast_add, Int.cast_neg, Int.cast_zero, abs_le] at * <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
theorem card_HX_le {r : ℝ} (hr : 1 ≤ r) : ((HX r).card : ℝ) ≤ 6 * r ^ 2 := by
  set k : ℤ := ⌊2 * r / 3⌋ with hk
  have hsub : HX r ⊆ Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k := by
    intro n hn
    obtain ⟨h1, h2⟩ := HX_coord hn
    have h1' : |n.1| ≤ k := Int.le_floor.2 (by exact_mod_cast h1)
    have h2' : |n.2| ≤ k := Int.le_floor.2 (by exact_mod_cast h2)
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.1 h1', abs_le.1 h2'⟩
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : ((k + 1 - -k).toNat : ℝ) = 2 * k + 1 := by
    have : ((k + 1 - -k).toNat : ℤ) = 2 * k + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h3 : ((HX r).card : ℝ) ≤ (2 * k + 1) * (2 * k + 1) := by
    rw [← h2]
    exact_mod_cast h1
  have h4 : (k : ℝ) ≤ 2 * r / 3 := Int.floor_le _
  have h5 : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  nlinarith
theorem le_card_HX {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / 4 ≤ ((HX r).card : ℝ) := by
  set k : ℤ := ⌊r / 2⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have hk1 : (k : ℝ) ≤ r / 2 := Int.floor_le _
  have hk2 : r / 2 < k + 1 := Int.lt_floor_add_one _
  have hsub : Finset.Icc 0 k ×ˢ Finset.Icc 0 k ⊆ HX r := by
    intro n hn
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hn
    have a1' : (0 : ℝ) ≤ n.1 := by exact_mod_cast a1
    have a2' : (n.1 : ℝ) ≤ k := by exact_mod_cast a2
    have b1' : (0 : ℝ) ≤ n.2 := by exact_mod_cast b1
    have b2' : (n.2 : ℝ) ≤ k := by exact_mod_cast b2
    rw [mem_HX_iff, abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : ((k + 1 - 0).toNat : ℝ) = k + 1 := by
    have : ((k + 1 - 0).toNat : ℤ) = k + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h3 : ((k : ℝ) + 1) * (k + 1) ≤ ((HX r).card : ℝ) := by
    rw [← h2]
    exact_mod_cast h1
  nlinarith
theorem sum_shift_le {r s : ℝ} (f : G → ℝ) (hf : ∀ n, 0 ≤ f n) (h : G) (hs : r + hN h ≤ s) : ∑ n ∈ HX r, f (n + h) ≤ ∑ n ∈ HX s, f n := by
  rw [← Finset.sum_image (s := HX r) (g := fun n => n + h) (f := f) (fun _ _ _ _ hab => add_right_cancel hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
  exact HX_mono hs (add_mem_HX hm le_rfl)
def ph (δ : ℝ) (k : Fin 3) : ℝ := 2 * π * (2 / √3) * (Real.cos (δ + 2 * π * (k.val : ℝ) / 3) - Real.cos (2 * π * (k.val : ℝ) / 3))
def zt (δ : ℝ) (k : Fin 3) : ℂ := Complex.exp (Complex.I * (ph δ k : ℝ))
theorem norm_zt (δ : ℝ) (k : Fin 3) : ‖zt δ k‖ = 1 := by
  rw [zt, mul_comm, Complex.norm_exp_ofReal_mul_I]
def chiBump : ContDiffBump (0 : ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
def chi (δ : ℝ) : ℝ := chiBump δ
theorem chi_nonneg (δ : ℝ) : 0 ≤ chi δ := chiBump.nonneg
theorem chi_le_one (δ : ℝ) : chi δ ≤ 1 := chiBump.le_one
theorem chi_eq_one {δ : ℝ} (h : |δ| ≤ 1 / 6) : chi δ = 1 :=
  chiBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)
theorem chi_eq_zero {δ : ℝ} (h : 1 / 3 ≤ |δ|) : chi δ = 0 :=
  chiBump.zero_of_le_dist (by rw [dist_zero_right]; exact h)
theorem abs_lt_of_chi_ne {δ : ℝ} (h : chi δ ≠ 0) : |δ| < 1 / 3 := by
  by_contra h1
  exact h (chi_eq_zero (not_lt.1 h1))
theorem contDiff_chi : ContDiff ℝ 2 chi := chiBump.contDiff
theorem exists_lipschitz_chi : ∃ K : NNReal, LipschitzWith K chi :=
  ContDiff.lipschitzWith_of_hasCompactSupport (n := 2) chiBump.hasCompactSupport contDiff_chi (by norm_num)
structure WaveData (D : ℝ) (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ) : Prop where
  tilt : ∀ n, |δ n| ≤ 1
  unit : ∀ i n, ‖u i n‖ = 1
  prod : ∀ n, u 0 n * u 1 n * u 2 n = 1
  nonneg : ∀ n, 0 ≤ μ n
  step : ∀ n ∈ HX D, ∀ j, n + E j ∈ HX D → (chi (δ n) = 0 ∧ chi (δ (n + E j)) = 0) ∨
    (|δ (n + E j) - δ n| ≤ μ n ∧ ∀ i, ‖u i (n + E j) - zt (δ n) (i - j) * u i n‖ ≤ μ n)
def wv (δ : G → ℝ) (u : Fin 3 → G → ℂ) (i : Fin 3) (n : G) : ℂ := (chi (δ n) : ℂ) * u i n
def ell (i : Fin 3) (n : G) : ℤ := ![n.2, -n.1, n.1 - n.2] i
def plane (l : ℝ) (c : Fin 3 → ℂ) (i : Fin 3) (n : G) : ℂ := c i * Complex.exp (Complex.I * ((l * ell i n : ℝ) : ℂ))
def ShiftLE (a : G → ℂ) (r : ℝ) (j : Fin 3) (t : ℕ) (K : ℝ) : Prop :=
  ∑ n ∈ (HX r).filter (fun n => n + t • E j ∈ HX r), ‖a (n + t • E j) - a n‖ ≤ K
end
end E99Hoop.Lat
end

section -- E99Hoop.Limit.Extract
open scoped Topology
open Real Filter
namespace E99Hoop.Limit
def Near (R : ℕ → ℝ) (d d' : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C
theorem Near.refl (R d : ℕ → ℝ) : Near R d d := ⟨0, Eventually.of_forall fun n => by simp⟩
theorem Near.symm {R d d' : ℕ → ℝ} (h : Near R d d') : Near R d' d := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, h.mono fun n hn => by rwa [tiltDist_comm]⟩
theorem Near.trans {R d d' d'' : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 ≤ R n) (h : Near R d d') (h' : Near R d' d'') : Near R d d'' := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hR, h, h'] with n h0 h1 h2
  have := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) (d' n) (d'' n)) h0
  linarith
theorem Near.not_tendsto {R d d' : ℕ → ℝ} (h : Near R d d') : ¬ Tendsto (fun n => R n * tiltDist (d n) (d' n)) atTop atTop := by
  obtain ⟨C, h⟩ := h
  intro ht
  obtain ⟨n, h1, h2⟩ := (h.and (ht.eventually_gt_atTop C)).exists
  linarith
theorem exists_extraction {Q : Type*} [Countable Q] (R : ℕ → ℝ) (d : Q → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ q, ∃ θ : ℝ, Tendsto (fun n => tiltDist (d q (φ n)) θ) atTop (𝓝 0)) ∧
      ∀ q q', Near (R ∘ φ) (d q ∘ φ) (d q' ∘ φ) ∨ Tendsto (fun n => R (φ n) * tiltDist (d q (φ n)) (d q' (φ n))) atTop atTop := by
  have : Fact (0 < π / 3) := ⟨by positivity⟩
  let x : ℕ → (Q → AddCircle (π / 3)) × (Q × Q → ENNReal) := fun n =>
    (fun q => (d q n : AddCircle (π / 3)), fun q => ENNReal.ofReal (R n * tiltDist (d q.1 n) (d q.2 n)))
  obtain ⟨⟨a, b⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq x
  rw [nhds_prod_eq] at hlim
  have h1 := tendsto_pi_nhds.1 (tendsto_fst.comp hlim)
  have h2 := tendsto_pi_nhds.1 (tendsto_snd.comp hlim)
  refine ⟨φ, hφ, fun q => ?_, fun q q' => ?_⟩
  · obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (a q)
    refine ⟨θ, ?_⟩
    have h3 : Tendsto (fun n => ((d q (φ n) : ℝ) : AddCircle (π / 3))) atTop (𝓝 ((θ : ℝ) : AddCircle (π / 3))) := by
      have := h1 q
      rwa [← hθ] at this
    have h4 := (h3.sub_const ((θ : ℝ) : AddCircle (π / 3))).norm
    rw [sub_self, norm_zero] at h4
    exact h4
  · have h3 : Tendsto (fun n => ENNReal.ofReal (R (φ n) * tiltDist (d q (φ n)) (d q' (φ n)))) atTop (𝓝 (b (q, q'))) := h2 (q, q')
    by_cases hb : b (q, q') = ⊤
    · right
      rw [hb] at h3
      exact ENNReal.tendsto_ofReal_nhds_top.1 h3
    · left
      refine ⟨(b (q, q')).toReal + 1, ?_⟩
      have h4 : b (q, q') < ENNReal.ofReal ((b (q, q')).toReal + 1) := by
        rw [ENNReal.lt_ofReal_iff_toReal_lt hb]
        linarith
      filter_upwards [h3.eventually_lt_const h4] with n hn
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hn).le
end E99Hoop.Limit
end

section -- E99Hoop.Limit.Weak
open scoped EuclideanGeometry Topology
open Filter MeasureTheory
namespace E99Hoop.Limit
noncomputable section
def cut (x : R2d) : ℝ := max 0 (min 1 (4 - ‖x‖))
theorem continuous_cut : Continuous cut := by
  unfold cut
  fun_prop
theorem cut_nonneg (x : R2d) : 0 ≤ cut x := le_max_left _ _
theorem cut_le_one (x : R2d) : cut x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cut_eq_one {x : R2d} (h : ‖x‖ ≤ 3) : cut x = 1 := by
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]
theorem cut_eq_zero {x : R2d} (h : 4 ≤ ‖x‖) : cut x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
def farPt : R2d := (10 : ℝ) • e 0
theorem cut_farPt : cut farPt = 0 := cut_eq_zero (by rw [farPt, norm_smul, norm_e]; norm_num)
def filled {β : Type*} (s : Finset β) (c : β → ℝ) (p : β → R2d) (K : ℝ) : Measure R2d :=
  ∑ t ∈ s, ENNReal.ofReal (c t / K) • Measure.dirac (p t) + ENNReal.ofReal (1 - (∑ t ∈ s, c t) / K) • Measure.dirac farPt
theorem filled_univ {β : Type*} {s : Finset β} {c : β → ℝ} {p : β → R2d} {K : ℝ} (hK : 0 < K) (hc : ∀ t ∈ s, 0 ≤ c t)
    (hs : ∑ t ∈ s, c t ≤ K) : filled s c p K Set.univ = 1 := by
  have h1 : ∀ t ∈ s, 0 ≤ c t / K := fun t ht => div_nonneg (hc t ht) hK.le
  have h2 : (∑ t ∈ s, c t) / K ≤ 1 := (div_le_one hK).2 hs
  simp only [filled, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg h1, ← Finset.sum_div, ← ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg hc) hK.le) (by linarith)]
  simp
theorem integral_filled {β : Type*} {s : Finset β} {c : β → ℝ} {p : β → R2d} {K : ℝ} (hK : 0 < K) (hc : ∀ t ∈ s, 0 ≤ c t)
    {g : R2d → ℝ} (hg : g farPt = 0) : ∫ x, g x ∂(filled s c p K) = K⁻¹ * ∑ t ∈ s, c t * g (p t) := by
  have hi : ∀ (a : ℝ) (y : R2d), Integrable g (ENNReal.ofReal a • Measure.dirac y) := fun a y =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [filled, integral_add_measure (integrable_finsetSum_measure.2 fun t _ => hi _ _) (hi _ _),
    integral_finsetSum_measure fun t _ => hi _ _]
  simp only [integral_smul_measure, integral_dirac, hg, mul_zero, add_zero, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (hc t ht) hK.le)]
  ring
theorem exists_weak_limit {β : Type*} (s : ℕ → Finset β) (c : ℕ → β → ℝ) (p : ℕ → β → R2d) {K : ℝ} (hc : ∀ n, ∀ t ∈ s n, 0 ≤ c n t)
    (hs : ∀ n, ∑ t ∈ s n, c n t ≤ K) (hp : ∀ᶠ n in atTop, ∀ t ∈ s n, ‖p n t‖ ≤ 3) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure R2d, IsFiniteMeasure μ ∧ ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∑ t ∈ s (φ n), c (φ n) t * f (p (φ n) t)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ n, ∑ t ∈ s n, c n t ≤ M :=
    ⟨max K 1, lt_max_of_lt_right one_pos, fun n => (hs n).trans (le_max_left _ _)⟩
  let P : ℕ → ProbabilityMeasure R2d := fun n => ⟨filled (s n) (c n) (p n) M, ⟨filled_univ hM0 (hc n) (hM n)⟩⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hp
  let B : Set R2d := Metric.closedBall 0 10
  have hB : IsCompact B := isCompact_closedBall _ _
  let T : Set (ProbabilityMeasure R2d) := {ν | ∀ _ : ℕ, ν Bᶜ ≤ (0 : NNReal)}
  have hT : IsCompact T := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ => 0) (K := fun _ => B)
    tendsto_const_nhds (fun _ => hB) (Or.inr monotone_const)
  have hPT : ∀ n, P (n + n₀) ∈ T := by
    intro n _
    have hBm : MeasurableSet Bᶜ := Metric.isClosed_closedBall.measurableSet.compl
    have h0 : (P (n + n₀) : Measure R2d) Bᶜ = 0 := by
      change filled (s (n + n₀)) (c (n + n₀)) (p (n + n₀)) M Bᶜ = 0
      have h1 : farPt ∉ Bᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_closedBall, dist_zero_right, farPt, norm_smul, norm_e]
        norm_num
      simp only [filled, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hBm, Set.indicator_of_notMem h1, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun t ht => ?_
      have h2 : p (n + n₀) t ∉ Bᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_closedBall, dist_zero_right]
        linarith [hn₀ (n + n₀) (Nat.le_add_left _ _) t ht]
      rw [Measure.dirac_apply' _ hBm, Set.indicator_of_notMem h2, mul_zero]
    have h3 : P (n + n₀) Bᶜ = 0 := by
      change ((P (n + n₀) : Measure R2d) Bᶜ).toNNReal = 0
      rw [h0]
      rfl
    exact h3.le
  obtain ⟨Q, -, ψ, hψ, hlim⟩ := hT.isSeqCompact hPT
  have hlim' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  let χ : R2d → NNReal := fun x => ⟨cut x, cut_nonneg x⟩
  have hχ : Measurable χ := (continuous_cut.subtype_mk _).measurable
  have hχ1 : ∀ x, (χ x : ENNReal) ≤ 1 := fun x => by exact_mod_cast (show χ x ≤ 1 from cut_le_one x)
  have hfin : IsFiniteMeasure ((Q : Measure R2d).withDensity fun x => (χ x : ENNReal)) :=
    isFiniteMeasure_withDensity ((lintegral_mono hχ1).trans_lt (by simp)).ne
  refine ⟨fun n => ψ n + n₀, fun a b h => Nat.add_lt_add_right (hψ h) _, ENNReal.ofReal M • (Q : Measure R2d).withDensity fun x => (χ x : ENNReal),
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, fun f hf hfc => ?_⟩
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  let g : BoundedContinuousFunction R2d ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => cut x * f x) (continuous_cut.mul hf) C
    (fun x => by
      rw [norm_mul, Real.norm_of_nonneg (cut_nonneg x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le_one x)).trans (hC x))
  have h1 := (hlim' g).const_mul M
  have h2 : M * ∫ x, g x ∂(Q : Measure R2d) = ∫ x, f x ∂(ENNReal.ofReal M • (Q : Measure R2d).withDensity fun x => (χ x : ENNReal)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hM0.le, integral_withDensity_eq_integral_smul hχ, smul_eq_mul]
    rfl
  rw [← h2]
  refine h1.congr fun n => ?_
  change M * ∫ x, cut x * f x ∂(filled (s (ψ n + n₀)) (c (ψ n + n₀)) (p (ψ n + n₀)) M) = _
  rw [integral_filled (g := fun x => cut x * f x) hM0 (hc _) (by simp [cut_farPt]), mul_inv_cancel_left₀ hM0.ne']
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [cut_eq_one (hn₀ _ (Nat.le_add_left _ _) t ht), one_mul]
end
end E99Hoop.Limit
end

section -- E99Hoop.Wave.Cot
open Real
namespace E99Hoop
noncomputable section
def cot3 (t : ℝ) : ℝ := 3 * (Real.cos (3 * t) / Real.sin (3 * t))
theorem tiltDist_le_pi_div_six (α β : ℝ) : tiltDist α β ≤ π / 6 := by
  have h := AddCircle.norm_le_half_period (π / 3) (x := ((α - β : ℝ) : AddCircle (π / 3))) (by positivity)
  rw [abs_of_pos (by positivity)] at h
  rw [tiltDist]
  linarith
theorem tiltDist_sub (α β γ : ℝ) : tiltDist (α - γ) (β - γ) = tiltDist α β := by
  rw [tiltDist, tiltDist, sub_sub_sub_cancel_right]
theorem tiltDist_sub_zero (α β : ℝ) : tiltDist (α - β) 0 = tiltDist α β := by
  rw [tiltDist, tiltDist, sub_zero]
theorem tiltDist_add_int_left (α β : ℝ) (k : ℤ) : tiltDist (α + k * (π / 3)) β = tiltDist α β := by
  rw [tiltDist, tiltDist, show α + k * (π / 3) - β = (α - β) + k • (π / 3) by rw [zsmul_eq_mul]; ring, AddCircle.coe_add,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
theorem exists_near (t : ℝ) : ∃ n : ℤ, |t - n * (π / 3)| = tiltDist t 0 := by
  refine ⟨round ((π / 3)⁻¹ * t), ?_⟩
  rw [tiltDist, sub_zero, AddCircle.norm_eq]
theorem mul_cos_le_sin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : y * Real.cos y ≤ Real.sin y := by
  rcases h1.eq_or_lt with h | h
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.le_tan h0 h
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this
theorem abs_sin_cos_near (t : ℝ) :
    |Real.sin (3 * t)| = Real.sin (3 * tiltDist t 0) ∧ |Real.cos (3 * t)| = Real.cos (3 * tiltDist t 0) := by
  obtain ⟨n, hn⟩ := exists_near t
  have h6 := tiltDist_le_pi_div_six t 0
  have h0 := tiltDist_nonneg t 0
  have hpi := Real.pi_pos
  have e1 : 3 * t = 3 * (t - n * (π / 3)) + n * π := by ring
  have hsgn : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have e3 : 3 * tiltDist t 0 = |3 * (t - n * (π / 3))| := by rw [abs_mul, hn, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have p1 : 0 ≤ Real.sin (3 * tiltDist t 0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : 0 ≤ Real.cos (3 * tiltDist t 0) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  constructor
  · rw [← abs_of_nonneg p1, e1, Real.sin_add_int_mul_pi, abs_mul, hsgn, one_mul, e3]
    rcases abs_choice (3 * (t - n * (π / 3))) with h | h <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  · rw [← abs_of_nonneg p2, e1, Real.cos_add_int_mul_pi, abs_mul, hsgn, one_mul, e3, Real.cos_abs]
theorem sin_three_ne_zero {t : ℝ} (h : 0 < tiltDist t 0) : Real.sin (3 * t) ≠ 0 := by
  have h6 := tiltDist_le_pi_div_six t 0
  have hpi := Real.pi_pos
  have : 0 < Real.sin (3 * tiltDist t 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [← (abs_sin_cos_near t).1] at this
  exact abs_pos.1 this
theorem abs_cot3_le {t : ℝ} (h : 0 < tiltDist t 0) : |cot3 t| ≤ 1 / tiltDist t 0 := by
  have h6 := tiltDist_le_pi_div_six t 0
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (3 * tiltDist t 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := mul_cos_le_sin (y := 3 * tiltDist t 0) (by linarith) (by linarith)
  rw [cot3, abs_mul, abs_div, (abs_sin_cos_near t).1, (abs_sin_cos_near t).2, abs_of_pos (by norm_num : (0 : ℝ) < 3), ← mul_div_assoc,
    div_le_div_iff₀ hs h]
  linarith
theorem abs_cot3_le' {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : |cot3 t| ≤ 1 / ζ :=
  (abs_cot3_le (hζ.trans_le h)).trans (one_div_le_one_div_of_le hζ h)
theorem cot3_anti {s t : ℝ} (hst : s ≤ t) (hs : Real.sin (3 * s) ≠ 0) (ht : Real.sin (3 * t) ≠ 0)
    (hf : ⌊3 * s / π⌋ = ⌊3 * t / π⌋) : cot3 t ≤ cot3 s := by
  have hpi := Real.pi_pos
  have a1 := Int.floor_le (3 * s / π)
  have a2 := Int.lt_floor_add_one (3 * s / π)
  have b1 := Int.floor_le (3 * t / π)
  have b2 := Int.lt_floor_add_one (3 * t / π)
  rw [← hf] at b1 b2
  generalize ⌊3 * s / π⌋ = n at *
  rw [le_div_iff₀ hpi] at a1 b1
  rw [div_lt_iff₀ hpi] at a2 b2
  have q1 : 0 ≤ Real.sin (3 * s - n * π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q2 : 0 ≤ Real.sin (3 * t - n * π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q3 : 0 ≤ Real.sin (3 * t - 3 * s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsgn : ((-1 : ℝ)) ^ n * (-1) ^ n = 1 := by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  have q4 : 0 ≤ Real.sin (3 * s) * Real.sin (3 * t) := by
    have h := mul_nonneg q1 q2
    rw [Real.sin_sub_int_mul_pi, Real.sin_sub_int_mul_pi] at h
    calc 0 ≤ _ := h
      _ = ((-1 : ℝ)) ^ n * (-1) ^ n * (Real.sin (3 * s) * Real.sin (3 * t)) := by ring
      _ = _ := by rw [hsgn, one_mul]
  have key : cot3 s - cot3 t = 3 * (Real.sin (3 * t - 3 * s) / (Real.sin (3 * s) * Real.sin (3 * t))) := by
    rw [cot3, cot3, Real.sin_sub]
    field_simp
  have := div_nonneg q3 q4
  linarith
def cotG (ζ t : ℝ) : ℝ := -cot3 t + 4 / ζ * ⌊3 * t / π⌋
theorem abs_cot3_sub_le {ζ s t : ℝ} (hζ : 0 < ζ) (hs : ζ ≤ tiltDist s 0) (ht : ζ ≤ tiltDist t 0) (hst : s ≤ t) :
    |cot3 t - cot3 s| ≤ cotG ζ t - cotG ζ s := by
  have b1 := abs_le.1 (abs_cot3_le' hζ hs)
  have b2 := abs_le.1 (abs_cot3_le' hζ ht)
  have hfl : ⌊3 * s / π⌋ ≤ ⌊3 * t / π⌋ := Int.floor_mono (by gcongr)
  have hz : 0 < 4 / ζ := by positivity
  have e4 : 4 / ζ = 4 * (1 / ζ) := by ring
  rw [cotG, cotG]
  rcases hfl.eq_or_lt with h | h
  · have := cot3_anti hst (sin_three_ne_zero (hζ.trans_le hs)) (sin_three_ne_zero (hζ.trans_le ht)) h
    rw [abs_of_nonpos (by linarith), h]
    linarith
  · have h1 : ((⌊3 * s / π⌋ : ℤ) : ℝ) + 1 ≤ ⌊3 * t / π⌋ := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 hz.le
    rw [abs_le]
    constructor <;> linarith
theorem cotG_sub_le {ζ s t : ℝ} (hζ : 0 < ζ) (hs : ζ ≤ tiltDist s 0) (ht : ζ ≤ tiltDist t 0) (hst : t ≤ s + 2 * π) :
    cotG ζ t - cotG ζ s ≤ 26 / ζ := by
  have b1 := abs_le.1 (abs_cot3_le' hζ hs)
  have b2 := abs_le.1 (abs_cot3_le' hζ ht)
  have hpi := Real.pi_pos
  have hfl : ⌊3 * t / π⌋ ≤ ⌊3 * s / π⌋ + 6 := by
    rw [← Int.floor_add_ofNat]
    apply Int.floor_mono
    rw [div_add' _ _ _ hpi.ne']
    gcongr
    linarith
  have h1 : ((⌊3 * t / π⌋ : ℤ) : ℝ) ≤ ⌊3 * s / π⌋ + 6 := by exact_mod_cast hfl
  have hz : 0 < 4 / ζ := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hz.le
  have e4 : 4 / ζ = 4 * (1 / ζ) := by ring
  have e26 : 26 / ζ = 26 * (1 / ζ) := by ring
  rw [cotG, cotG, e26]
  rw [e4] at h2 ⊢
  linarith
theorem sum_abs_cot3_sub_le {ζ : ℝ} (hζ : 0 < ζ) (t : ℕ → ℝ) (n : ℕ) (hmono : ∀ j < n, t j ≤ t (j + 1))
    (hturn : t n ≤ t 0 + 2 * π) (hd : ∀ j ≤ n, ζ ≤ tiltDist (t j) 0) :
    ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)| ≤ 26 / ζ := by
  calc ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)|
      ≤ ∑ j ∈ Finset.range n, (cotG ζ (t (j + 1)) - cotG ζ (t j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        exact abs_cot3_sub_le hζ (hd j hj.le) (hd (j + 1) hj) (hmono j hj)
    _ = cotG ζ (t n) - cotG ζ (t 0) := Finset.sum_range_sub (fun j => cotG ζ (t j)) n
    _ ≤ 26 / ζ := cotG_sub_le hζ (hd 0 (Nat.zero_le _)) (hd n le_rfl) hturn
theorem abel_eq (a E : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a j * (E (j + 1) - E j) =
      a n * E (n + 1) - a 0 * E 0 - ∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => (a (j + 1) - a j) * E (j + 1))]
    ring
theorem norm_abel_le (a E : ℕ → ℂ) (hE : ∀ j, ‖E j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range (n + 1), a j * (E (j + 1) - E j)‖ ≤
      ‖a 0‖ + ‖a n‖ + ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ := by
  have hm : ∀ (x : ℂ) j, ‖x * E j‖ ≤ ‖x‖ := fun x j => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hE j)
  rw [abel_eq]
  have h1 := norm_sub_le (a n * E (n + 1) - a 0 * E 0) (∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1))
  have h2 := norm_sub_le (a n * E (n + 1)) (a 0 * E 0)
  have h3 : ‖∑ j ∈ Finset.range n, (a (j + 1) - a j) * E (j + 1)‖ ≤ ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hm _ _)
  linarith [hm (a n) (n + 1), hm (a 0) 0]
theorem norm_abel_weight_le (a E : ℕ → ℂ) (hE : ∀ j, ‖E j‖ ≤ 1) (ψ : ℕ → ℝ) (n : ℕ) {A V : ℝ} (hA : ∀ j ≤ n, ‖a j‖ ≤ A)
    (hV : ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ ≤ V) :
    ‖∑ j ∈ Finset.range (n + 1), (ψ j * a j) * (E (j + 1) - E j)‖ ≤
      (3 * A + V) * (|ψ 0| + ∑ j ∈ Finset.range n, |ψ (j + 1) - ψ j|) := by
  set M := |ψ 0| + ∑ j ∈ Finset.range n, |ψ (j + 1) - ψ j| with hM
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hψ : ∀ j ≤ n, |ψ j| ≤ M := by
    intro j hj
    have h1 : ψ j = ψ 0 + ∑ i ∈ Finset.range j, (ψ (i + 1) - ψ i) := by rw [Finset.sum_range_sub]; ring
    have h2 : ∑ i ∈ Finset.range j, |ψ (i + 1) - ψ i| ≤ ∑ i ∈ Finset.range n, |ψ (i + 1) - ψ i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ => abs_nonneg _
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans h2))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψ 0 (Nat.zero_le _))
  have hb : ∀ j ≤ n, ‖(ψ j : ℂ) * a j‖ ≤ M * A := by
    intro j hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hψ j hj) (hA j hj) (norm_nonneg _) hM0
  have hv : ∑ j ∈ Finset.range n, ‖(ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j‖ ≤ M * V + M * A := by
    have h1 : ∀ j ∈ Finset.range n, ‖(ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j‖ ≤
        M * ‖a (j + 1) - a j‖ + |ψ (j + 1) - ψ j| * A := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have e1 : (ψ (j + 1) : ℂ) * a (j + 1) - ψ j * a j =
          (ψ (j + 1) : ℂ) * (a (j + 1) - a j) + ((ψ (j + 1) - ψ j : ℝ) : ℂ) * a j := by push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ (j + 1) hj) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hA j hj.le) (abs_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hV hM0) (mul_le_mul_of_nonneg_right ?_ hA0)
    rw [hM]
    linarith [abs_nonneg (ψ 0)]
  have h := norm_abel_le (fun j => (ψ j : ℂ) * a j) E hE n
  have h0 := hb 0 (Nat.zero_le _)
  have hn := hb n le_rfl
  calc _ ≤ _ := h
    _ ≤ M * A + M * A + (M * V + M * A) := add_le_add (add_le_add h0 hn) hv
    _ = _ := by ring
end
end E99Hoop
end

section -- E99Hoop.Wave.Kernel
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem mul_sinc (x : ℝ) : x * sinc x = Real.sin x := by
  by_cases h : x = 0
  · simp [h]
  · rw [sinc_of_ne_zero h]
    field_simp
theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  by_cases h : x = 0
  · subst h
    rw [sinc_eq_dslope]
    obtain ⟨p, hp⟩ := (analyticAt_sin (x := (0 : ℝ)))
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun y : ℝ => Real.sin y / y) x := analyticAt_sin.div analyticAt_id h
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact (sinc_of_ne_zero hy).symm
theorem contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  contDiff_iff_contDiffAt.2 fun x => (analyticAt_sinc x).contDiffAt
def rowTerm (n h c s : ℝ) : ℝ :=
  c * (π * h * Real.cos (π * n * c) * sinc (π * h * s) +
    Real.cos (π * h * s) * (s / 2) * (π * n) * Real.cos (π * n) * (sinc (π * n * (1 + c)) - sinc (π * n * (1 - c))))
theorem sin_pi_int (m : ℤ) : Real.sin (π * m) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi m
theorem cos_pi_int_sq (m : ℤ) : Real.cos (π * m) ^ 2 = 1 := by
  have := Real.sin_sq_add_cos_sq (π * m)
  rw [sin_pi_int] at this
  linarith
theorem rowTerm_mul (m : ℤ) (h c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    s * rowTerm m h c s = c * Real.sin (π * (m * c + h * s)) := by
  have h1 := mul_sinc (π * h * s)
  have h2 := mul_sinc (π * m * (1 + c))
  have h3 := mul_sinc (π * m * (1 - c))
  have e2 : Real.sin (π * m * (1 + c)) = Real.cos (π * m) * Real.sin (π * m * c) := by
    rw [mul_add, mul_one, Real.sin_add, sin_pi_int]; ring
  have e3 : Real.sin (π * m * (1 - c)) = -(Real.cos (π * m) * Real.sin (π * m * c)) := by
    rw [mul_sub, mul_one, Real.sin_sub, sin_pi_int]; ring
  rw [e2] at h2
  rw [e3] at h3
  have h4 := cos_pi_int_sq m
  have h5 : π * (m * c + h * s) = π * m * c + π * h * s := by ring
  rw [h5, Real.sin_add, rowTerm]
  have hs2 : s * s = (1 - c) * (1 + c) := by linarith [hcs, sq s, sq c]
  linear_combination c * Real.cos (π * m * c) * h1 + c * Real.cos (π * h * s) * Real.cos (π * m) * (1 - c) / 2 * h2 -
    c * Real.cos (π * h * s) * Real.cos (π * m) * (1 + c) / 2 * h3 + c * Real.cos (π * h * s) * Real.sin (π * m * c) * h4 +
    c * Real.cos (π * h * s) * (π * m) * Real.cos (π * m) * (sinc (π * m * (1 + c)) - sinc (π * m * (1 - c))) / 2 * hs2
theorem rowTerm_eq (m : ℤ) (h c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    rowTerm m h c s = c / s * Real.sin (π * (m * c + h * s)) := by
  have := rowTerm_mul m h c s hcs
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  linarith
theorem rowTerm_zero (n h c : ℝ) : rowTerm n h c 0 = c * (π * h * Real.cos (π * n * c)) := by
  simp [rowTerm]
def polK (k u : R2d) : ℝ :=
  rowTerm (inner ℝ k (e 0)) (inner ℝ k (J (e 0))) (inner ℝ u (e 0)) (inner ℝ u (J (e 0))) +
  rowTerm (inner ℝ k (e (π / 3))) (inner ℝ k (J (e (π / 3)))) (inner ℝ u (e (π / 3))) (inner ℝ u (J (e (π / 3)))) +
  rowTerm (inner ℝ k (e (π / 3 + π / 3))) (inner ℝ k (J (e (π / 3 + π / 3)))) (inner ℝ u (e (π / 3 + π / 3)))
    (inner ℝ u (J (e (π / 3 + π / 3))))
theorem inner_frame (k u : R2d) (a : ℝ) :
    inner ℝ k (e a) * inner ℝ u (e a) + inner ℝ k (J (e a)) * inner ℝ u (J (e a)) = inner ℝ k u := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (k 0 * u 0 + k 1 * u 1) * Real.sin_sq_add_cos_sq a
theorem inner_frame_J (k u : R2d) (a : ℝ) :
    inner ℝ k (J (e a)) * inner ℝ u (e a) - inner ℝ k (e a) * inner ℝ u (J (e a)) = inner ℝ k (J u) := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (k 1 * u 0 - k 0 * u 1) * Real.sin_sq_add_cos_sq a
theorem inner_e_J_e (t a : ℝ) : inner ℝ (e t) (J (e a)) = Real.sin (t - a) := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.sin_sub]
  ring
theorem sin_three_mul_eq (t : ℝ) :
    Real.sin (3 * t) = 4 * (Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3))) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq t
  rw [Real.sin_three_mul, ← sub_sub, Real.sin_sub (t - π / 3), sub_zero, Real.cos_sub t, Real.sin_sub t, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  linear_combination (-3 * Real.sin t) * h -
    (Real.cos t ^ 2 * Real.sin t - Real.sin t ^ 2 * (Real.sin t - √3 * Real.cos t) / 2) * h3
theorem cos_three_mul_eq (t : ℝ) :
    3 * Real.cos (3 * t) = 4 * (Real.cos (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) +
      Real.cos (t - π / 3) * Real.sin (t - 0) * Real.sin (t - (π / 3 + π / 3)) +
      Real.cos (t - (π / 3 + π / 3)) * Real.sin (t - 0) * Real.sin (t - π / 3)) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq t
  rw [Real.cos_three_mul, ← sub_sub, Real.sin_sub (t - π / 3), Real.cos_sub (t - π / 3), sub_zero, Real.cos_sub t, Real.sin_sub t,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  linear_combination (9 * Real.cos t) * h -
    (Real.cos t ^ 3 - 2 * Real.cos t * Real.sin t ^ 2 - Real.cos t * Real.sin t * (Real.sin t - √3 * Real.cos t) -
      Real.sin t ^ 2 * (Real.cos t + √3 * Real.sin t) / 2) * h3
theorem rowTerm_e {k : R2d} {a : ℝ} (hk : ∃ m : ℤ, inner ℝ k (e a) = m) {t : ℝ} (hs : Real.sin (t - a) ≠ 0) :
    rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (e t) (e a)) (inner ℝ (e t) (J (e a))) =
      Real.cos (t - a) / Real.sin (t - a) * Real.sin (π * inner ℝ k (e t)) := by
  obtain ⟨m, hm⟩ := hk
  rw [← inner_frame k (e t) a, hm, inner_e_e, inner_e_J_e, rowTerm_eq _ _ _ _ (Real.cos_sq_add_sin_sq _) hs]
theorem rowTerm_e_zero (k : R2d) {a t : ℝ} (hs : Real.sin (t - a) = 0) :
    rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (e t) (e a)) (inner ℝ (e t) (J (e a))) =
      Real.cos (π * inner ℝ k (e t)) * (π * inner ℝ k (J (e t))) := by
  rw [← inner_frame k (e t) a, ← inner_frame_J k (e t) a, inner_e_e, inner_e_J_e, hs, rowTerm_zero]
  ring_nf
theorem sin_pi_inner_of_zero {k : R2d} {a : ℝ} (hk : ∃ m : ℤ, inner ℝ k (e a) = m) {t : ℝ} (hs : Real.sin (t - a) = 0) :
    Real.sin (π * inner ℝ k (e t)) = 0 := by
  obtain ⟨m, hm⟩ := hk
  rw [← inner_frame k (e t) a, hm, inner_e_e, inner_e_J_e, hs, mul_zero, add_zero]
  have h : Real.cos (t - a) = 1 ∨ Real.cos (t - a) = -1 := by
    have := Real.sin_sq_add_cos_sq (t - a)
    rw [hs] at this
    have h2 : (Real.cos (t - a) - 1) * (Real.cos (t - a) + 1) = 0 := by linarith [sq (Real.cos (t - a))]
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases h with h | h
  · rw [h, mul_one, sin_pi_int]
  · rw [h, show π * ((m : ℝ) * -1) = -(π * m) by ring, Real.sin_neg, sin_pi_int, neg_zero]
theorem dual_int {k : R2d} (hk : k ∈ dualLat 0) :
    (∃ m : ℤ, inner ℝ k (e 0) = m) ∧ (∃ m : ℤ, inner ℝ k (e (π / 3)) = m) ∧ ∃ m : ℤ, inner ℝ k (e (π / 3 + π / 3)) = m := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mem_dualLat.1 hk _ (e_mem_latVec 0 0)
  · simpa using mem_dualLat.1 hk _ (e_mem_latVec 0 1)
  · have := mem_dualLat.1 hk _ (e_mem_latVec 0 2)
    rwa [show (0 : ℝ) + ((2 : ℤ) : ℝ) * (π / 3) = π / 3 + π / 3 by push_cast; ring] at this
theorem polK_e {k : R2d} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) ≠ 0) :
    polK k (e t) = 3 * (Real.cos (3 * t) / Real.sin (3 * t)) * Real.sin (π * inner ℝ k (e t)) := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hc := cos_three_mul_eq t
  have hS := sin_three_mul_eq t
  have s0 : Real.sin (t - 0) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  have s1 : Real.sin (t - π / 3) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  rw [polK, rowTerm_e h0 s0, rowTerm_e h1 s1, rowTerm_e h2 s2, ← mul_div_assoc, hc, hS]
  generalize Real.sin (t - 0) = a0 at *
  generalize Real.sin (t - π / 3) = a1 at *
  generalize Real.sin (t - (π / 3 + π / 3)) = a2 at *
  field_simp
theorem polK_row {k : R2d} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    polK k (e t) = Real.cos (π * inner ℝ k (e t)) * (π * inner ℝ k (J (e t))) := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hc := cos_three_mul_eq t
  have hS := sin_three_mul_eq t
  have hc0 : Real.cos (3 * t) ≠ 0 := by
    intro h
    have := Real.sin_sq_add_cos_sq (3 * t)
    rw [h, ht] at this
    norm_num at this
  rw [ht] at hS
  have hp : Real.sin (t - 0) = 0 ∨ Real.sin (t - π / 3) = 0 ∨ Real.sin (t - (π / 3 + π / 3)) = 0 := by
    have : Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hp with h | h | h
  · have s1 : Real.sin (t - π / 3) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h1 s1, rowTerm_e h2 s2, sin_pi_inner_of_zero h0 h]
    ring
  · have s1 : Real.sin (t - 0) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h0 s1, rowTerm_e h2 s2, sin_pi_inner_of_zero h1 h]
    ring
  · have s1 : Real.sin (t - 0) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - π / 3) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h0 s1, rowTerm_e h1 s2, sin_pi_inner_of_zero h2 h]
    ring
theorem sin_pi_inner_row {k : R2d} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    Real.sin (π * inner ℝ k (e t)) = 0 := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hS := sin_three_mul_eq t
  rw [ht] at hS
  have : Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sin_pi_inner_of_zero h0 h
    · exact sin_pi_inner_of_zero h1 h
  · exact sin_pi_inner_of_zero h2 h
theorem rowTerm_neg (n h c s : ℝ) : rowTerm n h (-c) (-s) = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, Real.cos_neg, sinc_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring
theorem polK_neg (k u : R2d) : polK k (-u) = -polK k u := by
  simp only [polK, inner_neg_left, rowTerm_neg]
  ring
theorem contDiff_rowTerm (n h : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun x : ℝ × ℝ => rowTerm n h x.1 x.2 := by
  unfold rowTerm
  have hs : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => sinc (f x) := fun hf => contDiff_sinc.comp hf
  have hc : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => Real.cos (f x) := fun hf => Real.contDiff_cos.comp hf
  have h1 : ContDiff ℝ m (fun x : ℝ × ℝ => x.1) := contDiff_fst
  have h2 : ContDiff ℝ m (fun x : ℝ × ℝ => x.2) := contDiff_snd
  have k : ∀ a : ℝ, ContDiff ℝ m (fun _ : ℝ × ℝ => a) := fun a => contDiff_const
  exact h1.mul ((((k _).mul (hc ((k _).mul h1))).mul (hs ((k _).mul h2))).add
    (((((hc ((k _).mul h2)).mul (h2.div_const 2)).mul (k _)).mul (k _)).mul
      ((hs ((k _).mul ((k _).add h1))).sub (hs ((k _).mul ((k _).sub h1))))))
theorem contDiff_polK (k : R2d) {m : WithTop ℕ∞} : ContDiff ℝ m (polK k) := by
  have h : ∀ (n h : ℝ) (a b : R2d), ContDiff ℝ m fun u : R2d => rowTerm n h (inner ℝ u a) (inner ℝ u b) := fun n h a b => by
    unfold rowTerm
    have hs : ∀ {f : R2d → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => sinc (f x) := fun hf => contDiff_sinc.comp hf
    have hc : ∀ {f : R2d → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => Real.cos (f x) := fun hf => Real.contDiff_cos.comp hf
    have h1 : ContDiff ℝ m (fun u : R2d => inner ℝ u a) := contDiff_id.inner ℝ contDiff_const
    have h2 : ContDiff ℝ m (fun u : R2d => inner ℝ u b) := contDiff_id.inner ℝ contDiff_const
    have kc : ∀ c : ℝ, ContDiff ℝ m (fun _ : R2d => c) := fun c => contDiff_const
    exact h1.mul ((((kc _).mul (hc ((kc _).mul h1))).mul (hs ((kc _).mul h2))).add
      (((((hc ((kc _).mul h2)).mul (h2.div_const 2)).mul (kc _)).mul (kc _)).mul
        ((hs ((kc _).mul ((kc _).add h1))).sub (hs ((kc _).mul ((kc _).sub h1))))))
  unfold polK
  exact (((h (inner ℝ k (e 0)) (inner ℝ k (J (e 0))) (e 0) (J (e 0))).add
    (h (inner ℝ k (e (π / 3))) (inner ℝ k (J (e (π / 3)))) (e (π / 3)) (J (e (π / 3))))).add
    (h (inner ℝ k (e (π / 3 + π / 3))) (inner ℝ k (J (e (π / 3 + π / 3)))) (e (π / 3 + π / 3)) (J (e (π / 3 + π / 3)))))
end
end E99Hoop
end

section -- E99Hoop.Zigzag.ReduceCone
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Zigzag
noncomputable section
namespace Rd
theorem drop_one {m : ℕ} {lam g φ : Fin m → ℝ} {ν : Fin m → R2d} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) (hg : ∀ i, lam i = 0 → g i = 0)
    (h0 : ∑ i, g i • ν i = 0) (h1 : 0 ≤ ∑ i, g i * φ i) (h2 : ∃ i, g i ≠ 0) :
    ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧ ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧
      (Finset.univ.filter fun i => lam' i ≠ 0).card < (Finset.univ.filter fun i => lam i ≠ 0).card := by
  classical
  have h3 : ∃ i, 0 < g i := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := h2
    have h4 : ∑ i, g i * φ i < ∑ _i : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hφ i).le)
        ⟨j, Finset.mem_univ j, mul_neg_of_neg_of_pos (lt_of_le_of_ne (h j) hj) (hφ j)⟩
    rw [Finset.sum_const_zero] at h4
    linarith
  obtain ⟨j₀, hj₀⟩ := h3
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < g i) (fun i => lam i / g i) ⟨j₀, by simp [hj₀]⟩
  have hgk : 0 < g k := (Finset.mem_filter.1 hk).2
  obtain ⟨t, ht⟩ : ∃ t, t = lam k / g k := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (hl k) hgk.le
  refine ⟨fun i => lam i - t * g i, fun i => ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt (g i) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos ht0 h
      have := hl i
      simp only
      linarith
    · have h4 := hmin i (by simp [h])
      rw [← ht, le_div_iff₀ h] at h4
      simp only
      linarith
  · have h4 : ∀ i, (lam i - t * g i) • ν i = lam i • ν i - t • (g i • ν i) := fun i => by module
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h0, smul_zero, sub_zero]
  · have h4 : ∀ i, (lam i - t * g i) * φ i = lam i * φ i - t * (g i * φ i) := fun i => by ring
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := mul_nonneg ht0 h1
    linarith
  · refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h4 => hi.2 ?_⟩
      show lam i - t * g i = 0
      rw [h4, hg i h4, mul_zero, sub_zero]
    · have h4 : k ∈ Finset.univ.filter fun i => lam i ≠ 0 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ k, fun h5 => hgk.ne' (hg k h5)⟩
      have h5 := (Finset.mem_filter.1 (h h4)).2
      refine h5 ?_
      show lam k - t * g k = 0
      rw [ht, div_mul_cancel₀ _ hgk.ne', sub_self]
theorem exists_indep {m : ℕ} {lam φ : Fin m → ℝ} {ν : Fin m → R2d} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) :
    ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧ ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧
      LinearIndepOn ℝ ν ((Finset.univ.filter fun i => lam' i ≠ 0 : Finset (Fin m)) : Set (Fin m)) := by
  classical
  let P : ℕ → Prop := fun k => ∃ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∑ i, lam' i • ν i = ∑ i, lam i • ν i ∧
    ∑ i, lam' i * φ i ≤ ∑ i, lam i * φ i ∧ (Finset.univ.filter fun i => lam' i ≠ 0).card = k
  have hP : ∃ k, P k := ⟨_, lam, hl, rfl, le_rfl, rfl⟩
  obtain ⟨lam', h1, h2, h3, h4⟩ := Nat.find_spec hP
  refine ⟨lam', h1, h2, h3, ?_⟩
  by_contra hdep
  rw [linearIndepOn_finset_iff] at hdep
  push Not at hdep
  obtain ⟨f, hf, j, hj, hfj⟩ := hdep
  obtain ⟨g, hg, hg0, hg1, hg2⟩ : ∃ g : Fin m → ℝ, (∀ i, lam' i = 0 → g i = 0) ∧ ∑ i, g i • ν i = 0 ∧ 0 ≤ ∑ i, g i * φ i ∧ ∃ i, g i ≠ 0 := by
    let g₀ : Fin m → ℝ := fun i => if lam' i ≠ 0 then f i else 0
    have k0 : ∀ i, lam' i = 0 → g₀ i = 0 := fun i hi => by simp [g₀, hi]
    have k1 : ∑ i, g₀ i • ν i = 0 := by
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : lam' i = 0 <;> simp [g₀, hi]
    have k2 : g₀ j ≠ 0 := by
      have h5 := (Finset.mem_filter.1 hj).2
      simpa [g₀, h5] using hfj
    rcases le_total 0 (∑ i, g₀ i * φ i) with h | h
    · exact ⟨g₀, k0, k1, h, j, k2⟩
    · refine ⟨fun i => -g₀ i, fun i hi => by simp [k0 i hi], ?_, ?_, j, neg_ne_zero.2 k2⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, k1, neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
  obtain ⟨lam'', q1, q2, q3, q4⟩ := drop_one h1 hφ hg hg0 hg1 hg2
  exact Nat.find_min hP (h4 ▸ q4) ⟨lam'', q1, q2.trans h2, q3.trans h3, rfl⟩
theorem cross_ne_of_indep {m : ℕ} {ν : Fin m → R2d} {i j : Fin m} (hij : i ≠ j) (hi : ‖ν i‖ = 1)
    (h : LinearIndepOn ℝ ν (({i, j} : Finset (Fin m)) : Set (Fin m))) : cross (ν i) (ν j) ≠ 0 := by
  classical
  intro h0
  rw [linearIndepOn_finset_iff] at h
  have h1 : ν i 0 ^ 2 + ν i 1 ^ 2 = 1 := by rw [← norm_sq_eq, hi, one_pow]
  have h2 := h (fun k => if k = j then 1 else -(ν i 0 * ν j 0 + ν i 1 * ν j 1)) ?_ j (by simp)
  · simp at h2
  · rw [Finset.sum_pair hij, if_neg hij, if_pos rfl]
    rw [cross] at h0
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linear_combination -(ν i 1) * h0 - ν j 0 * h1
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linear_combination (ν i 0) * h0 - ν j 1 * h1
theorem two_terms {m : ℕ} {lam φ : Fin m → ℝ} {ν : Fin m → R2d} (hl : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 < φ i) (hν : ∀ i, ‖ν i‖ = 1)
    (hs : ∑ i, lam i • ν i = e (π / 2)) :
    (∃ i, ν i = e (π / 2) ∧ φ i ≤ ∑ i, lam i * φ i) ∨
      ∃ (i j : Fin m) (a b : ℝ), 0 < a ∧ 0 < b ∧ cross (ν i) (ν j) ≠ 0 ∧ a • ν i + b • ν j = e (π / 2) ∧ a * φ i + b * φ j ≤ ∑ i, lam i * φ i := by
  classical
  obtain ⟨lam', h1, h2, h3, h4⟩ := exists_indep (ν := ν) hl hφ
  rw [hs] at h2
  obtain ⟨s, hs'⟩ : ∃ s, s = Finset.univ.filter fun i => lam' i ≠ 0 := ⟨_, rfl⟩
  rw [← hs'] at h4
  have hpos : ∀ i ∈ s, 0 < lam' i := fun i hi => lt_of_le_of_ne (h1 i) (by rw [hs'] at hi; exact (Finset.mem_filter.1 hi).2.symm)
  have hout : ∀ i, i ∉ s → lam' i = 0 := fun i hi => by
    by_contra h5
    exact hi (by rw [hs']; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h5⟩)
  have k1 : ∑ i ∈ s, lam' i • ν i = e (π / 2) := by
    rw [← h2]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hout i hi, zero_smul]
  have k2 : ∑ i ∈ s, lam' i * φ i ≤ ∑ i, lam i * φ i := by
    refine le_trans (le_of_eq ?_) h3
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hout i hi, zero_mul]
  have hcard : s.card ≤ 2 := by
    have h5 := LinearIndependent.fintype_card_le_finrank h4
    simpa using h5
  have hcard0 : s.card ≠ 0 := by
    intro h5
    rw [Finset.card_eq_zero.1 h5, Finset.sum_empty] at k1
    have h6 := norm_e (π / 2)
    rw [← k1, norm_zero] at h6
    exact zero_ne_one h6
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h5 | h5
  · left
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h5
    rw [Finset.sum_singleton] at k1 k2
    have h6 : lam' i = 1 := by
      have h7 := norm_e (π / 2)
      rwa [← k1, norm_smul, hν i, mul_one, Real.norm_of_nonneg (h1 i)] at h7
    rw [h6, one_smul] at k1
    rw [h6, one_mul] at k2
    exact ⟨i, k1, k2⟩
  · right
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h5
    rw [Finset.sum_pair hij] at k1 k2
    exact ⟨i, j, lam' i, lam' j, hpos i (by simp), hpos j (by simp), cross_ne_of_indep hij (hν i) h4, k1, k2⟩
theorem cramer (u v w : R2d) : cross v w • u = cross u w • v + cross v u • w := by
  apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
theorem one_plane {A c p q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hA0 : 0 ≤ A) (hA : A ≤ ε) (hc : 1 - ε ≤ c) (hp : p ≤ -(7 / 10)) (hq : 0 ≤ q) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₁ ≤ 1 + 2 * ε ∧ l₂ ≤ 4 * ε ∧ l₁ * A + l₂ * p = 0 ∧ l₁ * c + l₂ * q = 1 := by
  obtain ⟨P, hP⟩ : ∃ P, P = -p := ⟨_, rfl⟩
  have hP1 : 7 / 10 ≤ P := by linarith
  have h1 : (1 - ε) * P ≤ c * P := mul_le_mul_of_nonneg_right hc (by linarith)
  have h2 : 0 ≤ A * q := mul_nonneg hA0 hq
  obtain ⟨D, hD⟩ : ∃ D, D = c * P + A * q := ⟨_, rfl⟩
  have h3 : (1 - ε) * P ≤ D := by linarith
  have h4 : 63 / 100 ≤ (1 - ε) * P := by nlinarith
  have hD0 : 0 < D := by linarith
  refine ⟨P / D, A / D, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hD0]
    have h5 : (1 + 2 * ε) * ((1 - ε) * P) ≤ (1 + 2 * ε) * D := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : 0 ≤ ε * (1 - 2 * ε) * P := by
      have : 0 ≤ 1 - 2 * ε := by linarith
      positivity
    linarith
  · rw [div_le_iff₀ hD0]
    nlinarith
  · field_simp
    rw [hP]
    ring
  · field_simp
    rw [hD]
    ring
end Rd
end
end Zigzag
end E99Hoop
end

section -- Erdos99Lean.CertK47
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def certK47Coords : List (ℤ × ℤ) := [
  (-2, 5), (-2, 6), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (0, 0),
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, -1),
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
  (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
  (2, 8), (2, 9), (2, 10), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3),
  (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, -4), (4, -3), (4, -2),
  (4, -1), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8),
  (4, 9), (5, -5), (5, -4), (5, -3), (5, -2), (5, -1), (5, 0), (5, 1), (5, 2), (5, 3),
  (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (6, -5), (6, -4), (6, -3), (6, -2),
  (6, -1), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8),
  (6, 9), (7, -6), (7, -5), (7, -4), (7, -3), (7, -2), (7, -1), (7, 0), (7, 1), (7, 2),
  (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (8, -6), (8, -5), (8, -4), (8, -3),
  (8, -2), (8, -1), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7),
  (8, 8), (9, -7), (9, -6), (9, -5), (9, -4), (9, -3), (9, -2), (9, -1), (9, 0), (9, 1),
  (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (10, -7), (10, -6), (10, -5), (10, -4),
  (10, -3), (10, -2), (10, -1), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6),
  (11, -7), (11, -6), (11, -5), (11, -4), (11, -3), (11, -2), (11, -1), (11, 0), (11, 1), (11, 2),
  (11, 3), (11, 4), (11, 5), (11, 6), (12, -7), (12, -6), (12, -5), (12, -4), (12, -3), (12, -2),
  (12, -1), (12, 0), (12, 1), (12, 2), (12, 3), (12, 4), (13, -7), (13, -6), (13, -5), (13, -4),
  (13, -3), (13, -2), (13, -1), (13, 0), (13, 1), (13, 2), (13, 3), (14, -6), (14, -5), (14, -4),
  (14, -3), (14, -2), (14, -1), (14, 0), (14, 1), (15, -5), (15, -4), (15, -3), (15, -2), (15, -1)]
def latNorm (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) * (p.2 - q.2)
def certK47DiamCheck : Bool :=
  certK47Coords.all (fun p => certK47Coords.all (fun q => decide (latNorm p q ≤ 223)))
def pairwiseNeB : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: l => l.all (fun q => decide (p ≠ q)) && pairwiseNeB l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certK47DiamCheck_eq_true : certK47DiamCheck = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certK47_pairwiseNeB : pairwiseNeB certK47Coords = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certK47Coords_length : certK47Coords.length = 210 := by decide
theorem nodup_of_pairwiseNeB (l : List (ℤ × ℤ)) (h : pairwiseNeB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    simp only [pairwiseNeB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.2 ⟨fun hp => h.1 p hp rfl, ih h.2⟩
noncomputable def latPt (p : ℤ × ℤ) : R2d :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]
theorem latPt_apply_zero (p : ℤ × ℤ) : latPt p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := rfl
theorem latPt_apply_one (p : ℤ × ℤ) : latPt p 1 = (p.2 : ℝ) * (Real.sqrt 3 / 2) := rfl
theorem dist_latPt_sq (p q : ℤ × ℤ) :
    dist (latPt p) (latPt q) ^ 2 = ((latNorm p q : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [latPt_apply_zero, latPt_apply_one, Real.dist_eq, sq_abs]
  unfold latNorm
  push_cast
  linear_combination (((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 / 4) * h3
theorem dist_latPt (p q : ℤ × ℤ) :
    dist (latPt p) (latPt q) = Real.sqrt ((latNorm p q : ℤ) : ℝ) := by
  rw [← dist_latPt_sq, Real.sqrt_sq dist_nonneg]
theorem latNorm_pos (p q : ℤ × ℤ) (h : p ≠ q) : 0 < latNorm p q := by
  unfold latNorm
  have hne : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact h (Prod.ext (sub_eq_zero.1 hcon.1) (sub_eq_zero.1 hcon.2))
  rcases hne with hx | hy
  · nlinarith [sq_nonneg (p.1 - q.1 + 2 * (p.2 - q.2)), mul_self_pos.2 hx]
  · nlinarith [sq_nonneg (2 * (p.1 - q.1) + (p.2 - q.2)), mul_self_pos.2 hy]
theorem one_le_dist_latPt (p q : ℤ × ℤ) (h : p ≠ q) : 1 ≤ dist (latPt p) (latPt q) := by
  rw [dist_latPt, Real.one_le_sqrt]
  have h1 : (1 : ℤ) ≤ latNorm p q := by
    have h0 := latNorm_pos p q h
    omega
  exact_mod_cast h1
theorem latPt_injective : Function.Injective latPt := by
  intro p q h
  by_contra hne
  have h1 := one_le_dist_latPt p q hne
  rw [h, dist_self] at h1
  linarith
noncomputable def certK47 : Finset R2d :=
  certK47Coords.toFinset.map ⟨latPt, latPt_injective⟩
theorem mem_certK47 (x : R2d) : x ∈ certK47 ↔ ∃ p ∈ certK47Coords, latPt p = x := by
  unfold certK47
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.2 hp, rfl⟩
theorem certK47_card : certK47.card = 210 := by
  unfold certK47
  rw [Finset.card_map,
    List.toFinset_card_of_nodup (nodup_of_pairwiseNeB _ certK47_pairwiseNeB)]
  exact certK47Coords_length
theorem certK47_hasMinDist1 : Erdos99.HasMinDist1 certK47 := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨p, _, rfl⟩ := (mem_certK47 x).1 hx
    obtain ⟨q, _, rfl⟩ := (mem_certK47 y).1 hy
    have hpq : p ≠ q := fun h => hxy (by rw [h])
    exact one_le_dist_latPt p q hpq
  · have h00 : ((0, 0) : ℤ × ℤ) ∈ certK47Coords := by decide
    have h01 : ((0, 1) : ℤ × ℤ) ∈ certK47Coords := by decide
    refine ⟨latPt (0, 0), (mem_certK47 _).2 ⟨(0, 0), h00, rfl⟩,
      latPt (0, 1), (mem_certK47 _).2 ⟨(0, 1), h01, rfl⟩, ?_⟩
    have h : latNorm (0, 0) (0, 1) = 1 := by decide
    rw [dist_latPt, h, Int.cast_one, Real.sqrt_one]
theorem latNorm_le_of_mem (p q : ℤ × ℤ) (hp : p ∈ certK47Coords) (hq : q ∈ certK47Coords) :
    latNorm p q ≤ 223 := by
  have h := certK47DiamCheck_eq_true
  unfold certK47DiamCheck at h
  rw [List.all_eq_true] at h
  have h1 := h p hp
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 q hq)
theorem certK47_diam_le : Metric.diam (certK47 : Set R2d) ≤ Real.sqrt 223 := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := (mem_certK47 x).1 (Finset.mem_coe.1 hx)
  obtain ⟨q, hq, rfl⟩ := (mem_certK47 y).1 (Finset.mem_coe.1 hy)
  rw [dist_latPt]
  apply Real.sqrt_le_sqrt
  have h := latNorm_le_of_mem p q hp hq
  exact_mod_cast h
theorem sqrt_223_lt_D47 : Real.sqrt 223 < 1 / (2 * Real.sin (Real.pi / 94)) := by
  have hpos : 0 < Real.pi / 94 := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / 94) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 94) < Real.pi / 94 := Real.sin_lt hpos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h1 : Real.sqrt 223 < 47 / 3.1416 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (47 : ℝ) / 3.1416 < 47 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
  have h3 : 47 / Real.pi ≤ 1 / (2 * Real.sin (Real.pi / 94)) := by
    rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
    nlinarith
  linarith
theorem certK47_diam_lt :
    Metric.diam (certK47 : Set R2d) < 1 / (2 * Real.sin (Real.pi / 94)) :=
  lt_of_le_of_lt certK47_diam_le sqrt_223_lt_D47
theorem exists_certK47 :
    ∃ A : Finset R2d, A.card = 210 ∧ Erdos99.HasMinDist1 A ∧
      Metric.diam (A : Set R2d) < 1 / (2 * Real.sin (Real.pi / 94)) :=
  ⟨certK47, certK47_card, certK47_hasMinDist1, certK47_diam_lt⟩
theorem not_isOptimal_of_D47_le_diam (A : Finset R2d)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set R2d)) :
    ¬ IsOptimal 210 A := by
  intro hA
  have h1 := ((isOptimal_iff 210 A).1 hA).2.2 certK47 certK47_card certK47_hasMinDist1
  linarith [certK47_diam_lt]
theorem not_isMinOn_of_D47_le_diam (A : Finset R2d) (hcard : A.card = 210)
    (hmin : Erdos99.HasMinDist1 A)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set R2d)) :
    ¬ IsMinOn (fun B : Finset R2d => Metric.diam (B : Set R2d))
      {B : Finset R2d | B.card = 210 ∧ Erdos99.HasMinDist1 B} A :=
  fun hA => not_isOptimal_of_D47_le_diam A h ⟨hcard, hmin, hA⟩
theorem exists_certK47_of_le_210 (n : ℕ) (h2 : 2 ≤ n) (h210 : n ≤ 210) :
    ∃ A : Finset R2d, A.card = n ∧ Erdos99.HasMinDist1 A ∧
      Metric.diam (A : Set R2d) < 1 / (2 * Real.sin (Real.pi / 94)) := by
  have h00 : ((0, 0) : ℤ × ℤ) ∈ certK47Coords := by decide
  have h01 : ((0, 1) : ℤ × ℤ) ∈ certK47Coords := by decide
  have hm0 : latPt (0, 0) ∈ certK47 := (mem_certK47 _).2 ⟨(0, 0), h00, rfl⟩
  have hm1 : latPt (0, 1) ∈ certK47 := (mem_certK47 _).2 ⟨(0, 1), h01, rfl⟩
  have hne : latPt (0, 0) ≠ latPt (0, 1) := by
    intro h
    have h1 : ((0, 0) : ℤ × ℤ) = (0, 1) := latPt_injective h
    exact absurd h1 (by decide)
  have hsub : ({latPt (0, 0), latPt (0, 1)} : Finset R2d) ⊆ certK47 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]
      exact hm0
    · rw [Finset.mem_singleton.1 h]
      exact hm1
  have hcard2 : ({latPt (0, 0), latPt (0, 1)} : Finset R2d).card = 2 :=
    Finset.card_pair_eq_two_iff.2 hne
  have hlo : ({latPt (0, 0), latPt (0, 1)} : Finset R2d).card ≤ n := by
    rw [hcard2]
    exact h2
  have hhi : n ≤ certK47.card := by
    rw [certK47_card]
    exact h210
  obtain ⟨A, hsA, hAs, hA⟩ := Finset.exists_subsuperset_card_eq hsub hlo hhi
  refine ⟨A, hA, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact certK47_hasMinDist1.1 x (hAs hx) y (hAs hy) hxy
  · refine ⟨latPt (0, 0), hsA (Finset.mem_insert_self _ _),
      latPt (0, 1), hsA (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
    have h : latNorm (0, 0) (0, 1) = 1 := by decide
    rw [dist_latPt, h, Int.cast_one, Real.sqrt_one]
  · exact lt_of_le_of_lt
      (Metric.diam_mono (Finset.coe_subset.2 hAs) certK47.finite_toSet.isBounded)
      certK47_diam_lt
theorem not_isOptimal_of_D47_le_diam_of_le_210 (n : ℕ) (h210 : n ≤ 210) (A : Finset R2d)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set R2d)) :
    ¬ IsOptimal n A := by
  intro hA
  have h2 : 2 ≤ n := by
    have h0 := two_le_card A hA.2.1
    rw [hA.1] at h0
    exact h0
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_certK47_of_le_210 n h2 h210
  have h1 := ((isOptimal_iff n A).1 hA).2.2 B hB1 hB2
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.Split
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def G2 (ε : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsMinimalOptimum n A →
    ¬ (ε * (n : ℝ) ≤ ((core A).card : ℝ))
def G3o : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)
def G3oLex : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)
def G2starMin : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsMinimalOptimum n A → ¬ (n ≤ 2 * (core A).card)
def G3starMin : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsMinimalOptimum n A → ¬ (2 * (core A).card < n)
theorem G2_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (h1 : G2 ε₁) : G2 ε₂ := by
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn A hA hle => hN n hn A hA ?_⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : ε₁ * (n : ℝ) ≤ ε₂ * (n : ℝ) := mul_le_mul_of_nonneg_right h hn0
  linarith
theorem G2_of_one_lt {ε : ℝ} (h : 1 < ε) : G2 ε := by
  refine ⟨1, fun n hn A hA hle => ?_⟩
  have h1 : ((core A).card : ℝ) ≤ (n : ℝ) := by
    have h0 := card_core_le A
    rw [hA.1.1] at h0
    exact_mod_cast h0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 < (ε - 1) * (n : ℝ) := mul_pos (sub_pos.2 h) (lt_of_lt_of_le zero_lt_one hn1)
  nlinarith
theorem erdos_99_iff_no_triangleFree_optimum :
    Erdos99.erdos_99_prop ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ ∃ A : Finset R2d, IsOptimal n A ∧ TriangleFree A := by
  refine erdos_99_iff_isOptimal.trans ?_
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rintro ⟨A, hA, hT⟩
    exact hT (hN n hn A hA)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn A hA => ?_⟩
    by_contra hT
    exact hN n hn ⟨A, hA, hT⟩
theorem erdos_99_iff_no_minimalOptimum :
    Erdos99.erdos_99_prop ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ ∃ A : Finset R2d, IsMinimalOptimum n A := by
  refine erdos_99_iff_no_triangleFree_optimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    exact hN n hn ⟨A, hA.1, hA.2.1⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn h => ?_⟩
    exact hN n hn (exists_isMinimalOptimum n h)
theorem noVanishingCore_iff (P : ℕ → Finset R2d → Prop) :
    (¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, P (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, P n A →
      ε * (n : ℝ) ≤ ((core A).card : ℝ) := by
  constructor
  · intro h
    by_contra hcon
    apply h
    have key : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧ ∃ A : Finset R2d, P n A ∧
        ((core A).card : ℝ) < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
      intro k
      by_contra hk
      apply hcon
      refine ⟨1 / ((k : ℝ) + 1), by positivity, k + 1, fun n hn A hA => ?_⟩
      by_contra hlt
      exact hk ⟨n, hn, A, hA, not_le.1 hlt⟩
    choose ν hν A hA hlt using key
    refine ⟨ν, A, ?_, hA, ?_⟩
    · refine Filter.tendsto_atTop_mono (fun k => ?_) Filter.tendsto_id
      exact le_trans (Nat.le_succ k) (hν k)
    · refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by
        have h1 : 0 < ν k := Nat.lt_of_lt_of_le (Nat.succ_pos k) (hν k)
        exact_mod_cast h1
      rw [div_le_iff₀ hpos]
      exact le_of_lt (hlt k)
  · rintro ⟨ε, hε, N, hN⟩ ⟨ν, A, hν, hA, hlim⟩
    have h1 : ∀ᶠ k in Filter.atTop, N ≤ ν k := hν.eventually (Filter.eventually_ge_atTop N)
    have h2 : ∀ᶠ k in Filter.atTop, 1 ≤ ν k := hν.eventually (Filter.eventually_ge_atTop 1)
    have h3 : ∀ᶠ k in Filter.atTop, ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) < ε :=
      (tendsto_order.1 hlim).2 ε hε
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    have hpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by exact_mod_cast hk2
    have h4 := hN (ν k) hk1 (A k) (hA k)
    rw [div_lt_iff₀ hpos] at hk3
    linarith
theorem G3o_iff :
    G3o ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsMinimalOptimum n A →
      ε * (n : ℝ) ≤ ((core A).card : ℝ) :=
  noVanishingCore_iff IsMinimalOptimum
theorem G3oLex_iff :
    G3oLex ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d,
      IsLexMinimalOptimum n A → ε * (n : ℝ) ≤ ((core A).card : ℝ) :=
  noVanishingCore_iff IsLexMinimalOptimum
theorem erdos_99_iff_split :
    Erdos99.erdos_99_prop ↔ ((∀ ε > 0, G2 ε) ∧ G3o) := by
  refine erdos_99_iff_no_minimalOptimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨fun ε _ => ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ?_⟩
    rw [G3o_iff]
    exact ⟨1, one_pos, N, fun n hn A hA => (hN n hn ⟨A, hA⟩).elim⟩
  · rintro ⟨h2, h3⟩
    rw [G3o_iff] at h3
    obtain ⟨ε, hε, N1, hN1⟩ := h3
    obtain ⟨N2, hN2⟩ := h2 ε hε
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    exact hN2 n (le_trans (le_max_right _ _) hn) A hA
      (hN1 n (le_trans (le_max_left _ _) hn) A hA)
theorem erdos_99_iff_split_lex :
    Erdos99.erdos_99_prop ↔ ((∀ ε > 0, G2 ε) ∧ G3oLex) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := erdos_99_iff_no_minimalOptimum.1 h
    refine ⟨fun ε _ => ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ?_⟩
    rw [G3oLex_iff]
    exact ⟨1, one_pos, N, fun n hn A hA => (hN n hn ⟨A, hA.1⟩).elim⟩
  · rintro ⟨h2, h3⟩
    rw [G3oLex_iff] at h3
    obtain ⟨ε, hε, N1, hN1⟩ := h3
    obtain ⟨N2, hN2⟩ := h2 ε hε
    refine erdos_99_iff_no_triangleFree_optimum.2 ⟨max N1 N2, fun n hn hex => ?_⟩
    obtain ⟨A, hA⟩ := exists_isLexMinimalOptimum n hex
    exact hN2 n (le_trans (le_max_right _ _) hn) A hA.1
      (hN1 n (le_trans (le_max_left _ _) hn) A hA)
theorem G2starMin_iff : G2starMin ↔ G2 (1 / 2) := by
  have key : ∀ (n : ℕ) (A : Finset R2d),
      (n ≤ 2 * (core A).card) ↔ ((1 / 2 : ℝ) * (n : ℝ) ≤ ((core A).card : ℝ)) := by
    intro n A
    constructor
    · intro h
      have h1 : (n : ℝ) ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      have h1 : (n : ℝ) ≤ 2 * ((core A).card : ℝ) := by linarith
      exact_mod_cast h1
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn A hA h => hN n hn A hA ((key n A).2 h)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn A hA h => hN n hn A hA ((key n A).1 h)⟩
theorem erdos_99_iff_half_split :
    Erdos99.erdos_99_prop ↔ (G2starMin ∧ G3starMin) := by
  refine erdos_99_iff_no_minimalOptimum.trans ?_
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩, ⟨N, fun n hn A hA _ => hN n hn ⟨A, hA⟩⟩⟩
  · rintro ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rintro ⟨A, hA⟩
    rcases Nat.lt_or_ge (2 * (core A).card) n with h | h
    · exact hN2 n (le_trans (le_max_right _ _) hn) A hA h
    · exact hN1 n (le_trans (le_max_left _ _) hn) A hA h
end Erdos99Lean
end

section -- Reduction.RobustInterface
section RobustInterface
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
def deficitK : ℝ := 19
structure EHypR (X : Finset Plane) : Prop where
  separated : IsSeparated X
  noUnitTriangle : ¬ HasUnitTriangle X
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + deficitK * diam X
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  connected : (contactGraph X).Connected
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2
def TheoremER : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHypR X
end Erdos99
end
end RobustInterface
end

section -- SkeletonChain.ContactMinimal
namespace E99.ContactMinimal
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
noncomputable def unitPairs (A : Finset R2d) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card
noncomputable def diamPairs (A : Finset R2d) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d))).card
def TriangleFreeMinimizer (n : ℕ) (A : Finset R2d) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset R2d => diam (B : Set R2d))
      {B : Finset R2d | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
def IsContactMinimal (n : ℕ) (A : Finset R2d) : Prop :=
  TriangleFreeMinimizer n A ∧ ∀ B : Finset R2d, TriangleFreeMinimizer n B →
    unitPairs A ≤ unitPairs B ∧ (unitPairs B = unitPairs A → diamPairs A ≤ diamPairs B)
lemma isContactMinimal_iff_lex {n : ℕ} {A : Finset R2d} :
    IsContactMinimal n A ↔ TriangleFreeMinimizer n A ∧
      ∀ B : Finset R2d, TriangleFreeMinimizer n B →
        toLex (unitPairs A, diamPairs A) ≤ toLex (unitPairs B, diamPairs B) := by
  unfold IsContactMinimal
  refine and_congr_right fun _ => forall_congr' fun B => imp_congr_right fun _ => ?_
  rw [Prod.Lex.toLex_le_toLex]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h.symm⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨le_of_lt h, fun h' => absurd h'.symm (ne_of_lt h)⟩
    · exact ⟨le_of_eq h1, fun _ => h2⟩
lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, P a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩
theorem exists_isContactMinimal {n : ℕ} (h : ∃ A : Finset R2d, TriangleFreeMinimizer n A) :
    ∃ A : Finset R2d, IsContactMinimal n A := by
  obtain ⟨A₁, hA₁, hmin₁⟩ := exists_min_nat (TriangleFreeMinimizer n) unitPairs h
  obtain ⟨A, ⟨hA, hAu⟩, hmin⟩ := exists_min_nat
    (fun B : Finset R2d => TriangleFreeMinimizer n B ∧ unitPairs B = unitPairs A₁) diamPairs
    ⟨A₁, hA₁, rfl⟩
  refine ⟨A, hA, fun B hB => ⟨?_, fun hBu => ?_⟩⟩
  · rw [hAu]
    exact hmin₁ B hB
  · exact hmin B ⟨hB, hBu.trans hAu⟩
theorem no_isContactMinimal_iff :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset R2d, ¬ IsContactMinimal n A) ↔
      Erdos99.erdos_99_prop := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    intro A hcard hA hmin
    by_contra htri
    have htri' : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
        dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
      rintro ⟨p, hp, q, hq, r, hr, h⟩
      exact htri ⟨p, hp, q, hq, r, hr, h⟩
    obtain ⟨B, hB⟩ := exists_isContactMinimal ⟨A, hcard, hA, hmin, htri'⟩
    exact hn B hB
  · intro h
    filter_upwards [h] with n hn
    intro A hA
    obtain ⟨⟨hcard, hmd, hmin, htri⟩, -⟩ := hA
    obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ := hn A hcard hmd hmin
    exact htri ⟨p, hp, q, hq, r, hr, hpqr⟩
lemma one_le_diam {A : Finset R2d} (hA : Erdos99.HasMinDist1 A) :
    1 ≤ diam (A : Set R2d) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
  have h := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  linarith
lemma minimizer_of_sep_of_diam_le {A B : Finset R2d}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset R2d => diam (C : Set R2d))
      {C : Finset R2d | C.card = A.card ∧ Erdos99.HasMinDist1 C} A)
    (hcard : B.card = A.card)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hdiam : diam (B : Set R2d) ≤ diam (A : Set R2d)) :
    Erdos99.HasMinDist1 B ∧ diam (B : Set R2d) = diam (A : Set R2d) := by
  have hD : 1 ≤ diam (A : Set R2d) := one_le_diam hA
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := hA.2
  have hne0 : p0 ≠ q0 := by
    intro h
    rw [h, dist_self] at hpq0
    norm_num at hpq0
  have hcardB : 1 < B.card := by
    rw [hcard]
    exact Finset.one_lt_card.mpr ⟨p0, hp0, q0, hq0, hne0⟩
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp hcardB
  have hpair : ((B ×ˢ B).filter (fun z => z.1 ≠ z.2)).Nonempty :=
    ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0, hy0⟩, hxy0⟩⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image ((B ×ˢ B).filter (fun z => z.1 ≠ z.2))
    (fun w => dist w.1 w.2) hpair
  have hz_mem := Finset.mem_filter.mp hz
  have hz1 : z.1 ∈ B := (Finset.mem_product.mp hz_mem.1).1
  have hz2 : z.2 ∈ B := (Finset.mem_product.mp hz_mem.1).2
  have hzne : z.1 ≠ z.2 := hz_mem.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = dist z.1 z.2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact hsep z.1 hz1 z.2 hz2 hzne
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm0.le
  have hmle : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → m ≤ dist x y := by
    intro x hx y hy hxy
    rw [hm]
    exact hzmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  have hds : ∀ x y : R2d, dist (m⁻¹ • x) (m⁻¹ • y) = m⁻¹ * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg hmi]
  have hinj : Set.InjOn (fun x : R2d => m⁻¹ • x) B := by
    intro x _ y _ hxy
    exact smul_right_injective R2d (inv_ne_zero hm0.ne') hxy
  have hB'card : (B.image (fun x : R2d => m⁻¹ • x)).card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hB'sep : ∀ u ∈ B.image (fun x : R2d => m⁻¹ • x),
      ∀ w ∈ B.image (fun x : R2d => m⁻¹ • x), u ≠ w → dist u w ≥ 1 := by
    intro u hu w hw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := fun h => huw (by rw [h])
    have hle : m ≤ dist x y := hmle x hx y hy hxy
    show 1 ≤ dist (m⁻¹ • x) (m⁻¹ • y)
    rw [hds]
    calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm0.ne').symm
      _ ≤ m⁻¹ * dist x y := mul_le_mul_of_nonneg_left hle hmi
  have hB'unit : ∃ u ∈ B.image (fun x : R2d => m⁻¹ • x),
      ∃ w ∈ B.image (fun x : R2d => m⁻¹ • x), dist u w = 1 := by
    refine ⟨m⁻¹ • z.1, Finset.mem_image_of_mem (fun x : R2d => m⁻¹ • x) hz1,
      m⁻¹ • z.2, Finset.mem_image_of_mem (fun x : R2d => m⁻¹ • x) hz2, ?_⟩
    rw [hds, ← hm]
    exact inv_mul_cancel₀ hm0.ne'
  have hB'mem : B.image (fun x : R2d => m⁻¹ • x) ∈
      {C : Finset R2d | C.card = A.card ∧ Erdos99.HasMinDist1 C} :=
    ⟨hB'card, hB'sep, hB'unit⟩
  have h1 : diam (A : Set R2d) ≤
      diam ((B.image (fun x : R2d => m⁻¹ • x) : Finset R2d) : Set R2d) := hmin hB'mem
  have h2 : diam ((B.image (fun x : R2d => m⁻¹ • x) : Finset R2d) : Set R2d) ≤
      m⁻¹ * diam (B : Set R2d) := by
    refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    show dist (m⁻¹ • x) (m⁻¹ • y) ≤ m⁻¹ * diam (B : Set R2d)
    rw [hds]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
  have h3 : m * diam (A : Set R2d) ≤ diam (B : Set R2d) := by
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hm0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at h
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < m := not_le.mp hgt
    nlinarith [mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
  have hm_eq : m = 1 := le_antisymm hm_le hm1
  refine ⟨⟨fun p hp q hq hpq => hsep p hp q hq hpq, z.1, hz1, z.2, hz2, ?_⟩,
    le_antisymm hdiam ?_⟩
  · rw [← hm, hm_eq]
  · rw [hm_eq, one_mul] at h3
    exact h3
lemma card_dist_eq_image {A : Finset R2d} {f : R2d → R2d} (hf : Set.InjOn f A) (c : ℝ) :
    ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card =
      ((A ×ˢ A).filter (fun z => dist (f z.1) (f z.2) = c)).card := by
  symm
  refine Finset.card_bij (fun z _ => (f z.1, f z.2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzA, hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, hzc⟩
  · intro z hz w hw hzw
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    have h1 : f z.1 = f w.1 := congrArg Prod.fst hzw
    have h2 : f z.2 = f w.2 := congrArg Prod.snd hzw
    exact Prod.ext (hf hz1 hw1 h1) (hf hz2 hw2 h2)
  · intro y hy
    obtain ⟨hyB, hyc⟩ := Finset.mem_filter.mp hy
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hyB
    obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp h2
    refine ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩, ?_⟩
    · show dist (f p) (f q) = c
      rw [hp', hq']
      exact hyc
    · exact Prod.ext hp' hq'
theorem TriangleFreeMinimizer.image {n : ℕ} {A : Finset R2d}
    (hA : TriangleFreeMinimizer n A) (f : R2d → R2d)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set R2d))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set R2d) →
      dist p q = diam (A : Set R2d)) :
    TriangleFreeMinimizer n (A.image f) ∧
      diam ((A.image f : Finset R2d) : Set R2d) = diam (A : Set R2d) ∧
      unitPairs (A.image f) ≤ unitPairs A ∧
      (unitPairs A ≤ unitPairs (A.image f) →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
      diamPairs (A.image f) ≤ diamPairs A ∧
      (diamPairs A ≤ diamPairs (A.image f) →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) →
          dist (f p) (f q) = diam (A : Set R2d)) := by
  obtain ⟨hcard, hmd, hmin, htri⟩ := hA
  have hD : 1 ≤ diam (A : Set R2d) := one_le_diam hmd
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    rw [hxy, dist_self] at h1
    linarith
  have hBcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hmin' : IsMinOn (fun C : Finset R2d => diam (C : Set R2d))
      {C : Finset R2d | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    simpa only [hcard] using hmin
  have hBsep : ∀ x ∈ A.image f, ∀ y ∈ A.image f, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hsep p hp q hq (fun h => hxy (by rw [h]))
  have hBdiam : diam ((A.image f : Finset R2d) : Set R2d) ≤ diam (A : Set R2d) := by
    refine diam_le_of_forall_dist_le (by linarith) ?_
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hle p hp q hq
  obtain ⟨hBmd, hBD⟩ := minimizer_of_sep_of_diam_le hmd hmin' hBcard hBsep hBdiam
  have hcount : ∀ c : ℝ, (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = c → dist p q = c) →
      ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card ≤
        ((A ×ˢ A).filter (fun z => dist z.1 z.2 = c)).card ∧
      (((A ×ˢ A).filter (fun z => dist z.1 z.2 = c)).card ≤
        ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = c → dist (f p) (f q) = c) := by
    intro c hc
    have hsub : (A ×ˢ A).filter (fun z => dist (f z.1) (f z.2) = c) ⊆
        (A ×ˢ A).filter (fun z => dist z.1 z.2 = c) := by
      intro z hz
      obtain ⟨hzA, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
      exact Finset.mem_filter.mpr ⟨hzA, hc z.1 h1 z.2 h2 hz1⟩
    rw [card_dist_eq_image hinj c]
    refine ⟨Finset.card_le_card hsub, fun hcle p hp q hq hpq => ?_⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hcle
    have hmem : (p, q) ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨hU1, hU2⟩ := hcount 1 hunit
  obtain ⟨hD1, hD2⟩ := hcount (diam (A : Set R2d)) hdiam
  refine ⟨⟨hBcard.trans hcard, hBmd, ?_, ?_⟩, hBD, hU1, hU2, ?_, ?_⟩
  · intro C hC
    show diam ((A.image f : Finset R2d) : Set R2d) ≤ diam (C : Set R2d)
    rw [hBD]
    exact hmin hC
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact htri ⟨p, hp, q, hq, r, hr, hunit p hp q hq hxy, hunit q hq r hr hyz,
      hunit p hp r hr hxz⟩
  · unfold diamPairs
    rw [hBD]
    exact hD1
  · intro h
    unfold diamPairs at h
    rw [hBD] at h
    exact hD2 h
theorem TriangleFreeMinimizer.unit_pairs_preserved {n : ℕ} {A : Finset R2d}
    (hA : TriangleFreeMinimizer n A)
    (hminU : ∀ B : Finset R2d, TriangleFreeMinimizer n B → unitPairs A ≤ unitPairs B)
    (f : R2d → R2d)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set R2d))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set R2d) →
      dist p q = diam (A : Set R2d)) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1 := by
  obtain ⟨hB, -, -, hU2, -, -⟩ := TriangleFreeMinimizer.image hA f hsep hunit hle hdiam
  exact hU2 (hminU (A.image f) hB)
theorem IsContactMinimal.contacts_preserved {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) (f : R2d → R2d)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set R2d))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set R2d) →
      dist p q = diam (A : Set R2d)) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) →
      dist (f p) (f q) = diam (A : Set R2d)) := by
  obtain ⟨hB, -, hU1, hU2, -, hD2⟩ := TriangleFreeMinimizer.image hA.1 f hsep hunit hle hdiam
  obtain ⟨hU, hDm⟩ := hA.2 (A.image f) hB
  exact ⟨hU2 hU, hD2 (hDm (le_antisymm hU1 hU))⟩
lemma exists_motion {A : Finset R2d} (hA : Erdos99.HasMinDist1 A) (v : R2d → R2d)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set R2d) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set R2d) ↔
        dist p q = diam (A : Set R2d) ∧ v p = v q) := by
  have hD : 1 ≤ diam (A : Set R2d) := one_le_diam hA
  have hdist_sq : ∀ (t : ℝ) (p q : R2d),
      dist (p + t • v p) (q + t • v q) ^ 2 =
        dist p q ^ 2 + 2 * t * ⟪p - q, v p - v q⟫_ℝ + t ^ 2 * ‖v p - v q‖ ^ 2 := by
    intro t p q
    have hsub : (p + t • v p) - (q + t • v q) = (p - q) + t • (v p - v q) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_smul_right, mul_pow, sq_abs]
    ring
  have hsame : ∀ (t : ℝ) (p q : R2d), v p = v q →
      dist (p + t • v p) (q + t • v q) = dist p q := by
    intro t p q h
    rw [h, dist_add_right]
  have hlim : ∀ p q : R2d, Tendsto (fun t : ℝ => dist (p + t • v p) (q + t • v q))
      (𝓝[>] 0) (𝓝 (dist p q)) := by
    intro p q
    have hc : Continuous (fun t : ℝ => dist (p + t • v p) (q + t • v q)) := by fun_prop
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have hpairs : ∀ p ∈ A, ∀ q ∈ A, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set R2d) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set R2d) ↔
        dist p q = diam (A : Set R2d) ∧ v p = v q) := by
    intro p hp q hq
    have h12 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
        (dist (p + t • v p) (q + t • v q) = 1 → dist p q = 1 ∧ v p = v q) := by
      by_cases hpq : p = q
      · refine Eventually.of_forall fun t => ⟨fun h => (h hpq).elim, fun h => ?_⟩
        rw [hpq, dist_self] at h
        exact absurd h (by norm_num)
      · have hge : 1 ≤ dist p q := hA.1 p hp q hq hpq
        rcases eq_or_lt_of_le hge with h1eq | h1lt
        · filter_upwards [eventually_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := ht
          have h0 : 0 ≤ ⟪p - q, v p - v q⟫_ℝ := hunit p hp q hq h1eq.symm
          have hsq := hdist_sq t p q
          rw [← h1eq] at hsq
          have hti : 0 ≤ t * ⟪p - q, v p - v q⟫_ℝ := mul_nonneg ht0.le h0
          refine ⟨fun _ => ?_, fun h => ⟨h1eq.symm, ?_⟩⟩
          · have h1 : (1 : ℝ) ≤ dist (p + t • v p) (q + t • v q) ^ 2 := by
              rw [hsq]
              nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖v p - v q‖)]
            nlinarith [dist_nonneg (x := p + t • v p) (y := q + t • v q)]
          · rw [h] at hsq
            have ht2 : 0 < t ^ 2 := by positivity
            have hn : ‖v p - v q‖ ^ 2 ≤ 0 := by
              by_contra hcon
              have hpos : 0 < t ^ 2 * ‖v p - v q‖ ^ 2 := mul_pos ht2 (not_le.mp hcon)
              nlinarith
            have hn0 : ‖v p - v q‖ ≤ 0 := by
              nlinarith [norm_nonneg (v p - v q)]
            exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
        · filter_upwards [(hlim p q).eventually (Ioi_mem_nhds h1lt)] with t ht
          have ht' : 1 < dist (p + t • v p) (q + t • v q) := ht
          exact ⟨fun _ => ht'.le, fun h => absurd h (ne_of_gt ht')⟩
    have h34 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (p + t • v p) (q + t • v q) ≤ diam (A : Set R2d) ∧
        (dist (p + t • v p) (q + t • v q) = diam (A : Set R2d) →
          dist p q = diam (A : Set R2d) ∧ v p = v q) := by
      have hle : dist p q ≤ diam (A : Set R2d) :=
        dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      rcases eq_or_lt_of_le hle with hdeq | hdlt
      · rcases hdiam p hp q hq hdeq with hv | hneg
        · refine Eventually.of_forall fun t => ?_
          rw [hsame t p q hv]
          exact ⟨hle, fun _ => ⟨hdeq, hv⟩⟩
        · have hten : Tendsto
              (fun t : ℝ => 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2)
              (𝓝[>] 0) (𝓝 (2 * ⟪p - q, v p - v q⟫_ℝ)) := by
            have hc : Continuous
                (fun t : ℝ => 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2) := by
              fun_prop
            have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi 0))
            simpa using h
          have hneg2 : 2 * ⟪p - q, v p - v q⟫_ℝ < 0 := by linarith
          filter_upwards [hten.eventually (Iio_mem_nhds hneg2), eventually_mem_nhdsWithin]
            with t ht ht0'
          have ht0 : 0 < t := ht0'
          have ht' : 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2 < 0 := ht
          have hsq := hdist_sq t p q
          rw [hdeq] at hsq
          have hlt : dist (p + t • v p) (q + t • v q) < diam (A : Set R2d) := by
            have h1 : dist (p + t • v p) (q + t • v q) ^ 2 < diam (A : Set R2d) ^ 2 := by
              rw [hsq]
              nlinarith [mul_neg_of_pos_of_neg ht0 ht']
            nlinarith [dist_nonneg (x := p + t • v p) (y := q + t • v q)]
          exact ⟨hlt.le, fun h => absurd h (ne_of_lt hlt)⟩
      · filter_upwards [(hlim p q).eventually (Iio_mem_nhds hdlt)] with t ht
        have ht' : dist (p + t • v p) (q + t • v q) < diam (A : Set R2d) := ht
        exact ⟨ht'.le, fun h => absurd h (ne_of_lt ht')⟩
    filter_upwards [h12, h34] with t ht12 ht34
    refine ⟨ht12.1, ⟨ht12.2, fun h => ?_⟩, ht34.1, ⟨ht34.2, fun h => ?_⟩⟩
    · rw [hsame t p q h.2]
      exact h.1
    · rw [hsame t p q h.2]
      exact h.1
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set R2d) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set R2d) ↔
        dist p q = diam (A : Set R2d) ∧ v p = v q) :=
    (Finset.eventually_all A).mpr fun p hp =>
      (Finset.eventually_all A).mpr fun q hq => hpairs p hp q hq
  obtain ⟨t, ht, ht0⟩ := (hall.and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩
theorem perturbation_strong {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (v : R2d → R2d)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q) := by
  obtain ⟨t, -, ht⟩ := exists_motion hA.1.2.1 v hunit hdiam
  obtain ⟨h1, h2⟩ := IsContactMinimal.contacts_preserved hA (fun p => p + t • v p)
    (fun p hp q hq => (ht p hp q hq).1)
    (fun p hp q hq h => ((ht p hp q hq).2.1.mp h).1)
    (fun p hp q hq => (ht p hp q hq).2.2.1)
    (fun p hp q hq h => ((ht p hp q hq).2.2.2.mp h).1)
  exact ⟨fun p hp q hq h => ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
    fun p hp q hq h => ((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩
theorem perturbation {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (v : R2d → R2d)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q :=
  (perturbation_strong hA v hunit (fun p hp q hq h => Or.inl (hdiam p hp q hq h))).1
theorem perturbation_of_unit_min {n : ℕ} {A : Finset R2d} (hA : TriangleFreeMinimizer n A)
    (hminU : ∀ B : Finset R2d, TriangleFreeMinimizer n B → unitPairs A ≤ unitPairs B)
    (v : R2d → R2d)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q := by
  obtain ⟨t, -, ht⟩ := exists_motion hA.2.1 v hunit hdiam
  have h1 := TriangleFreeMinimizer.unit_pairs_preserved hA hminU (fun p => p + t • v p)
    (fun p hp q hq => (ht p hp q hq).1)
    (fun p hp q hq h => ((ht p hp q hq).2.1.mp h).1)
    (fun p hp q hq => (ht p hp q hq).2.2.1)
    (fun p hp q hq h => ((ht p hp q hq).2.2.2.mp h).1)
  exact fun p hp q hq h => ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2
theorem exists_crossing_unit_pair {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (S : Set R2d)
    (hS : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → (p ∈ S ↔ q ∈ S))
    (hcross : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S)
    (w : R2d) (hw : w ≠ 0) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S ∧ ⟪p - q, w⟫_ℝ < 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ S → q ∉ S → 0 ≤ ⟪p - q, w⟫_ℝ := by
    intro p hp q hq hpq hpS hqS
    by_contra hneg
    exact hcon ⟨p, hp, q, hq, hpq, hpS, hqS, not_le.mp hneg⟩
  obtain ⟨v, hv1, hv0⟩ : ∃ v : R2d → R2d, (∀ x, x ∈ S → v x = w) ∧ (∀ x, x ∉ S → v x = 0) :=
    ⟨fun x => if x ∈ S then w else 0, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · by_cases hqS : q ∈ S
      · exact le_of_eq (by rw [hv1 p hpS, hv1 q hqS, sub_self, inner_zero_right])
      · rw [hv1 p hpS, hv0 q hqS, sub_zero]
        exact hcon' p hp q hq hpq hpS hqS
    · by_cases hqS : q ∈ S
      · have h := hcon' q hq p hp (by rw [dist_comm]; exact hpq) hqS hpS
        have h2 : ⟪p - q, v p - v q⟫_ℝ = ⟪q - p, w⟫_ℝ := by
          rw [hv0 p hpS, hv1 q hqS, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        rw [h2]
        exact h
      · exact le_of_eq (by rw [hv0 p hpS, hv0 q hqS, sub_self, inner_zero_right])
  have hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · rw [hv1 p hpS, hv1 q ((hS p hp q hq hpq).mp hpS)]
    · rw [hv0 p hpS, hv0 q (fun h => hpS ((hS p hp q hq hpq).mpr h))]
  obtain ⟨p, hp, q, hq, hpq, hpS, hqS⟩ := hcross
  have h := perturbation hA v hunit hdiam p hp q hq hpq
  rw [hv1 p hpS, hv0 q hqS] at h
  exact hw h
theorem unit_neighbours_not_in_half_plane {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    {p : R2d} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set R2d))
    (hpu : ∃ q ∈ A, dist p q = 1) (w : R2d) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < ⟪q - p, w⟫_ℝ := by
  have hS : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set R2d) →
      (a ∈ ({p} : Set R2d) ↔ b ∈ ({p} : Set R2d)) := by
    intro a ha b hb hab
    constructor
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hab
      exact absurd hab (hpd b hb)
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h, dist_comm] at hab
      exact absurd hab (hpd a ha)
  obtain ⟨q, hq, hpq⟩ := hpu
  have hqp : q ∉ ({p} : Set R2d) := by
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, dist_self] at hpq
    norm_num at hpq
  obtain ⟨a, ha, b, hb, hab, haS, hbS, hneg⟩ := exists_crossing_unit_pair hA {p} hS
    ⟨p, hp, q, hq, hpq, Set.mem_singleton p, hqp⟩ w hw
  rw [Set.mem_singleton_iff] at haS
  rw [haS] at hab hneg
  refine ⟨b, hb, hab, ?_⟩
  have h2 : ⟪b - p, w⟫_ℝ = -⟪p - b, w⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  linarith
lemma exists_perp {u : R2d} (hu : u ≠ 0) : ∃ w : R2d, w ≠ 0 ∧ ⟪u, w⟫_ℝ = 0 := by
  refine ⟨WithLp.toLp 2 ![-u 1, u 0], fun h => hu ?_, ?_⟩
  · have h0 : -u 1 = 0 := by simpa using congrArg (fun x : R2d => x 0) h
    have h1 : u 0 = 0 := by simpa using congrArg (fun x : R2d => x 1) h
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
theorem three_unit_neighbours {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    {p : R2d} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set R2d))
    (hpu : ∃ q ∈ A, dist p q = 1) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  obtain ⟨a, ha, hpa⟩ := hpu
  have hne : a - p ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at hpa
    norm_num at hpa
  obtain ⟨w, hw, hperp⟩ := exists_perp hne
  obtain ⟨b, hb, hpb, hbpos⟩ :=
    unit_neighbours_not_in_half_plane hA hp hpd ⟨a, ha, hpa⟩ w hw
  obtain ⟨c, hc, hpc, hcpos⟩ :=
    unit_neighbours_not_in_half_plane hA hp hpd ⟨a, ha, hpa⟩ (-w) (neg_ne_zero.mpr hw)
  rw [inner_neg_right] at hcpos
  refine ⟨a, ha, b, hb, c, hc, ?_, ?_, ?_, hpa, hpb, hpc⟩
  · intro h
    rw [← h, hperp] at hbpos
    exact lt_irrefl 0 hbpos
  · intro h
    rw [← h, hperp] at hcpos
    linarith
  · intro h
    rw [h] at hbpos
    linarith
theorem three_le_card_unit_neighbours {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    {p : R2d} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set R2d))
    (hpu : ∃ q ∈ A, dist p q = 1) :
    3 ≤ (A.filter (fun q => dist p q = 1)).card := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    three_unit_neighbours hA hp hpd hpu
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩
theorem diametral_or_free_of_supporting_line {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) {p : R2d} (hp : p ∈ A) (w : R2d) (hw : w ≠ 0)
    (hsupp : ∀ q ∈ A, ⟪q - p, w⟫_ℝ ≤ 0) :
    (∃ q ∈ A, dist p q = diam (A : Set R2d)) ∨ ∀ q ∈ A, dist p q ≠ 1 := by
  by_cases hpd : ∃ q ∈ A, dist p q = diam (A : Set R2d)
  · exact Or.inl hpd
  · refine Or.inr fun q hq hpq => ?_
    have hpd' : ∀ q ∈ A, dist p q ≠ diam (A : Set R2d) := fun q hq h => hpd ⟨q, hq, h⟩
    obtain ⟨b, hb, -, hpos⟩ :=
      unit_neighbours_not_in_half_plane hA hp hpd' ⟨q, hq, hpq⟩ w hw
    exact absurd (hsupp b hb) (not_le.mpr hpos)
theorem diametral_or_free_of_hull_vertex {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) {p : R2d} (hp : p ∈ A)
    (hext : p ∉ convexHull ℝ ((A : Set R2d) \ {p})) :
    (∃ q ∈ A, dist p q = diam (A : Set R2d)) ∨ ∀ q ∈ A, dist p q ≠ 1 := by
  by_cases hother : ∃ q ∈ A, q ≠ p
  · have hfin : ((A : Set R2d) \ {p}).Finite := A.finite_toSet.subset Set.sdiff_subset
    have hclosed : IsClosed (convexHull ℝ ((A : Set R2d) \ {p})) :=
      (hfin.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, s, hfp, hfs⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ ((A : Set R2d) \ {p})) hclosed hext
    obtain ⟨g, hg⟩ : ∃ g : R2d, ∀ x : R2d, ⟪g, x⟫_ℝ = f x :=
      ⟨(InnerProductSpace.toDual ℝ R2d).symm f, fun x =>
        InnerProductSpace.toDual_symm_apply⟩
    have hval : ∀ q : R2d, ⟪q - p, -g⟫_ℝ = f p - f q := by
      intro q
      rw [inner_neg_right, real_inner_comm, hg, map_sub]
      ring
    have hlt : ∀ q ∈ A, q ≠ p → ⟪q - p, -g⟫_ℝ < 0 := by
      intro q hq hqp
      have hmem : q ∈ convexHull ℝ ((A : Set R2d) \ {p}) :=
        subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hq, hqp⟩
      rw [hval]
      linarith [hfs q hmem]
    have hw : -g ≠ 0 := by
      obtain ⟨q, hq, hqp⟩ := hother
      intro h0
      have h := hlt q hq hqp
      rw [h0, inner_zero_right] at h
      exact lt_irrefl 0 h
    refine diametral_or_free_of_supporting_line hA hp (-g) hw fun q hq => ?_
    by_cases hqp : q = p
    · rw [hqp, sub_self, inner_zero_left]
    · exact (hlt q hq hqp).le
  · refine Or.inr fun q hq hpq => ?_
    have hqp : q = p := by
      by_contra hne
      exact hother ⟨q, hq, hne⟩
    rw [hqp, dist_self] at hpq
    norm_num at hpq
end E99.ContactMinimal
end
