import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv

/-!
# Part 2a: Minimizers, Random Averaging, Weak-* Equidistribution, and Anomalous Scale (§1)

This module formalizes Section 1 of the proof for `d ≥ 2`, `d - 1 < s < d` (more generally
`0 < s < d`):
- Bridge from the frozen theorem definitions (`Fin (d + 1) → ℝ`) to `S d` / `Amb d`.
- Random averaging energy upper bound `rieszEnergy s x ≤ N * (N - 1) * uniformPotential d s`.
- Single-point optimality for `exclPot`, `totalPot`, and `anchorPot`.
- Uniform weak-* equidistribution of empirical measures to `sigma d`, energy/anchor convergence,
  and uniform cap count convergence.
- Anomalous scale `hAnom`, `KAnom`, `hAnom → 0`, covering, packing, and antipode-free anomalous
  balls when `KAnom > 1`.
-/

open scoped BigOperators RealInnerProductSpace ENNReal NNReal Topology
open MeasureTheory Filter Set Metric
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist

/-! ### 1. Problem Setup and Minimizer Definitions -/

/-- Pairwise Riesz `s`-energy of an `N`-point configuration on `S d`. -/
noncomputable def rieszEnergy {d : ℕ} (s : ℝ) {N : ℕ} (x : Fin N → S d) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s)

/-- An `N`-point configuration on `S d` is a Riesz `s`-minimizer if it is injective and minimizes
`rieszEnergy s` among all injective configurations. -/
def IsMinimizer (d : ℕ) (s : ℝ) (N : ℕ) (x : Fin N → S d) : Prop :=
  Function.Injective x ∧ ∀ y : Fin N → S d, Function.Injective y → rieszEnergy s x ≤ rieszEnergy s y

/-- Natural length scale `h0 N = N ^ (-1 / d)`. -/
noncomputable def h0 (d N : ℕ) : ℝ := (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))

lemma h0_pos {d N : ℕ} (hN : 0 < N) : 0 < h0 d N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

lemma h0_le_one {d N : ℕ} (hN : 1 ≤ N) : h0 d N ≤ 1 := by
  unfold h0
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : -(1 : ℝ) / (d : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp

lemma h0_pow_d {d N : ℕ} (hd : 1 ≤ d) (_hN : 0 < N) : (h0 d N) ^ d = (N : ℝ)⁻¹ := by
  unfold h0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [show -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 by field_simp [hd0], Real.rpow_neg_one]

lemma closedBall_eq_chord {d : ℕ} (z : S d) (r : ℝ) :
    Metric.closedBall z r = {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} := by
  ext y; simp [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]

lemma ball_eq_chord {d : ℕ} (z : S d) (r : ℝ) :
    Metric.ball z r = {y : S d | ‖(y : Amb d) - (z : Amb d)‖ < r} := by
  ext y; simp [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]

lemma sigma_closedBall_eq_capArea' {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d (Metric.closedBall z r) = ENNReal.ofReal (capArea d r / capArea d 2) := by
  rw [closedBall_eq_chord, sigma_closedBall_eq_capArea hd z hr0 hr2]

lemma sigma_ball_eq_capArea' {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    sigma d (Metric.ball z r) = ENNReal.ofReal (capArea d r / capArea d 2) := by
  rw [ball_eq_chord, sigma_ball_eq_capArea hd z hr0 hr2]

lemma capArea_nonneg {d : ℕ} (_hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    0 ≤ capArea d r := by
  unfold capArea
  exact intervalIntegral.integral_nonneg hr0 fun t ht => capWeight_nonneg ht.1 (ht.2.trans hr2)

lemma capArea_pos {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    0 < capArea d r := by
  obtain ⟨c₁, _, hc₁, _, hcap⟩ := capArea_bounds hd
  have h1 := (hcap r hr0.le hr2).1
  have hA2 := capArea_two_pos hd
  have hpos : 0 < c₁ * r ^ d := by positivity
  rw [le_div_iff₀ hA2] at h1
  nlinarith

lemma capArea_mono {d : ℕ} (hd : 2 ≤ d) {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 2) :
    capArea d r₁ ≤ capArea d r₂ := by
  unfold capArea
  have h1 : IntervalIntegrable (capWeight d) volume 0 r₁ :=
    capWeight_intervalIntegrable hd ⟨le_rfl, by norm_num⟩ ⟨hr1, h12.trans hr2⟩
  have h2 : IntervalIntegrable (capWeight d) volume r₁ r₂ :=
    capWeight_intervalIntegrable hd ⟨hr1, h12.trans hr2⟩ ⟨hr1.trans h12, hr2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnn : 0 ≤ ∫ t in r₁..r₂, capWeight d t :=
    intervalIntegral.integral_nonneg h12 fun t ht => capWeight_nonneg (hr1.trans ht.1) (ht.2.trans hr2)
  linarith

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [Finset.sum_cons, ih]

/-- Bridge from the frozen `best` predicate on `Fin (d + 1) → ℝ` to `IsMinimizer` on `S d`. -/
lemma isMinimizer_of_frozen {d : ℕ} {s : ℝ} (hs : 0 < s) {N : ℕ}
    {x : Fin N → (Fin (d + 1) → ℝ)}
    (hadm : (∀ i, ∑ k : Fin (d + 1), (x i k) ^ 2 = 1) ∧ (0 ≤ s → Function.Injective x))
    (hbest : ∀ y : Fin N → (Fin (d + 1) → ℝ),
      ((∀ i, ∑ k : Fin (d + 1), (y i k) ^ 2 = 1) ∧ (0 ≤ s → Function.Injective y)) →
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        (if 0 < s then (Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2)) ^ (-s)
         else if s = 0 then -Real.log (Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2))
         else -((Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2)) ^ (-s)))) ≤
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        (if 0 < s then (Real.sqrt (∑ k : Fin (d + 1), (y i k - y j k) ^ 2)) ^ (-s)
         else if s = 0 then -Real.log (Real.sqrt (∑ k : Fin (d + 1), (y i k - y j k) ^ 2))
         else -((Real.sqrt (∑ k : Fin (d + 1), (y i k - y j k) ^ 2)) ^ (-s))))) :
    IsMinimizer d s N (fun i => ⟨toAmb d (x i), (mem_sphere_iff_sum_sq (x i)).mpr (hadm.1 i)⟩) := by
  let xs : Fin N → S d := fun i => ⟨toAmb d (x i), (mem_sphere_iff_sum_sq (x i)).mpr (hadm.1 i)⟩
  constructor
  · intro i j hij
    have h1 : toAmb d (x i) = toAmb d (x j) := congrArg Subtype.val hij
    have h2 : x i = x j := (toAmb d).injective h1
    exact hadm.2 hs.le h2
  · intro y hy
    let yf : Fin N → (Fin (d + 1) → ℝ) := fun i => ofAmb d (y i : Amb d)
    have hy_adm : (∀ i, ∑ k : Fin (d + 1), (yf i k) ^ 2 = 1) ∧ (0 ≤ s → Function.Injective yf) := by
      refine ⟨fun i => (mem_sphere_iff_sum_sq (yf i)).mp ?_, fun _ i j hij => hy ?_⟩
      · have heq : toAmb d (yf i) = (y i : Amb d) := (toAmb d).apply_symm_apply (y i : Amb d)
        rw [heq]; exact (y i).2
      · apply Subtype.ext
        exact (ofAmb d).injective hij
    have hle := hbest yf hy_adm
    have hlhs : rieszEnergy s xs =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          (if 0 < s then (Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2)) ^ (-s)
           else if s = 0 then -Real.log (Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2))
           else -((Real.sqrt (∑ k : Fin (d + 1), (x i k - x j k) ^ 2)) ^ (-s))) := by
      unfold rieszEnergy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · change ‖toAmb d (x i) - toAmb d (x j)‖ ^ (-s) = _
        rw [norm_sub_toAmb]
    have hrhs : rieszEnergy s y =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
          (if 0 < s then (Real.sqrt (∑ k : Fin (d + 1), (yf i k - yf j k) ^ 2)) ^ (-s)
           else if s = 0 then -Real.log (Real.sqrt (∑ k : Fin (d + 1), (yf i k - yf j k) ^ 2))
           else -((Real.sqrt (∑ k : Fin (d + 1), (yf i k - yf j k) ^ 2)) ^ (-s))) := by
      unfold rieszEnergy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · have hnorm : ‖(y i : Amb d) - (y j : Amb d)‖ =
            Real.sqrt (∑ k : Fin (d + 1), (yf i k - yf j k) ^ 2) := by
          have h1 : toAmb d (yf i) = (y i : Amb d) := (toAmb d).apply_symm_apply _
          have h2 : toAmb d (yf j) = (y j : Amb d) := (toAmb d).apply_symm_apply _
          rw [← h1, ← h2, norm_sub_toAmb]
        rw [hnorm]
    rw [hlhs, hrhs]
    exact hle

/-! ### 2. Random Averaging Energy Upper Bound -/

private lemma measurePreserving_evalPair {d N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun y : Fin N → S d => (y i, y j))
      (Measure.pi (fun _ : Fin N => sigma d))
      ((sigma d).prod (sigma d)) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hA.prod hB)]
  let Sset : Fin N → Set (S d) := fun k =>
    if k = i then A else if k = j then B else Set.univ
  have hpre : (fun y : Fin N → S d => (y i, y j)) ⁻¹' (A ×ˢ B) = Set.univ.pi Sset := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Sset]
    constructor
    · rintro ⟨hyi, hyj⟩ k
      split_ifs with hki hkj
      · subst hki; exact hyi
      · subst hkj; exact hyj
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin N, sigma d (Sset k) = sigma d A * sigma d B := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, sigma d (Sset k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Sset, hki, hkj, measure_univ]
    rw [hrest, mul_one]
    simp [Sset, hij.symm]
  exact hprod

lemma sigma_singleton_eq_zero {d : ℕ} (hd : 2 ≤ d) (z : S d) : sigma d {z} = 0 := by
  have hcb : Metric.closedBall z (0 : ℝ) = {z} := Metric.closedBall_zero
  rw [← hcb, sigma_closedBall_eq_capArea' hd z le_rfl (by norm_num)]
  simp [capArea]

lemma noAtoms_sigma {d : ℕ} (hd : 2 ≤ d) : NoAtoms (sigma d) := by
  refine NoAtoms.mk' fun A hA_meas hA_pos => ?_
  by_contra hnot
  push Not at hnot
  have hcov : ∀ n : ℕ, ∃ z : S d, sigma d (A \ Metric.closedBall z (1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hpos_r : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun z : S d => Metric.ball z (1 / ((n : ℝ) + 1)))
      (fun _ => Metric.isOpen_ball)
      (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hpos_r⟩)
    have hA_sub : A ⊆ ⋃ z ∈ t, (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) := by
      intro x hx
      have hx' := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hx' ⊢
      obtain ⟨z, hzt, hxz⟩ := hx'
      exact ⟨z, hzt, hx, Metric.ball_subset_closedBall hxz⟩
    have hpos : ∃ z ∈ t, 0 < sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) := by
      by_contra hall
      push Not at hall
      have hzero : sigma d A = 0 := by
        refine le_antisymm ?_ bot_le
        calc sigma d A ≤ sigma d (⋃ z ∈ t, (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1)))) :=
              measure_mono hA_sub
          _ ≤ ∑ z ∈ t, sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) :=
              measure_biUnion_finset_le t _
          _ = 0 := Finset.sum_eq_zero fun z hz => le_antisymm (hall z hz) bot_le
      exact hA_pos.ne' hzero
    obtain ⟨z, _, hz_pos⟩ := hpos
    refine ⟨z, ?_⟩
    have hge : sigma d A ≤ sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) :=
      hnot (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) Set.inter_subset_left hz_pos
    have hfin : sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) ≠ ∞ :=
      measure_ne_top (sigma d) _
    have hdisj : Disjoint (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1)))
        (A \ Metric.closedBall z (1 / ((n : ℝ) + 1))) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hadd : sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) +
        sigma d (A \ Metric.closedBall z (1 / ((n : ℝ) + 1))) = sigma d A := by
      rw [← measure_union hdisj (hA_meas.diff isClosed_closedBall.measurableSet),
        Set.inter_union_sdiff]
    have hle_eq : sigma d (A ∩ Metric.closedBall z (1 / ((n : ℝ) + 1))) = sigma d A :=
      le_antisymm (measure_mono Set.inter_subset_left) hge
    rw [hle_eq] at hadd hfin
    exact ENNReal.add_right_inj hfin |>.mp (by simpa using hadd)
  choose z hz using hcov
  let I : Set (S d) := ⋂ n : ℕ, Metric.closedBall (z n) (1 / ((n : ℝ) + 1))
  have hdiff0 : sigma d (A \ I) = 0 := by
    have heq : A \ I = ⋃ n : ℕ, (A \ Metric.closedBall (z n) (1 / ((n : ℝ) + 1))) := by
      ext x; simp [I, Set.mem_diff, Set.mem_iInter, Set.mem_iUnion]
    rw [heq]
    exact measure_iUnion_null hz
  have hAI_pos : 0 < sigma d (A ∩ I) := by
    have h1 : sigma d A ≤ sigma d (A ∩ I) + sigma d (A \ I) := by
      calc sigma d A = sigma d ((A ∩ I) ∪ (A \ I)) := by rw [Set.inter_union_diff]
        _ ≤ sigma d (A ∩ I) + sigma d (A \ I) := measure_union_le _ _
    rw [hdiff0, add_zero] at h1
    exact lt_of_lt_of_le hA_pos h1
  obtain ⟨x₀, _, hx₀I⟩ := nonempty_of_measure_ne_zero hAI_pos.ne'
  have hI_sub : I ⊆ {x₀} := by
    intro y hy
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hdist_pos : 0 < dist y x₀ := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / dist y x₀)
    have hy_n : dist y (z n) ≤ 1 / ((n : ℝ) + 1) :=
      Metric.mem_closedBall.mp (Set.mem_iInter.mp hy n)
    have hx_n : dist x₀ (z n) ≤ 1 / ((n : ℝ) + 1) :=
      Metric.mem_closedBall.mp (Set.mem_iInter.mp hx₀I n)
    have htri : dist y x₀ ≤ 2 / ((n : ℝ) + 1) := by
      calc dist y x₀ ≤ dist y (z n) + dist (z n) x₀ := dist_triangle _ _ _
        _ = dist y (z n) + dist x₀ (z n) := by rw [dist_comm (z n) x₀]
        _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add hy_n hx_n
        _ = 2 / ((n : ℝ) + 1) := by ring
    have hgt : 2 / ((n : ℝ) + 1) < dist y x₀ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 2 < (n : ℝ) * dist y x₀ := (div_lt_iff₀ hdist_pos).mp hn
      nlinarith
    linarith
  have hle0 : sigma d (A ∩ I) ≤ 0 := by
    calc sigma d (A ∩ I) ≤ sigma d {x₀} := measure_mono (Set.inter_subset_right.trans hI_sub)
      _ = 0 := sigma_singleton_eq_zero hd x₀
  exact (not_le_of_gt hAI_pos) hle0

lemma rieszEnergy_le_uniformPotential {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (_hs0 : 0 < s) (hsd : s < (d : ℝ)) {N : ℕ} (hN : 2 ≤ N)
    {x : Fin N → S d} (hmin : IsMinimizer d s N x) :
    rieszEnergy s x ≤ (N : ℝ) * ((N : ℝ) - 1) * uniformPotential d s := by
  let μ : Measure (Fin N → S d) := Measure.pi (fun _ : Fin N => sigma d)
  haveI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hpair_ne : ∀ i j : Fin N, i ≠ j → ∀ᵐ y ∂μ, y i ≠ y j := by
    intro i j hij
    have hmp := measurePreserving_evalPair (d := d) (N := N) hij
    have hdiag_meas : MeasurableSet {p : S d × S d | p.1 = p.2} :=
      isClosed_diagonal.measurableSet
    have hdiag_zero : ((sigma d).prod (sigma d)) {p : S d × S d | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).mpr
        (ae_of_all _ fun z => ?_)
      change sigma d (Prod.mk z ⁻¹' {p : S d × S d | p.1 = p.2}) = 0
      have hsec : Prod.mk z ⁻¹' {p : S d × S d | p.1 = p.2} = {z} := by
        ext w; simp [eq_comm]
      rw [hsec, sigma_singleton_eq_zero hd z]
    rw [ae_iff]
    have hset : {y : Fin N → S d | ¬ y i ≠ y j} =
        (fun y : Fin N → S d => (y i, y j)) ⁻¹' {p : S d × S d | p.1 = p.2} := by
      ext y; simp
    rw [hset, hmp.measure_preimage hdiag_meas.nullMeasurableSet, hdiag_zero]
  have hinj_ae : ∀ᵐ y ∂μ, Function.Injective y := by
    have hall : ∀ᵐ y ∂μ, ∀ i : Fin N, ∀ j : Fin N, i ≠ j → y i ≠ y j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h => absurd hij h
      · exact (hpair_ne i j hij).mono fun y hy _ => hy
    exact hall.mono fun y hy i j hij => by
      by_contra hne
      exact hy i j hne hij
  have hprod_int :
      Integrable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
        ((sigma d).prod (sigma d)) ∧
      ∫ p : S d × S d, ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s) ∂((sigma d).prod (sigma d)) =
        uniformPotential d s := by
    have hmeas : Measurable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)) :=
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm.measurable.pow_const (-s)
    have hlint : ∫⁻ p : S d × S d,
        ENNReal.ofReal (‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)) ∂((sigma d).prod (sigma d)) =
        ENNReal.ofReal (uniformPotential d s) := by
      rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
      have hinner : ∀ z : S d,
          ∫⁻ w : S d, ENNReal.ofReal (‖(z : Amb d) - (w : Amb d)‖ ^ (-s)) ∂(sigma d) =
            ENNReal.ofReal (uniformPotential d s) := by
        intro z
        have hint_z := integral_riesz_sigma hd hsd z
        have h1 : Integrable (fun w : S d => ‖(z : Amb d) - (w : Amb d)‖ ^ (-s)) (sigma d) :=
          hint_z.1.congr (ae_of_all _ fun w => by dsimp only; rw [norm_sub_rev])
        have h2 : ∫ w : S d, ‖(z : Amb d) - (w : Amb d)‖ ^ (-s) ∂(sigma d) = uniformPotential d s :=
          (integral_congr_ae (ae_of_all _ fun w => by rw [norm_sub_rev])).trans hint_z.2
        rw [← ofReal_integral_eq_lintegral_ofReal h1
          (ae_of_all _ fun w => Real.rpow_nonneg (norm_nonneg _) _), h2]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    have hint : Integrable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
        ((sigma d).prod (sigma d)) := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun p : S d × S d => (‖‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)‖ₑ)) =
          fun p => ENNReal.ofReal (‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)) := by
        ext p
        rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [heq, hlint]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_prod _ hint]
    have hinner2 : ∀ z : S d,
        ∫ w : S d, ‖(z : Amb d) - (w : Amb d)‖ ^ (-s) ∂(sigma d) = uniformPotential d s := fun z =>
      (integral_congr_ae (ae_of_all _ fun w => by rw [norm_sub_rev])).trans
        (integral_riesz_sigma hd hsd z).2
    simp_rw [hinner2, integral_const, probReal_univ, one_smul]
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun y : Fin N → S d =>
        if i = j then (0 : ℝ) else ‖(y i : Amb d) - (y j : Amb d)‖ ^ (-s)) μ ∧
      ∫ y : Fin N → S d,
        (if i = j then (0 : ℝ) else ‖(y i : Amb d) - (y j : Amb d)‖ ^ (-s)) ∂μ =
        if i = j then 0 else uniformPotential d s := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      have hmp := measurePreserving_evalPair (d := d) (N := N) hij
      have hmap_int : Integrable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
          (Measure.map (fun y : Fin N → S d => (y i, y j)) μ) := by
        rw [hmp.map_eq]; exact hprod_int.1
      have hmap_aesm : AEStronglyMeasurable
          (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
          (Measure.map (fun y : Fin N → S d => (y i, y j)) μ) :=
        hmap_int.aestronglyMeasurable
      refine ⟨(integrable_map_measure hmap_aesm hmp.measurable.aemeasurable).mp hmap_int, ?_⟩
      have hcomp := integral_map hmp.measurable.aemeasurable hmap_aesm
      rw [hmp.map_eq, hprod_int.2] at hcomp
      exact hcomp.symm
  have hsum_int : Integrable (fun y : Fin N → S d => rieszEnergy s y) μ := by
    unfold rieszEnergy
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm_int i j).1
  have hsum_eval : ∫ y : Fin N → S d, rieszEnergy s y ∂μ =
      (N : ℝ) * ((N : ℝ) - 1) * uniformPotential d s := by
    unfold rieszEnergy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm_int i j).1]
    have h1 : ∀ i : Fin N,
        ∫ y : Fin N → S d,
          (∑ j : Fin N, if i = j then (0 : ℝ) else ‖(y i : Amb d) - (y j : Amb d)‖ ^ (-s)) ∂μ =
          ((N : ℝ) - 1) * uniformPotential d s := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hterm_int i j).1]
      simp_rw [(hterm_int i _).2]
      have : (∑ j ∈ Finset.univ, if i = j then (0 : ℝ) else uniformPotential d s) =
          ∑ j ∈ Finset.univ.erase i, uniformPotential d s := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        simp only [ite_true, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∫ _ : Fin N → S d, rieszEnergy s x ∂μ ≤ ∫ y : Fin N → S d, rieszEnergy s y ∂μ :=
    integral_mono_ae (integrable_const _) hsum_int (hinj_ae.mono fun y hy => hmin.2 y hy)
  rw [integral_const, probReal_univ, one_smul, hsum_eval] at hle
  exact hle

/-! ### 3. Potentials and Single-Point Optimality -/

/-- Total discrete Riesz potential of a configuration `x` at `y ∈ S d`. -/
noncomputable def totalPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (y : S d) : ℝ :=
  ∑ j : Fin N, ‖(y : Amb d) - (x j : Amb d)‖ ^ (-s)

/-- Deleted-self discrete Riesz potential excluding particle `i`. -/
noncomputable def exclPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (i : Fin N) (y : S d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖(y : Amb d) - (x j : Amb d)‖ ^ (-s)

/-- Anchor potential `a = max_i U_i(x_i)` for `N > 0`. -/
noncomputable def anchorPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (hN : 0 < N) : ℝ :=
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => exclPot s x i (x i))

lemma rieszEnergy_eq_sum_exclPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) :
    rieszEnergy s x = ∑ i : Fin N, exclPot s x i (x i) := by
  unfold rieszEnergy exclPot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj).symm]

lemma exclPot_le_totalPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (i : Fin N) (y : S d) :
    exclPot s x i y ≤ totalPot s x y := by
  unfold exclPot totalPot
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith [Real.rpow_nonneg (norm_nonneg ((y : Amb d) - (x i : Amb d))) (-s)]

lemma exclPot_self_le_anchorPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (hN : 0 < N) (i : Fin N) :
    exclPot s x i (x i) ≤ anchorPot s x hN := by
  unfold anchorPot
  exact Finset.le_sup' (fun k => exclPot s x k (x k)) (Finset.mem_univ i)

lemma exists_eq_anchorPot {d N : ℕ} (s : ℝ) (x : Fin N → S d) (hN : 0 < N) :
    ∃ i : Fin N, exclPot s x i (x i) = anchorPot s x hN := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => exclPot s x k (x k))
  exact ⟨i, hi.symm⟩

lemma exclPot_le_exclPot_of_minimizer {d N : ℕ} {s : ℝ} {x : Fin N → S d}
    (hmin : IsMinimizer d s N x) (i : Fin N) {y : S d} (hy : ∀ j : Fin N, j ≠ i → y ≠ x j) :
    exclPot s x i (x i) ≤ exclPot s x i y := by
  classical
  let x' : Fin N → S d := Function.update x i y
  have hx'_inj : Function.Injective x' := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · exfalso
      subst ha
      change Function.update x a y a = Function.update x a y b at hab
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact hy b hb hab
    · exfalso
      subst hb
      change Function.update x b y a = Function.update x b y b at hab
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact hy a ha hab.symm
    · change Function.update x i y a = Function.update x i y b at hab
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hmin.1 hab
  have hle : rieszEnergy s x ≤ rieszEnergy s x' := hmin.2 x' hx'_inj
  have hdiff : rieszEnergy s x' - rieszEnergy s x =
      2 * (exclPot s x i y - exclPot s x i (x i)) := by
    have hsplit : ∀ z : Fin N → S d,
        rieszEnergy s z =
          2 * exclPot s z i (z i) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            if a = b then (0 : ℝ) else ‖(z a : Amb d) - (z b : Amb d)‖ ^ (-s) := by
      intro z
      unfold rieszEnergy exclPot
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hi_row : (∑ j : Fin N, if i = j then (0 : ℝ) else ‖(z i : Amb d) - (z j : Amb d)‖ ^ (-s)) =
          ∑ j ∈ Finset.univ.erase i, ‖(z i : Amb d) - (z j : Amb d)‖ ^ (-s) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
        refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      have hother :
          (∑ a ∈ Finset.univ.erase i, ∑ j : Fin N,
            if a = j then (0 : ℝ) else ‖(z a : Amb d) - (z j : Amb d)‖ ^ (-s)) =
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            if a = b then (0 : ℝ) else ‖(z a : Amb d) - (z b : Amb d)‖ ^ (-s)) +
          ∑ a ∈ Finset.univ.erase i, ‖(z i : Amb d) - (z a : Amb d)‖ ^ (-s) := by
        have hstep : ∀ a ∈ Finset.univ.erase i,
            (∑ j : Fin N, if a = j then (0 : ℝ) else ‖(z a : Amb d) - (z j : Amb d)‖ ^ (-s)) =
            (∑ b ∈ Finset.univ.erase i,
              if a = b then (0 : ℝ) else ‖(z a : Amb d) - (z b : Amb d)‖ ^ (-s)) +
            ‖(z i : Amb d) - (z a : Amb d)‖ ^ (-s) := by
          intro a ha
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            if_neg (Finset.ne_of_mem_erase ha), norm_sub_rev]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      rw [hi_row, hother]
      ring
    rw [hsplit x', hsplit x]
    have hrest :
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          if a = b then (0 : ℝ) else ‖(x' a : Amb d) - (x' b : Amb d)‖ ^ (-s)) =
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          if a = b then (0 : ℝ) else ‖(x a : Amb d) - (x b : Amb d)‖ ^ (-s)) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      simp [x', Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb]
    have hex : exclPot s x' i (x' i) = exclPot s x i y := by
      unfold exclPot
      simp only [x', Function.update_self]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest, hex]
    ring
  linarith

lemma anchorPot_le_totalPot {d N : ℕ} {s : ℝ} (hN : 0 < N) {x : Fin N → S d}
    (hmin : IsMinimizer d s N x) {y : S d} (hy : ∀ j : Fin N, y ≠ x j) :
    anchorPot s x hN ≤ totalPot s x y := by
  obtain ⟨i, hi⟩ := exists_eq_anchorPot s x hN
  rw [← hi]
  exact (exclPot_le_exclPot_of_minimizer hmin i fun j _ => hy j).trans (exclPot_le_totalPot s x i y)

lemma rieszEnergy_div_le_anchorPot {d N : ℕ} {s : ℝ} (hN : 0 < N) (x : Fin N → S d) :
    rieszEnergy s x / (N : ℝ) ≤ anchorPot s x hN := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos, rieszEnergy_eq_sum_exclPot]
  calc ∑ i : Fin N, exclPot s x i (x i)
      ≤ ∑ _i : Fin N, anchorPot s x hN :=
        Finset.sum_le_sum fun i _ => exclPot_self_le_anchorPot s x hN i
    _ = anchorPot s x hN * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma anchorPot_le_mul_uniformPotential {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (_hs0 : 0 < s) (hsd : s < (d : ℝ)) {N : ℕ} (hN : 1 ≤ N) {x : Fin N → S d}
    (hmin : IsMinimizer d s N x) :
    anchorPot s x (by omega) ≤ ((N : ℝ) - 1) * uniformPotential d s := by
  obtain ⟨i, hi⟩ := exists_eq_anchorPot s x (by omega)
  rw [← hi]
  have hae : ∀ᵐ y ∂(sigma d), exclPot s x i (x i) ≤ exclPot s x i y := by
    have hfin : ∀ j ∈ Finset.univ.erase i, ∀ᵐ y ∂(sigma d), y ≠ x j := by
      intro j _
      rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
      exact sigma_singleton_eq_zero hd (x j)
    have hall : ∀ᵐ y ∂(sigma d), ∀ j ∈ Finset.univ.erase i, y ≠ x j :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hfin
    exact hall.mono fun y hy =>
      exclPot_le_exclPot_of_minimizer hmin i fun j hj => hy j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hint : Integrable (fun y : S d => exclPot s x i y) (sigma d) := by
    unfold exclPot
    refine integrable_finsetSum _ fun j _ => (integral_riesz_sigma hd hsd (x j)).1
  have hle : ∫ _ : S d, exclPot s x i (x i) ∂(sigma d) ≤
      ∫ y : S d, exclPot s x i y ∂(sigma d) :=
    integral_mono_ae (integrable_const _) hint hae
  rw [integral_const, probReal_univ, one_smul] at hle
  refine hle.trans_eq ?_
  unfold exclPot
  rw [integral_finsetSum _ fun j _ => (integral_riesz_sigma hd hsd (x j)).1]
  have hterm : ∀ j : Fin N,
      ∫ y : S d, ‖(y : Amb d) - (x j : Amb d)‖ ^ (-s) ∂(sigma d) = uniformPotential d s :=
    fun j => (integral_riesz_sigma hd hsd (x j)).2
  simp_rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

/-! ### 4. Empirical Measure and Weak-* Equidistribution (§1) -/

/-- Normalized empirical probability measure of an `N`-point configuration on `S d`. -/
noncomputable def empMeasure {d N : ℕ} (x : Fin N → S d) : Measure (S d) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)

lemma isProbabilityMeasure_empMeasure {d N : ℕ} (hN : 0 < N) (x : Fin N → S d) :
    IsProbabilityMeasure (empMeasure x) := by
  constructor
  unfold empMeasure
  rw [Measure.smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N)

noncomputable def empProb {d N : ℕ} (hN : 0 < N) (x : Fin N → S d) : ProbabilityMeasure (S d) :=
  ⟨empMeasure x, isProbabilityMeasure_empMeasure hN x⟩

noncomputable def sigmaProb (d : ℕ) : ProbabilityMeasure (S d) :=
  ⟨sigma d, inferInstance⟩

lemma integral_empMeasure {d N : ℕ} (_hN : 0 < N) (x : Fin N → S d) (f : S d → ℝ) :
    ∫ y : S d, f y ∂(empMeasure x) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) := by
  unfold empMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac]

lemma empMeasure_apply_toReal {d N : ℕ} (_hN : 0 < N) (x : Fin N → S d)
    {A : Set (S d)} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (empMeasure x A).toReal =
      ((Finset.univ.filter (fun i : Fin N => x i ∈ A)).card : ℝ) / (N : ℝ) := by
  unfold empMeasure
  rw [Measure.smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ hA, smul_eq_mul]
  have hsum : (∑ i : Fin N, A.indicator (1 : S d → ℝ≥0∞) (x i)) =
      ((Finset.univ.filter (fun i : Fin N => x i ∈ A)).card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ A <;> simp [hi]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

lemma integral_prod_empMeasure {d N : ℕ} (hN : 0 < N) (x : Fin N → S d)
    (g : S d × S d → ℝ) (hg : Continuous g) :
    ∫ p : S d × S d, g p ∂((empMeasure x).prod (empMeasure x)) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, g (x i, x j) := by
  haveI : IsProbabilityMeasure (empMeasure x) := isProbabilityMeasure_empMeasure hN x
  rw [integral_prod g (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))]
  simp_rw [integral_empMeasure hN x]
  rw [← Finset.mul_sum]
  ring

private lemma empMeasure_trunc_energy_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {N : ℕ} (hN : 2 ≤ N) {x : Fin N → S d}
    (hmin : IsMinimizer d s N x) {M : ℝ} (hM : 0 < M) :
    ∫ p : S d × S d, Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
        ∂((empMeasure x).prod (empMeasure x)) ≤
      M / (N : ℝ) + uniformPotential d s := by
  have hcont : Continuous (fun p : S d × S d =>
      Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
    have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
    have h2 : Continuous (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) :=
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm
    have heq : (fun p : S d × S d => Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘
          (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
      ext p; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp h2
  rw [integral_prod_empMeasure (by omega) x _ hcont]
  have hsum_le : ∑ i : Fin N, ∑ j : Fin N,
      Part3aRieszInv.rieszTrunc M s ‖(x i : Amb d) - (x j : Amb d)‖ ≤
      (N : ℝ) * M + rieszEnergy s x := by
    have hrow : ∀ i : Fin N,
        ∑ j : Fin N, Part3aRieszInv.rieszTrunc M s ‖(x i : Amb d) - (x j : Amb d)‖ ≤
        M + ∑ j : Fin N, if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s) := by
      intro i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j => if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s))
          (Finset.mem_univ i), if_pos rfl, add_zero]
      have hdiag : Part3aRieszInv.rieszTrunc M s ‖(x i : Amb d) - (x i : Amb d)‖ = M := by
        simp [Part3aRieszInv.rieszTrunc]
      rw [hdiag, add_comm]
      gcongr with j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [if_neg hij]
      have hpos : 0 < ‖(x i : Amb d) - (x j : Amb d)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hmin.1 (Subtype.ext h))))
      simp only [Part3aRieszInv.rieszTrunc, not_le.mpr hpos, ite_false]
      exact min_le_right _ _
    calc ∑ i : Fin N, ∑ j : Fin N,
          Part3aRieszInv.rieszTrunc M s ‖(x i : Amb d) - (x j : Amb d)‖
        ≤ ∑ i : Fin N, (M + ∑ j : Fin N,
            if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (N : ℝ) * M + rieszEnergy s x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE := rieszEnergy_le_uniformPotential hd hs0 hsd hN hmin
  have hI_nonneg : 0 ≤ uniformPotential d s := (uniformPotential_pos hd hsd).le
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        Part3aRieszInv.rieszTrunc M s ‖(x i : Amb d) - (x j : Amb d)‖
      ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * M + (N : ℝ) * ((N : ℝ) - 1) * uniformPotential d s) := by
        gcongr; linarith
    _ = M / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) * uniformPotential d s := by
        field_simp [hNpos.ne']
    _ ≤ M / (N : ℝ) + 1 * uniformPotential d s := by
        gcongr
        rw [div_le_one hNpos]
        linarith
    _ = M / (N : ℝ) + uniformPotential d s := by ring

private lemma continuous_integral_rieszTrunc {d : ℕ} {s M : ℝ} (hs0 : 0 < s) (hM : 0 < M)
    (μ : Measure (S d)) [IsFiniteMeasure μ] :
    Continuous (fun a : Amb d => ∫ y : S d, Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖ ∂μ) := by
  have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
  have hcy : ∀ a : Amb d, Continuous (fun y : S d => Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖) := by
    intro a
    have heq : (fun y : S d => Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘ (fun y : S d => ‖a - (y : Amb d)‖) := by
      ext y; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp (continuous_const.sub continuous_subtype_val).norm
  have hca : ∀ y : S d, Continuous (fun a : Amb d => Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖) := by
    intro y
    have heq : (fun a : Amb d => Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘ (fun a : Amb d => ‖a - (y : Amb d)‖) := by
      ext a; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp (continuous_id.sub continuous_const).norm
  refine continuous_of_dominated
    (bound := fun _ => M)
    (fun a => (hcy a).aestronglyMeasurable)
    (fun a => ae_of_all _ fun y => ?_)
    (integrable_const M)
    (ae_of_all _ fun y => hca y)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · unfold Part3aRieszInv.rieszTrunc
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · unfold Part3aRieszInv.rieszTrunc
    split_ifs
    · exact hM.le
    · exact le_min hM.le (Real.rpow_nonneg (norm_nonneg _) _)

private lemma rieszTrunc_double_integral_map {d : ℕ} {s M : ℝ} (hs0 : 0 < s) (hM : 0 < M)
    (ν : ProbabilityMeasure (S d)) :
    let ι : S d → Amb d := Subtype.val
    let μA : Measure (Amb d) := ν.toMeasure.map ι
    ∫ a : Amb d, ∫ b : Amb d, Part3aRieszInv.rieszTrunc M s ‖a - b‖ ∂μA ∂μA =
      ∫ p : S d × S d, Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
        ∂(ν.prod ν).toMeasure := by
  intro ι μA
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hcont_amb : Continuous (fun p : Amb d × Amb d =>
      Part3aRieszInv.rieszTrunc M s ‖p.1 - p.2‖) := by
    have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
    have heq : (fun p : Amb d × Amb d => Part3aRieszInv.rieszTrunc M s ‖p.1 - p.2‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘ (fun p : Amb d × Amb d => ‖p.1 - p.2‖) := by
      ext p; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp (continuous_fst.sub continuous_snd).norm
  have hinner : ∀ a : Amb d,
      ∫ b : Amb d, Part3aRieszInv.rieszTrunc M s ‖a - b‖ ∂μA =
        ∫ y : S d, Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖ ∂ν.toMeasure := fun a =>
    integral_map hι.measurable.aemeasurable
      (hcont_amb.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp_rw [hinner]
  have houter_cont : Continuous (fun a : Amb d =>
      ∫ y : S d, Part3aRieszInv.rieszTrunc M s ‖a - (y : Amb d)‖ ∂ν.toMeasure) :=
    continuous_integral_rieszTrunc hs0 hM ν.toMeasure
  rw [integral_map hι.measurable.aemeasurable houter_cont.aestronglyMeasurable]
  have hcont_S : Continuous (fun p : S d × S d =>
      Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
    have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
    have heq : (fun p : S d × S d => Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘
          (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
      ext p; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have hint_S : Integrable (fun p : S d × S d =>
      Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖)
      (ν.toMeasure.prod ν.toMeasure) :=
    hcont_S.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_eq := (integral_prod (fun p : S d × S d =>
      Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) hint_S).symm
  rw [hprod_eq]
  rfl

private lemma prob_eq_sigma_of_trunc_energy_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ν : ProbabilityMeasure (S d))
    (hν : ∀ M : ℝ, 0 < M →
      ∫ p : S d × S d, Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
        ∂(ν.prod ν).toMeasure ≤ uniformPotential d s) :
    ν = sigmaProb d := by
  haveI : NoAtoms (sigma d) := noAtoms_sigma hd
  let ι : S d → Amb d := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  let μA : Measure (Amb d) := ν.toMeasure.map ι
  let σA : Measure (Amb d) := (sigma d).map ι
  haveI : IsProbabilityMeasure μA :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure σA :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).mpr inferInstance
  haveI : NoAtoms σA := by
    rw [noAtoms_iff_forall_exists]
    intro A hA hpos
    have hpre_meas : MeasurableSet (ι ⁻¹' A) := hι.measurable hA
    have hpre_pos : 0 < sigma d (ι ⁻¹' A) := by
      rwa [Measure.map_apply hι.measurable hA] at hpos
    obtain ⟨t, ht_sub, ht_meas, ht_pos, ht_lt⟩ := NoAtoms.exists_measurable_subset_lt hpre_meas hpre_pos
    refine ⟨ι '' t, ?_, hι.measurableSet_image.mpr ht_meas, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ht_sub hz
    · rw [Measure.map_apply hι.measurable (hι.measurableSet_image.mpr ht_meas),
        Set.preimage_image_eq t hι.injective]
      exact ht_pos
    · rw [Measure.map_apply hι.measurable (hι.measurableSet_image.mpr ht_meas),
        Set.preimage_image_eq t hι.injective, Measure.map_apply hι.measurable hA]
      exact ht_lt
  have hμK : μA (Metric.sphere (0 : Amb d) 1)ᶜ = 0 := by
    rw [Measure.map_apply hι.measurable isClosed_sphere.measurableSet.compl]
    have : ι ⁻¹' (Metric.sphere (0 : Amb d) 1)ᶜ = ∅ := by
      ext z; simp [ι]
    rw [this, measure_empty]
  have hσK : σA (Metric.sphere (0 : Amb d) 1)ᶜ = 0 := by
    rw [Measure.map_apply hι.measurable isClosed_sphere.measurableSet.compl]
    have : ι ⁻¹' (Metric.sphere (0 : Amb d) 1)ᶜ = ∅ := by
      ext z; simp [ι]
    rw [this, measure_empty]
  have hσ_int : ∀ a ∈ Metric.sphere (0 : Amb d) 1,
      Integrable (fun y : Amb d => ‖a - y‖ ^ (-s)) σA := by
    intro a ha
    have hmeas_a : Measurable (fun y : Amb d => ‖a - y‖ ^ (-s)) :=
      (continuous_const.sub continuous_id).norm.measurable.pow_const (-s)
    rw [integrable_map_measure hmeas_a.aestronglyMeasurable hι.measurable.aemeasurable]
    exact (integral_riesz_sigma hd hsd ⟨a, ha⟩).1.congr (ae_of_all _ fun y => by
      change ‖(y : Amb d) - a‖ ^ (-s) = ‖a - (y : Amb d)‖ ^ (-s)
      rw [norm_sub_rev])
  have hσ_pot : ∀ a ∈ Metric.sphere (0 : Amb d) 1,
      ∫ y : Amb d, ‖a - y‖ ^ (-s) ∂σA = uniformPotential d s := by
    intro a ha
    have hmeas_a : Measurable (fun y : Amb d => ‖a - y‖ ^ (-s)) :=
      (continuous_const.sub continuous_id).norm.measurable.pow_const (-s)
    rw [integral_map hι.measurable.aemeasurable hmeas_a.aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ fun y => by
      change ‖a - (y : Amb d)‖ ^ (-s) = ‖(y : Amb d) - a‖ ^ (-s)
      rw [norm_sub_rev])).trans (integral_riesz_sigma hd hsd ⟨a, ha⟩).2
  have hμ_trunc : ∀ M : ℝ, 0 < M →
      ∫ a : Amb d, ∫ b : Amb d, Part3aRieszInv.rieszTrunc M s ‖a - b‖ ∂μA ∂μA ≤
        uniformPotential d s := fun M hM =>
    (rieszTrunc_double_integral_map hs0 hM ν).trans_le (hν M hM)
  have hs_lt_succ : s < ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hAmb_eq : μA = σA :=
    Part3aRieszInv.riesz_energy_eq_of_le_const_pot (m := d + 1) (μ := μA) (ν := σA) (by omega) hs0
      hs_lt_succ (isCompact_sphere (0 : Amb d) 1) hμK hσK hσ_int hσ_pot hμ_trunc
  apply Subtype.ext
  change ν.toMeasure = sigma d
  ext A hA
  have h1 := congrArg (fun m : Measure (Amb d) => m (ι '' A)) hAmb_eq
  rw [Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hA),
    Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hA),
    Set.preimage_image_eq A hι.injective] at h1
  exact h1

/-- Uniform weak-* equidistribution of Riesz minimizers to `sigma d` (§1). -/
theorem minimizer_equidist {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (f : C(S d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → S d, IsMinimizer d s N x →
      |∫ y : S d, f y ∂(empMeasure x) - ∫ y : S d, f y ∂(sigma d)| < ε := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ N : ℕ, k + 2 ≤ N ∧ ∃ x : Fin N → S d,
      IsMinimizer d s N x ∧
      ε ≤ |∫ y : S d, f y ∂(empMeasure x) - ∫ y : S d, f y ∂(sigma d)| :=
    fun k => hnot (k + 2)
  choose N hN x hmin hfar using hseq
  let μ : ℕ → ProbabilityMeasure (S d) := fun k => empProb (by have := hN k; omega) (x k)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν, -, hν_lim⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map μ) Filter.univ_mem
  have hν_tend : Tendsto μ U (𝓝 ν) := hν_lim
  have hprod_tend : Tendsto (fun k => (μ k).prod (μ k)) U (𝓝 (ν.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto).comp (hν_tend.prodMk_nhds hν_tend)
  have hν_trunc : ∀ M : ℝ, 0 < M →
      ∫ p : S d × S d, Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
        ∂(ν.prod ν).toMeasure ≤ uniformPotential d s := by
    intro M hM
    have hcont : Continuous (fun p : S d × S d =>
        Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
      have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
      have heq : (fun p : S d × S d => Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
          (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘
            (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
        ext p; simp [abs_of_nonneg (norm_nonneg _)]
      rw [heq]
      exact h1.comp ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm
    let gM : BoundedContinuousFunction (S d × S d) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
    have hlim_g : Tendsto (fun k => ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure) U
        (𝓝 (∫ p, gM p ∂(ν.prod ν).toMeasure)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_tend) gM
    have hN_atTop : Tendsto (fun k : ℕ => (N k : ℝ)) U atTop := by
      refine Tendsto.mono_left ?_ hU_le
      refine tendsto_atTop_mono (fun k => (by exact_mod_cast (by have := hN k; omega : k ≤ N k)))
        tendsto_natCast_atTop_atTop
    have hrhs_tend : Tendsto (fun k : ℕ => M / (N k : ℝ) + uniformPotential d s) U
        (𝓝 (0 + uniformPotential d s)) :=
      (tendsto_const_nhds.div_atTop hN_atTop).add tendsto_const_nhds
    rw [zero_add] at hrhs_tend
    exact le_of_tendsto_of_tendsto' hlim_g hrhs_tend fun k =>
      empMeasure_trunc_energy_le hd hs0 hsd (by have := hN k; omega) (hmin k) hM
  have hν_eq : ν = sigmaProb d := prob_eq_sigma_of_trunc_energy_le hd hs0 hsd ν hν_trunc
  let fB : BoundedContinuousFunction (S d) ℝ := BoundedContinuousFunction.mkOfCompact f
  have hf_lim : Tendsto (fun k => ∫ y, fB y ∂(μ k).toMeasure) U
      (𝓝 (∫ y, fB y ∂(sigmaProb d).toMeasure)) := by
    rw [← hν_eq]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend) fB
  have hdiff_lim : Tendsto (fun k => |∫ y, f y ∂(empMeasure (x k)) - ∫ y, f y ∂(sigma d)|) U (𝓝 0) := by
    have h1 : Tendsto (fun k => |∫ y, fB y ∂(μ k).toMeasure - ∫ y, fB y ∂(sigmaProb d).toMeasure|) U
        (𝓝 |∫ y, fB y ∂(sigmaProb d).toMeasure - ∫ y, fB y ∂(sigmaProb d).toMeasure|) :=
      (hf_lim.sub tendsto_const_nhds).abs
    simpa [fB, μ, empProb, sigmaProb] using h1
  have hle : ε ≤ 0 := ge_of_tendsto' hdiff_lim hfar
  linarith

private lemma exists_trunc_height_gt {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      uniformPotential d s - ε / 4 <
        ∫ p : S d × S d, Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
          ∂((sigma d).prod (sigma d)) := by
  let I := uniformPotential d s
  have hmono : Tendsto (fun n : ℕ =>
      ∫ p : S d × S d, Part3aRieszInv.rieszTrunc ((n : ℝ) + 1) s ‖(p.1 : Amb d) - (p.2 : Amb d)‖
        ∂((sigma d).prod (sigma d))) atTop (𝓝 I) := by
    have hdom_int : Integrable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
        ((sigma d).prod (sigma d)) := by
      have hmeas : Measurable (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)) :=
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm.measurable.pow_const (-s)
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun p : S d × S d => (‖‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)‖ₑ)) =
          fun p => ENNReal.ofReal (‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)) := by
        ext p; exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
      rw [heq, lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
      have hinner : ∀ z : S d,
          ∫⁻ w : S d, ENNReal.ofReal (‖(z : Amb d) - (w : Amb d)‖ ^ (-s)) ∂(sigma d) =
            ENNReal.ofReal I := by
        intro z
        have h1 : Integrable (fun w : S d => ‖(z : Amb d) - (w : Amb d)‖ ^ (-s)) (sigma d) :=
          (integral_riesz_sigma hd hsd z).1.congr (ae_of_all _ fun w => by dsimp only; rw [norm_sub_rev])
        have h2 : ∫ w : S d, ‖(z : Amb d) - (w : Amb d)‖ ^ (-s) ∂(sigma d) = I :=
          (integral_congr_ae (ae_of_all _ fun w => by rw [norm_sub_rev])).trans
            (integral_riesz_sigma hd hsd z).2
        rw [← ofReal_integral_eq_lintegral_ofReal h1
          (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _), h2]
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hI_eq : I = ∫ p : S d × S d, ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)
        ∂((sigma d).prod (sigma d)) := by
      rw [integral_prod _ hdom_int]
      have hinner2 : ∀ z : S d,
          ∫ w : S d, ‖(z : Amb d) - (w : Amb d)‖ ^ (-s) ∂(sigma d) = I := fun z =>
        (integral_congr_ae (ae_of_all _ fun w => by rw [norm_sub_rev])).trans
          (integral_riesz_sigma hd hsd z).2
      simp_rw [hinner2, integral_const, probReal_univ, one_smul]
    have hne : ∀ᵐ p : S d × S d ∂((sigma d).prod (sigma d)), p.1 ≠ p.2 := by
      rw [ae_iff]
      have hmeas_d : MeasurableSet {p : S d × S d | ¬ p.1 ≠ p.2} := by
        rw [show {p : S d × S d | ¬ p.1 ≠ p.2} = Set.diagonal (S d) by ext p; simp [Set.diagonal]]
        exact isClosed_diagonal.measurableSet
      rw [Measure.prod_apply hmeas_d]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_d)).mpr
        (ae_of_all _ fun z => ?_)
      change sigma d (Prod.mk z ⁻¹' {p : S d × S d | ¬ p.1 ≠ p.2}) = 0
      have : Prod.mk z ⁻¹' {p : S d × S d | ¬ p.1 ≠ p.2} = {z} := by ext w; simp [eq_comm]
      rw [this, sigma_singleton_eq_zero hd]
    rw [hI_eq]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s))
      (fun n => ?_) hdom_int (fun n => ?_) ?_
    · have h1 := Part3aRieszInv.continuous_rieszTrunc (by positivity : (0 : ℝ) < (n : ℝ) + 1) hs0
      have heq : (fun p : S d × S d =>
            Part3aRieszInv.rieszTrunc ((n : ℝ) + 1) s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
          (fun r : ℝ => Part3aRieszInv.rieszTrunc ((n : ℝ) + 1) s |r|) ∘
            (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
        ext p; simp [abs_of_nonneg (norm_nonneg _)]
      rw [heq]
      exact (h1.comp ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm).aestronglyMeasurable
    · exact hne.mono fun p hp => by
        have hpos : 0 < ‖(p.1 : Amb d) - (p.2 : Amb d)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hp (Subtype.ext h)))
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · simp only [Part3aRieszInv.rieszTrunc, not_le.mpr hpos, ite_false]
          exact min_le_right _ _
        · simp only [Part3aRieszInv.rieszTrunc, not_le.mpr hpos, ite_false]
          exact le_min (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · exact hne.mono fun p hp => by
        have hpos : 0 < ‖(p.1 : Amb d) - (p.2 : Amb d)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hp (Subtype.ext h)))
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (‖(p.1 : Amb d) - (p.2 : Amb d)‖ ^ (-s)))
          fun n hn => ?_
        simp only [Part3aRieszInv.rieszTrunc, not_le.mpr hpos, ite_false]
        exact min_eq_right (le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : _ ≤ n + 1)))
  have hev := (tendsto_order.mp hmono).1 (I - ε / 4) (by linarith)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- Energy and anchor potential converge uniformly to `uniformPotential d s` (§1–§2). -/
theorem rieszEnergy_and_anchorPot_tendsto {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (hN2 : 2 ≤ N), ∀ x : Fin N → S d, IsMinimizer d s N x →
      |rieszEnergy s x / ((N : ℝ) * ((N : ℝ) - 1)) - uniformPotential d s| < ε ∧
      |anchorPot s x (by omega) / (N : ℝ) - uniformPotential d s| < ε := by
  let I := uniformPotential d s
  have hI_pos : 0 < I := uniformPotential_pos hd hsd
  obtain ⟨M, hM, hM_gt⟩ := exists_trunc_height_gt hd hs0 hsd hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ (N : ℕ) (hNk : k + 2 ≤ N), ∃ x : Fin N → S d,
      IsMinimizer d s N x ∧
      (ε ≤ |rieszEnergy s x / ((N : ℝ) * ((N : ℝ) - 1)) - I| ∨
        ε ≤ |anchorPot s x (by omega) / (N : ℝ) - I|) := by
    intro k
    obtain ⟨N, hNk, hN2, x, hmin, hbad⟩ := hnot (k + 2)
    refine ⟨N, hNk, x, hmin, ?_⟩
    by_contra hgood
    push Not at hgood
    exact absurd hgood.2 (not_lt.mpr (hbad hgood.1))
  choose N hN x hmin hbad using hseq
  let μ : ℕ → ProbabilityMeasure (S d) := fun k => empProb (by have := hN k; omega) (x k)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν, -, hν_lim⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map μ) Filter.univ_mem
  have hν_tend : Tendsto μ U (𝓝 ν) := hν_lim
  have hprod_tend : Tendsto (fun k => (μ k).prod (μ k)) U (𝓝 (ν.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto).comp (hν_tend.prodMk_nhds hν_tend)
  have hN_atTop : Tendsto (fun k : ℕ => (N k : ℝ)) U atTop :=
    Tendsto.mono_left (tendsto_atTop_mono (fun k => by exact_mod_cast (by have := hN k; omega : k ≤ N k))
      tendsto_natCast_atTop_atTop) hU_le
  have hν_eq : ν = sigmaProb d := prob_eq_sigma_of_trunc_energy_le hd hs0 hsd ν fun M' hM' => by
    have hcont : Continuous (fun p : S d × S d =>
        Part3aRieszInv.rieszTrunc M' s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
      have h1 := Part3aRieszInv.continuous_rieszTrunc hM' hs0
      have heq : (fun p : S d × S d => Part3aRieszInv.rieszTrunc M' s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
          (fun r : ℝ => Part3aRieszInv.rieszTrunc M' s |r|) ∘
            (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
        ext p; simp [abs_of_nonneg (norm_nonneg _)]
      rw [heq]
      exact h1.comp ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm
    let gM' : BoundedContinuousFunction (S d × S d) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_tend) gM'
    have hrhs : Tendsto (fun k : ℕ => M' / (N k : ℝ) + I) U (𝓝 (0 + I)) :=
      (tendsto_const_nhds.div_atTop hN_atTop).add tendsto_const_nhds
    rw [zero_add] at hrhs
    exact le_of_tendsto_of_tendsto' hlim hrhs fun k =>
      empMeasure_trunc_energy_le hd hs0 hsd (by have := hN k; omega) (hmin k) hM'
  have hcontM : Continuous (fun p : S d × S d =>
      Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
    have h1 := Part3aRieszInv.continuous_rieszTrunc hM hs0
    have heq : (fun p : S d × S d => Part3aRieszInv.rieszTrunc M s ‖(p.1 : Amb d) - (p.2 : Amb d)‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc M s |r|) ∘
          (fun p : S d × S d => ‖(p.1 : Amb d) - (p.2 : Amb d)‖) := by
      ext p; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact h1.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  let gM : BoundedContinuousFunction (S d × S d) ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hcontM⟩
  have hlimM : Tendsto (fun k => ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure) U
      (𝓝 (∫ p, gM p ∂((sigma d).prod (sigma d)))) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_tend) gM
    rw [hν_eq] at h
    exact h
  have hM_gt' : I - ε / 4 < ∫ p, gM p ∂((sigma d).prod (sigma d)) := hM_gt
  have hev_gM : ∀ᶠ k in U, I - ε / 2 < ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure :=
    (tendsto_order.mp hlimM).1 (I - ε / 2) (by linarith)
  have hev_big : ∀ᶠ k in U, (4 * (M + I) / ε + 2) < (N k : ℝ) :=
    (tendsto_atTop.mp hN_atTop) (4 * (M + I) / ε + 3) |>.mono fun k hk => by linarith
  have hev_all := hev_gM.and hev_big
  obtain ⟨k, hgk, hbig⟩ := hev_all.exists
  have hNk2 : 2 ≤ N k := by have := hN k; omega
  have hNpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1 : (0 : ℝ) < (N k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hNk2
    linarith
  -- Lower bound on rieszEnergy from gM
  have hE_ge : (N k : ℝ) ^ 2 * (∫ p, gM p ∂((μ k).prod (μ k)).toMeasure) - (N k : ℝ) * M ≤
      rieszEnergy s (x k) := by
    have h1 := integral_prod_empMeasure (by omega : 0 < N k) (x k) gM hcontM
    change ∫ p, gM p ∂((empMeasure (x k)).prod (empMeasure (x k))) = _ at h1
    rw [show ((μ k).prod (μ k)).toMeasure = (empMeasure (x k)).prod (empMeasure (x k)) from rfl, h1]
    have hcancel : (N k : ℝ) ^ 2 * (((N k : ℝ) ^ 2)⁻¹ * ∑ i : Fin (N k), ∑ j : Fin (N k),
        gM (x k i, x k j)) = ∑ i : Fin (N k), ∑ j : Fin (N k), gM (x k i, x k j) := by
      field_simp [hNpos.ne']
    rw [hcancel]
    have hrow : ∀ i : Fin (N k),
        ∑ j : Fin (N k), gM (x k i, x k j) ≤
          M + ∑ j : Fin (N k), if i = j then (0 : ℝ) else ‖(x k i : Amb d) - (x k j : Amb d)‖ ^ (-s) := by
      intro i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j => if i = j then (0 : ℝ) else ‖(x k i : Amb d) - (x k j : Amb d)‖ ^ (-s))
          (Finset.mem_univ i), if_pos rfl, add_zero]
      have hdiag : gM (x k i, x k i) = M := by simp [gM, Part3aRieszInv.rieszTrunc]
      rw [hdiag, add_comm]
      gcongr with j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [if_neg hij]
      have hpos : 0 < ‖(x k i : Amb d) - (x k j : Amb d)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij ((hmin k).1 (Subtype.ext h))))
      simp only [gM, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Part3aRieszInv.rieszTrunc, not_le.mpr hpos, ite_false]
      exact min_le_right _ _
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at htot
    change ∑ i : Fin (N k), ∑ j : Fin (N k), gM (x k i, x k j) ≤
      (N k : ℝ) * M + rieszEnergy s (x k) at htot
    linarith
  have hE_up : rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1)) ≤ I := by
    rw [div_le_iff₀ (mul_pos hNpos hNm1)]
    have h1 := rieszEnergy_le_uniformPotential hd hs0 hsd hNk2 (hmin k)
    change rieszEnergy s (x k) ≤ (N k : ℝ) * ((N k : ℝ) - 1) * I at h1
    linarith
  have hMN : M / (N k : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hNpos]
    have h4 : 4 * (M + I) < ε * (N k : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : 4 * (M + I) / ε < (N k : ℝ))
      linarith
    linarith
  have hIN : I / (N k : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hNpos]
    have h4 : 4 * (M + I) < ε * (N k : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : 4 * (M + I) / ε < (N k : ℝ))
      linarith
    linarith
  have hE_lo : I - 3 * ε / 4 < rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1)) := by
    by_cases hpos_diff : 0 ≤ ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - M / (N k : ℝ)
    · have hdiv_ge : (N k : ℝ) / ((N k : ℝ) - 1) * (∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - M / (N k : ℝ)) ≤
          rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1)) := by
        have heq : (N k : ℝ) / ((N k : ℝ) - 1) * (∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - M / (N k : ℝ)) =
            ((N k : ℝ) ^ 2 * ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - (N k : ℝ) * M) /
              ((N k : ℝ) * ((N k : ℝ) - 1)) := by field_simp [hNpos.ne', hNm1.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right hE_ge (mul_pos hNpos hNm1).le
      have h1_le : (1 : ℝ) ≤ (N k : ℝ) / ((N k : ℝ) - 1) := by
        rw [one_le_div hNm1]; linarith
      have hprod_ge : ∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - M / (N k : ℝ) ≤
          (N k : ℝ) / ((N k : ℝ) - 1) * (∫ p, gM p ∂((μ k).prod (μ k)).toMeasure - M / (N k : ℝ)) := by
        nlinarith
      linarith
    · push Not at hpos_diff
      have hE_nn : 0 ≤ rieszEnergy s (x k) := by
        unfold rieszEnergy
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (norm_nonneg _) _
      have hdiv_nn : 0 ≤ rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1)) :=
        div_nonneg hE_nn (mul_pos hNpos hNm1).le
      linarith
  have hA_up : anchorPot s (x k) (by omega) / (N k : ℝ) ≤ I := by
    rw [div_le_iff₀ hNpos]
    have h1 := anchorPot_le_mul_uniformPotential hd hs0 hsd (by omega : 1 ≤ N k) (hmin k)
    nlinarith
  have hA_lo : I - ε < anchorPot s (x k) (by omega) / (N k : ℝ) := by
    have h1 := rieszEnergy_div_le_anchorPot (s := s) (by omega : 0 < N k) (x k)
    have h2 : rieszEnergy s (x k) / ((N k : ℝ) * (N k : ℝ)) ≤ anchorPot s (x k) (by omega) / (N k : ℝ) := by
      rw [show rieszEnergy s (x k) / ((N k : ℝ) * (N k : ℝ)) =
        (rieszEnergy s (x k) / (N k : ℝ)) / (N k : ℝ) by ring]
      exact div_le_div_of_nonneg_right h1 hNpos.le
    have h3 : ((N k : ℝ) - 1) / (N k : ℝ) * (I - 3 * ε / 4) <
        rieszEnergy s (x k) / ((N k : ℝ) * (N k : ℝ)) := by
      have heq : rieszEnergy s (x k) / ((N k : ℝ) * (N k : ℝ)) =
          ((N k : ℝ) - 1) / (N k : ℝ) * (rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1))) := by
        field_simp [hNpos.ne', hNm1.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_left hE_lo (div_pos hNm1 hNpos)
    have h4 : ((N k : ℝ) - 1) / (N k : ℝ) * (I - 3 * ε / 4) =
        I - 3 * ε / 4 - I / (N k : ℝ) + (3 * ε / 4) / (N k : ℝ) := by
      field_simp [hNpos.ne']; ring
    have h5 : 0 ≤ (3 * ε / 4) / (N k : ℝ) := by positivity
    linarith
  rcases hbad k with hbadE | hbadA
  · have hlt : |rieszEnergy s (x k) / ((N k : ℝ) * ((N k : ℝ) - 1)) - I| < ε :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hlt : |anchorPot s (x k) (by omega) / (N k : ℝ) - I| < ε :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Uniform convergence of closed-cap empirical counts on all radii `r ∈ [r₀, 2]` (§1). -/
theorem uniform_cap_count_tendsto {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → S d, IsMinimizer d s N x →
      ∀ z : S d, ∀ r : ℝ, r₀ ≤ r → r ≤ 2 →
        |((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) /
            (N : ℝ) - (sigma d (Metric.closedBall z r)).toReal| < δ := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ N : ℕ, k + 2 ≤ N ∧ ∃ x : Fin N → S d, IsMinimizer d s N x ∧
      ∃ z : S d, ∃ r : ℝ, r₀ ≤ r ∧ r ≤ 2 ∧
        δ ≤ |((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) /
            (N : ℝ) - (sigma d (Metric.closedBall z r)).toReal| := by
    intro k
    obtain ⟨N, hNk, x, hmin, z, r, hr1, hr2, hbad⟩ := hnot (k + 2)
    exact ⟨N, hNk, x, hmin, z, r, hr1, hr2, hbad⟩
  choose N hN x hmin z r hr1 hr2 hbad using hseq
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨zStar, -, hz_lim⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map z) Filter.univ_mem
  have hIcc : IsCompact (Set.Icc r₀ 2) := isCompact_Icc
  obtain ⟨rStar, hrStar_mem, hr_lim⟩ := hIcc.ultrafilter_le_nhds' (U.map r)
    (by
      rw [Ultrafilter.mem_map]
      exact Filter.univ_mem' fun k => ⟨hr1 k, hr2 k⟩)
  -- Continuous dependence of cap area on radius
  have hA_cont : Continuous (fun t : ℝ => capArea d t / capArea d 2) := by
    have hcap_cont : Continuous (capArea d) := by
      unfold capArea
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hcw_cont : Continuous (capWeight d) := by
        unfold capWeight
        refine (continuous_id.pow (d - 1)).mul ?_
        have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        refine Continuous.rpow_const (continuous_const.sub ((continuous_id.pow 2).div_const 4)) ?_
        intro _
        exact Or.inr hexp
      exact (intervalIntegral.continuous_primitive (fun a b => hcw_cont.intervalIntegrable a b) 0).continuousAt
    exact hcap_cont.div_const (capArea d 2)
  -- Pick η > 0 so that capArea(rStar + 2η)/A(2) - capArea(rStar - 2η)/A(2) < δ/3
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < r₀ / 4 ∧
      capArea d (min 2 (rStar + 2 * η)) / capArea d 2 -
        capArea d (max 0 (rStar - 2 * η)) / capArea d 2 < δ / 3 := by
    have h1 : Tendsto (fun η : ℝ =>
        capArea d (min 2 (rStar + 2 * η)) / capArea d 2 -
          capArea d (max 0 (rStar - 2 * η)) / capArea d 2) (𝓝 0)
        (𝓝 (capArea d (min 2 (rStar + 2 * 0)) / capArea d 2 -
          capArea d (max 0 (rStar - 2 * 0)) / capArea d 2)) :=
      ((hA_cont.comp (continuous_const.min (continuous_const.add (continuous_const.mul continuous_id)))).sub
        (hA_cont.comp (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))))).continuousAt
    have hzero : capArea d (min 2 (rStar + 2 * 0)) / capArea d 2 -
        capArea d (max 0 (rStar - 2 * 0)) / capArea d 2 = 0 := by
      rw [mul_zero, add_zero, sub_zero, min_eq_right hrStar_mem.2,
        max_eq_right (le_trans hr₀.le hrStar_mem.1), sub_self]
    rw [hzero] at h1
    have hmem := (Metric.tendsto_nhds.mp h1) (δ / 3) (by positivity)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hmem
    let η := min (ρ / 2) (r₀ / 8)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    have hdist : dist η 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlt := hρ_sub hdist
    rw [Real.dist_eq, sub_zero] at hlt
    exact lt_of_le_of_lt (le_abs_self _) hlt
  obtain ⟨η, hη, hη_r0, hη_gap⟩ := hη_exists
  -- Two continuous bump cutoffs bracketing the cap around zStar
  let φHi : C(S d, ℝ) :=
    ⟨fun y => max 0 (min 1 ((rStar + 2 * η - ‖(y : Amb d) - (zStar : Amb d)‖) / η)),
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_subtype_val.sub continuous_const).norm).div_const η))⟩
  let φLo : C(S d, ℝ) :=
    ⟨fun y => max 0 (min 1 ((rStar - η - ‖(y : Amb d) - (zStar : Amb d)‖) / η)),
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_subtype_val.sub continuous_const).norm).div_const η))⟩
  have hφHi_bounds : ∀ y : S d, 0 ≤ φHi y ∧ φHi y ≤ 1 := fun y => by
    simp only [φHi, ContinuousMap.coe_mk]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφLo_bounds : ∀ y : S d, 0 ≤ φLo y ∧ φLo y ≤ 1 := fun y => by
    simp only [φLo, ContinuousMap.coe_mk]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφHi_one : ∀ y : S d, ‖(y : Amb d) - (zStar : Amb d)‖ ≤ rStar + η → φHi y = 1 := by
    intro y hy
    simp only [φHi, ContinuousMap.coe_mk]
    have h1 : 1 ≤ (rStar + 2 * η - ‖(y : Amb d) - (zStar : Amb d)‖) / η := by
      rw [le_div_iff₀ hη]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hφHi_zero : ∀ y : S d, rStar + 2 * η ≤ ‖(y : Amb d) - (zStar : Amb d)‖ → φHi y = 0 := by
    intro y hy
    simp only [φHi, ContinuousMap.coe_mk]
    have h1 : (rStar + 2 * η - ‖(y : Amb d) - (zStar : Amb d)‖) / η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hφLo_one : ∀ y : S d, ‖(y : Amb d) - (zStar : Amb d)‖ ≤ rStar - 2 * η → φLo y = 1 := by
    intro y hy
    simp only [φLo, ContinuousMap.coe_mk]
    have h1 : 1 ≤ (rStar - η - ‖(y : Amb d) - (zStar : Amb d)‖) / η := by
      rw [le_div_iff₀ hη]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hφLo_zero : ∀ y : S d, rStar - η ≤ ‖(y : Amb d) - (zStar : Amb d)‖ → φLo y = 0 := by
    intro y hy
    simp only [φLo, ContinuousMap.coe_mk]
    have h1 : (rStar - η - ‖(y : Amb d) - (zStar : Amb d)‖) / η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hσ_φHi : ∫ y : S d, φHi y ∂(sigma d) ≤ capArea d (min 2 (rStar + 2 * η)) / capArea d 2 := by
    have hle : ∀ y : S d, φHi y ≤
        (Metric.closedBall zStar (min 2 (rStar + 2 * η))).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall zStar (min 2 (rStar + 2 * η))
      · rw [Set.indicator_of_mem hy]; exact (hφHi_bounds y).2
      · rw [Set.indicator_of_notMem hy]
        have hle2 : ‖(y : Amb d) - (zStar : Amb d)‖ ≤ 2 := norm_sub_le_two_on_sphere y zStar
        have hge : rStar + 2 * η ≤ ‖(y : Amb d) - (zStar : Amb d)‖ := by
          have hy' : ‖(y : Amb d) - (zStar : Amb d)‖ ≤ 2 →
              rStar + 2 * η < ‖(y : Amb d) - (zStar : Amb d)‖ := by
            simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, not_le] using hy
          exact (hy' hle2).le
        rw [hφHi_zero y hge]
    have hint1 : Integrable (fun y : S d => φHi y) (sigma d) :=
      φHi.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        ((Metric.closedBall zStar (min 2 (rStar + 2 * η))).indicator (fun _ => (1 : ℝ))) (sigma d) :=
      (integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet
    have hmin_nn : 0 ≤ min 2 (rStar + 2 * η) := le_min (by norm_num) (by linarith [hrStar_mem.1])
    calc ∫ y : S d, φHi y ∂(sigma d)
        ≤ ∫ y : S d, (Metric.closedBall zStar (min 2 (rStar + 2 * η))).indicator
            (fun _ => (1 : ℝ)) y ∂(sigma d) := integral_mono hint1 hint2 hle
      _ = (sigma d (Metric.closedBall zStar (min 2 (rStar + 2 * η)))).toReal := by
          rw [integral_indicator_const (1 : ℝ) isClosed_closedBall.measurableSet, smul_eq_mul,
            mul_one]; rfl
      _ = capArea d (min 2 (rStar + 2 * η)) / capArea d 2 := by
          rw [sigma_closedBall_eq_capArea' hd zStar hmin_nn (min_le_left _ _),
            ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hmin_nn (min_le_left _ _))
              (capArea_two_pos hd).le)]
  have hσ_φLo : capArea d (max 0 (rStar - 2 * η)) / capArea d 2 ≤ ∫ y : S d, φLo y ∂(sigma d) := by
    have hle : ∀ y : S d,
        (Metric.closedBall zStar (max 0 (rStar - 2 * η))).indicator (fun _ => (1 : ℝ)) y ≤
          φLo y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall zStar (max 0 (rStar - 2 * η))
      · rw [Set.indicator_of_mem hy]
        have hdist : ‖(y : Amb d) - (zStar : Amb d)‖ ≤ max 0 (rStar - 2 * η) := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy
        have hpos_r : 0 ≤ rStar - 2 * η := by linarith [hrStar_mem.1]
        rw [max_eq_right hpos_r] at hdist
        rw [hφLo_one y hdist]
      · rw [Set.indicator_of_notMem hy]; exact (hφLo_bounds y).1
    have hint1 : Integrable
        ((Metric.closedBall zStar (max 0 (rStar - 2 * η))).indicator (fun _ => (1 : ℝ))) (sigma d) :=
      (integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet
    have hint2 : Integrable (fun y : S d => φLo y) (sigma d) :=
      φLo.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmax_le2 : max 0 (rStar - 2 * η) ≤ 2 := max_le (by norm_num) (by linarith [hrStar_mem.2])
    calc capArea d (max 0 (rStar - 2 * η)) / capArea d 2
        = (sigma d (Metric.closedBall zStar (max 0 (rStar - 2 * η)))).toReal := by
          rw [sigma_closedBall_eq_capArea' hd zStar (le_max_left _ _) hmax_le2,
            ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (le_max_left _ _) hmax_le2)
              (capArea_two_pos hd).le)]
      _ = ∫ y : S d, (Metric.closedBall zStar (max 0 (rStar - 2 * η))).indicator
            (fun _ => (1 : ℝ)) y ∂(sigma d) := by
          rw [integral_indicator_const (1 : ℝ) isClosed_closedBall.measurableSet, smul_eq_mul,
            mul_one]; rfl
      _ ≤ ∫ y : S d, φLo y ∂(sigma d) := integral_mono hint1 hint2 hle
  -- Apply minimizer_equidist to φHi and φLo
  obtain ⟨N1, hN1⟩ := minimizer_equidist hd hs0 hsd φHi (by positivity : 0 < δ / 3)
  obtain ⟨N2, hN2⟩ := minimizer_equidist hd hs0 hsd φLo (by positivity : 0 < δ / 3)
  have hev_z : ∀ᶠ k in U, ‖(z k : Amb d) - (zStar : Amb d)‖ < η / 2 := by
    have h1 := (Metric.tendsto_nhds.mp hz_lim) (η / 2) (by positivity)
    exact h1.mono fun k hk => by simpa [Subtype.dist_eq, dist_eq_norm] using hk
  have hev_r : ∀ᶠ k in U, |r k - rStar| < η / 2 := by
    have h1 := (Metric.tendsto_nhds.mp hr_lim) (η / 2) (by positivity)
    exact h1.mono fun k hk => by simpa [Real.dist_eq] using hk
  have hev_N : ∀ᶠ k in U, max N1 N2 ≤ N k := by
    have h1 : ∀ᶠ k : ℕ in atTop, max N1 N2 ≤ N k :=
      eventually_atTop.mpr ⟨max N1 N2, fun k hk => by have := hN k; omega⟩
    exact hU_le h1
  have hev_Ar : ∀ᶠ k in U,
      |capArea d (r k) / capArea d 2 - capArea d rStar / capArea d 2| < δ / 3 := by
    have h1 := (hA_cont.continuousAt.tendsto.comp hr_lim)
    exact ((Metric.tendsto_nhds.mp h1) (δ / 3) (by positivity)).mono fun k hk => by
      simpa [Real.dist_eq] using hk
  obtain ⟨k, ⟨⟨⟨hzk, hrk⟩, hNk⟩, hArk⟩⟩ := (((hev_z.and hev_r).and hev_N).and hev_Ar).exists
  have hNpos : 0 < N k := by have := hN k; omega
  have hHi_k := hN1 (N k) (le_trans (le_max_left _ _) hNk) (x k) (hmin k)
  have hLo_k := hN2 (N k) (le_trans (le_max_right _ _) hNk) (x k) (hmin k)
  -- Sandwich the empirical cap count between ∫ φLo d(empMeasure) and ∫ φHi d(empMeasure)
  let cnt_k : ℝ :=
    ((Finset.univ.filter (fun i : Fin (N k) => ‖(x k i : Amb d) - (z k : Amb d)‖ ≤ r k)).card : ℝ) /
      (N k : ℝ)
  have hcnt_le : cnt_k ≤ ∫ y : S d, φHi y ∂(empMeasure (x k)) := by
    simp only [cnt_k]
    rw [integral_empMeasure hNpos (x k), div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have htri : ‖(x k i : Amb d) - (zStar : Amb d)‖ ≤ rStar + η := by
        calc ‖(x k i : Amb d) - (zStar : Amb d)‖
            = ‖((x k i : Amb d) - (z k : Amb d)) + ((z k : Amb d) - (zStar : Amb d))‖ := by
              congr 1; abel
          _ ≤ ‖(x k i : Amb d) - (z k : Amb d)‖ + ‖(z k : Amb d) - (zStar : Amb d)‖ :=
              norm_add_le _ _
          _ ≤ r k + η / 2 := by linarith
          _ ≤ rStar + η := by linarith [(abs_lt.mp hrk).2]
      rw [hφHi_one (x k i) htri]; norm_num
    · exact (hφHi_bounds (x k i)).1
  have hcnt_ge : ∫ y : S d, φLo y ∂(empMeasure (x k)) ≤ cnt_k := by
    simp only [cnt_k]
    rw [integral_empMeasure hNpos (x k), ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact (hφLo_bounds (x k i)).2.trans_eq (by norm_num)
    · push Not at hi
      have htri : rStar - η ≤ ‖(x k i : Amb d) - (zStar : Amb d)‖ := by
        have h1 : ‖(x k i : Amb d) - (z k : Amb d)‖ ≤
            ‖(x k i : Amb d) - (zStar : Amb d)‖ + ‖(z k : Amb d) - (zStar : Amb d)‖ := by
          calc ‖(x k i : Amb d) - (z k : Amb d)‖
              = ‖((x k i : Amb d) - (zStar : Amb d)) - ((z k : Amb d) - (zStar : Amb d))‖ := by
                congr 1; abel
            _ ≤ ‖(x k i : Amb d) - (zStar : Amb d)‖ + ‖(z k : Amb d) - (zStar : Amb d)‖ :=
                norm_sub_le _ _
        linarith [(abs_lt.mp hrk).1]
      rw [hφLo_zero (x k i) htri]
  have hσ_eq : (sigma d (Metric.closedBall (z k) (r k))).toReal = capArea d (r k) / capArea d 2 := by
    rw [sigma_closedBall_eq_capArea' hd (z k) (le_trans hr₀.le (hr1 k)) (hr2 k),
      ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (le_trans hr₀.le (hr1 k)) (hr2 k))
        (capArea_two_pos hd).le)]
  have hA_mono_lo : capArea d (max 0 (rStar - 2 * η)) / capArea d 2 ≤ capArea d rStar / capArea d 2 :=
    div_le_div_of_nonneg_right
      (capArea_mono hd (le_max_left _ _) (max_le (le_trans hr₀.le hrStar_mem.1) (by linarith))
        hrStar_mem.2) (capArea_two_pos hd).le
  have hA_mono_hi : capArea d rStar / capArea d 2 ≤ capArea d (min 2 (rStar + 2 * η)) / capArea d 2 :=
    div_le_div_of_nonneg_right
      (capArea_mono hd (le_trans hr₀.le hrStar_mem.1) (le_min hrStar_mem.2 (by linarith))
        (min_le_left _ _)) (capArea_two_pos hd).le
  have hdiff_lt : |cnt_k - (sigma d (Metric.closedBall (z k) (r k))).toReal| < δ := by
    rw [hσ_eq, abs_lt]
    constructor
    · linarith [(abs_lt.mp hLo_k).1, (abs_lt.mp hArk).2, hσ_φLo, hcnt_ge, hA_mono_hi, hη_gap]
    · linarith [(abs_lt.mp hHi_k).2, (abs_lt.mp hArk).1, hσ_φHi, hcnt_le, hA_mono_lo, hη_gap]
  linarith [hbad k]

/-! ### 5. Anomalous Scale `hAnom`, `KAnom`, Covering, and Packing (§1) -/

/-- Empirical-to-expected count ratio in the closed chordal ball `closedBall z r`. -/
noncomputable def capRatio (d N : ℕ) (x : Fin N → S d) (z : S d) (r : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) /
    ((N : ℝ) * (sigma d (Metric.closedBall z r)).toReal)

/-- Set of radii `r ∈ (0, 2]` where some closed ball has ratio outside `[1/2, 2]`. -/
def anomRadii (d N : ℕ) (x : Fin N → S d) : Set ℝ :=
  {r : ℝ | 0 < r ∧ r ≤ 2 ∧ ∃ z : S d, capRatio d N x z r < 1 / 2 ∨ 2 < capRatio d N x z r}

/-- Anomalous scale `h = max(h0, sup anomRadii)`. -/
noncomputable def hAnom (d N : ℕ) (x : Fin N → S d) : ℝ :=
  max (h0 d N) (sSup (anomRadii d N x))

/-- Effective local particle multiplicity `K = N * h ^ d ≥ 1`. -/
noncomputable def KAnom (d N : ℕ) (x : Fin N → S d) : ℝ :=
  (N : ℝ) * (hAnom d N x) ^ d

lemma anomRadii_bddAbove (d N : ℕ) (x : Fin N → S d) : BddAbove (anomRadii d N x) :=
  ⟨2, fun _ hr => hr.2.1⟩

lemma h0_le_hAnom (d N : ℕ) (x : Fin N → S d) : h0 d N ≤ hAnom d N x :=
  le_max_left _ _

lemma hAnom_pos {d N : ℕ} (hN : 0 < N) (x : Fin N → S d) : 0 < hAnom d N x :=
  lt_of_lt_of_le (h0_pos hN) (h0_le_hAnom d N x)

lemma hAnom_le_two {d N : ℕ} (hN : 1 ≤ N) (x : Fin N → S d) : hAnom d N x ≤ 2 := by
  unfold hAnom
  refine max_le ((h0_le_one hN).trans (by norm_num)) ?_
  by_cases hne : (anomRadii d N x).Nonempty
  · exact csSup_le hne fun r hr => hr.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

lemma one_le_KAnom {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N) (x : Fin N → S d) :
    1 ≤ KAnom d N x := by
  unfold KAnom
  have h1 : (h0 d N) ^ d ≤ (hAnom d N x) ^ d :=
    pow_le_pow_left₀ (h0_pos hN).le (h0_le_hAnom d N x) d
  have h2 : (N : ℝ) * (h0 d N) ^ d = 1 := by
    rw [h0_pow_d hd hN, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  nlinarith [Nat.cast_pos (α := ℝ).mpr hN]

lemma KAnom_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N) (x : Fin N → S d) : 0 < KAnom d N x :=
  lt_of_lt_of_le zero_lt_one (one_le_KAnom hd hN x)

lemma capRatio_mem_Icc_of_gt_hAnom {d N : ℕ} (x : Fin N → S d)
    {r : ℝ} (hgt : hAnom d N x < r) (hr2 : r ≤ 2) (hN : 0 < N) (z : S d) :
    1 / 2 ≤ capRatio d N x z r ∧ capRatio d N x z r ≤ 2 := by
  have hrpos : 0 < r := lt_trans (hAnom_pos hN x) hgt
  have hnot : r ∉ anomRadii d N x := by
    intro hmem
    have hle : r ≤ sSup (anomRadii d N x) := le_csSup (anomRadii_bddAbove d N x) hmem
    have hle2 : sSup (anomRadii d N x) ≤ hAnom d N x := le_max_right _ _
    linarith
  simp only [anomRadii, Set.mem_setOf_eq, not_and, not_exists, not_or, not_lt] at hnot
  exact hnot hrpos hr2 z

/-- Anomalous scale `hAnom d N x → 0` uniformly over all minimizers (§1). -/
theorem hAnom_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → S d, IsMinimizer d s N x → hAnom d N x ≤ ε := by
  let r₀ := min ε 1
  have hr₀ : 0 < r₀ := lt_min hε zero_lt_one
  have hr₀_le2 : r₀ ≤ 2 := le_trans (min_le_right _ _) (by norm_num)
  have hA0 : 0 < capArea d r₀ / capArea d 2 :=
    div_pos (capArea_pos hd hr₀ hr₀_le2) (capArea_two_pos hd)
  obtain ⟨N1, hN1⟩ := uniform_cap_count_tendsto hd hs0 hsd hr₀ (by positivity : 0 < (capArea d r₀ / capArea d 2) / 2)
  -- Also ensure h0 d N ≤ ε for N ≥ N2
  obtain ⟨N2, hN2⟩ := exists_nat_gt (ε ^ (-(d : ℝ)))
  refine ⟨max (max N1 N2) 2, fun N hN x hmin => ?_⟩
  have hN1_le : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2_le : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 0 < N := by omega
  unfold hAnom
  refine max_le ?_ ?_
  · unfold h0
    have h1 : ε ^ (-(d : ℝ)) < (N : ℝ) := lt_of_lt_of_le hN2 (by exact_mod_cast hN2_le)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h2 : ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ≤ (ε ^ (-(d : ℝ))) ^ (-(1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) h1.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hdpos.le)
    have h3 : (ε ^ (-(d : ℝ))) ^ (-(1 : ℝ) / (d : ℝ)) = ε := by
      rw [← Real.rpow_mul hε.le,
        show -(d : ℝ) * (-(1 : ℝ) / (d : ℝ)) = 1 by field_simp [hdpos.ne'], Real.rpow_one]
    linarith
  · by_cases hne : (anomRadii d N x).Nonempty
    · refine csSup_le hne fun r hr => ?_
      by_contra hgt
      push Not at hgt
      have hr_ge : r₀ ≤ r := le_trans (min_le_left _ _) hgt.le
      obtain ⟨z, hz⟩ := hr.2.2
      have hcnt := hN1 N hN1_le x hmin z r hr_ge hr.2.1
      have hσ_eq : (sigma d (Metric.closedBall z r)).toReal = capArea d r / capArea d 2 := by
        rw [sigma_closedBall_eq_capArea' hd z hr.1.le hr.2.1,
          ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hr.1.le hr.2.1) (capArea_two_pos hd).le)]
      have hσ_ge : capArea d r₀ / capArea d 2 ≤ (sigma d (Metric.closedBall z r)).toReal := by
        rw [hσ_eq]
        exact div_le_div_of_nonneg_right (capArea_mono hd hr₀.le hr_ge hr.2.1) (capArea_two_pos hd).le
      have hσ_pos : 0 < (sigma d (Metric.closedBall z r)).toReal := lt_of_lt_of_le hA0 hσ_ge
      have hratio_eq : capRatio d N x z r =
          (((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) /
            (N : ℝ)) / (sigma d (Metric.closedBall z r)).toReal := by
        unfold capRatio; ring
      have h1 : |capRatio d N x z r - 1| < 1 / 2 := by
        rw [hratio_eq, show ((((Finset.univ.filter (fun i : Fin N =>
              ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) / (N : ℝ)) /
              (sigma d (Metric.closedBall z r)).toReal - 1) =
            ((((Finset.univ.filter (fun i : Fin N =>
              ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) / (N : ℝ)) -
              (sigma d (Metric.closedBall z r)).toReal) /
              (sigma d (Metric.closedBall z r)).toReal by field_simp [hσ_pos.ne'],
          abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]
        linarith
      rcases hz with hlt | hgt'
      · linarith [(abs_lt.mp h1).1]
      · linarith [(abs_lt.mp h1).2]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hε.le

/-- Coarse covering at scale `r > hAnom` (in particular `r = 2 * hAnom`): every ball contains at
least one particle (§1). -/
lemma card_closedBall_ge_one_of_gt_hAnom {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → S d) (z : S d) {r : ℝ} (hr : hAnom d N x < r) :
    1 ≤ (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card := by
  by_cases hr2 : r ≤ 2
  · have hratio := (capRatio_mem_Icc_of_gt_hAnom x hr hr2 (by omega) z).1
    have hrpos : 0 < r := lt_trans (hAnom_pos (by omega) x) hr
    have hσ_pos : 0 < (sigma d (Metric.closedBall z r)).toReal := by
      rw [sigma_closedBall_eq_capArea' hd z hrpos.le hr2,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hrpos.le hr2) (capArea_two_pos hd).le)]
      exact div_pos (capArea_pos hd hrpos hr2) (capArea_two_pos hd)
    have hden_pos : 0 < (N : ℝ) * (sigma d (Metric.closedBall z r)).toReal :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hσ_pos
    unfold capRatio at hratio
    rw [le_div_iff₀ hden_pos] at hratio
    have hpos : (0 : ℝ) <
        ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) := by
      linarith
    exact_mod_cast (Nat.cast_pos.mp hpos)
  · push Not at hr2
    have hmem : (⟨0, by omega⟩ : Fin N) ∈
        Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (norm_sub_le_two_on_sphere (x ⟨0, by omega⟩) z).trans hr2.le
    exact Finset.one_le_card.mpr ⟨_, hmem⟩

/-- Coarse packing bound at scale `t * hAnom` for all `t ≥ 1`: at most `C * KAnom * t ^ d`
particles (§1). -/
lemma card_closedBall_le_of_hAnom {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (x : Fin N → S d) (z : S d) {t : ℝ}, 1 ≤ t →
      ((Finset.univ.filter (fun i : Fin N =>
          ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * hAnom d N x)).card : ℝ) ≤
        C * KAnom d N x * t ^ d := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcap⟩ := capArea_bounds hd
  refine ⟨max 1 (2 * c₂ * (2 : ℝ) ^ d), by positivity, ?_⟩
  intro N hN x z t ht
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hth : t * h ≤ 1
  · have hr2 : 2 * (t * h) ≤ 2 := by linarith
    have hgt : h < 2 * (t * h) := by nlinarith
    have hratio := (capRatio_mem_Icc_of_gt_hAnom x hgt hr2 (by omega) z).2
    have hsub : (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card ≤
        (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 * (t * h))).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
    have hσ_eq : (sigma d (Metric.closedBall z (2 * (t * h)))).toReal =
        capArea d (2 * (t * h)) / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd z (by positivity) hr2,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (by positivity) hr2) (capArea_two_pos hd).le)]
    have hσ_pos : 0 < (sigma d (Metric.closedBall z (2 * (t * h)))).toReal := by
      rw [hσ_eq]
      exact div_pos (capArea_pos hd (by positivity) hr2) (capArea_two_pos hd)
    have hden_pos : 0 < (N : ℝ) * (sigma d (Metric.closedBall z (2 * (t * h)))).toReal :=
      mul_pos hNpos hσ_pos
    unfold capRatio at hratio
    rw [div_le_iff₀ hden_pos] at hratio
    have hσ_le : (sigma d (Metric.closedBall z (2 * (t * h)))).toReal ≤ c₂ * (2 * (t * h)) ^ d := by
      rw [hσ_eq]
      exact (hcap (2 * (t * h)) (by positivity) hr2).2
    have hcard_le : ((Finset.univ.filter (fun i : Fin N =>
        ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card : ℝ) ≤
        2 * c₂ * (2 : ℝ) ^ d * KAnom d N x * t ^ d := by
      calc ((Finset.univ.filter (fun i : Fin N =>
              ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card : ℝ)
          ≤ ((Finset.univ.filter (fun i : Fin N =>
              ‖(x i : Amb d) - (z : Amb d)‖ ≤ 2 * (t * h))).card : ℝ) := by exact_mod_cast hsub
        _ ≤ 2 * ((N : ℝ) * (sigma d (Metric.closedBall z (2 * (t * h)))).toReal) := hratio
        _ ≤ 2 * ((N : ℝ) * (c₂ * (2 * (t * h)) ^ d)) := by gcongr
        _ = 2 * c₂ * (2 : ℝ) ^ d * ((N : ℝ) * h ^ d) * t ^ d := by rw [mul_pow, mul_pow]; ring
        _ = 2 * c₂ * (2 : ℝ) ^ d * KAnom d N x * t ^ d := rfl
    calc ((Finset.univ.filter (fun i : Fin N =>
            ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card : ℝ)
        ≤ 2 * c₂ * (2 : ℝ) ^ d * KAnom d N x * t ^ d := hcard_le
      _ ≤ max 1 (2 * c₂ * (2 : ℝ) ^ d) * KAnom d N x * t ^ d := by
          have hK0 : 0 ≤ KAnom d N x := (KAnom_pos (by omega) (by omega) x).le
          have ht0 : 0 ≤ t ^ d := by positivity
          have hKt : 0 ≤ KAnom d N x * t ^ d := mul_nonneg hK0 ht0
          nlinarith [le_max_right 1 (2 * c₂ * (2 : ℝ) ^ d)]
  · push Not at hth
    have hcard_le_N : ((Finset.univ.filter (fun i : Fin N =>
        ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card : ℝ) ≤ (N : ℝ) := by
      have : (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card ≤
          N := by
        simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ
          (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)
      exact_mod_cast this
    have h1_le_th : (1 : ℝ) ≤ (t * h) ^ d := one_le_pow₀ hth.le
    have hN_le : (N : ℝ) ≤ KAnom d N x * t ^ d := by
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (t * h) ^ d := mul_le_mul_of_nonneg_left h1_le_th hNpos.le
        _ = KAnom d N x * t ^ d := by unfold KAnom; rw [mul_pow]; ring
    calc ((Finset.univ.filter (fun i : Fin N =>
            ‖(x i : Amb d) - (z : Amb d)‖ ≤ t * h)).card : ℝ)
        ≤ 1 * KAnom d N x * t ^ d := by linarith
      _ ≤ max 1 (2 * c₂ * (2 : ℝ) ^ d) * KAnom d N x * t ^ d := by
          have hK0 : 0 ≤ KAnom d N x := (KAnom_pos (by omega) (by omega) x).le
          have ht0 : 0 ≤ t ^ d := by positivity
          have hKt : 0 ≤ KAnom d N x * t ^ d := mul_nonneg hK0 ht0
          nlinarith [le_max_left 1 (2 * c₂ * (2 : ℝ) ^ d)]

/-- When `KAnom d N x > 1`, there exists an anomalous closed ball of radius `r ∈ ((1 - δ) h, h]`
with center `z` avoiding all antipodes `-x_i`, whose density ratio stays outside `[2/3, 3/2]` (§1). -/
lemma exists_anom_ball_avoiding_antipodes {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → S d) (hK : 1 < KAnom d N x) (hsmall : hAnom d N x ≤ 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ (z : S d) (r : ℝ),
      (∀ i : Fin N, (x i : Amb d) ≠ -(z : Amb d)) ∧
      (1 - 2 * δ) * hAnom d N x < r ∧ r ≤ (1 + δ) * hAnom d N x ∧
      (capRatio d N x z r < 2 / 3 ∨ 3 / 2 < capRatio d N x z r) := by
  set h := hAnom d N x
  have hh : 0 < h := hAnom_pos (by omega) x
  have hlt_h : h0 d N < h := by
    by_contra hle
    push Not at hle
    have heq : h = h0 d N := le_antisymm hle (h0_le_hAnom d N x)
    have hK1 : KAnom d N x = 1 := by
      unfold KAnom
      change (N : ℝ) * h ^ d = 1
      rw [heq, h0_pow_d (by omega) (by omega), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    linarith
  have hsSup_eq : sSup (anomRadii d N x) = h := by
    have hdef : h = max (h0 d N) (sSup (anomRadii d N x)) := rfl
    rw [hdef] at hlt_h ⊢
    rcases max_cases (h0 d N) (sSup (anomRadii d N x)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exfalso; linarith
    · exact heq.symm
  have hne : (anomRadii d N x).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hsSup_eq
    linarith
  obtain ⟨r₀, hr₀_mem, hr₀_gt⟩ := exists_lt_of_lt_csSup hne (by rw [hsSup_eq]; nlinarith : (1 - δ) * h < sSup (anomRadii d N x))
  have hr₀_le : r₀ ≤ h := hsSup_eq ▸ le_csSup (anomRadii_bddAbove d N x) hr₀_mem
  obtain ⟨z₀, hz₀⟩ := hr₀_mem.2.2
  -- Choose ε_p > 0 tiny so that perturbing z₀ by < ε_p keeps ratio < 2/3 or > 3/2
  have hA_cont : Continuous (fun t : ℝ => capArea d t / capArea d 2) := by
    unfold capArea
    have hcw : Continuous (capWeight d) := by
      unfold capWeight
      refine (continuous_id.pow (d - 1)).mul ?_
      have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact Continuous.rpow_const (continuous_const.sub ((continuous_id.pow 2).div_const 4))
        fun _ => Or.inr hexp
    exact (continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.continuous_primitive (fun a b => hcw.intervalIntegrable a b) 0).continuousAt).div_const _
  have hA_r0_pos : 0 < capArea d r₀ / capArea d 2 :=
    div_pos (capArea_pos hd hr₀_mem.1 hr₀_mem.2.1) (capArea_two_pos hd)
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousAt_iff.mp (hA_cont.continuousAt (x := r₀))
    ((capArea d r₀ / capArea d 2) / 4) (by positivity)
  let ρ := min (min (η / 2) (δ * h / 2)) (r₀ / 4)
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by linarith [hr₀_mem.1])
  -- Pick z ∈ ball z₀ ρ on S d avoiding the finite set {-x_i}
  have hz_exists : ∃ z : S d, ‖(z : Amb d) - (z₀ : Amb d)‖ < ρ ∧
      ∀ i : Fin N, (x i : Amb d) ≠ -(z : Amb d) := by
    have hρ_le2 : ρ ≤ 2 := by
      have : ρ ≤ r₀ / 4 := min_le_right _ _
      linarith [hr₀_mem.2.1]
    have hball_pos : 0 < sigma d (Metric.ball z₀ ρ) := by
      rw [sigma_ball_eq_capArea' hd z₀ hρ_pos.le hρ_le2]
      exact ENNReal.ofReal_pos.mpr
        (div_pos (capArea_pos hd hρ_pos hρ_le2) (capArea_two_pos hd))
    let anti : Fin N → S d := fun i =>
      ⟨-(x i : Amb d), by
        rw [Metric.mem_sphere, dist_zero_right, norm_neg]
        have hi := (x i).2
        rwa [Metric.mem_sphere, dist_zero_right] at hi⟩
    let bad : Set (S d) := ⋃ i : Fin N, {anti i}
    have hbad_zero : sigma d bad = 0 := by
      refine le_antisymm ?_ bot_le
      calc sigma d bad ≤ ∑ i : Fin N, sigma d {anti i} :=
            measure_iUnion_fintype_le _ _
        _ = 0 := by simp [sigma_singleton_eq_zero hd]
    have hdiff_pos : 0 < sigma d (Metric.ball z₀ ρ \ bad) := by
      rw [measure_sdiff_null hbad_zero]
      exact hball_pos
    obtain ⟨z, hz_ball, hz_nbad⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
    refine ⟨z, by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hz_ball, fun i hneg => ?_⟩
    apply hz_nbad
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_singleton_iff.mpr ?_⟩
    apply Subtype.ext
    change (z : Amb d) = -(x i : Amb d)
    rw [hneg, neg_neg]
  obtain ⟨z, hz_dist, hz_anti⟩ := hz_exists
  have hρ_le_δh : ρ ≤ δ * h / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_η : ρ ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_le_r0 : ρ ≤ r₀ / 4 := min_le_right _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hz₀ with hlt | hgt
  · -- Underdense: shrink radius to r = r₀ - ρ so closedBall z r ⊆ closedBall z₀ r₀
    let r := r₀ - ρ
    have hr_pos : 0 < r := by linarith
    have hr_le2 : r ≤ 2 := by linarith [hr₀_mem.2.1]
    have hr_bounds : (1 - 2 * δ) * h < r ∧ r ≤ (1 + δ) * h := ⟨by nlinarith, by nlinarith⟩
    have hA_close : |capArea d r / capArea d 2 - capArea d r₀ / capArea d 2| <
        (capArea d r₀ / capArea d 2) / 4 := by
      have hd_r : |r - r₀| = ρ := by
        rw [show r - r₀ = -ρ by ring, abs_neg, abs_of_pos hρ_pos]
      have := hη_cont (by rw [Real.dist_eq, hd_r]; linarith)
      simpa [Real.dist_eq] using this
    have hσ_r : (sigma d (Metric.closedBall z r)).toReal = capArea d r / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd z hr_pos.le hr_le2,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hr_pos.le hr_le2) (capArea_two_pos hd).le)]
    have hσ_r0 : (sigma d (Metric.closedBall z₀ r₀)).toReal = capArea d r₀ / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd z₀ hr₀_mem.1.le hr₀_mem.2.1,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hr₀_mem.1.le hr₀_mem.2.1) (capArea_two_pos hd).le)]
    have hσ_ge : (3 / 4) * (sigma d (Metric.closedBall z₀ r₀)).toReal <
        (sigma d (Metric.closedBall z r)).toReal := by
      rw [hσ_r, hσ_r0]; linarith [(abs_lt.mp hA_close).1]
    have hcard_le : (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card ≤
        (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z₀ : Amb d)‖ ≤ r₀)).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      calc ‖(x i : Amb d) - (z₀ : Amb d)‖
          = ‖((x i : Amb d) - (z : Amb d)) + ((z : Amb d) - (z₀ : Amb d))‖ := by congr 1; abel
        _ ≤ ‖(x i : Amb d) - (z : Amb d)‖ + ‖(z : Amb d) - (z₀ : Amb d)‖ := norm_add_le _ _
        _ ≤ r + ρ := by linarith
        _ = r₀ := by ring
    refine ⟨z, r, hz_anti, hr_bounds.1, hr_bounds.2, Or.inl ?_⟩
    unfold capRatio at hlt ⊢
    have hσ0_pos : 0 < (sigma d (Metric.closedBall z₀ r₀)).toReal := hσ_r0 ▸ hA_r0_pos
    have hσ_pos : 0 < (sigma d (Metric.closedBall z r)).toReal := by linarith
    rw [div_lt_iff₀ (mul_pos hNpos hσ_pos)]
    rw [div_lt_iff₀ (mul_pos hNpos hσ0_pos)] at hlt
    have hcard_r : ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z₀ : Amb d)‖ ≤ r₀)).card : ℝ) := by
      exact_mod_cast hcard_le
    nlinarith
  · -- Overdense: enlarge radius to r = r₀ + ρ so closedBall z₀ r₀ ⊆ closedBall z r
    let r := r₀ + ρ
    have hr_pos : 0 < r := by linarith [hr₀_mem.1]
    have hr_le2 : r ≤ 2 := by nlinarith
    have hr_bounds : (1 - 2 * δ) * h < r ∧ r ≤ (1 + δ) * h := ⟨by nlinarith, by nlinarith⟩
    have hA_close : |capArea d r / capArea d 2 - capArea d r₀ / capArea d 2| <
        (capArea d r₀ / capArea d 2) / 4 := by
      have hd_r : |r - r₀| = ρ := by
        rw [show r - r₀ = ρ by ring, abs_of_pos hρ_pos]
      have := hη_cont (by rw [Real.dist_eq, hd_r]; linarith)
      simpa [Real.dist_eq] using this
    have hσ_r : (sigma d (Metric.closedBall z r)).toReal = capArea d r / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd z hr_pos.le hr_le2,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hr_pos.le hr_le2) (capArea_two_pos hd).le)]
    have hσ_r0 : (sigma d (Metric.closedBall z₀ r₀)).toReal = capArea d r₀ / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd z₀ hr₀_mem.1.le hr₀_mem.2.1,
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd hr₀_mem.1.le hr₀_mem.2.1) (capArea_two_pos hd).le)]
    have hσ_le : (sigma d (Metric.closedBall z r)).toReal <
        (5 / 4) * (sigma d (Metric.closedBall z₀ r₀)).toReal := by
      rw [hσ_r, hσ_r0]; linarith [(abs_lt.mp hA_close).2]
    have hcard_ge : (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z₀ : Amb d)‖ ≤ r₀)).card ≤
        (Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      calc ‖(x i : Amb d) - (z : Amb d)‖
          = ‖((x i : Amb d) - (z₀ : Amb d)) - ((z : Amb d) - (z₀ : Amb d))‖ := by congr 1; abel
        _ ≤ ‖(x i : Amb d) - (z₀ : Amb d)‖ + ‖(z : Amb d) - (z₀ : Amb d)‖ := norm_sub_le _ _
        _ ≤ r₀ + ρ := by linarith
        _ = r := rfl
    refine ⟨z, r, hz_anti, hr_bounds.1, hr_bounds.2, Or.inr ?_⟩
    unfold capRatio at hgt ⊢
    have hσ0_pos : 0 < (sigma d (Metric.closedBall z₀ r₀)).toReal := hσ_r0 ▸ hA_r0_pos
    have hσ_pos : 0 < (sigma d (Metric.closedBall z r)).toReal := by
      rw [hσ_r]
      exact div_pos (capArea_pos hd hr_pos hr_le2) (capArea_two_pos hd)
    rw [lt_div_iff₀ (mul_pos hNpos hσ_pos)]
    rw [lt_div_iff₀ (mul_pos hNpos hσ0_pos)] at hgt
    have hcard_r : ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z₀ : Amb d)‖ ≤ r₀)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin N => ‖(x i : Amb d) - (z : Amb d)‖ ≤ r)).card : ℝ) := by
      exact_mod_cast hcard_ge
    nlinarith

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
