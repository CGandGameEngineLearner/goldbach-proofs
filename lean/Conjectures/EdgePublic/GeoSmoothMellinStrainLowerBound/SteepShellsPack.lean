import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepNearest
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldStar
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfold

/-!
  Packing bounds for bad Delaunay balls, degree caps, and equivariance of
  discrete hexagonal unfoldings (LB5/LB6 helper module).
  Follows EDGE-Public D1/paper.md sections LB5 and LB6.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real MeasureTheory
open scoped BigOperators Classical

/-- A vertex `i` has a bad ball of radius `D` if some edge `u-v` within chord distance `D`
    of `x i` is bad (`|edgeLen x u v - 1| > 1/100`). -/
def badBall (n : ℕ) (x : Fin n → X) (D : ℝ) (i : Fin n) : Prop :=
  ∃ u v : Fin n, edge x u v ∧ H n * chord (x i) (x u) ≤ D ∧ badEdge x u v

lemma badBall_mono {n : ℕ} {x : Fin n → X} {D1 D2 : ℝ} (h : D1 ≤ D2) {i : Fin n}
    (hb : badBall n x D1 i) : badBall n x D2 i := by
  obtain ⟨u, v, he, hch, hbad⟩ := hb
  exact ⟨u, v, he, hch.trans h, hbad⟩

/-- Packing bound: at most `((2*D + q) / q)^2` points of a `q`-separated net lie in a
    rescaled chord ball of radius `D` around any point `z ∈ S^2`. -/
lemma cap_point_card_le {n : ℕ} {x : Fin n → X} {q Q D : ℝ}
    (hx : net q Q n x) (hn : 0 < n) (hq : 0 < q) (hD : 0 ≤ D)
    {z : X} (hz : sphere z) :
    ((Finset.univ.filter (fun i : Fin n => H n * chord (x i) z ≤ D)).card : ℝ) ≤
      ((2 * D + q) / q) ^ 2 := by
  have hHp : 0 < H n := H_pos hn
  have h2H : ∀ u v : X, sphere u → sphere v → H n * chord u v ≤ 2 * H n := fun u v hu hv => by
    have hsq : chord u v ^ 2 ≤ 4 := by
      rw [chord_sq_sphere hu hv]
      have hdm : -1 ≤ dot u v := by
        nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2),
          show dot u u = 1 from hu, show dot v v = 1 from hv,
          show dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 by unfold dot; simp [Fin.sum_univ_three],
          show dot u u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 by unfold dot; simp [Fin.sum_univ_three]; ring,
          show dot v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 by unfold dot; simp [Fin.sum_univ_three]; ring]
      linarith only [hdm]
    have hle2 : chord u v ≤ 2 := by nlinarith only [hsq, chord_nonneg u v]
    nlinarith only [hle2, hHp]
  let S : Finset (Fin n) := Finset.univ.filter (fun i => H n * chord (x i) z ≤ D)
  have hmeas_cap : ∀ (c : X) (r : ℝ), MeasurableSet {y : X | H n * chord c y ≤ r} := fun c r =>
    measurableSet_le (measurable_const.mul (Continuous.measurable (by
      exact Real.continuous_sqrt.comp (by
        have h : (fun y : X => ∑ k : Fin 3, (c k - y k) ^ 2) =
            fun y : X => (c 0 - y 0) ^ 2 + (c 1 - y 1) ^ 2 + (c 2 - y 2) ^ 2 := by
          ext y; simp [Fin.sum_univ_three]
        rw [h]; fun_prop)))) measurable_const
  by_cases hD_big : 2 * H n ≤ D + q / 2
  · have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
    by_cases hS1 : S.card ≤ 1
    · have h1 : (1 : ℝ) ≤ ((2 * D + q) / q) ^ 2 := by
        have : 1 ≤ (2 * D + q) / q := by rw [le_div_iff₀ hq]; linarith only [hD]
        nlinarith only [this]
      exact le_trans (by exact_mod_cast hS1) h1
    · have hq2_le : q / 2 ≤ 2 * H n := by
        obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hS1)
        have h1 := hx.2.1 i j hij
        have h2 := h2H (x i) (x j) (hx.1.1 i) (hx.1.1 j)
        linarith only [h1, h2, hq]
      have hle_eps : ∀ ε : ℝ, 0 < ε → ε < q / 2 →
          (S.card : ℝ) * (q / 2 - ε) ^ 2 ≤ (2 * H n) ^ 2 := fun ε hε hεq => by
        have hpe : Set.Pairwise (↑S : Set (Fin n)) (fun i j =>
            Disjoint {y : X | H n * chord (x i) y ≤ q / 2 - ε}
                     {y : X | H n * chord (x j) y ≤ q / 2 - ε}) := by
          intro i _ j _ hij
          refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i) y (x j)) hHp.le
          rw [mul_add, chord_symm y (x j)] at htri
          change H n * chord (x i) y ≤ q / 2 - ε at hy1
          change H n * chord (x j) y ≤ q / 2 - ε at hy2
          linarith only [htri, hy1, hy2, hx.2.1 i j hij, hε]
        have hce : ∀ i : Fin n,
            4 * Real.pi * H n ^ 2 * (s2Prob {y : X | H n * chord (x i) y ≤ q / 2 - ε}).toReal =
              Real.pi * (q / 2 - ε) ^ 2 := fun i =>
          s2Prob_cap_area (hx.1.1 i) hn (by linarith only [hεq]) (by linarith only [hq2_le, hε])
        have hse : (∑ i ∈ S, (s2Prob {y : X | H n * chord (x i) y ≤ q / 2 - ε}).toReal) ≤ 1 := by
          have hu := measure_biUnion_finset (μ := s2Prob) hpe (fun i _ => hmeas_cap (x i) _)
          have hle1 : s2Prob (⋃ i ∈ S, {y : X | H n * chord (x i) y ≤ q / 2 - ε}) ≤ 1 :=
            (measure_mono (Set.subset_univ _)).trans_eq measure_univ
          have hto := ENNReal.toReal_mono ENNReal.one_ne_top (hu.symm.le.trans hle1)
          rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ENNReal.toReal_one] at hto
          exact hto
        have hm := mul_le_mul_of_nonneg_left hse (show 0 ≤ 4 * Real.pi * H n ^ 2 by positivity)
        rw [Finset.mul_sum, mul_one] at hm; simp_rw [hce] at hm
        rw [Finset.sum_const, nsmul_eq_mul] at hm
        nlinarith only [hm, Real.pi_pos]
      have hcard_q2 : (S.card : ℝ) * (q / 2) ^ 2 ≤ (2 * H n) ^ 2 := by
        by_contra hgt; push Not at hgt
        set δ := (S.card : ℝ) * (q / 2) ^ 2 - (2 * H n) ^ 2
        have hδ : 0 < δ := sub_pos.mpr hgt
        set ε := min (q / 4) (δ / (2 * (S.card : ℝ) * q))
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        have hε_lt : ε < q / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hq])
        have hε_bd : ε ≤ δ / (2 * (S.card : ℝ) * q) := min_le_right _ _
        have hmul_ε : (S.card : ℝ) * q * ε ≤ δ / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hε_bd (show 0 ≤ (S.card : ℝ) * q by positivity)
          have h2 : (S.card : ℝ) * q * (δ / (2 * (S.card : ℝ) * q)) = δ / 2 := by
            field_simp [hSpos.ne', hq.ne']
          linarith only [h1, h2]
        have hstep := hle_eps ε hε_pos hε_lt
        have hδ_eq : δ = (S.card : ℝ) * (q / 2) ^ 2 - (2 * H n) ^ 2 := rfl
        nlinarith only [hstep, hmul_ε, mul_nonneg hSpos.le (sq_nonneg ε), hδ, hδ_eq]
      have h4 : (2 * H n) ^ 2 ≤ (D + q / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hD_big 2
      rw [show (2 * D + q) / q = (D + q / 2) / (q / 2) by field_simp [hq.ne'], div_pow,
        le_div_iff₀ (by positivity)]
      linarith only [hcard_q2, h4]
  · push Not at hD_big
    have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
    have hle_eps : ∀ ε : ℝ, 0 < ε → ε < q / 2 →
        (S.card : ℝ) * (q / 2 - ε) ^ 2 ≤ (D + q / 2) ^ 2 := fun ε hε hεq => by
      have hpe : Set.Pairwise (↑S : Set (Fin n)) (fun i j =>
          Disjoint {y : X | H n * chord (x i) y ≤ q / 2 - ε}
                   {y : X | H n * chord (x j) y ≤ q / 2 - ε}) := by
        intro i _ j _ hij
        refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
        have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i) y (x j)) hHp.le
        rw [mul_add, chord_symm y (x j)] at htri
        change H n * chord (x i) y ≤ q / 2 - ε at hy1
        change H n * chord (x j) y ≤ q / 2 - ε at hy2
        linarith only [htri, hy1, hy2, hx.2.1 i j hij, hε]
      have hsub_u : (⋃ i ∈ S, {y : X | H n * chord (x i) y ≤ q / 2 - ε}) ⊆
          {y : X | H n * chord z y ≤ D + q / 2} := by
        intro y hy
        obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
        have hiz := (Finset.mem_filter.mp hi).2
        have htri := mul_le_mul_of_nonneg_left (chord_triangle z (x i) y) hHp.le
        rw [mul_add, chord_symm z (x i)] at htri
        change H n * chord (x i) y ≤ q / 2 - ε at hyi
        change H n * chord z y ≤ D + q / 2
        linarith only [htri, hiz, hyi, hε]
      have hu := measure_biUnion_finset (μ := s2Prob) hpe (fun i _ => hmeas_cap (x i) _)
      have hle_big := hu.symm.le.trans (measure_mono hsub_u)
      have hto := ENNReal.toReal_mono (measure_ne_top _ _) hle_big
      rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at hto
      have hm := mul_le_mul_of_nonneg_left hto (show 0 ≤ 4 * Real.pi * H n ^ 2 by positivity)
      rw [Finset.mul_sum] at hm
      have hce : ∀ i : Fin n,
          4 * Real.pi * H n ^ 2 * (s2Prob {y : X | H n * chord (x i) y ≤ q / 2 - ε}).toReal =
            Real.pi * (q / 2 - ε) ^ 2 := fun i =>
        s2Prob_cap_area (hx.1.1 i) hn (by linarith only [hεq]) (by linarith only [hD, hD_big, hε])
      simp_rw [hce] at hm
      rw [s2Prob_cap_area hz hn (by linarith only [hD, hq]) hD_big.le] at hm
      rw [Finset.sum_const, nsmul_eq_mul] at hm
      nlinarith only [hm, Real.pi_pos]
    have hcard_q2 : (S.card : ℝ) * (q / 2) ^ 2 ≤ (D + q / 2) ^ 2 := by
      by_cases hS0 : S.card = 0
      · rw [hS0, Nat.cast_zero, zero_mul]; positivity
      · by_contra hgt; push Not at hgt
        set δ := (S.card : ℝ) * (q / 2) ^ 2 - (D + q / 2) ^ 2
        have hδ : 0 < δ := sub_pos.mpr hgt
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
        set ε := min (q / 4) (δ / (2 * (S.card : ℝ) * q))
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        have hε_lt : ε < q / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hq])
        have hε_bd : ε ≤ δ / (2 * (S.card : ℝ) * q) := min_le_right _ _
        have hmul_ε : (S.card : ℝ) * q * ε ≤ δ / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hε_bd (show 0 ≤ (S.card : ℝ) * q by positivity)
          have h2 : (S.card : ℝ) * q * (δ / (2 * (S.card : ℝ) * q)) = δ / 2 := by
            field_simp [hSpos.ne', hq.ne']
          linarith only [h1, h2]
        have hstep := hle_eps ε hε_pos hε_lt
        have hδ_eq : δ = (S.card : ℝ) * (q / 2) ^ 2 - (D + q / 2) ^ 2 := rfl
        nlinarith only [hstep, hmul_ε, mul_nonneg hSpos.le (sq_nonneg ε), hδ, hδ_eq]
    rw [show (2 * D + q) / q = (D + q / 2) / (q / 2) by field_simp [hq.ne'], div_pow,
      le_div_iff₀ (by positivity)]
    linarith only [hcard_q2]

/-- Every Delaunay edge in a `(q, Q)`-net has rescaled length at most `2 * Q`. -/
lemma edge_len_le_two_Q {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 0 < n) {i j : Fin n} (he : edge x i j) :
    H n * chord (x i) (x j) ≤ 2 * Q := by
  have hHp : 0 < H n := H_pos hn
  obtain ⟨_, z, hz, hij, hmax⟩ := he
  obtain ⟨k, hk⟩ := hx.2.2 z hz
  have hdk : dot z (x k) ≤ dot z (x i) := by
    by_cases hki : k = i
    · rw [hki]
    · by_cases hkj : k = j
      · rw [hkj, hij]
      · exact (hmax k hki hkj).le
  have hci : chord (x i) z ≤ chord z (x k) := by
    have h1 := chord_sq_sphere (hx.1.1 i) hz
    have h2 := chord_sq_sphere hz (hx.1.1 k)
    have hcomm : dot (x i) z = dot z (x i) := by unfold dot; simp [Fin.sum_univ_three]; ring
    nlinarith only [h1, h2, hcomm, hdk, chord_nonneg (x i) z, chord_nonneg z (x k)]
  have hcj : chord z (x j) ≤ chord z (x k) := by
    have h1 := chord_sq_sphere hz (hx.1.1 j)
    have h2 := chord_sq_sphere hz (hx.1.1 k)
    nlinarith only [h1, h2, hij, hdk, chord_nonneg z (x j), chord_nonneg z (x k)]
  have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i) z (x j)) hHp.le
  rw [mul_add] at htri
  have hi' := mul_le_mul_of_nonneg_left hci hHp.le
  have hj' := mul_le_mul_of_nonneg_left hcj hHp.le
  linarith only [htri, hi', hj', hk]

/-- Every vertex of a `(q, Q)`-net has Delaunay degree at most `((4*Q + q) / q)^2`. -/
lemma deg_le_Q {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 0 < n) (hq : 0 < q) (hQ0 : 0 ≤ Q) (_hQ : Q < H n) (i : Fin n) :
    ((Finset.univ.filter (edge x i)).card : ℝ) ≤ ((4 * Q + q) / q) ^ 2 := by
  have hsub : Finset.univ.filter (edge x i) ⊆
      Finset.univ.filter (fun j : Fin n => H n * chord (x j) (x i) ≤ 2 * Q) := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    have hbd := edge_len_le_two_Q hx hn he
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [chord_symm]; exact hbd
  calc ((Finset.univ.filter (edge x i)).card : ℝ)
      ≤ ((Finset.univ.filter (fun j : Fin n => H n * chord (x j) (x i) ≤ 2 * Q)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((2 * (2 * Q) + q) / q) ^ 2 := cap_point_card_le hx hn hq (by linarith only [hQ0]) (hx.1.1 i)
    _ = ((4 * Q + q) / q) ^ 2 := by ring

/-- Count of vertices with a bad ball of radius `D` is `O_{q}(D^2 * S_r)`. -/
lemma badBall_card_le {n : ℕ} {x : Fin n → X} {q Q D : ℝ}
    (hx : net q Q n x) (hn : 0 < n) (hq : 0 < q) (hD : 0 ≤ D) :
    ((Finset.univ.filter (badBall n x D)).card : ℝ) ≤
      10000 * ((2 * D + q) / q) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0) := by
  have hpw : (∑ i : Fin n, if badBall n x D i then (1 : ℝ) else 0) ≤
      ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        if badEdge x u v ∧ H n * chord (x i) (x u) ≤ D then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hb : badBall n x D i
    · rw [ite_eq_left hb]
      obtain ⟨u, v, _, hch, hbad⟩ := hb
      have h1 : (1 : ℝ) = if badEdge x u v ∧ H n * chord (x i) (x u) ≤ D then 1 else 0 :=
        (ite_eq_left ⟨hbad, hch⟩).symm
      calc (1 : ℝ) = if badEdge x u v ∧ H n * chord (x i) (x u) ≤ D then 1 else 0 := h1
        _ ≤ ∑ v' : Fin n, if badEdge x u v' ∧ H n * chord (x i) (x u) ≤ D then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun v' : Fin n => if badEdge x u v' ∧ H n * chord (x i) (x u) ≤ D then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ v)
        _ ≤ ∑ u' : Fin n, ∑ v' : Fin n, if badEdge x u' v' ∧ H n * chord (x i) (x u') ≤ D then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun u' : Fin n => ∑ v' : Fin n, if badEdge x u' v' ∧ H n * chord (x i) (x u') ≤ D then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
    · rw [ite_eq_right hb]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hswap : (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        if badEdge x u v ∧ H n * chord (x i) (x u) ≤ D then (1 : ℝ) else 0) =
      ∑ u : Fin n, ∑ v : Fin n,
        (if badEdge x u v then (1 : ℝ) else 0) *
          ((Finset.univ.filter (fun i : Fin n => H n * chord (x i) (x u) ≤ D)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hbad : badEdge x u v
    · simp only [hbad, true_and, ite_true, one_mul, Finset.sum_boole]
    · simp [hbad]
  have hlhs : ((Finset.univ.filter (badBall n x D)).card : ℝ) =
      ∑ i : Fin n, if badBall n x D i then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hlhs]
  calc _ ≤ ∑ u : Fin n, ∑ v : Fin n,
            (if badEdge x u v then (1 : ℝ) else 0) *
              ((Finset.univ.filter (fun i : Fin n => H n * chord (x i) (x u) ≤ D)).card : ℝ) := by
          rwa [← hswap]
    _ ≤ ∑ u : Fin n, ∑ v : Fin n,
            (if badEdge x u v then (1 : ℝ) else 0) * ((2 * D + q) / q) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_left (cap_point_card_le hx hn hq hD (hx.1.1 u))
            (by split_ifs <;> positivity)
    _ = ((2 * D + q) / q) ^ 2 * ∑ u : Fin n, ∑ v : Fin n, if badEdge x u v then (1 : ℝ) else 0 := by
          simp_rw [← Finset.sum_mul, mul_comm _ (((2 * D + q) / q) ^ 2)]
    _ ≤ ((2 * D + q) / q) ^ 2 *
          (10000 * ∑ u : Fin n, ∑ v : Fin n, if edge x u v then (edgeLen x u v - 1) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (badEdge_card_le x) (by positivity)
    _ = 10000 * ((2 * D + q) / q) ^ 2 *
          (∑ u : Fin n, ∑ v : Fin n, if edge x u v then (edgeLen x u v - 1) ^ 2 else 0) := by ring

/-- Every vertex in a `LocalUnfold` ball has rescaled chord distance at most `1.01 * hexNorm p`. -/
lemma unfold_chord_le {n : ℕ} {x : Fin n → X} {i₀ j₀ : Fin n} {M : ℕ}
    (U : LocalUnfold x i₀ j₀ M) (hHp : 0 < H n)
    (hgood : ∀ u v : Fin n, edge x u v → H n * chord (x i₀) (x u) < U.R → ¬ badEdge x u v) :
    ∀ p : ℤ × ℤ, hexNorm p ≤ M → H n * chord (x i₀) (x (U.φ p)) ≤ 1.01 * (hexNorm p : ℝ) := by
  have hind : ∀ k : ℕ, k ≤ M → ∀ p : ℤ × ℤ, hexNorm p = k →
      H n * chord (x i₀) (x (U.φ p)) ≤ 1.01 * (k : ℝ) := by
    intro k hkM
    induction k with
    | zero =>
      intro p hp
      rw [hexNorm_zero_iff.mp hp, U.φ_zero]
      simp [chord]
    | succ k ih =>
      intro p hp
      have hne0 : p ≠ (0, 0) := fun h => by rw [h] at hp; simp [hexNorm] at hp
      obtain ⟨u, hu, hpred⟩ := hexNorm_exists_pred hne0
      have hqk : hexNorm (p - u) = k := by omega
      have hprev := ih (Nat.le_of_succ_le hkM) (p - u) hqk
      have hed := U.φ_edge (p - u) u (by omega) (by rw [sub_add_cancel]; omega) hu
      rw [sub_add_cancel] at hed
      have hnb := hgood (U.φ (p - u)) (U.φ p) hed (U.φ_mem (p - u) (by omega))
      have hl : |edgeLen x (U.φ (p - u)) (U.φ p) - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb ⟨hed, hlt⟩
      have hhi : H n * chord (x (U.φ (p - u))) (x (U.φ p)) ≤ 1.01 := by
        dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
      have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i₀) (x (U.φ (p - u))) (x (U.φ p))) hHp.le
      push_cast; linarith only [htri, hprev, hhi]
  intro p hp
  exact hind (hexNorm p) hp p rfl

lemma mulZ_iter_add (r : ℕ) (u v : ℤ × ℤ) : (mulZ^[r]) (u + v) = (mulZ^[r]) u + (mulZ^[r]) v := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, mulZ_add]

lemma mulZ_iter_neg (r : ℕ) (u : ℤ × ℤ) : (mulZ^[r]) (-u) = -((mulZ^[r]) u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact Prod.ext (by simp [mulZ]) (by simp [mulZ]; ring)

lemma mulZ_iter_mem_U6 (r : ℕ) {u : ℤ × ℤ} (hu : u ∈ U6) : (mulZ^[r]) u ∈ U6 := by
  induction r with
  | zero => exact hu
  | succ r ih => rw [Function.iterate_succ_apply']; exact mulZ_mem_U6 ih

lemma mulZ_iter_comm (r : ℕ) (u : ℤ × ℤ) : (mulZ^[r]) (mulZ u) = mulZ ((mulZ^[r]) u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

lemma mulZ_iter_six (p : ℤ × ℤ) : (mulZ^[6]) p = p := by
  exact Prod.ext (by simp [Function.iterate_succ_apply, mulZ]) (by simp [Function.iterate_succ_apply, mulZ])

lemma exists_mulZ_iter_of_U6 {u : ℤ × ℤ} (hu : u ∈ U6) : ∃ r : Fin 6, (mulZ^[r.val]) (1, 0) = u := by
  simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩

lemma mulZ_iter_inj_fin6 {r1 r2 : Fin 6} {u : ℤ × ℤ} (hu : u ∈ U6)
    (heq : (mulZ^[r1.val]) u = (mulZ^[r2.val]) u) : r1 = r2 := by
  have h1 := mulZ_unit_iter_inj hu r1.isLt r2.isLt heq
  exact Fin.ext h1

/-- Equivariance of local hexagonal unfoldings: if `U2.φ (0, 0) = U1.φ p`, then on any ball
    `hexBall K` staying inside both domains, `U2.φ` agrees with `U1.φ` up to translation by `p`
    and rotation by `mulZ^[r]`. -/
lemma unfold_equivariant {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    {i1 j1 i2 j2 : Fin n} {M1 M2 K : ℕ}
    (U1 : LocalUnfold x i1 j1 M1) (U2 : LocalUnfold x i2 j2 M2)
    (hdeg1 : ∀ a, H n * chord (x i1) (x a) < U1.R → (Finset.univ.filter (edge x a)).card = 6)
    (_hdeg2 : ∀ a, H n * chord (x i2) (x a) < U2.R → (Finset.univ.filter (edge x a)).card = 6)
    {p : ℤ × ℤ} {r : ℕ} (hK1 : ∀ t, hexNorm t ≤ K → hexNorm (p + (mulZ^[r]) t) ≤ M1)
    (hK2 : K ≤ M2) (hK_pos : 1 ≤ K)
    (hp0 : U2.φ (0, 0) = U1.φ p)
    (hr0 : U1.starR (U2.φ (0, 0)) (U2.φ (1, 0)) = (mulZ^[r]) (1, 0)) :
    (∀ t, hexNorm t ≤ K → U2.φ t = U1.φ (p + (mulZ^[r]) t)) ∧
    (∀ t b, hexNorm t ≤ K → edge x (U2.φ t) b → U1.starR (U2.φ t) b = (mulZ^[r]) (U2.starR (U2.φ t) b)) := by
  have halign : ∀ a b₀, H n * chord (x i1) (x a) < U1.R → H n * chord (x i2) (x a) < U2.R →
      edge x a b₀ → U1.starR a b₀ = (mulZ^[r]) (U2.starR a b₀) →
      ∀ b, edge x a b → U1.starR a b = (mulZ^[r]) (U2.starR a b) := by
    intro a b₀ ha1 ha2 he0 h0 b hb
    obtain ⟨w, _, hsurj, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 a (hdeg1 a ha1)
    obtain ⟨t0, ht0⟩ := hsurj b₀ he0
    obtain ⟨tb, htb⟩ := hsurj b hb
    have hstep : ∀ k : ℕ, U1.starR a (w (t0 + k)) = (mulZ^[r]) (U2.starR a (w (t0 + k))) := by
      intro k; induction k with
      | zero => simpa [ht0] using h0
      | succ k ih =>
        have hfk := hfw (t0 + k)
        rw [show t0 + (k + 1 : ℕ) = t0 + k + 1 by push_cast; ring]
        rw [U1.star_rot a _ _ ha1 hfk.1 hfk.2, U2.star_rot a _ _ ha2 hfk.1 hfk.2, ih, mulZ_iter_comm]
    have hfin := hstep (tb - t0).val
    rw [ZMod.natCast_zmod_val, show t0 + (tb - t0) = tb by ring, htb] at hfin
    exact hfin
  have hind : ∀ k : ℕ, k ≤ K →
      ∀ t, hexNorm t = k →
        U2.φ t = U1.φ (p + (mulZ^[r]) t) ∧
        ∀ b, edge x (U2.φ t) b → U1.starR (U2.φ t) b = (mulZ^[r]) (U2.starR (U2.φ t) b) := by
    intro k hkK
    induction k with
    | zero =>
      intro t ht
      rw [hexNorm_zero_iff.mp ht]
      have h0eq : U2.φ (0, 0) = U1.φ (p + (mulZ^[r]) (0, 0)) := by
        have hz : (mulZ^[r]) (0, 0) = (0, 0) := by
          clear * - r; induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih]; decide
        rw [hz, show p + (0, 0) = p from Prod.ext (add_zero _) (add_zero _)]; exact hp0
      have h0norm : hexNorm (0, 0) = 0 := by simp [hexNorm]
      have h1norm : hexNorm (1, 0) = 1 := by simp [hexNorm]
      have ha1 : H n * chord (x i1) (x (U2.φ (0, 0))) < U1.R := by rw [h0eq]; exact U1.φ_mem _ (hK1 (0, 0) (by omega))
      have ha2 : H n * chord (x i2) (x (U2.φ (0, 0))) < U2.R := U2.φ_mem (0, 0) (by omega)
      have he10 : edge x (U2.φ (0, 0)) (U2.φ (1, 0)) := by
        have := U2.φ_edge (0, 0) (1, 0) (by omega) (by change hexNorm (1, 0) ≤ M2; omega) (by simp [U6])
        simpa using this
      have hs10 : U2.starR (U2.φ (0, 0)) (U2.φ (1, 0)) = (1, 0) := by
        have := U2.φ_starR (0, 0) (1, 0) (by omega) (by change hexNorm (1, 0) ≤ M2; omega) (by simp [U6])
        simpa using this
      refine ⟨h0eq, halign _ _ ha1 ha2 he10 (by rw [hs10, hr0])⟩
    | succ k ih =>
      intro t ht
      have hne0 : t ≠ (0, 0) := fun h => by rw [h] at ht; simp [hexNorm] at ht
      obtain ⟨u, hu, hpred⟩ := hexNorm_exists_pred hne0
      have ht0_norm : hexNorm (t - u) = k := by omega
      obtain ⟨heq0, hst0⟩ := ih (Nat.le_of_succ_le hkK) (t - u) ht0_norm
      have ht_leK : hexNorm t ≤ K := by omega
      have ht0_leK : hexNorm (t - u) ≤ K := by omega
      have hsum_t : (t - u) + u = t := sub_add_cancel t u
      have he2 : edge x (U2.φ (t - u)) (U2.φ t) := by
        simpa [hsum_t] using U2.φ_edge (t - u) u (by omega) (by rw [hsum_t]; omega) hu
      have hs2 : U2.starR (U2.φ (t - u)) (U2.φ t) = u := by
        simpa [hsum_t] using U2.φ_starR (t - u) u (by omega) (by rw [hsum_t]; omega) hu
      have hs1_t : U1.starR (U2.φ (t - u)) (U2.φ t) = (mulZ^[r]) u := by rw [hst0 _ he2, hs2]
      have hsum_p : (p + (mulZ^[r]) (t - u)) + (mulZ^[r]) u = p + (mulZ^[r]) t := by
        rw [add_assoc, ← mulZ_iter_add, hsum_t]
      have he1 : edge x (U1.φ (p + (mulZ^[r]) (t - u))) (U1.φ (p + (mulZ^[r]) t)) := by
        simpa [hsum_p] using U1.φ_edge (p + (mulZ^[r]) (t - u)) ((mulZ^[r]) u)
          (hK1 (t - u) ht0_leK) (by rw [hsum_p]; exact hK1 t ht_leK) (mulZ_iter_mem_U6 r hu)
      have hs1_u : U1.starR (U1.φ (p + (mulZ^[r]) (t - u))) (U1.φ (p + (mulZ^[r]) t)) = (mulZ^[r]) u := by
        simpa [hsum_p] using U1.φ_starR (p + (mulZ^[r]) (t - u)) ((mulZ^[r]) u)
          (hK1 (t - u) ht0_leK) (by rw [hsum_p]; exact hK1 t ht_leK) (mulZ_iter_mem_U6 r hu)
      have ha1_prev : H n * chord (x i1) (x (U1.φ (p + (mulZ^[r]) (t - u)))) < U1.R :=
        U1.φ_mem _ (hK1 (t - u) ht0_leK)
      have hφeq : U2.φ t = U1.φ (p + (mulZ^[r]) t) :=
        uniq_nbr_of_star hx hQ h4 (hdeg1 _ ha1_prev)
          (fun c hc => U1.star_mem _ c ha1_prev hc)
          (fun c d hf hd => U1.star_rot _ c d ha1_prev hf hd)
          (heq0 ▸ he2) he1 ((heq0 ▸ hs1_t).trans hs1_u.symm)
      have ha1_cur : H n * chord (x i1) (x (U2.φ t)) < U1.R := by rw [hφeq]; exact U1.φ_mem _ (hK1 t ht_leK)
      have ha2_cur : H n * chord (x i2) (x (U2.φ t)) < U2.R := U2.φ_mem t (by omega)
      have hback2 : U2.starR (U2.φ t) (U2.φ (t - u)) = -u := by
        have := (U2.star_step (U2.φ (t - u)) (U2.φ t) (U2.φ_mem (t - u) (by omega)) ha2_cur he2).2
        rw [this, hs2]
      have hback1 : U1.starR (U2.φ t) (U2.φ (t - u)) = (mulZ^[r]) (-u) := by
        have he1' : edge x (U2.φ (t - u)) (U2.φ t) := he2
        have := (U1.star_step (U2.φ (t - u)) (U2.φ t) (heq0 ▸ ha1_prev) ha1_cur he1').2
        rw [this, hs1_t, mulZ_iter_neg]
      exact ⟨hφeq, halign _ _ ha1_cur ha2_cur he2.symm (by rw [hback1, hback2])⟩
  exact ⟨fun t ht => (hind (hexNorm t) ht t rfl).1, fun t b ht hb => (hind (hexNorm t) ht t rfl).2 b hb⟩

/-- Every vertex in a `badBall`-free region admits a valid `LocalUnfold` with any base edge. -/
lemma exists_unfold_of_not_badBall {n : ℕ} {x : Fin n → X} {q Q : ℝ} {M : ℕ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ0 : 0 ≤ Q) (hQ : Q < H n) (hH : 200 ≤ H n) (h4 : noFour x)
    (hM_pos : 2 ≤ M) (hR_hi : 1.01 * (1.07 * (M : ℝ)) + 4 ≤ H n / 30)
    {i₀ j₀ : Fin n} (he0 : edge x i₀ j₀)
    (hnb : ¬ badBall n x (1.01 * (1.07 * (M : ℝ)) + 4) i₀) :
    ∃ U : LocalUnfold x i₀ j₀ M, U.R = (1.07 * (M : ℝ)) / 1.01 := by
  have hR_lo : 2 ≤ 1.07 * (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith only [this]
  have hgood : ∀ u v : Fin n, edge x u v →
      H n * chord (x i₀) (x u) ≤ 1.01 * (1.07 * (M : ℝ)) + 4 → ¬ badEdge x u v :=
    fun u v he hch hb => hnb ⟨u, v, he, hch, hb⟩
  have hM : 1.06 * (M : ℝ) < 1.07 * (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith only [this]
  exact exists_local_unfold hx hn hQ0 hQ hH h4 i₀ j₀ he0 hR_lo hR_hi (by omega) hM hgood

end GeoSmoothMellin
