import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1

noncomputable section

namespace Conjectures.Bsd.BookCreationRefute

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace unitInterval
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel
open Conjectures.Bsd.LowerWaveDV1

private abbrev gam : Measure ℝ := gaussianReal 0 1

private lemma gam_prob : IsProbabilityMeasure gam := inferInstance

private abbrev L2G := Lp ℝ 2 gam

private lemma lp_le_iff {x y : L2G} : x ≤ y ↔ (x : ℝ → ℝ) ≤ᵐ[gam] (y : ℝ → ℝ) :=
  (MeasureTheory.Lp.coeFn_le x y).symm

private lemma l2_integrable (x : L2G) : Integrable (x : ℝ → ℝ) gam :=
  (Lp.memLp x).integrable one_le_two

private lemma l2_norm_sq (x : L2G) : ‖x‖ ^ 2 = ∫ t, (x t) ^ 2 ∂gam := by
  have h := L2.inner_def (𝕜 := ℝ) x x
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards with t
  simp [sq]

private lemma l2_dist_sq (x y : L2G) : dist x y ^ 2 = ∫ t, (x t - y t) ^ 2 ∂gam := by
  rw [dist_eq_norm, l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub x y] with t ht
  rw [ht, Pi.sub_apply]

private def lpInf (x y : L2G) : L2G :=
  MemLp.toLp (fun t => min (x t) (y t)) <| by
    refine MemLp.mono' ((Lp.memLp x).norm.add (Lp.memLp y).norm)
      ((Lp.aestronglyMeasurable x).inf (Lp.aestronglyMeasurable y)) ?_
    filter_upwards with t
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (x t) (y t) with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (y t)]
    · rw [min_eq_right h]; linarith [abs_nonneg (x t)]

private def lpSup (x y : L2G) : L2G :=
  MemLp.toLp (fun t => max (x t) (y t)) <| by
    refine MemLp.mono' ((Lp.memLp x).norm.add (Lp.memLp y).norm)
      ((Lp.aestronglyMeasurable x).sup (Lp.aestronglyMeasurable y)) ?_
    filter_upwards with t
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (x t) (y t) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (x t)]
    · rw [max_eq_left h]; linarith [abs_nonneg (y t)]

private lemma coeFn_lpInf (x y : L2G) : (lpInf x y : ℝ → ℝ) =ᵐ[gam] fun t => min (x t) (y t) :=
  MemLp.coeFn_toLp _

private lemma coeFn_lpSup (x y : L2G) : (lpSup x y : ℝ → ℝ) =ᵐ[gam] fun t => max (x t) (y t) :=
  MemLp.coeFn_toLp _

private def constLp (c : ℝ) : L2G :=
  (memLp_const c).toLp (fun _ => c)

private lemma coeFn_constLp (c : ℝ) : (constLp c : ℝ → ℝ) =ᵐ[gam] fun _ => c :=
  MemLp.coeFn_toLp _

private def idLp : L2G :=
  (memLp_id_gaussianReal 2).toLp id

private lemma coeFn_idLp : (idLp : ℝ → ℝ) =ᵐ[gam] id :=
  MemLp.coeFn_toLp _

private lemma constLp_zero : constLp 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_constLp 0, Lp.coeFn_zero ℝ 2 gam] with t h1 h2
  rw [h1, h2]; rfl

private lemma constLp_add (s t : ℝ) : constLp s + constLp t = constLp (s + t) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (constLp s) (constLp t), coeFn_constLp s, coeFn_constLp t,
    coeFn_constLp (s + t)] with z ha hs ht hst
  rw [ha, Pi.add_apply, hs, ht, hst]

private local instance instLatticeL2G : Lattice L2G where
  inf := lpInf
  sup := lpSup
  inf_le_left x y := by
    rw [lp_le_iff]
    filter_upwards [coeFn_lpInf x y] with t ht
    rw [ht]; exact min_le_left _ _
  inf_le_right x y := by
    rw [lp_le_iff]
    filter_upwards [coeFn_lpInf x y] with t ht
    rw [ht]; exact min_le_right _ _
  le_inf x y z hxy hxz := by
    rw [lp_le_iff] at hxy hxz ⊢
    filter_upwards [hxy, hxz, coeFn_lpInf y z] with t h1 h2 hi
    rw [hi]; exact le_min h1 h2
  le_sup_left x y := by
    rw [lp_le_iff]
    filter_upwards [coeFn_lpSup x y] with t ht
    rw [ht]; exact le_max_left _ _
  le_sup_right x y := by
    rw [lp_le_iff]
    filter_upwards [coeFn_lpSup x y] with t ht
    rw [ht]; exact le_max_right _ _
  sup_le x y z hxz hyz := by
    rw [lp_le_iff] at hxz hyz ⊢
    filter_upwards [hxz, hyz, coeFn_lpSup x y] with t h1 h2 hs
    rw [hs]; exact max_le h1 h2

private local instance instLenL2G : Len L2G where
  len x := ∫ t, x t ∂gam

private local instance instValLatL2G : ValLat L2G where
  len_mono x y hxy := integral_mono_ae (l2_integrable x) (l2_integrable y) (lp_le_iff.mp hxy)
  len_val x y := by
    change (∫ t, (lpInf x y) t ∂gam) + (∫ t, (lpSup x y) t ∂gam) =
      (∫ t, x t ∂gam) + (∫ t, y t ∂gam)
    rw [← integral_add (l2_integrable _) (l2_integrable _),
      ← integral_add (l2_integrable _) (l2_integrable _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpInf x y, coeFn_lpSup x y] with t hi hs
    rw [hi, hs, min_add_max]

private local instance instShiftL2G : Shift L2G where
  shift x s := x + constLp s
  rate := 1

private local instance instAxisL2G : Axis L2G where
  rate_nonneg := zero_le_one
  shift_zero x := by change x + constLp 0 = x; rw [constLp_zero, add_zero]
  shift_shift x s t := by
    change (x + constLp s) + constLp t = x + constLp (s + t)
    rw [add_assoc, constLp_add]
  len_zero := by
    change ∫ t, (0 : L2G) t ∂gam = 0
    have h : (∫ t, (0 : L2G) t ∂gam) = ∫ _ : ℝ, (0 : ℝ) ∂gam :=
      integral_congr_ae (Lp.coeFn_zero ℝ 2 gam)
    rw [h, integral_zero]
  len_shift x s := by
    change ∫ t, (x + constLp s) t ∂gam = (∫ t, x t ∂gam) + 1 * s
    have h1 : (∫ t, (x + constLp s) t ∂gam) = ∫ t, (x t + s) ∂gam := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add x (constLp s), coeFn_constLp s] with t ha hc
      rw [ha, Pi.add_apply, hc]
    rw [h1, integral_add (l2_integrable x) (integrable_const s), integral_const]
    simp [measureReal_def]

private local instance instShiftLatL2G : ShiftLat L2G where
  shift_mono s x y hxy := by
    change x + constLp s ≤ y + constLp s
    rw [lp_le_iff] at hxy ⊢
    filter_upwards [hxy, Lp.coeFn_add x (constLp s), Lp.coeFn_add y (constLp s)] with t h hx hy
    rw [hx, hy, Pi.add_apply, Pi.add_apply]
    linarith
  monotone_shift x s t hst := by
    change x + constLp s ≤ x + constLp t
    rw [lp_le_iff]
    filter_upwards [Lp.coeFn_add x (constLp s), Lp.coeFn_add x (constLp t),
      coeFn_constLp s, coeFn_constLp t] with z hx hy hs ht
    rw [hx, hy, Pi.add_apply, Pi.add_apply, hs, ht]
    linarith

private local instance instCATSpaceL2G : CAT.Space L2G where
  segment a b t := by
    refine ⟨(1 - (t : ℝ)) • a + (t : ℝ) • b, fun z => ?_⟩
    set r : ℝ := (t : ℝ)
    have hzc : z - ((1 - r) • a + r • b) = (1 - r) • (z - a) + r • (z - b) := by
      rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hab : a - b = (z - b) - (z - a) := by abel
    simp only [dist_eq_norm, hzc, hab]
    have h1 : ‖(1 - r) • (z - a) + r • (z - b)‖ ^ 2 =
        (1 - r) ^ 2 * ‖z - a‖ ^ 2 + 2 * (1 - r) * r * ⟪z - a, z - b⟫ + r ^ 2 * ‖z - b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have h2 : ‖(z - b) - (z - a)‖ ^ 2 = ‖z - b‖ ^ 2 - 2 * ⟪z - a, z - b⟫ + ‖z - a‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (z - b) (z - a)]
    rw [h1, h2]
    exact le_of_eq (by ring)

private local instance instCatL2G : Cat L2G where
  comparison := instCATSpaceL2G
  complete := inferInstance

private local instance instDilL2G : Dil L2G where
  dil t x := max t 0 • x

private local instance instConeL2G : Cone L2G where
  dil_nonpos {t} ht x := by
    change max t 0 • x = 0
    rw [max_eq_right ht, zero_smul]
  dil_one x := by
    change max (1 : ℝ) 0 • x = x
    rw [max_eq_left zero_le_one, one_smul]
  dil_mul {t s} ht hs x := by
    change max (t * s) 0 • x = max t 0 • (max s 0 • x)
    rw [max_eq_left (mul_nonneg ht hs), max_eq_left ht, max_eq_left hs, mul_smul]
  dist_dil {t} ht x y := by
    change dist (max t 0 • x) (max t 0 • y) = t * dist x y
    rw [max_eq_left ht, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht]
  dist_dil_self {t s} ht hs x := by
    change dist (max t 0 • x) (max s 0 • x) = |t - s| * dist x 0
    rw [max_eq_left ht, max_eq_left hs, dist_eq_norm, dist_zero_right, ← sub_smul, norm_smul,
      Real.norm_eq_abs]

private local instance instAxialL2G : Axial L2G where
  dist_sq_shift x y s := by
    change dist (x + constLp s) y ^ 2 =
      dist x y ^ 2 + 2 * s * ((∫ t, x t ∂gam) - (∫ t, y t ∂gam)) + 1 * s ^ 2
    have hsub : (x + constLp s) - y = (x - y) + constLp s := by abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real]
    have hinner : ⟪x - y, constLp s⟫ = s * ((∫ t, x t ∂gam) - (∫ t, y t ∂gam)) := by
      rw [L2.inner_def (𝕜 := ℝ)]
      have h1 : (∫ t, ⟪(x - y) t, (constLp s) t⟫ ∂gam) = ∫ t, s * (x t - y t) ∂gam := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub x y, coeFn_constLp s] with t hxy hc
        rw [hxy, Pi.sub_apply, hc, real_inner_eq_re_inner]
        simp
      rw [h1, integral_const_mul, integral_sub (l2_integrable x) (l2_integrable y)]
    have hnorm : ‖constLp s‖ ^ 2 = s ^ 2 := by
      rw [l2_norm_sq]
      have h2 : (∫ t, ((constLp s) t) ^ 2 ∂gam) = ∫ _ : ℝ, s ^ 2 ∂gam := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_constLp s] with t hc
        rw [hc]
      rw [h2, integral_const]
      simp [measureReal_def]
    rw [hinner, hnorm]
    ring

private lemma real_sort_ineq (a b c d : ℝ) :
    (min a b - min c d) ^ 2 + (max a b - max c d) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd]
  · rw [min_eq_left hab, max_eq_right hab, min_eq_right hcd, max_eq_left hcd]
    nlinarith
  · rw [min_eq_right hab, max_eq_left hab, min_eq_left hcd, max_eq_right hcd]
    nlinarith
  · rw [min_eq_right hab, max_eq_left hab, min_eq_right hcd, max_eq_left hcd]
    exact le_of_eq (by ring)

private local instance instWBTL2G : WBT L2G where
  dist_sq_sort x y z w := by
    change dist (lpInf x y) (lpInf z w) ^ 2 + dist (lpSup x y) (lpSup z w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2
    rw [l2_dist_sq, l2_dist_sq, l2_dist_sq, l2_dist_sq]
    have hi : ∀ u v : L2G, Integrable (fun t => (u t - v t) ^ 2) gam := by
      intro u v
      have hm := (Lp.memLp (u - v)).integrable_sq
      refine hm.congr ?_
      filter_upwards [Lp.coeFn_sub u v] with t ht
      rw [ht, Pi.sub_apply]
    rw [← integral_add (hi _ _) (hi _ _), ← integral_add (hi _ _) (hi _ _)]
    refine integral_mono_ae ((hi _ _).add (hi _ _)) ((hi _ _).add (hi _ _)) ?_
    filter_upwards [coeFn_lpInf x y, coeFn_lpInf z w, coeFn_lpSup x y, coeFn_lpSup z w] with
      t h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    exact real_sort_ineq (x t) (y t) (z t) (w t)

private local instance instBTL2G : BT L2G where
  tight x := by
    let y : ℕ → L2G := fun n => lpSup (lpInf x (constLp (n : ℝ))) (constLp (-(n : ℝ)))
    have hcap : ∀ n, y n ∈ {u : L2G | Capped u} := by
      intro n
      refine ⟨-(n : ℝ), (n : ℝ), ?_, ?_⟩
      · change 0 + constLp (-(n : ℝ)) ≤ y n
        rw [zero_add]
        exact le_sup_right
      · change y n ≤ 0 + constLp (n : ℝ)
        rw [zero_add]
        refine sup_le inf_le_right ?_
        rw [lp_le_iff]
        filter_upwards [coeFn_constLp (-(n : ℝ)), coeFn_constLp (n : ℝ)] with t h1 h2
        rw [h1, h2]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
    have htend : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hsq : Tendsto (fun n => dist (y n) x ^ 2) atTop (𝓝 0) := by
        simp_rw [l2_dist_sq]
        have hbound : Integrable (fun t => (x t) ^ 2) gam := (Lp.memLp x).integrable_sq
        have hzero : (∫ _ : ℝ, (0 : ℝ) ∂gam) = 0 := integral_zero _ _
        rw [← hzero]
        refine tendsto_integral_of_dominated_convergence (fun t => (x t) ^ 2) ?_ hbound ?_ ?_
        · intro n
          exact (((Lp.aestronglyMeasurable (y n)).sub (Lp.aestronglyMeasurable x)).pow 2)
        · intro n
          filter_upwards [coeFn_lpSup (lpInf x (constLp (n : ℝ))) (constLp (-(n : ℝ))),
            coeFn_lpInf x (constLp (n : ℝ)), coeFn_constLp (n : ℝ),
            coeFn_constLp (-(n : ℝ))] with t hs hi hc1 hc2
          rw [Real.norm_of_nonneg (sq_nonneg _), hs, hi, hc1, hc2]
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs : |max (min (x t) (n : ℝ)) (-(n : ℝ)) - x t| ≤ |x t| := by
            rcases le_total (x t) (n : ℝ) with hle1 | hle1
            · rw [min_eq_left hle1]
              rcases le_total (-(n : ℝ)) (x t) with hle2 | hle2
              · rw [max_eq_left hle2, sub_self, abs_zero]; exact abs_nonneg _
              · rw [max_eq_right hle2, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
                linarith
            · rw [min_eq_right hle1, max_eq_left (by linarith),
                abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              linarith
          exact sq_le_sq.mpr habs
        · have hall : ∀ᵐ t ∂gam, ∀ n : ℕ,
              (y n) t = max (min (x t) (n : ℝ)) (-(n : ℝ)) := by
            rw [ae_all_iff]
            intro n
            filter_upwards [coeFn_lpSup (lpInf x (constLp (n : ℝ))) (constLp (-(n : ℝ))),
              coeFn_lpInf x (constLp (n : ℝ)), coeFn_constLp (n : ℝ),
              coeFn_constLp (-(n : ℝ))] with t hs hi hc1 hc2
            rw [hs, hi, hc1, hc2]
          filter_upwards [hall] with t ht
          obtain ⟨N, hN⟩ := exists_nat_gt |x t|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          rw [ht n]
          have hlt : |x t| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          have h1 : -(n : ℝ) ≤ x t := by linarith [(abs_lt.mp hlt).1]
          have h2 : x t ≤ (n : ℝ) := by linarith [(abs_lt.mp hlt).2]
          rw [min_eq_left h2, max_eq_left h1, sub_self, zero_pow two_ne_zero]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n => Real.sqrt_sq dist_nonneg
    exact mem_closure_of_tendsto htend (Eventually.of_forall hcap)

private local instance instWBTConeL2G : WBTCone L2G where
  dil_mono t x y hxy := by
    change max t 0 • x ≤ max t 0 • y
    rw [lp_le_iff] at hxy ⊢
    filter_upwards [hxy, Lp.coeFn_smul (max t 0) x, Lp.coeFn_smul (max t 0) y] with z hz hx hy
    rw [hx, hy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hz (le_max_right t 0)

private local instance instBTConeL2G : BTCone L2G where

private lemma strike_ext_aux {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
    (heq : ∀ s, strike μ s = strike ν s) : μ = ν := by
  have hIoi : ∀ a : ℝ, μ (Ioi a) = ν (Ioi a) := by
    intro a
    let f : ℕ → ℝ → ℝ := fun n t =>
      ((n : ℝ) + 1) * (max (t - a) 0 - max (t - (a + 1 / ((n : ℝ) + 1))) 0)
    have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Integrable (fun t => t) ρ →
        Tendsto (fun n => ∫ t, f n t ∂ρ) atTop (𝓝 (ρ.real (Ioi a))) := by
      intro ρ _ hρ
      have htarget : (∫ t, (Ioi a).indicator (fun _ => (1 : ℝ)) t ∂ρ) = ρ.real (Ioi a) := by
        rw [integral_indicator measurableSet_Ioi, integral_const, smul_eq_mul, mul_one]
        simp [measureReal_def]
      rw [← htarget]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro n
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      · intro n
        filter_upwards with t
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hinv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos one_pos hpos
        have hnn : 0 ≤ f n t := by
          refine mul_nonneg hpos.le (sub_nonneg.mpr ?_)
          exact max_le_max (by linarith) le_rfl
        have hle1 : f n t ≤ 1 := by
          have hdiff : max (t - a) 0 - max (t - (a + 1 / ((n : ℝ) + 1))) 0 ≤ 1 / ((n : ℝ) + 1) := by
            rcases le_total (t - a) 0 with h1 | h1
            · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
            · rw [max_eq_left h1]
              rcases le_total (t - (a + 1 / ((n : ℝ) + 1))) 0 with h2 | h2
              · rw [max_eq_right h2]; linarith
              · rw [max_eq_left h2]; linarith
          calc f n t ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hdiff hpos.le
            _ = 1 := by field_simp
        rw [Real.norm_of_nonneg hnn]
        exact hle1
      · filter_upwards with t
        by_cases ht : a < t
        · rw [indicator_of_mem ht]
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - a))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hta : 0 < t - a := sub_pos.mpr ht
          have hlt : 1 / ((n : ℝ) + 1) < t - a := by
            have h1 : 1 / (t - a) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
            rw [div_lt_iff₀ hpos]
            have h2 := (div_lt_iff₀ hta).mp h1
            linarith
          have h1 : 0 ≤ t - a := hta.le
          have h2 : 0 ≤ t - (a + 1 / ((n : ℝ) + 1)) := by linarith
          simp only [f, max_eq_left h1, max_eq_left h2]
          field_simp
          ring
        · rw [indicator_of_notMem ht]
          have hta : t ≤ a := le_of_not_gt ht
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := div_nonneg zero_le_one hpos.le
          simp only [f, max_eq_right (show t - a ≤ 0 by linarith),
            max_eq_right (show t - (a + 1 / ((n : ℝ) + 1)) ≤ 0 by linarith), sub_self, mul_zero]
    have hfun : ∀ n, (∫ t, f n t ∂μ) = ∫ t, f n t ∂ν := by
      intro n
      have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Integrable (fun t => t) ρ →
          ∀ s : ℝ, Integrable (fun t => max (t - s) 0) ρ := by
        intro ρ _ hρ s
        refine ((hρ.norm.add (integrable_const |s|))).mono'
          (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards with t
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        rcases le_total (t - s) 0 with h | h
        · rw [max_eq_right h]; exact add_nonneg (norm_nonneg t) (abs_nonneg s)
        · rw [max_eq_left h]
          calc t - s ≤ |t| + |s| := by
                have h1 := le_abs_self t
                have h2 := neg_le_abs s
                linarith
            _ = ‖t‖ + |s| := by rw [Real.norm_eq_abs]
      simp only [f, integral_const_mul,
        integral_sub (hint μ hμ _) (hint μ hμ _),
        integral_sub (hint ν hν _) (hint ν hν _)]
      change ((n : ℝ) + 1) * (strike μ a - strike μ (a + 1 / ((n : ℝ) + 1))) =
        ((n : ℝ) + 1) * (strike ν a - strike ν (a + 1 / ((n : ℝ) + 1)))
      rw [heq, heq]
    have h1 := hlim μ hμ
    have h2 := hlim ν hν
    simp_rw [hfun] at h1
    have hr := tendsto_nhds_unique h1 h2
    simp only [measureReal_def] at hr
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hr
  refine Measure.ext_of_Ioc μ ν fun a b hab => ?_
  have hdiff : Ioi a \ Ioi b = Ioc a b := by
    ext x
    simp [Set.mem_Ioc]
  have hsub : Ioi b ⊆ Ioi a := Ioi_subset_Ioi hab.le
  rw [← hdiff, measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet (measure_ne_top μ _),
    measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet (measure_ne_top ν _),
    hIoi a, hIoi b]

private lemma call_zero_eq (y : L2G) (s : ℝ) :
    call (0 : L2G) y s = ∫ t, max (y t - s) 0 ∂gam := by
  change (∫ t, y t ∂gam) - (∫ t, (lpInf y (0 + constLp s)) t ∂gam) = _
  rw [zero_add, ← integral_sub (l2_integrable y) (l2_integrable _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpInf y (constLp s), coeFn_constLp s] with t hi hc
  rw [hi, hc]
  rcases le_total (y t) s with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
  · rw [min_eq_right h, max_eq_left (by linarith)]

private lemma displ_gauss (v : ℝ≥0) :
    displ (0 : L2G) (Real.sqrt (v : ℝ) • idLp) = gaussianReal 0 v := by
  have hint_id : Integrable (fun t : ℝ => t) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hcall : ∀ s : ℝ, call (0 : L2G) (Real.sqrt (v : ℝ) • idLp) s =
      strike (gaussianReal 0 v) s := by
    intro s
    rw [call_zero_eq]
    have hmap : gam.map (fun t : ℝ => Real.sqrt (v : ℝ) * t) = gaussianReal 0 v := by
      have hm := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt (v : ℝ))
      simp only [mul_zero, mul_one] at hm
      convert hm using 2
      ext
      simp [Real.sq_sqrt v.coe_nonneg]
    rw [strike, ← hmap, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (Real.sqrt (v : ℝ)) idLp, coeFn_idLp] with t hs hi
    rw [hs, Pi.smul_apply, hi, id_eq, smul_eq_mul]
  have hex : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call (0 : L2G) (Real.sqrt (v : ℝ) • idLp) s = strike μ s :=
    ⟨gaussianReal 0 v, inferInstance, hint_id, hcall⟩
  have hspec := Classical.epsilon_spec hex
  have : IsFiniteMeasure (displ (0 : L2G) (Real.sqrt (v : ℝ) • idLp)) := hspec.1
  exact strike_ext_aux (μ := displ (0 : L2G) (Real.sqrt (v : ℝ) • idLp)) (ν := gaussianReal 0 v)
    (hμ := hspec.2.1) (hν := hint_id) (fun s => by
      change strike (Classical.epsilon _) s = strike (gaussianReal 0 v) s
      rw [← hspec.2.2 s, hcall s])

private lemma displ_zero_zero : displ (0 : L2G) (0 : L2G) = Measure.dirac 0 := by
  have hcall : ∀ s : ℝ, call (0 : L2G) (0 : L2G) s = strike (Measure.dirac 0) s := by
    intro s
    rw [call_zero_eq, strike, integral_dirac]
    have h1 : (∫ t, max ((0 : L2G) t - s) 0 ∂gam) = ∫ _ : ℝ, max (0 - s) 0 ∂gam := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 gam] with t ht
      rw [ht, Pi.zero_apply]
    rw [h1, integral_const]
    simp [measureReal_def]
  have hint_d : Integrable (fun t : ℝ => t) (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have hex : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call (0 : L2G) (0 : L2G) s = strike μ s :=
    ⟨Measure.dirac 0, inferInstance, hint_d, hcall⟩
  have hspec := Classical.epsilon_spec hex
  have : IsFiniteMeasure (displ (0 : L2G) (0 : L2G)) := hspec.1
  exact strike_ext_aux (μ := displ (0 : L2G) (0 : L2G)) (ν := Measure.dirac 0)
    (hμ := hspec.2.1) (hν := hint_d) (fun s => by
      change strike (Classical.epsilon _) s = strike (Measure.dirac 0) s
      rw [← hspec.2.2 s, hcall s])

private def badStage : BookStage where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  mulObj _ _ := ()
  oneObj := ()
  ten _ _ := ()
  powReg _ _ := ()
  State _ := L2G
  btc _ := instBTConeL2G
  ok _ := True
  act _ _ := (0 : L2G)

private def emptyScale : RepeatScale where
  idx := Empty
  weight := Empty.elim
  rep := Empty.elim
  weight_pos := fun i => Empty.elim i
  unit_prod := fun i => Empty.elim i

private def badLift : GaussianLift emptyScale badStage where
  carrier := ()
  sample _ := (0 : L2G)
  gaussian_law {_n α} _ _ :=
    ⟨Real.sqrt ((Real.log (Nat.card α)).toNNReal : ℝ) • idLp, trivial,
      displ_gauss (Real.log (Nat.card α)).toNNReal⟩

private theorem book_creation_false : ¬ BookCreationTheory := by
  intro h
  obtain ⟨P⟩ := h.paged emptyScale badStage badLift
  have hunif : Uniform (id : Wire 1 → Wire 1) := by
    intro i
    change Nat.card {a : Wire 1 // a = i} * Nat.card (Wire 1) = Nat.card (Wire 1)
    have : Nonempty {a : Wire 1 // a = i} := ⟨⟨i, rfl⟩⟩
    have : Subsingleton {a : Wire 1 // a = i} :=
      ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ => Subtype.ext (h1.trans h2.symm)⟩
    rw [Nat.card_unique, one_mul]
  let _ := badStage.btc (badStage.powReg P.bit 1)
  have hact := P.perm_read (n := 1) (Equiv.refl (Wire 1)) hunif
  change (0 : L2G) = (P.page 1).read (id : Wire 1 → Wire 1) at hact
  have hdispl := (P.page 1).displ_zero hunif
  change displ (0 : L2G) ((P.page 1).read (id : Wire 1 → Wire 1)) =
    ProbabilityTheory.gaussianReal 0 (Real.log (Nat.card (Wire 1))).toNNReal at hdispl
  rw [← hact] at hdispl
  have heq : Measure.dirac (0 : ℝ) =
      ProbabilityTheory.gaussianReal 0 (Real.log (Nat.card (Wire 1))).toNNReal :=
    displ_zero_zero.symm.trans hdispl
  have hvpos : (0 : ℝ) < Real.log (Nat.card (Wire 1)) := by
    rw [wire_card 1]
    exact Real.log_pos (by norm_num)
  have hvne : (Real.log (Nat.card (Wire 1))).toNNReal ≠ 0 := by
    intro h0
    have hle : Real.log (Nat.card (Wire 1)) ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hdirac : (Measure.dirac (0 : ℝ)) ({0} : Set ℝ) = 1 := by simp
  have hgauss : (ProbabilityTheory.gaussianReal 0 (Real.log (Nat.card (Wire 1))).toNNReal)
      ({0} : Set ℝ) = 0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hvne]
    simp [MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
  rw [heq] at hdirac
  rw [hgauss] at hdirac
  exact zero_ne_one hdirac

end Conjectures.Bsd.BookCreationRefute

theorem Conjectures.Cuts.Refutec8a92d48570b4873ec836078 : ¬ (Conjectures.Bsd.LowerWaveDV1.BookCreationTheory) :=
  Conjectures.Bsd.BookCreationRefute.book_creation_false
