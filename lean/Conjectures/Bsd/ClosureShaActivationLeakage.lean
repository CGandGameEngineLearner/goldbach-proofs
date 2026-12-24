import Mathlib
import Conjectures.Bsd.ClosureExportShaPackE
import Conjectures.Bsd.ClosureShaThermalPacking.Localization

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream sources under lean/OAI/NumberTheory/ShaFiniteness:
Activation/Criterion.lean, Activation/Wedge.lean, Chi/Opp.lean,
Flags/GaussianClip.lean, Flags/ChamberLevel.lean.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in the upstream repository.
Adapted to the verified activation data. Scale comparisons are proved directly.
-/

noncomputable section

namespace Conjectures.Bsd.ShaPackE
open OAI.NumberTheory.ShaFiniteness Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaPackA
namespace Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set Filter
variable {X : Type*} [Flags X] {x y : X} {a b R : ℝ}

lemma gap_of_cap (hx : InCap a b x) (hy : InCap a b y) :
    gap x y = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [← integral_gap_cut, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases lt : t < a
  · simp [lt.not_ge, hx.cut_top lt.le, hy.cut_top lt.le]
  by_cases gt : b < t
  · simp [gt.not_ge, hx.cut_bot gt, hy.cut_bot gt]
  simp [not_lt.mp lt, not_lt.mp gt]

lemma d1_eq_of_len_eq (h : len x = len y) : d1 x y = 2 * gap x y := by
  rw [d1_eq]
  linarith only [gap_sub_rev x y, h]

lemma gap_clip (x y : X) (hab : a ≤ b) :
    gap (clip x a b) (clip y a b) = ∫ t in Icc a b, gap (cut x t) (cut y t) := by
  rw [gap_of_cap (inCap_clip _ hab) (inCap_clip _ hab), integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp [cut_clip, ht.1.not_ge, ht.2]

lemma gap_cadd_wedge (hx : InCap (-R) R x) (hy : InCap (-R) R y) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd x y) 0 = ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  obtain ⟨S, hS, hx', hy'⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have := h.finite
  let f (t : ℝ) (ω : X → ℝ) : ℝ := if t ≤ ω x ∧ -t ≤ ω y then 1 else 0
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Icc (-R) R)).prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.ite (?_ : MeasurableSet _) ?_ ?_)
      · change MeasurableSet
          ({z : ℝ × (X → ℝ) | z.1 ≤ z.2 x} ∩ {z : ℝ × (X → ℝ) | -z.1 ≤ z.2 y})
        apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
      · exact measurable_const
      · exact measurable_const
    · simp [Function.uncurry, f]; split <;> simp
  have he (t : ℝ) : len (cut x t ⊓ cut y (-t)) = ∫ ω, f t ω ∂μ := by
    have huv := hS.patch.inf_mem (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))
    rw [← one_mul (len _), ← h.measure_seen huv, ← integral_indicator_one (measurableSet_seen _)]
    refine integral_congr_ae ?_
    filter_upwards [(h.seen_inf (hS.cut_mem hx' t) (hS.cut_mem hy' (-t))).trans
      ((h.seen_cut hx' t).inter (h.seen_cut hy' (-t)))] with ω e
    have e' : ω ∈ seen (cut x t ⊓ cut y (-t)) ↔ t ≤ ω x ∧ -t ≤ ω y := e
    simp [indicator, f, e']
  simp_rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  have hz := hS.flat.cadd_mem hx' hy'
  rw [integral_integral_swap hf, gap_eq_sup, len_zero, sub_zero, ← one_mul (len _),
    ← h.integral (hS.sup_mem hz hS.flat.zero_mem)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_sup hz hS.flat.zero_mem, h.ae_zero, h.ae_cadd hx' hy',
    h.ae_cap hS hx' hx, h.ae_cap hS hy' hy] with ω hsup h0 hadd cx cy
  rw [hsup, h0, hadd]
  have hf' : (fun t => f t ω) = (Icc (-ω y) (ω x)).indicator (fun _ => (1 : ℝ)) := by
    ext t; simp [f, indicator, neg_le, and_comm]
  rw [hf', setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr
    (Icc_subset_Icc (neg_le_neg cy.2) cx.2), setIntegral_const, Real.volume_real_Icc]
  simp

lemma gap_cadd_clip (x y : X) (hR : 0 ≤ R) :
    IntegrableOn (fun t => len (cut x t ⊓ cut y (-t))) (Icc (-R) R) ∧
    gap (cadd (clip x (-R) R) (clip y (-R) R)) 0 =
      ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  have h : -R ≤ R := neg_le_self hR
  obtain ⟨hi, he⟩ := gap_cadd_wedge (inCap_clip x h) (inCap_clip y h)
  have eq : (fun t => len (cut (clip x (-R) R) t ⊓ cut (clip y (-R) R) (-t)))
      =ᵐ[volume.restrict (Icc (-R) R)] (fun t => len (cut x t ⊓ cut y (-t))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2.le,
      ite_eq_right (neg_lt_neg ht.2).not_ge, ite_eq_left (neg_le.mp ht.1.le)]
  exact ⟨hi.congr eq, he.trans (integral_congr_ae eq)⟩

lemma cap_cadd {c d : ℝ} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a+c) (b+d) (cadd x y) := by
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.2 hy.2

lemma size_cadd_clip (hR : 0 ≤ R)
    (he : len (clip x (-R) R) + len (clip y (-R) R) = 0) :
    size (cadd (clip x (-R) R) (clip y (-R) R)) ^ 2 ≤
      8 * R * ∫ t in Icc (-R) R, len (cut x t ⊓ cut y (-t)) := by
  refine (dist_sq_cap
    (cap_cadd (inCap_clip x (neg_le_self hR)) (inCap_clip y (neg_le_self hR)))
    ⟨anchor_nonpos (by linarith), anchor_nonneg (by linarith)⟩).trans_eq ?_
  rw [d1_eq_of_len_eq (by rw [len_cadd, he, len_zero]), (gap_cadd_clip x y hR).2]
  ring

lemma clip_opposite (hop : cadd x y = 0) (hR : 0 ≤ R) :
    cadd (clip x (-R) R) (clip y (-R) R) = 0 := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have hb := hS.anchor_mem R
  have ha := hS.anchor_mem (-R)
  have cm {z} (hz : z ∈ S) : clip z (-R) R ∈ S := hS.sup_mem (hS.inf_mem hz hb) ha
  have ae {z} (hz : z ∈ S) :
      ∀ᵐ ω ∂μ, ω (clip z (-R) R) = max (min (ω z) R) (-R) := by
    filter_upwards [h.ae_inf hz hb, h.ae_sup (hS.inf_mem hz hb) ha, h.ae_anchor R,
      h.ae_anchor (-R)] with ω h₁ h₂ h₃ h₄
    rw [clip, h₂, h₁, h₃, h₄]
  refine h.eq_of_ae hS (hS.flat.cadd_mem (cm hx) (cm hy)) hS.flat.zero_mem ?_
  filter_upwards [h.ae_zero, h.ae_cadd hx hy, h.ae_cadd (cm hx) (cm hy), ae hx, ae hy]
    with ω h0 hop' hc hx' hy'
  rw [hop, h0] at hop'
  rw [hc, h0, hx', hy', show ω y = -ω x by linarith]
  grind

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
private lemma L_large (u : Param) : Real.exp 1e100 ≤ u.L := by
  have h : (1:ℝ)/2 ≤ Real.log 2 := by
    simpa only [show (1:ℝ)-2⁻¹ = 1/2 by norm_num] using
      Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  refine u.t_big.trans ?_
  rw [Param.L, Param.h, Param.X, Param.r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u.t : (0:ℝ) ≤ _),
    (Nat.cast_nonneg u.t : (0:ℝ) ≤ _)]

lemma scale_pos (u : Param) : 0 < u.L := (Real.exp_pos _).trans_le (L_large u)

lemma scope_pos (u : Param) : 0 < scope u := Real.rpow_pos_of_pos (scale_pos u) _

private lemma slack (u : Param) {x : ℝ} (hx : 0 ≤ x) (a b c : ℝ)
    (hab : 0.001 ≤ b - a) (hc : c ≤ 1e6) :
    c * (x * u.L ^ a) ≤ x * u.L ^ b := by
  have h := Real.log_le_log (Real.exp_pos _) (L_large u)
  rw [Real.log_exp] at h
  have hp := scale_pos u
  have hs : c ≤ u.L ^ (b - a) := by
    rw [Real.rpow_def_of_pos hp]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hc, mul_le_mul h hab (by norm_num : (0:ℝ) ≤ 0.001) (by linarith only [h])]
  rw [Real.rpow_sub hp] at hs
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hs) hx

private lemma split_three {w x y z : ℝ} (hw : 0 ≤ w) (h : w ≤ x + y + z) :
    w ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  refine (pow_le_pow_left₀ hw h 2).trans ?_
  linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

private lemma after_clip (u : Param) {m D w x y z : ℝ} (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hw : 0 ≤ w) (h : w ≤ x + y + z)
    (hx : x ^ 2 ≤ 8 * scope u * (2 * D + m / u.L ^ (0.79:ℝ)))
    (hy : y ^ 2 ≤ m / u.L ^ (0.5:ℝ)) (hz : z ^ 2 ≤ m / u.L ^ (0.5:ℝ)) :
    w ^ 2 ≤ m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * D := by
  have hp := scale_pos u
  rw [scope, mul_add, show 8 * u.L ^ (0.1:ℝ) * (m / u.L ^ (0.79:ℝ)) =
      8 * (m * u.L ^ (-0.69:ℝ)) by
    rw [show (-0.69:ℝ) = 0.1 - 0.79 by norm_num, Real.rpow_sub hp]; ring] at hx
  rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at hy hz ⊢
  linarith only [split_three hw h, hx, hy, hz,
    slack u hm (-0.69) (-0.49) 48 (by norm_num) (by norm_num),
    slack u hm (-0.5) (-0.49) 12 (by norm_num) (by norm_num),
    slack u hD 0.1 0.2 48 (by norm_num) (by norm_num)]
variable {u : Param} {X : Type*} [Flags X]

private lemma rebound (y f n h : X)
    (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (p : size f ^ 2 ≤ pair f h) :
    dist y (cadd h n) ^ 2 ≤ 2 * size (cadd f n) * size h := by
  rw [dist_comm, dist_sq_eq, size_sq_cadd]
  rw [dist_comm, dist_sq_eq] at d
  linarith only [d, o, p, s, pair_cadd f n h, pair_cadd h n y,
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm n h, pair_le (cadd f n) h]

lemma shift_compare {T : X → X} (h : Isometry T) (x y : X) :
    dist (T x) x ≤ dist (T y) y + 2 * dist x y := by
  refine (dist_triangle4 (T x) (T y) y x).trans_eq ?_
  rw [h.dist_eq, dist_comm y x]
  ring

namespace Leakage

variable {m : ℝ} {f n : X} {e : Obj X → Obj X} {δ : ℝ → ℝ}
variable (k : Leakage u m f n e δ)
include k

lemma leak_nonneg : 0 ≤ leak u δ := by
  refine setIntegral_nonneg measurableSet_Icc fun t ht => ?_
  obtain ⟨_, _, _, h, _⟩ := k.shield t ht
  exact (gap_nonneg ..).trans h

lemma control {g : ℝ → ℝ} (hint : IntegrableOn g (band u))
    (hle : ∀ t ∈ band u, g t ≤ 2 * δ t + m / u.L ^ (0.9:ℝ)) :
    ∫ t in band u, g t ≤ 2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  refine (setIntegral_mono_on hint ((k.integrable.const_mul _).add (integrable_const _))
      measurableSet_Icc hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (k.integrable.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  refine add_le_add le_rfl ?_
  have hp := scale_pos u
  rw [max_eq_left (sub_nonneg.mpr (neg_le_self (scope_pos u).le)), scope,
    div_eq_mul_inv m (u.L ^ (0.79:ℝ)), ← Real.rpow_neg hp.le (0.79:ℝ)]
  refine le_trans ?_ (slack u k.nonneg (-0.8) (-0.79) 2 (by norm_num) (by norm_num))
  rw [show (-0.8:ℝ) = 0.1 - 0.9 by norm_num, Real.rpow_sub hp]
  exact le_of_eq (by ring)

lemma overlap :
    ∫ t in band u, len (cut f t ⊓ cut n (-t)) ≤
      2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  refine k.control (gap_cadd_clip f n (scope_pos _).le).1 fun t ht => ?_
  obtain ⟨-, H, -, hb, ha⟩ := k.shield t ht
  have h := (sub_le_gap _ _).trans (gap_inf_left_le (cut f t) (cut n (-t)) H)
  linarith only [h, hb, ha, gap_nonneg (cut n (-t)) H]

lemma displacement :
    ∫ t in band u, gap (cut (push e n : X) t) (cut n t) ≤
      2 * leak u δ + m / u.L ^ (0.79:ℝ) := by
  have hp := (volume : Measure ℝ).measurePreserving_neg
  have hm : MeasurableEmbedding (fun t : ℝ => -t) := measurableEmbedding_neg
  have hband : Neg.neg ⁻¹' band u = band u := by ext; simp [band, neg_le, and_comm]
  have hint := (hp.integrableOn_comp_preimage hm).mpr
    ((@integrable_gap_cut X inferInstance inferInstance (push e n : X) n).integrableOn (s := band u))
  rw [← hp.setIntegral_preimage_emb hm, hband]
  rw [hband] at hint
  refine k.control hint fun t ht => ?_
  simp only [k.auto.toPush.cut_push]
  obtain ⟨hc, H, he, hb, ha⟩ := k.shield t ht
  rw [← total_obj] at hc
  refine (gap_triangle _ H _).trans ?_
  have hg := k.auto.gap_eq (cut n (-t)) H
  rw [he] at hg
  linarith only [hb, ha, hc, hg, len_le_total (cut f t ⊔ H),
    len_val (cut f t) H, gap_sub_rev H (cut n (-t))]

lemma opposite_sq :
    size (cadd f n) ^ 2 ≤ m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * leak u δ := by
  let clip' (x : X) := clip x (-scope u) (scope u)
  have hcut : size (cadd (clip' f) (clip' n)) ^ 2 ≤ _ :=
    (size_cadd_clip (scope_pos u).le k.center).trans
      (mul_le_mul_of_nonneg_left k.overlap (mul_nonneg (by norm_num) (scope_pos u).le))
  have hdist := dist_cadd_le f n (clip' f) (clip' n)
  have hsize := size_triangle (cadd f n) (cadd (clip' f) (clip' n))
  exact after_clip u (x := size (cadd (clip' f) (clip' n))) k.nonneg k.leak_nonneg (size_nonneg _) (by linarith only [hsize, hdist])
    hcut k.tail_f k.tail_n

lemma isom : Isometry (push e : X → X) := Isometry.of_dist_eq fun x y =>
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((k.auto.dist_push_sq x y).trans (one_mul _))

lemma shift_sq :
    dist (push e n : X) n ^ 2 ≤ m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * leak u δ := by
  let y := clip n (-scope u) (scope u)
  have hr := neg_le_self (scope_pos u).le
  have hy : dist (push e y : X) y ^ 2 ≤
      4 * scope u * (2 * leak u δ + m / u.L ^ (0.79:ℝ)) := by
    have he : len (push e y : X) = len y := (k.auto.len_push y).trans (one_mul _)
    refine (dist_sq_cap ?_ (inCap_clip _ hr)).trans ?_
    · unfold y
      rw [k.auto.toPush.push_clip]
      exact inCap_clip _ hr
    rw [d1_eq_of_len_eq he, ← mul_assoc]
    unfold y
    rw [k.auto.toPush.push_clip, gap_clip _ _ hr,
      show (scope u - -scope u) * 2 = 4 * scope u by ring]
    exact mul_le_mul_of_nonneg_left k.displacement (mul_nonneg (by norm_num) (scope_pos u).le)
  have hs := shift_compare k.isom n y
  refine after_clip u (x := dist (push e y : X) y) k.nonneg k.leak_nonneg dist_nonneg ?_ ?_ k.tail_n k.tail_n
  · change _ ≤ dist (push e y : X) y + dist n y + dist n y
    linarith only [hs]
  · exact hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (scope_pos u).le)
      (by have := k.leak_nonneg; have := k.nonneg; have := scale_pos u; positivity))

lemma transport (y h : X) (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (p : size f ^ 2 ≤ pair f h)
    (small : size h ^ 2 ≤ m * u.L ^ (0.02:ℝ))
    (absorb : dist (push e h : X) h ^ 2 ≤ m / u.L ^ (0.15:ℝ)) :
    dist (push e y : X) y ^ 2 ≤ m / u.L ^ (0.14:ℝ) + u.L * leak u δ := by
  have hd := rebound y f n h s d o p
  have hd' : dist y (cadd h n) ^ 2 ≤
      m / u.L ^ (0.2:ℝ) + u.L ^ (0.8:ℝ) * leak u δ := by
    have hp := scale_pos u
    let t := u.L ^ (0.25:ℝ)
    have ht : 0 < t := Real.rpow_pos_of_pos hp _
    have hy (a b : ℝ) : 2 * a * b ≤ a ^ 2 * t + b ^ 2 / t := by
      rw [← sub_le_iff_le_add', le_div_iff₀ ht]
      linarith only [sq_nonneg (a * t - b)]
    refine (hd.trans (hy _ _)).trans ((add_le_add
      (mul_le_mul_of_nonneg_right k.opposite_sq ht.le)
      (div_le_div_of_nonneg_right small ht.le)).trans ?_)
    unfold t
    rw [show (m / u.L ^ (0.49:ℝ) + u.L ^ (0.2:ℝ) * leak u δ) * u.L ^ (0.25:ℝ) +
        m * u.L ^ (0.02:ℝ) / u.L ^ (0.25:ℝ) =
        m * u.L ^ (-0.24:ℝ) + leak u δ * u.L ^ (0.45:ℝ) + m * u.L ^ (-0.23:ℝ) by
      rw [show (-0.24:ℝ) = 0.25 - 0.49 by norm_num, show (0.45:ℝ) = 0.2 + 0.25 by norm_num,
        show (-0.23:ℝ) = 0.02 - 0.25 by norm_num, Real.rpow_sub hp, Real.rpow_add hp,
        Real.rpow_sub hp]
      ring, div_eq_mul_inv, ← Real.rpow_neg hp.le]
    linarith only [slack u k.nonneg (-0.24) (-0.2) 2 (by norm_num) (by norm_num),
      slack u k.nonneg (-0.23) (-0.2) 2 (by norm_num) (by norm_num),
      slack u k.leak_nonneg 0.45 0.8 1 (by norm_num) (by norm_num)]
  have hcmp := shift_compare k.isom y (cadd h n)
  rw [k.auto.push_cadd] at hcmp
  have hc := dist_cadd_le (push e h : X) (push e n) h n
  have hw := split_three (w := dist (push e y : X) y)
    (x := dist (push e h : X) h) (y := dist (push e n : X) n)
    (z := 2 * dist y (cadd h n)) dist_nonneg (by linarith only [hcmp, hc])
  have hp := scale_pos u
  have hsh := k.shift_sq
  rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at absorb hd' hsh ⊢
  have hl := slack u k.leak_nonneg 0.2 1 6 (by norm_num) (by norm_num)
  have hl' := slack u k.leak_nonneg 0.8 1 24 (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hl hl'
  linarith only [hw, absorb, hd', hsh, hl, hl',
    slack u k.nonneg (-0.15) (-0.14) 9 (by norm_num) (by norm_num),
    slack u k.nonneg (-0.49) (-0.14) 9 (by norm_num) (by norm_num),
    slack u k.nonneg (-0.2) (-0.14) 36 (by norm_num) (by norm_num)]

end Leakage

lemma Leakage.transport_push {Y : Type*} [Flags Y] {c m : ℝ} {r : Obj Y → Obj X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} {y f n : Y}
    (k : Leakage u m (push r f : X) (push r n) e δ)
    (hr : Grade c r) (hop : cadd f n = 0)
    (o : pair n y = 0) (p : pair y f = 0)
    (small : c * size (cadd y f) ^ 2 ≤ m * u.L ^ (0.02:ℝ))
    (absorb : let h : X := push r (cadd y f)
      dist (push e h : X) h ^ 2 ≤ m / u.L ^ (0.15:ℝ)) :
    dist (push e (push r y : X) : X) (push r y) ^ 2 ≤
      m / u.L ^ (0.14:ℝ) + u.L * leak u δ := by
  refine k.transport _ (push r (cadd y f)) ?_ ?_ ?_ ?_ ?_ absorb
  · have h := dist_cadd_left f n
    rw [hop, dist_origin_left] at h
    rw [hr.size_push_sq, hr.size_push_sq, h]
  · refine (hr.toPush.dist_push_sq_le _ _).trans_eq ?_
    rw [dist_comm, dist_cadd_left, hr.size_push_sq]
  · simpa [o] using hr.le_pair_push (Y := X) n y
  · rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm]
    refine le_trans ?_ (hr.le_pair_push _ _)
    rw [hr.size_push_sq, pair_cadd_right, p, zero_add]
  · rwa [hr.size_push_sq]

end Activation
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X]

lemma dist_sq_clip (x : X) (a b : ℝ) : dist x (clip x a b) ^ 2 =
    ∫ t, (max (min t b) a - t) ^ 2 ∂displ 0 x := by
  obtain ⟨S, h, hx, hy⟩ := exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω ↦ ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω ↦ ω (clip x a b) - ω x) = displ x (clip x a b) := by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb := h.anchor_mem b
  filter_upwards [k.ae_inf hx hb, k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a, k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip, h₂, h₁, h₃, h₄]

private lemma clip_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total t (-a) with ht|ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (-t)^2 * (-t)^6 := by gcongr <;> linarith
      _ = _ := by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h|h
  · rw [min_eq_left h, sub_self]
    norm_num
    positivity
  · rw [min_eq_right h, show (a-t)^2 = (t-a)^2 by ring, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^2 * t^6 := by gcongr; linarith
      _ = _ := by ring

private lemma tail_point (x : ℝ) :
    x ^ 8 ≤ 40320 * (Real.exp x + Real.exp (-x)) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ^ 8 ≤ 40320 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx|hx
  · linarith [h x hx, Real.exp_pos (-x)]
  · linarith [h (-x) (by linarith), Real.exp_pos x]

private lemma clip_bound (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6 * (v : ℝ)^4 / a^6 := by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [min_eq_left ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r := (Real.sqrt v)⁻¹
  have hr : (v : ℝ) * r^2 = 1 := by rw [inv_pow, Real.sq_sqrt hv'.le, mul_inv_cancel₀ hv'.ne']
  have hm (x : ℝ) : (∫ t, Real.exp (x*t) ∂gaussianReal 0 v) =
      Real.exp (0*x + v*x^2/2) := congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t, (v : ℝ)^4 *
      (40320 * (Real.exp (r*t) + Real.exp (-r*t))) / a^6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t ↦ (clip_point ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b := (v : ℝ)^4 * (r*t)^8) ?_
            (mul_le_mul_of_nonneg_left (tail_point _) (by positivity))
          rw [mul_pow, ← mul_assoc, show 8 = 2*4 from rfl, pow_mul r, ← mul_pow,
            hr, one_pow, one_mul]) (by positivity))
  · rw [integral_div, integral_const_mul, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm, hm, neg_sq, hr, zero_mul, zero_mul, zero_add]
    have h : Real.exp (1/2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1 : ℝ)-2⁻¹ = 1/2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [mul_comm (1e6:ℝ)]
    gcongr
    linarith

lemma gaussian_clip_weighted {x : X} {a c : ℝ} {v : ℝ≥0}
    (h : displ 0 x = ENNReal.ofReal c • gaussianReal 0 v)
    (hc : 0 ≤ c) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ c * (1e6 * (v : ℝ)^4 / a^6) := by
  rw [dist_sq_clip, h, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clip_bound _ ha) hc
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Filter

variable {X : Type*} [Flags X] {x y : X}

lemma isCompl_cut (h : cadd x y = 0) {t : ℝ} (ht : displ 0 x {t} = 0) :
    IsCompl (cut x t) (cut y (-t)) := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have ne : ∀ᵐ w ∂μ, w x ≠ t := by
    rw [ae_iff]; simp_rw [not_ne_iff]
    change μ ((fun w => w x) ⁻¹' {t}) = 0
    rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t), m.map_eval hx]
    simpa
  have a := hs.cut_mem hx t
  have b := hs.cut_mem hy (-t)
  have e : ∀ᵐ w ∂μ, w x + w y = 0 := by
    filter_upwards [m.ae_cadd hx hy, m.ae_zero] with w e z
    rwa [h, z, eq_comm] at e
  have r : ∀ᵐ w ∂μ, (w ∈ seen (cut x t) ↔ w ∉ seen (cut y (-t))) := by
    filter_upwards [m.seen_cut hx t, m.seen_cut hy (-t), e, ne] with w s u e ne
    refine s.trans (Iff.trans ?_ (not_congr u).symm)
    rw [not_le]; constructor <;> intro <;> rcases ne.lt_or_gt with h|h <;> linarith
  refine IsCompl.of_eq (bot_unique ?_) (top_unique ?_)
  · apply (m.seen_le_iff hs (hs.patch.inf_mem a b) hs.patch.bot_mem).mp
    filter_upwards [m.seen_inf a b, r] with w hw hne hmem
    exact ((hne.mp (hw.mp hmem).1) (hw.mp hmem).2).elim
  · apply (m.seen_le_iff hs hs.patch.top_mem (hs.patch.sup_mem a b)).mp
    filter_upwards [m.seen_sup a b, r] with w hw hne _
    exact hw.mpr ((or_iff_not_imp_right).mpr hne.mpr)

end

namespace Chi
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation MeasureTheory ProbabilityTheory Set

variable {X Y : Type 1} [Flags X] [Flags Y]
variable {u : Param} {x y : X}

lemma Normal.through (hx : Normal u x) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    Normal u (push r x : Y) := by
  obtain ⟨v,h,k,law⟩ := hx
  exact ⟨v, h, k, by rw [hr.marginal_push, law, hr.rate_eq, ENNReal.ofReal_mul hr.nonneg,
    mul_smul]⟩

lemma Normal.nobump (hx : Normal u x) (t : ℝ) : displ 0 x {t} = 0 := by
  obtain ⟨v,h,k,law⟩ := hx
  have hv : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le h)
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  simp [law]

lemma Normal.tail (hx : Normal u x) :
    dist x (clip x (-scope u) (scope u)) ^ 2 ≤ rate X / u.L ^ (0.5:ℝ) := by
  obtain ⟨v,h,k,law⟩ := hx
  refine (gaussian_clip_weighted law rate_nonneg (scope_pos u)).trans ?_
  rw [← mul_one_div (rate X)]
  refine mul_le_mul_of_nonneg_left ?_ rate_nonneg
  have hp := scale_pos u
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    v.coe_nonneg k 4) (by norm_num)) (by have := scope_pos u; positivity)).trans ?_
  rw [scope, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
    mul_div_assoc, ← Real.rpow_sub hp, one_div, ← Real.rpow_neg hp.le]
  simpa only [one_mul] using slack u (zero_le_one' ℝ)
    (0.001 * (4:ℕ) - 0.1 * (6:ℕ)) (-0.5) 1e6 (by norm_num) le_rfl

lemma Normal.bounds (hx : Normal u x) {a b : ℝ} (h : a ≤ b) :
    len (cut x a) - len (cut x b) ≤ rate X * (b-a) := by
  obtain ⟨v,hv,-,law⟩ := hx
  have hv' : v ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans_le hv)
  rw [← tail_displ, ← tail_displ, ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici,
    Ici_sdiff_Ici, law, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal rate_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ rate_nonneg
  rw [gaussianReal_apply_eq_integral _ hv']
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _t in Ico a b, (1 : ℝ) := integral_mono (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_const _) fun t => by
        rw [gaussianPDFReal]
        refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans (Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        apply inv_le_one_of_one_le₀
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi]
    _ = b - a := by rw [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h),
      smul_eq_mul, mul_one]

lemma Opp.transport (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Embed c r) :
    Opp u (push r x : Y) (push r y) where
  forward := hx.forward.through hr.toGrade
  back := hx.back.through hr.toGrade
  eq := by rw [← hr.push_cadd, hx.eq, hr.toPush.push_zero]
  small := by
    rw [hr.toGrade.size_push_sq, hr.toGrade.rate_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.small hr.nonneg

lemma Opp.compl (hx : Opp u x y) (t) : IsCompl (cut x t) (cut y (-t)) :=
  isCompl_cut hx.eq (hx.forward.nobump t)

lemma Opp.center (hx : Opp u x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    len (clip (push r x : Y) (-scope u) (scope u)) +
    len (clip (push r y : Y) (-scope u) (scope u)) = 0 := by
  rw [← hr.toPush.push_clip, ← hr.toPush.push_clip, hr.len_push, hr.len_push, ← mul_add,
    ← len_cadd, clip_opposite hx.eq (scope_pos _).le, len_zero, mul_zero]

end Chi

end Conjectures.Bsd.ShaPackE

end

theorem Conjectures.Bsd.ClosureShaActivationLeakage : (Conjectures.Bsd.ShaPackE.Activation.LeakageTheory.{1}) := by
  constructor
  · intros X _ p m f n e δ k; exact k.overlap
  · intros X _ p m f n e δ k; exact k.displacement
  · intros X _ p m f n e δ k; exact k.opposite_sq
  · intros X _ p m f n e δ k; exact k.shift_sq
  · intros X _ p m f n e δ k; exact k.transport
  · intros X Y _ _ p c m r e δ y f n k; exact k.transport_push
  · intros _ X _ p x hx; exact hx.tail
  · intros X _ p x hx; exact hx.bounds
  · intros X Y _ _ p x y hx; exact hx.transport
  · intros X _ p x y hx; exact hx.compl
  · intros X Y _ _ p x y hx; exact hx.center
