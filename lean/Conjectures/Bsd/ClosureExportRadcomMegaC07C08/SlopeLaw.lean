import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Existence of slope laws (`SLaw`) from `Deg.FullOn` over a `Sheet.Complete`
rank lattice, plus basic `SLaw` call/put/scale lemmas.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
HeckeWeil/AR/Strike.lean, HeckeWeil/AR/StrikeExist.lean, C03/Slope/Law.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Spreads & `PricePair` existence (`HeckeWeil/AR/StrikeExist.lean`) -/

private def slSpread (s t x : ℝ) : ℝ := max (x - s) 0 - max (x - t) 0

private lemma slSpread_nonneg {s t : ℝ} (hst : s ≤ t) (x : ℝ) : 0 ≤ slSpread s t x :=
  sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)

private lemma slSpread_le {s t : ℝ} (hst : s ≤ t) (x : ℝ) : slSpread s t x ≤ t - s := by
  unfold slSpread
  by_cases h1 : s ≤ x
  · by_cases h2 : t ≤ x
    · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2)]; ring_nf; exact le_rfl
    · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr (le_of_not_ge h2))]
      linarith
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h1)),
      max_eq_right (sub_nonpos.mpr ((le_of_not_ge h1).trans hst))]; linarith

private lemma slSpread_int {μ : Measure ℝ} [IsFiniteMeasure μ] (s t : ℝ) :
    Integrable (slSpread s t) μ :=
  Integrable.of_bound (by unfold slSpread; fun_prop) |t - s| (.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact (abs_max_sub_max_le_abs (x - s) (x - t) 0).trans_eq (congrArg abs (by ring)))

private lemma slSpread_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {s t : ℝ} (hst : s ≤ t) :
    μ.real (Ici t) * (t - s) ≤ ∫ x, slSpread s t x ∂μ ∧
    ∫ x, slSpread s t x ∂μ ≤ μ.real (Ioi s) * (t - s) := by
  have h1 : ∀ x, (Ici t).indicator (fun _ => t - s) x ≤ slSpread s t x := fun x => by
    by_cases hx : t ≤ x
    · rw [indicator_of_mem hx]; unfold slSpread
      rw [max_eq_left (sub_nonneg.mpr (hst.trans hx)), max_eq_left (sub_nonneg.mpr hx)]; ring_nf; exact le_rfl
    · rw [indicator_of_notMem hx]; exact slSpread_nonneg hst x
  have h2 : ∀ x, slSpread s t x ≤ (Ioi s).indicator (fun _ => t - s) x := fun x => by
    by_cases hx : s < x
    · rw [indicator_of_mem hx]; exact slSpread_le hst x
    · rw [indicator_of_notMem hx]; unfold slSpread
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),
        max_eq_right (sub_nonpos.mpr ((le_of_not_gt hx).trans hst)), sub_self]
  constructor
  · have := integral_mono ((integrable_const (t - s) : Integrable _ μ).indicator measurableSet_Ici)
      (slSpread_int (μ := μ) s t) h1
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul] at this
    exact this
  · have := integral_mono (slSpread_int (μ := μ) s t)
      ((integrable_const (t - s) : Integrable _ μ).indicator measurableSet_Ioi) h2
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at this
    exact this

private def slTracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → C s - C t = ∫ x, slSpread s t x ∂μ

private lemma slTracks_reverse {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m : ℝ}
    (h : slTracks μ C) (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    slTracks (Measure.map Neg.neg μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (slSpread_int s t).1]
  have e : (fun x => slSpread s t (-x)) = fun x => (t - s) - slSpread (-t) (-s) x := by
    funext x; unfold slSpread
    by_cases h1 : -t ≤ x <;> by_cases h2 : -s ≤ x
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · exfalso; linarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [e, integral_sub (integrable_const _) (slSpread_int (-t) (-s)), integral_const,
    ← h (-t) (-s) (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s); have ht := he (-t); rw [neg_neg] at hs ht
  linarith

private lemma slTracks_payoff {μ : Measure ℝ} [IsFiniteMeasure μ] {C : ℝ → ℝ}
    (h : slTracks μ C) (hc : 0 ≤ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ (∫ x, max (x - s) 0 ∂μ) = C s := by
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (slSpread s n x))
        (fun n => (slSpread_int s n).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [slSpread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h s n hn, ofReal_integral_eq_lintegral_ofReal (slSpread_int s n)
        (.of_forall (slSpread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right _ _
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal (hc s)]

private lemma slTracks_unique {G V : ℝ → ℝ} {s t : ℝ}
    (h : ∀ a b, a < b → |G a - G b| ≤ (V a - V b) * (b - a)) (hst : s < t) : G s = G t := by
  have k : ∀ (n : ℕ) (a b : ℝ), a < b →
      |G a - G b| ≤ (1 / 2 : ℝ) ^ n * ((V a - V b) * (b - a)) := by
    intro n; induction n with
    | zero => intro a b hab; simpa using h a b hab
    | succ n ih =>
      intro a b hab
      calc |G a - G b|
          ≤ |G a - G ((a + b) / 2)| + |G ((a + b) / 2) - G b| := abs_sub_le _ _ _
        _ ≤ _ := (add_le_add (ih a _ (by linarith)) (ih _ b (by linarith))).trans_eq
            (by rw [pow_succ]; ring)
  have hm := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const _) (fun n => k n s t hst)
  simpa [sub_eq_zero] using hm

private lemma slTracks_of_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {C : ℝ → ℝ}
    (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈ Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    slTracks μ C := by
  let G (s : ℝ) := C s - ∫ x, slSpread s 0 x ∂μ
  have sub : ∀ s t, G s - G t = (C s - C t) - ∫ x, slSpread s t x ∂μ := fun s t => by
    rw [show slSpread s t = fun x => slSpread s 0 x - slSpread t 0 x from by
      funext x; unfold slSpread; ring, integral_sub (slSpread_int s 0) (slSpread_int t 0)]
    change (C s - _) - (C t - _) = _; ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply slTracks_unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := slSpread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]; constructor <;> linarith [hk.1, hk.2]

private lemma slaw_exists_of_pair {C P : ℝ → ℝ} {R m : ℝ}
    (hR : 0 ≤ R) (hc0 : ∀ t, 0 ≤ C t) (hp0 : ∀ t, 0 ≤ P t)
    (hc : Antitone C) (hp : Monotone P)
    (hpar : ∀ t, C t - P t = m - R * t)
    (hconv : ConvexOn ℝ univ C)
    (hcp : Tendsto C atTop (𝓝 0))
    (hpn : Tendsto P atBot (𝓝 0)) :
    ∃ a : SLaw, a.call = C ∧ a.mass = R ∧ a.moment = m := by
  let D (t : ℝ) := P (-t)
  have hD0 : ∀ t, 0 ≤ D t := fun t => hp0 (-t)
  have hDanti : Antitone D := fun _ _ h => hp (neg_le_neg h)
  have hDpar : ∀ s, C s - D (-s) = m - R * s := fun s => by simp [D, hpar]
  have hDtail : Tendsto D atTop (𝓝 0) := hpn.comp tendsto_neg_atTop_atBot
  have hcont : Continuous C := (LipschitzWith.of_dist_le_mul (K := (⟨R, hR⟩ : ℝ≥0)) fun s t => by
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ R * |s - t|
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hc h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hp h, hpar s, hpar t]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hc h)), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hp h, hpar s, hpar t]).continuous
  let quant (r : ℝ) : ℝ := Classical.epsilon fun x => ∀ y, C x + r * x ≤ C y + r * y
  let μ : Measure ℝ := (volume.restrict (Ioo 0 R)).map quant
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hqmin : ∀ {r : ℝ}, r ∈ Ioo 0 R → ∀ y, C (quant r) + r * quant r ≤ C y + r * y := fun {r} hr =>
    Classical.epsilon_spec (p := fun x => ∀ y, C x + r * x ≤ C y + r * y) <| by
      apply (hcont.add (continuous_const.mul continuous_id')).exists_forall_le' 0
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      constructor
      · filter_upwards [eventually_le_atBot ((m - C 0) / (R - r))] with x hx
        linarith [(le_div_iff₀ (sub_pos.mpr hr.2)).mp hx, hDpar x, hD0 (-x)]
      · filter_upwards [eventually_ge_atTop (C 0 / r)] with x hx
        linarith [(div_le_iff₀ hr.1).mp hx, hc0 x]
  have hqanti : AntitoneOn quant (Ioo 0 R) := fun a ha b hb hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith [hqmin ha (quant b), hqmin hb (quant a)]
  have hqmeas : AEMeasurable quant (volume.restrict (Ioo 0 R)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      (Antitone.measurable fun a b hab => hqanti a.2 b.2 hab)
  have hlaw : ∀ {s : Set ℝ}, MeasurableSet s → μ s = volume (quant ⁻¹' s ∩ Ioo 0 R) := fun hs => by
    rw [show μ = (volume.restrict (Ioo 0 R)).map quant from rfl,
      Measure.map_apply_of_aemeasurable hqmeas hs, Measure.restrict_apply' measurableSet_Ioo]
  have hmass : μ.real univ = R := by
    rw [Measure.real, hlaw MeasurableSet.univ, preimage_univ, univ_inter,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hR]
  let sec (s t : ℝ) := (C s - C t) / (t - s)
  have hsec_mem : ∀ {s t}, s < t → sec s t ∈ Icc 0 R := fun {s t} hst => by
    rw [mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
    exact ⟨by linarith [hc hst.le], by linarith [hDpar s, hDpar t, hDanti (neg_le_neg hst.le)]⟩
  have hsec_adj : ∀ {s t u}, s < t → t < u → sec t u ≤ sec s t := fun {s t u} hst htu => by
    dsimp only [sec]
    rw [← neg_sub (C u), ← neg_sub (C t) (C s), neg_div, neg_div, neg_le_neg_iff]
    exact hconv.slope_mono_adjacent trivial trivial hst htu
  have htr : slTracks μ C := slTracks_of_bounds fun s t hst => by
    have hp' := hsec_mem hst
    constructor
    · have g : μ (Ioi t) ≤ ENNReal.ofReal (sec s t) := by
        rw [hlaw measurableSet_Ioi,
          ← show volume (Ioc 0 (sec s t)) = ENNReal.ofReal (sec s t) from by rw [Real.volume_Ioc, sub_zero]]
        refine measure_mono fun r hr => ⟨hr.2.1, ?_⟩
        refine le_trans ?_ (hsec_adj hst (show t < quant r from hr.1))
        dsimp only [sec]; rw [le_div_iff₀ (sub_pos.mpr (show t < quant r from hr.1))]
        have hqm : C (quant r) + r * quant r ≤ C t + r * t := hqmin hr.2 t
        linarith
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (ENNReal.toReal_ofReal hp'.1)
    · have g : ENNReal.ofReal (sec s t) ≤ μ (Ioi s) := by
        rw [hlaw measurableSet_Ioi,
          ← show volume (Ioo 0 (sec s t)) = ENNReal.ofReal (sec s t) from by rw [Real.volume_Ioo, sub_zero]]
        refine measure_mono fun r hr => ?_
        have he : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le hp'.2⟩
        refine ⟨show s < quant r from lt_of_not_ge fun hn => hr.2.not_ge ?_, he⟩
        rcases hn.eq_or_lt with heq | hlt
        · dsimp only [sec]; rw [div_le_iff₀ (sub_pos.mpr hst)]
          have := hqmin he t; rw [heq] at this; linarith
        · refine (hsec_adj hlt hst).trans ?_
          dsimp only [sec]; rw [div_le_iff₀ (sub_pos.mpr hlt)]
          linarith [hqmin he s]
      exact (ENNReal.toReal_ofReal hp'.1).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) g)
  have htr_rev := slTracks_reverse htr (by rw [hmass]; exact hDpar)
  have hcall_eq : ∀ s, (∫ x, max (x - s) 0 ∂μ) = C s := fun s => (slTracks_payoff htr hc0 hcp s).2
  have hput_eq : ∀ s, (∫ x, max (s - x) 0 ∂μ) = P s := fun s => by
    have h1 := (slTracks_payoff htr_rev hD0 hDtail (-s)).2
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)] at h1
    simpa [D, sub_eq_add_neg, add_comm] using h1
  have hn1 : Integrable (fun x => max (-x - 0) 0) μ := by
    simpa [Function.comp_def, sub_zero] using ((slTracks_payoff htr_rev hD0 hDtail 0).1).comp_measurable measurable_neg
  have hint : Integrable (fun x => x) μ := by
    have hp1 := (slTracks_payoff htr hc0 hcp 0).1
    refine (hp1.sub hn1).congr (.of_forall fun x => ?_)
    change max (x - 0) 0 - max (-x - 0) 0 = x
    by_cases hx : 0 ≤ x
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hmom : (∫ x, x ∂μ) = m := by
    have hpar0 : (∫ x, max (x - 0) 0 ∂μ) - (∫ x, max (0 - x) 0 ∂μ) = ∫ x, x ∂μ := by
      rw [← integral_sub (slTracks_payoff htr hc0 hcp 0).1 (by simpa [sub_eq_add_neg] using hn1)]
      congr 1; funext x
      by_cases hx : 0 ≤ x
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [hcall_eq 0, hput_eq 0] at hpar0
    linarith [hpar 0]
  exact ⟨⟨μ, hint⟩, funext hcall_eq, hmass, hmom⟩

/-! ## 2. `SLaw` helpers & `Deg.FullOn` slope existence (`C03/Slope/Law.lean`) -/

lemma sLaw_call_ext {a b : SLaw} (h : ∀ t, a.call t = b.call t) : a = b := by
  have strike_slope_left : ∀ (c : SLaw) (t : ℝ),
      Tendsto (fun s => (c.call s - c.call t) / (t - s)) (𝓝[<] t) (𝓝 (c.μ.real (Ici t))) := fun c t => by
    have hpay : ∀ s, Integrable (fun x => max (x - s) 0) c.μ := fun s =>
      (c.integrable.sub (integrable_const s)).sup (integrable_const 0)
    have hsub : ∀ s, c.call s - c.call t = ∫ x, (max (x - s) 0 - max (x - t) 0) ∂c.μ :=
      fun s => (integral_sub (hpay s) (hpay t)).symm
    rw [show c.μ.real (Ici t) = ∫ x, (Ici t).indicator (fun _ => (1 : ℝ)) x ∂c.μ from
      by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]]
    simp only [hsub, ← integral_div]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (.of_forall fun s => ((slSpread_int s t).div_const _).1) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_pos.mpr hs).ne')]
      exact (abs_max_sub_max_le_abs (x - s) (x - t) 0).trans_eq (congrArg abs (by ring))
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      rcases lt_or_ge x t with hx | hx
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with s hs hs'
        rw [indicator_of_notMem (mt mem_Ici.mp hx.not_ge),
          max_eq_right (sub_nonpos.mpr hs'.le), max_eq_right (sub_nonpos.mpr hx.le), sub_self, zero_div]
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [indicator_of_mem (mem_Ici.mpr hx),
          max_eq_left (sub_nonneg.mpr (hs.le.trans hx)), max_eq_left (sub_nonneg.mpr hx),
          show (x - s) - (x - t) = t - s by ring, div_self (sub_pos.mpr hs).ne']
  apply SLaw.ext; apply Measure.ext_of_Ici; intro t
  rw [← ofReal_measureReal (μ := a.μ), ← ofReal_measureReal (μ := b.μ)]
  congr 1
  apply tendsto_nhds_unique (strike_slope_left a t)
  have heq : (fun s => (a.call s - a.call t) / (t - s)) =
      (fun s => (b.call s - b.call t) / (t - s)) := funext fun s => by rw [h s, h t]
  rw [heq]; exact strike_slope_left b t

lemma sLaw_call_scale (a : SLaw) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (a.scale r).call t = r * a.call t := by
  change ∫ x, max (x - t) 0 ∂(r.toNNReal • a.μ) = r * ∫ x, max (x - t) 0 ∂a.μ
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hr]

lemma sLaw_put_scale (a : SLaw) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (a.scale r).put t = r * a.put t := by
  change ∫ x, max (t - x) 0 ∂(r.toNNReal • a.μ) = r * ∫ x, max (t - x) 0 ∂a.μ
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hr]

lemma deg_fullOn_slope {G : Sheet} [G.Length] [G.Complete] {D : Deg G.Cut ℝ} {x : G.Cut}
    (h : D.FullOn x) :
    D.slope.call = D.H ∧ D.slope.mass = len x ∧ D.slope.moment = D.deg x := by
  have hne : ∀ t, Set.Nonempty (D.score t '' {y | D.Reg y}) := fun t => ⟨_, ⊥, h.bot, rfl⟩
  have hbdd : ∀ t, BddAbove (D.score t '' {y | D.Reg y}) := fun t => by
    obtain ⟨B, hB⟩ := h.bdd
    exact ⟨B + |t| * len x, by
      rintro _ ⟨y, hy, rfl⟩
      have hly : 0 ≤ len y := by simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ y)
      have hlm : len y ≤ len x := len_mono (h.le hy)
      have : -t * len y ≤ |t| * len x :=
        (mul_le_mul_of_nonneg_right (neg_le_abs t) hly).trans
          (mul_le_mul_of_nonneg_left hlm (abs_nonneg t))
      dsimp only [Deg.score]; linarith [hB hy]⟩
  have hC0 : ∀ t, 0 ≤ D.H t := fun t =>
    le_trans (by simp [Deg.score, h.deg_bot, Cut.len_bot]) (le_csSup (hbdd t) ⟨⊥, h.bot, rfl⟩)
  have hP0 : ∀ t, 0 ≤ D.H t - (D.deg x - len x * t) := fun t => by
    have hsup : D.score t x ≤ D.H t := le_csSup (hbdd t) ⟨x, h.top, rfl⟩
    dsimp only [Deg.score] at hsup; nlinarith
  have hCanti : Antitone D.H := fun s t hst =>
    csSup_le (hne t) fun _ ⟨y, hy, he⟩ => he ▸ le_trans (by
      have hly : 0 ≤ len y := by simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ y)
      dsimp only [Deg.score]; nlinarith) (le_csSup (hbdd s) ⟨y, hy, rfl⟩)
  have hPmono : Monotone (fun t => D.H t - (D.deg x - len x * t)) := fun s t hst => by
    have hle : D.H s - (D.deg x - len x * s) ≤ D.H t - (D.deg x - len x * t) := by
      rw [sub_le_iff_le_add]
      refine csSup_le (hne s) fun _ ⟨y, hy, he⟩ => he ▸ ?_
      have hsup : D.score t y ≤ D.H t := le_csSup (hbdd t) ⟨y, hy, rfl⟩
      have hlm : len y ≤ len x := len_mono (h.le hy)
      dsimp only [Deg.score] at hsup ⊢; nlinarith
    exact hle
  have hconv : ConvexOn ℝ univ D.H := ⟨convex_univ, fun s _ t _ a b ha hb hab => by
    refine csSup_le (hne _) fun _ ⟨y, hy, he⟩ => he ▸ ?_
    have hs := le_csSup (hbdd s) ⟨y, hy, rfl⟩
    have ht := le_csSup (hbdd t) ⟨y, hy, rfl⟩
    have hlin : D.score (a * s + b * t) y = a * D.score s y + b * D.score t y := by
      dsimp only [Deg.score]
      have h1 : a * D.deg y + b * D.deg y = D.deg y := by linear_combination D.deg y * hab
      linarith
    simp only [smul_eq_mul]
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)⟩
  have hcp : Tendsto D.H atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ y : G.Cut, D.Reg y ∧ ε / 2 ≤ D.deg y - (n : ℝ) * len y := fun n => by
      obtain ⟨t, ht, hdist⟩ := hnot n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hC0 t)] at hdist
      have hlt : ε / 2 < D.H t := by linarith
      obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hne t) hlt
      have hly : 0 ≤ len y := by simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ y)
      exact ⟨y, hy, by dsimp only [Deg.score] at hgt; nlinarith⟩
    choose y hy_reg hy_ge using hex
    obtain ⟨B, hB⟩ := h.bdd
    have hlim : Tendsto y atTop (𝓝 ⊥) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt ((B - ε / 2) / δ)
      refine ⟨max N 1, fun n hn => ?_⟩
      have hpos : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right N 1) hn)
      have hnN : (B - ε / 2) / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
      have hly : len (y n) < δ := by
        have h1 : (n : ℝ) * len (y n) ≤ B - ε / 2 := by linarith [hy_ge n, hB (hy_reg n)]
        have h2 : B - ε / 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hnN
        nlinarith
      rw [Cut.dist_eq, d1_of_ge bot_le, Cut.len_bot, sub_zero]
      exact hly
    have hmem : (⊥, ε / 2) ∈ {p : G.Cut × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} :=
      h.closed.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
        (.of_forall fun n => ⟨hy_reg n, by
          have hly : 0 ≤ len (y n) := by simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ y n)
          nlinarith [hy_ge n]⟩)
    linarith [hmem.2, h.deg_bot]
  have hpn : Tendsto (fun t => D.H t - (D.deg x - len x * t)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    have hnot' : ∀ N : ℝ, ∃ t ≤ N, ε ≤ dist (D.H t - (D.deg x - len x * t)) 0 := by
      intro N; by_contra hN; push Not at hN
      exact hnot (eventually_atBot.mpr ⟨N, hN⟩)
    have hex : ∀ n : ℕ, ∃ y : G.Cut, D.Reg y ∧ D.deg x + ε / 2 ≤ D.deg y - (n : ℝ) * (len x - len y) :=
      fun n => by
        obtain ⟨t, ht, hdist⟩ := hnot' (-(n : ℝ))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hP0 t)] at hdist
        have hlt : D.deg x - len x * t + ε / 2 < D.H t := by linarith
        obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hne t) hlt
        have hlm : 0 ≤ len x - len y := sub_nonneg.mpr (len_mono (h.le hy))
        exact ⟨y, hy, by dsimp only [Deg.score] at hgt; nlinarith⟩
    choose y hy_reg hy_ge using hex
    obtain ⟨B, hB⟩ := h.bdd
    have hlim : Tendsto y atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt ((B - D.deg x - ε / 2) / δ)
      refine ⟨max N 1, fun n hn => ?_⟩
      have hpos : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right N 1) hn)
      have hnN : (B - D.deg x - ε / 2) / δ < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
      have hly : len x - len (y n) < δ := by
        have h1 : (n : ℝ) * (len x - len (y n)) ≤ B - D.deg x - ε / 2 := by
          linarith [hy_ge n, hB (hy_reg n)]
        have h2 : B - D.deg x - ε / 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hnN
        nlinarith
      rw [Cut.dist_eq, d1_of_le (h.le (hy_reg n))]
      exact hly
    have hmem : (x, D.deg x + ε / 2) ∈ {p : G.Cut × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} :=
      h.closed.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
        (.of_forall fun n => ⟨hy_reg n, by
          have hlm : 0 ≤ len x - len (y n) := sub_nonneg.mpr (len_mono (h.le (hy_reg n)))
          dsimp only; nlinarith [hy_ge n]⟩)
    linarith [hmem.2]
  obtain ⟨σ, hσc, hσm, hσd⟩ := slaw_exists_of_pair
    (by simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ x))
    hC0 hP0 hCanti hPmono (fun _ => by ring) hconv hcp hpn
  have hspec : D.slope.call = D.H := Classical.epsilon_spec (p := fun τ : SLaw => τ.call = D.H) ⟨σ, hσc⟩
  have heq : D.slope = σ := sLaw_call_ext (fun t => by rw [hspec, hσc])
  exact ⟨hspec, heq ▸ hσm, heq ▸ hσd⟩

end Conjectures.Bsd.RadcomMegaC07C08
