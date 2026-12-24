import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense

/-!
Heat annealing schedule with `ε`-approximate optimizers, uniform-on-compacts
convolution limit `slaw_mul_call_tendsto`, tilt `PricePair` laws, and
`tiltCompat_of_dense` for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.HeatH

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom

section SLawBasic

theorem slaw_call_int (a : SLaw) (t : ℝ) : Integrable (fun x => max (x - t) 0) a.μ :=
  Strike.payoff a.integrable t

theorem slaw_put_int (a : SLaw) (t : ℝ) : Integrable (fun x => max (t - x) 0) a.μ :=
  ((integrable_const t).sub a.integrable).sup (integrable_const 0)

theorem slaw_call_nonneg (a : SLaw) (t : ℝ) : 0 ≤ a.call t :=
  integral_nonneg fun _ => le_max_right _ _

theorem slaw_put_nonneg (a : SLaw) (t : ℝ) : 0 ≤ a.put t :=
  integral_nonneg fun _ => le_max_right _ _

theorem slaw_call_antitone (a : SLaw) : Antitone a.call := fun _ _ h =>
  integral_mono (slaw_call_int a _) (slaw_call_int a _)
    fun _ => max_le_max (sub_le_sub_left h _) le_rfl

theorem slaw_put_monotone (a : SLaw) : Monotone a.put := fun _ _ h =>
  integral_mono (slaw_put_int a _) (slaw_put_int a _)
    fun _ => max_le_max (sub_le_sub_right h _) le_rfl

theorem slaw_parity (a : SLaw) (t : ℝ) : a.call t - a.put t = a.moment - a.mass * t := by
  rw [SLaw.call, SLaw.put, SLaw.moment, SLaw.mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub a.integrable (integrable_const t),
    ← integral_sub (slaw_call_int a t) (slaw_put_int a t)]
  congr 1; funext x; grind

theorem slaw_call_lip (a : SLaw) (s t : ℝ) : |a.call s - a.call t| ≤ a.mass * |s - t| := by
  have h1 := Strike.strike_sub a.integrable s t
  change |strike a.μ s - strike a.μ t| ≤ a.mass * |s - t|
  rw [h1, ← Real.norm_eq_abs]
  calc ‖∫ x, Strike.spread s t x ∂a.μ‖
      ≤ ∫ x, ‖Strike.spread s t x‖ ∂a.μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, |t - s| ∂a.μ := integral_mono (Strike.spread_int s t).norm
        (integrable_const _) fun x => (Real.norm_eq_abs _).trans_le (Strike.abs_spread s t x)
    _ = a.mass * |s - t| := by rw [integral_const, smul_eq_mul, abs_sub_comm]; rfl

theorem slaw_call_convex (a : SLaw) : ConvexOn ℝ univ a.call := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, SLaw.call]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((slaw_call_int a s).const_mul p) ((slaw_call_int a t).const_mul q)]
  refine integral_mono (slaw_call_int a _)
    (((slaw_call_int a s).const_mul p).add ((slaw_call_int a t).const_mul q)) fun x => ?_
  have hlin : x - (p * s + q * t) = p * (x - s) + q * (x - t) := by
    calc x - (p * s + q * t) = (p + q) * x - (p * s + q * t) := by rw [hpq, one_mul]
      _ = p * (x - s) + q * (x - t) := by ring
  rw [hlin]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))
    (add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _)))

theorem slaw_call_tail (a : SLaw) : Tendsto a.call atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => max x 0)
    (Eventually.of_forall fun t => (slaw_call_int a t).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith) le_rfl)
    (slaw_call_int a 0 |>.congr (Eventually.of_forall fun x => by simp))
    (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun t ht =>
        (max_eq_right (sub_nonpos.mpr ht)).symm))
  unfold SLaw.call; simpa only [integral_zero] using h

theorem slaw_put_tail (a : SLaw) : Tendsto a.put atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => max (-x) 0)
    (Eventually.of_forall fun t => (slaw_put_int a t).aestronglyMeasurable)
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith) le_rfl)
    (slaw_put_int a 0 |>.congr (Eventually.of_forall fun x => by simp))
    (Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_le_atBot x).mono fun t ht =>
        (max_eq_right (sub_nonpos.mpr ht)).symm))
  unfold SLaw.put; simpa only [integral_zero] using h

theorem slaw_mul_call (a b : SLaw) (t : ℝ) :
    (a * b).call t = ∫ u, b.call (t - u) ∂a.μ := by
  unfold SLaw.call
  rw [SLaw.μ_mul, Measure.conv]
  have hint : Integrable (fun p : ℝ × ℝ => max ((p.1 + p.2) - t) 0) (a.μ.prod b.μ) :=
    (((a.integrable.comp_fst b.μ).add (b.integrable.comp_snd a.μ)).sub (integrable_const t)).sup
      (integrable_const 0)
  rw [integral_map (by fun_prop) (slaw_call_int (a * b) t).aestronglyMeasurable,
    integral_prod _ hint]
  congr 1; funext u; congr 1; funext v; ring_nf

theorem slaw_call_integrable (a b : SLaw) (t : ℝ) :
    Integrable (fun u => b.call (t - u)) a.μ := by
  have hbound : ∀ u, ‖b.call (t - u)‖ ≤ b.call 0 + b.mass * (|t| + |u|) := fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (slaw_call_nonneg b (t - u))]
    have hlip := (abs_le.mp (slaw_call_lip b (t - u) 0)).2
    have habs : |(t - u) - 0| ≤ |t| + |u| := by simpa using abs_sub t u
    have hmb : 0 ≤ b.mass := measureReal_nonneg
    nlinarith
  have hc : Continuous (fun u => b.call (t - u)) :=
    (Strike.continuous b.integrable).comp (continuous_const.sub continuous_id)
  have hdom : Integrable (fun u => b.call 0 + b.mass * (|t| + |u|)) a.μ :=
    (integrable_const _).add (((integrable_const _).add a.integrable.abs).const_mul _)
  exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall hbound)

theorem slaw_mul_call_sub_le (a b b' : SLaw) (t δ : ℝ)
    (hδ : ∀ s, |b.call s - b'.call s| ≤ δ) :
    |(a * b).call t - (a * b').call t| ≤ a.mass * δ := by
  rw [slaw_mul_call, slaw_mul_call]
  have hint1 := slaw_call_integrable a b t
  have hint2 := slaw_call_integrable a b' t
  rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  calc ‖∫ u, (b.call (t - u) - b'.call (t - u)) ∂a.μ‖
      ≤ ∫ u, ‖b.call (t - u) - b'.call (t - u)‖ ∂a.μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, δ ∂a.μ := integral_mono (hint1.sub hint2).norm (integrable_const _)
        fun u => (Real.norm_eq_abs _).trans_le (hδ (t - u))
    _ = a.mass * δ := by rw [integral_const, smul_eq_mul]; rfl

theorem slaw_mass_mul (a b : SLaw) : (a * b).mass = a.mass * b.mass := by
  rw [SLaw.mass, SLaw.μ_mul, Measure.conv, Measure.real,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; rfl

theorem slaw_moment_mul (a b : SLaw) :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  rw [SLaw.moment, SLaw.μ_mul, Measure.conv,
    integral_map (by fun_prop) (a * b).integrable.aestronglyMeasurable,
    integral_add (a.integrable.comp_fst b.μ) (b.integrable.comp_snd a.μ),
    integral_fun_fst (fun x => x), integral_fun_snd (fun x => x),
    mul_comm a.moment]; rfl

/-- Uniform convergence on `ℝ` of calls when mass/moment match and calls converge pointwise above limit. -/
theorem slaw_call_uniform_of_ge {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a : SLaw}
    (hm : ∀ᶠ i in l, (f i).mass = a.mass)
    (hM : ∀ᶠ i in l, (f i).moment = a.moment)
    (hge : ∀ᶠ i in l, ∀ s, a.call s ≤ (f i).call s)
    (hlim : ∀ s, Tendsto (fun i => (f i).call s) l (𝓝 (a.call s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s, |(f i).call s - a.call s| ≤ ε := by
  obtain ⟨R1, hR1⟩ := eventually_atTop.mp ((slaw_call_tail a).eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨R2, hR2⟩ := eventually_atBot.mp ((slaw_put_tail a).eventually (gt_mem_nhds (half_pos hε)))
  let R := max 1 (max R1 (-R2))
  have hR_pos : 0 < R := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have haR : a.call R < ε / 2 := hR1 R ((le_max_left _ _).trans (le_max_right _ _))
  have hpR : a.put (-R) < ε / 2 := hR2 (-R) (by
    have h1 : -R2 ≤ R := (le_max_right R1 (-R2)).trans (le_max_right 1 (max R1 (-R2)))
    linarith)
  let h := ε / (4 * (a.mass + 1))
  have hh : 0 < h := div_pos hε (by have : 0 ≤ a.mass := measureReal_nonneg; linarith)
  let N := Nat.ceil (2 * R / h)
  let grid : Fin (N + 1) → ℝ := fun k => min R (-R + (k : ℝ) * h)
  have hfin : ∀ᶠ i in l, ∀ k : Fin (N + 1), |(f i).call (grid k) - a.call (grid k)| < ε / 2 :=
    (eventually_all.mpr fun k => (hlim (grid k)).eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono
      fun i hi k => by simpa [Real.dist_eq] using hi k
  filter_upwards [hm, hM, hge, hfin] with i him hiM hige hifin s
  rw [abs_of_nonneg (sub_nonneg.mpr (hige s))]
  by_cases hs1 : R ≤ s
  · have h1 := slaw_call_antitone (f i) hs1
    have h2 : a.call s ≥ 0 := slaw_call_nonneg a s
    have hgN : grid (Fin.last N) = R := by
      apply min_eq_left
      have h1 : 2 * R ≤ (N : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil (2 * R / h))
      change R ≤ -R + (N : ℝ) * h; linarith
    have h3 := hifin (Fin.last N)
    rw [hgN, abs_of_nonneg (sub_nonneg.mpr (hige R))] at h3
    linarith
  · by_cases hs2 : s ≤ -R
    · have hpar_i := slaw_parity (f i) s
      have hpar_a := slaw_parity a s
      rw [him, hiM] at hpar_i
      have hpe : (f i).call s - a.call s = (f i).put s - a.put s := by linarith
      rw [hpe]
      have h1 := slaw_put_monotone (f i) hs2
      have h2 := slaw_put_nonneg a s
      have h3 : (f i).put (-R) - a.put (-R) = (f i).call (-R) - a.call (-R) := by
        have p1 := slaw_parity (f i) (-R); have p2 := slaw_parity a (-R)
        rw [him, hiM] at p1; linarith
      have hg0 : grid 0 = -R := by simp [grid]; linarith
      have h4 := hifin 0; rw [hg0, abs_of_nonneg (sub_nonneg.mpr (hige (-R)))] at h4
      linarith
    · push_neg at hs1 hs2
      let k := Nat.floor ((s + R) / h)
      have hk_le : k ≤ N := (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)).trans (Nat.floor_le_ceil _)
      let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
      have hdiv : 0 ≤ (s + R) / h := div_nonneg (by linarith) hh.le
      have hgk_eq : grid kf = -R + (k : ℝ) * h := by
        apply min_eq_right
        have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le hdiv) hh.le
        rw [div_mul_cancel₀ _ hh.ne'] at hfl; linarith
      have hsk_nn : 0 ≤ s - grid kf := by
        rw [hgk_eq]
        have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le hdiv) hh.le
        rw [div_mul_cancel₀ _ hh.ne'] at hfl; linarith
      have hsk_le : s - grid kf ≤ h := by
        rw [hgk_eq]
        have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((s + R) / h)) hh
        rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hfl; linarith
      have hli := (abs_le.mp (slaw_call_lip (f i) s (grid kf))).2
      have hla := (abs_le.mp (slaw_call_lip a (grid kf) s)).2
      rw [him, abs_of_nonneg hsk_nn] at hli
      rw [abs_sub_comm, abs_of_nonneg hsk_nn] at hla
      have hkfin := (abs_le.mp (hifin kf).le).2
      have hm_nn : 0 ≤ a.mass := measureReal_nonneg
      have hms : a.mass * (s - grid kf) ≤ a.mass * h := mul_le_mul_of_nonneg_left hsk_le hm_nn
      have h2mh : 2 * a.mass * h ≤ ε / 2 := by
        calc 2 * a.mass * h ≤ 2 * (a.mass + 1) * h := by nlinarith
          _ = ε / 2 := by unfold h; field_simp; ring
      linarith

/-- Finite piecewise-linear convex approximant to `u ↦ b.call (t - u)` on `[-R, R]`,
extended with slope `0` on `(-∞, -R]` and slope `b.mass` on `[R, ∞)`. -/
theorem exists_pwl_approx (b : SLaw) (t R : ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₀ c₁ : ℝ) (m : ℕ) (w u : Fin m → ℝ),
      ∀ x : ℝ,
        |b.call (t - x) - (c₀ + c₁ * x + ∑ k, w k * max (x - u k) 0)| ≤
          δ + b.call (t + R) + b.put (t - R) := by
  let φ : ℝ → ℝ := fun x => b.call (t - x)
  have hφ_lip : ∀ x y, |φ x - φ y| ≤ b.mass * |x - y| := fun x y => by
    simpa [φ, show (t - x) - (t - y) = y - x by ring, abs_sub_comm] using slaw_call_lip b (t - x) (t - y)
  let h := δ / (2 * (b.mass + 1))
  have hh : 0 < h := div_pos hδ (by have : 0 ≤ b.mass := measureReal_nonneg; linarith)
  let M := Nat.ceil (2 * R / h) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let u : Fin M → ℝ := fun k => -R + (k : ℝ) * (2 * R / M)
  have hstep : 0 < 2 * R / M := by positivity
  have hstep_le : 2 * R / M ≤ h := by
    have h1 : 2 * R / h ≤ (Nat.ceil (2 * R / h) : ℝ) := Nat.le_ceil _
    have h2 : 2 * R / h ≤ (M : ℝ) := h1.trans (by exact_mod_cast Nat.le_succ _)
    have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    rw [div_le_iff₀ hM_r]
    have := (div_le_iff₀ hh).mp h2
    linarith
  -- Slopes on intervals [u k, u (k+1)] (with slope[-1] = 0, slope[M] = b.mass)
  let sl (k : ℕ) : ℝ :=
    if hk : k < M then (φ (-R + ((k + 1 : ℕ) : ℝ) * (2 * R / M)) - φ (-R + (k : ℝ) * (2 * R / M))) / (2 * R / M)
    else b.mass
  let w : Fin (M + 1) → ℝ := fun k =>
    if k.val = 0 then sl 0
    else sl k.val - sl (k.val - 1)
  let pts : Fin (M + 1) → ℝ := fun k => -R + (k : ℝ) * (2 * R / M)
  let L : ℝ → ℝ := fun x => φ (-R) + ∑ k : Fin (M + 1), w k * max (x - pts k) 0
  have hsum_w : ∀ r : ℕ, (hr : r ≤ M) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ r), w k = sl r := by
    intro r hr
    induction r with
    | zero =>
      have hfilt : Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ 0) = {0} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
        omega
      rw [hfilt, Finset.sum_singleton]; dsimp only [w]; rw [Fin.val_zero, ite_eq_left rfl]
    | succ r ihr =>
      have hfilt : Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ r + 1) =
          insert ⟨r + 1, by omega⟩ (Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨r + 1, by omega⟩ : Fin (M + 1)) ∉ Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.sum_insert hnm, ihr (Nat.le_of_succ_le hr)]
      dsimp only [w]
      rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; ring
  have hL_val : ∀ j : Fin (M + 1), L (pts j) = φ (pts j) := fun j => by
    have hsum : ∀ m : ℕ, (hm : m ≤ M) →
        L (pts ⟨m, by omega⟩) = φ (pts ⟨m, by omega⟩) := by
      intro m hm
      induction m with
      | zero =>
        have h0 : pts ⟨0, by omega⟩ = -R := by simp [pts]
        simp only [L, h0]
        have : ∑ k : Fin (M + 1), w k * max (-R - pts k) 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk : -R - pts k ≤ 0 := by
              dsimp [pts]; have hk0 : 0 ≤ (k.val : ℝ) * (2 * R / M) := by positivity
              linarith
            rw [max_eq_right hk, mul_zero]
        rw [this, add_zero]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        have hm_lt : m < M := hm
        have hdiff : L (pts ⟨m + 1, by omega⟩) - L (pts ⟨m, by omega⟩) =
            (2 * R / M) * sl m := by
          dsimp [L]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have hterm : ∀ k : Fin (M + 1),
              w k * max (pts ⟨m + 1, by omega⟩ - pts k) 0 - w k * max (pts ⟨m, by omega⟩ - pts k) 0 =
                if k.val ≤ m then w k * (2 * R / M) else 0 := fun k => by
            by_cases hk : k.val ≤ m
            · rw [ite_eq_left hk]
              have h1 : 0 ≤ pts ⟨m, by omega⟩ - pts k := by
                dsimp [pts]; have : (k.val : ℝ) ≤ m := by exact_mod_cast hk
                nlinarith
              have h2 : 0 ≤ pts ⟨m + 1, by omega⟩ - pts k := by
                dsimp [pts]; have : (k.val : ℝ) ≤ m + 1 := by exact_mod_cast (Nat.le_succ_of_le hk)
                push_cast; nlinarith
              rw [max_eq_left h1, max_eq_left h2]
              dsimp [pts]; push_cast; ring
            · rw [ite_eq_right hk]
              have h1 : pts ⟨m, by omega⟩ - pts k ≤ 0 := by
                dsimp [pts]; have : (m : ℝ) < k.val := by exact_mod_cast (lt_of_not_ge hk)
                nlinarith
              have h2 : pts ⟨m + 1, by omega⟩ - pts k ≤ 0 := by
                dsimp [pts]; have : (m + 1 : ℝ) ≤ k.val := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hk))
                push_cast; nlinarith
              rw [max_eq_right h1, max_eq_right h2]; ring
          simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul]
          rw [hsum_w m hm_lt.le, mul_comm]
        have hsm : (2 * R / M) * sl m = φ (pts ⟨m + 1, by omega⟩) - φ (pts ⟨m, by omega⟩) := by
          simp only [sl, dite_eq_left hm_lt, pts]; field_simp
        linarith
    exact hsum j.val (Nat.lt_succ_iff.mp j.isLt)
  have hsl_bd : ∀ k : ℕ, |sl k| ≤ b.mass := fun k => by
    dsimp [sl]
    by_cases hk : k < M
    · rw [ite_eq_left hk, abs_div, abs_of_pos hstep, div_le_iff₀ hstep]
      have := hφ_lip (-R + ((k + 1 : ℕ) : ℝ) * (2 * R / M)) (-R + (k : ℝ) * (2 * R / M))
      have hd : |(-R + ((k + 1 : ℕ) : ℝ) * (2 * R / M)) - (-R + (k : ℝ) * (2 * R / M))| = 2 * R / M := by
        push_cast; rw [show (-R + ((k : ℝ) + 1) * (2 * R / M)) - (-R + (k : ℝ) * (2 * R / M)) = 2 * R / M by ring,
          abs_of_pos hstep]
      rwa [hd] at this
    · rw [ite_eq_right hk, abs_of_nonneg (show 0 ≤ b.mass from measureReal_nonneg)]
  have hL_seg : ∀ (j : Fin M) {x : ℝ}, pts j.castSucc ≤ x → x ≤ pts j.succ →
      L x - L (pts j.castSucc) = sl j.val * (x - pts j.castSucc) := fun j {x} hxl hxr => by
    dsimp [L]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin (M + 1),
        w k * max (x - pts k) 0 - w k * max (pts j.castSucc - pts k) 0 =
          if k.val ≤ j.val then w k * (x - pts j.castSucc) else 0 := fun k => by
      by_cases hk : k.val ≤ j.val
      · rw [ite_eq_left hk]
        have h1 : pts k ≤ pts j.castSucc := by
          dsimp [pts]; have : (k.val : ℝ) ≤ j.val := by exact_mod_cast hk
          nlinarith [hstep]
        rw [max_eq_left (sub_nonneg.mpr (h1.trans hxl)), max_eq_left (sub_nonneg.mpr h1)]; ring
      · rw [ite_eq_right hk]
        have h1 : pts j.succ ≤ pts k := by
          dsimp [pts]; have : (j.val + 1 : ℝ) ≤ k.val := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hk))
          push_cast; nlinarith [hstep]
        have h2 : pts j.castSucc ≤ pts j.succ := by dsimp [pts]; push_cast; nlinarith [hstep]
        rw [max_eq_right (sub_nonpos.mpr (hxr.trans h1)), max_eq_right (sub_nonpos.mpr (h2.trans h1))]; ring
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul, hsum_w j.val (Nat.le_of_lt j.isLt)]
  refine ⟨φ (-R), 0, M + 1, w, pts, fun x => ?_⟩
  simp only [zero_mul, add_zero]
  change |φ x - L x| ≤ δ + b.call (t + R) + b.put (t - R)
  have hpR_eq : pts (Fin.last M) = R := by
    dsimp [pts]; have hM_r : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp; ring
  have hp0_eq : pts 0 = -R := by simp [pts]
  have hcb_nn : 0 ≤ b.call (t + R) := slaw_call_nonneg b _
  have hpb_nn : 0 ≤ b.put (t - R) := slaw_put_nonneg b _
  by_cases hx1 : x ≤ -R
  · have hLx : L x = φ (-R) := by
      dsimp [L]; rw [Finset.sum_eq_zero fun k _ => by
        have hk : x - pts k ≤ 0 := by
          dsimp [pts]; have hk0 : 0 ≤ (k.val : ℝ) * (2 * R / M) := by positivity
          linarith
        rw [max_eq_right hk, mul_zero], add_zero]
    rw [hLx]
    have h1 : 0 ≤ φ x := slaw_call_nonneg b _
    have h2 : φ x ≤ φ (-R) := slaw_call_antitone b (by linarith)
    have hφnR : φ (-R) = b.call (t + R) := by dsimp [φ]; ring_nf
    rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hx2 : R ≤ x
    · have hLx : L x = φ R + b.mass * (x - R) := by
        have hLR : L R = φ R := by rw [← hpR_eq]; exact hL_val (Fin.last M)
        dsimp [L] at hLR ⊢
        have hdiff : ∑ k : Fin (M + 1), w k * max (x - pts k) 0 -
            ∑ k : Fin (M + 1), w k * max (R - pts k) 0 =
            (∑ k : Fin (M + 1), w k) * (x - R) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkR : 0 ≤ R - pts k := by
            rw [← hpR_eq]; dsimp [pts]
            have : (k : ℝ) ≤ M := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
            nlinarith
          rw [max_eq_left hkR, max_eq_left (by linarith : 0 ≤ x - pts k)]; ring
        have hsum_all : ∑ k : Fin (M + 1), w k = b.mass := by
          have hf_univ : Finset.univ.filter (fun k : Fin (M + 1) => k.val ≤ M) = Finset.univ := by
            ext k; simp [Nat.lt_succ_iff.mp k.isLt]
          rw [← hf_univ, hsum_w M le_rfl]; simp [sl]
        rw [hsum_all] at hdiff; linarith
      rw [hLx]
      have p1 := slaw_parity b (t - x)
      have p2 := slaw_parity b (t - R)
      have hdiff_eq : φ x - (φ R + b.mass * (x - R)) = b.put (t - x) - b.put (t - R) := by
        dsimp [φ]; linarith
      rw [hdiff_eq]
      have h1 := slaw_put_nonneg b (t - x)
      have h2 := slaw_put_monotone b (show t - x ≤ t - R by linarith)
      rw [abs_of_nonpos (by linarith)]; linarith
    · push_neg at hx1 hx2
      let j := Nat.floor ((x + R) / (2 * R / M))
      have hj_lt : j < M := Nat.floor_lt (div_nonneg (by linarith) hstep.le) |>.mpr (by
        have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        rw [div_lt_iff₀ hstep]; have : (M : ℝ) * (2 * R / M) = 2 * R := by field_simp
        linarith)
      let jf : Fin M := ⟨j, hj_lt⟩
      have hdiv_nn : 0 ≤ (x + R) / (2 * R / M) := div_nonneg (by linarith) hstep.le
      have hdist_nn : 0 ≤ x - pts jf.castSucc := by
        dsimp [pts, jf, j]
        have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le hdiv_nn) hstep.le
        rw [div_mul_cancel₀ _ hstep.ne'] at hfl; linarith
      have hdist_le : x - pts jf.castSucc ≤ 2 * R / M := by
        dsimp [pts, jf, j]
        have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((x + R) / (2 * R / M))) hstep
        rw [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at hfl; linarith
      have hxr : x ≤ pts jf.succ := by dsimp [pts, jf] at hdist_le ⊢; push_cast; linarith
      have h1 := hφ_lip x (pts jf.castSucc)
      have h2 : |L x - L (pts jf.castSucc)| ≤ b.mass * (x - pts jf.castSucc) := by
        rw [hL_seg jf (sub_nonneg.mp hdist_nn) hxr, abs_mul, abs_of_nonneg hdist_nn]
        exact mul_le_mul_of_nonneg_right (hsl_bd jf.val) hdist_nn
      rw [hL_val jf.castSucc] at h2
      rw [abs_of_nonneg hdist_nn] at h1
      have h2mh : 2 * b.mass * (2 * R / M) ≤ δ := by
        have hm_nn : 0 ≤ b.mass := measureReal_nonneg
        calc 2 * b.mass * (2 * R / M) ≤ 2 * (b.mass + 1) * h := by nlinarith
          _ = δ := by unfold h; field_simp
      calc |φ x - L x|
          = |(φ x - φ (pts jf.castSucc)) + (φ (pts jf.castSucc) - L x)| := by ring_nf
        _ ≤ |φ x - φ (pts jf.castSucc)| + |φ (pts jf.castSucc) - L x| := abs_add_le _ _
        _ = |φ x - φ (pts jf.castSucc)| + |L x - φ (pts jf.castSucc)| := by rw [abs_sub_comm (φ (pts jf.castSucc))]
        _ ≤ b.mass * (x - pts jf.castSucc) + b.mass * (x - pts jf.castSucc) := add_le_add h1 h2
        _ ≤ δ := by nlinarith
        _ ≤ δ + b.call (t + R) + b.put (t - R) := by linarith

end SLawBasic

end Conjectures.Bsd.TiltFresh.HeatH
