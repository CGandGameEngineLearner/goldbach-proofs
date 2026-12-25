import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M01Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M02Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M06CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M14PktStandard
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M04PoincareDescent
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M03AdelicAux

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of Metric/{Clear,Scale}, Seed/{SecDim,SecPower,SecHeight,SecCI},
Torus/Division wrappers, Bridge/Cycl, and Seed/Ram/{Enlarge,Orbit}.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.SecRam

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Real Module Filter IntermediateField

/-! ## Slack clearing and scaling (Metric.Clear & Metric.Scale) -/

private lemma slack_finite_exceptional (s : Slack) :
    {p : Nat.Primes | ¬ ∀ e : Pad p, s.toFun (.fin e) = 1}.Finite :=
  s.cofinite'

def slackExceptional (s : Slack) : Finset Nat.Primes :=
  (slack_finite_exceptional s).toFinset

lemma slack_eq_one_of_notMem (s : Slack) {p : Nat.Primes} (hp : p ∉ slackExceptional s)
    (e : Pad p) : s.toFun (.fin e) = 1 :=
  (not_not.mp (mt (slack_finite_exceptional s).mem_toFinset.mpr hp)) e

lemma slack_exists_bound (s : Slack) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : World, s.toFun w ≤ B := by
  let S := slackExceptional s
  let f (p : Nat.Primes) : ℝ := s.toFun (.fin (Classical.ofNonempty : Pad p))
  let B := max (s.toFun (.inf (RingEquiv.refl ℂ))) (max 1 (∑ p ∈ S, f p))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_of_le_right (le_max_left _ _)), fun w => ?_⟩
  cases w with
  | inf e =>
    have h1 : World.inf e = wact (.inf (RingEquiv.refl ℂ)) e :=
      congrArg World.inf (RingEquiv.ext fun _ => rfl)
    rw [h1, s.wact']
    exact le_max_left _ _
  | @fin p e =>
    by_cases hp : p ∈ S
    · let e0 : Pad p := Classical.ofNonempty
      have h1 : World.fin e = wact (.fin e0) (e.trans e0.symm) :=
        congrArg World.fin (RingEquiv.ext fun x => by simp)
      rw [h1, s.wact']
      exact le_max_of_le_right (le_max_of_le_right
        (Finset.single_le_sum (fun q _ => (zero_lt_one.trans_le (s.one_le' _)).le) hp))
    · rw [slack_eq_one_of_notMem s hp e]
      exact le_max_of_le_right (le_max_left _ _)

private lemma v_nat_le_one {p : Nat.Primes} (e : Pad p) (n : ℕ) :
    (World.fin e).v (n : ℂ) ≤ 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  induction n with
  | zero => simp [World.v]
  | succ k ih =>
    change ‖e ((k + 1 : ℕ) : ℂ)‖ ≤ 1
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

lemma slack_clear (s : Slack) :
    ∃ a : ℕ, 0 < a ∧ ∀ {p : Nat.Primes} (e : Pad p),
      (World.fin e).v (a : ℂ) * s.toFun (.fin e) ≤ 1 := by
  obtain ⟨B, -, hB⟩ := slack_exists_bound s
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  let a := ∏ p ∈ slackExceptional s, p.val ^ n
  refine ⟨a, Finset.prod_pos fun p _ => pow_pos p.property.pos _, fun {p} e => ?_⟩
  by_cases hp : p ∈ slackExceptional s
  · obtain ⟨b, hb⟩ : p.val ^ n ∣ a := Finset.dvd_prod_of_mem _ hp
    rw [hb, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.v_p, inv_pow]
    have hp' : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hpn : B ≤ (p.val : ℝ) ^ n := hn.le.trans (pow_le_pow_left₀ (by norm_num) hp' n)
    have hbv : (World.fin e).v (b : ℂ) ≤ 1 :=
      v_nat_le_one e b
    have hsB : s.toFun (.fin e) ≤ B := hB (.fin e)
    have hpos : (0 : ℝ) < (p.val : ℝ) ^ n := pow_pos (by positivity) n
    have h1 : ((p.val : ℝ) ^ n)⁻¹ * (World.fin e).v (b : ℂ) ≤ ((p.val : ℝ) ^ n)⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) hbv
    calc
      ((p.val : ℝ) ^ n)⁻¹ * (World.fin e).v (b : ℂ) * s.toFun (.fin e)
          ≤ ((p.val : ℝ) ^ n)⁻¹ * s.toFun (.fin e) :=
        mul_le_mul_of_nonneg_right h1 (zero_lt_one.trans_le (s.one_le' _)).le
      _ ≤ ((p.val : ℝ) ^ n)⁻¹ * (p.val : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (hsB.trans hpn) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [slack_eq_one_of_notMem s hp e, mul_one]
    exact v_nat_le_one e a

def scaleFee (X : SAV.AV) : ℝ :=
  ∑ p ∈ slackExceptional X.slack, log p.val

lemma scaleFee_nonneg (X : SAV.AV) : 0 ≤ scaleFee X :=
  Finset.sum_nonneg fun p _ => log_nonneg (by exact_mod_cast p.prop.one_lt.le)

lemma weight_realize [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {K : Amb} {x : X.pts} (hx : X.toPV.Rat K x) {w : World} (hs : X.slack.toFun w = 1) :
    ∃ z ∈ K, w.v z = X.weight w x := by
  obtain ⟨i, hi⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.exists_peak X.toPV w x
  exact ⟨_, K.inv_mem (hx i), by rw [map_inv₀, hi, Met.weight_eq X hs]⟩

lemma exists_scale [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {K : Amb} [NumberField K] (hX : X.Defined K) {x : X.pts} (hx : X.toPV.Rat K x) (n : ℕ) :
    ∃ z ∈ K, z ≠ 0 ∧ ∀ w : World,
      w.v z ≤ exp (winf (adelicCost K + n * X.height x + scaleFee X) w) *
        X.weight w x ^ n := by
  let f (w : World) := -(n * log (X.weight w x))
  have hf : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite f :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.neg
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.const_mul
        (Met.wFinite_log_weight X (Met.Rat.mono hx (Tr.le_alg K))) _)
  have hsum :
      Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum f =
        n * X.height x := by
    rw [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_neg,
      Met.asum_const_mul', SAV.AV.height, mul_neg]
  have hc : ∀ w w' : World,
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place K w).abs =
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place K w').abs →
      f w = f w' := by
    intro w w' h
    have hab (z : ℂ) (hz : z ∈ K) : w.v z = w'.v z := by
      simpa only [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place_abs]
        using DFunLike.congr_fun h (⟨z, hz⟩ : K)
    dsimp only [f]
    rw [Met.Defined.weight_eq hX hx hab]
  have hr : ∀ p ∉ slackExceptional X.slack, ∀ e : Pad p, ∃ z : K, ‖e z‖ = exp (f (.fin e)) := by
    intro p hp e
    obtain ⟨z, hz, hv⟩ := weight_realize X hx (slack_eq_one_of_notMem X.slack hp e)
    refine ⟨⟨(z ^ n)⁻¹, K.inv_mem (K.pow_mem hz n)⟩, ?_⟩
    change (World.fin e).v ((z ^ n)⁻¹) = _
    rw [map_inv₀, map_pow, hv]
    dsimp only [f]
    rw [exp_neg, exp_nat_mul, exp_log (Met.weight_pos X ..)]
  obtain ⟨z, hz, h⟩ := AdelicAux.exists_scaling K f hf hc (slackExceptional X.slack) hr
  refine ⟨z, z.property, by simpa, fun w => ?_⟩
  apply (h w).trans_eq
  rw [hsum, scaleFee]
  dsimp only [f]
  rw [sub_neg_eq_add, exp_add, exp_nat_mul, exp_log (Met.weight_pos X ..)]
  rfl

/-! ## Section dimension bounds (Seed.SecDim) -/

private lemma forms_pos (X : SAV.AV) (d : ℕ) : 0 < finrank ℂ (X.toPV.forms d) := by
  letI := X.add
  apply finrank_pos_iff.mpr
  have h := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.pow_mem X.toPV
    (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X.toPV (X.toPV.lead 0)) d
  rw [one_mul] at h
  refine ⟨⟨⟨_, h⟩, 0, fun e => ?_⟩⟩
  have he := congrFun (congrArg Subtype.val e) 0
  change X.coord 0 (X.toPV.lead 0) ^ d = 0 at he
  rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead, one_pow] at he
  exact one_ne_zero he

lemma finrank_forms_bounds [NNData] [NNTheory] (X : SAV.AV) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 0 < d →
      (d : ℝ) ^ SAV.AV.g X ≤ C * finrank ℂ (X.toPV.forms d) ∧
      (finrank ℂ (X.toPV.forms d) : ℝ) ≤ C * (d : ℝ) ^ SAV.AV.g X := by
  have he : 0 < (avE X : ℝ) := Nat.cast_pos.mpr (NNData.data X).e_pos
  have ht := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.AV.tendsto_hilbert X
  obtain ⟨U, hU⟩ := ht.bddAbove_range
  obtain ⟨L, hL⟩ := (ht.inv₀ (by positivity)).bddAbove_range
  refine ⟨max 1 (max L U), le_max_left .., fun d hd => ⟨?_, ?_⟩⟩
  · rw [← div_le_iff₀ (Nat.cast_pos.mpr (forms_pos X d)), ← inv_div]
    exact le_max_of_le_right (le_max_of_le_left (hL (Set.mem_range_self d)))
  · rw [← div_le_iff₀ (by positivity)]
    exact le_max_of_le_right (le_max_of_le_right (hU (Set.mem_range_self d)))

lemma finrank_sec_bounds [NNData] [NNTheory] (X : SAV.AV) [X.Standard] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n l : ℕ, 0 < n → 0 < l →
      ((n ^ 2 * l : ℕ) : ℝ) ^ SAV.AV.g X ≤ C * finrank ℂ (sec X n l) ∧
      (finrank ℂ (sec X n l) : ℝ) ≤ C * ((n ^ 2 * l : ℕ) : ℝ) ^ SAV.AV.g X := by
  obtain ⟨C, c, h⟩ := finrank_forms_bounds X
  refine ⟨C, c, fun n l hn hl => ?_⟩
  rw [Adelic.AV.finrank_sec]
  exact h _ (by positivity)

/-! ## Section products, powers, heights, and CI (Seed.SecBasic, SecPower, SecHeight, SecCI) -/

lemma geo_eq_zero (X : SAV.AV) [X.Standard] (n l : ℕ) (f : X.pts → ℂ) (x : X.pts) :
    geo X n l f x = 0 ↔ f x = 0 :=
  mul_eq_zero_iff_left (pow_ne_zero _ (Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX.normer_ne_zero X _ _))

lemma geo_mul (X : SAV.AV) (n l k : ℕ) (f g : X.pts → ℂ) :
    geo X n (l + k) (f * g) = geo X n l f * geo X n k g := by
  funext x
  simp only [geo, pow_add, Pi.mul_apply]
  ring

lemma sec_mul (X : SAV.AV) {n l k : ℕ} {f g : X.pts → ℂ}
    (hf : f ∈ sec X n l) (hg : g ∈ sec X n k) :
    f * g ∈ sec X n (l + k) := by
  rw [Adelic.AV.mem_sec, geo_mul, mul_add]
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.mul_mem X.toPV hf hg

lemma fee_mul (X : SAV.AV) (n l k : ℕ) (w : World) (f g : X.pts → ℂ) (x : X.pts) :
    fee X n (l + k) w (f * g) x = fee X n l w f x * fee X n k w g x := by
  simp only [fee, meter, Pi.mul_apply, map_mul, pow_add]
  ring

lemma smallSec_mul [SAV.MetricKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {n l k : ℕ} {act : AutC → X.pts → X.pts} {K : Amb} {B C : ℝ} {f g : X.pts → ℂ}
    (h : SmallSec X n l act K B f) (j : SmallSec X n k act K C g) :
    SmallSec X n (l + k) act K (B + C) (f * g) := by
  refine ⟨sec_mul X h.mem j.mem, fun σ hσ x => ?_, fun w x => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, map_mul, h.cov _ hσ, j.cov _ hσ]
  · rw [fee_mul, Adelic.AV.winf_add, exp_add]
    exact mul_le_mul (h.bound _ _) (j.bound _ _) (Adelic.AV.fee_nonneg X ..) (exp_pos _).le

lemma sec_zero (X : SAV.AV) (n : ℕ) : sec X n 0 = 1 := by
  ext f
  rw [Adelic.AV.mem_sec, mul_zero, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_zero,
    show geo X n 0 f = f by funext _; simp [geo]]

lemma smallSec_one (X : SAV.AV) (n : ℕ) (act : AutC → X.pts → X.pts) (K : Amb) :
    SmallSec X n 0 act K 0 1 where
  mem := by rw [sec_zero]; exact Submodule.one_le.mp le_rfl
  cov := fun σ _ _ => by simp
  bound w x := by
    have : winf 0 w = 0 := by cases w <;> rfl
    simp [fee, meter, this]

lemma span_small_zero (X : SAV.AV) (n : ℕ) (act : AutC → X.pts → X.pts) (K : Amb) :
    sec X n 0 ≤ Submodule.span ℂ {f | SmallSec X n 0 act K 0 f} := by
  rw [sec_zero, Submodule.one_le]
  exact Submodule.subset_span (smallSec_one X n act K)

lemma sec_coord (X : SAV.AV) [X.Standard] (n l : ℕ) (i : X.ι) :
    letI := X.add
    (fun x => X.coord (n • x) i ^ l) ∈ sec X n l := by
  letI := X.add
  rw [Adelic.AV.mem_sec]
  unfold geo
  simp_rw [← mul_pow]
  have hnm : (fun x => X.normer (n : ℤ) x * X.coord (n • x) i) ∈ X.toPV.forms (n ^ 2) := by
    have hv := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktStd.laws_valid X
    refine ⟨X.mulPoly (n : ℤ) i, ?_, funext fun x => ?_⟩
    · exact (show (X.laws.mulPoly (n : ℤ) i).IsHomogeneous (n ^ 2) by
        simpa only [Int.natAbs_natCast] using hv.mulPoly_homogeneous (n : ℤ) i)
    · change MvPolynomial.aeval (X.coord x) (X.laws.mulPoly (n : ℤ) i) =
        X.laws.normer (n : ℤ) x * X.coord (n • x) i
      rw [MvPolynomial.aeval_eq_eval]
      simpa only [natCast_zsmul] using hv.mulPoly_eval (n : ℤ) x i
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.pow_mem X.toPV hnm l

lemma exists_geo (X : SAV.AV) [X.Standard] {n l : ℕ} {f : X.pts → ℂ}
    (h : f ∈ X.toPV.forms (n ^ 2 * l)) :
    ∃ g ∈ sec X n l, geo X n l g = f := by
  obtain ⟨g, rfl⟩ := (Adelic.AV.geoEquiv X n l).surjective f
  exact ⟨g, h, rfl⟩

lemma sec_mul_eq (X : SAV.AV) [X.Standard] (n l k : ℕ) :
    sec X n l * sec X n k = sec X n (l + k) := by
  refine le_antisymm (Submodule.mul_le.mpr fun _ hf _ hg => sec_mul X hf hg) ?_
  have h : X.toPV.forms (n ^ 2 * (l + k)) ≤
      (sec X n l * sec X n k).map (geoLM X n (l + k)) := by
    rw [mul_add, ← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_mul, Submodule.mul_le]
    intro f hf g hg
    obtain ⟨f, hf, rfl⟩ := exists_geo X hf
    obtain ⟨g, hg, rfl⟩ := exists_geo X hg
    exact ⟨f * g, Submodule.mul_mem_mul hf hg, geo_mul X ..⟩
  intro f hf
  obtain ⟨g, hg, e⟩ := h ((Adelic.AV.mem_sec X).mp hf)
  exact (Adelic.AV.geoEquiv X _ _).injective e ▸ hg

lemma sec_add_le_span (X : SAV.AV) [X.Standard] {n l k : ℕ} {s t u : Set (X.pts → ℂ)}
    (hs : sec X n l ≤ Submodule.span ℂ s) (ht : sec X n k ≤ Submodule.span ℂ t)
    (hmul : ∀ f ∈ s, ∀ g ∈ t, f * g ∈ u) :
    sec X n (l + k) ≤ Submodule.span ℂ u := by
  rw [← sec_mul_eq]
  calc
    _ ≤ Submodule.span ℂ s * Submodule.span ℂ t :=
      Submodule.mul_le.mpr fun _ hf _ hg => Submodule.mul_mem_mul (hs hf) (ht hg)
    _ ≤ _ := by
      rw [Submodule.span_mul_span]
      exact Submodule.span_mono (Set.mul_subset_iff.mpr hmul)

lemma span_small_mul [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {n l k : ℕ} {act : AutC → X.pts → X.pts} {K : Amb} {H J : ℝ}
    (hs : sec X n l ≤ Submodule.span ℂ {f | SmallSec X n l act K H f})
    (ht : sec X n k ≤ Submodule.span ℂ {f | SmallSec X n k act K J f}) :
    sec X n (l + k) ≤ Submodule.span ℂ {f | SmallSec X n (l + k) act K (H + J) f} :=
  sec_add_le_span X hs ht fun _ hf _ hg => smallSec_mul hf hg

lemma span_small_pow [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {n l : ℕ} {act : AutC → X.pts → X.pts} {K : Amb} {H : ℝ}
    (hs : sec X n l ≤ Submodule.span ℂ {f | SmallSec X n l act K H f}) (k : ℕ) :
    sec X n (l * k) ≤ Submodule.span ℂ {f | SmallSec X n (l * k) act K (k * H) f} := by
  induction k with
  | zero =>
    rw [mul_zero, Nat.cast_zero, zero_mul]
    exact span_small_zero X ..
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
    exact span_small_mul X ih hs

lemma wFinite_log_meter [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (n l : ℕ) {x : X.pts} (hx : X.toPV.Rat alg x) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite
      (fun w => log (meter X n l w x)) := by
  letI := X.add
  simp only [meter, log_pow]
  exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.const_mul (Met.wFinite_log_weight X (Met.Defined.rat_nsmul (Met.defined_alg X) n hx)) _

lemma asum_log_meter [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    (n l : ℕ) {x : X.pts} (hx : X.toPV.Rat alg x) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum
      (fun w => log (meter X n l w x)) = -(((n ^ 2 * l : ℕ) : ℝ) * X.height x) := by
  letI := X.add
  simp only [meter, log_pow, Met.asum_const_mul']
  rw [← neg_neg (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum _),
    ← SAV.AV.height, Met.height_nsmul X n hx, Nat.cast_mul, Nat.cast_pow]
  ring

lemma fee_le_exp_iff [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {n l : ℕ} {w : World} {f : X.pts → ℂ} {x : X.pts} {a : ℝ} :
    fee X n l w f x ≤ exp a ↔ w.v (f x) ≤ exp (a - log (meter X n l w x)) := by
  rw [exp_sub, exp_log (Adelic.AV.meter_pos X ..), le_div_iff₀ (Adelic.AV.meter_pos X ..), fee]

lemma exp_le_fee_iff [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {n l : ℕ} {w : World} {f : X.pts → ℂ} {x : X.pts} {a : ℝ} :
    exp a ≤ fee X n l w f x ↔ exp (a - log (meter X n l w x)) ≤ w.v (f x) := by
  rw [exp_sub, exp_log (Adelic.AV.meter_pos X ..), div_le_iff₀ (Adelic.AV.meter_pos X ..), fee]

lemma zeros_geo (X : SAV.AV) [X.Standard] {ι : Type*} (n l : ℕ) (f : ι → X.pts → ℂ) :
    zeros (fun i => geo X n l (f i)) = zeros f :=
  Set.ext fun _ => forall_congr' fun _ => geo_eq_zero X ..

private lemma ci_interp {X : SAV.AV} {r n l k : ℕ} {ι : Type} {f : ι → X.pts → ℂ}
    (h : CI.Bound X.toPV r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ sec X n l)
    (tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i)))
    (hk : r * l ≤ k) :
    CI.Interp X.toPV (n ^ 2 * l) (fun i => geo X n l (f i)) (n ^ 2 * k) :=
  h (by positivity) hf tr (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hk)

lemma span_eval_sec {X : SAV.AV} [X.Standard] {r n l k : ℕ} {ι : Type} {f : ι → X.pts → ℂ}
    (h : CI.Bound X.toPV r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ sec X n l)
    (tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i)))
    (hk : r * l ≤ k) {B : Set (X.pts → ℂ)} (hB : sec X n k ≤ Submodule.span ℂ B) :
    Submodule.span ℂ ((fun p (x : zeros f) => p x) '' B) = ⊤ := by
  have surj := (ci_interp h hn hl hf tr hk).surj
  rw [zeros_geo] at surj
  let ev : (X.pts → ℂ) →ₗ[ℂ] (zeros f → ℂ) := ⟨⟨fun p x => p x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change Submodule.span ℂ (ev '' B) = ⊤
  rw [← Submodule.map_span]
  refine top_unique fun a _ => ?_
  obtain ⟨p, hp, he⟩ := surj (fun x => X.normer n x ^ k * a x)
  obtain ⟨p, hp, rfl⟩ := exists_geo X hp
  exact ⟨p, hB hp, funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX.normer_ne_zero X _ _))
      (he x)⟩

lemma span_kernel_sec {X : SAV.AV} [X.Standard] {r n l k : ℕ} {ι : Type} {f : ι → X.pts → ℂ}
    (h : CI.Bound X.toPV r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ sec X n l)
    (tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i)))
    (hk : r * l ≤ l + k) {B T : Set (X.pts → ℂ)} (hB : sec X n k ≤ Submodule.span ℂ B)
    (hT : ∀ i, ∀ q ∈ B, f i * q ∈ T)
    {p : X.pts → ℂ} (hp : p ∈ sec X n (l + k)) (hz : ∀ x ∈ zeros f, p x = 0) :
    p ∈ Submodule.span ℂ T := by
  have z : ∀ x ∈ zeros (fun i => geo X n l (f i)), geo X n (l + k) p x = 0 := by
    rw [zeros_geo]
    exact fun x hx => (geo_eq_zero X ..).mpr (hz x hx)
  have hg := (ci_interp h hn hl hf tr hk).kernel ((Adelic.AV.mem_sec X).mp hp) z
  rw [mul_add, Nat.add_sub_cancel_left] at hg
  suffices geo X n (l + k) p ∈ (Submodule.span ℂ T).map (geoLM X n (l + k)) by
    obtain ⟨p', hp', he⟩ := this
    have : p' = p := (Adelic.AV.geoEquiv X n (l + k)).injective he
    exact this ▸ hp'
  refine (Submodule.span_le.mpr ?_) hg
  rintro _ ⟨i, q, hq, rfl⟩
  obtain ⟨q, hq, rfl⟩ := exists_geo X hq
  rw [mul_comm, ← geo_mul]
  have hmul : Submodule.span ℂ B ≤ (Submodule.span ℂ T).comap (LinearMap.mulLeft ℂ (f i)) :=
    Submodule.span_le.mpr fun a ha => Submodule.subset_span (hT i a ha)
  exact ⟨_, hmul (hB hq), rfl⟩

lemma finite_sec {X : SAV.AV} [X.Standard] {r n l : ℕ} {ι : Type} {f : ι → X.pts → ℂ}
    (h : CI.Bound X.toPV r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ sec X n l)
    (tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i))) :
    (zeros f).Finite := by
  rw [← zeros_geo X n l]
  exact (ci_interp h hn hl hf tr le_rfl).finite

/-! ## Torus and height wrappers (Torus.Division) -/

lemma alg_of_finOrder [SAV.TorusKit] (X : SAV.AV) [X.Algebraic] {x : X.pts}
    (hx : letI := X.add; IsOfFinAddOrder x) : X.toPV.Rat alg x := by
  letI := Tr.torusL
  haveI : (Tr.avToL X).Algebraic :=
    ⟨by obtain ⟨F, hnf, d⟩ := SAV.AV.Algebraic.exists_defined (X := X)
        exact ⟨F, hnf, Tr.def_toL d⟩⟩
  exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.alg_of_finOrder (Tr.avToL X) hx

lemma height_tors [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {x : X.pts} (hx : X.toPV.Rat alg x) (ht : letI := X.add; IsOfFinAddOrder x) :
    X.height x = 0 := by
  letI := X.add
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have h1 := Met.height_nsmul X n hx
  rw [hnx, Met.height_zero] at h1
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')
  exact (mul_eq_zero.mp h1.symm).resolve_left hn0

lemma height_eq_of_nsmul [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {n : ℕ} (hn : 0 < n) {x y : X.pts} (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y)
    (h : letI := X.add; n • x = n • y) : X.height x = X.height y := by
  letI := X.add
  have h1 := Met.height_nsmul X n hx
  have h2 := Met.height_nsmul X n hy
  rw [h] at h1
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')
  exact mul_left_cancel₀ hn0 (h1.symm.trans h2)

lemma dense_torsion' [SAV.TorusKit] (X : SAV.AV) {d : ℕ} {f : X.pts → ℂ}
    (hf : f ∈ X.toPV.forms d) (h : letI := X.add; ∀ x : X.pts, IsOfFinAddOrder x → f x = 0) :
    f = 0 := by
  letI := Tr.torusL
  exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.dense_torsion' (Tr.avToL X) hf h

def torsionSub (X : SAV.AV) (n : ℕ) : letI := X.add; AddSubgroup X.pts :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.torsion (Tr.avToL X) n

lemma torsion_card [SAV.TorusKit] (X : SAV.AV) (n : ℕ) (hn : 0 < n) :
    Nat.card (torsionSub X n) = n ^ (2 * SAV.AV.g X) := by
  letI := Tr.torusL
  exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.torsion_card (Tr.avToL X) n hn

lemma torsion_finite [SAV.TorusKit] (X : SAV.AV) (n : ℕ) [NeZero n] :
    Finite (torsionSub X n) := by
  letI := Tr.torusL
  exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.torsion_finite (Tr.avToL X) n

/-! ## Residue enlargement and Galois orbit discriminant (Bridge.Cycl & Seed.Ram) -/

private lemma residue_primitive {q : Nat.Primes}
    (ζ : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpInt q)
    {n : ℕ} (hn : ¬ q.val ∣ n) (hζ : IsPrimitiveRoot (ζ : Cp q) n) :
    IsPrimitiveRoot
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed q ζ) n := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  letI := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpResChar q
  have h : IsPrimitiveRoot ζ n :=
    .of_map_of_injective
      (f := (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpInt q).subtype)
      hζ Subtype.val_injective
  refine ⟨by rw [← map_pow, h.pow_eq_one, map_one], fun m e => ?_⟩
  apply h.dvd_of_pow_eq_one m
  by_contra hne
  have hs := geom_sum_mul (ζ ^ m) n
  rw [pow_right_comm, h.pow_eq_one, one_pow, sub_self] at hs
  have hs0 := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
  apply hn
  have hs' := congrArg
    (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed q) hs0
  rw [← CharP.cast_eq_zero_iff
    (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRes q) q.val]
  simpa [e] using hs'

private lemma residue_pow_sep {q : Nat.Primes}
    (ζ : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpInt q)
    {m n : ℕ}
    (hm : m < orderOf
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed q ζ))
    (hn : n < orderOf
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed q ζ))
    (hne : m ≠ n) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖(ζ : Cp q) ^ m - (ζ : Cp q) ^ n‖ = 1 := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  apply le_antisymm
  · exact (ζ ^ m - ζ ^ n).property
  · contrapose! hne
    apply pow_injOn_Iio_orderOf
      (x := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed q ζ)
      hm hn
    beta_reduce
    rw [← map_pow, ← map_pow,
      Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpRed_eq]
    exact hne

private lemma prim_norm {K : Type*} [NormedField K] {ζ : K} {n : ℕ} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow]

lemma residueWide_mono {K L : Amb} {q : Nat.Primes} {M N : ℕ} (h : ResidueWide K q N)
    (hKL : K ≤ L) (hMN : M ≤ N) : ResidueWide L q M := by
  intro e
  obtain ⟨t, ht, ht'⟩ := h e
  exact ⟨t ∘ Fin.castLE hMN, fun i => ⟨hKL (ht _).1, (ht _).2⟩,
    fun i j hij => ht' _ _ (fun he => hij (Fin.ext (congrArg (@Fin.val N) he)))⟩

private theorem enlarge_at [Pads] (F : Amb) [NumberField F] (l : Nat.Primes) {N : ℕ} (hN : 0 < N) :
    ∃ (L : Amb) (_ : NumberField L), F ≤ L ∧
      log (finrank ℚ L) ≤ log N + log l.val + log (finrank ℚ F) ∧
      rdLog L ≤ rdLog F + (log N + 2 * log l.val) ∧
      ∀ q : Nat.Primes, q ≠ l →
        (∀ e : Pad q, localDiff L e = localDiff F e) ∧ ResidueWide L q N := by
  let k := Nat.log l.val N
  have hk : l.val ^ k ≤ N := Nat.pow_log_le_self l.val hN.ne'
  have hk' : N < l.val ^ (k + 1) := Nat.lt_pow_succ_log_self l.property.one_lt N
  let m := l.val ^ (k + 1)
  have hmN : N < m := hk'
  have hm := (lt_trans hN hmN).ne'
  have hml : log (m : ℝ) ≤ log N + log l.val := by
    have hle : (m : ℝ) ≤ (N : ℝ) * l.val := by
      change ((l.val ^ (k + 1) : ℕ) : ℝ) ≤ _
      rw [pow_succ, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    rw [← log_mul (Nat.cast_pos.mpr hN).ne' (Nat.cast_pos.mpr l.property.pos).ne']
    exact log_le_log (by positivity) hle
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm
  let K : Amb := ℚ⟮ζ⟯
  let L : Amb := K ⊔ F
  have hmζ := Polynomial.monic_X_pow_sub_C (1 : ℚ) hm
  have haζ : Polynomial.aeval ζ ((Polynomial.X : Polynomial ℚ) ^ m - Polynomial.C 1) = 0 := by
    simp [hζ.pow_eq_one]
  have hi : IsIntegral ℚ ζ := ⟨_, hmζ, haζ⟩
  haveI : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  haveI : NumberField K := NumberField.of_module_finite ℚ _
  haveI : NumberField L := Met.numberField_sup K F
  have hd : finrank ℚ L ≤ m * finrank ℚ F := by
    refine (K.finrank_sup_le F).trans (Nat.mul_le_mul_right _ ?_)
    rw [show finrank ℚ K = _ from adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min _ _ hmζ haζ)).trans_eq
      (Polynomial.natDegree_X_pow_sub_C (1 : ℚ))
  have hFL : F ≤ L := le_sup_right
  have hq {q : Nat.Primes} (hq : q ≠ l) : ¬ q.val ∣ m := fun h => hq (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp (q.property.dvd_of_dvd_pow h)))
  have hdq {q : Nat.Primes} (hne : q ≠ l) (e : Pad q) : localDiff L e = localDiff F e := by
    refine le_antisymm (Pads.localDiff_le ?_) (Pads.localDiff_le fun _ _ hg => Tr.Fixes.mono hg hFL)
    intro g hg hgF
    refine Tr.Fixes.sup
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.fixes_adjoin.mpr ?_)
      hgF
    rintro x (rfl : x = ζ)
    apply hg
    exact (show _ ≤ ur e from le_sup_right)
      (subset_adjoin ℚ _ ⟨m, hq hne, hζ.pow_eq_one⟩)
  refine ⟨L, inferInstance, hFL, ?_, ?_, ?_⟩
  · have := log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hm)
      (Nat.cast_pos.mpr finrank_pos).ne'] at this
    exact this.trans (by gcongr)
  · rw [← Finset.sum_singleton (f := fun _ => log N + 2 * log l.val) l]
    refine Pads.rdLog_le {_} _ ?_ (fun q h e => (hdq (by simpa using h) e).le)
    intro q h e
    obtain rfl := Finset.mem_singleton.mp h
    exact (Pads.localDiff_extension e hFL hd).trans (by linarith only [hml])
  · intro q hne
    refine ⟨hdq hne, fun e => ?_⟩
    letI : Fact q.val.Prime := ⟨q.property⟩
    have he : IsPrimitiveRoot (e ζ) m := hζ.map_of_injective e.injective
    let z : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cpInt q :=
      ⟨e ζ, (prim_norm hm he).le⟩
    have ho := (residue_primitive z (hq hne) he).eq_orderOf
    refine ⟨fun i => ζ ^ i.val, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · exact (show K ≤ L from le_sup_left) (K.pow_mem (mem_adjoin_simple_self ℚ ζ) i.val)
    · rw [map_pow, norm_pow, prim_norm hm he, one_pow]
    · rw [map_sub, map_pow, map_pow]
      exact residue_pow_sep z ((i.isLt.trans hmN).trans_eq ho) ((j.isLt.trans hmN).trans_eq ho)
        (fun he => hij (Fin.ext he))

theorem enlargeResidue [Pads] (F : Amb) [NumberField F] (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ p : Nat.Primes,
      ∃ (L : Amb) (_ : NumberField L), F ≤ L ∧
        log (finrank ℚ L) ≤ C * (1 + log N) ∧
        adelicCost L ≤ C * (1 + log N) ^ 2 ∧
        ∀ q ∈ insert p S,
          (∀ e : Pad q, localDiff L e = localDiff F e) ∧ ResidueWide L q N := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset S
  obtain ⟨l', hl'⟩ := Infinite.exists_notMem_finset (insert l S)
  let b := max (log l.val) (log l'.val)
  have hb : 0 ≤ b := (log_nonneg (Nat.one_le_cast.mpr l.property.pos)).trans (le_max_left ..)
  have hd : 0 ≤ log (finrank ℚ F) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  let a := 1 + log (finrank ℚ F) + |rdLog F| + 2 * b
  have ha : 1 ≤ a := by unfold a; linarith [abs_nonneg (rdLog F)]
  refine ⟨100 * a ^ 2 + a, by linarith [sq_nonneg a], fun N hN p => ?_⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r ∉ insert p S, log r.val ≤ b := by
    by_cases h : l = p
    · subst p; exact ⟨l', hl', le_max_right ..⟩
    · exact ⟨l, by simpa [h], le_max_left ..⟩
  obtain ⟨L, _, hFL, hdeg, hrd, hq⟩ := enlarge_at F r hN
  have hy : 0 ≤ log N := log_nonneg (Nat.one_le_cast.mpr hN)
  have h1 : a + log N ≤ a * (1 + log N) := by nlinarith only [ha, hy]
  have hd' : 1 + log (finrank ℚ L) ≤ a * (1 + log N) := by
    refine le_trans ?_ h1
    dsimp only [a]; linarith only [hr', hb, hdeg, abs_nonneg (rdLog F)]
  have hr'' : rdLog L ≤ a * (1 + log N) ^ 2 := by
    calc
      _ ≤ a + log N := by
        dsimp only [a]; linarith only [hrd, hr', hd, le_abs_self (rdLog F)]
      _ ≤ a * (1 + log N) := h1
      _ ≤ _ := by gcongr; nlinarith only [hy]
  have hdL : 0 ≤ log (finrank ℚ L) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  refine ⟨L, inferInstance, hFL, ?_, ?_, fun q hq' => hq q (by rintro rfl; contradiction)⟩
  · refine (show log (finrank ℚ L) ≤ a * (1 + log N) by linarith only [hd']).trans ?_
    gcongr; linarith only [sq_nonneg a]
  · rw [adelicCost, add_mul, mul_assoc, ← mul_pow]
    gcongr

lemma orbit_span {F K : Amb} [NumberField F] [NumberField K] {α : Type*}
    (A : SAV.Action F α) {x : α} (hK : F ≤ K) (hx : A.Smooth x)
    (S : Set (α → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : ActionH.orbit A K x => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g : fixer F, Fixes g.val K → f (A.act g x) = g.val (f x))
    (U : Set K) (hU : Submodule.span ℚ U = ⊤) :
    Submodule.span ℚ
      {y : ActionH.field A K x | ∃ f ∈ S, ∃ u ∈ U, y.val = f x * u.val} = ⊤ := by
  let O := ActionH.orbit A K x
  letI : Fintype O := (Tr.Action.Smooth.finite_orbit hx K).fintype
  obtain ⟨b, hb⟩ := Adelic.exists_basis_subset' (finBasis ℂ (O → ℂ)) hS
  choose f hf he using hb
  obtain ⟨a, ha⟩ := Adelic.exists_basis_subset' (finBasis ℚ K) hU
  let L := ActionH.field A K x
  haveI : NumberField L := Tr.Action.Smooth.numberField_field hx K
  have mem (i) : f i x ∈ L := by
    refine Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.mem_iff_fixed.mpr
      fun g hg => ?_
    let g' : fixer F := ⟨g, Tr.Fixes.mono hg (Tr.Action.base_le_field A K x)⟩
    have h := (Tr.Action.Smooth.fixes_field_iff (K := K) hx g').mp hg
    change g'.val _ = _
    rw [← hcov _ (hf i) g' h.1, h.2]
  let I := Fin (finrank ℂ (O → ℂ))
  let J := Fin (finrank ℚ K)
  let v (p : I × J) : L := ⟨_, L.mul_mem (mem p.1) (Tr.Action.le_field A K x (a p.2).property)⟩
  have li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d (i : I) := ∑ j : J, c (i, j) • a j
    have eq : ∑ i, (d i).val * f i x = 0 := by
      have eh := congrArg L.val hc
      rw [map_sum, map_zero, Fintype.sum_prod_type] at eh
      rw [← eh]
      refine Finset.sum_congr rfl fun i _ => ?_
      change K.val (∑ _, _) * _ = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_rat_smul, map_rat_smul, smul_mul_assoc, mul_comm (K.val _)]
      rfl
    have vec : ∑ i, (d i).val • b i = 0 := by
      funext P
      obtain ⟨g, hg, hP⟩ := (Tr.Action.mem_orbit A).mp P.property
      have eg := congrArg g.val eq
      rw [map_sum, map_zero] at eg
      rw [Finset.sum_apply, Pi.zero_apply, ← eg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← he, map_mul, hg _ (d i).property,
        ← hcov _ (hf i) g hg, hP]
    rintro ⟨i, j⟩
    have hz : d i = 0 :=
      Subtype.ext (Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i => (d i).val) vec i)
    exact Fintype.linearIndependent_iff.mp a.linearIndependent (fun j => c (i, j)) hz j
  have hv : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card li, Fintype.card_prod]
    dsimp only [I, J, L]
    rw [Fintype.card_fin, Fintype.card_fin, Tr.Action.Smooth.finrank_field hx hK,
      finrank_fintype_fun_eq_card]
    change _ = O.ncard * _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine top_unique (hv.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨_, hf i, _, ha j, rfl⟩

lemma orbit_discr_eval {F K : Amb} [NumberField F] [NumberField K] {α : Type*}
    (A : SAV.Action F α) {x : α} (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (ActionH.field A K x)]
    (S : Set (α → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : ActionH.orbit A K x => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g : fixer F, Fixes g.val K → f (A.act g x) = g.val (f x))
    {B : World → ℝ}
    (hB : Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite B)
    (hb : ∀ f ∈ S, ∀ w : World, w.v (f x) ≤ exp (B w)) :
    rdLog (ActionH.field A K x) ≤
      2 * (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum B +
        (adelicCost K + 1) + log (finrank ℚ (ActionH.field A K x))) := by
  rw [← Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_winf
        (adelicCost K + 1),
    ← Met.asum_add']
  apply AdelicAux.discr_bound _ _ (hB.add (.winf _))
  apply top_unique
  rw [← orbit_span A hK hx S hS hcov _ (AdelicAux.small_span K)]
  apply Submodule.span_mono
  rintro y ⟨f, hf, u, hu, e⟩ w
  rw [e, map_mul, exp_add]
  refine mul_le_mul (hb f hf w) ?_ (w.v.nonneg _) (exp_pos _).le
  have h := hu
    (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.place K w)
  cases w <;> exact h

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.SecRam
