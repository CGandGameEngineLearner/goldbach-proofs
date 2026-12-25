import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M01Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M02Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M03Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M06CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M14PktStandard
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M02S1Pads
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M02Index
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M03AdelicAux
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of ShaAV/Seed/{SpanConfig,SpanPlain,SpanEntropy,SpanField,SpanPair,SpanTube,SpanTrace,
SpanMove,SpanSparse,SpanIndex,SpanFinish,Span} to supply Span.API for BlockS3VolMajSpan.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.SpanMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Real Module Filter

/-! ## Ordinary small sections (SpanPlain) -/

section Plain

variable [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]

private theorem small_var :
    ∃ (a : ℕ) (C : ℝ), 0 < a ∧ 0 < C ∧
      ∀ (K : Amb), X.Defined K → ∀ i,
        SmallSec X 1 1 X.toPV.act K C ((a : ℂ) • X.toPV.var i) := by
  obtain ⟨a, ha, hb⟩ := SecRam.slack_clear X.slack
  obtain ⟨B, hBpos, hBle⟩ := SecRam.slack_exists_bound X.slack
  refine ⟨a, a * B, ha, mul_pos (by exact_mod_cast ha) hBpos, fun K hK i => ⟨?_, ?_, ?_⟩⟩
  · rw [Adelic.AV.sec_one]
    exact Submodule.smul_mem _ _
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X.toPV i)
  · intro g hg x
    change _ * X.coord _ _ = g (_ * _)
    rw [(hK hg).toStable.coord_act, map_mul, map_natCast]
  · intro w x
    rw [fee, Adelic.AV.meter_one, pow_one, Pi.smul_apply, smul_eq_mul, map_mul]
    have hwc : X.weight w x * w.v (X.coord x i) ≤ X.slack.toFun w := by
      have h1 : w.v (X.coord x i) ≤ X.toPV.size w x :=
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.le_size X.toPV w _ i
      exact (mul_le_mul_of_nonneg_left h1 (Met.weight_pos X w _).le).trans (Met.weight_upper X w _)
    refine le_trans ?_ (b := w.v (a : ℂ) * X.slack.toFun w) ?_
    · rw [mul_assoc, mul_comm _ (X.weight w x)]
      exact mul_le_mul_of_nonneg_left hwc (w.v.nonneg _)
    · cases w with
      | inf g =>
        change ‖g (a : ℂ)‖ * X.slack.toFun (.inf g) ≤ exp (a * B)
        rw [map_natCast, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (hBle _) (by positivity)).trans
          (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
      | fin e => exact (hb e).trans_eq exp_zero.symm

private theorem span_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Amb), X.Defined K →
      Submodule.span ℂ {f | SmallSec X 1 1 X.toPV.act K C f} = sec X 1 1 := by
  obtain ⟨a, C, ha, hC, hs⟩ := small_var X
  refine ⟨C, hC, fun K hK => le_antisymm (Submodule.span_le.mpr fun _ hf => hf.mem) ?_⟩
  rw [Adelic.AV.sec_one, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_one]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [← inv_smul_smul₀ (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0) (X.toPV.var i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hs K hK i))

theorem plainAPI_proof : Span.PlainAPI := by
  constructor
  intro X _ _
  obtain ⟨C, hC, h⟩ := span_one X
  refine ⟨C, hC, fun K hK d => le_antisymm (Submodule.span_le.mpr fun _ hf => hf.mem) ?_⟩
  simpa only [one_mul, mul_comm C (d : ℝ)] using SecRam.span_small_pow X (h K hK).ge d

end Plain

/-! ## Entropy estimate (SpanEntropy) -/

lemma entropy {X : Type*} {ι : Type*} [Fintype ι] {p : Nat.Primes} {level : ℕ}
    {D : Submodule ℂ (X → ℂ)} [FiniteDimensional ℂ D] (hD : 0 < finrank ℂ D)
    {K : Amb} [NumberField K] {act : AutC → X → X} {B B' : ℝ}
    {wf : ∀ {q : Nat.Primes}, Pad q → X → ℝ} {wi : AutC → X → ℝ}
    (hwf : ∀ {q : Nat.Primes} (e : Pad q) x, 0 ≤ wf e x)
    (hwi : ∀ e x, 0 ≤ wi e x)
    {S : Set (X → ℂ)} (hs : Submodule.span ℂ S = D)
    (hsc : ∀ f ∈ S, Covariant act K f)
    (hsf : ∀ f ∈ S, ∀ {q : Nat.Primes} (e : Pad q) x,
      letI : Fact q.val.Prime := ⟨q.property⟩; ‖e (f x)‖ * wf e x ≤ 1)
    (hsi : ∀ f ∈ S, ∀ e : AutC, ∀ x, ‖e (f x)‖ * wi e x ≤ exp B)
    (φ : Pad p → ι → D →ₗ[ℂ] ℂ)
    (hφc : ∀ (e : Pad p) i (f : D), Covariant act K f.val → φ e i f ∈ K ⊔ padQ e)
    (hφf : ∀ (e : Pad p) i (f : D),
      (letI : Fact p.val.Prime := ⟨p.property⟩; ∀ x, ‖e (f.val x)‖ * wf e x ≤ 1) →
      letI : Fact p.val.Prime := ⟨p.property⟩; ‖e (φ e i f)‖ ≤ 1)
    (hb : B + ((level : ℝ) * Fintype.card ι / finrank ℂ D + 1) * log p.val +
      log (finrank ℂ D) + 2 * adelicCost K ≤ B') :
    ∃ f : D, f.val ≠ 0 ∧ Covariant act K f.val ∧
      (∀ {q : Nat.Primes} (e : Pad q) x,
        letI : Fact q.val.Prime := ⟨q.property⟩; ‖e (f.val x)‖ * wf e x ≤ 1) ∧
      (∀ e : AutC, ∀ x, ‖e (f.val x)‖ * wi e x ≤ exp B') ∧
      (∀ (e : Pad p) i, Adelic.IsRep K e →
        letI : Fact p.val.Prime := ⟨p.property⟩; ‖e (φ e i f)‖ ≤ (p.val : ℝ)⁻¹ ^ level) := by
  let n := finrank ℂ D
  let ratio := (level : ℝ) * Fintype.card ι / n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hD
  let m := ⌊ratio⌋₊ + 1
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have hm : level * Fintype.card ι < m * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have : ratio < m := by simpa [m] using Nat.lt_floor_add_one ratio
    exact_mod_cast (div_lt_iff₀ hn).mp this
  obtain ⟨basis, hbas⟩ := Adelic.subspace_basis_subset D hs
  let vec (a : Fin n → K) := basis.equivFun.symm (fun j => (a j : ℂ))
  have cov (a) : Covariant act K (vec a).val :=
    (Adelic.covariant_iff basis (fun j => hsc _ (hbas j)) _).mpr (fun j => (a j).property)
  have integral (a : Fin n → K) {q : Nat.Primes} (e : Pad q)
      (ha : letI : Fact q.val.Prime := ⟨q.property⟩; ∀ j, ‖e (a j)‖ ≤ 1) (x) :
      letI : Fact q.val.Prime := ⟨q.property⟩; ‖e ((vec a).val x)‖ * wf e x ≤ 1 := by
    letI : Fact q.val.Prime := ⟨q.property⟩
    rw [show (1 : ℝ) = 1 * 1 from (one_mul _).symm]
    exact Adelic.basis_bound_fin e basis _ x (hwf ..) zero_le_one zero_le_one
      (fun j => hsf _ (hbas j) e x) ha
  obtain ⟨a, ha, ha_cost, ha_loc⟩ := AdelicAux.local_samples K level m
    (fun a i e => φ e i (vec a))
    (fun a b i e => by
      have : vec (a - b) = vec a - vec b := map_sub basis.equivFun.symm _ _
      rw [this, map_sub])
    (fun a i e _ => hφc e i _ (cov a))
    (fun a i e _ h => hφf e i _ (integral a e h)) hm
  refine ⟨vec a, ?_, cov a, ?_, ?_, fun e i => ha_loc i e⟩
  · intro hz
    have : (fun j => (a j : ℂ)) = 0 :=
      basis.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hz)
    exact ha (funext fun j => Subtype.ext (congrFun this j))
  · intro q e x
    apply integral
    intro j
    letI : Fact q.val.Prime := ⟨q.property⟩
    have := ha_cost j (.fin ⟨_, Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.padRes K e⟩)
    rw [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.Divisor.arch_fin,
      exp_zero] at this
    exact this
  · intro e x
    let H := (m : ℝ) * log p.val + (adelicCost K + 1) + log (finrank ℚ K) + log 2
    refine (Adelic.basis_bound_arch e basis _ x (hwi ..) (exp_pos H).le
      (fun j => hsi _ (hbas j) e x)
      (fun j => ha_cost j (.arch (e.toRingHom.comp K.val.toRingHom)))).trans ?_
    rw [Fintype.card_fin, ← exp_add, ← exp_log hn, ← exp_add]
    apply exp_le_exp.mpr
    have hk : log (finrank ℚ K) + 1 + log 2 ≤ adelicCost K := by
      have hk0 : 0 ≤ log (finrank ℚ K) :=
        log_nonneg (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)))
      have hrd : 0 ≤ rdLog K :=
        Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.rdLog_nonneg K
      unfold adelicCost
      nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), hrd]
    have hm' : (m : ℝ) * log p.val ≤ (ratio + 1) * log p.val := by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
      exact mul_le_mul_of_nonneg_right
        (by simpa [m] using Nat.floor_le hr) (log_nonneg hp)
    unfold H
    unfold ratio n at hm'
    linarith

lemma entropy_cost (g : ℕ) {e E a B : ℝ}
    (he : 0 ≤ e) (hE : 0 < E) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d L m rank P cost : ℝ}, 1 ≤ d → d ≤ L → L ≤ a * d →
      d ^ g ≤ E * rank → rank ≤ E * d ^ g →
      P * (m / L) ^ (g + 1) ≤ 2 → P ≤ L → cost ≤ L →
      B * d + (m * e * (2 * (m * e) ^ g) / rank + 1) * P + log rank + 2 * cost ≤ C * L := by
  let T := 4 * e ^ (g + 1) * a ^ g * E
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨B + T + E + g + 3, by positivity, ?_⟩
  intro d L m rank P cost hd hdL hLd low high volume hP hcost
  have hdp : 0 < d := by positivity
  have hL1 : 1 ≤ L := hd.trans hdL
  have hL : 0 < L := by positivity
  have hr : 0 < rank := pos_of_mul_pos_right ((pow_pos hdp g).trans_le low) hE.le
  have logbound : log rank ≤ E * L + g * L := calc
    _ ≤ log (E * d ^ g) := log_le_log hr high
    _ = log E + g * log d := by rw [log_mul hE.ne' (pow_ne_zero _ hdp.ne'), log_pow]
    _ ≤ _ := add_le_add ((log_le_self hE.le).trans (le_mul_of_one_le_right hE.le hL1))
      (mul_le_mul_of_nonneg_left ((log_le_self hdp.le).trans hdL) (by positivity))
  have count : m * e * (2 * (m * e) ^ g) / rank * P ≤ T * L := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hL _)] at volume
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    calc
      _ = (2 * e ^ (g + 1)) * (P * m ^ (g + 1)) := by ring
      _ ≤ (2 * e ^ (g + 1)) * (2 * L ^ (g + 1)) := by gcongr
      _ = (4 * e ^ (g + 1)) * L ^ g * L := by ring
      _ ≤ (4 * e ^ (g + 1)) * (a * d) ^ g * L := by gcongr
      _ ≤ (4 * e ^ (g + 1)) * (a ^ g * (E * rank)) * L := by rw [mul_pow a]; gcongr
      _ = _ := by unfold T; ring
  linarith only [logbound, count, mul_le_mul_of_nonneg_left hdL hB, hP, hcost]

/-! ## Pairing sections across a translation (SpanPair) -/

def pairMove {X : SAV.AV} (d : ℕ) (v : X.pts) (z : ℂ) (f b : X.pts → ℂ) (x : X.pts) : ℂ :=
  letI := X.add
  z * (X.para x v ^ d * (f (x + v) * b (x - v)))

lemma pair_ne {X : SAV.AV} [X.Standard] {d : ℕ} {v : X.pts} {z : ℂ} {f b : X.pts → ℂ}
    (hz : z ≠ 0) (x : X.pts) :
    letI := X.add
    pairMove d v z f b x ≠ 0 ↔ f (x + v) ≠ 0 ∧ b (x - v) ≠ 0 := by
  letI := X.add
  rw [pairMove, mul_ne_zero_iff, and_iff_right hz, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX.para_ne_zero X _ _)),
    mul_ne_zero_iff]

lemma pair_cov {X : SAV.AV} [X.Standard] {d : ℕ} {v : X.pts} {z : ℂ} {f b : X.pts → ℂ}
    {E : Amb} (hE : X.Defined E) (hv : X.toPV.Rat E v) (hz : z ∈ E)
    (hf : Covariant X.toPV.act E f) (hb : Covariant X.toPV.act E b) :
    Covariant X.toPV.act E (pairMove d v z f b) := by
  letI := X.add
  intro g hg x
  rw [pairMove, pairMove, map_mul, hg _ hz, map_mul, map_pow, map_mul,
    ← Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX.para_act X (hE hg), ← hf _ hg, ← hb _ hg,
    Met.St.act_add (hE hg), Met.St.act_sub (hE hg), Met.Rat.act hv hg]

lemma pair_mem {X : SAV.AV} [X.Standard] {d : ℕ} {v : X.pts} {z : ℂ} {f b : X.pts → ℂ}
    (hf : f ∈ sec X 1 d) (hb : b ∈ sec X 1 d) :
    pairMove d v z f b ∈ sec X 1 (2 * d) := by
  letI := X.add
  rw [Adelic.AV.sec_one] at *
  have h : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Presents
      X.toPV (X.toPV.prod X.toPV) (fun x => (x + v, x - v)) 2 (fun x => X.para x v) := by
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective k
    have hpm : (fun p : X.pts × X.pts =>
        X.para p.1 p.2 * X.coord (p.1 + p.2) i * X.coord (p.1 - p.2) j) ∈
        (X.toPV.prod X.toPV).forms 2 := by
      have hv := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktStd.laws_valid X
      refine ⟨X.laws.addPoly i j, hv.addPoly_homogeneous i j, funext fun z => ?_⟩
      change MvPolynomial.aeval ((X.toPV.prod X.toPV).coord z) (X.laws.addPoly i j) =
        X.laws.para z.1 z.2 * X.coord (z.1 + z.2) i * X.coord (z.1 - z.2) j
      rw [MvPolynomial.aeval_eq_eval]
      exact hv.addPoly_eval z.1 z.2 i j
    have := IndexMod.restrict_left_mem X.toPV X.toPV hpm v
    convert this using 1
    funext x
    change X.para x v * (X.coord (x + v) i * X.coord (x - v) j) =
      X.para x v * X.coord (x + v) i * X.coord (x - v) j
    ring
  exact (X.toPV.forms _).smul_mem z (h.pull (IndexMod.prod_mem X.toPV X.toPV hf hb))

lemma fee_pair_le [SAV.MetricKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {d : ℕ} {v : X.pts} {z : ℂ} {f b : X.pts → ℂ}
    {w : World} {x : X.pts} {A B R : ℝ} (hR : 0 ≤ R)
    (hz : w.v z ≤ R * X.weight w v ^ (2 * d))
    (hf : letI := X.add; fee X 1 d w f (x + v) ≤ A)
    (hb : letI := X.add; fee X 1 d w b (x - v) ≤ B) :
    fee X 1 (2 * d) w (pairMove d v z f b) x ≤ R * (A * B) := by
  letI := X.add
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hf hb (Adelic.AV.fee_nonneg X ..) ((Adelic.AV.fee_nonneg X ..).trans hf)) hR)
  rw [fee, pairMove, map_mul, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hz
    (mul_nonneg (w.v.nonneg _) (Adelic.AV.meter_pos X ..).le))
  rw [map_mul, map_pow, map_mul, Adelic.AV.meter_one, fee, Adelic.AV.meter_one, fee,
    Adelic.AV.meter_one]
  apply le_of_eq
  conv_rhs =>
    enter [2]
    rw [mul_mul_mul_comm, ← mul_pow, ← Met.weight_para X]
  ring

/-! ## Configuration, Tubes, Field, Trace, Move, Sparse, Index, Finish -/

lemma eventually_primes {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ n : ℕ, ∀ p : Nat.Primes, n ≤ p.val → P p := by
  have h : {p | ¬ P p}.Finite := h
  obtain ⟨n, hn⟩ := (h.image (fun p => p.val)).bddAbove
  exact ⟨n + 1, fun p hp => not_not.mp (fun bad =>
    Nat.not_succ_le_self n (hp.trans (hn ⟨p, bad, rfl⟩)))⟩

structure Config {X : SAV.AV} {F : Amb} (hF : X.Defined F) where
  K : Amb
  [numberFieldK : NumberField K]
  le : F ≤ K
  T : @SAV.Twist F X.pts X.add (X.auto hF)
  u : X.pts
  uDef : T.toAction.Defined K u
  uAlg : X.toPV.Rat alg u
  uHeight : X.height u ≤ 1
  killed : ∃ M, 0 < M ∧ @SAV.Twist.Killed F X.pts X.add (X.auto hF) T M
  τ : X.pts
  τRat : X.toPV.Rat K τ
  D : ℕ
  Dpos : 0 < D
  torsion : letI := X.add; D • τ = 0
  L : ℕ
  Lpos : 0 < L
  cost : adelicCost K ≤ L
  p : Nat.Primes
  good : ∀ e : Pad p, X.slack.toFun (.fin e) = 1
  m : ℕ
  mpos : 0 < m
  coupling : log p.val * ((m : ℝ) / L) ^ (SAV.AV.g X + 1) ≤ 2
  log_le : log p.val ≤ L

instance instConfigNfK {X : SAV.AV} {F : Amb} {hF : X.Defined F} (c : Config hF) :
    NumberField c.K := c.numberFieldK

namespace Config

variable {X : SAV.AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

def back (g : fixer F) (x : X.pts) : X.pts :=
  letI := X.add
  c.T.act g⁻¹ (c.u + x) - c.u

def threshold (C : ℕ) : ℝ := ((c.L : ℝ) * c.D + 2) ^ C

def shift (g : fixer F) : X.pts :=
  letI := X.add
  c.u - c.T.act g c.u

lemma hK : X.Defined c.K := fun _ hg => hF (Tr.Fixes.mono hg c.le)

lemma one_lt : (1 : ℝ) < c.p.val := by exact_mod_cast c.p.property.one_lt
lemma pos : (0 : ℝ) < c.p.val := zero_lt_one.trans c.one_lt

def radius : ℝ := (c.p.val : ℝ)⁻¹
lemma radius_pos : 0 < c.radius := inv_pos.mpr c.pos

def j [NNData] : ℕ := c.m * avE X
def target [NNData] : ℝ := c.radius ^ c.j
lemma target_pos [NNData] : 0 < c.target := pow_pos c.radius_pos _
lemma target_le [NNData] : c.target ≤ 1 :=
  pow_le_one₀ c.radius_pos.le (inv_le_one_of_one_le₀ c.one_lt.le)

def InTube (e : Pad c.p) (x : X.pts) : Prop :=
  letI := X.add
  ∃ t, (t = 0 ∨ t = c.τ) ∧ X.toPV.chord (.fin e) x (c.T.ctr e - c.u + t) ≤ c.radius

def Tight [NNData] (E : Amb) (d : ℕ) (B : ℝ) (f : X.pts → ℂ) : Prop :=
  SmallSec X 1 d X.toPV.act E B f ∧
  ∀ e x, c.InTube e x → fee X 1 d (.fin e) f x ≤ c.target

lemma tight_iff [NNData] (E : Amb) (d : ℕ) (B : ℝ) (f : X.pts → ℂ) :
    c.Tight E d B f ↔
      SmallSec X 1 d X.toPV.act E B f ∧ Span.TubeBound c.T c.u c.τ c.p c.j d f := by
  apply and_congr_right
  intro _
  exact ⟨fun h e t ht x hx => h e x ⟨t, ht, hx⟩,
    fun h e x ⟨t, ht, hx⟩ => h e t ht x hx⟩

def tightSpan [NNData] (d : ℕ) (B : ℝ) : Submodule ℂ (X.pts → ℂ) :=
  Submodule.span ℂ {f | c.Tight c.K d B f}

lemma tightSpan_le [NNData] (d : ℕ) (B : ℝ) : c.tightSpan d B ≤ sec X 1 d :=
  Submodule.span_le.mpr fun _ hf => hf.1.mem

/-! ### Field cost and shift height (SpanField) -/

def field (g : fixer F) : Amb :=
  c.K ⊔ c.K.map g.val.toRingHom.toRatAlgHom

instance instNFfield (g : fixer F) : NumberField (c.field g) := by
  unfold field
  haveI : NumberField (c.K.map g.val.toRingHom.toRatAlgHom) :=
    NumberField.of_module_finite ℚ _
  exact Met.numberField_sup _ _

lemma le_field (g : fixer F) : c.K ≤ c.field g := le_sup_left

lemma defined (g : fixer F) : X.Defined (c.field g) :=
  fun _ hg => c.hK (Tr.Fixes.mono hg (c.le_field g))

lemma rat_shift (g : fixer F) : X.toPV.Rat (c.field g) (c.shift g) := by
  letI := X.add
  have hsub : (X.auto hF).Defined (c.field g) (c.shift g) :=
    Tr.Twist.Defined.sub_twist
      (Tr.Action.Defined.mono c.uDef le_sup_left)
      (Tr.Action.Defined.mono (Tr.Action.Defined.act c.uDef g) le_sup_right)
  exact (Tr.AV.auto_defined_of_le X hF (c.le.trans (c.le_field g))).mp hsub

lemma gal_cov (g : fixer F) {f : X.pts → ℂ} (hf : Covariant X.toPV.act c.K f) :
    Covariant X.toPV.act (c.field g)
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f) := by
  intro a ha
  let b := g.val⁻¹ * (a * g.val)
  have hb : Fixes b c.K := by
    intro x hx
    have ge : c.K.map g.val.toRingHom.toRatAlgHom ≤ c.field g := le_sup_right
    have : g.val x ∈ c.field g := ge ⟨x, hx, rfl⟩
    change g.val.symm (a (g.val x)) = x
    rw [ha _ this, RingEquiv.symm_apply_apply]
  have sa := (c.defined g ha).toStable
  have sb := (c.hK hb).toStable
  have sg := (hF g.property).toStable
  have hfb : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV b f = f :=
    (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_eq_iff sb).mpr (hf b hb)
  apply (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_eq_iff sa).mp
  rw [← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_mul sa sg,
    ← show g.val * b = a * g.val from mul_inv_cancel_left ..,
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_mul sg sb, hfb]

lemma field_cost [Pads] (g : fixer F) :
    adelicCost (c.field g) ≤ 4 * c.L ∧ log (finrank ℚ (c.field g)) ≤ 4 * c.L := by
  have disc : rdLog (c.field g) ≤ rdLog c.K + rdLog c.K := by
    unfold field
    exact (Pads.rdLog_sup ..).trans_eq (by rw [Pads.rdLog_map])
  have deg : log (finrank ℚ (c.field g)) ≤ 2 * log (finrank ℚ c.K) := by
    rw [two_mul,
      ← log_mul (Nat.cast_pos.mpr finrank_pos).ne' (Nat.cast_pos.mpr finrank_pos).ne',
      ← Nat.cast_mul]
    apply log_le_log (Nat.cast_pos.mpr finrank_pos)
    apply Nat.cast_le.mpr
    unfold field
    exact (c.K.finrank_sup_le _).trans_eq (congrArg (finrank ℚ c.K * ·)
      (c.K.equivMap _).toLinearEquiv.finrank_eq.symm)
  have nn : 0 ≤ log (finrank ℚ (c.field g)) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  have cost := c.cost
  have sq : (1 + log (finrank ℚ (c.field g))) ^ 2 ≤ (2 * (1 + log (finrank ℚ c.K))) ^ 2 := by
    gcongr
    linarith only [deg]
  have hrdK : 0 ≤ rdLog c.K :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.rdLog_nonneg c.K
  have hrdF : 0 ≤ rdLog (c.field g) :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.rdLog_nonneg (c.field g)
  have bound : adelicCost (c.field g) ≤ 4 * c.L := by
    unfold adelicCost at cost ⊢
    linarith only [disc, cost, sq, hrdK]
  refine ⟨bound, le_trans ?_ bound⟩
  unfold adelicCost
  nlinarith only [nn, hrdF]

lemma shift_height [NumberField F] [X.Standard] [X.Algebraic] [SAV.MetricKit] (g : fixer F) :
    X.height (c.shift g) ≤ 4 := by
  letI := X.add
  obtain ⟨M, hM, hk⟩ := c.killed
  have hu : X.toPV.Rat alg (X.toPV.act g.val c.u) :=
    (Tr.AV.auto_smooth_iff X hF).mp
      (Tr.Action.Smooth.act ((Tr.AV.auto_smooth_iff X hF).mpr c.uAlg) g)
  have eq : M • c.shift g = M • (c.u - X.toPV.act g.val c.u) := by
    rw [shift, Tr.Twist.act_apply, smul_sub, smul_add, hk g, zero_add, smul_sub, Tr.AV.auto_act X hF]
  rw [SecRam.height_eq_of_nsmul X hM
    (Met.Rat.mono (c.rat_shift g) (Tr.le_alg _))
    (Met.Defined.rat_sub (Met.defined_alg X) c.uAlg hu) eq]
  apply (Met.height_sub_le X c.uAlg hu).trans
  rw [Met.Stable.height_act (hF g.property) c.uAlg]
  linarith only [c.uHeight]

/-! ### Tube transport (SpanTube) -/

lemma shift_zero (g : fixer F) (hg : Fixes g.val c.K) :
    letI := X.add; c.shift g = 0 := by
  letI := X.add
  rw [shift, c.uDef g hg, sub_self]

lemma act_back (g : fixer F) (x : X.pts) :
    letI := X.add; X.toPV.act g.val (c.back g x) = x + c.shift g := by
  letI := X.add
  rw [back, ← Tr.AV.auto_act X hF, ← Tr.Twist.sub_act, Tr.Action.act_act_inv, shift]
  abel

lemma gal_back (f : X.pts → ℂ) (g : fixer F) (x : X.pts) :
    letI := X.add
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f (x + c.shift g) =
      g.val (f (c.back g x)) := by
  letI := X.add
  rw [← act_back]
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_act (hF g.property).toStable _ _

private lemma tube_back [X.Standard] [X.Algebraic] [SAV.MetricKit]
    (g : fixer F) (hτ : X.toPV.act g.val c.τ = c.τ)
    {e e' : Pad c.p} (h : ∀ z, (World.fin e').v (g.val z) = (World.fin e).v z)
    {x : X.pts} (hx : c.InTube e' x) :
    c.InTube e (c.back g x) := by
  letI := X.add
  obtain ⟨t, ht, hx⟩ := hx
  have stable := hF g.property
  have hact : X.toPV.act g.val t = t := ht.elim (by rintro rfl; exact Met.St.act_zero stable)
    (by rintro rfl; exact hτ)
  have center : X.toPV.act g.val (c.T.ctr e - c.u + t) =
      (c.T.ctr e' - c.u + t) + c.shift g := by
    rw [Met.St.act_add stable, hact, ← Tr.AV.auto_act X hF, ← Tr.Twist.sub_act,
      c.T.cov e e' g h, shift]
    abel
  refine ⟨t, ht, ?_⟩
  have trans (a b : X.pts) :
      X.toPV.chord (.fin e') (X.toPV.act g.val a) (X.toPV.act g.val b) =
        X.toPV.chord (.fin e) a b := by
    rw [Met.Stable.chord_act stable.toStable]
    have rat (a : X.pts) : X.toPV.Rat ⊤ a := fun _ => trivial
    exact Met.Rat.chord_eq (rat a) (rat b) (fun z _ => (Met.v_wact ..).trans (h z))
  rw [← trans, act_back, center, Met.chord_add_right X (c.good e')]
  exact hx

private lemma fee_gal_shift [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {d : ℕ} {f : X.pts → ℂ} (g : fixer F)
    {w v : World} (h : ∀ z, v.v (g.val z) = w.v z) (x : X.pts) :
    letI := X.add
    fee X 1 d v (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f)
      (x + c.shift g) = fee X 1 d w f (c.back g x) := by
  letI := X.add
  rw [fee, gal_back, h, fee, Adelic.AV.meter_one, Adelic.AV.meter_one,
    ← act_back, Met.Stable.weight_transport (hF g.property) h]

lemma tight_of_rep [NNData] [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {d : ℕ} {B : ℝ} {f : X.pts → ℂ}
    (hf : SmallSec X 1 d X.toPV.act c.K B f)
    (ht : ∀ e, Adelic.IsRep c.K e →
      ∀ x, c.InTube e x → fee X 1 d (.fin e) f x ≤ c.target) :
    c.Tight c.K d B f := by
  letI := X.add
  refine ⟨hf, fun e' x hx => ?_⟩
  obtain ⟨e, he, ee⟩ := Adelic.exists_rep c.K e'
  obtain ⟨a, ha, h⟩ :=
    Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.Pad.absTransport
      c.K e e' (fun z hz => (ee z hz).symm)
  let g : fixer F := ⟨a, Tr.Fixes.mono ha c.le⟩
  have gal : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f = f :=
    (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_eq_iff
      (hF g.property).toStable).mpr (hf.cov _ ha)
  have eq := c.fee_gal_shift (f := f) (d := d) g (w := .fin e) (v := .fin e') h x
  rw [gal, c.shift_zero g ha, add_zero] at eq
  rw [eq]
  exact ht e he _ (c.tube_back g (Met.Rat.act c.τRat ha) h hx)

lemma Tight.gal_bound [NNData] [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {c : Config hF} {E : Amb} {d : ℕ} {B : ℝ} {f : X.pts → ℂ}
    (hf : c.Tight E d B f) (g : fixer F) (hτ : X.toPV.act g.val c.τ = c.τ) :
    letI := X.add
    (∀ w x, fee X 1 d w
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f) x ≤ exp (winf B w)) ∧
    ∀ e x, c.InTube e x →
      fee X 1 d (.fin e)
        (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f)
        (x + c.shift g) ≤ c.target := by
  letI := X.add
  constructor
  · intro w x
    have h (z) : w.v (g.val z) = (wact w g.val).v z := (Met.v_wact ..).symm
    rw [← sub_add_cancel x (c.shift g), c.fee_gal_shift g h]
    exact (hf.1.bound _ _).trans_eq (by cases w <;> rfl)
  · intro e x hx
    have h (z) : (World.fin e).v (g.val z) = (World.fin (g.val.trans e)).v z := rfl
    rw [c.fee_gal_shift g h]
    exact hf.2 _ _ (c.tube_back g hτ h hx)

/-! ### Relative trace of a tight section (SpanTrace) -/

open Classical in
private def tubeWeight [NNData] (d : ℕ) (w : World) (x : X.pts) : ℝ :=
  if ∃ e, w = .fin e ∧ c.InTube e x
  then meter X 1 d w x / c.target
  else meter X 1 d w x

private lemma weight_iff [NNData] {d : ℕ} {B : ℝ} {f : X.pts → ℂ} :
    AdelicAux.SmallW (c.tubeWeight d) B f ↔
      (∀ w x, fee X 1 d w f x ≤ exp (winf B w)) ∧
      ∀ e x, c.InTube e x → fee X 1 d (.fin e) f x ≤ c.target := by
  have iff' (e : Pad c.p) (x) :
      ((World.fin e).v (f x) * (meter X 1 d (.fin e) x / c.target) ≤
        exp (winf B (.fin e))) ↔
      fee X 1 d (.fin e) f x ≤ c.target := by
    rw [← mul_div_assoc, div_le_iff₀ c.target_pos, show winf B (.fin e) = 0 from rfl,
      exp_zero, one_mul, fee]
  constructor
  · intro h
    have tube e x (hx : c.InTube e x) : fee X 1 d (.fin e) f x ≤ c.target := by
      have := h (.fin e) x
      rw [tubeWeight, if_pos ⟨_, rfl, hx⟩] at this
      exact (iff' e x).mp this
    refine ⟨?_, tube⟩
    intro w x
    by_cases hx : ∃ e, w = .fin e ∧ c.InTube e x
    · obtain ⟨e, rfl, hx⟩ := hx
      exact ((tube e x hx).trans c.target_le).trans_eq exp_zero.symm
    · have := h w x
      rw [tubeWeight, if_neg hx] at this
      exact this
  · rintro ⟨h, tube⟩ w x
    unfold tubeWeight
    split
    · rename_i hx
      obtain ⟨e, rfl, hx⟩ := hx
      exact (iff' e x).mpr (tube e x hx)
    · exact h w x

lemma Tight.descend [NNData] [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {c : Config hF} {E : Amb} [NumberField E] {d : ℕ} {B : ℝ} {f : X.pts → ℂ}
    (hf : c.Tight E d B f) (hle : c.K ≤ E) {H : ℝ}
    (hb : log (finrank ℚ E) + (adelicCost E + 1 + B) ≤ H) :
    f ∈ c.tightSpan d H := by
  letI := X.add
  have hconj (a : AutC) (ha : Fixes a c.K) :
      AdelicAux.conjFn X.toPV.act a f ∈ sec X 1 d ∧
        AdelicAux.SmallW (c.tubeWeight d) B (AdelicAux.conjFn X.toPV.act a f) := by
    have hgal_eq : AdelicAux.conjFn X.toPV.act a f =
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV a f := rfl
    rw [hgal_eq]
    constructor
    · rw [Adelic.AV.sec_one]
      exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_mem (c.hK ha).toStable
        (by rw [← Adelic.AV.sec_one]; exact hf.1.mem)
    · let g : fixer F := ⟨a, Tr.Fixes.mono ha c.le⟩
      obtain ⟨hw, htube⟩ := hf.gal_bound g (Met.Rat.act c.τRat ha)
      refine c.weight_iff.mpr ⟨hw, fun e x hx => ?_⟩
      have := htube e x hx
      rw [c.shift_zero g ha, add_zero] at this
      exact this
  refine (Submodule.span_mono ?_ (AdelicAux.mem_span_smallW_of_conj hle
    (fun _ _ hg hh =>
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.act_mul (c.hK hg).toStable
        (c.hK hh).toStable)
    hf.1.cov hconj hb) : f ∈ Submodule.span ℂ {b | c.Tight c.K d H b})
  rintro b ⟨hm, hcov, hw⟩
  obtain ⟨hw, ht⟩ := c.weight_iff.mp hw
  exact ⟨⟨hm, hcov, hw⟩, ht⟩

/-! ### Moving argument (SpanMove) -/

private lemma cheap [SAV.MetricKit] [Span.PlainAPI] (X : SAV.AV) [X.Standard] [X.Algebraic] :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ K, X.Defined K → ∀ (d : ℕ) (x : X.pts),
      ∃ b, SmallSec X 1 d X.toPV.act K (P * d) b ∧ b x ≠ 0 := by
  obtain ⟨P, hP, h⟩ := Span.PlainAPI.plain X
  refine ⟨P, hP.le, fun K hK d x => ?_⟩
  by_contra! bad
  have hz : sec X 1 d ≤ LinearMap.ker (LinearMap.proj x) := by
    rw [← h K hK]
    exact Submodule.span_le.mpr bad
  rw [Adelic.AV.sec_one] at hz
  have hm : X.toPV.var (X.toPV.lead x) ^ d ∈ X.toPV.forms d := by
    simpa using Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.pow_mem X.toPV
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X.toPV (X.toPV.lead x)) d
  have hcoord : X.coord x (X.toPV.lead x) ≠ 0 := by
    rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead]
    exact one_ne_zero
  exact pow_ne_zero d hcoord (hz hm)

private lemma paired [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    {c : Config hF} {d : ℕ} {A B R : ℝ} {f b : X.pts → ℂ} {z : ℂ}
    (g : fixer F) (hτ : X.toPV.act g.val c.τ = c.τ)
    (hf : c.Tight c.K d A f)
    (hb : SmallSec X 1 d X.toPV.act (c.field g) B b)
    (hz : z ∈ c.field g)
    (hz' : ∀ w : World, w.v z ≤ exp (winf R w) * X.weight w (c.shift g) ^ (2 * d)) :
    c.Tight (c.field g) (2 * d) (R + (A + B))
      (pairMove d (c.shift g) z
        (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X.toPV g.val f) b) := by
  letI := X.add
  obtain ⟨hbound, htube⟩ := hf.gal_bound g hτ
  refine ⟨⟨pair_mem ?_ hb.mem,
    pair_cov (c.defined g) (c.rat_shift g) hz (c.gal_cov g hf.1.cov) hb.cov, ?_⟩, ?_⟩
  · rw [Adelic.AV.sec_one]
    exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_mem (hF g.property).toStable
      (by rw [← Adelic.AV.sec_one]; exact hf.1.mem)
  · intro w x
    apply le_trans (fee_pair_le (exp_pos _).le (hz' w) (hbound w _) (hb.bound w _))
    rw [← exp_add, ← exp_add]
    cases w <;> simp [winf]
  · intro e x hx
    apply le_trans (fee_pair_le (exp_pos _).le (hz' _) (htube e x hx) (Adelic.AV.SmallSec.fin hb e _))
    rw [show winf R (.fin e) = 0 from rfl, exp_zero, one_mul, mul_one]

lemma move [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    [NumberField F] [Pads] [Span.PlainAPI] (hF : X.Defined F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Config hF) {d : ℕ} {A : ℝ} {f : X.pts → ℂ},
      d ≤ c.L → c.Tight c.K d A f →
      ∀ g : fixer F, X.toPV.act g.val c.τ = c.τ →
      ∀ x, f (c.back g x) ≠ 0 →
        ∃ a ∈ c.tightSpan (2 * d) (A + C * c.L),
          a x ≠ 0 ∧ ∀ y, f (c.back g y) = 0 → a y = 0 := by
  letI := X.add
  obtain ⟨P, hP, plain⟩ := cheap X
  have hsf := SecRam.scaleFee_nonneg X
  refine ⟨21 + SecRam.scaleFee X + P, by positivity, ?_⟩
  intro c d A f hd hf g hτ x hx
  obtain ⟨b, hb, hbx⟩ := plain _ (c.defined g) d (x - c.shift g)
  obtain ⟨z, hz, hzne, hz'⟩ := SecRam.exists_scale X (c.defined g) (c.rat_shift g) (2 * d)
  refine ⟨_, (paired g hτ hf hb hz hz').descend (c.le_field g) ?_, ?_, ?_⟩
  · obtain ⟨had, hlog⟩ := c.field_cost g
    have hd' : (d : ℝ) ≤ c.L := by exact_mod_cast hd
    have hL : (1 : ℝ) ≤ c.L := by exact_mod_cast c.Lpos
    push_cast
    linarith only [had, hlog, hd', hL,
      mul_le_mul_of_nonneg_left hd' hP, le_mul_of_one_le_right hsf hL,
      mul_le_mul_of_nonneg_left (c.shift_height g) (Nat.cast_nonneg (α := ℝ) d)]
  · rw [pair_ne hzne, gal_back]
    exact ⟨(map_ne_zero _).mpr hx, hbx⟩
  · intro y hy
    rw [pairMove, gal_back, hy, map_zero, zero_mul, mul_zero, mul_zero]

/-! ### Producing one tight section (SpanSparse) -/

private lemma center_rat (e : Pad c.p) (t : X.pts) (ht : letI := X.add; t = 0 ∨ t = c.τ) :
    letI := X.add; X.toPV.Rat (c.K ⊔ padQ e) (c.T.ctr e - c.u + t) := by
  letI := X.add
  have le := c.le.trans (show c.K ≤ c.K ⊔ padQ e from le_sup_left)
  have hdef : X.Defined (c.K ⊔ padQ e) := fun _ hg => hF (Tr.Fixes.mono hg le)
  apply Met.Defined.rat_add hdef
  · exact (Tr.AV.auto_defined_of_le X hF le).mp
      (Tr.Twist.Defined.sub_twist
        (Tr.Action.Defined.mono (c.T.defined_ctr e) le_sup_right)
        (Tr.Action.Defined.mono c.uDef le_sup_left))
  · rcases ht with rfl | rfl
    · exact Met.Defined.rat_zero hdef
    · exact Met.Rat.mono c.τRat le_sup_left

lemma sparse [NNData] [X.Standard] [X.Algebraic] [Span.PlainAPI] [Mark.Lifting] [SAV.MetricKit]
    (hF : X.Defined F) {E : ℝ} (hE : 0 < E)
    (growth : ∀ d : ℕ, 0 < d →
      (d : ℝ) ^ SAV.AV.g X ≤ E * finrank ℂ (X.toPV.forms d) ∧
      (finrank ℂ (X.toPV.forms d) : ℝ) ≤ E * (d : ℝ) ^ SAV.AV.g X)
    (a : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n : ℕ, ∀ (c : Config hF) {d : ℕ}, n ≤ c.p.val →
      0 < d → d ≤ c.L → c.L ≤ a * d →
      ∃ f, f ≠ 0 ∧ c.Tight c.K d (B * c.L) f := by
  letI := X.add
  obtain ⟨P, hP, plain⟩ := Span.PlainAPI.plain X
  obtain ⟨B, hB, cost⟩ := entropy_cost (SAV.AV.g X) (Nat.cast_nonneg (avE X)) hE
    (Nat.cast_nonneg a) hP.le
  obtain ⟨n, hn⟩ := eventually_primes (Mark.Lifting.observations X)
  refine ⟨B, hB, n, ?_⟩
  intro c d hp hd hdL hLd
  let t : Bool → X.pts := fun b => if b then c.τ else 0
  choose ψ ψrat ψbound using fun (e : Pad c.p) (b : Bool) =>
    hn _ hp e _ (fun _ hg => c.hK (Tr.Fixes.mono hg le_sup_left)) c.j d _
      (c.center_rat e (t b) (by cases b <;> simp [t]))
  let ι := Bool × Fin (c.j ^ SAV.AV.g X)
  let φ (e : Pad c.p) (i : ι) := ψ e i.1 i.2
  obtain ⟨lo, hi⟩ := growth d hd
  have dpos : 0 < (d : ℝ) := by positivity
  have rank : 0 < finrank ℂ (X.toPV.forms d) :=
    Nat.cast_pos.mp (pos_of_mul_pos_right ((pow_pos dpos (SAV.AV.g X)).trans_le lo) hE.le)
  have budget :
      P * d + ((c.j : ℝ) * Fintype.card ι / finrank ℂ (X.toPV.forms d) + 1) * log c.p.val +
        log (finrank ℂ (X.toPV.forms d)) + 2 * adelicCost c.K ≤ B * c.L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    unfold j
    push_cast
    exact cost (by exact_mod_cast hd) (by exact_mod_cast hdL) (by exact_mod_cast hLd)
      lo hi c.coupling c.log_le c.cost
  have span := (plain _ c.hK d).trans (Adelic.AV.sec_one X d)
  obtain ⟨f, ne, cov, hfin, harch, localBound⟩ := entropy rank
    (wf := fun e => meter X 1 d (.fin e))
    (wi := fun e => meter X 1 d (.inf e))
    (fun _ _ => (Adelic.AV.meter_pos X ..).le) (fun _ _ => (Adelic.AV.meter_pos X ..).le)
    span (fun _ hf => hf.cov) (fun _ hf {q} e x => Adelic.AV.SmallSec.fin hf e x)
    (fun _ hf => Adelic.AV.SmallSec.arch hf) φ
    (fun e i f hf => ψrat e i.1 f (fun _ hg => hf _ (Tr.Fixes.mono hg le_sup_left)) i.2)
    (fun e i f hf => (ψbound e i.1 f hf).1 i.2)
    budget
  refine ⟨_, ne, c.tight_of_rep ⟨by rw [Adelic.AV.sec_one]; exact f.property, cov, ?_⟩ ?_⟩
  · rintro (e | e) x
    · exact harch e x
    · exact (hfin e x).trans_eq exp_zero.symm
  · rintro e he x ⟨s, hs, hx⟩
    obtain ⟨b, rfl⟩ : ∃ b, s = t b := by
      rcases hs with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact (ψbound e b f (hfin e)).2 (fun i => localBound e (b, i) he) x hx

/-! ### Killing base locus via IndexTheory (SpanIndex) -/

private lemma back_comp (g h : fixer F) (x : X.pts) :
    letI := X.add
    c.back h (c.T.act g (c.u + x) - c.u) = c.back (g⁻¹ * h) x := by
  letI := X.add
  rw [back, back, add_sub_cancel, mul_inv_rev, inv_inv, c.T.act_mul]

private lemma field_τ [NumberField F] [SAV.TorusKit] :
    ∃ E : Amb, NumberField E ∧
      finrank ℚ E ≤ c.D ^ (2 * SAV.AV.g X) * finrank ℚ F ∧
      (X.auto hF).Defined E c.τ := by
  letI := X.add
  have sm := Tr.Action.Defined.smooth ((Tr.AV.auto_defined_of_le X hF c.le).mpr c.τRat)
  refine ⟨_, Tr.Action.Smooth.numberField_field sm F, ?_,
    Tr.Action.Smooth.defined_field sm F⟩
  rw [Tr.Action.Smooth.finrank_field sm le_rfl, ← SecRam.torsion_card X c.D c.Dpos]
  apply Nat.mul_le_mul_right
  haveI : NeZero c.D := ⟨c.Dpos.ne'⟩
  change _ ≤ Nat.card ↥(SecRam.torsionSub X c.D : Set X.pts)
  rw [Nat.card_coe_set_eq]
  haveI : Finite ↥(SecRam.torsionSub X c.D : Set X.pts) := SecRam.torsion_finite X c.D
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨g, _, rfl⟩
  change c.D • (X.auto hF).act g c.τ = 0
  rw [← Tr.GAction.act_nsmul, c.torsion, Tr.GAction.act_zero]

lemma base_free [IndexTheory] [NumberField F] [SAV.TorusKit] [X.Simple] (hF : X.Defined F) :
    ∃ C₀ : ℕ, ∀ (c : Config hF) {C : ℕ}, C₀ ≤ C →
      @SAV.Twist.Hard F X.pts X.add (X.auto hF) c.T (c.threshold C) →
      ∀ {d : ℕ} {f : X.pts → ℂ} {W : Submodule ℂ (X.pts → ℂ)},
      d ≤ c.L → f ≠ 0 → W ≤ X.toPV.forms d →
      (∀ g : fixer F, X.toPV.act g.val c.τ = c.τ →
        ∀ x, f (c.back g x) ≠ 0 →
          ∃ b ∈ W, b x ≠ 0 ∧ ∀ y, f (c.back g y) = 0 → b y = 0) →
      ∀ x, ∃ b ∈ W, b x ≠ 0 := by
  letI := X.add
  obtain ⟨I, ind⟩ := IndexTheory.index X
  let R := finrank ℚ F
  refine ⟨2 * SAV.AV.g X + R + I, ?_⟩
  intro c C hC hard d f W hd hf hW move
  obtain ⟨E, _, hE, hτ⟩ := c.field_τ
  have high : @SAV.Twist.Hard F X.pts X.add (X.auto hF) c.T
      ((finrank ℚ E : ℝ) * ((d : ℝ) + 2) ^ I) := by
    intro x s hs
    apply le_trans _ (hard x s hs)
    unfold threshold
    norm_cast
    let b := c.L * c.D + 2
    apply le_trans _ (Nat.pow_le_pow_right (by omega) hC)
    rw [pow_add, pow_add]
    have hD : c.D ≤ b :=
      (Nat.le_mul_of_pos_left _ c.Lpos).trans (Nat.le_add_right _ _)
    have hR : R ≤ b ^ R :=
      (Nat.lt_two_pow_self (n := R)).le.trans (Nat.pow_le_pow_left (by unfold b; omega) _)
    have hd' : d + 2 ≤ b :=
      Nat.add_le_add_right (hd.trans (Nat.le_mul_of_pos_right _ c.Dpos)) _
    exact Nat.mul_le_mul (hE.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hD _) hR))
      (Nat.pow_le_pow_left hd' _)
  let S := {x | ∀ g : fixer F, Fixes g.val E → f (c.back g x) = 0}
  have sep : ∀ x ∉ S, ∃ b ∈ W, b x ≠ 0 ∧ ∀ y ∈ S, b y = 0 := by
    intro x hx
    change ¬ ∀ _, _ at hx
    push Not at hx
    obtain ⟨g, hg, hx⟩ := hx
    obtain ⟨b, hb, ne, h⟩ := move g (hτ g hg) x hx
    exact ⟨b, hb, ne, fun y hy => h y (hy g hg)⟩
  intro x
  by_cases hx : x ∈ S
  · refine False.elim (ind hF c.T d S c.u ⟨x, hx⟩ ?_ ?_ ?_ high)
    · intro hall
      apply hf
      funext y
      have hy : y ∈ S := hall.symm ▸ Set.mem_univ _
      simpa [back, c.T.act_one] using hy 1 (fun _ _ => rfl)
    · intro y hy
      obtain ⟨b, hb, ne, h⟩ := sep y hy
      exact ⟨b, hW hb, h, ne⟩
    · intro g hg y hy t ht
      rw [back_comp]
      exact hy _ (Tr.Fixes.mul (Tr.Fixes.inv hg) ht)
  · obtain ⟨b, hb, ne, _⟩ := sep x hx
    exact ⟨b, hb, ne⟩

/-! ### Finishing the spanning lemma (SpanFinish & Span) -/

private lemma mul_tight [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    (c : Config hF) {j k : ℕ} {A B H : ℝ}
    (hs : Submodule.span ℂ {f | SmallSec X 1 j X.toPV.act c.K A f} = sec X 1 j)
    (hle : A + B ≤ H) :
    sec X 1 j * c.tightSpan k B ≤ c.tightSpan (j + k) H := by
  rw [← hs, tightSpan, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨f, hf, g, hg, rfl⟩
  change SmallSec X _ _ _ _ _ f at hf
  refine ⟨Adelic.AV.SmallSec.mono (SecRam.smallSec_mul hf hg.1) hle, fun e x hx => ?_⟩
  rw [SecRam.fee_mul]
  exact (mul_le_mul (Adelic.AV.SmallSec.fin hf ..) (hg.2 e x hx)
    (Adelic.AV.fee_nonneg X ..) zero_le_one).trans_eq (one_mul _)

private lemma boost [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic] [Span.PlainAPI]
    (hF : X.Defined F) :
    ∃ r : ℕ, 0 < r ∧ ∃ P : ℝ, ∀ (c : Config hF) {d : ℕ} {B H : ℝ},
      0 < d → r * d ≤ c.L → B + P * c.L ≤ H →
      (∀ x : X.pts, ∃ f ∈ c.tightSpan d B, f x ≠ 0) →
      c.tightSpan c.L H = sec X 1 c.L := by
  obtain ⟨r, hr, gen⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.exists_baseFree X.toPV
  obtain ⟨P, hP, plain⟩ := Span.PlainAPI.plain X
  refine ⟨r, hr, P, ?_⟩
  intro c d B H hd hL hB hz
  apply le_antisymm (c.tightSpan_le ..)
  rw [Adelic.AV.sec_one]
  choose f hf hfne using hz
  have hmem x : f x ∈ X.toPV.forms d := by
    rw [← Adelic.AV.sec_one]; exact c.tightSpan_le _ _ (hf x)
  apply (gen hd hL hmem (fun x => ⟨x, hfne x⟩)).trans
  refine Submodule.span_le.mpr ?_
  have cost : P * ((c.L - d : ℕ) : ℝ) + B ≤ H := by
    apply le_trans _ hB
    rw [add_comm]
    gcongr
    exact Nat.sub_le ..
  have hm := mul_tight c (k := d) (plain _ c.hK _) cost
  rw [Adelic.AV.sec_one, Nat.sub_add_cancel ((Nat.le_mul_of_pos_left _ hr).trans hL)] at hm
  rintro _ ⟨x, q, hq, rfl⟩
  exact hm (Submodule.mul_mem_mul hq (hf x))

private lemma degree {L r : ℕ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    ∃ d : ℕ, 0 < d ∧ r * (2 * d) ≤ L ∧ L ≤ (4 * r) * d := by
  let d := L / (2 * r)
  have hr2 : 0 < 2 * r := by positivity
  have hd : 0 < d := Nat.div_pos hL hr2
  refine ⟨d, hd, ?_, ?_⟩
  · rw [← mul_assoc, mul_comm r 2]
    exact Nat.mul_div_le ..
  · calc
      L ≤ (2 * r) * (d + 1) := (Nat.lt_mul_div_succ L hr2).le
      _ ≤ (2 * r) * (2 * d) := Nat.mul_le_mul_left _ (by omega)
      _ = (4 * r) * d := by ring

lemma finish [NNData] [SAV.MetricKit] [X.Standard] [X.Algebraic]
    [Span.PlainAPI] [Mark.Lifting] [SAV.TorusKit] [Pads] [IndexTheory]
    [X.Simple] [NumberField F] (hF : X.Defined F)
    {E : ℝ} (hE : 0 < E)
    (growth : ∀ d : ℕ, 0 < d →
      (d : ℝ) ^ SAV.AV.g X ≤ E * finrank ℂ (X.toPV.forms d) ∧
      (finrank ℂ (X.toPV.forms d) : ℝ) ≤ E * (d : ℝ) ^ SAV.AV.g X) :
    ∃ C₀ : ℕ, ∀ (c : Config hF) {C : ℕ}, C₀ ≤ C → C ≤ c.p.val → C ≤ c.L →
      @SAV.Twist.Hard F X.pts X.add (X.auto hF) c.T (c.threshold C) →
      c.tightSpan c.L ((C : ℝ) * c.L) = sec X 1 c.L := by
  obtain ⟨r, hr, P, boost⟩ := boost hF
  obtain ⟨B, _, n, start⟩ := sparse hF hE growth (4 * r)
  obtain ⟨I, free⟩ := base_free hF
  obtain ⟨R, _, mv⟩ := move hF
  refine ⟨⌈B + R + P⌉₊ + I + n + 2 * r, ?_⟩
  intro c C hC hp hL hard
  obtain ⟨d, hd, hrd, hLd⟩ := degree hr (L := c.L) (by omega)
  have hd2 : 2 * d ≤ c.L := (Nat.le_mul_of_pos_left _ hr).trans hrd
  have hdL : d ≤ c.L := by omega
  obtain ⟨f, ne, hf⟩ := start c (by omega) hd hdL hLd
  refine boost c (B := B * c.L + R * c.L) (by omega) hrd ?_ ?_
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_le.mp (by omega)) (by positivity)
  · exact free c (by omega) hard hd2 ne
      (by rw [← Adelic.AV.sec_one]; exact c.tightSpan_le ..) (mv c hdL hf)

end Config

theorem spanAPI_proof [NNData] [SAV.MetricKit] [Pads] [SAV.TorusKit] [NNTheory]
    [Mark.Lifting] [IndexTheory] : Span.API := by
  haveI : Span.PlainAPI := plainAPI_proof
  refine { toPlainAPI := plainAPI_proof, for_switch := ?_ }
  intro X _ _ _ hg F _ hF
  obtain ⟨E, hE, growth⟩ := SecRam.finrank_forms_bounds X
  obtain ⟨C₀, h⟩ := Config.finish hF (zero_lt_one.trans_le hE) growth
  obtain ⟨n, hn⟩ := eventually_primes X.slack.cofinite'
  let C := C₀ + n + 1
  have hC : 1 ≤ C := Nat.succ_pos _
  have hC₀ : C₀ ≤ C := by unfold C; omega
  have hCn : n ≤ C := by unfold C; omega
  refine ⟨C, hC, ?_⟩
  intro K _ u τ p m L D M T le hu alg low rat pos tor cost hp hm hL vol log hM kill hard
  let c : Config hF :=
    { K, le, T, u
      uDef := hu
      uAlg := alg
      uHeight := low
      killed := ⟨M, hM, kill⟩
      τ
      τRat := rat
      D
      Dpos := pos
      torsion := tor
      L
      Lpos := hC.trans hL
      cost, p
      good := hn p (hCn.trans hp)
      m
      mpos := hm
      coupling := vol
      log_le := log }
  have result := h c hC₀ hp hL hard
  simp only [Config.tightSpan, Config.tight_iff] at result
  exact result

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.SpanMod
