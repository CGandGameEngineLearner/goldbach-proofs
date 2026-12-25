import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvTorusV1
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M05PoincareDescent
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Budget
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr3
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of SAV.Auxiliary.Theory (Auxiliary/{Pads,PrepField,Main}, SecCRT, Twist.split)
for L-bsd-sha-av-approx-p257-s4-small-trap-aux.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.AuxMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
open Real Module Filter

/-! ## Local different helpers (Auxiliary.Pads) -/

private lemma localDiff_bound_aux [Pads] (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) :
    localDiff K e ≤ log p.val + log (finrank ℚ K) := by
  have : NumberField (⊥ : Amb) := Met.numberField_bot
  have hbot : localDiff (⊥ : Amb) e = 0 :=
    Pads.localDiff_eq.mpr fun g _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact map_ratCast g q
  have hdeg : finrank ℚ K ≤ finrank ℚ K * finrank ℚ (⊥ : Amb) :=
    Nat.le_mul_of_pos_right _ finrank_pos
  have h := Pads.localDiff_extension (K := (⊥ : Amb)) (L := K) e bot_le hdeg
  rw [hbot, zero_add] at h
  exact h

private lemma fixed_localDiff_bound [Pads] (K : Amb) [NumberField K] :
    ∃ C : ℝ, ∀ (p : Nat.Primes) (e : Pad p), localDiff K e ≤ C := by
  have hfin : Set.Finite {p : Nat.Primes | ¬ Unram K p} :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.cofinite_unram K
  have : Finite {p : Nat.Primes // ¬ Unram K p} := hfin.to_subtype
  obtain ⟨C, hC⟩ := Finite.exists_le (fun p : {p : Nat.Primes // ¬ Unram K p} =>
      log p.val.val + log (finrank ℚ K))
  refine ⟨max C 0, fun p e => ?_⟩
  by_cases h : Unram K p
  · rw [Pads.unram_iff.mp h e]
    exact le_max_right _ _
  · exact (localDiff_bound_aux K e).trans ((hC ⟨p, h⟩).trans (le_max_left _ _))

private lemma unram_of_small [Pads] (K : Amb) [NumberField K] (p : Nat.Primes)
    (h : ∀ e : Pad p, localDiff K e < log p.val / 2) :
    Unram K p := by
  refine Approx.Pads.unram_iff_inertia.mpr fun e g hg => ?_
  by_contra h'
  exact (h e).not_ge
    (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.Ram.diff_lb
      ⟨Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.Ram.mk K ⟨g, hg⟩,
        fun he => h'
          (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.Ram.mk_eq_one.mp he)⟩)

/-! ## Coefficient field preparation (Auxiliary.PrepField) -/

private lemma prepField [Pads] (F : Amb) [NumberField F] (S : Finset Nat.Primes) (a r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧
        adelicCost V ≤ C * (1 + log m) ^ 2 ∧
        (∑ q ∈ insert p S, (r : ℝ) * log q.val) ≤ C * (1 + log m) ^ 2 ∧
        ∀ q ∈ insert p S, ResidueWide V q (m ^ a) ∧ ∀ e : Pad q, localDiff V e ≤ C := by
  obtain ⟨E, hE, enlarge⟩ := SecRam.enlargeResidue F S
  obtain ⟨D, hD⟩ := fixed_localDiff_bound F
  let s := ∑ q ∈ S, (r : ℝ) * log q.val
  let B : ℝ := max 100 (max E (max D (max (a : ℝ) (max (r : ℝ) s))))
  have hB : 100 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  have hE' : E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hD' : D ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha : (a : ℝ) ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hr : (r : ℝ) ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hs : s ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hB3 : B ^ 3 ≤ B ^ 10 := pow_le_pow_right₀ hB1 (by decide)
  have hB10 : B ≤ B ^ 10 := le_self_pow₀ hB1 (by decide)
  refine ⟨B ^ 10, one_le_pow₀ hB1, fun p m hm => ?_⟩
  have hp : 2 ≤ p.val := p.property.two_le
  have hm2 : 2 ≤ m := hp.trans hm
  have hm_pos : 0 < m := by omega
  have hlm_nn : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm_pos)
  have hL1 : 1 ≤ 1 + log (m : ℝ) := by linarith
  have hLsq : 1 + log (m : ℝ) ≤ (1 + log (m : ℝ)) ^ 2 := by nlinarith
  have hLsq1 : 1 ≤ (1 + log (m : ℝ)) ^ 2 := hL1.trans hLsq
  obtain ⟨V, hV, hFV, _, hcost, hwide⟩ := enlarge (m ^ a) (pow_pos hm_pos _) p
  refine ⟨V, hV, hFV, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, log_pow] at hcost
    have h1 : 1 + (a : ℝ) * log (m : ℝ) ≤ B * (1 + log (m : ℝ)) := by nlinarith
    have h2 : (1 + (a : ℝ) * log (m : ℝ)) ^ 2 ≤ (B * (1 + log (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : E * (1 + (a : ℝ) * log (m : ℝ)) ^ 2 ≤ B ^ 3 * (1 + log (m : ℝ)) ^ 2 := by
      have h4 : E * (1 + (a : ℝ) * log (m : ℝ)) ^ 2 ≤ B * (B * (1 + log (m : ℝ))) ^ 2 :=
        mul_le_mul hE' h2 (by positivity) (by linarith)
      nlinarith
    exact hcost.trans (h3.trans (mul_le_mul_of_nonneg_right hB3 (by positivity)))
  · by_cases hpS : p ∈ S
    · rw [Finset.insert_eq_of_mem hpS]
      change s ≤ B ^ 10 * (1 + log (m : ℝ)) ^ 2
      have h1 : s ≤ B ^ 10 := hs.trans hB10
      nlinarith
    · rw [Finset.sum_insert hpS]
      have hlp : log (p.val : ℝ) ≤ log (m : ℝ) :=
        log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hm)
      have hlp_nn : 0 ≤ log (p.val : ℝ) := log_nonneg (by exact_mod_cast p.property.pos)
      have h1 : (r : ℝ) * log (p.val : ℝ) + s ≤ B * (1 + log (m : ℝ)) := by
        have hrm : (r : ℝ) * log (p.val : ℝ) ≤ B * log (m : ℝ) :=
          mul_le_mul hr hlp hlp_nn (by linarith)
        change (r : ℝ) * log (p.val : ℝ) + s ≤ B * (1 + log (m : ℝ))
        linarith
      have h2 : B * (1 + log (m : ℝ)) ≤ B ^ 10 * (1 + log (m : ℝ)) ^ 2 :=
        mul_le_mul hB10 hLsq (by positivity) (by positivity)
      exact h1.trans h2
  · intro q hq
    refine ⟨(hwide q hq).2, fun e => ?_⟩
    rw [(hwide q hq).1]
    exact (hD q e).trans (hD'.trans hB10)

/-! ## Quantitative splitting and CRT rounding on a twist (Twist.Bounds & Seed.SecCRT) -/

private lemma twist_split [SAV.MetricKit] [SAV.TorusKit]
    (X : SAV.AV) [X.Standard] {F : Amb} [NumberField F] (d : X.Defined F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∀ T : @SAV.Twist F X.pts X.add (X.auto d),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T m →
      ∃ (K : Amb) (_ : NumberField K), F ≤ K ∧
        (letI := X.add; T.toAction.Defined K 0) ∧
        log (finrank ℚ K) ≤ C * (1 + log m) ∧ adelicCost K ≤ C * (1 + log m) ^ 2 := by
  let : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.TorusKit := Tr.torusL
  let XL := Tr.avToL X
  let dL := Tr.def_toL d
  have hgood : ∀ᶠ p in cofinite,
      Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction.InertiaGood (XL.auto dL) p :=
    X.slack.cofinite'.mono fun _ good => Tr.AV.inertiaGood X d good
  obtain ⟨C, hC, hsplit⟩ :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction.cheapSplit
      (XL.auto_regular dL) (2 * XL.g) (XL.torsion_ncard) hgood
  refine ⟨C, hC, fun m hm T hT => ?_⟩
  let : AddCommGroup X.pts := X.add
  obtain ⟨K, hK, hFK, hdef, hdeg, hcost⟩ := hsplit m hm (Tr.twistToL T) hT
  exact ⟨K, hK, hFK, hdef, hdeg, hcost⟩

private lemma twist_meter_transport [SAV.MetricKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {F : Amb} {d : X.Defined F} (T : @SAV.Twist F X.pts X.add (X.auto d))
    {n : ℕ} (hk : @SAV.Twist.Killed F X.pts X.add (X.auto d) T n) (l : ℕ)
    (g : fixer F) {w v : World} (h : ∀ z, w.v (g.val z) = v.v z) (x : X.pts) :
    meter X n l w (T.act g x) = meter X n l v x := by
  let : AddCommGroup X.pts := X.add
  have hg := d g.property
  rw [← Adelic.AV.Stable.meter_transport hg h, meter, meter, Tr.Twist.act_apply,
    smul_add, hk, zero_add]
  rfl

private lemma twist_secCRT [SAV.MetricKit] {X : SAV.AV} [X.Standard] [X.Algebraic]
    {F : Amb} {d : X.Defined F} (T : @SAV.Twist F X.pts X.add (X.auto d))
    {n l : ℕ} {K : Amb} [NumberField K] {B : ℝ}
    (hFK : F ≤ K) (hk : @SAV.Twist.Killed F X.pts X.add (X.auto d) T n)
    (hs : sec X n l ≤
      Submodule.span ℂ {f | SmallSec X n l (letI := X.add; TwistH.actAll T) K B f})
    (S : Finset Nat.Primes) (prec : Nat.Primes → ℕ)
    (t : ∀ p : Nat.Primes, Pad p → X.pts → ℂ)
    (ht : ∀ p ∈ S, ∀ e, Adelic.IsRep K e →
      t p e ∈ sec X n l ∧ Covariant (letI := X.add; TwistH.actAll T) (K ⊔ padQ e) (t p e) ∧
      ∀ x, fee X n l (.fin e) (t p e) x ≤ 1) :
    ∃ f, SmallSec X n l (letI := X.add; TwistH.actAll T) K
      (B + log (finrank ℂ (sec X n l)) + adelicCost K + ∑ p ∈ S, prec p * log p.val) f ∧
      ∀ p ∈ S, ∀ e, Adelic.IsRep K e → ∀ x,
        fee X n l (.fin e) (f - t p e) x ≤ (p.val : ℝ)⁻¹ ^ prec p := by
  let : AddCommGroup X.pts := X.add
  have hm (g : AutC) (hg : Fixes g K) (w v : World) (h : ∀ z, v.v (g z) = w.v z) (x : X.pts) :
      meter X n l v (TwistH.actAll T g x) = meter X n l w x := by
    rw [Tr.Twist.actAll_eq T (Tr.Fixes.mono hg hFK)]
    exact twist_meter_transport T hk l _ h _
  obtain ⟨f, hf, h⟩ := Adelic.AV.round hm _ hs (fun _ h => h) S prec t ht
  refine ⟨f, hf, fun p hp e he x => ?_⟩
  rw [← mul_one ((p.val : ℝ)⁻¹ ^ prec p)]
  exact h p hp e he x zero_le_one (fun _ hb => Adelic.AV.SmallSec.fin hb e x)

private lemma volume_bound_twist [NNData] {X : SAV.AV} {C : ℝ} {F K : Amb}
    [NumberField F] [NumberField K] {n l : ℕ} {H : ℝ} {f : Fin (SAV.AV.g X) → X.pts → ℂ}
    (b : Volume.Bound X C) {d : X.Defined F} (T : @SAV.Twist F X.pts X.add (X.auto d))
    (le : F ≤ K) (hn : 0 < n) (hl : 0 < l) (hH : 1 ≤ H)
    (sp : sec X n l ≤
      Submodule.span ℂ {p | SmallSec X n l (letI := X.add; TwistH.actAll T) K H p})
    (hf : ∀ i, SmallSec X n l (letI := X.add; TwistH.actAll T) K H (f i))
    (tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i))) :
    Volume.Report X C T.toAction K (n ^ 2 * l) l H f := by
  let : AddCommGroup X.pts := X.add
  exact b T.toAction le (Tr.Twist.modest T (Tr.AV.auto_modest X d))
    (fun _ => (Tr.Twist.smooth_iff T).trans (Tr.AV.auto_smooth_iff X d))
    (Tr.Twist.actAll_val T) hn hl hH sp hf tr

/-! ## Small-span and transverse cutting (Auxiliary.Main) -/

private lemma small_span [SAV.MetricKit] [SAV.TorusKit] [SeedSmall.Theory]
    (X : SAV.AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F] (d : X.Defined F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m →
      ∀ (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T m →
      ∀ V : Amb, F ≤ V → ∀ H : ℝ, C * (1 + log m) ^ 2 ≤ H →
        sec X m 1 ≤
          Submodule.span ℂ {b | SmallSec X m 1 (letI := X.add; TwistH.actAll T) V H b} := by
  obtain ⟨S, hS, sp⟩ := SeedSmall.Theory.small_span X F d
  obtain ⟨E, hE, split⟩ := twist_split X d
  let B : ℝ := max 100 (max S E)
  have hB : 100 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  have hS' : S ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B ^ 3, one_le_pow₀ hB1, fun m hm T hT V hV H hH => ?_⟩
  obtain ⟨K, _, hFK, hK, hdeg, hcost⟩ := split m (by omega) T hT
  refine (sp m hm T hT K hFK hK).ge.trans (Submodule.span_mono ?_)
  intro b hb
  change SmallSec .. at hb
  refine Adelic.AV.SmallSec.mono (Adelic.AV.SmallSec.mono_field hb hV) ?_
  have hlm_nn : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hL1 : 1 ≤ 1 + log (m : ℝ) := by linarith
  have hLsq : 1 + log (m : ℝ) ≤ (1 + log (m : ℝ)) ^ 2 := by nlinarith
  have hLsq1 : 1 ≤ (1 + log (m : ℝ)) ^ 2 := hL1.trans hLsq
  have h1 : S * (1 + log (m : ℝ)) ≤ B * (1 + log (m : ℝ)) ^ 2 :=
    mul_le_mul hS' hLsq (by positivity) (by linarith)
  have h2 : log (finrank ℚ K) ≤ B * (1 + log (m : ℝ)) ^ 2 :=
    hdeg.trans (mul_le_mul hE' hLsq (by positivity) (by linarith))
  have h3 : adelicCost K ≤ B * (1 + log (m : ℝ)) ^ 2 :=
    hcost.trans (mul_le_mul_of_nonneg_right hE' (by positivity))
  have h4 : 4 * B ≤ B ^ 3 := by
    have hB2 : 4 ≤ B ^ 2 := by nlinarith
    have hrew : B ^ 3 = B * B ^ 2 := by ring
    nlinarith
  have h5 : 4 * B * (1 + log (m : ℝ)) ^ 2 ≤ B ^ 3 * (1 + log (m : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  nlinarith

private lemma cut [SAV.MetricKit] [SAV.TorusKit] [Pads] [SeedSmall.Theory] [Trap.Theory]
    (X : SAV.AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F] (d : X.Defined F)
    (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∀ (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T m →
      let H := C * (1 + log m) ^ 2
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧ adelicCost V ≤ H ∧
        sec X m 1 ≤
          Submodule.span ℂ {b | SmallSec X m 1 (letI := X.add; TwistH.actAll T) V H b} ∧
        ∃ f : Fin (SAV.AV.g X) → X.pts → ℂ,
          (∀ i, SmallSec X m 1 (letI := X.add; TwistH.actAll T) V H (f i)) ∧
          Transverse X.toPV (m ^ 2 * 1) (fun i => geo X m 1 (f i)) ∧
          ∀ q ∈ insert p S, ∀ e : Pad q, Adelic.IsRep V e →
            ∀ u ∈ zeros f, T.toAction.Smooth u →
              ∀ [NumberField (letI := X.add; TwistH.field T V u)],
                localDiff (letI := X.add; TwistH.field T V u) e ≤ C := by
  obtain ⟨a, r, trap⟩ := Trap.Theory.trap X d
  obtain ⟨E, hE, prep⟩ := prepField F S a r
  obtain ⟨J, hJ, span⟩ := small_span X F d
  let B : ℝ := max 100 (max (a : ℝ) (max E (max J (Fintype.card X.ι : ℝ))))
  have hB : 100 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  have ha : (a : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJ' : J ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hcard : (Fintype.card X.ι : ℝ) ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB8 : B ≤ B ^ 8 := le_self_pow₀ hB1 (by decide)
  have h6B : 6 * B ≤ B ^ 8 := by
    have h1 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by decide)
    nlinarith
  refine ⟨B ^ 8, one_le_pow₀ hB1, ?_⟩
  intro p m hpm T hT H
  let : AddCommGroup X.pts := X.add
  have hm : 2 ≤ m := p.property.two_le.trans hpm
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm_nn : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + log (m : ℝ) := by linarith
  have hLsq : 1 + log (m : ℝ) ≤ (1 + log (m : ℝ)) ^ 2 := by nlinarith
  obtain ⟨V, _, hFV, hcost, hsum, hlocal⟩ := prep p m hpm
  have sp := span m hm T hT V hFV
  have ex : ∀ q ∈ insert p S, ∀ e : Pad q, ∃ t, Trap.Target X T m V e r a t :=
    fun q hq => trap m hm T hT V hFV q (hlocal q hq).1
  choose! t ht using ex
  choose f small close using fun i : Fin (SAV.AV.g X) =>
    twist_secCRT T hFV hT (sp _ le_rfl) (insert p S) (fun _ => r)
      (fun q e => t q e i) (fun q hq e _ => (ht q hq e).sections i)
  have hit := fun q hq (e : Pad q) (he : Adelic.IsRep V e) =>
    (ht q hq e).robust f (fun i => (small i).mem) (fun i => (small i).cov)
      (fun i => close i q hq e he)
  refine ⟨V, inferInstance, hFV,
    hcost.trans (mul_le_mul_of_nonneg_right (hE'.trans hB8) (by positivity)),
    sp H (mul_le_mul_of_nonneg_right (hJ'.trans hB8) (by positivity)), f, ?_, ?_, ?_⟩
  · intro i
    apply Adelic.AV.SmallSec.mono (small i)
    have hd0 := Adelic.AV.log_finrank_sec_le X m 1
    have hd : log (finrank ℂ (sec X m 1)) ≤ 3 * B * (1 + log (m : ℝ)) ^ 2 := by
      rw [Nat.cast_one, mul_one] at hd0
      have gap : (m : ℝ) ^ 2 + 1 ≤ (m : ℝ) ^ 3 := by nlinarith
      have hl := log_le_log (by positivity) gap
      rw [log_pow] at hl
      have hhl : log ((m : ℝ) ^ 2 + 1) ≤ 3 * (1 + log (m : ℝ)) := by
        push_cast at hl
        linarith
      have hcard_mul : (Fintype.card X.ι : ℝ) * log ((m : ℝ) ^ 2 + 1) ≤
          B * (3 * (1 + log (m : ℝ))) :=
        mul_le_mul hcard hhl (log_nonneg (by nlinarith)) (by linarith)
      have h3 : B * (3 * (1 + log (m : ℝ))) ≤ 3 * B * (1 + log (m : ℝ)) ^ 2 := by
        nlinarith
      exact hd0.trans (hcard_mul.trans h3)
    have h1 : J * (1 + log (m : ℝ)) ^ 2 ≤ B * (1 + log (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hJ' (by positivity)
    have h2 : adelicCost V ≤ B * (1 + log (m : ℝ)) ^ 2 :=
      hcost.trans (mul_le_mul_of_nonneg_right hE' (by positivity))
    have h3 : (∑ q ∈ insert p S, (r : ℝ) * log q.val) ≤ B * (1 + log (m : ℝ)) ^ 2 :=
      hsum.trans (mul_le_mul_of_nonneg_right hE' (by positivity))
    have h4 : 6 * B * (1 + log (m : ℝ)) ^ 2 ≤ B ^ 8 * (1 + log (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right h6B (by positivity)
    linarith
  · obtain ⟨e, he, _⟩ := Adelic.exists_rep V (Classical.ofNonempty : Pad p)
    exact (hit p (Finset.mem_insert_self ..) e he).1
  · intro q hq e he u hu hus _
    apply ((hit q hq e he).2 u hu hus).trans
    have hloc := (hlocal q hq).2 e
    have h2B : 2 * B ≤ B ^ 8 := by linarith
    linarith

/-! ## Public target proof of `Auxiliary.Theory` -/

theorem auxiliaryTheory_proof
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNData]
    [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory]
    [Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.DiscKit]
    [Conjectures.Bsd.ShaAvApproxBaseV1.Pads]
    [Conjectures.Bsd.ShaAvApproxBaseV1.BertiniTheory]
    [Conjectures.Bsd.ShaAvApproxBaseV1.SeedSmall.Theory]
    [Conjectures.Bsd.ShaAvApproxBaseV1.Trap.Theory] :
    Conjectures.Bsd.ShaAvApproxBaseV1.Auxiliary.Theory := by
  let : SAV.TorusKit := Conjectures.Bsd.ShaAvTorusV1.torusKit_uncond
  obtain ⟨hCI, _, _, hPatch, hLift, _⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark
  let : CI.Theory := hCI
  let : Inner.PatchKit := hPatch
  let : Mark.Lifting := hLift
  obtain ⟨hVol, _, _, _⟩ := Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
  let : Volume.Theory := hVol
  refine ⟨fun X _ _ _ F _ d S => ?_⟩
  obtain ⟨J, hJ, build⟩ := cut X F d S
  obtain ⟨E, hE, vol⟩ := Volume.Theory.exists_bound X
  let B : ℝ := max 100 (max J (max E (exp (3 * J))))
  have hB : 100 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  have hJ' : J ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr : exp (3 * J) ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB20 : B ≤ B ^ 20 := le_self_pow₀ hB1 (by decide)
  have hB8_20 : B ^ 8 ≤ B ^ 20 := pow_le_pow_right₀ hB1 (by decide)
  have hB10_20 : B ^ 10 ≤ B ^ 20 := pow_le_pow_right₀ hB1 (by decide)
  refine ⟨B ^ 20, one_le_pow₀ hB1, fun m T hT p hp hpm => ?_⟩
  let : AddCommGroup X.pts := X.add
  have hm : 2 ≤ m := p.property.two_le.trans hpm
  have hlm_nn : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hL1 : 1 ≤ 1 + log (m : ℝ) := by linarith
  have hLsq : 1 + log (m : ℝ) ≤ (1 + log (m : ℝ)) ^ 2 := by nlinarith
  have hLsq1 : 1 ≤ (1 + log (m : ℝ)) ^ 2 := hL1.trans hLsq
  obtain ⟨V, _, hFV, hV, sp, f, small, tr, hrep⟩ := build p m hpm T hT
  have hJL : 1 ≤ J * (1 + log (m : ℝ)) ^ 2 := one_le_mul_of_one_le_of_one_le hJ hLsq1
  have report := volume_bound_twist vol T hFV (by omega) Nat.one_pos hJL sp small tr
  have hh := report.height
  rw [Set.ncard_eq_toFinset_card _ report.finite, ← nsmul_eq_mul, ← Finset.sum_const] at hh
  obtain ⟨u, hu, hheight⟩ := Finset.exists_le_of_sum_le
    (report.finite.toFinset_nonempty.mpr report.nonempty) hh
  rw [Set.Finite.mem_toFinset] at hu
  let L := ActionH.field T.toAction V u
  have smooth := report.smooth hu
  have : NumberField (ActionH.field T.toAction V u) := Tr.Action.Smooth.numberField_field smooth V
  have diff (q) (hq : q ∈ insert p S) (e : Pad q) : localDiff L e ≤ J := by
    obtain ⟨e', x, hnfX, he, hx, heq, _⟩ :=
      Tr.Action.exists_rep_localDiff (A := T.toAction) hFV smooth e
    have : NumberField (TwistH.field T V x) := hnfX
    have hz := report.orbit hu hx
    exact heq.ge.trans (hrep q hq e' he x hz (report.smooth hz))
  have cost := report.cost hu
  simp only [mul_one, Nat.cast_pow, Nat.cast_one, log_pow] at cost hheight
  have ht : (m : ℝ) ^ 2 * X.height u ≤ B ^ 8 * (1 + log (m : ℝ)) ^ 2 := by
    have h1 : J * (1 + log (m : ℝ)) ^ 2 + 1 + ((2 : ℕ) : ℝ) * log (m : ℝ) ≤
        2 * B * (1 + log (m : ℝ)) ^ 2 := by
      push_cast
      have hJmul : J * (1 + log (m : ℝ)) ^ 2 ≤ B * (1 + log (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hJ' (by positivity)
      nlinarith
    have h2 : E * (J * (1 + log (m : ℝ)) ^ 2 + 1 + ((2 : ℕ) : ℝ) * log (m : ℝ)) ≤
        B * (2 * B * (1 + log (m : ℝ)) ^ 2) :=
      mul_le_mul hE' h1 (by positivity) (by linarith)
    have h3 : 2 * B ^ 2 ≤ B ^ 8 := by
      have hpow : B ^ 3 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by decide)
      nlinarith
    have h4 : B * (2 * B * (1 + log (m : ℝ)) ^ 2) ≤ B ^ 8 * (1 + log (m : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + log (m : ℝ)) ^ 2 by positivity)
      linarith
    exact hheight.trans (h2.trans h4)
  have hc : adelicCost L ≤ B ^ 20 * (1 + log (m : ℝ)) ^ 2 := by
    have hV' : adelicCost V ≤ B * (1 + log (m : ℝ)) ^ 2 :=
      hV.trans (mul_le_mul_of_nonneg_right hJ' (by positivity))
    have hJmul : J * (1 + log (m : ℝ)) ^ 2 ≤ B * (1 + log (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hJ' (by positivity)
    have hlog2 : (((2 : ℕ) : ℝ) * log (m : ℝ)) ^ 2 ≤ 4 * (1 + log (m : ℝ)) ^ 2 := by
      push_cast
      nlinarith
    have hB8_gt : B ≤ B ^ 8 := le_self_pow₀ hB1 (by decide)
    have hsum : adelicCost V + J * (1 + log (m : ℝ)) ^ 2 + (m : ℝ) ^ 2 * X.height u +
        (((2 : ℕ) : ℝ) * log (m : ℝ)) ^ 2 ≤ 4 * B ^ 8 * (1 + log (m : ℝ)) ^ 2 := by
      have h1 : B * (1 + log (m : ℝ)) ^ 2 ≤ B ^ 8 * (1 + log (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hB8_gt (by positivity)
      have h2 : 4 * (1 + log (m : ℝ)) ^ 2 ≤ B ^ 8 * (1 + log (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h3 : E * (adelicCost V + J * (1 + log (m : ℝ)) ^ 2 + (m : ℝ) ^ 2 * X.height u +
        (((2 : ℕ) : ℝ) * log (m : ℝ)) ^ 2) ≤ B * (4 * B ^ 8 * (1 + log (m : ℝ)) ^ 2) :=
      mul_le_mul hE' hsum (by
        have hVnn : 0 ≤ adelicCost V := by
          unfold adelicCost
          have := Approx.rdLog_nonneg V
          positivity
        have hhtnn : 0 ≤ (m : ℝ) ^ 2 * X.height u :=
          mul_nonneg (by positivity) (Met.height_nonneg X (report.rat hu))
        positivity) (by linarith)
    have h4 : 4 * B ^ 9 ≤ B ^ 20 := by
      have hpow : B ^ 10 ≤ B ^ 20 := hB10_20
      have : 4 * B ^ 9 ≤ B ^ 10 := by
        have h9pos : 0 ≤ B ^ 9 := by positivity
        nlinarith [show B ^ 10 = B * B ^ 9 by ring]
      linarith
    have h5 : B * (4 * B ^ 8 * (1 + log (m : ℝ)) ^ 2) ≤ B ^ 20 * (1 + log (m : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (1 + log (m : ℝ)) ^ 2 by positivity)
      have hrew : B * (4 * B ^ 8 * (1 + log (m : ℝ)) ^ 2) = 4 * B ^ 9 * (1 + log (m : ℝ)) ^ 2 := by
        ring
      linarith
    exact cost.trans (h3.trans h5)
  refine ⟨u, L, inferInstance, Tr.Action.base_le_field T.toAction V u,
    Tr.Action.Smooth.defined_field smooth V, report.rat hu,
    ht.trans (mul_le_mul_of_nonneg_right hB8_20 (by positivity)), ?_, hc, ?_, ?_⟩
  · unfold adelicCost at hc
    have hrd := Approx.rdLog_nonneg L
    have hdeg_nn : 0 ≤ log (finrank ℚ L) := log_nonneg (by exact_mod_cast finrank_pos)
    have hsq : (1 + log (finrank ℚ L)) ^ 2 ≤ (B ^ 10 * (1 + log (m : ℝ))) ^ 2 := by
      have hrew : (B ^ 10 * (1 + log (m : ℝ))) ^ 2 = B ^ 20 * (1 + log (m : ℝ)) ^ 2 := by ring
      nlinarith
    have hlin : 1 + log (finrank ℚ L) ≤ B ^ 10 * (1 + log (m : ℝ)) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq
    have hstep : B ^ 10 * (1 + log (m : ℝ)) ≤ B ^ 20 * (1 + log (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hB10_20 (by positivity)
    linarith
  · apply unram_of_small
    intro e
    refine (diff p (Finset.mem_insert_self ..) e).trans_lt ?_
    have hexp : exp (3 * J) ≤ (p.val : ℝ) := hr.trans (hB20.trans hp)
    have hlogp : 3 * J ≤ log (p.val : ℝ) := by
      have := log_le_log (exp_pos (3 * J)) hexp
      rwa [log_exp] at this
    linarith
  · exact fun q hq e => (diff q (Finset.mem_insert_of_mem hq) e).trans (hJ'.trans hB20)

end Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.AuxMod
