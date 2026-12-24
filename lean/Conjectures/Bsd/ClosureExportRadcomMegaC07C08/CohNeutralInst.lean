import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.CohNeutral
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.SlopeLaw

/-!
Complete neutral-bundle sheet `cohN`, fiber functor `cohNuEta`,
tensor/ranked/rectangle/product-length/biexact/complete/linear instances,
and restriction `strongN` of strong morphisms to neutral bundles.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
HeckeWeil/AR/Strike.lean, C03/Slope/{Law,LawConv,Balanced,Semi,BundleLaw,
NarrowTensor,Neutral,NeutralTensor,NarrowLinear}.lean, C03/Strong/N.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Minimal `SLaw` helpers (`HeckeWeil/AR/Strike.lean`, `C03/Slope/Law*.lean`) -/

private lemma strike_payoff_int {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ :=
  (hμ.sub (integrable_const s)).sup (integrable_const 0)

private lemma strike_spread_abs (s t x : ℝ) :
    |max (x - s) 0 - max (x - t) 0| ≤ |t - s| :=
  (abs_max_sub_max_le_abs (x - s) (x - t) 0).trans_eq (congrArg abs (by abel))

private lemma strike_spread_int {μ : Measure ℝ} [IsFiniteMeasure μ] (s t : ℝ) :
    Integrable (fun x => max (x - s) 0 - max (x - t) 0) μ :=
  Integrable.of_bound (by fun_prop) |t - s| (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact strike_spread_abs s t x)

lemma sLaw_call_nonneg (a : SLaw) (t : ℝ) : 0 ≤ a.call t :=
  integral_nonneg fun _ => le_max_right _ _

lemma sLaw_put_nonneg (a : SLaw) (t : ℝ) : 0 ≤ a.put t :=
  integral_nonneg fun _ => le_max_right _ _

lemma sLaw_call_int (a : SLaw) (t : ℝ) : Integrable (fun x => max (x - t) 0) a.μ :=
  strike_payoff_int a.integrable t

lemma sLaw_put_int (a : SLaw) (t : ℝ) : Integrable (fun x => max (t - x) 0) a.μ :=
  ((integrable_const t).sub a.integrable).sup (integrable_const 0)

lemma sLaw_upper_iff (a : SLaw) (t : ℝ) : a.Upper t ↔ a.call t = 0 := by
  rw [SLaw.call, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - t) 0)
    (fun _ => le_max_right _ _) (sLaw_call_int a t)]
  exact eventually_congr (.of_forall fun _ => (max_eq_right_iff.trans sub_nonpos).symm)

lemma sLaw_lower_iff (a : SLaw) (t : ℝ) : a.Lower t ↔ a.put t = 0 := by
  rw [SLaw.put, integral_eq_zero_iff_of_nonneg (f := fun x => max (t - x) 0)
    (fun _ => le_max_right _ _) (sLaw_put_int a t)]
  exact eventually_congr (.of_forall fun _ => (max_eq_right_iff.trans sub_nonpos).symm)

lemma sLaw_parity (a : SLaw) (t : ℝ) : a.call t - a.put t = a.moment - a.mass * t := by
  rw [SLaw.call, SLaw.put, SLaw.moment, SLaw.mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub a.integrable (integrable_const t),
    ← integral_sub (sLaw_call_int a t) (sLaw_put_int a t)]
  congr 1; funext x
  by_cases h : t ≤ x
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  · have h' : x ≤ t := le_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]; ring

lemma sLaw_mass_mul (a b : SLaw) : (a * b).mass = a.mass * b.mass := by
  rw [SLaw.mass, SLaw.μ_mul, Measure.conv, Measure.real, Measure.map_apply (by fun_prop)
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

lemma sLaw_moment_mul (a b : SLaw) :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  have hp : Integrable (fun p : ℝ × ℝ => p.1 + p.2) (a.μ.prod b.μ) :=
    (integrable_map_measure (f := fun p : ℝ × ℝ => p.1 + p.2) (a * b).integrable.1
      (by fun_prop)).mp (a * b).integrable
  rw [SLaw.moment, SLaw.μ_mul, Measure.conv, integral_map (by fun_prop) (a * b).integrable.1,
    integral_add (a.integrable.comp_fst _) (b.integrable.comp_snd _),
    integral_fun_fst (fun x => x), integral_fun_snd (fun x => x), mul_comm a.moment]
  rfl

lemma sLaw_call_mul_le (a b : SLaw) (s t : ℝ) :
    (a * b).call (s + t) ≤ a.call s * b.mass + a.mass * b.call t := by
  have hp : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - (s + t)) 0) (a.μ.prod b.μ) :=
    (integrable_map_measure (f := fun p : ℝ × ℝ => p.1 + p.2)
      (sLaw_call_int (a * b) (s + t)).1 (by fun_prop)).mp (sLaw_call_int (a * b) (s + t))
  rw [SLaw.call, SLaw.μ_mul, Measure.conv,
    integral_map (by fun_prop) (sLaw_call_int (a * b) (s + t)).1,
    SLaw.call, SLaw.call, mul_comm _ b.mass, SLaw.mass, SLaw.mass,
    ← smul_eq_mul, ← smul_eq_mul, ← integral_fun_fst, ← integral_fun_snd,
    ← integral_add ((sLaw_call_int a s).comp_fst _) ((sLaw_call_int b t).comp_snd _)]
  refine integral_mono hp (((sLaw_call_int a s).comp_fst _).add ((sLaw_call_int b t).comp_snd _)) ?_
  intro p
  have h1 : p.1 - s ≤ max (p.1 - s) 0 := le_max_left _ _
  have h2 : p.2 - t ≤ max (p.2 - t) 0 := le_max_left _ _
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma sLaw_put_mul_le (a b : SLaw) (s t : ℝ) :
    (a * b).put (s + t) ≤ a.put s * b.mass + a.mass * b.put t := by
  have hp : Integrable (fun p : ℝ × ℝ => max (s + t - (p.1 + p.2)) 0) (a.μ.prod b.μ) :=
    (integrable_map_measure (f := fun p : ℝ × ℝ => p.1 + p.2)
      (sLaw_put_int (a * b) (s + t)).1 (by fun_prop)).mp (sLaw_put_int (a * b) (s + t))
  rw [SLaw.put, SLaw.μ_mul, Measure.conv,
    integral_map (by fun_prop) (sLaw_put_int (a * b) (s + t)).1,
    SLaw.put, SLaw.put, mul_comm _ b.mass, SLaw.mass, SLaw.mass,
    ← smul_eq_mul, ← smul_eq_mul, ← integral_fun_fst, ← integral_fun_snd,
    ← integral_add ((sLaw_put_int a s).comp_fst _) ((sLaw_put_int b t).comp_snd _)]
  refine integral_mono hp (((sLaw_put_int a s).comp_fst _).add ((sLaw_put_int b t).comp_snd _)) ?_
  intro p
  have h1 : s - p.1 ≤ max (s - p.1) 0 := le_max_left _ _
  have h2 : t - p.2 ≤ max (t - p.2) 0 := le_max_left _ _
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma sLaw_call_mul_int (a b : SLaw) (t : ℝ) :
    Integrable (fun x => b.call (t - x)) a.μ := by
  have hp : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - t) 0) (a.μ.prod b.μ) :=
    (integrable_map_measure (f := fun p : ℝ × ℝ => p.1 + p.2)
      (sLaw_call_int (a * b) t).1 (by fun_prop)).mp (sLaw_call_int (a * b) t)
  simpa only [SLaw.call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using hp.integral_prod_left

lemma sLaw_call_mul (a b : SLaw) (t : ℝ) :
    (a * b).call t = ∫ x, b.call (t - x) ∂a.μ := by
  have hp : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - t) 0) (a.μ.prod b.μ) :=
    (integrable_map_measure (f := fun p : ℝ × ℝ => p.1 + p.2)
      (sLaw_call_int (a * b) t).1 (by fun_prop)).mp (sLaw_call_int (a * b) t)
  rw [SLaw.call, SLaw.μ_mul, Measure.conv,
    integral_map (by fun_prop) (sLaw_call_int (a * b) t).1, integral_prod _ hp]
  simp only [SLaw.call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma sLaw_mass_eq_zero {a : SLaw} : a.mass = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply SLaw.ext
    rwa [SLaw.mass, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
  · rintro rfl; simp [SLaw.mass]

lemma sLaw_eq_one_of_mul (a b : SLaw) (ha : a ≠ 0) (h : a * b = a) : b = 1 := by
  have ha' : 0 < a.mass :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt sLaw_mass_eq_zero.mp ha))
  have hb : b.mass = 1 := mul_left_cancel₀ ha'.ne' (by rw [← sLaw_mass_mul, h, mul_one])
  have hm : b.moment = 0 := by
    have H := congrArg SLaw.moment h
    rw [sLaw_moment_mul, hb, mul_one, add_eq_left] at H
    exact (mul_eq_zero.mp H).resolve_left ha'.ne'
  have hle : ∀ s, max (-s) 0 ≤ b.call s := by
    intro s
    refine max_le ?_ (sLaw_call_nonneg b s)
    have hp := sLaw_parity b s
    rw [hb, hm] at hp
    linarith [sLaw_put_nonneg b s]
  have hae : ∀ᵐ x ∂a.μ, ∀ q : ℚ, b.call (q - x) - max (-(q - x)) 0 = 0 := by
    rw [ae_all_iff]
    intro q
    have hci : Integrable (fun x : ℝ => max (-((q : ℝ) - x)) 0) a.μ := by
      have : (fun x : ℝ => max (-((q : ℝ) - x)) 0) = (fun x => max (x - (q : ℝ)) 0) := by funext x; ring_nf
      rw [this]; exact sLaw_call_int a q
    apply (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hle (q - x)))
      ((sLaw_call_mul_int a b q).sub hci)).mp
    rw [integral_sub (sLaw_call_mul_int a b q) hci, ← sLaw_call_mul, h]
    have : (fun x : ℝ => max (-((q : ℝ) - x)) 0) = (fun x => max (x - (q : ℝ)) 0) := by funext x; ring_nf
    rw [this]; change a.call q - a.call q = 0; ring
  have : (ae a.μ).NeBot := ae_neBot.mpr fun H => ha (SLaw.ext H)
  obtain ⟨x, hx⟩ := hae.exists
  have hcb : Continuous b.call := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨b.mass, measureReal_nonneg⟩) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, SLaw.call, SLaw.call,
      ← integral_sub (sLaw_call_int b s) (sLaw_call_int b t), ← Real.norm_eq_abs]
    calc _ ≤ ∫ y, ‖max (y - s) 0 - max (y - t) 0‖ ∂b.μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, |t - s| ∂b.μ := integral_mono (strike_spread_int s t).norm (integrable_const _)
          (fun y => (Real.norm_eq_abs _).trans_le (strike_spread_abs s t y))
      _ = b.mass * |s - t| := by rw [integral_const, smul_eq_mul, abs_sub_comm]; rfl
  have heq : (fun t : ℝ => b.call (t - x)) = (fun t => max (-(t - x)) 0) :=
    Rat.denseRange_cast.equalizer
      (hcb.comp (continuous_id.sub continuous_const))
      ((continuous_id.sub continuous_const).neg.max continuous_const)
      (funext fun q => sub_eq_zero.mp (hx q))
  apply sLaw_call_ext
  intro t
  have := congrFun heq (t + x)
  rw [add_sub_cancel_right] at this
  rw [this, SLaw.call, SLaw.μ_one, integral_dirac]
  ring_nf

/-! ## 2. Balanced objects & `Wide W.Neutral` (`C03/Slope/Balanced`, `Semi`) -/

private lemma arr_add_ker_charge {C : Sheet} (q : C.Charge) (f : C.Arr) :
    q f.im + q f.ker = q f.src.full := by
  have hm := q.map f (le_rfl : f.src.full ≤ f.src.full)
  rw [inf_of_le_right f.ker_le_full] at hm
  exact hm

private lemma charge_obj_sub {C : Sheet} [C.Reg] (q : C.Charge) {A : C.Ob} {U : C.Cut}
    (hu : U ≤ A.full) : q.obj (A.sub U) = q U := by
  have hi := ob_incl_mono A U
  have h1 := arr_add_ker_charge q (A.incl U)
  have hker : (A.incl U).ker = ⊥ := hi
  rw [hker, q.zero, add_zero, ob_incl_im, inf_of_le_left hu] at h1
  exact h1.symm

private lemma charge_obj_quot {C : Sheet} [C.Coker] (q : C.Charge) {A : C.Ob} {U : C.Cut}
    (hu : U ≤ A.full) : q.obj (A.quot U) = q.obj A - q U := by
  have he := ob_proj_epi A U
  have h1 := arr_add_ker_charge q (A.proj U)
  rw [ob_proj_src, ob_proj_ker, inf_of_le_left hu] at h1
  have him : (A.proj U).im = (A.quot U).full := he
  rw [him] at h1
  change q (A.quot U).full = q A.full - q U
  linarith

private lemma charge_obj_zero {C : Sheet} (q : C.Charge) : q.obj 0 = 0 := by
  change q (0 : C.Ob).full = 0
  have : (0 : C.Ob).full = ⊥ := by
    apply Cut.sg_injective; ext x
    exact ⟨fun h => by change x ∈ C.fiber C.zero at h; rw [C.fiber_zero] at h; exact h,
      by rintro rfl; exact (0 : C.Ob).full.sg.zero_mem⟩
  rw [this]; exact q.zero

private lemma charge_obj_plus {C : Sheet} (q : C.Charge) (A B : C.Ob) :
    q.obj (HasPlus.plus A B) = q.obj A + q.obj B := by
  have h1 := arr_add_ker_charge q (A.fst B)
  have hker : (A.fst B).ker = (A.inr B).im := by
    apply Cut.sg_injective; ext z
    constructor
    · rintro ⟨hz, hfz⟩
      refine ⟨C.snd A B z, C.tgt_rule (C.snd_rule A B) z, ?_⟩
      have hp := (C.pair_fst_snd A B z).trans (C.pr_self (HasPlus.plus A B) hz)
      have h0 : C.inl A B (C.fst A B z) = 0 := by
        change C.fst A B z = 0 at hfz; rw [hfz, map_zero]
      rw [h0, zero_add] at hp; exact hp
    · rintro ⟨b, _, rfl⟩
      exact ⟨C.tgt_rule (C.inr_rule A B) b, by have := C.fst_pair A B 0 b; simp at this ⊢⟩
  have him : (A.fst B).im = A.full := by
    apply Cut.sg_injective; ext a
    constructor
    · rintro ⟨z, _, rfl⟩; exact C.tgt_rule (C.fst_rule A B) z
    · intro ha
      refine ⟨C.inl A B a, C.tgt_rule (C.inl_rule A B) a, ?_⟩
      have := C.fst_pair A B a 0; simp only [map_zero, add_zero] at this
      exact this.trans (C.pr_self A ha)
  have hbm : q (A.inr B).im = q.obj B := by
    have h2 := arr_add_ker_charge q (A.inr B)
    have hkr : (A.inr B).ker = ⊥ := by
      apply Cut.sg_injective; ext b
      constructor
      · rintro ⟨hb, hz⟩
        have := C.snd_pair A B 0 b; simp only [map_zero, zero_add] at this
        have hs : C.snd A B (C.inr A B b) = 0 := by
          change C.inr A B b = 0 at hz; rw [hz, map_zero]
        rw [hs] at this; exact (C.pr_self B hb).symm.trans this.symm
      · rintro rfl; exact ⟨B.full.sg.zero_mem, map_zero _⟩
    rw [hkr, q.zero, add_zero] at h2; exact h2
  rw [hker, him, hbm] at h1
  exact h1.symm

structure ChargeBalanced {C : Sheet} (q : C.Charge) (A : C.Ob) : Prop where
  obj : q.obj A = 0
  le {U : C.Cut} : U ≤ A.full → q U ≤ 0

instance instWideChargeBalanced {C : Sheet} [C.Ab] (q : C.Charge) :
    Wide (ChargeBalanced q) where
  zero := ⟨charge_obj_zero q, fun h => by
    have hz : (0 : C.Ob).full = ⊥ := by
      apply Cut.sg_injective; ext x
      exact ⟨fun hx => by change x ∈ C.fiber C.zero at hx; rw [C.fiber_zero] at hx; exact hx,
        by rintro rfl; exact (0 : C.Ob).full.sg.zero_mem⟩
    rw [hz] at h
    rw [le_antisymm h bot_le, q.zero]⟩
  plus {A B} hA hB := by
    refine ⟨by rw [charge_obj_plus, hA.obj, hB.obj, add_zero], fun {U} hu => ?_⟩
    have hm := q.map (A.fst B) hu
    have hk : U ⊓ (A.fst B).ker = (A.inr B).map ((A.inr B).comap U) := by
      apply Cut.sg_injective; ext z
      constructor
      · rintro ⟨hzU, hzF, hfz⟩
        have hp := (C.pair_fst_snd A B z).trans (C.pr_self (HasPlus.plus A B) hzF)
        have h0 : C.inl A B (C.fst A B z) = 0 := by
          change C.fst A B z = 0 at hfz; rw [hfz, map_zero]
        rw [h0, zero_add] at hp
        exact ⟨C.snd A B z, ⟨C.tgt_rule (C.snd_rule A B) z, by
          change C.inr A B (C.snd A B z) ∈ U; rwa [hp]⟩, hp⟩
      · rintro ⟨b, ⟨_, hbu⟩, rfl⟩
        exact ⟨hbu, C.tgt_rule (C.inr_rule A B) b, by have := C.fst_pair A B 0 b; simp at this ⊢⟩
    have hmap : q ((A.inr B).map ((A.inr B).comap U)) = q ((A.inr B).comap U) := by
      have h2 := q.map (A.inr B) ((A.inr B).comap_le_full U)
      have hkr : (A.inr B).comap U ⊓ (A.inr B).ker = ⊥ := by
        apply Cut.sg_injective; ext b
        constructor
        · rintro ⟨_, hb, hz⟩
          have := C.snd_pair A B 0 b; simp only [map_zero, zero_add] at this
          have hs : C.snd A B (C.inr A B b) = 0 := by
            change C.inr A B b = 0 at hz; rw [hz, map_zero]
          rw [hs] at this; exact (C.pr_self B hb).symm.trans this.symm
        · rintro rfl; exact ⟨((A.inr B).comap U).sg.zero_mem, B.full.sg.zero_mem, map_zero _⟩
      rw [hkr, q.zero, add_zero] at h2; exact h2
    rw [hk, hmap] at hm
    rw [← hm]
    exact add_nonpos (hA.le ((A.fst B).map_le_full U)) (hB.le ((A.inr B).comap_le_full U))
  kernel f hS hT := by
    have p := arr_add_ker_charge q f
    change q f.im + q f.ker = q.obj f.src at p
    rw [hS.obj] at p
    have hker : q f.ker = 0 := by linarith [hS.le f.ker_le_full, hT.le f.im_le_full]
    refine ⟨(charge_obj_sub q f.ker_le_full).trans hker, fun {U} hu => ?_⟩
    have hi := ob_incl_mono f.src f.ker
    have hm := q.map (f.src.incl f.ker) hu
    have hk : U ⊓ (f.src.incl f.ker).ker = ⊥ := by
      rw [show (f.src.incl f.ker).ker = ⊥ from hi, inf_bot_eq]
    rw [hk, q.zero, add_zero] at hm
    rw [← hm]
    exact hS.le (((f.src.incl f.ker).map_le_full U).trans_eq (congrArg Ob.full (ob_incl_tgt f.src f.ker)))
  cokernel f hS hT := by
    have p := arr_add_ker_charge q f
    change q f.im + q f.ker = q.obj f.src at p
    rw [hS.obj] at p
    have him : q f.im = 0 := by linarith [hS.le f.ker_le_full, hT.le f.im_le_full]
    refine ⟨by rw [charge_obj_quot q f.im_le_full, hT.obj, him, sub_zero], fun {U} hu => ?_⟩
    have hq := q.map (f.tgt.proj f.im) ((f.tgt.proj f.im).comap_le_full U)
    have him_eq : (f.tgt.proj f.im).map ((f.tgt.proj f.im).comap U) = U := by
      rw [arr_map_comap, show (f.tgt.proj f.im).im = (f.tgt.quot f.im).full from ob_proj_epi f.tgt f.im,
        inf_of_le_right hu]
    have hker_eq : (f.tgt.proj f.im).comap U ⊓ (f.tgt.proj f.im).ker = f.im := by
      rw [ob_proj_ker, inf_of_le_left f.im_le_full]
      apply inf_of_le_right
      intro y hy
      have hz : (f.tgt.proj f.im) y = 0 := (show y ∈ (f.tgt.proj f.im).ker by
        rw [ob_proj_ker, inf_of_le_left f.im_le_full]; exact hy).2
      refine ⟨by rw [ob_proj_src]; exact f.im_le_full hy, ?_⟩
      change (f.tgt.proj f.im) y ∈ U; rw [hz]; exact U.sg.zero_mem
    rw [him_eq, hker_eq, him, add_zero] at hq
    rw [hq]
    exact hT.le (((f.tgt.proj f.im).comap_le_full U).trans_eq (congrArg Ob.full (ob_proj_src f.tgt f.im)))

private def scoreQ (W : Coh) (t : ℝ) : W.C.Charge where
  eval U := W.charge U - t * pullCharge W.η (Length.charge W.G) U
  zero := by rw [W.charge.zero, (pullCharge W.η (Length.charge W.G)).zero, mul_zero, sub_self]
  val U V := by
    have hv := (pullCharge W.η (Length.charge W.G)).val U V
    have hw := W.charge.val U V
    linear_combination hw - t * hv
  map f U h := by
    have hm := (pullCharge W.η (Length.charge W.G)).map f h
    have hw := W.charge.map f h
    linear_combination hw - t * hm

private lemma map_cut_eq_cut_map {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    (f : C.Arr) {U : C.Cut} (hu : U ≤ f.src.full) :
    Map.PP.cut (F := F) (f.map U) = (F.arr f).map (Map.PP.cut (F := F) U) :=
  pp_cut_map F f hu

private lemma map_cut_comap {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    (f : C.Arr) {V : C.Cut} (hv : V ≤ f.tgt.full) :
    Map.PP.cut (F := F) (f.comap V) = (F.arr f).comap (Map.PP.cut (F := F) V) :=
  pp_cut_comap F f hv

private lemma map_cut_im {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    Map.PP.cut (F := F) f.im = (F.arr f).im :=
  pp_cut_im F f

private lemma map_cut_ker {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    Map.PP.cut (F := F) f.ker = (F.arr f).ker :=
  pp_cut_ker F f

private lemma coh_r_sub (W : Coh) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    W.r (A.sub U) = len (Map.PP.cut (F := W.η) U) := by
  have hm : (W.η.arr (A.incl U)).Mono := by
    rw [Arr.Mono, ← map_cut_ker W.η, show (A.incl U).ker = ⊥ from ob_incl_mono A U, pp_cut_bot W.η]
  have heq : len (W.η.arr (A.incl U)).im = len (W.η.arr (A.incl U)).src.full := by
    have h1 := (Length.charge W.G).map (W.η.arr (A.incl U)) le_rfl
    have h2 : (W.η.arr (A.incl U)).ker = ⊥ := hm
    rw [h2, inf_bot_eq, (Length.charge W.G).zero, add_zero] at h1
    exact h1
  rw [← map_cut_im W.η, ob_incl_im, inf_of_le_left hu] at heq
  rw [W.η.src_arr] at heq
  exact heq.symm

private lemma coh_charge_pos (W : Coh) {A : W.C.Ob} {U : W.C.Cut}
    (hu : U ≤ A.full) (he : Map.PP.cut (F := W.η) U = ⊥) (hne : U ≠ ⊥) : 0 < W.charge U := by
  have hsub : W.d (A.sub U) = W.charge U := charge_obj_sub W.charge hu
  rw [← hsub]
  apply W.tor_pos (by change W.r (A.sub U) = 0; rw [coh_r_sub W hu, he, Cut.len_bot])
  intro hbot
  apply hne
  have him : (A.incl U).map (A.sub U).full = (A.incl U).im := rfl
  rw [hbot] at him
  have hmb : (A.incl U).map ⊥ = ⊥ := by
    apply Cut.sg_injective; ext y
    exact ⟨by rintro ⟨x, rfl, rfl⟩; exact map_zero _, by rintro rfl; exact ⟨0, rfl, map_zero _⟩⟩
  rw [hmb, ob_incl_im, inf_of_le_left hu] at him
  exact him.symm

private lemma coh_charge_lt (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (hUV : U < V) (hV : V ≤ A.full) (he : Map.PP.cut (F := W.η) U = Map.PP.cut (F := W.η) V) :
    W.charge U < W.charge V := by
  have hU : U ≤ A.full := hUV.le.trans hV
  have hne : (A.proj U).map V ≠ ⊥ := by
    intro h0
    apply hUV.not_ge
    intro x hxV
    have hxU : (A.proj U) x ∈ (A.proj U).map V := ⟨x, hxV, rfl⟩
    rw [h0] at hxU
    have hxker : x ∈ (A.proj U).ker := ⟨by rw [ob_proj_src]; exact hV hxV, hxU⟩
    rw [ob_proj_ker, inf_of_le_left hU] at hxker
    exact hxker
  have heq : Map.PP.cut (F := W.η) ((A.proj U).map V) = ⊥ := by
    rw [map_cut_eq_cut_map W.η (A.proj U) (by rw [ob_proj_src]; exact hV), ← he,
      ← map_cut_eq_cut_map W.η (A.proj U) (by rw [ob_proj_src]; exact hU)]
    have hm : (A.proj U).map U = ⊥ := by
      apply Cut.sg_injective; ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (show x ∈ (A.proj U).ker by rw [ob_proj_ker, inf_of_le_left hU]; exact hx).2
      · rintro rfl; exact ⟨0, U.sg.zero_mem, map_zero _⟩
    rw [hm, pp_cut_bot W.η]
  have hpos := coh_charge_pos W ((A.proj U).map_le_full V) heq hne
  have hm := W.charge.map (U := V) (A.proj U) (by rw [ob_proj_src]; exact hV)
  have hker : (A.proj U).ker = U := by rw [ob_proj_ker, inf_of_le_left hU]
  rw [hker, inf_of_le_right hUV.le] at hm
  linarith

private lemma coh_charge_le (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (hUV : U ≤ V) (hV : V ≤ A.full) (he : Map.PP.cut (F := W.η) U = Map.PP.cut (F := W.η) V) :
    W.charge U ≤ W.charge V :=
  hUV.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (coh_charge_lt W h hV he).le)

private lemma coh_saturated_le_iff (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (h : W.Saturated A U) (hv : V ≤ A.full) :
    V ≤ U ↔ Map.PP.cut (F := W.η) V ≤ Map.PP.cut (F := W.η) U := by
  constructor
  · exact fun k => pp_cut_mono W.η k
  · intro e
    have hmap : Map.PP.cut (F := W.η) ((A.proj U).map V) = ⊥ := by
      rw [map_cut_eq_cut_map W.η (A.proj U) (by rw [ob_proj_src]; exact hv), ← le_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      have hk : x ∈ (W.η.arr (A.proj U)).ker := by
        rw [← map_cut_ker W.η, ob_proj_ker, inf_of_le_left h.le]
        exact e hx
      exact hk.2
    have hbot : (A.proj U).map V = ⊥ :=
      (W.bundle_iff (A.quot U)).mp h.bundle ((A.proj U).map_le_full V) hmap
    intro x hxV
    have hmem : (A.proj U) x ∈ (A.proj U).map V := ⟨x, hxV, rfl⟩
    rw [hbot] at hmem
    have hker : x ∈ (A.proj U).ker := ⟨by rw [ob_proj_src]; exact hv hxV, hmem⟩
    rw [ob_proj_ker, inf_of_le_left h.le] at hker
    exact hker

private lemma coh_saturated_comap (W : Coh) {A B : W.C.Ob} {f : W.C.Arr} {V : W.C.Cut}
    (h : W.Saturated B V) (hf : Arr.On f A B) : W.Saturated A (f.comap V) := by
  have hle : f.comap V ≤ A.full := hf.src ▸ f.comap_le_full V
  refine ⟨hle, (W.bundle_iff _).mpr ?_⟩
  intro Z hZ heZ
  have hPle : (A.proj (f.comap V)).comap Z ≤ A.full := by
    have hp := (A.proj (f.comap V)).comap_le_full Z
    rw [ob_proj_src] at hp; exact hp
  have heP : Map.PP.cut (F := W.η) ((A.proj (f.comap V)).comap Z) ≤ Map.PP.cut (F := W.η) (f.comap V) := by
    have hz : Z ≤ (A.proj (f.comap V)).tgt.full := hZ
    change Map.PP.cut (F := W.η) Z = ⊥ at heZ
    rw [map_cut_comap W.η (A.proj (f.comap V)) hz, heZ]
    have hker : (W.η.arr (A.proj (f.comap V))).ker = Map.PP.cut (F := W.η) (f.comap V) := by
      rw [← map_cut_ker W.η, ob_proj_ker, inf_of_le_left hle]
    intro x hx; exact hker ▸ ⟨hx.1, hx.2⟩
  have hmap_le : Map.PP.cut (F := W.η) (f.map ((A.proj (f.comap V)).comap Z)) ≤ Map.PP.cut (F := W.η) V := by
    rw [map_cut_eq_cut_map W.η f (by rw [hf.src]; exact hPle)]
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Map.PP.cut (F := W.η) (f.comap V) := heP hx
    rw [map_cut_comap W.η f (hf.tgt ▸ h.le)] at hx'
    exact hx'.2
  have hsub : f.map ((A.proj (f.comap V)).comap Z) ≤ V :=
    (coh_saturated_le_iff W h (hf.tgt ▸ f.map_le_full _)).mpr hmap_le
  have hsub' : (A.proj (f.comap V)).comap Z ≤ f.comap V :=
    fun x hx => ⟨hf.src ▸ hPle hx, hsub ⟨x, hx, rfl⟩⟩
  apply Cut.sg_injective; ext z
  constructor
  · intro hz
    have hsurj : z ∈ (A.proj (f.comap V)).im := by
      rw [show (A.proj (f.comap V)).im = (A.quot (f.comap V)).full from ob_proj_epi A _]
      exact hZ hz
    obtain ⟨x, hx, rfl⟩ := hsurj
    exact (show x ∈ (A.proj (f.comap V)).ker by
      rw [ob_proj_ker, inf_of_le_left hle]; exact hsub' ⟨hx, hz⟩).2
  · rintro rfl; exact Z.sg.zero_mem

private lemma coh_exists_saturated (W : Coh) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ Map.PP.cut (F := W.η) V = Map.PP.cut (F := W.η) U := by
  obtain ⟨T, hT, hTe, hTb⟩ := W.exists_torsion (A.quot U)
  refine ⟨(A.proj U).comap T, coh_saturated_comap W ⟨hT, hTb⟩ ⟨ob_proj_src A U, rfl⟩, ?_⟩
  rw [map_cut_comap W.η (A.proj U) (show T ≤ (A.proj U).tgt.full from hT),
    show Map.PP.cut (F := W.η) T = ⊥ from hTe]
  have hker : (W.η.arr (A.proj U)).ker = Map.PP.cut (F := W.η) U := by
    rw [← map_cut_ker W.η, ob_proj_ker, inf_of_le_left hu]
  exact hker

private lemma coh_sat_of_cut (W : Coh) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    W.Saturated A (W.sat A (Map.PP.cut (F := W.η) U)) ∧ Map.PP.cut (F := W.η) (W.sat A (Map.PP.cut (F := W.η) U)) = Map.PP.cut (F := W.η) U :=
  Classical.epsilon_spec (coh_exists_saturated W hu)

private lemma coh_charge_le_deg (W : Coh) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    W.charge U ≤ W.deg A (Map.PP.cut (F := W.η) U) := by
  obtain ⟨hs, he⟩ := coh_sat_of_cut W hu
  exact coh_charge_le W ((coh_saturated_le_iff W hs hu).mpr he.ge) hs.le he.symm

private lemma semi_iff_balanced (W : Coh) (t : ℝ) (A : W.C.Ob) :
    W.Semi A t ↔ ChargeBalanced (scoreQ W t) A := by
  have hobj : (scoreQ W t).obj A = W.d A - t * W.r A := by
    change W.charge A.full - t * pullCharge W.η (Length.charge W.G) A.full = W.d A - t * W.r A
    rw [pullCharge_apply W.η (Length.charge W.G) (le_rfl : A.full ≤ A.full), pp_cut_full W.η A]; rfl
  constructor
  · intro h
    refine ⟨by rw [hobj, h.eq, sub_self], fun {U} hu => ?_⟩
    change W.charge U - t * pullCharge W.η (Length.charge W.G) U ≤ 0
    rw [pullCharge_apply W.η (Length.charge W.G) hu]
    have hr : W.Reg A (Map.PP.cut (F := W.η) U) :=
      ⟨⟨h.bundle, (pp_cut_mono W.η hu).trans_eq (pp_cut_full W.η A)⟩, U, hu, rfl⟩
    have h1 : W.charge.eval U ≤ W.deg A (Map.PP.cut (F := W.η) U) := coh_charge_le_deg W hu
    have h2 : W.deg A (Map.PP.cut (F := W.η) U) ≤ t * (Length.charge W.G).eval (Map.PP.cut (F := W.η) U) := h.le hr
    linarith
  · intro h
    have he : W.d A = t * W.r A := by linarith [hobj, h.obj]
    refine ⟨(W.bundle_iff A).mpr ?_, he, ?_⟩
    · intro U hu u
      have z : W.charge U - t * pullCharge W.η (Length.charge W.G) U ≤ 0 := h.le hu
      rw [pullCharge_apply W.η (Length.charge W.G) hu,
        show Map.PP.cut (F := W.η) U = ⊥ from u, (Length.charge W.G).zero, mul_zero, sub_zero] at z
      by_contra hne
      linarith [coh_charge_pos W hu u hne]
    · intro X hx
      obtain ⟨U, hu, rfl⟩ := hx.lift
      obtain ⟨hs, hse⟩ := coh_sat_of_cut W hu
      have hle : W.charge (W.sat A (Map.PP.cut (F := W.η) U)) -
          t * pullCharge W.η (Length.charge W.G) (W.sat A (Map.PP.cut (F := W.η) U)) ≤ 0 :=
        h.le hs.le
      rw [pullCharge_apply W.η (Length.charge W.G) hs.le, hse] at hle
      change W.charge.eval (W.sat A (Map.PP.cut (F := W.η) U)) ≤
        t * (Length.charge W.G).eval (Map.PP.cut (F := W.η) U)
      linarith

instance instWideSemi (W : Coh) (t : ℝ) : Wide (fun A => W.Semi A t) := by
  have e : (fun A => W.Semi A t) = ChargeBalanced (scoreQ W t) :=
    funext fun _ => propext (semi_iff_balanced W t _)
  rw [e]
  infer_instance

instance instWideNeutral (W : Coh) : Wide W.Neutral := instWideSemi W 0

lemma neutral_of_iso {W : Coh} {A B : W.C.Ob} {f : W.C.Arr}
    (hon : Arr.On f A B) (hiso : f.Iso) (h : W.Neutral A) : W.Neutral B := by
  have hcb : ChargeBalanced (scoreQ W 0) A := (semi_iff_balanced W 0 A).mp h
  refine (semi_iff_balanced W 0 B).mpr ?_
  have hmap : ∀ {U : W.C.Cut}, U ≤ A.full → (scoreQ W 0) (f.map U) = (scoreQ W 0) U := fun {U} hu => by
    have hq := (scoreQ W 0).map f (show U ≤ f.src.full by rw [hon.src]; exact hu)
    have hk : U ⊓ f.ker = ⊥ := le_bot_iff.mp (inf_le_right.trans_eq hiso.1)
    rw [hk, (scoreQ W 0).zero, add_zero] at hq
    exact hq
  have him : f.map A.full = B.full := by
    have hi : f.im = B.full := hiso.2.trans (congrArg Ob.full hon.tgt)
    change f.map f.src.full = B.full at hi
    rwa [hon.src] at hi
  refine ⟨by change (scoreQ W 0) B.full = 0; rw [← him, hmap le_rfl]; exact hcb.obj, fun {V} hv => ?_⟩
  have hmc : f.map (f.comap V) = V := by
    apply Cut.sg_injective; ext y
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      have himB : f.im = B.full := hiso.2.trans (congrArg Ob.full hon.tgt)
      have hyi : y ∈ f.im := by rw [himB]; exact hv hy
      rcases hyi with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [← hmc, hmap (by rw [← hon.src]; exact f.comap_le_full V)]
  exact hcb.le (by rw [← hon.src]; exact f.comap_le_full V)

instance instWideTagNeutral (W : Coh) [W.Strict] : WideTag W.Neutral where
  tag h r := neutral_of_iso (Tag.enter_on _ r) (Tag.enter_iso _ r) h

instance instTagNarrow {C : Sheet} [C.Ab] [C.Tensor] [C.Tag] {P : C.Ob → Prop}
    [Wide P] [WideTensor P] [WideTag P] : (narrowSheet C P).Tag where
  tagged X r := ⟨X.1.tag r, WideTag.tag X.2 r⟩
  enter X r := Narrow.narrowArr (Tag.enter X.1 r)
    (by rw [(Tag.enter_on X.1 r).src]; exact X.2)
    (by rw [(Tag.enter_on X.1 r).tgt]; exact WideTag.tag X.2 r)
  enter_on X r := ⟨Subtype.ext (Tag.enter_on X.1 r).src, Subtype.ext (Tag.enter_on X.1 r).tgt⟩
  enter_iso X r := ⟨Narrow.widenCut_inj (Tag.enter_iso X.1 r).1,
                    Narrow.widenCut_inj (Tag.enter_iso X.1 r).2⟩
  apart X Y _ _ h := Narrow.widenArr_inj (Tag.apart X.1 Y.1 h)

/-! ## 3. Complete neutral-bundle sheet `cohN` & `cohNuEta` -/

abbrev cohN (W : Coh) : Sheet := Coh.NWith W
abbrev cohNIncl (W : Coh) : (cohN W).Map W.C := Coh.NInclWith W
abbrev cohNuEta (W : Coh) : (cohN W).Map W.G := Coh.nuEtaWith W

private lemma bundle_fullOn (W : Coh) [W.Metric] {A : W.C.Ob} (hA : W.Bundle A) :
    (W.D A).FullOn (W.η.ob A).full := by
  have : W.G.Complete := Coh.Metric.complete
  have hlaw : (W.D A).Law := {
    sup := fun hx hy => by
      obtain ⟨U, hu, rfl⟩ := hx.lift; obtain ⟨V, hv, rfl⟩ := hy.lift
      exact ⟨⟨hA, sup_le hx.le hy.le⟩, U ⊔ V, sup_le hu hv, pp_cut_sup W.η U V⟩
    inf := fun hx hy => by
      obtain ⟨U, hu, rfl⟩ := hx.lift; obtain ⟨V, hv, rfl⟩ := hy.lift
      exact ⟨⟨hA, inf_le_left.trans hx.le⟩, U ⊓ V, inf_le_left.trans hu,
        pp_cut_inf W.η hu hv⟩
    bot := ⟨⟨hA, bot_le⟩, ⊥, bot_le, pp_cut_bot W.η⟩
    deg_bot := by
      have h1 := coh_sat_of_cut W (bot_le : (⊥ : W.C.Cut) ≤ A.full)
      rw [pp_cut_bot W.η] at h1
      have hs : W.sat A ⊥ = ⊥ := (W.bundle_iff A).mp hA h1.1.le h1.2
      change W.charge (W.sat A ⊥) = 0; rw [hs, W.charge.zero]
    supermod := fun hx hy => by
      obtain ⟨U, hu, rfl⟩ := hx.lift; obtain ⟨V, hv, rfl⟩ := hy.lift
      obtain ⟨hsu, heu⟩ := coh_sat_of_cut W hu
      obtain ⟨hsv, hev⟩ := coh_sat_of_cut W hv
      have hinf : W.sat A (Map.PP.cut (F := W.η) U ⊓ Map.PP.cut (F := W.η) V) =
          W.sat A (Map.PP.cut (F := W.η) U) ⊓ W.sat A (Map.PP.cut (F := W.η) V) := by
        have hle : W.sat A (Map.PP.cut (F := W.η) U) ⊓ W.sat A (Map.PP.cut (F := W.η) V) ≤ A.full :=
          inf_le_left.trans hsu.le
        have hi : W.Saturated A (W.sat A (Map.PP.cut (F := W.η) U) ⊓ W.sat A (Map.PP.cut (F := W.η) V)) := by
          refine ⟨hle, (W.bundle_iff _).mpr ?_⟩
          intro Z hZ heZ
          let S := W.sat A (Map.PP.cut (F := W.η) U) ⊓ W.sat A (Map.PP.cut (F := W.η) V)
          let hP := (A.proj S).comap Z
          have hPle : hP ≤ A.full := by
            have hp := (A.proj S).comap_le_full Z; rw [ob_proj_src] at hp; exact hp
          have heP : Map.PP.cut (F := W.η) hP ≤ Map.PP.cut (F := W.η) S := by
            change Map.PP.cut (F := W.η) ((A.proj S).comap Z) ≤ Map.PP.cut (F := W.η) S
            rw [map_cut_comap W.η (A.proj S) (show Z ≤ (A.proj S).tgt.full from hZ),
              show Map.PP.cut (F := W.η) Z = ⊥ from heZ]
            have hker : (W.η.arr (A.proj S)).ker = Map.PP.cut (F := W.η) S := by
              rw [← map_cut_ker W.η, ob_proj_ker, inf_of_le_left hle]
            exact fun _ hx => hker ▸ ⟨hx.1, hx.2⟩
          have h1 : hP ≤ W.sat A (Map.PP.cut (F := W.η) U) :=
            (coh_saturated_le_iff W hsu hPle).mpr (heP.trans (pp_cut_mono W.η inf_le_left))
          have h2 : hP ≤ W.sat A (Map.PP.cut (F := W.η) V) :=
            (coh_saturated_le_iff W hsv hPle).mpr (heP.trans (pp_cut_mono W.η inf_le_right))
          apply Cut.sg_injective; ext z
          constructor
          · intro hz
            obtain ⟨x, hx, rfl⟩ : z ∈ (A.proj S).im := by
              rw [show (A.proj S).im = (A.quot S).full from ob_proj_epi A S]; exact hZ hz
            exact (show x ∈ (A.proj S).ker by
              rw [ob_proj_ker, inf_of_le_left hle]; exact ⟨h1 ⟨hx, hz⟩, h2 ⟨hx, hz⟩⟩).2
          · rintro rfl; exact Z.sg.zero_mem
        have hce : Map.PP.cut (F := W.η) (W.sat A (Map.PP.cut (F := W.η) U) ⊓ W.sat A (Map.PP.cut (F := W.η) V)) =
            Map.PP.cut (F := W.η) U ⊓ Map.PP.cut (F := W.η) V := by
          rw [pp_cut_inf W.η hsu.le hsv.le, heu, hev]
        have hsi := coh_sat_of_cut W hle
        rw [hce] at hsi
        exact le_antisymm
          ((coh_saturated_le_iff W hi hsi.1.le).mpr (by rw [hsi.2, hce]))
          ((coh_saturated_le_iff W hsi.1 hle).mpr (by rw [hsi.2, hce]))
      change W.charge (W.sat A (Map.PP.cut (F := W.η) U)) + W.charge (W.sat A (Map.PP.cut (F := W.η) V)) ≤
        W.charge (W.sat A (Map.PP.cut (F := W.η) U ⊓ Map.PP.cut (F := W.η) V)) +
        W.charge (W.sat A (Map.PP.cut (F := W.η) U ⊔ Map.PP.cut (F := W.η) V))
      rw [hinf, ← W.charge.val]
      have hsup : Map.PP.cut (F := W.η) (W.sat A (Map.PP.cut (F := W.η) U) ⊔ W.sat A (Map.PP.cut (F := W.η) V)) =
          Map.PP.cut (F := W.η) U ⊔ Map.PP.cut (F := W.η) V := by
        rw [pp_cut_sup W.η, heu, hev]
      have hle_sup := coh_charge_le_deg W (sup_le hsu.le hsv.le)
      rw [hsup] at hle_sup
      exact add_le_add le_rfl hle_sup
  }
  exact {
    toGood := { toLaw := hlaw, closed := Coh.Metric.closed hA, bdd := Coh.Metric.bdd hA,
                host := ⟨(W.η.ob A).full, fun _ hx => hx.le⟩ }
    top := ⟨⟨hA, le_rfl⟩, A.full, le_rfl, pp_cut_full W.η A⟩
    le := fun hx => hx.le
  }

private lemma neutral_slope_upper (W : Coh) [W.Metric] {A : W.C.Ob} (hA : W.Neutral A) :
    (W.slope A).Upper 0 := by
  have : W.G.Complete := Coh.Metric.complete
  have hfull := bundle_fullOn W hA.bundle
  obtain ⟨hcall, _, _⟩ := deg_fullOn_slope hfull
  rw [sLaw_upper_iff, show (W.slope A).call 0 = (W.D A).H 0 from congrFun hcall 0]
  have hne : Set.Nonempty ((fun x => (W.D A).score 0 x) '' {x | (W.D A).Reg x}) :=
    ⟨_, _, hfull.bot, rfl⟩
  have hbdd : BddAbove ((fun x => (W.D A).score 0 x) '' {x | (W.D A).Reg x}) := by
    obtain ⟨c, hc⟩ := Coh.Metric.bdd hA.bundle
    exact ⟨c, by rintro _ ⟨x, hx, rfl⟩; simpa [Deg.score] using hc hx⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨_, hfull.bot, by simp [Deg.score, hfull.deg_bot]⟩)
  rintro _ ⟨x, hx, rfl⟩
  simpa [Deg.score] using hA.le hx

private lemma neutral_slope_eq (W : Coh) [W.Metric] {A : W.C.Ob} (hA : W.Neutral A) :
    W.slope A = (1 : SLaw).scale (W.r A) := by
  have : W.G.Complete := Coh.Metric.complete
  have hu : (W.slope A).Upper 0 := neutral_slope_upper W hA
  have hsat_full : W.sat A (W.η.ob A).full = A.full := by
    have h1 := coh_sat_of_cut W (le_rfl : A.full ≤ A.full)
    rw [pp_cut_full W.η A] at h1
    exact le_antisymm h1.1.le ((coh_saturated_le_iff W h1.1 le_rfl).mpr (by rw [pp_cut_full W.η A, h1.2]))
  have hfull := bundle_fullOn W hA.bundle
  obtain ⟨hcall, hmass, hmom0⟩ := deg_fullOn_slope hfull
  have hmom : (W.slope A).moment = 0 := by
    change (W.slope A).moment = W.charge (W.sat A (W.η.ob A).full) at hmom0
    rw [hsat_full] at hmom0; exact hmom0.trans hA.eq
  have hl : (W.slope A).Lower 0 := by
    rw [sLaw_lower_iff]
    have hp := sLaw_parity (W.slope A) 0
    rw [(sLaw_upper_iff _ 0).mp hu, hmom] at hp; linarith
  apply sLaw_call_ext; intro s
  change (W.slope A).call s = (SLaw.scale 1 (W.η.ob A).rk).call s
  rw [sLaw_call_scale 1 (W.η.ob A).rk_nonneg,
    show SLaw.call 1 s = max (0 - s) 0 from by unfold SLaw.call; rw [SLaw.μ_one, integral_dirac]]
  rcases le_total 0 s with hs | hs
  · have h0 : (W.slope A).call s = 0 :=
      (sLaw_upper_iff _ s).mp (hu.mono fun _ hx => hx.trans hs)
    rw [h0, max_eq_right (sub_nonpos.mpr hs), mul_zero]
  · have hp := sLaw_parity (W.slope A) s
    have hput0 : (W.slope A).put s = 0 :=
      (sLaw_lower_iff _ s).mp (hl.mono fun _ hx => hs.trans hx)
    change (W.slope A).mass = (W.η.ob A).rk at hmass
    rw [hput0, hmom, hmass, sub_zero, zero_sub] at hp
    rw [hp, max_eq_left (by linarith)]; ring

instance instWideTensorNeutral (W : Coh) [W.Metric] [W.TensorCompat] :
    WideTensor W.Neutral where
  one := by
    have : W.G.Complete := Coh.Metric.complete
    have hb : W.Bundle 1 := W.bundle_one
    have hsat_full : W.sat 1 (W.η.ob 1).full = (1 : W.C.Ob).full := by
      have h1 := coh_sat_of_cut W (le_rfl : (1 : W.C.Ob).full ≤ (1 : W.C.Ob).full)
      rw [pp_cut_full W.η 1] at h1
      exact le_antisymm h1.1.le ((coh_saturated_le_iff W h1.1 le_rfl).mpr (by rw [pp_cut_full W.η 1, h1.2]))
    have hfull := bundle_fullOn W hb
    obtain ⟨hcall, _, hmom0⟩ := deg_fullOn_slope hfull
    have hmom : (W.slope 1).moment = W.d 1 := by
      change (W.slope 1).moment = W.charge (W.sat 1 (W.η.ob 1).full) at hmom0
      rw [hsat_full] at hmom0; exact hmom0
    have hsemi_iff : W.Semi 1 0 ↔ (W.slope 1).Lower 0 ∧ (W.slope 1).Upper 0 := by
      constructor
      · intro hs
        have heq := neutral_slope_eq W hs
        rw [heq, sLaw_lower_iff, sLaw_upper_iff]
        change (SLaw.scale 1 (W.η.ob 1).rk).put 0 = 0 ∧ (SLaw.scale 1 (W.η.ob 1).rk).call 0 = 0
        rw [sLaw_put_scale 1 (W.η.ob 1).rk_nonneg, sLaw_call_scale 1 (W.η.ob 1).rk_nonneg]
        simp [SLaw.call, SLaw.put, SLaw.μ_one]
      · rintro ⟨hl, hu⟩
        have hd : W.d 1 = 0 := by
          have hp := sLaw_parity (W.slope 1) 0
          rw [(sLaw_upper_iff _ 0).mp hu, (sLaw_lower_iff _ 0).mp hl, hmom] at hp; linarith
        refine ⟨hb, by rw [hd, zero_mul], fun {X} hX => ?_⟩
        have hcall0 : (W.D 1).H 0 = 0 := (congrFun hcall 0).symm.trans ((sLaw_upper_iff _ 0).mp hu)
        have hbdd : BddAbove ((fun x => (W.D 1).score 0 x) '' {x | (W.D 1).Reg x}) := by
          obtain ⟨c, hc⟩ := Coh.Metric.bdd hb
          exact ⟨c, by rintro _ ⟨x, hx, rfl⟩; simpa [Deg.score] using hc hx⟩
        have := le_csSup hbdd ⟨X, hX, rfl⟩
        change (W.D 1).score 0 X ≤ (W.D 1).H 0 at this
        rw [hcall0] at this; simpa [Deg.score] using this
    rw [Coh.Neutral, hsemi_iff]
    by_cases h : W.slope 1 = 0
    · rw [h, sLaw_lower_iff, sLaw_upper_iff]; simp [SLaw.call, SLaw.put]
    · have he : W.slope 1 = 1 :=
        sLaw_eq_one_of_mul (W.slope 1) (W.slope 1) h (by rw [← W.slope_mul hb hb, mul_one])
      rw [he, sLaw_lower_iff, sLaw_upper_iff]; simp [SLaw.call, SLaw.put, SLaw.μ_one]
  mul {A B} hA hB := by
    have : W.G.Complete := Coh.Metric.complete
    have hb : W.Bundle (A * B) := hA.bundle.mul hB.bundle
    have hsm : W.slope (A * B) = (1 : SLaw).scale (W.r A * W.r B) := by
      rw [W.slope_mul hA.bundle hB.bundle, neutral_slope_eq W hA, neutral_slope_eq W hB,
        SLaw.scale, SLaw.scale, smul_mul_smul_comm, one_mul]
      change ((W.η.ob A).rk.toNNReal * (W.η.ob B).rk.toNNReal) • (1 : SLaw) =
        ((W.η.ob A).rk * (W.η.ob B).rk).toNNReal • (1 : SLaw)
      rw [← Real.toNNReal_mul (W.η.ob A).rk_nonneg]
    have hfull := bundle_fullOn W hb
    obtain ⟨hcall, _, _⟩ := deg_fullOn_slope hfull
    have hcall0 : (W.D (A * B)).H 0 = 0 := by
      rw [← congrFun hcall 0]
      change (W.slope (A * B)).call 0 = 0
      rw [hsm]
      change (SLaw.scale 1 ((W.η.ob A).rk * (W.η.ob B).rk)).call 0 = 0
      rw [sLaw_call_scale 1 (mul_nonneg (W.η.ob A).rk_nonneg (W.η.ob B).rk_nonneg),
        SLaw.call, SLaw.μ_one, integral_dirac]; simp
    refine ⟨hb, by rw [W.d_mul hA.bundle B, hA.eq, hB.eq]; ring, fun {X} hX => ?_⟩
    have hbdd : BddAbove ((fun x => (W.D (A * B)).score 0 x) '' {x | (W.D (A * B)).Reg x}) := by
      obtain ⟨c, hc⟩ := Coh.Metric.bdd hb
      exact ⟨c, by rintro _ ⟨x, hx, rfl⟩; simpa [Deg.score] using hc hx⟩
    have := le_csSup hbdd ⟨X, hX, rfl⟩
    change (W.D (A * B)).score 0 X ≤ (W.D (A * B)).H 0 at this
    rw [hcall0] at this; simpa [Deg.score] using this

instance instCohNRanked (W : Coh) : (cohN W).Ranked where
  strict := by
    intro U V hUV
    by_contra hge
    push Not at hge
    have hsub_eq : ∀ (A : (cohN W).Ob), U ⊓ A.full = V ⊓ A.full := by
      intro A
      have hAU : (U ⊓ A.full : (cohN W).Cut) ≤ A.full := inf_le_right
      have hAV : (V ⊓ A.full : (cohN W).Cut) ≤ A.full := inf_le_right
      have hle : (U ⊓ A.full : (cohN W).Cut) ≤ V ⊓ A.full := inf_le_inf_right _ hUV.le
      have hdiff_le : len (V ⊓ A.full) ≤ len (U ⊓ A.full) := by
        let e : (cohN W).Ob → (cohN W).Cut → ℝ :=
          fun _ X => (Length.charge W.G) (Map.PP.cut (F := cohNuEta W) X)
        have hz : ∀ X, e X ⊥ = 0 := fun _ => by
          change (Length.charge W.G) (Map.PP.cut (F := cohNuEta W) ⊥) = 0
          rw [pp_cut_bot, (Length.charge W.G).zero]
        have hsum_eq : ∑ X ∈ cutSupp V, e X (U ⊓ X.full) = ∑ X ∈ cutSupp V, e X (V ⊓ X.full) := by
          have h1 : len U = ∑ X ∈ cutSupp V, e X (U ⊓ X.full) :=
            fiberSum_subset e hz (cutSupp_mono hUV.le)
          have h2 : len V = ∑ X ∈ cutSupp V, e X (V ⊓ X.full) := rfl
          exact le_antisymm (Finset.sum_le_sum fun X _ => Length.mono (pp_cut_mono (cohNuEta W) (inf_le_inf_right _ hUV.le)))
            (by linarith)
        have hpt := (Finset.sum_eq_sum_iff_of_le (s := cutSupp V) (fun X _ =>
          Length.mono (pp_cut_mono (cohNuEta W) (inf_le_inf_right X.full hUV.le)))).mp hsum_eq
        by_cases hA : A ∈ cutSupp V
        · change pullCharge (cohNuEta W) (Length.charge W.G) (V ⊓ A.full) ≤
            pullCharge (cohNuEta W) (Length.charge W.G) (U ⊓ A.full)
          rw [pullCharge_apply (cohNuEta W) (Length.charge W.G) hAV,
            pullCharge_apply (cohNuEta W) (Length.charge W.G) hAU]
          exact (hpt A hA).ge
        · have h0 : V ⊓ A.full = ⊥ := not_not.mp ((mem_cutSupp_iff V A).not.mp hA)
          rw [h0, le_antisymm (hle.trans_eq h0) bot_le]
      have hη : Map.PP.cut (F := W.η) (Narrow.widenCut (U ⊓ A.full)) = Map.PP.cut (F := W.η) (Narrow.widenCut (V ⊓ A.full)) := by
        have hlt_eq : len (Map.PP.cut (F := cohNuEta W) (U ⊓ A.full)) = len (Map.PP.cut (F := cohNuEta W) (V ⊓ A.full)) := by
          have h1 : len (U ⊓ A.full) = len (Map.PP.cut (F := cohNuEta W) (U ⊓ A.full)) :=
            pullCharge_apply (cohNuEta W) (Length.charge W.G) hAU
          have h2 : len (V ⊓ A.full) = len (Map.PP.cut (F := cohNuEta W) (V ⊓ A.full)) :=
            pullCharge_apply (cohNuEta W) (Length.charge W.G) hAV
          exact le_antisymm (h1 ▸ h2 ▸ len_mono hle) (h1 ▸ h2 ▸ hdiff_le)
        by_contra hne
        have hlt : Map.PP.cut (F := cohNuEta W) (U ⊓ A.full) < Map.PP.cut (F := cohNuEta W) (V ⊓ A.full) :=
          lt_of_le_of_ne (pp_cut_mono (cohNuEta W) hle) hne
        exact (Ranked.strict (C := W.G) hlt).ne hlt_eq
      have hcU : W.charge (Narrow.widenCut (U ⊓ A.full)) = 0 := by
        have hs : W.Neutral (A.sub (U ⊓ A.full)).1 := (A.sub (U ⊓ A.full)).2
        have hd := charge_obj_sub W.charge (show Narrow.widenCut (U ⊓ A.full) ≤ A.1.full from hAU)
        have h0 : W.charge.obj (A.1.sub (Narrow.widenCut (U ⊓ A.full))) = 0 := hs.eq
        exact hd.symm.trans h0
      have hcV : W.charge (Narrow.widenCut (V ⊓ A.full)) = 0 := by
        have hs : W.Neutral (A.sub (V ⊓ A.full)).1 := (A.sub (V ⊓ A.full)).2
        have hd := charge_obj_sub W.charge (show Narrow.widenCut (V ⊓ A.full) ≤ A.1.full from hAV)
        have h0 : W.charge.obj (A.1.sub (Narrow.widenCut (V ⊓ A.full))) = 0 := hs.eq
        exact hd.symm.trans h0
      exact hle.eq_or_lt.resolve_right fun hlt =>
        (coh_charge_lt W (A := A.1) hlt hAV hη).ne (hcU.trans hcV.symm)
    apply hUV.ne
    apply Cut.sg_injective; ext x
    constructor
    · exact fun hx => hUV.le hx
    · intro hx
      obtain ⟨s, hs⟩ := (cohN W).adm_finite V.adm
      have hsum : ∑ A ∈ s, (cohN W).pr A x = x := hs x hx
      rw [← hsum]
      refine U.sg.sum_mem fun A _ => ?_
      have hmem : (cohN W).pr A x ∈ V ⊓ A.full :=
        ⟨(cohN W).adm_closed V.adm A x hx, (cohN W).pr_mem A x⟩
      rw [← hsub_eq A] at hmem
      exact hmem.1

private lemma eta_cut_one (W : Coh) [W.Strict] :
    Map.PP.cut (F := W.η) (1 : W.C.Cut) = 1 := by
  have h1 : (1 : W.C.Cut) = (1 : W.C.Ob).full := Rectangle.full_one.symm
  have hob : W.η.ob 1 = 1 := by
    have hu : W.instSymη.unit = (1 : W.G.Arr) := Map.StrictMul.unit_one
    have hs := W.instSymη.unit_on.src
    rw [hu, show (1 : W.G.Arr).src = 1 from by rw [← Tensor.id_one]; rfl] at hs
    exact hs.symm
  rw [h1, pp_cut_full W.η 1, hob, Rectangle.full_one]

private lemma eta_cut_mul (W : Coh) [W.Strict] {X Y : W.C.Ob} {U V : W.C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Map.PP.cut (F := W.η) (U * V) = Map.PP.cut (F := W.η) U * Map.PP.cut (F := W.η) V := by
  let f := X.incl U
  let g := Y.incl V
  have hfi : f.im = U := by rw [ob_incl_im, inf_of_le_left hu]
  have hgi : g.im = V := by rw [ob_incl_im, inf_of_le_left hv]
  have hfg_im : (f * g).im = U * V := by
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl, ← hfi, ← hgi]; rfl
  have hnat := Map.Sym.natural (F := W.η) f g (Map.Total.all f.src) (Map.Total.all f.tgt) (Map.Total.all g.src) (Map.Total.all g.tgt)
  rw [show W.instSymη.split f.src g.src = (W.η.ob f.src * W.η.ob g.src).id from
        Map.StrictMul.split_id f.src g.src (Map.Total.all _) (Map.Total.all _),
      show W.instSymη.split f.tgt g.tgt = (W.η.ob f.tgt * W.η.ob g.tgt).id from
        Map.StrictMul.split_id f.tgt g.tgt (Map.Total.all _) (Map.Total.all _)] at hnat
  have harr : W.η.arr (f * g) = W.η.arr f * W.η.arr g := by
    have h1 : Arr.comp (W.η.arr f * W.η.arr g) (W.η.ob f.src * W.η.ob g.src).id =
        W.η.arr f * W.η.arr g := by
      have hs : (W.η.arr f * W.η.arr g).src = W.η.ob f.src * W.η.ob g.src := by
        rw [Tensor.src_mul, W.η.src_arr, W.η.src_arr]
      rw [← hs]; exact arr_comp_id_right
    have h2 : Arr.comp (W.η.ob f.tgt * W.η.ob g.tgt).id (W.η.arr (f * g)) = W.η.arr (f * g) := by
      have hob_mul : W.η.ob (f.tgt * g.tgt) = W.η.ob f.tgt * W.η.ob g.tgt := by
        have hs := (W.instSymη.split_on f.tgt g.tgt).src
        rw [show W.instSymη.split f.tgt g.tgt = (W.η.ob f.tgt * W.η.ob g.tgt).id from
          Map.StrictMul.split_id f.tgt g.tgt (Map.Total.all _) (Map.Total.all _)] at hs
        exact hs.symm
      have ht : (W.η.arr (f * g)).tgt = W.η.ob f.tgt * W.η.ob g.tgt := by
        rw [W.η.tgt_arr, Tensor.tgt_mul, hob_mul]
      rw [← ht]; exact arr_comp_id_left
    exact h2.symm.trans (hnat.symm.trans h1)
  rw [← hfg_im, pp_cut_im W.η (f * g), harr, Arr.im, Tensor.src_mul, Rectangle.full_mul,
    Rectangle.map_mul le_rfl le_rfl, ← Arr.im, ← Arr.im, ← pp_cut_im W.η f, ← pp_cut_im W.η g, hfi, hgi]

instance instCohNProductLength (W : Coh) [W.Metric] [W.TensorCompat] [W.Strict] :
    (cohN W).ProductLength := by
  have : WideTensor W.Neutral := instWideTensorNeutral W
  exact {
    len_one := by
      rw [← Rectangle.full_one]
      change pullCharge (cohNuEta W) (Length.charge W.G) (1 : (cohN W).Ob).full = 1
      rw [pullCharge_apply (cohNuEta W) (Length.charge W.G) (le_rfl : (1 : (cohN W).Ob).full ≤ _),
        pp_cut_full (cohNuEta W) 1]
      change len (W.η.ob 1).full = 1
      rw [← pp_cut_full W.η 1, Rectangle.full_one, eta_cut_one W]
      exact ProductLength.len_one
    len_mul := fun {X Y U V} hu hv => by
      have hp : U * V ≤ (X * Y).full := by
        have hu' : Narrow.widenCut U ≤ X.1.full := hu
        have hv' : Narrow.widenCut V ≤ Y.1.full := hv
        have h1 : Narrow.widenCut U * Narrow.widenCut V ≤ X.1.full * Narrow.widenCut V := by
          rw [← sup_eq_right.mpr hu', Rectangle.sup_mul]; exact le_sup_left
        have h2 : X.1.full * Narrow.widenCut V ≤ X.1.full * Y.1.full := by
          rw [← sup_eq_right.mpr hv', Rectangle.mul_sup]; exact le_sup_left
        have hle : Narrow.widenCut U * Narrow.widenCut V ≤ X.1.full * Y.1.full := h1.trans h2
        rw [← Rectangle.full_mul] at hle
        exact hle
      change pullCharge (cohNuEta W) (Length.charge W.G) (U * V) =
        pullCharge (cohNuEta W) (Length.charge W.G) U * pullCharge (cohNuEta W) (Length.charge W.G) V
      rw [pullCharge_apply (cohNuEta W) (Length.charge W.G) hp,
        pullCharge_apply (cohNuEta W) (Length.charge W.G) hu,
        pullCharge_apply (cohNuEta W) (Length.charge W.G) hv]
      change len (Map.PP.cut (F := W.η) (Narrow.widenCut (U * V))) =
        len (Map.PP.cut (F := W.η) (Narrow.widenCut U)) * len (Map.PP.cut (F := W.η) (Narrow.widenCut V))
      rw [show Narrow.widenCut (U * V) = Narrow.widenCut U * Narrow.widenCut V from rfl,
        eta_cut_mul W hu hv]
      exact ProductLength.len_mul (pp_cut_mono W.η hu |>.trans_eq (pp_cut_full W.η _))
        (pp_cut_mono W.η hv |>.trans_eq (pp_cut_full W.η _))
  }

instance instCohNBiexact (W : Coh) [W.Metric] [W.TensorCompat] [W.Strict] :
    (cohN W).Biexact := by
  have : WideTensor W.Neutral := instWideTensorNeutral W
  have : (cohN W).ProductLength := instCohNProductLength W
  have : (cohN W).Ranked := instCohNRanked W
  refine ⟨fun X f g h => ?_⟩
  have hmid : (f * X.id).tgt = (g * X.id).src := by
    rw [Tensor.tgt_mul, Tensor.src_mul, h.mid]; rfl
  refine ⟨hmid, ?_⟩
  have hle : (f * X.id).im ≤ (g * X.id).ker := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := hy
    refine ⟨hmid ▸ (cohN W).tgt_rule (f * X.id).good x, ?_⟩
    have hcomp : Arr.comp (g * X.id) (f * X.id) = (Arr.comp g f) * X.id := by
      have := Tensor.comp_mul_comp (f := g) (g := f) (h := X.id) (k := X.id) h.mid rfl
      rw [show Arr.comp X.id X.id = X.id from arr_comp_id_left] at this; exact this.symm
    have hgf : Arr.comp g f = f.src.zero g.tgt :=
      arr_ext rfl rfl fun z => by
        have hmem : f z ∈ g.ker :=
          h.eq ▸ ⟨(cohN W).pr f.src z, (cohN W).pr_mem f.src z, (cohN W).src_rule f.good z⟩
        exact hmem.2
    have hzero : (f.src.zero g.tgt) * X.id = (f.src * X.id.src).zero (g.tgt * X.id.tgt) := by
      have := Tensor.addMul (f := f.src.zero g.tgt) (g := f.src.zero g.tgt) ⟨rfl, rfl⟩ X.id
      have h0 : f.src.zero g.tgt + f.src.zero g.tgt = f.src.zero g.tgt :=
        arr_ext rfl rfl fun z => by
          rw [arr_add_apply_par ⟨rfl, rfl⟩]; change (0 : (cohN W).El) + 0 = 0; simp
      rw [h0] at this
      refine arr_ext (Tensor.src_mul _ _) (Tensor.tgt_mul _ _) fun z => ?_
      have he := congrArg (fun a : (cohN W).Arr => a z) this
      rw [arr_add_apply_par ⟨by simp [Tensor.src_mul], by simp [Tensor.tgt_mul]⟩] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    have hcf : (g * X.id) ((f * X.id) x) = (Arr.comp (g * X.id) (f * X.id)) x := rfl
    change (g * X.id) ((f * X.id) x) = 0
    rw [hcf, hcomp, hgf, hzero]; rfl
  have hid_im : X.id.im = X.full := Cut.sg_injective <| by
    ext z; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ (cohN W).pr_mem X y, fun hz => ⟨z, hz, (cohN W).pr_self X hz⟩⟩
  have hlen_mul : ∀ a b : (cohN W).Arr, len (a * b).im = len a.im * len b.im := fun a b => by
    have him : (a * b).im = a.im * b.im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]; rfl
    rw [him]
    exact ProductLength.len_mul a.im_le_full b.im_le_full
  have hlen_eq : len (f * X.id).im = len (g * X.id).ker := by
    have h2 : len (g * X.id).im + len (g * X.id).ker = len (g * X.id).src.full := by
      have h1 := (Length.charge (cohN W)).map (g * X.id) (le_rfl : (g * X.id).src.full ≤ _)
      rw [inf_of_le_right (g * X.id).ker_le_full] at h1
      exact h1
    have h3 : len (f * X.id).im + len (g * X.id).im = len (g * X.id).src.full := by
      rw [← hmid]
      have hl : len (f * X.id).im = len f.im * len X.full := by rw [hlen_mul f X.id, hid_im]
      have hr : len (g * X.id).im = len g.im * len X.full := by rw [hlen_mul g X.id, hid_im]
      have ht : len (f * X.id).tgt.full = len f.tgt.full * len X.full := by
        rw [Tensor.tgt_mul, Rectangle.full_mul]
        exact ProductLength.len_mul le_rfl le_rfl
      have hge : len g.im + len f.im = len f.tgt.full := by
        have hg1 := (Length.charge (cohN W)).map g (le_rfl : g.src.full ≤ _)
        rw [inf_of_le_right g.ker_le_full] at hg1
        change len g.im + len g.ker = len g.src.full at hg1
        rw [← h.eq, ← h.mid] at hg1; exact hg1
      rw [hl, hr, ht, ← add_mul, add_comm, hge]
    linarith
  exact hle.eq_or_lt.resolve_right fun hlt => (Ranked.strict (C := cohN W) hlt).ne hlen_eq

private def isClearCut (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : Prop :=
  W.Reg A X ∧ W.Neutral A ∧ W.deg A X = 0

private lemma isClosed_isClearCut (W : Coh) [W.Metric] (A : W.C.Ob) :
    IsClosed {X : W.G.Cut | isClearCut W A X} := by
  by_cases a : W.Neutral A
  · refine Eq.mp (congrArg IsClosed ?_) ((Coh.Metric.closed a.bundle).preimage
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
    ext X
    change (W.Reg A X ∧ 0 ≤ W.deg A X) ↔ isClearCut W A X
    exact ⟨fun ⟨h, k⟩ => ⟨h, a, le_antisymm (a.le h) k⟩, fun h => ⟨h.1, h.2.2.ge⟩⟩
  · have : {X : W.G.Cut | isClearCut W A X} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => a h.2.1
    rw [this]; exact isClosed_empty

private lemma isClearCut_iff_eta (W : Coh) (A : (cohN W).Ob) (X : W.G.Cut) :
    isClearCut W A.1 X ↔ ∃ V ≤ A.full, Map.PP.cut (F := cohNuEta W) V = X := by
  constructor
  · rintro ⟨hr, _, hdeg⟩
    obtain ⟨U, hu, rfl⟩ := hr.lift
    obtain ⟨hs, hse⟩ := coh_sat_of_cut W hu
    set S := W.sat A.1 (Map.PP.cut (F := W.η) U)
    have hch : W.charge S = 0 := hdeg
    have hsubN : W.Neutral (A.1.sub S) := (semi_iff_balanced W 0 _).mpr ⟨by
      change (scoreQ W 0).obj (A.1.sub S) = 0
      simp only [scoreQ, zero_mul, sub_zero]
      exact (charge_obj_sub W.charge hs.le).trans hch, fun {Z} hz => by
      change (scoreQ W 0) Z ≤ 0
      simp only [scoreQ, zero_mul, sub_zero]
      have hbalA := (semi_iff_balanced W 0 A.1).mp A.2
      have hmap := W.charge.map (A.1.incl S) hz
      have hker : (A.1.incl S).ker = ⊥ := ob_incl_mono A.1 S
      rw [hker, inf_bot_eq, W.charge.zero, add_zero] at hmap
      rw [← hmap]
      have hleA : (A.1.incl S).map Z ≤ A.1.full :=
        ((A.1.incl S).map_le_full Z).trans_eq (congrArg Ob.full (ob_incl_tgt A.1 S))
      have hle0 := hbalA.le hleA
      change W.charge.eval ((A.1.incl S).map Z) -
        0 * (pullCharge W.η (Length.charge W.G)).eval ((A.1.incl S).map Z) ≤ 0 at hle0
      linarith⟩
    have hnar : CutNarrow W.Neutral S := (cutNarrow_iff A.2 hs.le).mpr hsubN
    exact ⟨⟨S.sg, ⟨S.adm, hnar⟩⟩, hs.le, hse⟩
  · rintro ⟨V, hv, rfl⟩
    have hv' : Narrow.widenCut V ≤ A.1.full := hv
    have hsubN : W.Neutral (A.1.sub (Narrow.widenCut V)) := (A.sub V).2
    have hch : W.charge (Narrow.widenCut V) = 0 := (charge_obj_sub W.charge hv').symm.trans hsubN.eq
    have hsat : W.sat A.1 (Map.PP.cut (F := W.η) (Narrow.widenCut V)) = Narrow.widenCut V := by
      have hs : W.Saturated A.1 (Narrow.widenCut V) := ⟨hv', ((A.quot V).2).bundle⟩
      obtain ⟨hs', he'⟩ := coh_sat_of_cut W hv'
      exact le_antisymm ((coh_saturated_le_iff W hs hs'.le).mpr he'.le)
        ((coh_saturated_le_iff W hs' hv').mpr he'.ge)
    refine ⟨⟨⟨A.2.bundle, (pp_cut_mono W.η hv').trans_eq (pp_cut_full W.η A.1)⟩,
      Narrow.widenCut V, hv', rfl⟩, A.2, ?_⟩
    change W.charge (W.sat A.1 (Map.PP.cut (F := W.η) (Narrow.widenCut V))) = 0
    rw [hsat, hch]

private lemma cohN_fiber_complete (W : Coh) [W.Metric] (A : (cohN W).Ob) :
    CompleteSpace (Set.Iic A.full) := by
  have : W.G.Complete := Coh.Metric.complete
  let f : Set.Iic A.full → W.G.Cut := fun V => Map.PP.cut (F := cohNuEta W) V.val
  have hf : Isometry f := Isometry.of_dist_eq fun X Y => by
    have hs : len (X.val ⊔ Y.val) = len (Map.PP.cut (F := cohNuEta W) (X.val ⊔ Y.val)) :=
      pullCharge_apply (cohNuEta W) (Length.charge W.G) (sup_le X.2 Y.2)
    have hi : len (X.val ⊓ Y.val) = len (Map.PP.cut (F := cohNuEta W) (X.val ⊓ Y.val)) :=
      pullCharge_apply (cohNuEta W) (Length.charge W.G) (inf_le_left.trans X.2)
    rw [Cut.dist_eq, d1_eq_sub, show dist X Y = d1 X.val Y.val from rfl, d1_eq_sub]
    change len (Map.PP.cut (F := cohNuEta W) X.val ⊔ Map.PP.cut (F := cohNuEta W) Y.val) -
      len (Map.PP.cut (F := cohNuEta W) X.val ⊓ Map.PP.cut (F := cohNuEta W) Y.val) =
      len (X.val ⊔ Y.val) - len (X.val ⊓ Y.val)
    rw [hs, hi, pp_cut_sup (cohNuEta W) X.val Y.val, pp_cut_inf (cohNuEta W) X.2 Y.2]
  have hran : Set.range f = {X : W.G.Cut | isClearCut W A.1 X} := by
    ext X
    simp only [Set.mem_range, Set.mem_ofPred_eq, isClearCut_iff_eta, f, Subtype.exists, Set.mem_Iic, exists_prop]
  rw [completeSpace_iff_isComplete_range hf.isUniformInducing, hran]
  exact Cut.isComplete ⟨(W.η.ob A.1).full, fun _ h => h.1.le⟩ (isClosed_isClearCut W A.1)

instance instCohNComplete (W : Coh) [W.Metric] : (cohN W).Complete where
  complete U := by
    classical
    haveI : ∀ A : (cohN W).Ob, CompleteSpace (Set.Iic A.full) := cohN_fiber_complete W
    refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
    let s : Finset (cohN W).Ob := cutSupp U
    let e : (cohN W).Ob → (cohN W).Cut → ℝ :=
      fun _ Z => (Length.charge W.G) (Map.PP.cut (F := cohNuEta W) Z)
    have hz : ∀ A, e A ⊥ = 0 := fun _ => by
      change (Length.charge W.G) (Map.PP.cut (F := cohNuEta W) ⊥) = 0
      rw [pp_cut_bot, (Length.charge W.G).zero]
    have hdist : ∀ Y Z : (cohN W).Cut, Y ≤ U → Z ≤ U →
        dist Y Z = ∑ A ∈ s, dist (Y ⊓ A.full) (Z ⊓ A.full) := fun Y Z hy hz' => by
      have hrewrite : ∀ P Q : (cohN W).Cut, dist P Q = len (P ⊔ Q) - len (P ⊓ Q) := fun P Q => by
        rw [Cut.dist_eq, d1_eq_sub]
      rw [hrewrite Y Z, Finset.sum_congr rfl fun A _ => hrewrite _ _]
      change fiberSum e (Y ⊔ Z) - fiberSum e (Y ⊓ Z) = _
      rw [fiberSum_subset e hz (cutSupp_mono (sup_le hy hz')),
          fiberSum_subset e hz (cutSupp_mono (inf_le_left.trans hy)),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [sup_inf_full_distrib', inf_inf_distrib_right]
      have hs1 := pullCharge_apply (cohNuEta W) (Length.charge W.G)
        (sup_le (inf_le_right : Y ⊓ A.full ≤ A.full) (inf_le_right : Z ⊓ A.full ≤ A.full))
      have hi1 := pullCharge_apply (cohNuEta W) (Length.charge W.G)
        ((inf_le_left : (Y ⊓ A.full) ⊓ (Z ⊓ A.full) ≤ _).trans inf_le_right)
      dsimp only [e]
      rw [← hs1, ← hi1]
      rfl
    have hconv : ∀ A : (cohN W).Ob, ∃ y : (cohN W).Cut, y ≤ U ⊓ A.full ∧
        Tendsto (fun n => (x n).val ⊓ A.full) atTop (𝓝 y) := fun A => by
      have hc : CauchySeq (fun n => (⟨(x n).val ⊓ A.full, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic A.full)) := by
        rw [Metric.cauchySeq_iff] at hx ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hx ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        by_cases hA : A ∈ s
        · have hle : dist ((x m).val ⊓ A.full) ((x n).val ⊓ A.full) ≤ dist (x m) (x n) := by
            change _ ≤ dist (x m).val (x n).val
            rw [hdist (x m).val (x n).val (x m).2 (x n).2]
            exact Finset.single_le_sum (fun B _ => dist_nonneg) hA
          exact lt_of_le_of_lt hle (hN m hm n hn)
        · have h0 : U ⊓ A.full = ⊥ := not_not.mp ((mem_cutSupp_iff U A).not.mp hA)
          have hm0 : (x m).val ⊓ A.full = ⊥ := le_bot_iff.mp ((inf_le_inf_right _ (x m).2).trans_eq h0)
          have hn0 : (x n).val ⊓ A.full = ⊥ := le_bot_iff.mp ((inf_le_inf_right _ (x n).2).trans_eq h0)
          change dist ((x m).val ⊓ A.full) ((x n).val ⊓ A.full) < ε
          rw [hm0, hn0, dist_self]; exact hε
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      have hyt : Tendsto (fun n => (x n).val ⊓ A.full) atTop (𝓝 y.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp hy
      have hyle : y.val ≤ U ⊓ A.full :=
        (isClosed_Iic (a := U ⊓ A.full)).mem_of_tendsto hyt (.of_forall fun n => Set.mem_Iic.mpr (inf_le_inf_right _ (x n).2))
      exact ⟨y.val, hyle, hyt⟩
    choose y hy_le hy_lim using hconv
    let L : (cohN W).Cut := s.sup y
    have hL_le : L ≤ U := Finset.sup_le fun A _ => (hy_le A).trans inf_le_left
    have hL_inf : ∀ A ∈ s, L ⊓ A.full = y A := fun A hA => by
      have hsup_inf : ∀ t : Finset (cohN W).Ob, t ⊆ s → t.sup y ⊓ A.full = if A ∈ t then y A else ⊥ := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert B t hBt ih =>
          rw [Finset.sup_insert, sup_inf_full_distrib', ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)]
          by_cases hBA : B = A
          · subst hBA; rw [inf_of_le_left ((hy_le B).trans inf_le_right), ite_eq_right hBt, sup_bot_eq, ite_eq_left (Finset.mem_insert_self _ _)]
          · rw [inf_full_ne' ((hy_le B).trans inf_le_right) hBA, bot_sup_eq]
            simp [Ne.symm hBA]
      simpa [hA] using hsup_inf s Finset.Subset.rfl
    refine ⟨⟨L, hL_le⟩, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum_lim : Tendsto (fun n => ∑ A ∈ s, dist ((x n).val ⊓ A.full) (y A)) atTop (𝓝 0) := by
      have hind : ∀ t : Finset (cohN W).Ob,
          Tendsto (fun n => ∑ A ∈ t, dist ((x n).val ⊓ A.full) (y A)) atTop (𝓝 0) := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
        | insert B t hBt ih =>
          have hb : Tendsto (fun n => dist ((x n).val ⊓ B.full) (y B)) atTop (𝓝 0) := by
            simpa [dist_self] using (hy_lim B).dist (tendsto_const_nhds (x := y B))
          simpa [Finset.sum_insert hBt] using hb.add ih
      exact hind s
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_lim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    change dist (x n).val L < ε
    rw [hdist (x n).val L (x n).2 hL_le]
    have heq_s : ∑ A ∈ s, dist ((x n).val ⊓ A.full) (L ⊓ A.full) = ∑ A ∈ s, dist ((x n).val ⊓ A.full) (y A) :=
      Finset.sum_congr rfl fun A hA => by rw [hL_inf A hA]
    rw [heq_s]
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)] at this
    exact this

end Conjectures.Bsd.RadcomMegaC07C08
