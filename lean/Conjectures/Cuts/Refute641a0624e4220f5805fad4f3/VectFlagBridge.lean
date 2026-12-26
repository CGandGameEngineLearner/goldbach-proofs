import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFreeCoh
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroSubspace
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFilA
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFil

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFlagBridge

open MeasureTheory Filter Topology Set
open scoped BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFree
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

/-! ### Length and subspace correspondence in `vectFree` -/

lemma len_ofSubspace (A : vectFree.Ob) (W : Submodule ℝ (VecT A)) :
    len (ofSubspace A W) = (Module.finrank ℝ W : ℝ) := by
  change (cutDim (ofSubspace A W) : ℝ) = (Module.finrank ℝ W : ℝ)
  congr 1
  have hsupp : ∀ x ∈ (ofSubspace A W).sg, ∀ Y ∉ ({A} : Finset Lab), x Y = 0 := by
    intro x hx Y hY
    exact hx.1 Y (by simpa using hY)
  rw [cutDim_eq_sum hsupp, Finset.sum_singleton, toSubspace_ofSubspace]

lemma len_cut_le_full {A : vectFree.Ob} {U : vectFree.Cut} (hU : U ≤ A.full) :
    len U = (Module.finrank ℝ (toSubspace A U) : ℝ) := by
  rw [← ofSubspace_toSubspace hU, len_ofSubspace, toSubspace_ofSubspace]

lemma len_iic_eq {A : vectFree.Ob} (U : Set.Iic A.full) :
    len U = (Module.finrank ℝ (toSubspace A U.1) : ℝ) := by
  change len U.1 = _
  exact len_cut_le_full U.2

lemma total_iic_eq (A : vectFree.Ob) :
    total (Set.Iic A.full) = (Fintype.card (Key.Basis A.key) : ℝ) := by
  change len A.full = _
  rw [len_cut_le_full le_rfl, toSubspace_full_self, finrank_top, Module.finrank_pi]

lemma ofSubspace_mono (A : vectFree.Ob) : Monotone (ofSubspace A) := by
  intro W1 W2 hW x hx
  exact ⟨hx.1, hW hx.2⟩

lemma toSubspace_mono (A : vectFree.Ob) : Monotone (toSubspace A) := by
  intro U V hUV v hv
  exact hUV hv

lemma ofSubspace_inf (A : vectFree.Ob) (W1 W2 : Submodule ℝ (VecT A)) :
    ofSubspace A (W1 ⊓ W2) = ofSubspace A W1 ⊓ ofSubspace A W2 := by
  apply cut_eq_iff_toSubspace.mpr
  intro X
  by_cases hX : X = A
  · subst hX
    rw [toSubspace_inf, toSubspace_ofSubspace, toSubspace_ofSubspace, toSubspace_ofSubspace]
  · have h1 : toSubspace X (ofSubspace A (W1 ⊓ W2)) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    have h2 : toSubspace X (ofSubspace A W1) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    have h3 : toSubspace X (ofSubspace A W2) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    rw [toSubspace_inf, h1, h2, h3, bot_inf_eq]

lemma ofSubspace_sup (A : vectFree.Ob) (W1 W2 : Submodule ℝ (VecT A)) :
    ofSubspace A (W1 ⊔ W2) = ofSubspace A W1 ⊔ ofSubspace A W2 := by
  apply cut_eq_iff_toSubspace.mpr
  intro X
  by_cases hX : X = A
  · subst hX
    rw [toSubspace_sup, toSubspace_ofSubspace, toSubspace_ofSubspace, toSubspace_ofSubspace]
  · have h1 : toSubspace X (ofSubspace A (W1 ⊔ W2)) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    have h2 : toSubspace X (ofSubspace A W1) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    have h3 : toSubspace X (ofSubspace A W2) = ⊥ :=
      le_bot_iff.mp ((toSubspace_mono X (ofSubspace_le_full A _)).trans_eq (toSubspace_full_ne hX))
    rw [toSubspace_sup, h1, h2, h3, bot_sup_eq]

/-! ### Converting an `RFil` to an `IsFil` on `Set.Iic A.full` -/

private lemma integrable_indicator_Icc (a b c : ℝ) :
    Integrable ((Set.Icc a b).indicator (fun _ : ℝ => c)) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))

private lemma integrable_indicator_Ioc (a b c : ℝ) :
    Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => c)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))

private lemma integrable_sum_finset {ι : Type 0} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t => ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero ℝ ℝ volume
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type 0} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma sub_isFil_of_rfil (A : vectFree.Ob) (F : RFil (Key.Basis A.key)) :
    IsFil (fun t : ℝ => A.full.bound (ofSubspace A (F.sub t))) := by
  let f : ℝ → Set.Iic A.full := fun t => A.full.bound (ofSubspace A (F.sub t))
  have hf_val : ∀ t, (f t).1 = ofSubspace A (F.sub t) := fun t =>
    inf_eq_left.mpr (ofSubspace_le_full A (F.sub t))
  have hanti : Antitone f := fun s t hst =>
    show (f t).1 ≤ (f s).1 by
      rw [hf_val, hf_val]; exact ofSubspace_mono A (F.sub_antitone hst)
  refine ⟨hanti, ?_, ?_⟩
  · intro t
    let N := Fintype.card (Key.Basis A.key)
    let S := Finset.univ.filter (fun k : Fin N => F.wt k < t)
    have hev : ∃ a < t, ∀ s ∈ Set.Ioc a t, f s = f t := by
      by_cases hS : S.Nonempty
      · refine ⟨S.sup' hS F.wt, (Finset.sup'_lt_iff hS).mpr fun k hk => (Finset.mem_filter.mp hk).2, ?_⟩
        intro s ⟨has, hst⟩
        apply Subtype.ext
        rw [hf_val, hf_val]
        congr 1
        unfold RFil.sub
        congr 1; ext v
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨k, hsk, hkv⟩
          refine ⟨k, ?_, hkv⟩
          by_contra hlt
          push Not at hlt
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
          have hle : F.wt k ≤ S.sup' hS F.wt := Finset.le_sup' F.wt hkS
          linarith
        · rintro ⟨k, htk, hkv⟩
          exact ⟨k, hst.trans htk, hkv⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨t - 1, by linarith, fun s ⟨_, hst⟩ => ?_⟩
        have hall : ∀ k : Fin N, t ≤ F.wt k := by
          intro k; by_contra hlt; push Not at hlt
          have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
          rw [hS] at hk; exact Finset.notMem_empty k hk
        apply Subtype.ext
        rw [hf_val, hf_val, F.sub_top_of_le hall, F.sub_top_of_le fun k => hst.trans (hall k)]
    obtain ⟨a, hat, hconst⟩ := hev
    have heq : f =ᶠ[𝓝[≤] t] fun _ => f t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with s hst has
      exact hconst s ⟨has, hst⟩
    exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl
  · let N := Fintype.card (Key.Basis A.key)
    let M : ℝ := 1 + ∑ k : Fin N, |F.wt k|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ k : Fin N, |F.wt k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    have hwt_bd : ∀ k : Fin N, -M ≤ F.wt k ∧ F.wt k < M := fun k => by
      have habs : |F.wt k| ≤ ∑ j : Fin N, |F.wt j| :=
        Finset.single_le_sum (f := fun j => |F.wt j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
      have h1 := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    have hlen_anti : Antitone (fun t : ℝ => len (f t)) := fun s t hst =>
      len_mono (hanti hst)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + |t|) * tailLen f t) volume := by
      have hm1 : Measurable (fun t : ℝ => 1 + |t|) := continuous_const.add continuous_abs |>.measurable
      have hm2 : Measurable (fun t : ℝ => len (f t)) := hlen_anti.measurable
      have hm3 : Measurable (fun t : ℝ => if t ≤ (0 : ℝ) then total (Set.Iic A.full) else 0) :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      exact (hm1.mul (hm2.sub hm3)).aestronglyMeasurable
    let B : ℝ := (1 + M) * (N : ℝ)
    have hdom : Integrable ((Set.Icc (-M) M).indicator (fun _ : ℝ => B)) volume :=
      integrable_indicator_Icc (-M) M B
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, Set.indicator_apply]
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [if_pos ht]
      have habs_t : |t| ≤ M := abs_le.mpr ht
      have hlen_nn : 0 ≤ len (f t) := by
        rw [len_iic_eq]; exact Nat.cast_nonneg _
      have hlen_le : len (f t) ≤ (N : ℝ) := by
        rw [len_iic_eq]
        have h1 := Submodule.finrank_le (toSubspace A (f t).1)
        rw [Module.finrank_pi] at h1
        exact_mod_cast h1
      have htot : total (Set.Iic A.full) = (N : ℝ) := total_iic_eq A
      have htail_le : |tailLen f t| ≤ (N : ℝ) := by
        unfold tailLen; rw [htot]
        split_ifs
        · rw [abs_le]; constructor <;> linarith
        · rw [sub_zero, abs_of_nonneg hlen_nn]; exact hlen_le
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) htail_le (abs_nonneg _) (by linarith)
    · rw [if_neg ht]
      have hzero : tailLen f t = 0 := by
        unfold tailLen
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · have htop : F.sub t = ⊤ := F.sub_top_of_le fun k => le_trans hlt.le (hwt_bd k).1
          have hft : f t = ⊤ := Subtype.ext (by change (f t).1 = A.full; rw [hf_val, htop, ofSubspace_top])
          rw [hft, if_pos (by linarith), total, sub_self]
        · have hbot : F.sub t = ⊥ := F.sub_bot_of_gt fun k => lt_trans (hwt_bd k).2 hgt
          have hft : f t = ⊥ := Subtype.ext (by change (f t).1 = ⊥; rw [hf_val, hbot, ofSubspace_bot])
          rw [hft, if_neg (by linarith), len_bot, sub_zero]
      rw [hzero, mul_zero, abs_zero]

/-! ### Constructing an adapted `RFil` from any `x : A.Flag` -/

lemma exists_rfil_of_flag (A : vectFree.Ob) (x : A.Flag) :
    ∃ F : RFil (Key.Basis A.key), ∀ t : ℝ, toSubspace A (x.atCut t) = F.sub t := by
  let N := Fintype.card (Key.Basis A.key)
  let dimAt : ℝ → ℕ := fun t => Module.finrank ℝ (toSubspace A (x.atCut t))
  have hdim_anti : Antitone dimAt := fun s t hst =>
    Submodule.finrank_mono (toSubspace_mono A (atCut_antitone x hst))
  have hdim_le : ∀ t, dimAt t ≤ N := fun t => by
    have h := Submodule.finrank_le (toSubspace A (x.atCut t))
    rwa [Module.finrank_pi] at h
  have hlen_at : ∀ t, len (cut x t) = (dimAt t : ℝ) := fun t => len_iic_eq (cut x t)
  -- Left constancy of x.atCut from discrete metric on vectFree.Cut
  have hleft_const : ∀ t : ℝ, ∃ δ > 0, ∀ s, t - δ < s → s ≤ t → x.atCut s = x.atCut t := by
    intro t
    have hc := (isFil_cut x).left t
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hdist⟩ := hc 1 zero_lt_one
    refine ⟨δ, hδ, fun s h1 h2 => ?_⟩
    have hds : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]; linarith
    have hdcut : dist (x.atCut s) (x.atCut t) < 1 := by
      change dist (cut x s).1 (cut x t).1 < 1
      rw [← Subtype.dist_eq]
      exact hdist h2 hds
    by_contra hne
    linarith [cut_dist_ge_one hne]
  -- Existence of t_max with dimAt t_max = 0 (from tail integrability)
  have hex_tmax : ∃ t_max : ℝ, dimAt t_max = 0 := by
    by_contra hall; push Not at hall
    have hint := (isFil_cut x).tail.integrableOn (s := Set.Ioi (0 : ℝ))
    have hge1 : ∀ t ∈ Set.Ioi (0 : ℝ), (1 : ℝ) ≤ ‖(1 + |t|) * tailLen (cut x) t‖ := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hdim_ge1 : (1 : ℝ) ≤ (dimAt t : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (hall t)
      have htail : tailLen (cut x) t = (dimAt t : ℝ) := by
        unfold tailLen; rw [if_neg (not_le.mpr ht_pos), sub_zero, hlen_at]
      rw [htail, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      nlinarith
    have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) volume :=
      hint.norm.mono' aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => by
          simpa using hge1 t ht))
    have hfin := (integrableOn_const_iff (C := (1 : ℝ)) (s := Set.Ioi (0 : ℝ))).mp h1_int
    rcases hfin with h0 | hlt
    · exact one_ne_zero h0
    · rw [Real.volume_Ioi] at hlt; exact lt_irrefl _ hlt
  -- Existence of t_min with dimAt t_min = N (from tail integrability)
  have hex_tmin : ∃ t_min : ℝ, dimAt t_min = N := by
    by_contra hall; push Not at hall
    have hint := (isFil_cut x).tail.integrableOn (s := Set.Iic (0 : ℝ))
    have hge1 : ∀ t ∈ Set.Iic (0 : ℝ), (1 : ℝ) ≤ ‖(1 + |t|) * tailLen (cut x) t‖ := by
      intro t ht
      have ht_le : t ≤ 0 := ht
      have hltN : dimAt t < N := lt_of_le_of_ne (hdim_le t) (hall t)
      have hdiff_ge1 : (1 : ℝ) ≤ (N : ℝ) - (dimAt t : ℝ) := by
        have : dimAt t + 1 ≤ N := hltN
        have hR : (dimAt t : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have htail : tailLen (cut x) t = (dimAt t : ℝ) - (N : ℝ) := by
        unfold tailLen; rw [if_pos ht_le, hlen_at]
        change (dimAt t : ℝ) - total (Set.Iic A.full) = (dimAt t : ℝ) - (N : ℝ)
        rw [total_iic_eq]
      have hneg : (dimAt t : ℝ) - (N : ℝ) ≤ 0 := by linarith
      rw [htail, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonpos hneg]
      have : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      nlinarith
    have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Iic (0 : ℝ)) volume :=
      hint.norm.mono' aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall fun t ht => by
          simpa using hge1 t ht))
    have hfin := (integrableOn_const_iff (C := (1 : ℝ)) (s := Set.Iic (0 : ℝ))).mp h1_int
    rcases hfin with h0 | hlt
    · exact one_ne_zero h0
    · rw [Real.volume_Iic] at hlt; exact lt_irrefl _ hlt
  obtain ⟨t_max, ht_max⟩ := hex_tmax
  obtain ⟨t_min, ht_min⟩ := hex_tmin
  -- Define jump weights wt k = sSup {t | N - k.1 ≤ dimAt t}
  let S_jump : Fin N → Set ℝ := fun k => {t : ℝ | N - k.1 ≤ dimAt t}
  let wt : Fin N → ℝ := fun k => sSup (S_jump k)
  have hS_ne : ∀ k : Fin N, (S_jump k).Nonempty := fun k =>
    ⟨t_min, by simp only [S_jump, Set.mem_setOf_eq, ht_min]; omega⟩
  have hS_bdd : ∀ k : Fin N, BddAbove (S_jump k) := fun k =>
    ⟨t_max, fun t ht => by
      by_contra hgt; push Not at hgt
      have h0 : dimAt t ≤ 0 := (hdim_anti hgt.le).trans_eq ht_max
      have hge : N - k.1 ≤ dimAt t := ht
      omega⟩
  have hwt_mono : Monotone wt := fun k1 k2 hk =>
    csSup_le_csSup (hS_bdd k2) (hS_ne k1) fun t ht =>
      le_trans (show N - k2.1 ≤ N - k1.1 by omega) ht
  have hwt_mem : ∀ k : Fin N, wt k ∈ S_jump k := by
    intro k
    obtain ⟨δ, hδ, hconst⟩ := hleft_const (wt k)
    have hlt : wt k - δ < sSup (S_jump k) := by dsimp [wt]; linarith
    obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup (hS_ne k) hlt
    have hs_le : s ≤ wt k := le_csSup (hS_bdd k) hs_mem
    have heq : x.atCut s = x.atCut (wt k) := hconst s hs_gt hs_le
    have hdim_eq : dimAt s = dimAt (wt k) :=
      congrArg (fun C => Module.finrank ℝ (toSubspace A C)) heq
    have hmem' : N - k.1 ≤ dimAt s := hs_mem
    rw [hdim_eq] at hmem'
    exact hmem'
  have hdim_iff : ∀ (t : ℝ) (k : Fin N), t ≤ wt k ↔ N - k.1 ≤ dimAt t := by
    intro t k
    constructor
    · intro hle
      exact le_trans (hwt_mem k) (hdim_anti hle)
    · intro hge
      exact le_csSup (hS_bdd k) hge
  have hdim_card : ∀ t : ℝ, dimAt t = (Finset.univ.filter (fun k : Fin N => t ≤ wt k)).card := by
    intro t
    have hfilt : Finset.univ.filter (fun k : Fin N => t ≤ wt k) =
        Finset.univ.filter (fun k : Fin N => N - dimAt t ≤ k.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdim_iff]
      have := hdim_le t; omega
    rw [hfilt]
    have hle := hdim_le t
    refine (Finset.card_bij (fun k hk => (⟨k.1 - (N - dimAt t), by
        have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (dimAt t)))
      (fun _ _ => Finset.mem_univ _)
      (fun k1 hk1 k2 hk2 h => by
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        have hv := congrArg Fin.val h
        dsimp at hv; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨N - dimAt t + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (Fintype.card_fin (dimAt t)) |>.symm
  -- Build EuclideanSpace orthogonal complement basis adapted to t ↦ toSubspace A (x.atCut t)
  let L : VecT A ≃ₗ[ℝ] EuclideanSpace ℝ (Key.Basis A.key) := toEuc (Key.Basis A.key)
  let Vge : ℝ → Submodule ℝ (EuclideanSpace ℝ (Key.Basis A.key)) := fun w =>
    (toSubspace A (x.atCut w)).map L.toLinearMap
  let Vgt : ℝ → Submodule ℝ (EuclideanSpace ℝ (Key.Basis A.key)) := fun w =>
    (⨆ (s : {s : ℝ // w < s}), toSubspace A (x.atCut s.1)).map L.toLinearMap
  let C : ℝ → Submodule ℝ (EuclideanSpace ℝ (Key.Basis A.key)) := fun w => Vge w ⊓ (Vgt w)ᗮ
  have hdim_Vge : ∀ w : ℝ, Module.finrank ℝ (Vge w) =
      (Finset.univ.filter (fun k : Fin N => w ≤ wt k)).card := fun w => by
    rw [(Submodule.equivMapOfInjective L.toLinearMap L.injective _).finrank_eq.symm]
    exact hdim_card w
  have hdim_Vgt : ∀ w : ℝ, Module.finrank ℝ (Vgt w) =
      (Finset.univ.filter (fun k : Fin N => w < wt k)).card := by
    intro w
    rw [(Submodule.equivMapOfInjective L.toLinearMap L.injective _).finrank_eq.symm]
    let Sgt := Finset.univ.filter (fun k : Fin N => w < wt k)
    by_cases hS : Sgt.Nonempty
    · let w' := Sgt.inf' hS wt
      have hw'_gt : w < w' := (Finset.lt_inf'_iff hS).mpr fun k hk => (Finset.mem_filter.mp hk).2
      have hsup_eq : (⨆ (s : {s : ℝ // w < s}), toSubspace A (x.atCut s.1)) =
          toSubspace A (x.atCut w') := by
        apply le_antisymm
        · refine iSup_le fun ⟨s, hs⟩ => ?_
          by_cases hsw : w' ≤ s
          · exact toSubspace_mono A (atCut_antitone x hsw)
          · push Not at hsw
            have hle : toSubspace A (x.atCut w') ≤ toSubspace A (x.atCut s) :=
              toSubspace_mono A (atCut_antitone x hsw.le)
            have hdeq : dimAt s = dimAt w' := by
              rw [hdim_card, hdim_card]
              congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hsk
                have hkS : k ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hs hsk⟩
                exact Finset.inf'_le wt hkS
              · intro hw'k; exact hsw.le.trans hw'k
            exact (Submodule.eq_of_le_of_finrank_eq hle hdeq.symm).ge
        · exact le_iSup (fun s : {s : ℝ // w < s} => toSubspace A (x.atCut s.1)) ⟨w', hw'_gt⟩
      rw [hsup_eq]
      change dimAt w' = _
      rw [hdim_card]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw'k; exact lt_of_lt_of_le hw'_gt hw'k
      · intro hwk; exact Finset.inf'_le wt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hsup_bot : (⨆ (s : {s : ℝ // w < s}), toSubspace A (x.atCut s.1)) = ⊥ := by
        rw [eq_bot_iff]
        refine iSup_le fun ⟨s, hs⟩ => ?_
        have h0 : dimAt s = 0 := by
          rw [hdim_card]
          have hempty : Finset.univ.filter (fun k : Fin N => s ≤ wt k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hsk
            have hk : k ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hs hsk⟩
            rw [hS] at hk; exact Finset.notMem_empty k hk
          rw [hempty, Finset.card_empty]
        exact (Submodule.finrank_eq_zero.mp h0).le
      rw [hsup_bot, finrank_bot]
      change 0 = Sgt.card
      rw [hS, Finset.card_empty]
  have hdim_C : ∀ w : ℝ, Module.finrank ℝ (C w) =
      (Finset.univ.filter (fun k : Fin N => wt k = w)).card := by
    intro w
    have hle : Vgt w ≤ Vge w :=
      Submodule.map_mono (iSup_le fun ⟨s, hs⟩ => toSubspace_mono A (atCut_antitone x hs.le))
    have hsup : Vgt w ⊔ C w = Vge w := by
      apply le_antisymm (sup_le hle inf_le_left)
      intro v hv
      let b := stdOrthonormalBasis ℝ (Vgt w)
      let p : EuclideanSpace ℝ (Key.Basis A.key) :=
        ∑ i, inner ℝ (b i : EuclideanSpace ℝ (Key.Basis A.key)) v • (b i : EuclideanSpace ℝ (Key.Basis A.key))
      have hp : p ∈ Vgt w := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
      have hvp : v - p ∈ (Vgt w)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        have hy_rep : (∑ j, (b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ (Key.Basis A.key))) = y := by
          have h := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [← hy_rep, inner_sub_right, sum_inner, sum_inner]
        have hsum_eq : ∑ j, inner ℝ ((b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ (Key.Basis A.key))) p =
            ∑ j, inner ℝ ((b.repr ⟨y, hy⟩).ofLp j • (b j : EuclideanSpace ℝ (Key.Basis A.key))) v := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, real_inner_smul_left]
          congr 1
          dsimp only [p]
          rw [inner_sum, Finset.sum_eq_single j]
          · rw [real_inner_smul_right]
            have h1 : inner ℝ (b j : EuclideanSpace ℝ (Key.Basis A.key))
                (b j : EuclideanSpace ℝ (Key.Basis A.key)) = 1 := by
              rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal j j, if_pos rfl]
            rw [h1, mul_one]
          · intro i _ hij
            rw [real_inner_smul_right]
            have h0 : inner ℝ (b j : EuclideanSpace ℝ (Key.Basis A.key))
                (b i : EuclideanSpace ℝ (Key.Basis A.key)) = 0 := by
              rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal j i, ite_eq_right hij.symm]
            rw [h0, mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum_eq, sub_self]
      rw [Submodule.mem_sup]
      exact ⟨p, hp, v - p, ⟨Submodule.sub_mem _ hv (hle hp), hvp⟩, by abel⟩
    have hinf : Vgt w ⊓ C w = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v ⟨hv1, _, hv2⟩
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv1 hv2)
    have hfin_add := Submodule.finrank_sup_add_finrank_inf_eq (Vgt w) (C w)
    rw [hsup, hinf, finrank_bot, add_zero, hdim_Vge, hdim_Vgt] at hfin_add
    have hcard_part : (Finset.univ.filter (fun k : Fin N => w ≤ wt k)).card =
        (Finset.univ.filter (fun k : Fin N => w < wt k)).card +
        (Finset.univ.filter (fun k : Fin N => wt k = w)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 => by linarith)]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; rcases lt_or_eq_of_le h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2.symm
      · rintro (h | h)
        · exact h.le
        · exact h.ge
    omega
  have hex_ob : ∀ w : ℝ, ∃ f : {k : Fin N // wt k = w} → EuclideanSpace ℝ (Key.Basis A.key),
      Orthonormal ℝ f ∧ Submodule.span ℝ (Set.range f) = C w := by
    intro w
    let S := Finset.univ.filter (fun k : Fin N => wt k = w)
    let e1 : {k : Fin N // wt k = w} ≃ S :=
      { toFun := fun k => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e2 : S ≃ Fin (Module.finrank ℝ (C w)) :=
      (Fintype.equivFin S).trans (finCongr (by rw [Fintype.card_coe, hdim_C w]))
    let b := stdOrthonormalBasis ℝ (C w)
    refine ⟨fun k => (b (e2 (e1 k)) : EuclideanSpace ℝ (Key.Basis A.key)), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro k1 k2
      have := orthonormal_iff_ite.mp b.orthonormal (e2 (e1 k1)) (e2 (e1 k2))
      simpa [Submodule.coe_inner, (e1.trans e2).injective.eq_iff] using this
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (b (e2 (e1 k))).2
      · intro v hv
        have hrep : (∑ k, (b.repr ⟨v, hv⟩).ofLp k • (b k : EuclideanSpace ℝ (Key.Basis A.key))) = v := by
          have h := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h
        rw [← hrep]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨(e1.trans e2).symm k, by simp⟩
  choose fC hfC_orth hfC_span using hex_ob
  let vecE : Fin N → EuclideanSpace ℝ (Key.Basis A.key) := fun k => fC (wt k) ⟨k, rfl⟩
  have hvecE_orth : Orthonormal ℝ vecE := by
    rw [orthonormal_iff_ite]
    intro k1 k2
    by_cases hw : wt k1 = wt k2
    · have h1 := orthonormal_iff_ite.mp (hfC_orth (wt k1)) ⟨k1, rfl⟩ ⟨k2, hw.symm⟩
      have heq : vecE k2 = fC (wt k1) ⟨k2, hw.symm⟩ := by
        have hcast : ∀ (w1 w2 : ℝ) (h : w1 = w2) (h1 : wt k2 = w1) (h2 : wt k2 = w2),
            fC w2 ⟨k2, h2⟩ = fC w1 ⟨k2, h1⟩ := by rintro w _ rfl _ _; rfl
        exact hcast (wt k1) (wt k2) hw hw.symm rfl
      rw [heq]
      simpa [Subtype.ext_iff] using h1
    · have hne : k1 ≠ k2 := fun h => hw (congrArg wt h)
      rw [ite_eq_right hne]
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · have h1 : vecE k1 ∈ (Vgt (wt k1))ᗮ :=
          (hfC_span (wt k1) ▸ Submodule.subset_span ⟨⟨k1, rfl⟩, rfl⟩ : vecE k1 ∈ C (wt k1)).2
        have h2 : vecE k2 ∈ Vgt (wt k1) := by
          have hm : vecE k2 ∈ Vge (wt k2) :=
            (hfC_span (wt k2) ▸ Submodule.subset_span ⟨⟨k2, rfl⟩, rfl⟩ : vecE k2 ∈ C (wt k2)).1
          exact Submodule.map_mono
            (le_iSup (fun s : {s : ℝ // wt k1 < s} => toSubspace A (x.atCut s.1)) ⟨wt k2, hlt⟩) hm
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal h2 h1
      · have h2 : vecE k2 ∈ (Vgt (wt k2))ᗮ :=
          (hfC_span (wt k2) ▸ Submodule.subset_span ⟨⟨k2, rfl⟩, rfl⟩ : vecE k2 ∈ C (wt k2)).2
        have h1 : vecE k1 ∈ Vgt (wt k2) := by
          have hm : vecE k1 ∈ Vge (wt k1) :=
            (hfC_span (wt k1) ▸ Submodule.subset_span ⟨⟨k1, rfl⟩, rfl⟩ : vecE k1 ∈ C (wt k1)).1
          exact Submodule.map_mono
            (le_iSup (fun s : {s : ℝ // wt k2 < s} => toSubspace A (x.atCut s.1)) ⟨wt k1, hgt⟩) hm
        exact Submodule.inner_right_of_mem_orthogonal h1 h2
  let bvec : Fin N → VecT A := fun k => L.symm (vecE k)
  have hli : LinearIndependent ℝ bvec :=
    hvecE_orth.linearIndependent.map' L.symm.toLinearMap (LinearEquiv.ker L.symm)
  let b := Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi])).ge
  refine ⟨⟨b, wt, hwt_mono⟩, fun t => ?_⟩
  have hle : (⟨b, wt, hwt_mono⟩ : RFil (Key.Basis A.key)).sub t ≤ toSubspace A (x.atCut t) := by
    unfold RFil.sub
    rw [Submodule.span_le]
    rintro _ ⟨k, htk, rfl⟩
    simp only [Module.Basis.coe_mk, b, bvec]
    have hm : vecE k ∈ Vge (wt k) :=
      (hfC_span (wt k) ▸ Submodule.subset_span ⟨⟨k, rfl⟩, rfl⟩ : vecE k ∈ C (wt k)).1
    obtain ⟨v, hv, hveq⟩ := hm
    have hv_eq : L.symm (vecE k) = v := by rw [← hveq]; exact L.symm_apply_apply v
    rw [hv_eq]
    exact toSubspace_mono A (atCut_antitone x htk) hv
  have hfin : Module.finrank ℝ ((⟨b, wt, hwt_mono⟩ : RFil (Key.Basis A.key)).sub t) = dimAt t := by
    let S := Finset.univ.filter (fun k : Fin N => t ≤ wt k)
    have hset : {v : VecT A | ∃ k, t ≤ wt k ∧ b k = v} = Set.range (b ∘ (fun k : S => k.1)) := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_range, Function.comp_apply, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    unfold RFil.sub
    rw [hset, finrank_span_eq_card (b.linearIndependent.comp (fun k : S => k.1) Subtype.val_injective),
        Fintype.card_coe, hdim_card t]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-! ### Pairing formula `pair x (indic (A.full.bound X)) = F.deg (toSubspace A X)` -/

private lemma integral_sub_ite_le (a : ℝ) :
    (∫ t : ℝ, ((if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0)) = a := by
  by_cases ha : 0 ≤ a
  · have hfun : (fun t : ℝ => (if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0) =
        (Set.Ioc 0 a).indicator (fun _ => (1 : ℝ)) := by
      funext t
      rw [Set.indicator_apply]
      by_cases h0 : t ≤ 0
      · have hta : t ≤ a := h0.trans ha
        have hnot : t ∉ Set.Ioc 0 a := fun h => not_lt.mpr h0 h.1
        simp [h0, hta, hnot]
      · push Not at h0
        by_cases hta : t ≤ a
        · have hmem : t ∈ Set.Ioc 0 a := ⟨h0, hta⟩
          simp [not_le.mpr h0, hta, hmem]
        · have hnot : t ∉ Set.Ioc 0 a := fun h => hta h.2
          simp [not_le.mpr h0, hta, hnot]
    rw [hfun, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le ha,
        smul_eq_mul, mul_one, sub_zero]
  · push Not at ha
    have hfun : (fun t : ℝ => (if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0) =
        (Set.Ioc a 0).indicator (fun _ => (-1 : ℝ)) := by
      funext t
      rw [Set.indicator_apply]
      by_cases hta : t ≤ a
      · have h0 : t ≤ 0 := hta.trans ha.le
        have hnot : t ∉ Set.Ioc a 0 := fun h => not_lt.mpr hta h.1
        simp [hta, h0, hnot]
      · push Not at hta
        by_cases h0 : t ≤ 0
        · have hmem : t ∈ Set.Ioc a 0 := ⟨hta, h0⟩
          simp [not_le.mpr hta, h0, hmem]
        · have hnot : t ∉ Set.Ioc a 0 := fun h => h0 h.2
          simp [not_le.mpr hta, h0, hnot]
    rw [hfun, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le ha.le,
        smul_eq_mul]
    ring

lemma pair_eq_deg (A : vectFree.Ob) (x : A.Flag) (F : RFil (Key.Basis A.key))
    (hF : ∀ t, toSubspace A (x.atCut t) = F.sub t)
    {X : vectFree.Cut} (hX : X ≤ A.full) :
    pair x (indic (A.full.bound X)) = F.deg (toSubspace A X) := by
  let N := Fintype.card (Key.Basis A.key)
  let U : Set.Iic A.full := A.full.bound X
  have hU_val : U.1 = X := inf_eq_left.mpr hX
  let W : Submodule ℝ (VecT A) := toSubspace A X
  rw [← integral_layer_pair x (ind U)]
  have hlayer : ∀ t : ℝ, layer (fun V => pair (ind V) (ind U)) x t =
      (Module.finrank ℝ ((W ⊓ F.sub t : Submodule ℝ (VecT A))) : ℝ) -
        if t ≤ (0 : ℝ) then (Module.finrank ℝ W : ℝ) else 0 := by
    intro t
    unfold layer
    dsimp only
    rw [CutTheory.pair_ind, CutTheory.pair_ind, top_inf_eq, len_iic_eq, len_iic_eq]
    have h1 : toSubspace A (cut x t ⊓ U).1 = W ⊓ F.sub t := by
      change toSubspace A (x.atCut t ⊓ U.1) = W ⊓ F.sub t
      rw [toSubspace_inf, hF t, hU_val, inf_comm]
    have h2 : toSubspace A U.1 = W := by rw [hU_val]
    rw [h1, h2]
  simp_rw [hlayer]
  unfold RFil.deg
  split_ifs with hne
  · let g0 : ℝ → ℝ := fun t => (Module.finrank ℝ W : ℝ) *
      ((if t ≤ F.wt ⟨0, hne⟩ then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0)
    let gk : Fin (N - 1) → ℝ → ℝ := fun k =>
      (Set.Ioc (F.wt ⟨k.1, by omega⟩) (F.wt ⟨k.1 + 1, by omega⟩)).indicator
        (fun _ => (Module.finrank ℝ ((W ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (VecT A))) : ℝ))
    have hpt : (fun t : ℝ => (Module.finrank ℝ ((W ⊓ F.sub t : Submodule ℝ (VecT A))) : ℝ) -
        if t ≤ (0 : ℝ) then (Module.finrank ℝ W : ℝ) else 0) =
        fun t => g0 t + ∑ k : Fin (N - 1), gk k t := by
      funext t
      by_cases ht0 : t ≤ F.wt ⟨0, hne⟩
      · have htop : F.sub t = ⊤ := F.sub_top_of_le fun j => ht0.trans (F.mono (Fin.le_def.mpr (Nat.zero_le _)))
        have hsum0 : ∑ k : Fin (N - 1), gk k t = 0 := Finset.sum_eq_zero fun k _ => by
          dsimp [gk]
          rw [Set.indicator_of_notMem]
          intro hmem
          have hle : F.wt ⟨0, hne⟩ ≤ F.wt ⟨k.1, by omega⟩ := F.mono (Fin.le_def.mpr (Nat.zero_le _))
          linarith [hmem.1]
        rw [htop, inf_top_eq, hsum0, add_zero]
        dsimp [g0]
        rw [if_pos ht0]
        split_ifs <;> ring
      · push Not at ht0
        by_cases htn : F.wt ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ < t
        · have hbot : F.sub t = ⊥ := F.sub_bot_of_gt fun j =>
            lt_of_le_of_lt (F.mono (Fin.le_def.mpr (show j.1 ≤ N - 1 by omega))) htn
          have hsum0 : ∑ k : Fin (N - 1), gk k t = 0 := Finset.sum_eq_zero fun k _ => by
            dsimp [gk]
            rw [Set.indicator_of_notMem]
            intro hmem
            have hle : F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ :=
              F.mono (Fin.le_def.mpr (show k.1 + 1 ≤ N - 1 by omega))
            linarith [hmem.2]
          rw [hbot, inf_bot_eq, finrank_bot, Nat.cast_zero, hsum0, add_zero]
          dsimp [g0]
          rw [if_neg (not_le.mpr ht0)]
          split_ifs <;> ring
        · push Not at htn
          -- Pick the smallest index m ≥ 1 with t ≤ F.wt m; then F.wt (m-1) < t ≤ F.wt m!
          let Sge := Finset.univ.filter (fun j : Fin N => t ≤ F.wt j)
          have hSge : Sge.Nonempty := ⟨⟨N - 1, Nat.sub_lt hne zero_lt_one⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htn⟩⟩
          let j0 := Sge.min' hSge
          have hj0_mem : t ≤ F.wt j0 := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
          have hj0_pos : 0 < j0.1 := by
            by_contra h0
            have heq : j0 = ⟨0, hne⟩ := Fin.ext (show j0.1 = 0 by omega)
            rw [heq] at hj0_mem; linarith
          let k0 : Fin (N - 1) := ⟨j0.1 - 1, by omega⟩
          have hk0_succ : (⟨k0.1 + 1, by omega⟩ : Fin N) = j0 := Fin.ext (by dsimp [k0]; omega)
          have hk0_lt : F.wt ⟨k0.1, by omega⟩ < t := by
            by_contra hge; push Not at hge
            have hmem : (⟨k0.1, by omega⟩ : Fin N) ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hmin := Finset.min'_le Sge _ hmem
            change k0.1 ≥ j0.1 at hmin
            dsimp [k0] at hmin; omega
          have hsub_eq : F.sub t = F.sub (F.wt ⟨k0.1 + 1, by omega⟩) := by
            rw [hk0_succ]
            unfold RFil.sub; congr 1; ext v; simp only [Set.mem_setOf_eq]
            constructor
            · rintro ⟨j, htj, rfl⟩
              have hjS : j ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩
              exact ⟨j, F.mono (Finset.min'_le Sge j hjS), rfl⟩
            · rintro ⟨j, hjj, rfl⟩
              exact ⟨j, hj0_mem.trans hjj, rfl⟩
          have hsum_single : ∑ k : Fin (N - 1), gk k t =
              (Module.finrank ℝ ((W ⊓ F.sub (F.wt ⟨k0.1 + 1, by omega⟩) : Submodule ℝ (VecT A))) : ℝ) := by
            rw [Finset.sum_eq_single k0]
            · dsimp [gk]
              rw [Set.indicator_of_mem (show t ∈ Set.Ioc _ _ from ⟨hk0_lt, by rw [hk0_succ]; exact hj0_mem⟩)]
            · intro k _ hk
              dsimp [gk]
              rw [Set.indicator_of_notMem]
              intro hmem
              have hne_val : k.1 ≠ k0.1 := fun h => hk (Fin.ext h)
              rcases lt_or_gt_of_ne hne_val with hlt | hgt
              · have hle : F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt ⟨k0.1, by omega⟩ :=
                  F.mono (Fin.le_def.mpr (show k.1 + 1 ≤ k0.1 by omega))
                linarith [hmem.2]
              · have hle : F.wt j0 ≤ F.wt ⟨k.1, by omega⟩ :=
                  F.mono (Fin.le_def.mpr (show j0.1 ≤ k.1 by dsimp [k0] at hgt; omega))
                linarith [hmem.1]
            · intro h; exact (h (Finset.mem_univ k0)).elim
          rw [hsub_eq, hsum_single]
          dsimp [g0]
          rw [if_neg (not_le.mpr ht0)]
          split_ifs <;> ring
    rw [hpt]
    have hg0_int : Integrable g0 volume := by
      have h1 : Integrable (fun t : ℝ => (if t ≤ F.wt ⟨0, hne⟩ then (1 : ℝ) else 0) -
          if t ≤ (0 : ℝ) then (1 : ℝ) else 0) volume := by
        by_cases h0 : 0 ≤ F.wt ⟨0, hne⟩
        · have heq : (fun t : ℝ => (if t ≤ F.wt ⟨0, hne⟩ then (1 : ℝ) else 0) -
              if t ≤ (0 : ℝ) then (1 : ℝ) else 0) = (Set.Ioc 0 (F.wt ⟨0, hne⟩)).indicator (fun _ => (1 : ℝ)) := by
            funext t; rw [Set.indicator_apply]
            by_cases ht0 : t ≤ 0
            · have hta : t ≤ F.wt ⟨0, hne⟩ := ht0.trans h0
              have hnot : t ∉ Set.Ioc 0 (F.wt ⟨0, hne⟩) := fun h => not_lt.mpr ht0 h.1
              simp [ht0, hta, hnot]
            · push Not at ht0
              by_cases hta : t ≤ F.wt ⟨0, hne⟩
              · simp [not_le.mpr ht0, hta, show t ∈ Set.Ioc 0 (F.wt ⟨0, hne⟩) from ⟨ht0, hta⟩]
              · simp [not_le.mpr ht0, hta, show t ∉ Set.Ioc 0 (F.wt ⟨0, hne⟩) from fun h => hta h.2]
          rw [heq]; exact integrable_indicator_Ioc 0 (F.wt ⟨0, hne⟩) 1
        · push Not at h0
          have heq : (fun t : ℝ => (if t ≤ F.wt ⟨0, hne⟩ then (1 : ℝ) else 0) -
              if t ≤ (0 : ℝ) then (1 : ℝ) else 0) = (Set.Ioc (F.wt ⟨0, hne⟩) 0).indicator (fun _ => (-1 : ℝ)) := by
            funext t; rw [Set.indicator_apply]
            by_cases hta : t ≤ F.wt ⟨0, hne⟩
            · have ht0 : t ≤ 0 := hta.trans h0.le
              have hnot : t ∉ Set.Ioc (F.wt ⟨0, hne⟩) 0 := fun h => not_lt.mpr hta h.1
              simp [hta, ht0, hnot]
            · push Not at hta
              by_cases ht0 : t ≤ 0
              · simp [not_le.mpr hta, ht0, show t ∈ Set.Ioc (F.wt ⟨0, hne⟩) 0 from ⟨hta, ht0⟩]
              · simp [not_le.mpr hta, ht0, show t ∉ Set.Ioc (F.wt ⟨0, hne⟩) 0 from fun h => ht0 h.2]
          rw [heq]; exact integrable_indicator_Ioc (F.wt ⟨0, hne⟩) 0 (-1)
      exact h1.const_mul _
    have hgk_int : ∀ k : Fin (N - 1), Integrable (gk k) volume := fun k =>
      integrable_indicator_Ioc _ _ _
    rw [integral_add hg0_int (integrable_sum_finset Finset.univ gk fun k _ => hgk_int k),
        integral_sum_finset Finset.univ gk fun k _ => hgk_int k]
    have hi0 : ∫ t, g0 t = F.wt ⟨0, hne⟩ * (Module.finrank ℝ W : ℝ) := by
      dsimp [g0]; rw [integral_const_mul, integral_sub_ite_le, mul_comm]
    have hik : ∀ k : Fin (N - 1), ∫ t, gk k t =
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          (Module.finrank ℝ ((W ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (VecT A))) : ℝ) := fun k => by
      dsimp [gk]
      have hle : F.wt ⟨k.1, by omega⟩ ≤ F.wt ⟨k.1 + 1, by omega⟩ :=
        F.mono (Fin.le_def.mpr (Nat.le_succ k.1))
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    rw [hi0]
    simp_rw [hik]
    rfl
  · have h0 : Fintype.card (Key.Basis A.key) = 0 := Nat.eq_zero_of_not_pos hne
    have hE : IsEmpty (Key.Basis A.key) := Fintype.card_eq_zero_iff.mp h0
    have hW0 : Module.finrank ℝ W = 0 := by
      have h := Submodule.finrank_le W; rw [Module.finrank_pi, h0] at h; omega
    have hWinf0 : ∀ t, Module.finrank ℝ ((W ⊓ F.sub t : Submodule ℝ (VecT A))) = 0 := fun t => by
      have h := Submodule.finrank_le (W ⊓ F.sub t); rw [Module.finrank_pi, h0] at h; omega
    simp [hW0, hWinf0]

/-! ### Linear equivalence identifying `(Key.Basis A.key × Key.Basis B.key → ℝ)` with `VecT (A * B)` -/

def kronEquivLin (A B : vectFree.Ob) :
    (Key.Basis A.key × Key.Basis B.key → ℝ) ≃ₗ[ℝ] VecT (A * B) where
  toFun v k := v ((kronEquivLab A B).symm k)
  invFun w p := w (kronEquivLab A B p)
  left_inv v := by funext p; simp
  right_inv w := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kronEquivLin_kronVec (A B : vectFree.Ob) (u : VecT A) (v : VecT B) :
    kronEquivLin A B (RFil.kronVec u v) = VectFree.kronVec u v := rfl

/-- Transport an `RFil` along a finite-set equivalence `e : n ≃ m`. -/
def rfilEquiv {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (F : RFil n) : RFil m where
  basis := (F.basis.map (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).reindex
    (finCongr (Fintype.card_congr e))
  wt := F.wt ∘ (finCongr (Fintype.card_congr e)).symm
  mono := fun k1 k2 hk => F.mono (Fin.le_def.mpr (by simpa using hk))

lemma rfilEquiv_sub {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (F : RFil n) (t : ℝ) :
    (rfilEquiv e F).sub t = (F.sub t).map (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap := by
  unfold RFil.sub rfilEquiv
  rw [Submodule.map_span]
  congr 1; ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Function.comp_apply]
  let ec := finCongr (Fintype.card_congr e)
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨F.basis (ec.symm k), ⟨ec.symm k, hk, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨ec j, by simpa [ec] using hj, by simp [ec]⟩

lemma rfilEquiv_deg {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (F : RFil n) (U : Submodule ℝ (m → ℝ)) :
    (rfilEquiv e F).deg U =
      F.deg (U.map (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap) := by
  let eLin : (n → ℝ) ≃ₗ[ℝ] (m → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let eInv : (m → ℝ) ≃ₗ[ℝ] (n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  have hcard : Fintype.card n = Fintype.card m := Fintype.card_congr e
  have hdimU : Module.finrank ℝ U = Module.finrank ℝ (U.map eInv.toLinearMap) :=
    (Submodule.equivMapOfInjective eInv.toLinearMap eInv.injective U).finrank_eq
  have hdim_inf : ∀ t : ℝ,
      Module.finrank ℝ ((U ⊓ (rfilEquiv e F).sub t : Submodule ℝ (m → ℝ))) =
      Module.finrank ℝ ((U.map eInv.toLinearMap ⊓ F.sub t : Submodule ℝ (n → ℝ))) := by
    intro t
    rw [(Submodule.equivMapOfInjective eInv.toLinearMap eInv.injective _).finrank_eq]
    have hsub : (U ⊓ (rfilEquiv e F).sub t).map eInv.toLinearMap = U.map eInv.toLinearMap ⊓ F.sub t := by
      rw [rfilEquiv_sub]
      ext w
      simp only [Submodule.mem_map, Submodule.mem_inf]
      constructor
      · rintro ⟨u, ⟨huU, ⟨v, hvF, hvu⟩⟩, rfl⟩
        refine ⟨⟨u, huU, rfl⟩, ?_⟩
        have hEq : eInv.toLinearMap u = v := by
          rw [← hvu]; funext i; simp [eInv, eLin, LinearEquiv.funCongrLeft]
        rwa [hEq]
      · rintro ⟨⟨u, huU, huw⟩, hwF⟩
        refine ⟨u, ⟨huU, ⟨w, hwF, ?_⟩⟩, huw⟩
        rw [← huw]; funext j; simp [eInv, eLin, LinearEquiv.funCongrLeft]
    rw [hsub]
  unfold RFil.deg
  by_cases hne : 0 < Fintype.card m
  · have hne' : 0 < Fintype.card n := by omega
    rw [dif_pos hne, dif_pos hne', hdimU]
    have hwt0 : (rfilEquiv e F).wt ⟨0, hne⟩ = F.wt ⟨0, hne'⟩ := rfl
    rw [hwt0]
    congr 1
    refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (Fintype.card n - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun k1 _ k2 _ h => Fin.ext (congrArg (Fin.val (n := Fintype.card n - 1)) h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => ?_)
    have hw1 : (rfilEquiv e F).wt ⟨k.1 + 1, by omega⟩ = F.wt ⟨k.1 + 1, by omega⟩ := rfl
    have hw0 : (rfilEquiv e F).wt ⟨k.1, by omega⟩ = F.wt ⟨k.1, by omega⟩ := rfl
    rw [hw1, hw0, hdim_inf]
  · have hne' : ¬ 0 < Fintype.card n := by omega
    rw [dif_neg hne, dif_neg hne']

/-! ### Tensor of cuts and tensor of flags in `vectFree` -/

lemma mulCut_ofSubspace_eq (A B : vectFree.Ob) (U : Submodule ℝ (VecT A)) (V : Submodule ℝ (VecT B)) :
    ofSubspace A U * ofSubspace B V =
      ofSubspace (A * B) (Submodule.span ℝ {w : VecT (A * B) | ∃ u ∈ U, ∃ v ∈ V, VectFree.kronVec u v = w}) := by
  change mulCut (ofSubspace A U) (ofSubspace B V) = _
  apply Cut.sg_injective
  apply le_antisymm
  · change AddSubgroup.closure (mulGen (ofSubspace A U) (ofSubspace B V)) ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
    by_cases hXA : X = A
    · subst hXA
      by_cases hYB : Y = B
      · subst hYB
        have huU : u ∈ U := by simpa [ofSubspace, singleEl_apply_same] using hu.2
        have hvV : v ∈ V := by simpa [ofSubspace, singleEl_apply_same] using hv.2
        refine ⟨singleEl_mem_fiberSub _ _, ?_⟩
        rw [singleEl_apply_same]
        exact Submodule.subset_span ⟨u, huU, v, hvV, rfl⟩
      · have hv0 : v = 0 := by
          have := hv.1 Y hYB; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hv0, kronVec_zero_right, singleEl_zero]; exact AddSubgroup.zero_mem _
    · have hu0 : u = 0 := by
        have := hu.1 X hXA; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
      rw [hu0, kronVec_zero_left, singleEl_zero]; exact AddSubgroup.zero_mem _
  · intro x hx
    rw [eq_singleEl_of_mem_fiberSub hx.1]
    have hmem := hx.2
    refine Submodule.span_induction ?_ (by rw [singleEl_zero]; exact AddSubgroup.zero_mem _)
      (fun a b _ _ ha hb => by rw [singleEl_add]; exact AddSubgroup.add_mem _ ha hb)
      (fun c a _ ha => by
        rw [singleEl_smul]
        exact (mulCut (ofSubspace A U) (ofSubspace B V)).adm.2.1 c _ ha) hmem
    rintro _ ⟨u, huU, v, hvV, rfl⟩
    exact AddSubgroup.subset_closure ⟨A, B, u, v,
      ⟨singleEl_mem_fiberSub A u, by simpa [singleEl_apply_same] using huU⟩,
      ⟨singleEl_mem_fiberSub B v, by simpa [singleEl_apply_same] using hvV⟩, rfl⟩

lemma tensorFlag_atCut (A B : vectFree.Ob) (x : A.Flag) (y : B.Flag)
    (F : RFil (Key.Basis A.key)) (G : RFil (Key.Basis B.key))
    (hF : ∀ t, toSubspace A (x.atCut t) = F.sub t)
    (hG : ∀ t, toSubspace B (y.atCut t) = G.sub t) :
    ∀ t : ℝ, toSubspace (A * B) ((A.tensorFlag B x y).atCut t) =
      (rfilEquiv (kronEquivLab A B) (F.tensor G)).sub t := by
  let N := Fintype.card (Key.Basis A.key)
  let M := Fintype.card (Key.Basis B.key)
  let FG : RFil (Key.Basis (A * B).key) := rfilEquiv (kronEquivLab A B) (F.tensor G)
  -- Basis vectors b_{a,b} = VectFree.kronVec (F.basis a) (G.basis b) of VecT (A * B)
  let bvec : Fin N × Fin M → VecT (A * B) := fun p => VectFree.kronVec (F.basis p.1) (G.basis p.2)
  have hli_b : LinearIndependent ℝ bvec := by
    have hli0 : LinearIndependent ℝ (fun p : Fin N × Fin M => RFil.kronVec (F.basis p.1) (G.basis p.2)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hinner : ∀ (j : Key.Basis B.key) (a : Fin N), ∑ b : Fin M, c (a, b) * G.basis b j = 0 := by
        intro j
        have hlin1 : ∑ a : Fin N, (∑ b : Fin M, c (a, b) * G.basis b j) • F.basis a = 0 := by
          funext i
          have hi := congrFun hc (i, j)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          rw [Fintype.sum_prod_type] at hi
          rw [← hi]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by simp [RFil.kronVec]; ring
        exact Fintype.linearIndependent_iff.mp F.basis.linearIndependent _ hlin1
      intro ⟨a, b⟩
      have hlin2 : ∑ b' : Fin M, c (a, b') • G.basis b' = 0 := by
        funext j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hinner j a
      exact Fintype.linearIndependent_iff.mp G.basis.linearIndependent _ hlin2 b
    exact hli0.map' (kronEquivLin A B).toLinearMap (LinearEquiv.ker (kronEquivLin A B))
  let bBas : Module.Basis (Fin N × Fin M) ℝ (VecT (A * B)) :=
    Module.Basis.mk hli_b (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli_b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Module.finrank_pi, ← Fintype.card_prod]
      exact Fintype.card_congr (kronEquivLab A B))).ge
  -- Span of coordinate subsets forms a distributive sublattice (Patch D)
  let subOf : Finset (Fin N × Fin M) → Submodule ℝ (VecT (A * B)) :=
    fun I => Submodule.span ℝ (bBas '' (I : Set (Fin N × Fin M)))
  have hsubOf_inter : ∀ I J : Finset (Fin N × Fin M), subOf I ⊓ subOf J = subOf (I ∩ J) := by
    intro I J
    have hsupp : ∀ (K : Finset (Fin N × Fin M)) (v : VecT (A * B)),
        v ∈ subOf K → ∀ p, p ∉ K → bBas.repr v p = 0 := by
      intro K v hv
      refine Submodule.span_induction ?_ (by simp)
        (fun u w _ _ hu hw p hp => by simp [hu p hp, hw p hp])
        (fun c u _ hu p hp => by simp [hu p hp]) hv
      rintro _ ⟨q, hq, rfl⟩ p hp
      rw [bBas.repr_self, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact (hp hq).elim
      · rfl
    apply le_antisymm
    · intro v ⟨hvI, hvJ⟩
      have hv_eq : v = ∑ p ∈ I ∩ J, bBas.repr v p • bBas p := by
        conv_lhs => rw [← bBas.sum_repr v]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        rw [Finset.mem_inter, not_and_or] at hp
        rcases hp with hI | hJ
        · rw [hsupp I v hvI p hI, zero_smul]
        · rw [hsupp J v hvJ p hJ, zero_smul]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · exact le_inf
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  have hsubOf_union : ∀ I J : Finset (Fin N × Fin M), subOf I ⊔ subOf J = subOf (I ∪ J) := by
    intro I J
    simp only [subOf, Finset.coe_union, Set.image_union, Submodule.span_union]
  let cutOf : Finset (Fin N × Fin M) → Set.Iic (A * B).full :=
    fun I => (A * B).full.bound (ofSubspace (A * B) (subOf I))
  have hcutOf_val : ∀ I, (cutOf I).1 = ofSubspace (A * B) (subOf I) := fun I =>
    inf_eq_left.mpr (ofSubspace_le_full (A * B) (subOf I))
  have hcutOf_inf : ∀ I J, cutOf I ⊓ cutOf J = cutOf (I ∩ J) := fun I J =>
    Subtype.ext (by
      change (cutOf I).1 ⊓ (cutOf J).1 = (cutOf (I ∩ J)).1
      rw [hcutOf_val, hcutOf_val, hcutOf_val, ← ofSubspace_inf, hsubOf_inter])
  have hcutOf_sup : ∀ I J, cutOf I ⊔ cutOf J = cutOf (I ∪ J) := fun I J =>
    Subtype.ext (by
      change (cutOf I).1 ⊔ (cutOf J).1 = (cutOf (I ∪ J)).1
      rw [hcutOf_val, hcutOf_val, hcutOf_val, ← ofSubspace_sup, hsubOf_union])
  let D : Set (Set.Iic (A * B).full) := Set.range cutOf
  have hD_patch : Patch D := by
    refine ⟨⟨∅, Subtype.ext (by change (cutOf ∅).1 = ⊥; rw [hcutOf_val]; simp [subOf, ofSubspace_bot])⟩,
      ⟨Finset.univ, Subtype.ext (by
        change (cutOf Finset.univ).1 = (A * B).full
        rw [hcutOf_val]; simp [subOf, bBas.span_eq, ofSubspace_top])⟩,
      ?_, ?_, ?_⟩
    · rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩; exact ⟨I ∩ J, (hcutOf_inf I J).symm⟩
    · rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩; exact ⟨I ∪ J, (hcutOf_sup I J).symm⟩
    · rintro _ _ _ ⟨I, rfl⟩ ⟨J, rfl⟩ ⟨K, rfl⟩
      rw [hcutOf_sup, hcutOf_inf, hcutOf_inf, hcutOf_inf, hcutOf_sup, Finset.inter_union_distrib_left]
  -- Build target flag z from FG, and identify cuts of x_L, y_R, z in D!
  let G0 : RFil (Key.Basis B.key) := ⟨G.basis, fun _ => (0 : ℝ), monotone_const⟩
  let F0 : RFil (Key.Basis A.key) := ⟨F.basis, fun _ => (0 : ℝ), monotone_const⟩
  let FL : RFil (Key.Basis (A * B).key) := rfilEquiv (kronEquivLab A B) (F.tensor G0)
  let FR : RFil (Key.Basis (A * B).key) := rfilEquiv (kronEquivLab A B) (F0.tensor G)
  let xL : (A * B).Flag := A.lFlag B x
  let yR : (A * B).Flag := A.rFlag B y
  let z : (A * B).Flag := (A * B).ofCuts (fun t => ofSubspace (A * B) (FG.sub t))
  have hFG_sub : ∀ t : ℝ, FG.sub t = subOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ F.wt p.1 + G.wt p.2) := by
    intro t
    dsimp only [FG, subOf]
    rw [rfilEquiv_sub, RFil.tensor_sub, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨(a, b), hab, by funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨RFil.kronVec (F.basis a) (G.basis b), ⟨a, b, hab, rfl⟩, ?_⟩
      funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]
  have hFL_sub : ∀ t : ℝ, FL.sub t = subOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ F.wt p.1) := by
    intro t
    dsimp only [FL, subOf]
    rw [rfilEquiv_sub, RFil.tensor_sub, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, G0, add_zero]
    constructor
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨(a, b), hab, by funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨RFil.kronVec (F.basis a) (G.basis b), ⟨a, b, hab, rfl⟩, ?_⟩
      funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]
  have hFR_sub : ∀ t : ℝ, FR.sub t = subOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ G.wt p.2) := by
    intro t
    dsimp only [FR, subOf]
    rw [rfilEquiv_sub, RFil.tensor_sub, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, F0, zero_add]
    constructor
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨(a, b), hab, by funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨RFil.kronVec (F.basis a) (G.basis b), ⟨a, b, hab, rfl⟩, ?_⟩
      funext k; simp [bBas, bvec, LinearEquiv.funCongrLeft, VectFree.kronVec, RFil.kronVec]
  have hspan_box : ∀ (S1 : Submodule ℝ (VecT A)) (S2 : Submodule ℝ (VecT B))
      (I1 : Finset (Fin N)) (I2 : Finset (Fin M)),
      S1 = Submodule.span ℝ (F.basis '' (I1 : Set (Fin N))) →
      S2 = Submodule.span ℝ (G.basis '' (I2 : Set (Fin M))) →
      Submodule.span ℝ {w : VecT (A * B) | ∃ u ∈ S1, ∃ v ∈ S2, VectFree.kronVec u v = w} =
        subOf (I1 ×ˢ I2) := by
    intro S1 S2 I1 I2 h1 h2
    rw [h1, h2]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      refine Submodule.span_induction ?_
        (by rw [kronVec_zero_left]; exact Submodule.zero_mem _)
        (fun x1 x2 _ _ hx1 hx2 => by rw [kronVec_add_left]; exact Submodule.add_mem _ hx1 hx2)
        (fun c x1 _ hx1 => by rw [kronVec_smul_left]; exact Submodule.smul_mem _ c hx1) hu
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_
        (by rw [kronVec_zero_right]; exact Submodule.zero_mem _)
        (fun y1 y2 _ _ hy1 hy2 => by rw [kronVec_add_right]; exact Submodule.add_mem _ hy1 hy2)
        (fun c y1 _ hy1 => by
          have : VectFree.kronVec (F.basis a) (c • y1) = c • VectFree.kronVec (F.basis a) y1 := by
            funext k; simp [VectFree.kronVec]; ring
          rw [this]; exact Submodule.smul_mem _ c hy1) hv
      rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by simp [bBas, bvec]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      have hab' := Finset.mem_product.mp hab
      exact Submodule.subset_span ⟨F.basis a, Submodule.subset_span ⟨a, hab'.1, rfl⟩,
        G.basis b, Submodule.subset_span ⟨b, hab'.2, rfl⟩, by simp [bBas, bvec]⟩
  have hxL_cut : ∀ t : ℝ, cut xL t = cutOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ F.wt p.1) := by
    have hfun : (fun t : ℝ => (A * B).full.bound (x.atCut t * B.full)) =
        fun t => (A * B).full.bound (ofSubspace (A * B) (FL.sub t)) := by
      funext t
      have hx_eq : x.atCut t = ofSubspace A (F.sub t) := by
        rw [← hF t, ofSubspace_toSubspace (x.atCut_le t)]
      rw [hx_eq, ← ofSubspace_top B, mulCut_ofSubspace_eq, hFL_sub t]
      have hFsub : F.sub t = Submodule.span ℝ (F.basis '' ((Finset.univ.filter fun a : Fin N => t ≤ F.wt a : Finset (Fin N)) : Set (Fin N))) := by
        unfold RFil.sub; congr 1; ext v
        simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hGtop : (⊤ : Submodule ℝ (VecT B)) = Submodule.span ℝ (G.basis '' ((Finset.univ : Finset (Fin M)) : Set (Fin M))) := by
        simp [G.basis.span_eq]
      rw [hspan_box _ _ _ _ hFsub hGtop]
      have hset_eq : (Finset.univ.filter fun a : Fin N => t ≤ F.wt a) ×ˢ (Finset.univ : Finset (Fin M)) =
          Finset.univ.filter fun p : Fin N × Fin M => t ≤ F.wt p.1 := by
        ext ⟨a, b⟩; simp
      rw [hset_eq]
    intro t
    have hc : cut xL = fun s => (A * B).full.bound (ofSubspace (A * B) (FL.sub s)) := by
      dsimp only [xL, Ob.lFlag, Ob.ofCuts, Cut.ofCuts]
      rw [hfun]
      exact cut_assemble (sub_isFil_of_rfil (A * B) FL)
    rw [congrFun hc t, hFL_sub t]
  have hyR_cut : ∀ t : ℝ, cut yR t = cutOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ G.wt p.2) := by
    have hfun : (fun t : ℝ => (A * B).full.bound (A.full * y.atCut t)) =
        fun t => (A * B).full.bound (ofSubspace (A * B) (FR.sub t)) := by
      funext t
      have hy_eq : y.atCut t = ofSubspace B (G.sub t) := by
        rw [← hG t, ofSubspace_toSubspace (y.atCut_le t)]
      rw [hy_eq, ← ofSubspace_top A, mulCut_ofSubspace_eq, hFR_sub t]
      have hFtop : (⊤ : Submodule ℝ (VecT A)) = Submodule.span ℝ (F.basis '' ((Finset.univ : Finset (Fin N)) : Set (Fin N))) := by
        simp [F.basis.span_eq]
      have hGsub : G.sub t = Submodule.span ℝ (G.basis '' ((Finset.univ.filter fun b : Fin M => t ≤ G.wt b : Finset (Fin M)) : Set (Fin M))) := by
        unfold RFil.sub; congr 1; ext v
        simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hspan_box _ _ _ _ hFtop hGsub]
      have hset_eq : (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter fun b : Fin M => t ≤ G.wt b) =
          Finset.univ.filter fun p : Fin N × Fin M => t ≤ G.wt p.2 := by
        ext ⟨a, b⟩; simp
      rw [hset_eq]
    intro t
    have hc : cut yR = fun s => (A * B).full.bound (ofSubspace (A * B) (FR.sub s)) := by
      dsimp only [yR, Ob.rFlag, Ob.ofCuts, Cut.ofCuts]
      rw [hfun]
      exact cut_assemble (sub_isFil_of_rfil (A * B) FR)
    rw [congrFun hc t, hFR_sub t]
  have hz_cut : ∀ t : ℝ, cut z t = cutOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ F.wt p.1 + G.wt p.2) := by
    intro t
    have hc : cut z = fun s => (A * B).full.bound (ofSubspace (A * B) (FG.sub s)) := by
      dsimp only [z, Ob.ofCuts, Cut.ofCuts]
      exact cut_assemble (sub_isFil_of_rfil (A * B) FG)
    rw [congrFun hc t, hFG_sub t]
  -- Embed supported (closure D) into a maximal flat S and obtain ScoreLaw S μ 1
  obtain ⟨S, hDS, hS_max⟩ := (patch_flat (X := (A * B).Flag) hD_patch).exists_max
  obtain ⟨μ, hμ⟩ := hS_max.scores
  haveI : IsFiniteMeasure μ := hμ.finite
  have hxL_S : xL ∈ S := hDS fun t => subset_closure ⟨_, (hxL_cut t).symm⟩
  have hyR_S : yR ∈ S := hDS fun t => subset_closure ⟨_, (hyR_cut t).symm⟩
  have hz_S : z ∈ S := hDS fun t => subset_closure ⟨_, (hz_cut t).symm⟩
  have hcadd_S : cadd xL yR ∈ S := hS_max.flat.cadd_mem hxL_S hyR_S
  have hind_D : ∀ I : Finset (Fin N × Fin M), ind (cutOf I) ∈ S := fun I =>
    hDS fun t => by
      rw [cut_ind]
      split_ifs
      · exact subset_closure hD_patch.top_mem
      · exact subset_closure ⟨I, rfl⟩
      · exact subset_closure hD_patch.bot_mem
  -- Show ω (cadd xL yR) =ᵐ[μ] ω z by partitioning univ into 1D atoms seen (cutOf {p})
  have hcov_univ : ∀ᵐ ω ∂μ, ∃ p : Fin N × Fin M, ω ∈ seen (cutOf {p}) := by
    have hunion : ∀ (K : Finset (Fin N × Fin M)),
        seen (cutOf K) =ᵐ[μ] ⋃ p ∈ K, seen (cutOf {p}) := by
      intro K
      classical
      induction K using Finset.induction_on with
      | empty =>
        have hbot : cutOf ∅ = ⊥ := Subtype.ext (by rw [hcutOf_val]; simp [subOf, ofSubspace_bot])
        rw [hbot]; simpa using hμ.seen_bot
      | insert p K hp ih =>
        have hsup : cutOf (insert p K) = cutOf {p} ⊔ cutOf K := by
          rw [Finset.insert_eq, hcutOf_sup]
        rw [hsup]
        have h1 := hμ.seen_sup (hind_D {p}) (hind_D K)
        have h2 : (seen (cutOf {p}) ∪ seen (cutOf K) : Set ((A * B).Flag → ℝ)) =ᵐ[μ]
            seen (cutOf {p}) ∪ ⋃ q ∈ K, seen (cutOf {q}) := by
          filter_upwards [ih] with ω hω
          exact or_congr_right hω
        have h3 : (seen (cutOf {p}) ∪ ⋃ q ∈ K, seen (cutOf {q}) : Set ((A * B).Flag → ℝ)) =
            ⋃ q ∈ insert p K, seen (cutOf {q}) := by
          ext ω; simp
        exact h1.trans (h2.trans (Filter.Eventually.of_forall fun ω => by rw [h3]))
    have htop : cutOf Finset.univ = ⊤ :=
      Subtype.ext (by rw [hcutOf_val]; simp [subOf, bBas.span_eq, ofSubspace_top])
    have htop_ae : (Set.univ : Set ((A * B).Flag → ℝ)) =ᵐ[μ] ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin M)), seen (cutOf {p}) :=
      hμ.seen_top.symm.trans (htop ▸ hunion Finset.univ)
    filter_upwards [htop_ae] with ω hω
    have hmem : ω ∈ ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin M)), seen (cutOf {p}) := hω.mp trivial
    simpa using hmem
  have hae_eval_flag : ∀ (u : (A * B).Flag) (f : Fin N × Fin M → ℝ),
      u ∈ S →
      (∀ t : ℝ, cut u t = cutOf (Finset.univ.filter fun p : Fin N × Fin M => t ≤ f p)) →
      ∀ p : Fin N × Fin M, ∀ᵐ ω ∂μ, ω ∈ seen (cutOf {p}) → ω u = f p := by
    intro u f hu hucut p
    have hge : ∀ᵐ ω ∂μ, ω ∈ seen (cutOf {p}) → f p ≤ ω u := by
      have hle : cutOf {p} ≤ cut u (f p) := by
        rw [hucut (f p)]
        have hsub : ({p} : Finset _) ⊆ Finset.univ.filter fun q => f p ≤ f q := by simp
        have hinf : cutOf {p} ⊓ cutOf (Finset.univ.filter fun q => f p ≤ f q) = cutOf {p} := by
          rw [hcutOf_inf, Finset.inter_eq_left.mpr hsub]
        exact inf_eq_left.mp hinf
      have hinf_ae := hμ.seen_inf (hind_D {p}) (hS_max.cut_mem hu (f p))
      rw [inf_eq_left.mpr hle] at hinf_ae
      have hcut_ae := hμ.seen_cut hu (f p)
      filter_upwards [hinf_ae, hcut_ae] with ω h1 h2 hmem
      have hmem2 : ω ∈ seen (cut u (f p)) := (h1.mp hmem).2
      exact h2.mp hmem2
    have hlt_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, ω ∈ seen (cutOf {p}) → ω u < f p + 1 / ((k : ℝ) + 1) := by
      intro k
      let t := f p + 1 / ((k : ℝ) + 1)
      have hdisj : cutOf {p} ⊓ cut u t = ⊥ := by
        rw [hucut t, hcutOf_inf]
        have hempty : ({p} : Finset _) ∩ Finset.univ.filter (fun q => t ≤ f q) = ∅ := by
          ext q; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          rintro rfl hle
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        rw [hempty]
        exact Subtype.ext (by rw [hcutOf_val]; simp [subOf, ofSubspace_bot])
      have hinf_ae := hμ.seen_inf (hind_D {p}) (hS_max.cut_mem hu t)
      rw [hdisj] at hinf_ae
      have hcut_ae := hμ.seen_cut hu t
      filter_upwards [hinf_ae, hμ.seen_bot, hcut_ae] with ω h1 h2 h3 hmem
      by_contra hge_t; push Not at hge_t
      have hmem_t : ω ∈ seen (cut u t) := h3.mpr hge_t
      have hmem_bot : ω ∈ seen (⊥ : Set.Iic (A * B).full) := h1.mpr ⟨hmem, hmem_t⟩
      exact h2.mp hmem_bot
    filter_upwards [hge, ae_all_iff.mpr hlt_k] with ω hge_ω hlt_ω hmem
    apply le_antisymm _ (hge_ω hmem)
    by_contra hgt; push Not at hgt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    linarith [hlt_ω k hmem]
  have hae_xL := ae_all_iff.mpr (hae_eval_flag xL (fun p => F.wt p.1) hxL_S hxL_cut)
  have hae_yR := ae_all_iff.mpr (hae_eval_flag yR (fun p => G.wt p.2) hyR_S hyR_cut)
  have hae_z := ae_all_iff.mpr (hae_eval_flag z (fun p => F.wt p.1 + G.wt p.2) hz_S hz_cut)
  have hae_eq : ∀ᵐ ω ∂μ, ω (cadd xL yR) = ω z := by
    filter_upwards [hμ.ae_cadd hxL_S hyR_S, hcov_univ, hae_xL, hae_yR, hae_z] with ω hcadd ⟨p, hp⟩ hx hy hz
    rw [hcadd, hx p hp, hy p hp, hz p hp]
  -- Conclude cut (cadd xL yR) t = cut z t for all t!
  have hcut_eq : ∀ t : ℝ, cut (cadd xL yR) t = cut z t := by
    intro t
    let U1 := cut (cadd xL yR) t
    let U2 := cut z t
    have hU1_S : ind U1 ∈ S := hS_max.cut_mem hcadd_S t
    have hU2_S : ind U2 ∈ S := hS_max.cut_mem hz_S t
    have hseen_eq : seen U1 =ᵐ[μ] seen U2 := by
      filter_upwards [hμ.seen_cut hcadd_S t, hμ.seen_cut hz_S t, hae_eq] with ω h1 h2 heq
      exact h1.trans ((by simp [heq] : (t ≤ ω (cadd xL yR)) ↔ (t ≤ ω z)).trans h2.symm)
    have hinf_ae : seen (U1 ⊓ U2) =ᵐ[μ] seen U1 := by
      filter_upwards [hμ.seen_inf hU1_S hU2_S, hseen_eq] with ω h1 h2
      exact h1.trans ⟨fun h => h.1, fun h => ⟨h, h2.mp h⟩⟩
    have hinf_ae2 : seen (U1 ⊓ U2) =ᵐ[μ] seen U2 := hinf_ae.trans hseen_eq
    have hU12_S : ind (U1 ⊓ U2) ∈ S := by
      have hpatch := hS_max.patch
      exact hpatch.inf_mem hU1_S hU2_S
    have hlen1 : len (U1 ⊓ U2) = len U1 := by
      have h1 := hμ.measure_seen hU12_S
      have h2 := hμ.measure_seen hU1_S
      have h3 : μ.real (seen (U1 ⊓ U2)) = μ.real (seen U1) := by
        rw [Measure.real, Measure.real, measure_congr hinf_ae]
      linarith
    have hlen2 : len (U1 ⊓ U2) = len U2 := by
      have h1 := hμ.measure_seen hU12_S
      have h2 := hμ.measure_seen hU2_S
      have h3 : μ.real (seen (U1 ⊓ U2)) = μ.real (seen U2) := by
        rw [Measure.real, Measure.real, measure_congr hinf_ae2]
      linarith
    have heq1 : U1 ⊓ U2 = U1 := eq_of_len_eq inf_le_left hlen1
    have heq2 : U1 ⊓ U2 = U2 := eq_of_len_eq inf_le_right hlen2
    exact heq1.symm.trans heq2
  intro t
  have htf : A.tensorFlag B x y = z := cut_ext hcut_eq
  rw [htf]
  change toSubspace (A * B) (cut z t).1 = FG.sub t
  rw [hz_cut t, hcutOf_val, toSubspace_ofSubspace, hFG_sub t]

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFlagBridge
