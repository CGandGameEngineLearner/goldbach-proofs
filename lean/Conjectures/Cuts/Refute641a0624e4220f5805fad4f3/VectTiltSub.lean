import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFilA
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFil

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltSub

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

/-! ### SLaw call formulas and injectivity -/

lemma slaw_call_injective {a b : SLaw} (h : a.call = b.call) : a = b :=
  SLaw.ext (HeckeWeil.AR.Strike.ext a.integrable b.integrable (congrFun h))

lemma slaw_call_zero (t : ℝ) : (0 : SLaw).call t = 0 := by
  simp [SLaw.call]

lemma slaw_call_dirac (a t : ℝ) : (SLaw.dirac a).call t = max (a - t) 0 := by
  simp [SLaw.call, SLaw.dirac]

lemma slaw_call_smul (c : ℝ≥0) (a : SLaw) (t : ℝ) :
    (c • a).call t = (c : ℝ) * a.call t := by
  change ∫ x, max (x - t) 0 ∂((c : ℝ≥0∞) • a.μ) = (c : ℝ) * ∫ x, max (x - t) 0 ∂a.μ
  rw [integral_smul_measure]
  simp [smul_eq_mul]

lemma slaw_call_add (a b : SLaw) (t : ℝ) :
    (a + b).call t = a.call t + b.call t := by
  change ∫ x, max (x - t) 0 ∂(a.μ + b.μ) = _
  exact integral_add_measure
    (HeckeWeil.AR.Strike.payoff a.integrable t)
    (HeckeWeil.AR.Strike.payoff b.integrable t)

lemma slaw_call_sum {ι : Type 0} (s : Finset ι) (f : ι → SLaw) (t : ℝ) :
    (∑ i ∈ s, f i).call t = ∑ i ∈ s, (f i).call t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slaw_call_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, slaw_call_add, ih, Finset.sum_insert ha]

lemma slaw_dirac_mul (a b : ℝ) :
    SLaw.dirac a * SLaw.dirac b = SLaw.dirac (a + b) := by
  apply SLaw.ext
  change (Measure.dirac a).conv (Measure.dirac b) = Measure.dirac (a + b)
  unfold Measure.conv
  rw [Measure.dirac_prod_dirac]
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := (continuous_fst.add continuous_snd).measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
  rfl

def finSLaw {p : ℕ} (w : Fin p → ℕ) (μ : Fin p → ℝ) : SLaw :=
  ∑ j : Fin p, ((w j : ℝ≥0)) • SLaw.dirac (μ j)

lemma finSLaw_call {p : ℕ} (w : Fin p → ℕ) (μ : Fin p → ℝ) (t : ℝ) :
    (finSLaw w μ).call t = ∑ j : Fin p, (w j : ℝ) * max (μ j - t) 0 := by
  unfold finSLaw
  rw [slaw_call_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slaw_call_smul, slaw_call_dirac]
  simp

lemma finSLaw_mul_call {p q : ℕ} (w1 : Fin p → ℕ) (μ : Fin p → ℝ)
    (w2 : Fin q → ℕ) (ν : Fin q → ℝ) (t : ℝ) :
    (finSLaw w1 μ * finSLaw w2 ν).call t =
      ∑ j : Fin p, ∑ k : Fin q, (w1 j : ℝ) * (w2 k : ℝ) * max (μ j + ν k - t) 0 := by
  have hmul : finSLaw w1 μ * finSLaw w2 ν =
      ∑ j : Fin p, ∑ k : Fin q, ((w1 j * w2 k : ℕ) : ℝ≥0) • SLaw.dirac (μ j + ν k) := by
    unfold finSLaw
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, slaw_dirac_mul, Nat.cast_mul]
  rw [hmul, slaw_call_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slaw_call_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slaw_call_smul, slaw_call_dirac]
  simp [Nat.cast_mul]

/-! ### Integral formula, supermodularity, and equivalence invariance for RFil.deg -/

private lemma integrable_indicator_Ioc_sub (a b c : ℝ) :
    Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => c)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))

private lemma integrable_sum_sub {ι : Type 0} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t => ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_sub {ι : Type 0} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_sub s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integral_sub_ite_le_sub (a : ℝ) :
    (∫ t : ℝ, ((if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0)) = a := by
  by_cases ha : 0 ≤ a
  · have hfn : (fun t : ℝ => (if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0) =
        (Set.Ioc 0 a).indicator (fun _ => (1 : ℝ)) := by
      funext t; rw [Set.indicator_apply]
      by_cases ht0 : t ≤ 0
      · have hta : t ≤ a := ht0.trans ha
        have hnot : t ∉ Set.Ioc 0 a := fun h => not_lt.mpr ht0 h.1
        simp [ht0, hta, hnot]
      · push Not at ht0
        by_cases hta : t ≤ a
        · simp [not_le.mpr ht0, hta, show t ∈ Set.Ioc 0 a from ⟨ht0, hta⟩]
        · simp [not_le.mpr ht0, hta, show t ∉ Set.Ioc 0 a from fun h => hta h.2]
    rw [hfn, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le ha]
    simp
  · push Not at ha
    have hfn : (fun t : ℝ => (if t ≤ a then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0) =
        (Set.Ioc a 0).indicator (fun _ => (-1 : ℝ)) := by
      funext t; rw [Set.indicator_apply]
      by_cases hta : t ≤ a
      · have ht0 : t ≤ 0 := hta.trans ha.le
        have hnot : t ∉ Set.Ioc a 0 := fun h => not_lt.mpr hta h.1
        simp [hta, ht0, hnot]
      · push Not at hta
        by_cases ht0 : t ≤ 0
        · simp [not_le.mpr hta, ht0, show t ∈ Set.Ioc a 0 from ⟨hta, ht0⟩]
        · simp [not_le.mpr hta, ht0, show t ∉ Set.Ioc a 0 from fun h => ht0 h.2]
    rw [hfn, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le ha.le]
    simp

section RFilBasic

variable {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def rfilIntegrand (F : RFil n) (U : Submodule ℝ (n → ℝ)) (t : ℝ) : ℝ :=
  (Module.finrank ℝ ((U ⊓ F.sub t : Submodule ℝ (n → ℝ))) : ℝ) -
    if t ≤ (0 : ℝ) then (Module.finrank ℝ U : ℝ) else 0

lemma rfil_deg_eq_integral (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    Integrable (rfilIntegrand F U) volume ∧ F.deg U = ∫ t : ℝ, rfilIntegrand F U t := by
  let N := Fintype.card n
  unfold RFil.deg rfilIntegrand
  split_ifs with hne
  · let g0 : ℝ → ℝ := fun t => (Module.finrank ℝ U : ℝ) *
      ((if t ≤ F.wt ⟨0, hne⟩ then (1 : ℝ) else 0) - if t ≤ (0 : ℝ) then (1 : ℝ) else 0)
    let gk : Fin (N - 1) → ℝ → ℝ := fun k =>
      (Set.Ioc (F.wt ⟨k.1, by omega⟩) (F.wt ⟨k.1 + 1, by omega⟩)).indicator
        (fun _ => (Module.finrank ℝ ((U ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ))
    have hpt : (fun t : ℝ => (Module.finrank ℝ ((U ⊓ F.sub t : Submodule ℝ (n → ℝ))) : ℝ) -
        if t ≤ (0 : ℝ) then (Module.finrank ℝ U : ℝ) else 0) =
        fun t => g0 t + ∑ k : Fin (N - 1), gk k t := by
      funext t
      by_cases ht0 : t ≤ F.wt ⟨0, hne⟩
      · have htop : F.sub t = ⊤ :=
          F.sub_top_of_le fun j => ht0.trans (F.mono (Fin.le_def.mpr (Nat.zero_le _)))
        have hsum0 : ∑ k : Fin (N - 1), gk k t = 0 := Finset.sum_eq_zero fun k _ => by
          dsimp [gk]; rw [Set.indicator_of_notMem]; intro hm
          have hle : F.wt ⟨0, hne⟩ ≤ F.wt ⟨k.1, by omega⟩ := F.mono (Fin.le_def.mpr (Nat.zero_le _))
          linarith [hm.1]
        rw [htop, inf_top_eq, hsum0, add_zero]
        dsimp [g0]; rw [if_pos ht0]
        split_ifs <;> ring
      · push Not at ht0
        by_cases htn : F.wt ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ < t
        · have hbot : F.sub t = ⊥ := F.sub_bot_of_gt fun j =>
            lt_of_le_of_lt (F.mono (Fin.le_def.mpr (show j.1 ≤ N - 1 by omega))) htn
          have hsum0 : ∑ k : Fin (N - 1), gk k t = 0 := Finset.sum_eq_zero fun k _ => by
            dsimp [gk]; rw [Set.indicator_of_notMem]; intro hm
            have hle : F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt ⟨N - 1, Nat.sub_lt hne zero_lt_one⟩ :=
              F.mono (Fin.le_def.mpr (show k.1 + 1 ≤ N - 1 by omega))
            linarith [hm.2]
          rw [hbot, inf_bot_eq, finrank_bot, Nat.cast_zero, hsum0, add_zero]
          dsimp [g0]; rw [if_neg (not_le.mpr ht0)]
          split_ifs <;> ring
        · push Not at htn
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
            change j0.1 ≤ k0.1 at hmin
            dsimp [k0] at hmin; omega
          have hsub_eq : F.sub t = F.sub (F.wt ⟨k0.1 + 1, by omega⟩) := by
            rw [hk0_succ]; unfold RFil.sub; congr 1; ext v; simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨j, htj, rfl⟩
              have hjS : j ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩
              exact ⟨j, F.mono (Finset.min'_le Sge j hjS), rfl⟩
            · rintro ⟨j, hjj, rfl⟩
              exact ⟨j, hj0_mem.trans hjj, rfl⟩
          have hsum_single : ∑ k : Fin (N - 1), gk k t =
              (Module.finrank ℝ ((U ⊓ F.sub (F.wt ⟨k0.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ) := by
            rw [Finset.sum_eq_single k0]
            · dsimp [gk]
              rw [Set.indicator_of_mem (show t ∈ Set.Ioc _ _ from ⟨hk0_lt, by rw [hk0_succ]; exact hj0_mem⟩)]
            · intro k _ hk
              dsimp [gk]; rw [Set.indicator_of_notMem]; intro hm
              have hne_val : k.1 ≠ k0.1 := fun h => hk (Fin.ext h)
              rcases lt_or_gt_of_ne hne_val with hlt | hgt
              · have hle : F.wt ⟨k.1 + 1, by omega⟩ ≤ F.wt ⟨k0.1, by omega⟩ :=
                  F.mono (Fin.le_def.mpr (show k.1 + 1 ≤ k0.1 by omega))
                linarith [hm.2]
              · have hle : F.wt j0 ≤ F.wt ⟨k.1, by omega⟩ :=
                  F.mono (Fin.le_def.mpr (show j0.1 ≤ k.1 by dsimp [k0] at hgt; omega))
                linarith [hm.1]
            · intro h; exact (h (Finset.mem_univ k0)).elim
          rw [hsub_eq, hsum_single]
          dsimp [g0]; rw [if_neg (not_le.mpr ht0)]
          split_ifs <;> ring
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
          rw [heq]; exact integrable_indicator_Ioc_sub 0 (F.wt ⟨0, hne⟩) 1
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
          rw [heq]; exact integrable_indicator_Ioc_sub (F.wt ⟨0, hne⟩) 0 (-1)
      exact h1.const_mul _
    have hgk_int : ∀ k : Fin (N - 1), Integrable (gk k) volume := fun k =>
      integrable_indicator_Ioc_sub _ _ _
    rw [hpt]
    refine ⟨hg0_int.add (integrable_sum_sub Finset.univ gk fun k _ => hgk_int k), ?_⟩
    rw [integral_add hg0_int (integrable_sum_sub Finset.univ gk fun k _ => hgk_int k),
        integral_sum_sub Finset.univ gk fun k _ => hgk_int k]
    have hi0 : ∫ t, g0 t = F.wt ⟨0, hne⟩ * (Module.finrank ℝ U : ℝ) := by
      dsimp [g0]; rw [integral_const_mul, integral_sub_ite_le_sub, mul_comm]
    have hik : ∀ k : Fin (N - 1), ∫ t, gk k t =
        (F.wt ⟨k.1 + 1, by omega⟩ - F.wt ⟨k.1, by omega⟩) *
          (Module.finrank ℝ ((U ⊓ F.sub (F.wt ⟨k.1 + 1, by omega⟩) : Submodule ℝ (n → ℝ))) : ℝ) := fun k => by
      dsimp [gk]
      have hle : F.wt ⟨k.1, by omega⟩ ≤ F.wt ⟨k.1 + 1, by omega⟩ :=
        F.mono (Fin.le_def.mpr (Nat.le_succ k.1))
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    rw [hi0]; simp_rw [hik]; rfl
  · have h0 : Fintype.card n = 0 := Nat.eq_zero_of_not_pos hne
    have hU0 : Module.finrank ℝ U = 0 := by
      have h := Submodule.finrank_le U; rw [Module.finrank_pi, h0] at h; omega
    have hUinf0 : ∀ t, Module.finrank ℝ ((U ⊓ F.sub t : Submodule ℝ (n → ℝ))) = 0 := fun t => by
      have h := Submodule.finrank_le (U ⊓ F.sub t); rw [Module.finrank_pi, h0] at h; omega
    have hzero : (fun t : ℝ => (Module.finrank ℝ ((U ⊓ F.sub t : Submodule ℝ (n → ℝ))) : ℝ) -
        if t ≤ (0 : ℝ) then (Module.finrank ℝ U : ℝ) else 0) = fun _ => (0 : ℝ) := by
      funext t; simp [hU0, hUinf0]
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by simp⟩

lemma rfil_deg_supermod (F : RFil n) (U V : Submodule ℝ (n → ℝ)) :
    F.deg U + F.deg V ≤ F.deg (U ⊓ V) + F.deg (U ⊔ V) := by
  have hU := rfil_deg_eq_integral F U
  have hV := rfil_deg_eq_integral F V
  have hInf := rfil_deg_eq_integral F (U ⊓ V)
  have hSup := rfil_deg_eq_integral F (U ⊔ V)
  rw [hU.2, hV.2, hInf.2, hSup.2, ← integral_add hU.1 hV.1, ← integral_add hInf.1 hSup.1]
  refine integral_mono (hU.1.add hV.1) (hInf.1.add hSup.1) fun t => ?_
  dsimp only [Pi.add_apply, rfilIntegrand]
  have hdim_uv : Module.finrank ℝ U + Module.finrank ℝ V =
      Module.finrank ℝ (U ⊓ V : Submodule ℝ (n → ℝ)) + Module.finrank ℝ (U ⊔ V : Submodule ℝ (n → ℝ)) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U V; omega
  have hdim_uvR : (Module.finrank ℝ U : ℝ) + (Module.finrank ℝ V : ℝ) =
      (Module.finrank ℝ (U ⊓ V : Submodule ℝ (n → ℝ)) : ℝ) +
      (Module.finrank ℝ (U ⊔ V : Submodule ℝ (n → ℝ)) : ℝ) := by exact_mod_cast hdim_uv
  have hdim_inf : Module.finrank ℝ (U ⊓ F.sub t : Submodule ℝ (n → ℝ)) +
      Module.finrank ℝ (V ⊓ F.sub t : Submodule ℝ (n → ℝ)) ≤
      Module.finrank ℝ ((U ⊓ V) ⊓ F.sub t : Submodule ℝ (n → ℝ)) +
      Module.finrank ℝ ((U ⊔ V) ⊓ F.sub t : Submodule ℝ (n → ℝ)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ F.sub t) (V ⊓ F.sub t)
    have hinf_eq : (U ⊓ F.sub t) ⊓ (V ⊓ F.sub t) = (U ⊓ V) ⊓ F.sub t := by
      simp only [inf_assoc, inf_left_comm, inf_idem]
    have hsup_le : (U ⊓ F.sub t) ⊔ (V ⊓ F.sub t) ≤ (U ⊔ V) ⊓ F.sub t :=
      sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    have h2 := Submodule.finrank_mono hsup_le
    rw [hinf_eq] at h1; omega
  have hdim_infR : (Module.finrank ℝ (U ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) +
      (Module.finrank ℝ (V ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) ≤
      (Module.finrank ℝ ((U ⊓ V) ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) +
      (Module.finrank ℝ ((U ⊔ V) ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) := by exact_mod_cast hdim_inf
  split_ifs <;> linarith

lemma rfil_deg_eq_of_sub_eq {F1 F2 : RFil n} (h : ∀ t, F1.sub t = F2.sub t)
    (U : Submodule ℝ (n → ℝ)) : F1.deg U = F2.deg U := by
  rw [(rfil_deg_eq_integral F1 U).2, (rfil_deg_eq_integral F2 U).2]
  congr 1; funext t; dsimp only [rfilIntegrand]; rw [h t]

lemma rfil_deg_map_equiv {F1 : RFil n} {F2 : RFil m} (e : (n → ℝ) ≃ₗ[ℝ] (m → ℝ))
    (h : ∀ t, F2.sub t = (F1.sub t).map e.toLinearMap) (U : Submodule ℝ (n → ℝ)) :
    F2.deg (U.map e.toLinearMap) = F1.deg U := by
  rw [(rfil_deg_eq_integral F2 _).2, (rfil_deg_eq_integral F1 _).2]
  congr 1; funext t
  dsimp only [rfilIntegrand]
  have h1 : Module.finrank ℝ (U.map e.toLinearMap) = Module.finrank ℝ U :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq.symm
  have h2 : U.map e.toLinearMap ⊓ F2.sub t = (U ⊓ F1.sub t).map e.toLinearMap := by
    rw [h t, Submodule.map_inf e.toLinearMap e.injective]
  have h3 : Module.finrank ℝ ((U.map e.toLinearMap ⊓ F2.sub t : Submodule ℝ (m → ℝ))) =
      Module.finrank ℝ ((U ⊓ F1.sub t : Submodule ℝ (n → ℝ))) := by
    rw [h2]; exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  rw [h1, h3]

lemma rfil_deg_top_tensor (F : RFil n) (G : RFil m) :
    (F.tensor G).deg ⊤ = F.deg ⊤ * (Fintype.card m : ℝ) + (Fintype.card n : ℝ) * G.deg ⊤ := by
  rw [RFil.deg_top, RFil.deg_top, RFil.deg_top]
  let N := Fintype.card n
  let M := Fintype.card m
  let eProd : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M :=
    (finCongr (Fintype.card_prod n m)).trans finProdFinEquiv.symm
  let σ := Tuple.sort ((fun p : Fin N × Fin M => F.wt p.1 + G.wt p.2) ∘ eProd)
  let e : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M := σ.trans eProd
  have hsum : (∑ k : Fin (Fintype.card (n × m)), (F.tensor G).wt k) =
      ∑ p : Fin N × Fin M, (F.wt p.1 + G.wt p.2) :=
    Equiv.sum_comp e (fun p => F.wt p.1 + G.wt p.2)
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]; ring

/-! ### Basis-span intersection and adapted bases for subspaces -/

lemma span_inf_span_basis {ι : Type 0} [Fintype ι] {V : Type 0} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (P Q : ι → Prop) :
    Submodule.span ℝ {v : V | ∃ i : ι, P i ∧ b i = v} ⊓
      Submodule.span ℝ {v : V | ∃ i : ι, Q i ∧ b i = v} =
    Submodule.span ℝ {v : V | ∃ i : ι, P i ∧ Q i ∧ b i = v} := by
  classical
  apply le_antisymm
  · intro v hv
    have hcoeff : ∀ (R : ι → Prop), v ∈ Submodule.span ℝ {w : V | ∃ i : ι, R i ∧ b i = w} →
        ∀ i : ι, ¬ R i → b.repr v i = 0 := by
      intro R hvR
      refine Submodule.span_induction (p := fun w _ => ∀ i : ι, ¬ R i → b.repr w i = 0)
        (fun w hw i hni => ?_) (fun _ _ => by simp)
        (fun x y _ _ hx hy i hni => by simp [hx i hni, hy i hni])
        (fun c x _ hx i hni => by simp [hx i hni]) hvR
      rcases hw with ⟨j, hjR, rfl⟩
      have hne : j ≠ i := fun h => hni (h ▸ hjR)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    have hv_sum : v = ∑ i ∈ Finset.univ.filter (fun i : ι => P i ∧ Q i), b.repr v i • b i := by
      conv_lhs => rw [← b.sum_repr v]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => P i ∧ Q i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ (P i ∧ Q i)), b.repr v i • b i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot := (Finset.mem_filter.mp hi).2
          by_cases hP : P i
          · have hQ : ¬ Q i := fun h => hnot ⟨hP, h⟩
            rw [hcoeff Q hv.2 i hQ, zero_smul]
          · rw [hcoeff P hv.1 i hP, zero_smul]
      rw [h0, add_zero]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hPQ := (Finset.mem_filter.mp hi).2
    exact ⟨i, hPQ.1, hPQ.2, rfl⟩
  · exact le_inf
      (Submodule.span_mono fun v ⟨i, hP, _, hv⟩ => ⟨i, hP, hv⟩)
      (Submodule.span_mono fun v ⟨i, _, hQ, hv⟩ => ⟨i, hQ, hv⟩)

def rfilOfBasisWeights {ι : Type 0} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (m → ℝ)) (w : ι → ℝ) : RFil m := by
  have hcard : Fintype.card (Fin (Fintype.card m)) = Fintype.card ι := by
    rw [Fintype.card_fin]
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1
  let e0 : Fin (Fintype.card m) ≃ ι := Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm (Fin (Fintype.card m)) := Tuple.sort (w ∘ e0)
  let e : Fin (Fintype.card m) ≃ ι := σ.trans e0
  exact ⟨b.reindex e.symm, (w ∘ e0) ∘ σ, Tuple.monotone_sort (w ∘ e0)⟩

lemma rfilOfBasisWeights_sub {ι : Type 0} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (m → ℝ)) (w : ι → ℝ) (t : ℝ) :
    (rfilOfBasisWeights b w).sub t = Submodule.span ℝ {v : m → ℝ | ∃ i : ι, t ≤ w i ∧ b i = v} := by
  unfold rfilOfBasisWeights RFil.sub
  dsimp only
  congr 1; ext v
  have hcard : Fintype.card (Fin (Fintype.card m)) = Fintype.card ι := by
    rw [Fintype.card_fin]
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1
  let e0 : Fin (Fintype.card m) ≃ ι := Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm (Fin (Fintype.card m)) := Tuple.sort (w ∘ e0)
  let e : Fin (Fintype.card m) ≃ ι := σ.trans e0
  simp only [Set.mem_ofPred_eq, Module.Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨e k, hk, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨e.symm i, ?_, ?_⟩
    · dsimp only [e, σ, e0]; simpa using hi
    · dsimp only [e, σ, e0]; simp

private lemma exists_sub_complement {V : Type 0} [AddCommGroup V] [Module ℝ V]
    {A B : Submodule ℝ V} (hAB : A ≤ B) :
    ∃ C : Submodule ℝ V, C ≤ B ∧ C ⊔ A = B ∧ C ⊓ A = ⊥ := by
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨C0.map B.subtype, Submodule.map_subtype_le B C0, ?_, ?_⟩
  · apply le_antisymm (sup_le (Submodule.map_subtype_le B C0) hAB)
    intro x hx
    have hmem : (⟨x, hx⟩ : B) ∈ A.comap B.subtype ⊔ C0 := by rw [hC0.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨a, ha, c, hc, hsum⟩
    have hxe : x = c.1 + a.1 := by
      have h1 : a.1 + c.1 = x := congrArg Subtype.val hsum
      rw [add_comm] at h1; exact h1.symm
    rw [hxe]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hc) ha
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨⟨c, hc, rfl⟩, hxA⟩
    have hmem : c ∈ A.comap B.subtype ⊓ C0 := ⟨hxA, hc⟩
    rw [hC0.inf_eq_bot] at hmem
    have : c = 0 := hmem
    simp [this]

lemma exists_adapted_basis_of_sub (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    ∃ (b : Module.Basis (Fin (Fintype.card n)) ℝ (n → ℝ)) (w : Fin (Fintype.card n) → ℝ)
      (inU : Fin (Fintype.card n) → Prop),
      (∀ t : ℝ, F.sub t = Submodule.span ℝ {v : n → ℝ | ∃ k, t ≤ w k ∧ b k = v}) ∧
      (U = Submodule.span ℝ {v : n → ℝ | ∃ k, inU k ∧ b k = v}) ∧
      (∀ t : ℝ, U ⊓ F.sub t = Submodule.span ℝ {v : n → ℝ | ∃ k, inU k ∧ t ≤ w k ∧ b k = v}) := by
  classical
  let N := Fintype.card n
  let V : Fin (N + 1) → Submodule ℝ (n → ℝ) := fun j =>
    if hj : j.1 < N then F.sub (F.wt ⟨j.1, hj⟩) else ⊥
  have hV_top : V ⟨0, Nat.zero_lt_succ N⟩ = ⊤ := by
    dsimp only [V]
    split_ifs with h0
    · exact F.sub_top_of_le fun k => F.mono (Fin.le_def.mpr (Nat.zero_le k.1))
    · have hN0 : Fintype.card n = 0 := Nat.eq_zero_of_not_pos h0
      haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp hN0
      exact Subsingleton.elim _ _
  have hV_bot : V ⟨N, Nat.lt_succ_self N⟩ = ⊥ := by
    dsimp [V]; exact dif_neg (lt_irrefl N)
  have hV_anti : ∀ k : Fin N, V ⟨k.1 + 1, by omega⟩ ≤ V ⟨k.1, by omega⟩ := by
    intro k
    dsimp [V]
    rw [if_pos k.2]
    split_ifs with h1
    · exact F.sub_antitone (F.mono (Fin.le_def.mpr (Nat.le_succ k.1)))
    · exact bot_le
  have hCU_ex : ∀ k : Fin N, ∃ C : Submodule ℝ (n → ℝ),
      C ≤ U ⊓ V ⟨k.1, by omega⟩ ∧
      C ⊔ (U ⊓ V ⟨k.1 + 1, by omega⟩) = U ⊓ V ⟨k.1, by omega⟩ ∧
      C ⊓ (U ⊓ V ⟨k.1 + 1, by omega⟩) = ⊥ := fun k =>
    exists_sub_complement (inf_le_inf_left U (hV_anti k))
  let CU : Fin N → Submodule ℝ (n → ℝ) := fun k => (hCU_ex k).choose
  have hCU_le : ∀ k : Fin N, CU k ≤ U ⊓ V ⟨k.1, by omega⟩ := fun k => (hCU_ex k).choose_spec.1
  have hCU_sup : ∀ k : Fin N, CU k ⊔ (U ⊓ V ⟨k.1 + 1, by omega⟩) = U ⊓ V ⟨k.1, by omega⟩ :=
    fun k => (hCU_ex k).choose_spec.2.1
  have hCU_inf : ∀ k : Fin N, CU k ⊓ V ⟨k.1 + 1, by omega⟩ = ⊥ := fun k => by
    have h1 := (hCU_ex k).choose_spec.2.2
    have h2 : CU k ⊓ V ⟨k.1 + 1, by omega⟩ = CU k ⊓ (U ⊓ V ⟨k.1 + 1, by omega⟩) := by
      rw [← inf_assoc, inf_eq_left.mpr ((hCU_le k).trans inf_le_left)]
    rw [h2, h1]
  have hCR_ex : ∀ k : Fin N, ∃ C : Submodule ℝ (n → ℝ),
      C ≤ V ⟨k.1, by omega⟩ ∧
      C ⊔ (CU k ⊔ V ⟨k.1 + 1, by omega⟩) = V ⟨k.1, by omega⟩ ∧
      C ⊓ (CU k ⊔ V ⟨k.1 + 1, by omega⟩) = ⊥ := fun k =>
    exists_sub_complement (sup_le ((hCU_le k).trans inf_le_right) (hV_anti k))
  let CR : Fin N → Submodule ℝ (n → ℝ) := fun k => (hCR_ex k).choose
  have hCR_le : ∀ k : Fin N, CR k ≤ V ⟨k.1, by omega⟩ := fun k => (hCR_ex k).choose_spec.1
  have hCR_sup : ∀ k : Fin N, CR k ⊔ (CU k ⊔ V ⟨k.1 + 1, by omega⟩) = V ⟨k.1, by omega⟩ :=
    fun k => (hCR_ex k).choose_spec.2.1
  have hCR_inf : ∀ k : Fin N, CR k ⊓ (CU k ⊔ V ⟨k.1 + 1, by omega⟩) = ⊥ :=
    fun k => (hCR_ex k).choose_spec.2.2
  -- Backward telescoping for U ⊓ V j and V j
  have hiSup_CU : ∀ d : ℕ, d ≤ N →
      (⨆ (k : Fin N) (_ : N - d ≤ k.1), CU k) = U ⊓ V ⟨N - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hV_bot, inf_bot_eq]
      rw [eq_bot_iff]
      refine iSup_le fun k => iSup_le fun hk => by omega
    | succ d ih =>
      intro hd
      have hsplit : (⨆ (k : Fin N) (_ : N - (d + 1) ≤ k.1), CU k) =
          CU ⟨N - (d + 1), by omega⟩ ⊔ (⨆ (k : Fin N) (_ : N - d ≤ k.1), CU k) := by
        apply le_antisymm
        · refine iSup_le fun k => iSup_le fun hk => ?_
          by_cases heq : k.1 = N - (d + 1)
          · have hk' : k = ⟨N - (d + 1), by omega⟩ := Fin.ext heq
            rw [hk']; exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le k (by omega) le_rfl)
        · refine sup_le (le_iSup₂_of_le ⟨N - (d + 1), by omega⟩ (by dsimp; omega) le_rfl)
            (iSup_le fun k => iSup_le fun hk => le_iSup₂_of_le k (by omega) le_rfl)
      rw [hsplit, ih (by omega)]
      have hidx : (⟨(⟨N - (d + 1), by omega⟩ : Fin N).1 + 1, by omega⟩ : Fin (N + 1)) =
          ⟨N - d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hidx, hCU_sup ⟨N - (d + 1), by omega⟩]
  have hiSup_all : ∀ d : ℕ, d ≤ N →
      (⨆ (k : Fin N) (_ : N - d ≤ k.1), (CU k ⊔ CR k)) = V ⟨N - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hV_bot]
      rw [eq_bot_iff]
      refine iSup_le fun k => iSup_le fun hk => by omega
    | succ d ih =>
      intro hd
      have hsplit : (⨆ (k : Fin N) (_ : N - (d + 1) ≤ k.1), (CU k ⊔ CR k)) =
          (CU ⟨N - (d + 1), by omega⟩ ⊔ CR ⟨N - (d + 1), by omega⟩) ⊔
            (⨆ (k : Fin N) (_ : N - d ≤ k.1), (CU k ⊔ CR k)) := by
        apply le_antisymm
        · refine iSup_le fun k => iSup_le fun hk => ?_
          by_cases heq : k.1 = N - (d + 1)
          · have hk' : k = ⟨N - (d + 1), by omega⟩ := Fin.ext heq
            rw [hk']; exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le k (by omega) le_rfl)
        · refine sup_le (le_iSup₂_of_le ⟨N - (d + 1), by omega⟩ (by dsimp; omega) le_rfl)
            (iSup_le fun k => iSup_le fun hk => le_iSup₂_of_le k (by omega) le_rfl)
      rw [hsplit, ih (by omega)]
      have hidx : (⟨(⟨N - (d + 1), by omega⟩ : Fin N).1 + 1, by omega⟩ : Fin (N + 1)) =
          ⟨N - d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hidx, sup_comm (CU _), sup_assoc, hCR_sup ⟨N - (d + 1), by omega⟩]
  -- Assemble combined basis over Idx := (p : Fin N × Bool) × Fin (finrank (D p))
  let D : Fin N × Bool → Submodule ℝ (n → ℝ) := fun p => if p.2 then CU p.1 else CR p.1
  let Idx := (p : Fin N × Bool) × Fin (Module.finrank ℝ (D p))
  let vec : Idx → (n → ℝ) := fun x => ((Module.finBasis ℝ (D x.1)) x.2 : n → ℝ)
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero_lt : ∀ j : ℕ, j ≤ N → ∀ (k : Fin N), k.1 < j →
        ∀ (b : Bool) (r : Fin (Module.finrank ℝ (D (k, b)))), c ⟨(k, b), r⟩ = 0 := by
      intro j
      induction j with
      | zero => intro _ k hk; omega
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        let k0 : Fin N := ⟨j, by omega⟩
        -- Split total sum into (k0, false), (k0, true), and k > k0
        have hsum_ge : (∑ r : Fin (Module.finrank ℝ (D (k0, false))), c ⟨(k0, false), r⟩ • vec ⟨(k0, false), r⟩) +
            ((∑ r : Fin (Module.finrank ℝ (D (k0, true))), c ⟨(k0, true), r⟩ • vec ⟨(k0, true), r⟩) +
            ∑ x ∈ Finset.univ.filter (fun x : Idx => j < x.1.1.1), c x • vec x) = 0 := by
          rw [← hc]
          have h1 : ∑ x : Idx, c x • vec x =
              ∑ p : Fin N × Bool, ∑ r : Fin (Module.finrank ℝ (D p)), c ⟨p, r⟩ • vec ⟨p, r⟩ :=
            Fintype.sum_sigma _
          rw [h1, Fintype.sum_prod_type]
          have hrest : ∑ x ∈ Finset.univ.filter (fun x : Idx => j < x.1.1.1), c x • vec x =
              ∑ k ∈ Finset.univ.filter (fun k : Fin N => j < k.1),
                ∑ b : Bool, ∑ r : Fin (Module.finrank ℝ (D (k, b))), c ⟨(k, b), r⟩ • vec ⟨(k, b), r⟩ := by
            rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hkj : j < k.1
            · simp [hkj]
            · simp [hkj]
          rw [hrest]
          have hpart : (Finset.univ : Finset (Fin N)) =
              insert k0 ((Finset.univ.filter fun k : Fin N => k.1 < j) ∪
                (Finset.univ.filter fun k : Fin N => j < k.1)) := by
            ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy k.1 j with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inr h)
          have hk0_not : k0 ∉ (Finset.univ.filter fun k : Fin N => k.1 < j) ∪
              (Finset.univ.filter fun k : Fin N => j < k.1) := by
            simp [k0]
          have hdisj : Disjoint (Finset.univ.filter fun k : Fin N => k.1 < j)
              (Finset.univ.filter fun k : Fin N => j < k.1) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
          conv_rhs => rw [hpart, Finset.sum_insert hk0_not, Finset.sum_union hdisj]
          have hlt0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 < j),
              ∑ b : Bool, ∑ r : Fin (Module.finrank ℝ (D (k, b))), c ⟨(k, b), r⟩ • vec ⟨(k, b), r⟩ = 0 :=
            Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
              rw [hprev k (Finset.mem_filter.mp hk).2 b r, zero_smul]
          rw [hlt0, zero_add, Fintype.sum_bool, add_assoc, add_left_comm]
        let sR := ∑ r : Fin (Module.finrank ℝ (D (k0, false))), c ⟨(k0, false), r⟩ • vec ⟨(k0, false), r⟩
        let sU := ∑ r : Fin (Module.finrank ℝ (D (k0, true))), c ⟨(k0, true), r⟩ • vec ⟨(k0, true), r⟩
        let sT := ∑ x ∈ Finset.univ.filter (fun x : Idx => j < x.1.1.1), c x • vec x
        have hsR_mem : sR ∈ CR k0 := Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ ((Module.finBasis ℝ (D (k0, false))) r).2
        have hsU_mem : sU ∈ CU k0 := Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ ((Module.finBasis ℝ (D (k0, true))) r).2
        have hsT_mem : sT ∈ V ⟨k0.1 + 1, by omega⟩ := by
          have heqV : V ⟨k0.1 + 1, by omega⟩ = ⨆ (k : Fin N) (_ : N - (N - (j + 1)) ≤ k.1), (CU k ⊔ CR k) := by
            have := hiSup_all (N - (j + 1)) (by omega)
            have hidx : (⟨N - (N - (j + 1)), by omega⟩ : Fin (N + 1)) = ⟨k0.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp [k0]; omega)
            rw [hidx] at this; exact this.symm
          rw [heqV]
          refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
          have hxj : j < x.1.1.1 := (Finset.mem_filter.mp hx).2
          have hmemD : vec x ∈ D x.1 := ((Module.finBasis ℝ (D x.1)) x.2).2
          have hle_sup : D x.1 ≤ ⨆ (k : Fin N) (_ : N - (N - (j + 1)) ≤ k.1), (CU k ⊔ CR k) := by
            refine le_trans ?_ (le_iSup₂_of_le x.1.1 (by omega) le_rfl)
            cases hb : x.1.2 <;> simp [D, hb]
          exact hle_sup hmemD
        have hsR0 : sR = 0 := by
          have hmem_inf : sR ∈ CR k0 ⊓ (CU k0 ⊔ V ⟨k0.1 + 1, by omega⟩) := by
            refine ⟨hsR_mem, ?_⟩
            have heq : sR = -(sU + sT) := eq_neg_of_add_eq_zero_left hsum_ge
            rw [heq]; exact Submodule.neg_mem _ (Submodule.add_mem_sup hsU_mem hsT_mem)
          rw [hCR_inf k0] at hmem_inf; exact hmem_inf
        have hsU0 : sU = 0 := by
          have hsum2 : sU + sT = 0 := by
            have : sR + (sU + sT) = 0 := hsum_ge
            rw [hsR0, zero_add] at this; exact this
          have hmem_inf : sU ∈ CU k0 ⊓ V ⟨k0.1 + 1, by omega⟩ := by
            refine ⟨hsU_mem, ?_⟩
            have heq : sU = -sT := eq_neg_of_add_eq_zero_left hsum2
            rw [heq]; exact Submodule.neg_mem _ hsT_mem
          rw [hCU_inf k0] at hmem_inf; exact hmem_inf
        have hcR : ∀ r, c ⟨(k0, false), r⟩ = 0 := by
          have hsub0 : ∑ r : Fin (Module.finrank ℝ (D (k0, false))),
              c ⟨(k0, false), r⟩ • (Module.finBasis ℝ (D (k0, false))) r = 0 := by
            apply Subtype.ext; simpa [sR, vec] using hsR0
          exact Fintype.linearIndependent_iff.mp (Module.finBasis ℝ (D (k0, false))).linearIndependent _ hsub0
        have hcU : ∀ r, c ⟨(k0, true), r⟩ = 0 := by
          have hsub0 : ∑ r : Fin (Module.finrank ℝ (D (k0, true))),
              c ⟨(k0, true), r⟩ • (Module.finBasis ℝ (D (k0, true))) r = 0 := by
            apply Subtype.ext; simpa [sU, vec] using hsU0
          exact Fintype.linearIndependent_iff.mp (Module.finBasis ℝ (D (k0, true))).linearIndependent _ hsub0
        intro k hk b r
        by_cases hkj : k.1 < j
        · exact hprev k hkj b r
        · have hkeq : k = k0 := Fin.ext (by dsimp [k0]; omega)
          subst hkeq
          cases b
          · exact hcR r
          · exact hcU r
    intro x
    exact hzero_lt N le_rfl x.1.1 x.1.1.2 x.1.2 x.2
  have hspan_ge : ∀ (j : ℕ) (hj : j ≤ N),
      Submodule.span ℝ {v : n → ℝ | ∃ x : Idx, j ≤ x.1.1.1 ∧ vec x = v} = V ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j hj
    have hVeq : V ⟨j, Nat.lt_succ_of_le hj⟩ = ⨆ (k : Fin N) (_ : j ≤ k.1), (CU k ⊔ CR k) := by
      have h1 := hiSup_all (N - j) (Nat.sub_le N j)
      have hsub : N - (N - j) = j := Nat.sub_sub_self hj
      simp_rw [hsub] at h1
      exact h1.symm
    rw [hVeq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hxj, rfl⟩
      have hmemD : vec x ∈ D x.1 := ((Module.finBasis ℝ (D x.1)) x.2).2
      have hle : D x.1 ≤ ⨆ (k : Fin N) (_ : j ≤ k.1), (CU k ⊔ CR k) := by
        refine le_trans ?_ (le_iSup₂_of_le x.1.1 hxj le_rfl)
        cases hb : x.1.2 <;> simp [D, hb]
      exact hle hmemD
    · refine iSup_le fun k => iSup_le fun hk => sup_le ?_ ?_
      · intro v hv
        have hrepr := (Module.finBasis ℝ (D (k, true))).sum_repr ⟨v, hv⟩
        have hveq : v = ∑ r : Fin (Module.finrank ℝ (D (k, true))),
            (Module.finBasis ℝ (D (k, true))).repr ⟨v, hv⟩ r • vec ⟨(k, true), r⟩ := by
          have h1 := congrArg (Submodule.subtype (D (k, true))) hrepr.symm
          simpa only [Submodule.coe_subtype, map_sum, map_smul, vec] using h1
        rw [hveq]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(k, true), r⟩, hk, rfl⟩)
      · intro v hv
        have hrepr := (Module.finBasis ℝ (D (k, false))).sum_repr ⟨v, hv⟩
        have hveq : v = ∑ r : Fin (Module.finrank ℝ (D (k, false))),
            (Module.finBasis ℝ (D (k, false))).repr ⟨v, hv⟩ r • vec ⟨(k, false), r⟩ := by
          have h1 := congrArg (Submodule.subtype (D (k, false))) hrepr.symm
          simpa only [Submodule.coe_subtype, map_sum, map_smul, vec] using h1
        rw [hveq]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(k, false), r⟩, hk, rfl⟩)
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    have h0 := hspan_ge 0 (Nat.zero_le N)
    rw [hV_top] at h0
    rw [← h0]
    exact Submodule.span_mono fun v ⟨x, _, hv⟩ => ⟨x, hv⟩
  let bIdx : Module.Basis Idx ℝ (n → ℝ) := Module.Basis.mk hli hspan_top
  have hcard : Fintype.card (Fin N) = Fintype.card Idx := by
    rw [Fintype.card_fin]
    have h1 := Module.finrank_eq_card_basis bIdx
    rw [Module.finrank_pi] at h1
    exact h1
  let e : Fin N ≃ Idx := Fintype.equivOfCardEq hcard
  let b : Module.Basis (Fin N) ℝ (n → ℝ) := bIdx.reindex e.symm
  let w : Fin N → ℝ := fun k => F.wt (e k).1.1
  let inU : Fin N → Prop := fun k => (e k).1.2 = true
  have hb_eq : ∀ k : Fin N, b k = vec (e k) := fun k => by
    simp [b, bIdx, Module.Basis.reindex_apply]
  have hsub_eq : ∀ t : ℝ, F.sub t = Submodule.span ℝ {v : n → ℝ | ∃ k, t ≤ w k ∧ b k = v} := by
    intro t
    have hset : {v : n → ℝ | ∃ k, t ≤ w k ∧ b k = v} =
        {v : n → ℝ | ∃ x : Idx, t ≤ F.wt x.1.1 ∧ vec x = v} := by
      ext v; simp only [Set.mem_ofPred_eq, hb_eq, w]
      exact ⟨fun ⟨k, hk, hv⟩ => ⟨e k, hk, hv⟩, fun ⟨x, hx, hv⟩ => ⟨e.symm x, by simpa using hx, by simpa using hv⟩⟩
    rw [hset]
    by_cases hall : ∀ k : Fin N, F.wt k < t
    · rw [F.sub_bot_of_gt hall]
      symm; rw [Submodule.span_eq_bot]
      rintro v ⟨x, hx, _⟩; linarith [hall x.1.1]
    · push Not at hall
      let Sge := Finset.univ.filter (fun k : Fin N => t ≤ F.wt k)
      have hSge : Sge.Nonempty := by
        obtain ⟨k, hk⟩ := hall; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k0 := Sge.min' hSge
      have hk0_mem : t ≤ F.wt k0 := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
      have hiff : ∀ k : Fin N, t ≤ F.wt k ↔ k0.1 ≤ k.1 := fun k => by
        constructor
        · intro hk
          exact Finset.min'_le Sge k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        · intro hk
          exact hk0_mem.trans (F.mono (Fin.le_def.mpr hk))
      have hF_eq : F.sub t = V ⟨k0.1, by omega⟩ := by
        dsimp [V]; rw [if_pos k0.2]
        unfold RFil.sub; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k, F.mono (Fin.le_def.mpr ((hiff k).mp hk)), rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k, hk0_mem.trans hk, rfl⟩
      rw [hF_eq, ← hspan_ge k0.1 (by omega)]
      congr 1; ext v; simp only [Set.mem_ofPred_eq, hiff]
  have hU_eq : U = Submodule.span ℝ {v : n → ℝ | ∃ k, inU k ∧ b k = v} := by
    have hset : {v : n → ℝ | ∃ k, inU k ∧ b k = v} =
        {v : n → ℝ | ∃ x : Idx, x.1.2 = true ∧ vec x = v} := by
      ext v; simp only [Set.mem_ofPred_eq, hb_eq, inU]
      exact ⟨fun ⟨k, hk, hv⟩ => ⟨e k, hk, hv⟩, fun ⟨x, hx, hv⟩ => ⟨e.symm x, by simpa using hx, by simpa using hv⟩⟩
    rw [hset]
    have hU0 : U = ⨆ (k : Fin N) (_ : 0 ≤ k.1), CU k := by
      have := hiSup_CU N le_rfl
      simp only [Nat.sub_self, hV_top, inf_top_eq] at this
      exact this.symm
    rw [hU0]
    apply le_antisymm
    · refine iSup_le fun k => iSup_le fun _ v hv => ?_
      have hrepr := (Module.finBasis ℝ (D (k, true))).sum_repr ⟨v, hv⟩
      have hveq : v = ∑ r : Fin (Module.finrank ℝ (D (k, true))),
          (Module.finBasis ℝ (D (k, true))).repr ⟨v, hv⟩ r • vec ⟨(k, true), r⟩ := by
        have h1 := congrArg (Submodule.subtype (D (k, true))) hrepr.symm
        simpa only [Submodule.coe_subtype, map_sum, map_smul, vec] using h1
      rw [hveq]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(k, true), r⟩, rfl, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hmemD : vec x ∈ D x.1 := ((Module.finBasis ℝ (D x.1)) x.2).2
      have hmemCU : vec x ∈ CU x.1.1 := by simpa [D, hx] using hmemD
      have hle : CU x.1.1 ≤ ⨆ (k : Fin N) (_ : 0 ≤ k.1), CU k :=
        le_iSup₂_of_le (f := fun (k : Fin N) (_ : 0 ≤ k.1) => CU k) x.1.1 (Nat.zero_le _) le_rfl
      exact hle hmemCU
  refine ⟨b, w, inU, hsub_eq, hU_eq, fun t => ?_⟩
  rw [hU_eq, hsub_eq t, span_inf_span_basis b inU (fun k => t ≤ w k)]

/-! ### Fixed coordinate charts for subspaces and quotients, and induced RFil -/

def subEquiv (U : Submodule ℝ (n → ℝ)) : U ≃ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
  (Module.finBasis ℝ U).equivFun

def quotEquiv (U : Submodule ℝ (n → ℝ)) :
    ((n → ℝ) ⧸ U) ≃ₗ[ℝ] (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ) :=
  (Module.finBasis ℝ ((n → ℝ) ⧸ U)).equivFun

private lemma exists_restrictRFil (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    ∃ FU : RFil (Fin (Module.finrank ℝ U)),
      ∀ t : ℝ, FU.sub t = ((U ⊓ F.sub t).comap U.subtype).map (subEquiv U).toLinearMap := by
  classical
  obtain ⟨b, w, inU, _, hU, hUF⟩ := exists_adapted_basis_of_sub F U
  let sU := Finset.univ.filter (fun k : Fin (Fintype.card n) => inU k)
  let vecU : sU → (Fin (Module.finrank ℝ U) → ℝ) := fun k =>
    subEquiv U ⟨b k.1, by rw [hU]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, rfl⟩⟩
  have hliU : LinearIndependent ℝ vecU := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hsub0 : ∑ j : sU, c j • b j.1 = 0 := by
      have h1 := congrArg (U.subtype.comp (subEquiv U).symm.toLinearMap) hc
      simpa [vecU, map_sum, map_smul] using h1
    have hfull0 : ∑ j : Fin (Fintype.card n), (if hj : j ∈ sU then c ⟨j, hj⟩ else 0) • b j = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ sU)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ sU),
          (if hj : j ∈ sU then c ⟨j, hj⟩ else 0) • b j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [h2, add_zero]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ sU),
          (if hj : j ∈ sU then c ⟨j, hj⟩ else 0) • b j = ∑ j : sU, c j • b j.1 := by
        rw [Finset.sum_coe_sort_eq_attach]
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun j1 _ j2 _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      rw [h1, hsub0]
    have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hfull0 k.1
    simpa [k.2] using hc0
  have hspanU : ⊤ ≤ Submodule.span ℝ (Set.range vecU) := by
    intro v _
    let u : U := (subEquiv U).symm v
    have hu_mem : u.1 ∈ Submodule.span ℝ {x : n → ℝ | ∃ k, inU k ∧ b k = x} := by
      rw [← hU]; exact u.2
    have hv_eq : v = subEquiv U u := by simp [u]
    rw [hv_eq]
    have hsub : u.1 ∈ Submodule.span ℝ (Set.range fun k : sU => b k.1) := by
      refine Submodule.span_mono ?_ hu_mem
      rintro x ⟨k, hk, rfl⟩
      exact ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩
    refine Submodule.span_induction (p := fun x (hx : x ∈ Submodule.span ℝ (Set.range fun k : sU => b k.1)) =>
        ∀ (hxU : x ∈ U), subEquiv U ⟨x, hxU⟩ ∈ Submodule.span ℝ (Set.range vecU))
      (fun x hx hxU => ?_) (fun _ => show subEquiv U 0 ∈ _ by simp)
      (fun x y hx hy ihx ihy hxyU => ?_) (fun c x hx ihx hcxU => ?_) hsub u.2
    · rcases hx with ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · have hxU : x ∈ U := Submodule.span_le.mpr (by
        rintro _ ⟨k, rfl⟩; rw [hU]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, rfl⟩) hx
      have hyU : y ∈ U := Submodule.span_le.mpr (by
        rintro _ ⟨k, rfl⟩; rw [hU]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, rfl⟩) hy
      have heq : (⟨x + y, hxyU⟩ : U) = ⟨x, hxU⟩ + ⟨y, hyU⟩ := rfl
      rw [heq, map_add]; exact Submodule.add_mem _ (ihx hxU) (ihy hyU)
    · have hxU : x ∈ U := Submodule.span_le.mpr (by
        rintro _ ⟨k, rfl⟩; rw [hU]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, rfl⟩) hx
      have heq : (⟨c • x, hcxU⟩ : U) = c • ⟨x, hxU⟩ := rfl
      rw [heq, map_smul]; exact Submodule.smul_mem _ c (ihx hxU)
  refine ⟨rfilOfBasisWeights (Module.Basis.mk hliU hspanU) (fun k : sU => w k.1), fun t => ?_⟩
  rw [rfilOfBasisWeights_sub]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨b k.1, ?_⟩, ?_, ?_⟩
    · rw [hU]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, rfl⟩
    · show b k.1 ∈ U ⊓ F.sub t
      rw [hUF t]; exact Submodule.subset_span ⟨k.1, (Finset.mem_filter.mp k.2).2, hk, rfl⟩
    · simp [Module.Basis.coe_mk, vecU]
  · rintro _ ⟨u, hu, rfl⟩
    have huUF : u.1 ∈ Submodule.span ℝ {v : n → ℝ | ∃ k, inU k ∧ t ≤ w k ∧ b k = v} := by
      rw [← hUF t]; exact hu
    refine Submodule.span_induction
      (p := fun x (hx : x ∈ Submodule.span ℝ {v : n → ℝ | ∃ k, inU k ∧ t ≤ w k ∧ b k = v}) =>
        ∀ (hxU : x ∈ U), subEquiv U ⟨x, hxU⟩ ∈ Submodule.span ℝ
          {v | ∃ k : sU, t ≤ w k.1 ∧ (Module.Basis.mk hliU hspanU) k = v})
      (fun x hx hxU => ?_) (fun _ => show subEquiv U 0 ∈ _ by simp)
      (fun x y hx hy ihx ihy hxyU => ?_) (fun c x hx ihx hcxU => ?_) huUF u.2
    · rcases hx with ⟨k, hkU, hkw, rfl⟩
      refine Submodule.subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkU⟩⟩, hkw, ?_⟩
      simp [Module.Basis.coe_mk, vecU]
    · have hxU : x ∈ U := ((hUF t ▸ hx) : x ∈ U ⊓ F.sub t).1
      have hyU : y ∈ U := ((hUF t ▸ hy) : y ∈ U ⊓ F.sub t).1
      have heq : (⟨x + y, hxyU⟩ : U) = ⟨x, hxU⟩ + ⟨y, hyU⟩ := rfl
      rw [heq, map_add]; exact Submodule.add_mem _ (ihx hxU) (ihy hyU)
    · have hxU : x ∈ U := ((hUF t ▸ hx) : x ∈ U ⊓ F.sub t).1
      have heq : (⟨c • x, hcxU⟩ : U) = c • ⟨x, hxU⟩ := rfl
      rw [heq, map_smul]; exact Submodule.smul_mem _ c (ihx hxU)

def restrictRFil (F : RFil n) (U : Submodule ℝ (n → ℝ)) : RFil (Fin (Module.finrank ℝ U)) :=
  (exists_restrictRFil F U).choose

lemma restrictRFil_sub (F : RFil n) (U : Submodule ℝ (n → ℝ)) (t : ℝ) :
    (restrictRFil F U).sub t = ((U ⊓ F.sub t).comap U.subtype).map (subEquiv U).toLinearMap :=
  (exists_restrictRFil F U).choose_spec t

private lemma exists_quotRFil (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    ∃ FQ : RFil (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U))),
      ∀ t : ℝ, FQ.sub t = ((F.sub t).map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap := by
  classical
  obtain ⟨b, w, inU, hF, hU, _⟩ := exists_adapted_basis_of_sub F U
  let sQ := Finset.univ.filter (fun k : Fin (Fintype.card n) => ¬ inU k)
  let vecQ : sQ → (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ) := fun k =>
    quotEquiv U (Submodule.mkQ U (b k.1))
  have hliQ : LinearIndependent ℝ vecQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hq0 : Submodule.mkQ U (∑ j : sQ, c j • b j.1) = 0 := by
      have h1 := congrArg (quotEquiv U).symm hc
      simpa [vecQ, map_sum, map_smul] using h1
    have hmemU : (∑ j : sQ, c j • b j.1) ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hq0
    rw [hU] at hmemU
    have hrepr0 : ∀ i : Fin (Fintype.card n), ¬ inU i → b.repr (∑ j : sQ, c j • b j.1) i = 0 := by
      refine Submodule.span_induction
        (p := fun v _ => ∀ i, ¬ inU i → b.repr v i = 0)
        (fun v hv i hi => by
          rcases hv with ⟨j, hj, rfl⟩
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm])
        (fun _ _ => by simp)
        (fun x y _ _ hx hy i hi => by simp [hx i hi, hy i hi])
        (fun a x _ hx i hi => by simp [hx i hi]) hmemU
    have hk0 := hrepr0 k.1 (Finset.mem_filter.mp k.2).2
    rw [map_sum] at hk0
    have hsum_apply : (∑ j : sQ, b.repr (c j • b j.1)) k.1 = ∑ j : sQ, (b.repr (c j • b j.1)) k.1 :=
      map_sum (Finsupp.applyAddHom k.1) _ _
    rw [hsum_apply] at hk0
    have hsingle : ∑ j : sQ, (b.repr (c j • b j.1)) k.1 = c k := by
      rw [Finset.sum_eq_single k]
      · simp [Module.Basis.repr_self]
      · intro j _ hj
        have hne : j.1 ≠ k.1 := fun h => hj (Subtype.ext h)
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h; exact (h (Finset.mem_univ k)).elim
    linarith
  have hspanQ : ⊤ ≤ Submodule.span ℝ (Set.range vecQ) := by
    intro v _
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U ((quotEquiv U).symm v)
    have hv_eq : v = quotEquiv U (Submodule.mkQ U x) := by rw [hx]; simp
    rw [hv_eq, ← b.sum_repr x, map_sum, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, map_smul]
    by_cases hk : inU k
    · have hmem : b k ∈ U := by rw [hU]; exact Submodule.subset_span ⟨k, hk, rfl⟩
      have h0 : Submodule.mkQ U (b k) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hmem
      simp [h0]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩)
  refine ⟨rfilOfBasisWeights (Module.Basis.mk hliQ hspanQ) (fun k : sQ => w k.1), fun t => ?_⟩
  rw [rfilOfBasisWeights_sub]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨Submodule.mkQ U (b k.1), ⟨b k.1, ?_, rfl⟩, ?_⟩
    · rw [hF t]; exact Submodule.subset_span ⟨k.1, hk, rfl⟩
    · simp [Module.Basis.coe_mk, vecQ]
  · rintro _ ⟨_, ⟨x, hxF, rfl⟩, rfl⟩
    rw [hF t] at hxF
    refine Submodule.span_induction
      (p := fun x _ => quotEquiv U (Submodule.mkQ U x) ∈
        Submodule.span ℝ {v | ∃ k : sQ, t ≤ w k.1 ∧ (Module.Basis.mk hliQ hspanQ) k = v})
      (fun x hx => ?_) (by simp)
      (fun x y _ _ ihx ihy => by rw [map_add, map_add]; exact Submodule.add_mem _ ihx ihy)
      (fun c x _ ihx => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ihx) hxF
    rcases hx with ⟨k, hkw, rfl⟩
    by_cases hk : inU k
    · have hmem : b k ∈ U := by rw [hU]; exact Submodule.subset_span ⟨k, hk, rfl⟩
      have h0 : Submodule.mkQ U (b k) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hmem
      simp [h0]
    · refine Submodule.subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, hkw, ?_⟩
      simp [Module.Basis.coe_mk, vecQ]

def quotRFil (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    RFil (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U))) :=
  (exists_quotRFil F U).choose

lemma quotRFil_sub (F : RFil n) (U : Submodule ℝ (n → ℝ)) (t : ℝ) :
    (quotRFil F U).sub t = ((F.sub t).map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap :=
  (exists_quotRFil F U).choose_spec t

/-! ### Subadditivity and exact additivity of RFil.deg on sub / quotient -/

lemma finrank_sub_add_quot (U W : Submodule ℝ (n → ℝ)) :
    Module.finrank ℝ W =
      Module.finrank ℝ (((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap) +
      Module.finrank ℝ ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) := by
  have h1 : Module.finrank ℝ (((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap) =
      Module.finrank ℝ (W ⊓ U : Submodule ℝ (n → ℝ)) := by
    rw [(Submodule.equivMapOfInjective (subEquiv U).toLinearMap (subEquiv U).injective _).finrank_eq.symm]
    have hmap : ((W ⊓ U).comap U.subtype).map U.subtype = W ⊓ U := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_right]
    conv_rhs => rw [← hmap]
    exact (Submodule.equivMapOfInjective U.subtype (Submodule.subtype_injective U)
      ((W ⊓ U).comap U.subtype)).finrank_eq
  have h2 : Module.finrank ℝ ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) =
      Module.finrank ℝ (W.map (Submodule.mkQ U)) :=
    (Submodule.equivMapOfInjective (quotEquiv U).toLinearMap (quotEquiv U).injective _).finrank_eq.symm
  rw [h1, h2]
  -- Rank-nullity for (Submodule.mkQ U).comp W.subtype : W →ₗ[ℝ] (n → ℝ) ⧸ U
  let f : W →ₗ[ℝ] ((n → ℝ) ⧸ U) := (Submodule.mkQ U).comp W.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = W.map (Submodule.mkQ U) := by
    ext q; simp [f]
  have hker : (LinearMap.ker f).map W.subtype = W ⊓ U := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_inf, f]
    exact ⟨fun ⟨w, hwU, hwx⟩ => ⟨hwx ▸ w.2, hwx ▸ hwU⟩, fun ⟨hxW, hxU⟩ => ⟨⟨x, hxW⟩, hxU, rfl⟩⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (W ⊓ U : Submodule ℝ (n → ℝ)) := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective W.subtype (Submodule.subtype_injective W) (LinearMap.ker f)).finrank_eq
  rw [hrange, hker_dim] at hrn; omega

lemma deg_restrictRFil_top (F : RFil n) (U : Submodule ℝ (n → ℝ)) :
    (restrictRFil F U).deg ⊤ = F.deg U := by
  rw [(rfil_deg_eq_integral (restrictRFil F U) ⊤).2, (rfil_deg_eq_integral F U).2]
  congr 1; funext t
  dsimp only [rfilIntegrand]
  rw [top_inf_eq, restrictRFil_sub, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have h1 : Module.finrank ℝ (((U ⊓ F.sub t).comap U.subtype).map (subEquiv U).toLinearMap) =
      Module.finrank ℝ (U ⊓ F.sub t : Submodule ℝ (n → ℝ)) := by
    rw [(Submodule.equivMapOfInjective (subEquiv U).toLinearMap (subEquiv U).injective _).finrank_eq.symm]
    have hmap : ((U ⊓ F.sub t).comap U.subtype).map U.subtype = U ⊓ F.sub t := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    conv_rhs => rw [← hmap]
    exact (Submodule.equivMapOfInjective U.subtype (Submodule.subtype_injective U)
      ((U ⊓ F.sub t).comap U.subtype)).finrank_eq
  rw [h1]

lemma deg_le_restrict_add_quot (F : RFil n) (U W : Submodule ℝ (n → ℝ)) :
    F.deg W ≤
      (restrictRFil F U).deg (((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap) +
      (quotRFil F U).deg ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) := by
  let WU := ((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap
  let WQ := (W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap
  have hF := rfil_deg_eq_integral F W
  have hU := rfil_deg_eq_integral (restrictRFil F U) WU
  have hQ := rfil_deg_eq_integral (quotRFil F U) WQ
  rw [hF.2, hU.2, hQ.2, ← integral_add hU.1 hQ.1]
  refine integral_mono hF.1 (hU.1.add hQ.1) fun t => ?_
  dsimp only [Pi.add_apply, rfilIntegrand]
  have hdimW := finrank_sub_add_quot U W
  have hdimWR : (Module.finrank ℝ W : ℝ) =
      (Module.finrank ℝ WU : ℝ) + (Module.finrank ℝ WQ : ℝ) := by exact_mod_cast hdimW
  have hdim_inf : Module.finrank ℝ (W ⊓ F.sub t : Submodule ℝ (n → ℝ)) ≤
      Module.finrank ℝ (WU ⊓ (restrictRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) +
      Module.finrank ℝ (WQ ⊓ (quotRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ)) := by
    rw [finrank_sub_add_quot U (W ⊓ F.sub t)]
    have hleft_eq : (((W ⊓ F.sub t) ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap =
        WU ⊓ (restrictRFil F U).sub t := by
      rw [restrictRFil_sub, ← Submodule.map_inf (subEquiv U).toLinearMap (subEquiv U).injective]
      congr 1; ext ⟨u, hu⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      tauto
    have hright_le : ((W ⊓ F.sub t).map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap ≤
        WQ ⊓ (quotRFil F U).sub t := by
      rw [quotRFil_sub, ← Submodule.map_inf (quotEquiv U).toLinearMap (quotEquiv U).injective]
      exact Submodule.map_mono (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
    rw [hleft_eq]
    exact Nat.add_le_add_left (Submodule.finrank_mono hright_le) _
  have hdim_infR : (Module.finrank ℝ (W ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) ≤
      (Module.finrank ℝ (WU ⊓ (restrictRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) : ℝ) +
      (Module.finrank ℝ (WQ ⊓ (quotRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ)) : ℝ) := by
    exact_mod_cast hdim_inf
  split_ifs <;> linarith

lemma deg_eq_of_le (F : RFil n) {U W : Submodule ℝ (n → ℝ)} (hUW : U ≤ W) :
    F.deg W = F.deg U +
      (quotRFil F U).deg ((W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap) := by
  let WU := ((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap
  let WQ := (W.map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap
  have hWU_top : WU = ⊤ := by
    change ((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap = ⊤
    rw [inf_eq_right.mpr hUW]
    ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_top, iff_true]
    exact ⟨(subEquiv U).symm v, ((subEquiv U).symm v).2, by simp⟩
  have hF := rfil_deg_eq_integral F W
  have hU := rfil_deg_eq_integral (restrictRFil F U) ⊤
  have hQ := rfil_deg_eq_integral (quotRFil F U) WQ
  rw [← deg_restrictRFil_top F U, hF.2, hU.2, hQ.2, ← integral_add hU.1 hQ.1]
  congr 1; funext t
  dsimp only [Pi.add_apply, rfilIntegrand]
  have hdimW := finrank_sub_add_quot U W
  rw [show ((W ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap = ⊤ from hWU_top] at hdimW
  have hdimWR : (Module.finrank ℝ W : ℝ) =
      (Module.finrank ℝ (⊤ : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) : ℝ) +
      (Module.finrank ℝ WQ : ℝ) := by exact_mod_cast hdimW
  have hdim_inf : Module.finrank ℝ (W ⊓ F.sub t : Submodule ℝ (n → ℝ)) =
      Module.finrank ℝ (⊤ ⊓ (restrictRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) +
      Module.finrank ℝ (WQ ⊓ (quotRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ)) := by
    rw [finrank_sub_add_quot U (W ⊓ F.sub t)]
    have hleft_eq : (((W ⊓ F.sub t) ⊓ U).comap U.subtype).map (subEquiv U).toLinearMap =
        ⊤ ⊓ (restrictRFil F U).sub t := by
      rw [top_inf_eq, restrictRFil_sub]; congr 1; ext ⟨u, hu⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨⟨_, hf⟩, _⟩ => ⟨hu, hf⟩, fun ⟨_, hf⟩ => ⟨⟨hUW hu, hf⟩, hu⟩⟩
    have hright_eq : ((W ⊓ F.sub t).map (Submodule.mkQ U)).map (quotEquiv U).toLinearMap =
        WQ ⊓ (quotRFil F U).sub t := by
      rw [quotRFil_sub, ← Submodule.map_inf (quotEquiv U).toLinearMap (quotEquiv U).injective]
      congr 1; ext q
      simp only [Submodule.mem_map, Submodule.mem_inf]
      constructor
      · rintro ⟨x, ⟨hxW, hxF⟩, rfl⟩
        exact ⟨⟨x, hxW, rfl⟩, ⟨x, hxF, rfl⟩⟩
      · rintro ⟨⟨w, hwW, hqw⟩, ⟨x, hxF, hqx⟩⟩
        have hdiff : w - x ∈ U := by
          rw [← Submodule.Quotient.mk_eq_zero U, Submodule.Quotient.mk_sub]
          change Submodule.mkQ U w - Submodule.mkQ U x = 0
          rw [hqw, hqx, sub_self]
        have hxW : x ∈ W := by
          have := W.sub_mem hwW (hUW hdiff)
          simpa using this
        exact ⟨x, ⟨hxW, hxF⟩, hqx⟩
    rw [hleft_eq, hright_eq]
  have hdim_infR : (Module.finrank ℝ (W ⊓ F.sub t : Submodule ℝ (n → ℝ)) : ℝ) =
      (Module.finrank ℝ (⊤ ⊓ (restrictRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ U) → ℝ)) : ℝ) +
      (Module.finrank ℝ (WQ ⊓ (quotRFil F U).sub t : Submodule ℝ (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ)) : ℝ) := by
    exact_mod_cast hdim_inf
  split_ifs <;> linarith

/-! ### Kronecker linear maps, box subspaces, and tensor-product sub/quotient splits -/

def kronMap {n1 n2 m1 m2 : Type 0} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    [Fintype m1] [DecidableEq m1] [Fintype m2] [DecidableEq m2]
    (f : (n1 → ℝ) →ₗ[ℝ] (n2 → ℝ)) (g : (m1 → ℝ) →ₗ[ℝ] (m2 → ℝ)) :
    ((n1 × m1) → ℝ) →ₗ[ℝ] ((n2 × m2) → ℝ) where
  toFun w p := ∑ i : n1, ∑ j : m1, w (i, j) * f (Pi.single i 1) p.1 * g (Pi.single j 1) p.2
  map_add' w1 w2 := by
    funext p; dsimp only [Pi.add_apply]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  map_smul' c w := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma kronMap_kronVec {n1 n2 m1 m2 : Type 0} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2] [Fintype m1] [DecidableEq m1] [Fintype m2] [DecidableEq m2]
    (f : (n1 → ℝ) →ₗ[ℝ] (n2 → ℝ)) (g : (m1 → ℝ) →ₗ[ℝ] (m2 → ℝ))
    (u : n1 → ℝ) (v : m1 → ℝ) :
    kronMap f g (RFil.kronVec u v) = RFil.kronVec (f u) (g v) := by
  have hu : u = ∑ i : n1, u i • Pi.single i (1 : ℝ) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : m1, v j • Pi.single j (1 : ℝ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  funext ⟨a, b⟩
  conv_rhs => rw [hu, hv]
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk, RFil.kronVec, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma kronMap_comp {n1 n2 n3 m1 m2 m3 : Type 0}
    [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2] [Fintype n3] [DecidableEq n3]
    [Fintype m1] [DecidableEq m1] [Fintype m2] [DecidableEq m2] [Fintype m3] [DecidableEq m3]
    (f2 : (n2 → ℝ) →ₗ[ℝ] (n3 → ℝ)) (f1 : (n1 → ℝ) →ₗ[ℝ] (n2 → ℝ))
    (g2 : (m2 → ℝ) →ₗ[ℝ] (m3 → ℝ)) (g1 : (m1 → ℝ) →ₗ[ℝ] (m2 → ℝ)) :
    (kronMap f2 g2).comp (kronMap f1 g1) = kronMap (f2.comp f1) (g2.comp g1) := by
  apply LinearMap.ext; intro w
  have hw : w = ∑ i : n1, ∑ j : m1, w (i, j) • RFil.kronVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    funext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RFil.kronVec, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ a)).elim
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, LinearMap.comp_apply, kronMap_kronVec]

lemma kronMap_id :
    kronMap (LinearMap.id : (n → ℝ) →ₗ[ℝ] (n → ℝ)) (LinearMap.id : (m → ℝ) →ₗ[ℝ] (m → ℝ)) =
      LinearMap.id := by
  apply LinearMap.ext; intro w; funext ⟨a, b⟩
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
  · intro h; exact (h (Finset.mem_univ a)).elim

lemma kronMap_add_left {n1 n2 m1 m2 : Type 0} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2] [Fintype m1] [DecidableEq m1] [Fintype m2] [DecidableEq m2]
    (f1 f2 : (n1 → ℝ) →ₗ[ℝ] (n2 → ℝ)) (g : (m1 → ℝ) →ₗ[ℝ] (m2 → ℝ)) :
    kronMap (f1 + f2) g = kronMap f1 g + kronMap f2 g := by
  apply LinearMap.ext; intro w; funext p
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma kronMap_add_right {n1 n2 m1 m2 : Type 0} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2] [Fintype m1] [DecidableEq m1] [Fintype m2] [DecidableEq m2]
    (f : (n1 → ℝ) →ₗ[ℝ] (n2 → ℝ)) (g1 g2 : (m1 → ℝ) →ₗ[ℝ] (m2 → ℝ)) :
    kronMap f (g1 + g2) = kronMap f g1 + kronMap f g2 := by
  apply LinearMap.ext; intro w; funext p
  simp only [kronMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def boxSub (U : Submodule ℝ (n → ℝ)) (V : Submodule ℝ (m → ℝ)) : Submodule ℝ ((n × m) → ℝ) :=
  Submodule.span ℝ {w : (n × m) → ℝ | ∃ u ∈ U, ∃ v ∈ V, RFil.kronVec u v = w}

lemma kronVec_mem_boxSub {U : Submodule ℝ (n → ℝ)} {V : Submodule ℝ (m → ℝ)}
    {u : n → ℝ} {v : m → ℝ} (hu : u ∈ U) (hv : v ∈ V) :
    RFil.kronVec u v ∈ boxSub U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

lemma boxSub_mono {U1 U2 : Submodule ℝ (n → ℝ)} {V1 V2 : Submodule ℝ (m → ℝ)}
    (hU : U1 ≤ U2) (hV : V1 ≤ V2) : boxSub U1 V1 ≤ boxSub U2 V2 :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hw⟩ => ⟨u, hU hu, v, hV hv, hw⟩

lemma boxSub_bot_left (V : Submodule ℝ (m → ℝ)) : boxSub (⊥ : Submodule ℝ (n → ℝ)) V = ⊥ := by
  rw [boxSub, Submodule.span_eq_bot]
  rintro _ ⟨u, hu, v, _, rfl⟩
  have hu0 : u = 0 := hu
  funext p; simp [RFil.kronVec, hu0]

lemma boxSub_bot_right (U : Submodule ℝ (n → ℝ)) : boxSub U (⊥ : Submodule ℝ (m → ℝ)) = ⊥ := by
  rw [boxSub, Submodule.span_eq_bot]
  rintro _ ⟨u, _, v, hv, rfl⟩
  have hv0 : v = 0 := hv
  funext p; simp [RFil.kronVec, hv0]

lemma boxSub_top_top : boxSub (⊤ : Submodule ℝ (n → ℝ)) (⊤ : Submodule ℝ (m → ℝ)) = ⊤ := by
  rw [eq_top_iff]; intro w _
  have hw : w = ∑ i : n, ∑ j : m, w (i, j) • RFil.kronVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    funext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RFil.kronVec, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hw]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (kronVec_mem_boxSub trivial trivial)

lemma tensorBasis {ι κ : Type 0} [Fintype ι] [Fintype κ]
    (b1 : Module.Basis ι ℝ (n → ℝ)) (b2 : Module.Basis κ ℝ (m → ℝ)) :
    ∃ B : Module.Basis (ι × κ) ℝ ((n × m) → ℝ), ∀ p : ι × κ, B p = RFil.kronVec (b1 p.1) (b2 p.2) := by
  classical
  let vec : ι × κ → ((n × m) → ℝ) := fun p => RFil.kronVec (b1 p.1) (b2 p.2)
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i0, j0⟩
    -- Apply kronMap (b1.coord i0 → single) or directly evaluate via b1.repr and b2.repr
    let f1 : (n → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun u _ => b1.repr u i0
        map_add' := fun x y => by funext _; simp
        map_smul' := fun a x => by funext _; simp }
    let f2 : (m → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v _ => b2.repr v j0
        map_add' := fun x y => by funext _; simp
        map_smul' := fun a x => by funext _; simp }
    have h0 := congrArg (fun w => kronMap f1 f2 w (0, 0)) hc
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, vec, kronMap_kronVec, RFil.kronVec, f1, f2, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [Finset.sum_eq_single (i0, j0)] at h0
    · simpa [Module.Basis.repr_self] using h0
    · intro ⟨i, j⟩ _ hne
      by_cases hi : i = i0
      · have hj : j ≠ j0 := fun h => hne (Prod.ext hi h)
        rw [Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj.symm, mul_zero, mul_zero]
      · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hi), zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    rw [← boxSub_top_top, boxSub, Submodule.span_le]
    rintro _ ⟨u, _, v, _, rfl⟩
    rw [← b1.sum_repr u, ← b2.sum_repr v]
    have hexp : RFil.kronVec (∑ i : ι, b1.repr u i • b1 i) (∑ j : κ, b2.repr v j • b2 j) =
        ∑ p : ι × κ, (b1.repr u p.1 * b2.repr v p.2) • vec p := by
      funext ⟨a, b⟩
      simp only [RFil.kronVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, vec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact ⟨Module.Basis.mk hli hspan, fun p => by simp [Module.Basis.coe_mk, vec]⟩

lemma boxSub_span_basis {ι κ : Type 0} [Fintype ι] [Fintype κ]
    (b1 : Module.Basis ι ℝ (n → ℝ)) (b2 : Module.Basis κ ℝ (m → ℝ))
    (P : ι → Prop) (Q : κ → Prop) :
    boxSub (Submodule.span ℝ {u | ∃ i, P i ∧ b1 i = u})
      (Submodule.span ℝ {v | ∃ j, Q j ∧ b2 j = v}) =
    Submodule.span ℝ {w | ∃ p : ι × κ, (P p.1 ∧ Q p.2) ∧ RFil.kronVec (b1 p.1) (b2 p.2) = w} := by
  apply le_antisymm
  · rw [boxSub, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine Submodule.span_induction (p := fun u _ => RFil.kronVec u v ∈ _)
      (fun u hu' => ?_) (by
        have h0 : RFil.kronVec (0 : n → ℝ) v = 0 := by funext p; simp [RFil.kronVec]
        rw [h0]; exact Submodule.zero_mem _)
      (fun u1 u2 _ _ ih1 ih2 => by
        have ha : RFil.kronVec (u1 + u2) v = RFil.kronVec u1 v + RFil.kronVec u2 v := by
          funext p; simp [RFil.kronVec]; ring
        rw [ha]; exact Submodule.add_mem _ ih1 ih2)
      (fun c u1 _ ih1 => by
        have hs : RFil.kronVec (c • u1) v = c • RFil.kronVec u1 v := by
          funext p; simp [RFil.kronVec]; ring
        rw [hs]; exact Submodule.smul_mem _ c ih1) hu
    rcases hu' with ⟨i, hiP, rfl⟩
    refine Submodule.span_induction (p := fun v _ => RFil.kronVec (b1 i) v ∈ _)
      (fun v hv' => ?_) (by
        have h0 : RFil.kronVec (b1 i) (0 : m → ℝ) = 0 := by funext p; simp [RFil.kronVec]
        rw [h0]; exact Submodule.zero_mem _)
      (fun v1 v2 _ _ ih1 ih2 => by
        have ha : RFil.kronVec (b1 i) (v1 + v2) = RFil.kronVec (b1 i) v1 + RFil.kronVec (b1 i) v2 := by
          funext p; simp [RFil.kronVec]; ring
        rw [ha]; exact Submodule.add_mem _ ih1 ih2)
      (fun c v1 _ ih1 => by
        have hs : RFil.kronVec (b1 i) (c • v1) = c • RFil.kronVec (b1 i) v1 := by
          funext p; simp [RFil.kronVec]; ring
        rw [hs]; exact Submodule.smul_mem _ c ih1) hv
    rcases hv' with ⟨j, hjQ, rfl⟩
    exact Submodule.subset_span ⟨(i, j), ⟨hiP, hjQ⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, ⟨hiP, hjQ⟩, rfl⟩
    exact kronVec_mem_boxSub (Submodule.subset_span ⟨i, hiP, rfl⟩) (Submodule.subset_span ⟨j, hjQ, rfl⟩)

lemma boxSub_inf_boxSub (U1 U2 : Submodule ℝ (n → ℝ)) (V1 V2 : Submodule ℝ (m → ℝ)) :
    boxSub U1 V1 ⊓ boxSub U2 V2 = boxSub (U1 ⊓ U2) (V1 ⊓ V2) := by
  classical
  -- Build a single basis of n → ℝ adapted to U1 and U2 (and same for V1, V2)
  have hex_pair : ∀ {k : Type 0} [Fintype k] [DecidableEq k] (A B : Submodule ℝ (k → ℝ)),
      ∃ (ι : Type 0) (_ : Fintype ι) (b : Module.Basis ι ℝ (k → ℝ)) (PA PB : ι → Prop),
        A = Submodule.span ℝ {x | ∃ i, PA i ∧ b i = x} ∧
        B = Submodule.span ℝ {x | ∃ i, PB i ∧ b i = x} := by
    intro k _ _ A B
    obtain ⟨C1, hC1_le, hC1_sup, hC1_inf⟩ := exists_sub_complement (inf_le_left : A ⊓ B ≤ A)
    obtain ⟨C2, hC2_le, hC2_sup, hC2_inf⟩ := exists_sub_complement (inf_le_right : A ⊓ B ≤ B)
    obtain ⟨C3, _, hC3_sup, hC3_inf⟩ := exists_sub_complement (le_top : A ⊔ B ≤ (⊤ : Submodule ℝ (k → ℝ)))
    let D : Fin 4 → Submodule ℝ (k → ℝ)
      | ⟨0, _⟩ => A ⊓ B
      | ⟨1, _⟩ => C1
      | ⟨2, _⟩ => C2
      | ⟨3, _⟩ => C3
    let ι := (j : Fin 4) × Fin (Module.finrank ℝ (D j))
    let vec : ι → (k → ℝ) := fun x => ((Module.finBasis ℝ (D x.1)) x.2 : k → ℝ)
    have hC1_B : C1 ⊓ B = ⊥ := by
      have : C1 ⊓ B = C1 ⊓ (A ⊓ B) := by rw [← inf_assoc, inf_eq_left.mpr hC1_le]
      rw [this, hC1_inf]
    have hC2_A : C2 ⊓ A = ⊥ := by
      have : C2 ⊓ A = C2 ⊓ (A ⊓ B) := by
        rw [inf_comm A B, ← inf_assoc, inf_eq_left.mpr hC2_le]
      rw [this, hC2_inf]
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let s (j : Fin 4) := ∑ r : Fin (Module.finrank ℝ (D j)), c ⟨j, r⟩ • vec ⟨j, r⟩
      have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
        have h1 : ∑ x : ι, c x • vec x = ∑ j : Fin 4, s j := Fintype.sum_sigma _
        rw [h1, Fin.sum_univ_four] at hc; exact hc
      have hs0m : s 0 ∈ A ⊓ B := Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ ((Module.finBasis ℝ (D 0)) r).2
      have hs1m : s 1 ∈ C1 := Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ ((Module.finBasis ℝ (D 1)) r).2
      have hs2m : s 2 ∈ C2 := Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ ((Module.finBasis ℝ (D 2)) r).2
      have hs3m : s 3 ∈ C3 := Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ ((Module.finBasis ℝ (D 3)) r).2
      have hs30 : s 3 = 0 := by
        have hmem : s 3 ∈ C3 ⊓ (A ⊔ B) := ⟨hs3m, by
          have heq : s 3 = -(s 0 + s 1 + s 2) := eq_neg_of_add_eq_zero_right hsum
          rw [heq]; refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
          · exact Submodule.mem_sup_left hs0m.1
          · exact Submodule.mem_sup_left (hC1_le hs1m)
          · exact Submodule.mem_sup_right (hC2_le hs2m)⟩
        rw [hC3_inf] at hmem; exact hmem
      have hs20 : s 2 = 0 := by
        have hsum2 : s 0 + s 1 + s 2 = 0 := by rw [hs30, add_zero] at hsum; exact hsum
        have hmem : s 2 ∈ C2 ⊓ A := ⟨hs2m, by
          have heq : s 2 = -(s 0 + s 1) := eq_neg_of_add_eq_zero_right hsum2
          rw [heq]; exact Submodule.neg_mem _ (Submodule.add_mem _ hs0m.1 (hC1_le hs1m))⟩
        rw [hC2_A] at hmem; exact hmem
      have hs10 : s 1 = 0 := by
        have hsum1 : s 0 + s 1 = 0 := by rw [hs30, add_zero, hs20, add_zero] at hsum; exact hsum
        have hmem : s 1 ∈ C1 ⊓ (A ⊓ B) := ⟨hs1m, by
          have heq : s 1 = -s 0 := eq_neg_of_add_eq_zero_right hsum1
          rw [heq]; exact Submodule.neg_mem _ hs0m⟩
        rw [hC1_inf] at hmem; exact hmem
      have hs00 : s 0 = 0 := by rw [hs30, hs20, hs10, add_zero, add_zero, add_zero] at hsum; exact hsum
      have hall : ∀ j : Fin 4, s j = 0 := fun j => by
        fin_cases j <;> assumption
      intro ⟨j, r⟩
      have hsub0 : ∑ r' : Fin (Module.finrank ℝ (D j)), c ⟨j, r'⟩ • (Module.finBasis ℝ (D j)) r' = 0 := by
        apply Subtype.ext; simpa [s, vec] using hall j
      exact Fintype.linearIndependent_iff.mp (Module.finBasis ℝ (D j)).linearIndependent _ hsub0 r
    have hspan_D : ∀ j : Fin 4, D j ≤ Submodule.span ℝ {x | ∃ y : ι, y.1 = j ∧ vec y = x} := by
      intro j v hv
      have hrepr := (Module.finBasis ℝ (D j)).sum_repr ⟨v, hv⟩
      have hveq : v = ∑ r : Fin (Module.finrank ℝ (D j)),
          (Module.finBasis ℝ (D j)).repr ⟨v, hv⟩ r • vec ⟨j, r⟩ := by
        have h1 := congrArg (Submodule.subtype (D j)) hrepr.symm
        simpa only [Submodule.coe_subtype, map_sum, map_smul, vec] using h1
      rw [hveq]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, r⟩, rfl, rfl⟩)
    have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
      have hA_le : A ≤ Submodule.span ℝ (Set.range vec) := by
        rw [← hC1_sup]
        exact sup_le
          ((hspan_D 1).trans (Submodule.span_mono (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)))
          ((hspan_D 0).trans (Submodule.span_mono (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)))
      have hB_le : B ≤ Submodule.span ℝ (Set.range vec) := by
        rw [← hC2_sup]
        exact sup_le
          ((hspan_D 2).trans (Submodule.span_mono (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)))
          ((hspan_D 0).trans (Submodule.span_mono (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)))
      rw [← hC3_sup]
      exact sup_le
        ((hspan_D 3).trans (Submodule.span_mono (by rintro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)))
        (sup_le hA_le hB_le)
    let b := Module.Basis.mk hli hspan_top
    refine ⟨ι, inferInstance, b, fun y => y.1 = 0 ∨ y.1 = 1, fun y => y.1 = 0 ∨ y.1 = 2, ?_, ?_⟩
    · apply le_antisymm
      · rw [← hC1_sup]
        exact sup_le
          ((hspan_D 1).trans (Submodule.span_mono (by rintro _ ⟨y, hy, hv⟩; exact ⟨y, Or.inr hy, by simpa [b] using hv⟩)))
          ((hspan_D 0).trans (Submodule.span_mono (by rintro _ ⟨y, hy, hv⟩; exact ⟨y, Or.inl hy, by simpa [b] using hv⟩)))
      · rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩
        simp only [b, Module.Basis.coe_mk]
        rcases hy with hy0 | hy1
        · have hm : vec y ∈ D 0 := hy0 ▸ ((Module.finBasis ℝ (D y.1)) y.2).2
          exact hm.1
        · have hm : vec y ∈ D 1 := hy1 ▸ ((Module.finBasis ℝ (D y.1)) y.2).2
          exact hC1_le hm
    · apply le_antisymm
      · rw [← hC2_sup]
        exact sup_le
          ((hspan_D 2).trans (Submodule.span_mono (by rintro _ ⟨y, hy, hv⟩; exact ⟨y, Or.inr hy, by simpa [b] using hv⟩)))
          ((hspan_D 0).trans (Submodule.span_mono (by rintro _ ⟨y, hy, hv⟩; exact ⟨y, Or.inl hy, by simpa [b] using hv⟩)))
      · rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩
        simp only [b, Module.Basis.coe_mk]
        rcases hy with hy0 | hy2
        · have hm : vec y ∈ D 0 := hy0 ▸ ((Module.finBasis ℝ (D y.1)) y.2).2
          exact hm.2
        · have hm : vec y ∈ D 2 := hy2 ▸ ((Module.finBasis ℝ (D y.1)) y.2).2
          exact hC2_le hm
  obtain ⟨ι, _, b1, PU1, PU2, hU1, hU2⟩ := hex_pair U1 U2
  obtain ⟨κ, _, b2, PV1, PV2, hV1, hV2⟩ := hex_pair V1 V2
  obtain ⟨B, hB⟩ := tensorBasis b1 b2
  have hU12 : U1 ⊓ U2 = Submodule.span ℝ {u | ∃ i, (PU1 i ∧ PU2 i) ∧ b1 i = u} := by
    rw [hU1, hU2, span_inf_span_basis b1 PU1 PU2]
    congr 1; ext w; simp only [Set.mem_ofPred_eq]; tauto
  have hV12 : V1 ⊓ V2 = Submodule.span ℝ {v | ∃ j, (PV1 j ∧ PV2 j) ∧ b2 j = v} := by
    rw [hV1, hV2, span_inf_span_basis b2 PV1 PV2]
    congr 1; ext w; simp only [Set.mem_ofPred_eq]; tauto
  rw [hU1, hU2, hV1, hV2, boxSub_span_basis, boxSub_span_basis]
  have h1 : Submodule.span ℝ {w | ∃ p : ι × κ, (PU1 p.1 ∧ PV1 p.2) ∧ RFil.kronVec (b1 p.1) (b2 p.2) = w} =
      Submodule.span ℝ {w | ∃ p : ι × κ, (PU1 p.1 ∧ PV1 p.2) ∧ B p = w} := by simp_rw [hB]
  have h2 : Submodule.span ℝ {w | ∃ p : ι × κ, (PU2 p.1 ∧ PV2 p.2) ∧ RFil.kronVec (b1 p.1) (b2 p.2) = w} =
      Submodule.span ℝ {w | ∃ p : ι × κ, (PU2 p.1 ∧ PV2 p.2) ∧ B p = w} := by simp_rw [hB]
  rw [h1, h2, span_inf_span_basis B, ← hU1, ← hU2, ← hV1, ← hV2, hU12, hV12, boxSub_span_basis]
  congr 1; ext w; simp only [Set.mem_ofPred_eq, hB]; tauto

lemma tensor_sub_of_adapted {ι κ : Type 0} [Fintype ι] [Fintype κ]
    (F : RFil n) (G : RFil m)
    (bF : Module.Basis ι ℝ (n → ℝ)) (wF : ι → ℝ)
    (hF : ∀ t : ℝ, F.sub t = Submodule.span ℝ {u | ∃ i, t ≤ wF i ∧ bF i = u})
    (bG : Module.Basis κ ℝ (m → ℝ)) (wG : κ → ℝ)
    (hG : ∀ t : ℝ, G.sub t = Submodule.span ℝ {v | ∃ j, t ≤ wG j ∧ bG j = v})
    (t : ℝ) :
    (F.tensor G).sub t =
      Submodule.span ℝ {w : (n × m) → ℝ | ∃ p : ι × κ, t ≤ wF p.1 + wG p.2 ∧
        RFil.kronVec (bF p.1) (bG p.2) = w} := by
  rw [RFil.tensor_sub]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    have ha : F.basis a ∈ F.sub (F.wt a) := Submodule.subset_span ⟨a, le_rfl, rfl⟩
    have hb : G.basis b ∈ G.sub (G.wt b) := Submodule.subset_span ⟨b, le_rfl, rfl⟩
    rw [hF] at ha; rw [hG] at hb
    have hbox : RFil.kronVec (F.basis a) (G.basis b) ∈
        boxSub (Submodule.span ℝ {u | ∃ i, F.wt a ≤ wF i ∧ bF i = u})
          (Submodule.span ℝ {v | ∃ j, G.wt b ≤ wG j ∧ bG j = v}) :=
      kronVec_mem_boxSub ha hb
    rw [boxSub_span_basis] at hbox
    exact Submodule.span_mono (by rintro _ ⟨p, ⟨hi, hj⟩, hw⟩; exact ⟨p, by linarith, hw⟩) hbox
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    have hi : bF i ∈ F.sub (wF i) := by rw [hF]; exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
    have hj : bG j ∈ G.sub (wG j) := by rw [hG]; exact Submodule.subset_span ⟨j, le_rfl, rfl⟩
    have hbox : RFil.kronVec (bF i) (bG j) ∈ boxSub (F.sub (wF i)) (G.sub (wG j)) :=
      kronVec_mem_boxSub hi hj
    unfold RFil.sub at hbox
    rw [boxSub_span_basis F.basis G.basis] at hbox
    exact Submodule.span_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hw⟩; exact ⟨a, b, by linarith, hw⟩) hbox

lemma finrank_boxSub (U : Submodule ℝ (n → ℝ)) (V : Submodule ℝ (m → ℝ)) :
    Module.finrank ℝ (boxSub U V) = Module.finrank ℝ U * Module.finrank ℝ V := by
  let fU : (Fin (Module.finrank ℝ U) → ℝ) →ₗ[ℝ] (n → ℝ) := U.subtype.comp (subEquiv U).symm.toLinearMap
  let fV : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (m → ℝ) := V.subtype.comp (subEquiv V).symm.toLinearMap
  obtain ⟨CU, _, hCU_sup, hCU_inf⟩ := exists_sub_complement (le_top : U ≤ (⊤ : Submodule ℝ (n → ℝ)))
  obtain ⟨CV, _, hCV_sup, hCV_inf⟩ := exists_sub_complement (le_top : V ≤ (⊤ : Submodule ℝ (m → ℝ)))
  have hU_compl : IsCompl U CU := ⟨disjoint_iff.mpr (by rw [inf_comm]; exact hCU_inf),
    codisjoint_iff.mpr (by rw [sup_comm]; exact hCU_sup)⟩
  have hV_compl : IsCompl V CV := ⟨disjoint_iff.mpr (by rw [inf_comm]; exact hCV_inf),
    codisjoint_iff.mpr (by rw [sup_comm]; exact hCV_sup)⟩
  let rU : (n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
    (subEquiv U).toLinearMap.comp (Submodule.projectionOnto U CU hU_compl)
  let rV : (m → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (subEquiv V).toLinearMap.comp (Submodule.projectionOnto V CV hV_compl)
  have hleft : (kronMap rU rV).comp (kronMap fU fV) = LinearMap.id := by
    rw [kronMap_comp]
    have h1 : rU.comp fU = LinearMap.id := by
      apply LinearMap.ext; intro x
      change (subEquiv U) (Submodule.projectionOnto U CU hU_compl ((subEquiv U).symm x : n → ℝ)) = x
      rw [Submodule.projectionOnto_apply_left hU_compl ((subEquiv U).symm x)]; simp
    have h2 : rV.comp fV = LinearMap.id := by
      apply LinearMap.ext; intro y
      change (subEquiv V) (Submodule.projectionOnto V CV hV_compl ((subEquiv V).symm y : m → ℝ)) = y
      rw [Submodule.projectionOnto_apply_left hV_compl ((subEquiv V).symm y)]; simp
    rw [h1, h2, kronMap_id]
  have hinj : Function.Injective (kronMap fU fV) :=
    Function.LeftInverse.injective fun w => by
      have := LinearMap.congr_fun hleft w; simpa using this
  have hrange : LinearMap.range (kronMap fU fV) = boxSub U V := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hw : w = ∑ i, ∑ j, w (i, j) • RFil.kronVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
        funext ⟨a, b⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RFil.kronVec, Pi.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hw, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, kronMap_kronVec]
      exact Submodule.smul_mem _ _ (kronVec_mem_boxSub ((subEquiv U).symm _).2 ((subEquiv V).symm _).2)
    · rw [boxSub, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      refine ⟨RFil.kronVec (subEquiv U ⟨u, hu⟩) (subEquiv V ⟨v, hv⟩), ?_⟩
      rw [kronMap_kronVec]; simp [fU, fV]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma deg_tensor_box (F : RFil n) (G : RFil m)
    (U : Submodule ℝ (n → ℝ)) (V : Submodule ℝ (m → ℝ)) :
    (F.tensor G).deg (boxSub U V) =
      F.deg U * (Module.finrank ℝ V : ℝ) + (Module.finrank ℝ U : ℝ) * G.deg V := by
  let fU : (Fin (Module.finrank ℝ U) → ℝ) →ₗ[ℝ] (n → ℝ) := U.subtype.comp (subEquiv U).symm.toLinearMap
  let fV : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (m → ℝ) := V.subtype.comp (subEquiv V).symm.toLinearMap
  obtain ⟨CU, _, hCU_sup, hCU_inf⟩ := exists_sub_complement (le_top : U ≤ (⊤ : Submodule ℝ (n → ℝ)))
  obtain ⟨CV, _, hCV_sup, hCV_inf⟩ := exists_sub_complement (le_top : V ≤ (⊤ : Submodule ℝ (m → ℝ)))
  have hU_compl : IsCompl U CU := ⟨disjoint_iff.mpr (by rw [inf_comm]; exact hCU_inf),
    codisjoint_iff.mpr (by rw [sup_comm]; exact hCU_sup)⟩
  have hV_compl : IsCompl V CV := ⟨disjoint_iff.mpr (by rw [inf_comm]; exact hCV_inf),
    codisjoint_iff.mpr (by rw [sup_comm]; exact hCV_sup)⟩
  let rU : (n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
    (subEquiv U).toLinearMap.comp (Submodule.projectionOnto U CU hU_compl)
  let rV : (m → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (subEquiv V).toLinearMap.comp (Submodule.projectionOnto V CV hV_compl)
  have hleft : (kronMap rU rV).comp (kronMap fU fV) = LinearMap.id := by
    rw [kronMap_comp]
    have h1 : rU.comp fU = LinearMap.id := by
      apply LinearMap.ext; intro x
      change (subEquiv U) (Submodule.projectionOnto U CU hU_compl ((subEquiv U).symm x : n → ℝ)) = x
      rw [Submodule.projectionOnto_apply_left hU_compl ((subEquiv U).symm x)]; simp
    have h2 : rV.comp fV = LinearMap.id := by
      apply LinearMap.ext; intro y
      change (subEquiv V) (Submodule.projectionOnto V CV hV_compl ((subEquiv V).symm y : m → ℝ)) = y
      rw [Submodule.projectionOnto_apply_left hV_compl ((subEquiv V).symm y)]; simp
    rw [h1, h2, kronMap_id]
  have hinj : Function.Injective (kronMap fU fV) :=
    Function.LeftInverse.injective fun w => by have := LinearMap.congr_fun hleft w; simpa using this
  -- Show (boxSub U V ⊓ (F.tensor G).sub t) = (((restrictRFil F U).tensor (restrictRFil G V)).sub t).map (kronMap fU fV)!
  obtain ⟨bF, wF, inU, hF_sub, hU_eq, hUF_sub⟩ := exists_adapted_basis_of_sub F U
  obtain ⟨bG, wG, inV, hG_sub, hV_eq, hVG_sub⟩ := exists_adapted_basis_of_sub G V
  obtain ⟨B, hB⟩ := tensorBasis bF bG
  have hsub_map : ∀ t : ℝ,
      boxSub U V ⊓ (F.tensor G).sub t =
        (((restrictRFil F U).tensor (restrictRFil G V)).sub t).map (kronMap fU fV) := by
    intro t
    have hLHS : boxSub U V ⊓ (F.tensor G).sub t =
        Submodule.span ℝ {w | ∃ p : Fin (Fintype.card n) × Fin (Fintype.card m),
          (inU p.1 ∧ inV p.2) ∧ t ≤ wF p.1 + wG p.2 ∧ B p = w} := by
      rw [hU_eq, hV_eq, boxSub_span_basis, tensor_sub_of_adapted F G bF wF hF_sub bG wG hG_sub t]
      simp_rw [← hB]
      rw [span_inf_span_basis B]
    rw [hLHS, RFil.tensor_sub, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨k, l⟩, ⟨hkU, hlV⟩, hkl, rfl⟩
      rw [hB]
      have hk_mem : subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩ ∈
          (restrictRFil F U).sub (wF k) := by
        rw [restrictRFil_sub]
        refine ⟨⟨bF k, ?_⟩, ?_, rfl⟩
        · rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩
        · show bF k ∈ U ⊓ F.sub (wF k)
          rw [hUF_sub]; exact Submodule.subset_span ⟨k, hkU, le_rfl, rfl⟩
      have hl_mem : subEquiv V ⟨bG l, by rw [hV_eq]; exact Submodule.subset_span ⟨l, hlV, rfl⟩⟩ ∈
          (restrictRFil G V).sub (wG l) := by
        rw [restrictRFil_sub]
        refine ⟨⟨bG l, ?_⟩, ?_, rfl⟩
        · rw [hV_eq]; exact Submodule.subset_span ⟨l, hlV, rfl⟩
        · show bG l ∈ V ⊓ G.sub (wG l)
          rw [hVG_sub]; exact Submodule.subset_span ⟨l, hlV, le_rfl, rfl⟩
      have hbox : RFil.kronVec
          (subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩)
          (subEquiv V ⟨bG l, by rw [hV_eq]; exact Submodule.subset_span ⟨l, hlV, rfl⟩⟩) ∈
          boxSub ((restrictRFil F U).sub (wF k)) ((restrictRFil G V).sub (wG l)) :=
        kronVec_mem_boxSub hk_mem hl_mem
      unfold RFil.sub at hbox
      rw [boxSub_span_basis (restrictRFil F U).basis (restrictRFil G V).basis] at hbox
      have hmem1 : RFil.kronVec
          (subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩)
          (subEquiv V ⟨bG l, by rw [hV_eq]; exact Submodule.subset_span ⟨l, hlV, rfl⟩⟩) ∈
          Submodule.span ℝ {v | ∃ a b, t ≤ (restrictRFil F U).wt a + (restrictRFil G V).wt b ∧
            RFil.kronVec ((restrictRFil F U).basis a) ((restrictRFil G V).basis b) = v} :=
        Submodule.span_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hv⟩; exact ⟨a, b, by linarith, hv⟩) hbox
      have himg := Submodule.mem_map_of_mem (f := kronMap fU fV) hmem1
      rw [Submodule.map_span] at himg
      have hkm : kronMap fU fV (RFil.kronVec
          (subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩)
          (subEquiv V ⟨bG l, by rw [hV_eq]; exact Submodule.subset_span ⟨l, hlV, rfl⟩⟩)) =
          RFil.kronVec (bF k) (bG l) := by
        rw [kronMap_kronVec]; simp [fU, fV]
      rwa [hkm] at himg
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      rw [kronMap_kronVec]
      have ha_mem : (restrictRFil F U).basis a ∈ (restrictRFil F U).sub ((restrictRFil F U).wt a) :=
        Submodule.subset_span ⟨a, le_rfl, rfl⟩
      have hb_mem : (restrictRFil G V).basis b ∈ (restrictRFil G V).sub ((restrictRFil G V).wt b) :=
        Submodule.subset_span ⟨b, le_rfl, rfl⟩
      rw [restrictRFil_sub] at ha_mem hb_mem
      rcases ha_mem with ⟨u, hu, hequ⟩
      rcases hb_mem with ⟨v, hv, heqv⟩
      have hfu : fU ((restrictRFil F U).basis a) = u.1 := by
        rw [← hequ]; simp [fU]
      have hfv : fV ((restrictRFil G V).basis b) = v.1 := by
        rw [← heqv]; simp [fV]
      rw [hfu, hfv]
      have hu' : u.1 ∈ Submodule.span ℝ {x | ∃ k, (inU k ∧ (restrictRFil F U).wt a ≤ wF k) ∧ bF k = x} := by
        have h1 : u.1 ∈ Submodule.span ℝ {x | ∃ k, inU k ∧ (restrictRFil F U).wt a ≤ wF k ∧ bF k = x} := by
          rw [← hUF_sub]; exact hu
        exact Submodule.span_mono (by rintro _ ⟨k, hk1, hk2, hx⟩; exact ⟨k, ⟨hk1, hk2⟩, hx⟩) h1
      have hv' : v.1 ∈ Submodule.span ℝ {y | ∃ l, (inV l ∧ (restrictRFil G V).wt b ≤ wG l) ∧ bG l = y} := by
        have h1 : v.1 ∈ Submodule.span ℝ {y | ∃ l, inV l ∧ (restrictRFil G V).wt b ≤ wG l ∧ bG l = y} := by
          rw [← hVG_sub]; exact hv
        exact Submodule.span_mono (by rintro _ ⟨l, hl1, hl2, hy⟩; exact ⟨l, ⟨hl1, hl2⟩, hy⟩) h1
      have hbox := kronVec_mem_boxSub hu' hv'
      rw [boxSub_span_basis bF bG] at hbox
      exact Submodule.span_mono (by
        rintro _ ⟨p, ⟨⟨hkU, hkw⟩, ⟨hlV, hlw⟩⟩, hw⟩
        exact ⟨p, ⟨hkU, hlV⟩, by linarith, by rw [hB]; exact hw⟩) hbox
  -- Compare degrees via integral formula!
  have hdeg_eq : (F.tensor G).deg (boxSub U V) = ((restrictRFil F U).tensor (restrictRFil G V)).deg ⊤ := by
    rw [(rfil_deg_eq_integral (F.tensor G) (boxSub U V)).2,
        (rfil_deg_eq_integral ((restrictRFil F U).tensor (restrictRFil G V)) ⊤).2]
    congr 1; funext t
    dsimp only [rfilIntegrand]
    rw [hsub_map t, top_inf_eq, finrank_boxSub, finrank_top, Module.finrank_pi,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [(Submodule.equivMapOfInjective (kronMap fU fV) hinj _).finrank_eq.symm]
  rw [hdeg_eq, rfil_deg_top_tensor, deg_restrictRFil_top, deg_restrictRFil_top,
      Fintype.card_fin, Fintype.card_fin]

/-! ### Left and right subspace/quotient splitting of tensor products -/

lemma deg_tensor_splitLeft (U : Submodule ℝ (n → ℝ)) (Z : Submodule ℝ ((n × m) → ℝ)) :
    ∃ (Z1 : Submodule ℝ ((Fin (Module.finrank ℝ U) × m) → ℝ))
      (Z2 : Submodule ℝ ((Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) × m) → ℝ)),
      Module.finrank ℝ Z = Module.finrank ℝ Z1 + Module.finrank ℝ Z2 ∧
      ∀ (F : RFil n) (G : RFil m),
        (F.tensor G).deg Z ≤
          ((restrictRFil F U).tensor G).deg Z1 + ((quotRFil F U).tensor G).deg Z2 := by
  let fU : (Fin (Module.finrank ℝ U) → ℝ) →ₗ[ℝ] (n → ℝ) := U.subtype.comp (subEquiv U).symm.toLinearMap
  obtain ⟨CU, _, hCU_sup, hCU_inf⟩ := exists_sub_complement (le_top : U ≤ (⊤ : Submodule ℝ (n → ℝ)))
  have hU_compl : IsCompl U CU := ⟨disjoint_iff.mpr (by rw [inf_comm]; exact hCU_inf),
    codisjoint_iff.mpr (by rw [sup_comm]; exact hCU_sup)⟩
  let rU : (n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
    (subEquiv U).toLinearMap.comp (Submodule.projectionOnto U CU hU_compl)
  let qU : (n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ) :=
    (quotEquiv U).toLinearMap.comp (Submodule.mkQ U)
  let sQ : (Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) → ℝ) →ₗ[ℝ] (n → ℝ) :=
    (Submodule.subtype CU).comp
      ((Submodule.quotientEquivOfIsCompl U CU hU_compl).toLinearMap.comp
        (quotEquiv U).symm.toLinearMap)
  have h_rU_fU : rU.comp fU = LinearMap.id := by
    apply LinearMap.ext; intro x
    change (subEquiv U) (Submodule.projectionOnto U CU hU_compl ((subEquiv U).symm x : n → ℝ)) = x
    rw [Submodule.projectionOnto_apply_left hU_compl ((subEquiv U).symm x)]; simp
  have h_qU_sQ : qU.comp sQ = LinearMap.id := by
    apply LinearMap.ext; intro y
    have h1 : Submodule.mkQ U (sQ y) = (quotEquiv U).symm y := by
      have hsym : (Submodule.quotientEquivOfIsCompl U CU hU_compl).symm
          (Submodule.quotientEquivOfIsCompl U CU hU_compl ((quotEquiv U).symm y)) = (quotEquiv U).symm y :=
        LinearEquiv.symm_apply_apply _ _
      exact hsym
    simp [qU, h1]
  have h_split_id : fU.comp rU + sQ.comp qU = LinearMap.id := by
    apply LinearMap.ext; intro x
    have hde : x = (Submodule.projectionOnto U CU hU_compl x : n → ℝ) +
        (Submodule.projectionOnto CU U hU_compl.symm x : n → ℝ) := by
      have hx_top : x ∈ U ⊔ CU := by rw [hU_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx_top with ⟨u, hu, c, hc, rfl⟩
      rw [map_add, map_add,
          Submodule.projectionOnto_apply_left hU_compl ⟨u, hu⟩,
          Submodule.projectionOnto_apply_right hU_compl ⟨c, hc⟩,
          Submodule.projectionOnto_apply_right hU_compl.symm ⟨u, hu⟩,
          Submodule.projectionOnto_apply_left hU_compl.symm ⟨c, hc⟩]
      simp
    have h1 : fU (rU x) = (Submodule.projectionOnto U CU hU_compl x : n → ℝ) := by
      simp [fU, rU]
    have h2 : sQ (qU x) = (Submodule.projectionOnto CU U hU_compl.symm x : n → ℝ) := by
      have hqeq : Submodule.mkQ U x =
          Submodule.mkQ U (Submodule.projectionOnto CU U hU_compl.symm x : n → ℝ) := by
        conv_lhs => rw [hde]
        rw [map_add]
        have h0 : Submodule.mkQ U (Submodule.projectionOnto U CU hU_compl x : n → ℝ) = 0 :=
          (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.projectionOnto U CU hU_compl x).2
        rw [h0, zero_add]
      have heq' : Submodule.quotientEquivOfIsCompl U CU hU_compl (Submodule.mkQ U x) =
          Submodule.projectionOnto CU U hU_compl.symm x := by
        rw [hqeq]
        exact (Submodule.quotientEquivOfIsCompl U CU hU_compl).apply_symm_apply _
      simp only [sQ, qU, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.coe_subtype, heq']
    change fU (rU x) + sQ (qU x) = x
    rw [h1, h2, ← hde]
  have h_qU_fU : qU.comp fU = 0 := by
    apply LinearMap.ext; intro x
    have h0 : Submodule.mkQ U (fU x) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr ((subEquiv U).symm x).2
    simp [qU, h0]
  -- Now lift to Kronecker maps on (n × m → ℝ)!
  let incL := kronMap fU (LinearMap.id : (m → ℝ) →ₗ[ℝ] (m → ℝ))
  let retL := kronMap rU (LinearMap.id : (m → ℝ) →ₗ[ℝ] (m → ℝ))
  let quoL := kronMap qU (LinearMap.id : (m → ℝ) →ₗ[ℝ] (m → ℝ))
  let secL := kronMap sQ (LinearMap.id : (m → ℝ) →ₗ[ℝ] (m → ℝ))
  have h_ret_inc : retL.comp incL = LinearMap.id := by
    rw [kronMap_comp, h_rU_fU, LinearMap.id_comp, kronMap_id]
  have h_quo_sec : quoL.comp secL = LinearMap.id := by
    rw [kronMap_comp, h_qU_sQ, LinearMap.id_comp, kronMap_id]
  have h_quo_inc : quoL.comp incL = 0 := by
    rw [kronMap_comp, h_qU_fU]
    apply LinearMap.ext; intro w; funext p; simp [kronMap]
  have h_inc_ret_add : incL.comp retL + secL.comp quoL = LinearMap.id := by
    rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, ← kronMap_add_left, h_split_id, kronMap_id]
  have hinc_inj : Function.Injective incL :=
    Function.LeftInverse.injective fun w => by have := LinearMap.congr_fun h_ret_inc w; simpa using this
  have hker_quo : LinearMap.ker quoL = boxSub U ⊤ := by
    apply le_antisymm
    · intro w hw
      have hw_id : incL (retL w) + secL (quoL w) = w := by
        have := LinearMap.congr_fun h_inc_ret_add w; simpa using this
      rw [LinearMap.mem_ker.mp hw, map_zero, add_zero] at hw_id
      rw [← hw_id]
      -- incL maps everything into boxSub U ⊤
      let z := retL w
      have hz : z = ∑ i, ∑ j, z (i, j) • RFil.kronVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
        funext ⟨a, b⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RFil.kronVec, Pi.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Ne.symm]
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ a)).elim
      change incL z ∈ boxSub U ⊤
      rw [hz, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, kronMap_kronVec]
      exact Submodule.smul_mem _ _ (kronVec_mem_boxSub ((subEquiv U).symm _).2 trivial)
    · rw [boxSub, Submodule.span_le]
      rintro _ ⟨u, hu, v, _, rfl⟩
      change quoL (RFil.kronVec u v) = 0
      rw [kronMap_kronVec]
      have h0 : qU u = 0 := by
        simp [qU, (Submodule.Quotient.mk_eq_zero U).mpr hu]
      funext p; simp [RFil.kronVec, h0]
  have hrange_inc : LinearMap.range incL = boxSub U ⊤ := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [← hker_quo, LinearMap.mem_ker]
      have := LinearMap.congr_fun h_quo_inc z; simpa using this
    · intro w hw
      rw [← hker_quo, LinearMap.mem_ker] at hw
      have hw_id : incL (retL w) + secL (quoL w) = w := by
        have := LinearMap.congr_fun h_inc_ret_add w; simpa using this
      rw [hw, map_zero, add_zero] at hw_id
      exact ⟨retL w, hw_id⟩
  -- Define Z1 := Z.comap incL and Z2 := Z.map quoL!
  let Z1 : Submodule ℝ ((Fin (Module.finrank ℝ U) × m) → ℝ) := Z.comap incL
  let Z2 : Submodule ℝ ((Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) × m) → ℝ) := Z.map quoL
  have hdim_split : ∀ W : Submodule ℝ ((n × m) → ℝ),
      Module.finrank ℝ W = Module.finrank ℝ (W.comap incL) + Module.finrank ℝ (W.map quoL) := by
    intro W
    let f : W →ₗ[ℝ] ((Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) × m) → ℝ) := quoL.comp W.subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = W.map quoL := by ext q; simp [f]
    have hker_eq : (LinearMap.ker f).map W.subtype = (W.comap incL).map incL := by
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_comap, f]
      constructor
      · rintro ⟨⟨x, hxW⟩, hqx, rfl⟩
        have hxB : x ∈ LinearMap.range incL := by rw [hrange_inc, ← hker_quo]; exact hqx
        rcases hxB with ⟨z, rfl⟩
        exact ⟨z, hxW, rfl⟩
      · rintro ⟨z, hzW, rfl⟩
        exact ⟨⟨incL z, hzW⟩, by have := LinearMap.congr_fun h_quo_inc z; simpa using this, rfl⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (W.comap incL) := by
      have h1 := (Submodule.equivMapOfInjective W.subtype (Submodule.subtype_injective W) (LinearMap.ker f)).finrank_eq
      have h2 := (Submodule.equivMapOfInjective incL hinc_inj (W.comap incL)).finrank_eq
      rw [h1, hker_eq, ← h2]
    rw [hrange, hker_dim] at hrn; omega
  refine ⟨Z1, Z2, hdim_split Z, fun F G => ?_⟩
  -- Show ((F.tensor G).sub t).comap incL = ((restrictRFil F U).tensor G).sub t
  -- and  ((F.tensor G).sub t).map quoL   = ((quotRFil F U).tensor G).sub t!
  obtain ⟨bF, wF, inU, hF_sub, hU_eq, hUF_sub⟩ := exists_adapted_basis_of_sub F U
  obtain ⟨B, hB⟩ := tensorBasis bF G.basis
  have hcomap_sub : ∀ t : ℝ, ((F.tensor G).sub t).comap incL = ((restrictRFil F U).tensor G).sub t := by
    intro t
    have hFG : (F.tensor G).sub t = Submodule.span ℝ
        {w | ∃ p : Fin (Fintype.card n) × Fin (Fintype.card m), t ≤ wF p.1 + G.wt p.2 ∧ B p = w} := by
      rw [tensor_sub_of_adapted F G bF wF hF_sub G.basis G.wt (fun _ => rfl) t]; simp_rw [hB]
    have hinc_mem : ∀ z, z ∈ ((F.tensor G).sub t).comap incL ↔
        incL z ∈ boxSub U ⊤ ⊓ (F.tensor G).sub t := fun z => by
      simp only [Submodule.mem_comap, Submodule.mem_inf, ← hrange_inc, LinearMap.mem_range]
      exact ⟨fun h => ⟨⟨z, rfl⟩, h⟩, fun h => h.2⟩
    have hbox_inf : boxSub U ⊤ ⊓ (F.tensor G).sub t =
        Submodule.span ℝ {w | ∃ p : Fin (Fintype.card n) × Fin (Fintype.card m),
          inU p.1 ∧ t ≤ wF p.1 + G.wt p.2 ∧ B p = w} := by
      have htop_G : (⊤ : Submodule ℝ (m → ℝ)) = Submodule.span ℝ {v | ∃ j, True ∧ G.basis j = v} := by
        symm; rw [eq_top_iff]; intro v _
        rw [← G.basis.sum_repr v]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, trivial, rfl⟩)
      rw [hU_eq, htop_G, boxSub_span_basis, hFG]
      simp_rw [← hB]
      rw [span_inf_span_basis B]
      congr 1; ext w; simp only [Set.mem_ofPred_eq]; tauto
    -- Prove incL '' ((restrictRFil F U).tensor G).sub t = boxSub U ⊤ ⊓ (F.tensor G).sub t!
    have himg_eq : (((restrictRFil F U).tensor G).sub t).map incL = boxSub U ⊤ ⊓ (F.tensor G).sub t := by
      rw [hbox_inf, RFil.tensor_sub, Submodule.map_span]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
        rw [kronMap_kronVec, LinearMap.id_apply]
        have ha_mem : (restrictRFil F U).basis a ∈ (restrictRFil F U).sub ((restrictRFil F U).wt a) :=
          Submodule.subset_span ⟨a, le_rfl, rfl⟩
        rw [restrictRFil_sub] at ha_mem
        rcases ha_mem with ⟨u, hu, hequ⟩
        have hfu : fU ((restrictRFil F U).basis a) = u.1 := by rw [← hequ]; simp [fU]
        rw [hfu]
        have hu' : u.1 ∈ Submodule.span ℝ {x | ∃ k, (inU k ∧ (restrictRFil F U).wt a ≤ wF k) ∧ bF k = x} := by
          have h1 : u.1 ∈ Submodule.span ℝ {x | ∃ k, inU k ∧ (restrictRFil F U).wt a ≤ wF k ∧ bF k = x} := by
            rw [← hUF_sub]; exact hu
          exact Submodule.span_mono (by rintro _ ⟨k, hk1, hk2, hx⟩; exact ⟨k, ⟨hk1, hk2⟩, hx⟩) h1
        have hb' : G.basis b ∈ Submodule.span ℝ {y | ∃ l, l = b ∧ G.basis l = y} :=
          Submodule.subset_span ⟨b, rfl, rfl⟩
        have hbox := kronVec_mem_boxSub hu' hb'
        rw [boxSub_span_basis bF G.basis] at hbox
        exact Submodule.span_mono (by
          rintro _ ⟨⟨k, l⟩, ⟨⟨hkU, hkw⟩, hlb⟩, hw⟩
          exact ⟨(k, l), hkU, by subst hlb; linarith, by rw [hB]; exact hw⟩) hbox
      · rw [Submodule.span_le]
        rintro _ ⟨⟨k, l⟩, hkU, hkl, rfl⟩
        rw [hB]
        have hk_mem : subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩ ∈
            (restrictRFil F U).sub (wF k) := by
          rw [restrictRFil_sub]
          refine ⟨⟨bF k, ?_⟩, ?_, rfl⟩
          · rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩
          · show bF k ∈ U ⊓ F.sub (wF k)
            rw [hUF_sub]; exact Submodule.subset_span ⟨k, hkU, le_rfl, rfl⟩
        have hl_mem : G.basis l ∈ G.sub (G.wt l) := Submodule.subset_span ⟨l, le_rfl, rfl⟩
        have hbox := kronVec_mem_boxSub hk_mem hl_mem
        unfold RFil.sub at hbox
        rw [boxSub_span_basis (restrictRFil F U).basis G.basis] at hbox
        have hmem1 : RFil.kronVec
            (subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩) (G.basis l) ∈
            Submodule.span ℝ {v | ∃ a b, t ≤ (restrictRFil F U).wt a + G.wt b ∧
              RFil.kronVec ((restrictRFil F U).basis a) (G.basis b) = v} :=
          Submodule.span_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hv⟩; exact ⟨a, b, by linarith, hv⟩) hbox
        have himg := Submodule.mem_map_of_mem (f := incL) hmem1
        rw [Submodule.map_span] at himg
        have hkm : incL (RFil.kronVec
            (subEquiv U ⟨bF k, by rw [hU_eq]; exact Submodule.subset_span ⟨k, hkU, rfl⟩⟩) (G.basis l)) =
            RFil.kronVec (bF k) (G.basis l) := by
          rw [kronMap_kronVec]; simp [fU]
        rwa [hkm] at himg
    ext z
    rw [hinc_mem, ← himg_eq]
    exact ⟨fun ⟨z', hz', heq⟩ => hinc_inj heq ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have hmap_sub : ∀ t : ℝ, ((F.tensor G).sub t).map quoL = ((quotRFil F U).tensor G).sub t := by
    intro t
    rw [tensor_sub_of_adapted F G bF wF hF_sub G.basis G.wt (fun _ => rfl) t,
        RFil.tensor_sub, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨⟨k, l⟩, hkl, rfl⟩, rfl⟩
      rw [kronMap_kronVec, LinearMap.id_apply]
      have hk_mem : qU (bF k) ∈ (quotRFil F U).sub (wF k) := by
        rw [quotRFil_sub]
        refine ⟨Submodule.mkQ U (bF k), ⟨bF k, ?_, rfl⟩, rfl⟩
        rw [hF_sub]; exact Submodule.subset_span ⟨k, le_rfl, rfl⟩
      have hl_mem : G.basis l ∈ G.sub (G.wt l) := Submodule.subset_span ⟨l, le_rfl, rfl⟩
      have hbox := kronVec_mem_boxSub hk_mem hl_mem
      unfold RFil.sub at hbox
      rw [boxSub_span_basis (quotRFil F U).basis G.basis] at hbox
      exact Submodule.span_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hv⟩; exact ⟨a, b, by linarith, hv⟩) hbox
    · rw [Submodule.span_le]
      rintro _ ⟨a, b, hab, rfl⟩
      have ha_mem : (quotRFil F U).basis a ∈ (quotRFil F U).sub ((quotRFil F U).wt a) :=
        Submodule.subset_span ⟨a, le_rfl, rfl⟩
      rw [quotRFil_sub] at ha_mem
      rcases ha_mem with ⟨_, ⟨u, huF, rfl⟩, hequ⟩
      have hu' : u ∈ Submodule.span ℝ {x | ∃ k, (quotRFil F U).wt a ≤ wF k ∧ bF k = x} := by
        rw [← hF_sub]; exact huF
      have hb' : G.basis b ∈ Submodule.span ℝ {y | ∃ l, l = b ∧ G.basis l = y} :=
        Submodule.subset_span ⟨b, rfl, rfl⟩
      have hbox := kronVec_mem_boxSub hu' hb'
      rw [boxSub_span_basis bF G.basis] at hbox
      have hmem1 : RFil.kronVec u (G.basis b) ∈
          Submodule.span ℝ {w | ∃ p : Fin (Fintype.card n) × Fin (Fintype.card m),
            t ≤ wF p.1 + G.wt p.2 ∧ RFil.kronVec (bF p.1) (G.basis p.2) = w} :=
        Submodule.span_mono (by
          rintro _ ⟨⟨k, l⟩, ⟨hkw, hlb⟩, hw⟩
          exact ⟨(k, l), by subst hlb; linarith, hw⟩) hbox
      have himg := Submodule.mem_map_of_mem (f := quoL) hmem1
      rw [Submodule.map_span] at himg
      have hkm : quoL (RFil.kronVec u (G.basis b)) = RFil.kronVec ((quotRFil F U).basis a) (G.basis b) := by
        rw [kronMap_kronVec, LinearMap.id_apply]
        have hq : qU u = (quotRFil F U).basis a := hequ
        rw [hq]
      rwa [hkm] at himg
  -- Pointwise integral inequality!
  have hFG := rfil_deg_eq_integral (F.tensor G) Z
  have h1 := rfil_deg_eq_integral ((restrictRFil F U).tensor G) Z1
  have h2 := rfil_deg_eq_integral ((quotRFil F U).tensor G) Z2
  rw [hFG.2, h1.2, h2.2, ← integral_add h1.1 h2.1]
  refine integral_mono hFG.1 (h1.1.add h2.1) fun t => ?_
  dsimp only [Pi.add_apply, rfilIntegrand]
  have hdimZ : (Module.finrank ℝ Z : ℝ) = (Module.finrank ℝ Z1 : ℝ) + (Module.finrank ℝ Z2 : ℝ) := by
    exact_mod_cast hdim_split Z
  have hdim_inf : Module.finrank ℝ (Z ⊓ (F.tensor G).sub t : Submodule ℝ ((n × m) → ℝ)) ≤
      Module.finrank ℝ (Z1 ⊓ ((restrictRFil F U).tensor G).sub t :
        Submodule ℝ ((Fin (Module.finrank ℝ U) × m) → ℝ)) +
      Module.finrank ℝ (Z2 ⊓ ((quotRFil F U).tensor G).sub t :
        Submodule ℝ ((Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) × m) → ℝ)) := by
    rw [hdim_split (Z ⊓ (F.tensor G).sub t)]
    have hL : (Z ⊓ (F.tensor G).sub t).comap incL = Z1 ⊓ ((restrictRFil F U).tensor G).sub t := by
      rw [Submodule.comap_inf, hcomap_sub t]
    have hR : (Z ⊓ (F.tensor G).sub t).map quoL ≤ Z2 ⊓ ((quotRFil F U).tensor G).sub t := by
      rw [← hmap_sub t]
      exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    rw [hL]; exact Nat.add_le_add_left (Submodule.finrank_mono hR) _
  have hdim_infR : (Module.finrank ℝ (Z ⊓ (F.tensor G).sub t : Submodule ℝ ((n × m) → ℝ)) : ℝ) ≤
      (Module.finrank ℝ (Z1 ⊓ ((restrictRFil F U).tensor G).sub t :
        Submodule ℝ ((Fin (Module.finrank ℝ U) × m) → ℝ)) : ℝ) +
      (Module.finrank ℝ (Z2 ⊓ ((quotRFil F U).tensor G).sub t :
        Submodule ℝ ((Fin (Module.finrank ℝ ((n → ℝ) ⧸ U)) × m) → ℝ)) : ℝ) := by
    exact_mod_cast hdim_inf
  split_ifs <;> linarith

lemma deg_tensor_splitRight (V : Submodule ℝ (m → ℝ)) (Z : Submodule ℝ ((n × m) → ℝ)) :
    ∃ (Z1 : Submodule ℝ ((n × Fin (Module.finrank ℝ V)) → ℝ))
      (Z2 : Submodule ℝ ((n × Fin (Module.finrank ℝ ((m → ℝ) ⧸ V))) → ℝ)),
      Module.finrank ℝ Z = Module.finrank ℝ Z1 + Module.finrank ℝ Z2 ∧
      ∀ (F : RFil n) (G : RFil m),
        (F.tensor G).deg Z ≤
          (F.tensor (restrictRFil G V)).deg Z1 + (F.tensor (quotRFil G V)).deg Z2 := by
  let swapNM : ((n × m) → ℝ) ≃ₗ[ℝ] ((m × n) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodComm m n)
  let swapV : ((Fin (Module.finrank ℝ V) × n) → ℝ) ≃ₗ[ℝ] ((n × Fin (Module.finrank ℝ V)) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodComm n (Fin (Module.finrank ℝ V)))
  let swapQ : ((Fin (Module.finrank ℝ ((m → ℝ) ⧸ V)) × n) → ℝ) ≃ₗ[ℝ]
      ((n × Fin (Module.finrank ℝ ((m → ℝ) ⧸ V))) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodComm n (Fin (Module.finrank ℝ ((m → ℝ) ⧸ V))))
  obtain ⟨W1, W2, hdim, hdeg⟩ := deg_tensor_splitLeft V (Z.map swapNM.toLinearMap)
  have hswap_sub : ∀ {a b : Type 0} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (P : RFil a) (Q : RFil b) (t : ℝ),
      (Q.tensor P).sub t = ((P.tensor Q).sub t).map
        (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodComm b a)).toLinearMap := by
    intro a b _ _ _ _ P Q t
    rw [RFil.tensor_sub, RFil.tensor_sub, Submodule.map_span]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨j, i, hij, rfl⟩
      refine ⟨RFil.kronVec (P.basis i) (Q.basis j), ⟨i, j, by linarith, rfl⟩, ?_⟩
      funext ⟨x, y⟩; simp [LinearEquiv.funCongrLeft, RFil.kronVec]; ring
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      refine ⟨j, i, by linarith, ?_⟩
      funext ⟨x, y⟩; simp [LinearEquiv.funCongrLeft, RFil.kronVec]; ring
  refine ⟨W1.map swapV.toLinearMap, W2.map swapQ.toLinearMap, ?_, fun F G => ?_⟩
  · have hZ := (Submodule.equivMapOfInjective swapNM.toLinearMap swapNM.injective Z).finrank_eq
    have h1 := (Submodule.equivMapOfInjective swapV.toLinearMap swapV.injective W1).finrank_eq
    have h2 := (Submodule.equivMapOfInjective swapQ.toLinearMap swapQ.injective W2).finrank_eq
    omega
  · have hL : (F.tensor G).deg Z = (G.tensor F).deg (Z.map swapNM.toLinearMap) :=
      (rfil_deg_map_equiv swapNM (hswap_sub F G) Z).symm
    have hR1 : (F.tensor (restrictRFil G V)).deg (W1.map swapV.toLinearMap) =
        ((restrictRFil G V).tensor F).deg W1 :=
      rfil_deg_map_equiv swapV (hswap_sub (restrictRFil G V) F) W1
    have hR2 : (F.tensor (quotRFil G V)).deg (W2.map swapQ.toLinearMap) =
        ((quotRFil G V).tensor F).deg W2 :=
      rfil_deg_map_equiv swapQ (hswap_sub (quotRFil G V) F) W2
    rw [hL, hR1, hR2]
    exact hdeg G F

end RFilBasic

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltSub
