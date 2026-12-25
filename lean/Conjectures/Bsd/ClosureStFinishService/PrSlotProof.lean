import Conjectures.Bsd.ClosureStFinishService.KernelProof

/-
Profile slot laws (PrSlotTheory) from KernelTheory and flow calculations.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/PrSlot/{Defs,Subdivision,Task,Proof}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.ClosureStFinishService.KernelBase
open Conjectures.Bsd.ClosureStFinishService.SlotAux

/-! ### Profile slots definitions and laws (C07/PrSlot) -/

def prKer {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) (w : ℝ) : W.C.Cut :=
  W.sat (F.fam.S B w) (F.slotKer B w P)

def prSlot {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) : W.C.Radial :=
  (F.fam.slot B).quot (prKer F B P)

abbrev prPS {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) (w : ℝ) : W.C.Ob :=
  (prSlot F B P).obj w

def prExit {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) (w : ℝ) : W.C.Arr :=
  (F.fam.S B w).proj (prKer F B P w)

def prEval {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) (w : ℝ) : W.C.Arr :=
  Arr.comp (prExit F B P w) (F.fam.eval B w)

def prRes {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (B : Box) (P : Profile G) (A : Box) (Q : Profile G) (w : ℝ) : W.C.Arr :=
  (F.fam.res B A w).quotMap (prKer F B P w) (prKer F A Q w)

structure PrSlotLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  charge {P} (hP : F.Regular P) (B w) : F.charge B w P = ↑(W.d (prPS F B P w) / F.fam.ρ : ℝ)
  charge_add (B : Box) (P : Profile G) (w t : ℝ) :
    F.charge B (w + t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ)
  recover (full : F.fam.IsRF S) {B : Box} {P} (hb : P ≤ B.profile) (w) :
    Tendsto (fun v => F.h v P - ↑((v - w) * F.intensity.M P : ℝ)) atTop (𝓝 (F.charge B w P))
  rank {P} (hP : F.Regular P) (B w) : W.r (prPS F B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile)
  d {P} (hP : F.Regular P) (B w t) :
    W.d (prPS F B P (w + t)) = W.d (prPS F B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile))
  bundle {P} (hP : F.Regular P) (B w) : W.Bundle (prPS F B P w)

class PrSlotTheory : Prop where
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} :
    F.Valid → PrSlotLaw F

private lemma eq_of_affine_le {a b c d : ℝ} (hle : ∀ w : ℝ, a + w * b ≤ c + w * d) : b = d := by
  by_contra hne
  let w := (c + 1 - a) / (b - d)
  have e : w * (b - d) = c + 1 - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  linarith [hle w, e]

theorem prSlotTheory [KernelTheory] : PrSlotTheory where
  law {W} _ {S G F} h := by
    have hk := KernelTheory.law h
    have hρ : 0 < F.fam.ρ := h.ρ_pos
    have hrank_PS : ∀ {P}, F.Regular P → ∀ B w,
        W.r (prPS F B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile) := fun {_} r B w => by
      change W.r (cohPost W (F.fam.S B w) (F.slotKer B w _)) = _
      rw [reg_r_post (r.reg B w), h.rf.rank_S, hk.len_slotKer]; ring
    have hbundle_PS : ∀ {P}, F.Regular P → ∀ B w, W.Bundle (prPS F B P w) :=
      fun r B w => reg_bundle_post (r.reg B w)
    have hcharge_PS : ∀ {P}, F.Regular P → ∀ B w,
        F.charge B w P = ↑(W.d (prPS F B P w) / F.fam.ρ : ℝ) := fun {P} r B w => by
      rw [F.charge_of_reg (r.reg B w), ← reg_d_post (r.reg B w)]; rfl
    have hres_on : ∀ B P A Q w, Arr.On (prRes F B P A Q w) (prPS F B P w) (prPS F A Q w) :=
      fun B P A Q w => ⟨by simp [prRes, prPS, prSlot, prKer, (h.rf.valid.res B A w).src],
        by simp [prRes, prPS, prSlot, prKer, (h.rf.valid.res B A w).tgt]⟩
    have hmapKer : ∀ {P Q}, F.Regular P → F.Regular Q → Q ≤ P → ∀ {B A : Box}, A ≤ B → ∀ w,
        (F.fam.res B A w).map (prKer F B P w) ≤ prKer F A Q w := fun {P Q} r s l {B A} ha w => by
      dsimp only [prKer]
      refine reg_map_sat_le (r.reg _ w) (s.reg _ w) (h.rf.valid.res _ _ w) ?_
      rw [hk.map_slotKer_res ha]; exact hk.slotKer_anti _ w l
    have hle_PS : ∀ {A B : Box}, A ≤ B → ∀ {P}, P ≤ A.profile → F.Regular P → ∀ w,
        W.d (prPS F B P w) ≤ W.d (prPS F A P w) := fun {A B} ha {P} hp r w => by
      have hcomap : (F.fam.res B A w).comap (prKer F A P w) = prKer F B P w := by
        dsimp only [prKer]
        rw [← reg_sat_comap (r.reg A w) (h.rf.valid.res B A w), hk.slotKer_res ha, inf_eq_left.mpr hp]
      have hm : (prRes F B P A P w).Mono := by
        unfold prRes
        dsimp only [prKer] at hcomap ⊢
        rw [← (h.rf.valid.res B A w).src, ← (h.rf.valid.res B A w).tgt] at hcomap ⊢
        exact mono_quotMap ((h.rf.valid.res B A w).src.symm ▸ reg_sat_le (r.reg B w))
          ((h.rf.valid.res B A w).tgt.symm ▸ reg_sat_le (r.reg A w)) hcomap
      have hmg : (W.η.arr (prRes F B P A P w)).Mono := mono_arrT W.η hm
      have he : (W.η.arr (prRes F B P A P w)).Epi := Arr.epi_of_le (by
        rw [Arr.Mono.len_eq hmg, W.η.src_arr, W.η.tgt_arr, (hres_on B P A P w).src, (hres_on B P A P w).tgt]
        change W.r (prPS F A P w) ≤ W.r (prPS F B P w)
        rw [hrank_PS r, hrank_PS r, inf_eq_left.mpr hp, inf_eq_left.mpr (hp.trans (Box.profile_mono ha))])
      exact isogeny_d_le ⟨hbundle_PS r B w, hbundle_PS r A w, hres_on B P A P w, hmg, he⟩
    -- Speed formula via subdivision
    have hpost_flows : ∀ {P}, F.Regular P → ∀ B,
        HasRate (fun w => W.d (prPS F B P w)) (W.d (prPS F B P 1) - W.d (prPS F B P 0)) ∧
        (W.d (prPS F B P 1) - W.d (prPS F B P 0)) ∈
          Set.Icc (B.nuLo * W.r (prPS F B P 0)) (B.nuHi * W.r (prPS F B P 0)) := fun {P} r B => by
      let fl := sharpRF_flowsIn h.rf.toSharpRF B
      let st : Stable (F.fam.slot B) S (fun w => F.slotKer B w P) :=
        ⟨fun w => r.reg B w, fun hp _ _ hu => hk.map_slotKer_rad B hp hu P⟩
      have hrate := (isFlow_hasRate fl.toIsFlow).sub (isFlow_hasRate_deg fl.toIsFlow st)
      have hr : HasRate (fun w => W.d (prPS F B P w))
          (radSpeed (F.fam.slot B) - radRate (F.fam.slot B) (fun w => F.slotKer B w P)) :=
        hrate.cong fun w => (reg_d_post (r.reg B w)).symm
      have heq_s : W.d (prPS F B P 1) - W.d (prPS F B P 0) =
          radSpeed (F.fam.slot B) - radRate (F.fam.slot B) (fun w => F.slotKer B w P) := by
        simpa using hr 0 1
      rw [← heq_s] at hr
      refine ⟨hr, ?_⟩
      -- Bounds from sharpness of post-quotient
      have hbd : ∀ t : ℝ, 0 ≤ t → (W.d (prPS F B P 1) - W.d (prPS F B P 0)) * t ∈
          Set.Icc (B.lowDepth (Classical.choose S.exists_mem) t * W.r (prPS F B P 0))
            (B.highDepth (Classical.choose S.exists_mem) t * W.r (prPS F B P 0)) := fun t ht => by
        let p := Classical.choose S.exists_mem
        have hp : p ∈ S := Classical.choose_spec S.exists_mem
        have hs := sharp_postMap (fl.sharp hp (le_add_of_nonneg_right (a := (0 : ℝ)) ht))
          (st.reg 0) (st.map_eq hp (le_add_of_nonneg_right ht))
        have dm := sharp_d_mem hs
        rw [W.place_weight, one_mul, one_mul] at dm
        have hstep := hr 0 (0 + t); rw [add_sub_cancel_left] at hstep
        rw [show 0 + t - 0 = t by ring] at dm
        rw [show cohPost W (F.fam.S B 0) (F.slotKer B 0 P) = prPS F B P 0 from rfl,
            show cohPost W (F.fam.S B (0 + t)) (F.slotKer B (0 + t) P) = prPS F B P (0 + t) from rfl] at dm
        rwa [hstep] at dm
      let p := Classical.choose S.exists_mem
      have le_of_lin : ∀ {a b c : ℝ}, (∀ t : ℝ, 0 ≤ t → (a - b) * t ≤ c) → a ≤ b := fun {a b c} hf => by
        by_contra! hn
        obtain ⟨n, hn⟩ := Archimedean.arch (c + 1) (sub_pos.mpr hn)
        rw [nsmul_eq_mul, mul_comm] at hn
        linarith [hn, hf n (Nat.cast_nonneg n)]
      have hl := r_nonneg W (prPS F B P 0)
      constructor
      · refine le_of_lin (c := B.h * logPrime p * B.nuLo * W.r (prPS F B P 0)) fun t ht => ?_
        have h' : (t - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) B.nuLo_pos.le
        linarith [(hbd t ht).1, mul_le_mul_of_nonneg_right h' hl]
      · refine le_of_lin (c := B.h * logPrime p * B.nuHi * W.r (prPS F B P 0)) fun t ht => ?_
        have := (hbd t ht).2; rw [Box.highDepth] at this; linarith
    let spd (B : Box) (P : Profile G) := W.d (prPS F B P 1) - W.d (prPS F B P 0)
    have haffine : ∀ {P}, F.Regular P → ∀ B w t,
        W.d (prPS F B P (w + t)) = W.d (prPS F B P w) + t * spd B P := fun r B w t => by
      have j := (hpost_flows r B).1 w (w + t)
      rw [add_sub_cancel_left, mul_comm] at j
      exact sub_eq_iff_eq_add'.mp j
    have hspd_res : ∀ {A B : Box}, A ≤ B → ∀ {P}, P ≤ A.profile → F.Regular P → spd B P = spd A P :=
      fun {A B} ha {P} hp r => eq_of_affine_le (a := W.d (prPS F B P 0)) (c := W.d (prPS F A P 0)) fun w => by
        have h1 := haffine r B 0 w; rw [zero_add] at h1
        have h2 := haffine r A 0 w; rw [zero_add] at h2
        rw [← h1, ← h2]; exact hle_PS ha hp r w
    have hspd_zero : ∀ B, spd B 0 = 0 := fun B => by
      obtain ⟨l, r⟩ := (hpost_flows hk.regular_zero B).2
      rw [hrank_PS hk.regular_zero, show (0 : Profile G) ⊓ B.profile = 0 from inf_eq_left.mpr bot_le,
          Intensity.m_zero, mul_zero, mul_zero] at l r
      exact le_antisymm r l
    have hspd_add : ∀ {P Q}, F.Regular P → F.Regular Q → Disjoint P Q → ∀ B,
        spd B (P ⊔ Q) = spd B P + spd B Q := fun {P Q} hP hQ hd B =>
      eq_of_affine_le (a := W.d (prPS F B (P ⊔ Q) 0)) (c := W.d (prPS F B P 0) + W.d (prPS F B Q 0)) fun w => by
        have e := hk.charge_submod B (0 + w) P Q
        rw [hd.eq_bot, bot_eq_zero, hk.charge_zero, add_zero,
            hcharge_PS (hk.regular_sup hP hQ), hcharge_PS hP, hcharge_PS hQ,
            ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div,
            div_le_div_iff_of_pos_right hρ] at e
        rw [mul_add, add_add_add_comm, ← haffine hP, ← haffine hQ, ← haffine (hk.regular_sup hP hQ)]
        exact e
    have hspd_sup : ∀ {ι : Type} {f : ι → Profile G} (_ : ∀ i, F.Regular (f i))
        (_ : Pairwise fun i j => Disjoint (f i) (f j)) (B : Box) (s : Finset ι),
        F.Regular (s.sup f) ∧ spd B (s.sup f) = ∑ i ∈ s, spd B (f i) := by
      intro ι f hr hd B s; classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty, bot_eq_zero, Finset.sum_empty]
        exact ⟨hk.regular_zero, hspd_zero B⟩
      | @insert i s hn ih =>
        rw [Finset.sup_insert, Finset.sum_insert hn, hspd_add (hr i) ih.1
          (Finset.disjoint_sup_right.mpr fun j hj => hd (ne_of_mem_of_not_mem hj hn).symm)]
        exact ⟨hk.regular_sup (hr i) ih.1, congrArg (_ + ·) ih.2⟩
    have hspd : ∀ {P}, F.Regular P → ∀ B, spd B P = F.fam.ρ * F.intensity.M (P ⊓ B.profile) :=
      fun {P} hP B => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
        band_le_of_subdivision B.band (F.fam.ρ * B.h) fun g p => by
          have rc : ∀ i, F.Regular (P ⊓ (B.withBand (g i)).profile) :=
            fun i => hk.regular_inf hP (hk.regular_box _)
          have hd : Pairwise fun i j => Disjoint (P ⊓ (B.withBand (g i)).profile) (P ⊓ (B.withBand (g j)).profile) :=
            fun _ _ ne => (box_disjoint_profile (p.disj ne)).mono inf_le_right inf_le_right
          have hclip_eq : spd B P = spd B (P ⊓ B.profile) := by
            have hker : prKer F B (P ⊓ B.profile) = prKer F B P := by
              funext w; dsimp only [prKer]; rw [hk.slotKer_clip]
            simp only [spd, prPS, prSlot, hker]
          have hcongr_eq : spd B (P ⊓ B.profile) = spd B (Finset.univ.sup fun i => P ⊓ (B.withBand (g i)).profile) := by
            have hδ : F.intensity.δ (P ⊓ B.profile) (Finset.univ.sup fun i => P ⊓ (B.withBand (g i)).profile) = 0 := by
              rw [← Finset.sup_inf_distrib_left]
              have hle_sup : (Finset.univ.sup fun i => ((B.withBand (g i)).profile : Profile G)) ≤ B.profile :=
                Finset.sup_le fun i _ => Box.profile_mono (B.withBand_le (subdiv_le p i))
              have hprof : F.intensity.δ B.profile (Finset.univ.sup fun i => ((B.withBand (g i)).profile : Profile G)) = 0 := by
                rw [intensity_δ_eq, sup_eq_left.mpr hle_sup, inf_eq_right.mpr hle_sup,
                    intensity_m_profile,
                    intensity_m_box_sup F.intensity (fun _ _ ne => p.disj ne) Finset.univ,
                    show ∑ i, (B.withBand (g i)).mass = B.mass by
                      simp only [Box.mass, Box.h_withBand, Box.band_withBand, ← Finset.mul_sum, subdiv_sum_ell p],
                    sub_self]
              exact le_antisymm ((intensity_δ_inf_left ..).trans hprof.le) (by unfold Intensity.δ; exact ENNReal.toReal_nonneg)
            have hke : prKer F B (P ⊓ B.profile) = prKer F B (Finset.univ.sup fun i => P ⊓ (B.withBand (g i)).profile) := by
              funext w; dsimp only [prKer]; rw [hk.slotKer_congr B w hδ]
            simp only [spd, prPS, prSlot, hke]
          have hM_clips : F.intensity.M (P ⊓ B.profile) = ∑ i, F.intensity.M (P ⊓ (B.withBand (g i)).profile) := by
            have hle_sup : (Finset.univ.sup fun i => ((B.withBand (g i)).profile : Profile G)) ≤ B.profile :=
              Finset.sup_le fun i _ => Box.profile_mono (B.withBand_le (subdiv_le p i))
            have hprof : F.intensity.δ B.profile (Finset.univ.sup fun i => ((B.withBand (g i)).profile : Profile G)) = 0 := by
              rw [intensity_δ_eq, sup_eq_left.mpr hle_sup, inf_eq_right.mpr hle_sup,
                  intensity_m_profile,
                  intensity_m_box_sup F.intensity (fun _ _ ne => p.disj ne) Finset.univ,
                  show ∑ i, (B.withBand (g i)).mass = B.mass by
                    simp only [Box.mass, Box.h_withBand, Box.band_withBand, ← Finset.mul_sum, subdiv_sum_ell p],
                  sub_self]
            have hδ : F.intensity.δ (P ⊓ B.profile) (Finset.univ.sup fun i => P ⊓ (B.withBand (g i)).profile) = 0 := by
              rw [← Finset.sup_inf_distrib_left]
              exact le_antisymm ((intensity_δ_inf_left ..).trans hprof.le) (by unfold Intensity.δ; exact ENNReal.toReal_nonneg)
            exact (intensity_M_congr F.intensity hδ).trans (intensity_M_sup_disjoint F.intensity hd Finset.univ)
          rw [sub_zero, hclip_eq, hcongr_eq, (hspd_sup rc hd B Finset.univ).2, hM_clips,
              Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          let Ai := B.withBand (g i)
          have a := B.withBand_le (subdiv_le p i)
          have hp' : P ⊓ Ai.profile ≤ Ai.profile := inf_le_right
          obtain ⟨l, r'⟩ := (hpost_flows (rc i) Ai).2
          rw [hrank_PS (rc i), inf_eq_left.mpr hp'] at l r'
          rw [hspd_res a hp' (rc i)]
          have l' := intensity_nuLo_mul_m_le_M F.intensity hp'
          have r'' := intensity_M_le_nuHi_mul_m F.intensity hp'
          have h1 : |spd Ai (P ⊓ Ai.profile) - F.fam.ρ * F.intensity.M (P ⊓ Ai.profile)| ≤
              Ai.dNu * (F.fam.ρ * F.intensity.m (P ⊓ Ai.profile)) := by
            rw [abs_le, Band.dNu, sub_mul]
            exact ⟨by nlinarith [mul_le_mul_of_nonneg_left r'' hρ.le],
                   by nlinarith [mul_le_mul_of_nonneg_left l' hρ.le]⟩
          have e := intensity_m_le_mass F.intensity hp'
          have hdn : 0 ≤ Ai.dNu := Ai.dNu_pos.le
          refine h1.trans ?_
          calc Ai.dNu * (F.fam.ρ * F.intensity.m (P ⊓ Ai.profile))
              ≤ Ai.dNu * (F.fam.ρ * Ai.mass) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hρ.le) hdn
            _ = F.fam.ρ * B.h * ((g i).dNu * (g i).ell) := by
                simp only [Ai, Box.mass, Box.h_withBand, Box.band_withBand]; ring
    have hd_eq : ∀ {P}, F.Regular P → ∀ B w t,
        W.d (prPS F B P (w + t)) = W.d (prPS F B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile)) :=
      fun r B w t => by rw [haffine r B w t, hspd r B]
    have hcharge_add : ∀ (B : Box) (P : Profile G) (w t : ℝ),
        F.charge B (w + t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ) :=
      fun B P w t => by
        let Q := P ⊓ B.profile
        have clip : ∀ u, F.charge B u P = F.charge B u Q := fun u => by
          unfold PhaseRF.charge; rw [hk.slotKer_clip]
        rw [clip, clip]
        by_cases hr : F.Regular Q
        · rw [hcharge_PS hr, hcharge_PS hr, ← EReal.coe_add, hd_eq hr, inf_eq_left.mpr inf_le_right]
          congr 1; field_simp
        · have top : ∀ u, F.charge B u Q = ⊤ := fun u =>
            not_ne_iff.mp fun ne => hr (hk.regular_of_slot inf_le_right (F.charge_ne_top.mp ne))
          rw [top, top, EReal.top_add_coe]
    exact {
      charge := hcharge_PS
      charge_add := hcharge_add
      recover := fun full {B P} hb w => hk.tendsto_h_sub full hb fun v => by
        simpa [inf_eq_left.mpr hb] using hcharge_add B P w (v - w)
      rank := hrank_PS
      d := hd_eq
      bundle := hbundle_PS
    }

end Conjectures.Bsd.ClosureStFinishService.LocalAux
