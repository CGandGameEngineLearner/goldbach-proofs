import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MultiscaleGrad

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

section MultiscaleTower

noncomputable def fiberSet {α β : Type*} [Fintype α] (f : α → β) (b : β) : Finset α :=
  @Finset.filter α (fun a => f a = b) (Classical.decPred _) Finset.univ

private lemma fiberSet_id {α : Type*} [Fintype α] (a : α) : fiberSet id a = {a} := by
  ext x; simp [fiberSet]

private lemma fiberSet_fst {α β γ : Type*} [Fintype α] [Fintype β] (f : α → γ) (c : γ) :
    fiberSet (fun p : α × β => f p.1) c = fiberSet f c ×ˢ (Finset.univ : Finset β) := by
  ext ⟨a, b⟩; simp [fiberSet]

private lemma sum_fiberSet {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (g : α → ℝ) :
    ∑ b : β, ∑ a ∈ fiberSet f b, g a = ∑ a : α, g a := by
  unfold fiberSet
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g

private lemma multiscale_tower_rec {l : ℕ} {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {sMin : ℕ} (hsMin : 1 ≤ sMin) (h_sMin_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0) (D_base : ℝ) (hD_base_nn : 0 ≤ D_base) :
    ∀ (s : ℕ) (hs_ge : sMin ≤ s) (hs_le : 8 * s ≤ l + 3) (h_sd : (s : ℝ) * Real.sqrt d ≤ 1)
      (Ω : Type) [Fintype Ω] (Ens : Ensemble l Ω) (proj : Ω → Ω0)
      (hmarg : ∀ ω0 : Ω0, ∑ ω ∈ fiberSet proj ω0, Ens.prob ω = E0.prob ω0)
      (nBlock : Ω → BIdx l s → Vec3) (hnBlock : ∀ ω Q, vnormSq (nBlock ω Q) = 1)
      (hE : Ens.avgExpR (H_R l) ≤ (V l : ℝ) * (d + 216 / ((s : ℝ) ^ 10 * d)))
      (hA : ∑ ω : Ω, Ens.prob ω * ∑ Q : BIdx l s,
        ∑ z ∈ blockPlus l s Q, q_site l (Ens.state ω) z (nBlock ω Q) ≤
          90000000000 * (V l : ℝ) * (s : ℝ) ^ 2 * d)
      (hD : Ens.avgRelEnt β ≤ D_base + 70000000000000 * (V l : ℝ) / (s : ℝ) ^ 3 +
          216 * β * (V l : ℝ) / ((s : ℝ) ^ 10 * d)),
    ∃ (sLast : ℕ) (_ : sMin ≤ sLast) (_ : sLast < 2 * sMin) (_ : sLast ≤ s)
      (Ωm : Type) (_ : Fintype Ωm) (Em : Ensemble l Ωm) (projm : Ωm → Ω0)
      (nLast : Ωm → BIdx l sLast → Vec3),
      (∀ ωm Q, vnormSq (nLast ωm Q) = 1) ∧
      (∀ ω0 : Ω0, ∑ ωm ∈ fiberSet projm ω0, Em.prob ωm = E0.prob ω0) ∧
      (Em.avgExpR (H_R l) ≤ 2 * (V l : ℝ) * d) ∧
      (∑ ωm : Ωm, Em.prob ωm * ∑ Q : BIdx l sLast,
        ∑ z ∈ blockPlus l sLast Q, q_site l (Em.state ωm) z (nLast ωm Q) ≤
          360000000000 * (V l : ℝ) * (sMin : ℝ) ^ 2 * d) ∧
      (∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
        (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
          vcross (nLast ωm (blockOf (by omega : 0 < sLast) (by omega : sLast ≤ l + 3) e.1))
            (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
        (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
          vcross (nBlock ω (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) e.1))
            (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) ≤
        7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
        252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s : ℝ)) +
        210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s : ℝ) ^ 4) +
        200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / Real.sqrt d +
        50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s : ℝ) ^ 9) / d) ∧
      (∀ ω0 : Ω0, ∀ x : X l, ∀ a : Fin 3,
        |(∑ ωm ∈ fiberSet projm ω0,
            Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)) -
         (∑ ω ∈ fiberSet proj ω0,
            Ens.prob ω * qExpR (Ens.state ω) (sigma l x a))| ≤
        E0.prob ω0 * (1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / d)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs_ge hs_le h_sd Ω _ Ens proj hmarg nBlock hnBlock hE hA hD
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsMin_pos : (0 : ℝ) < (sMin : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
    have h_s_d : 16 ≤ (s : ℝ) ^ 5 * d := by
      have h1 : (sMin : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
      have h2 := pow_le_pow_left₀ hsMin_pos.le h1 5
      exact h_sMin_d.trans (mul_le_mul_of_nonneg_right h2 hd.le)
    have hs10d2 : (256 : ℝ) ≤ (s : ℝ) ^ 10 * d ^ 2 := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) h_s_d 2
      rw [mul_pow, ← pow_mul] at h1; norm_num at h1; exact h1
    have hE_2d : Ens.avgExpR (H_R l) ≤ 2 * (V l : ℝ) * d := by
      have h216 : 216 / ((s : ℝ) ^ 10 * d) ≤ d := by
        rw [div_le_iff₀ (by positivity)]
        have : (s : ℝ) ^ 10 * d * d = (s : ℝ) ^ 10 * d ^ 2 := by ring
        nlinarith
      exact hE.trans (by nlinarith)
    by_cases hbase : s < 2 * sMin
    · refine ⟨s, hs_ge, hbase, le_rfl, Ω, inferInstance, Ens, proj, nBlock, hnBlock, hmarg, hE_2d, ?_, ?_, ?_⟩
      · have hs2 : (s : ℝ) ≤ 2 * (sMin : ℝ) := by exact_mod_cast hbase.le
        have hs2_sq : (s : ℝ) ^ 2 ≤ 4 * (sMin : ℝ) ^ 2 := by nlinarith
        exact hA.trans (by
          have hm := mul_le_mul_of_nonneg_left hs2_sq (by positivity : (0 : ℝ) ≤ 90000000000 * (V l : ℝ))
          have hm2 := mul_le_mul_of_nonneg_right hm hd.le
          linarith)
      · have hzero : ∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
            (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
              vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
              vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) = 0 := by
          refine Finset.sum_eq_zero fun ω0 _ => Finset.sum_eq_zero fun e _ => ?_
          simp [vnorm_zero_vec]
        rw [hzero]
        have hs_ge_r : (sMin : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        have h_inv_sq : 0 ≤ 1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hsMin_pos) (Real.sqrt_le_sqrt hs_ge_r))
        have h_inv4 : 0 ≤ 1 / (sMin : ℝ) ^ 4 - 1 / (s : ℝ) ^ 4 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hsMin_pos 4) (pow_le_pow_left₀ hsMin_pos.le hs_ge_r 4))
        have h_inv8 : 0 ≤ 1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hsMin_pos 8) (pow_le_pow_left₀ hsMin_pos.le hs_ge_r 8))
        have h_inv9 : 0 ≤ 1 / (sMin : ℝ) ^ 9 - 1 / (s : ℝ) ^ 9 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hsMin_pos 9) (pow_le_pow_left₀ hsMin_pos.le hs_ge_r 9))
        have ht1 : 0 ≤ 7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) := by positivity
        have ht2 : 0 ≤ 252000000000000 * (V l : ℝ) * Real.sqrt (d / β) *
            (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s : ℝ)) := by positivity
        have ht3 : 0 ≤ 210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s : ℝ) ^ 4) := by positivity
        have ht4 : 0 ≤ 200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / Real.sqrt d := by positivity
        have ht5 : 0 ≤ 50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s : ℝ) ^ 9) / d := by positivity
        linarith
      · intro ω0 x a
        rw [sub_self, abs_zero]
        have hs_ge_r : (sMin : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        have h_inv8 : 0 ≤ 1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hsMin_pos 8) (pow_le_pow_left₀ hsMin_pos.le hs_ge_r 8))
        exact mul_nonneg (E0.prob_nn ω0) (by positivity)
    · set s' : ℕ := s / 2
      have hs'_ge : sMin ≤ s' := by omega
      have hs'_pos_nat : 1 ≤ s' := by omega
      have h2s' : 2 * s' ≤ s := by omega
      have hs_le_3s' : s ≤ 3 * s' := by omega
      have hs'_lt : s' < s := by omega
      have hs'_le_l : 8 * s' ≤ l + 3 := by omega
      have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs'_le_s : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'_lt.le
      have h_s'd : (s' : ℝ) * Real.sqrt d ≤ 1 :=
        (mul_le_mul_of_nonneg_right hs'_le_s (Real.sqrt_nonneg d)).trans h_sd
      have h_s'5d : 16 ≤ (s' : ℝ) ^ 5 * d := by
        have h1 : (sMin : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'_ge
        exact h_sMin_d.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsMin_pos.le h1 5) hd.le)
      set M' : ℕ := M_of d s'
      set Ens' := levelStep s' M' Ens
      let proj' : Ω × SeqRec M' (levelList l s').length → Ω0 := fun ωr => proj ωr.1
      let nBlock' : Ω × SeqRec M' (levelList l s').length → BIdx l s' → Vec3 :=
        fun ωr Q => levelN l s' M' ωr.2 Q
      have hnBlock' : ∀ ωr Q, vnormSq (nBlock' ωr Q) = 1 := fun ωr Q => unitOfVec_vnormSq _
      have hmarg' : ∀ ω0 : Ω0,
          ∑ ωr ∈ fiberSet proj' ω0,
            Ens'.prob ωr = E0.prob ω0 := fun ω0 => by
        rw [← hmarg ω0]
        have hfilt : fiberSet proj' ω0 =
            (fiberSet proj ω0) ×ˢ (Finset.univ : Finset (SeqRec M' (levelList l s').length)) :=
          fiberSet_fst proj ω0
        rw [hfilt, Finset.sum_product]
        exact Finset.sum_congr rfl fun ω _ => applyList_marginal M' (levelList l s') Ens ω
      have hstep := levelStep_Z_telescoping_step hβ hd hs'_pos_nat hs'_lt.le hs_le_3s' hs_le h_s'd h_s'5d
        Ens nBlock hnBlock hE_2d hA hD_base_nn hD h2s'
      have h2s'_r : 2 * (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2s'
      have hE' : Ens'.avgExpR (H_R l) ≤ (V l : ℝ) * (d + 216 / ((s' : ℝ) ^ 10 * d)) := by
        have hpow10 : 2 * (s' : ℝ) ^ 10 ≤ (s : ℝ) ^ 10 := by
          have h := pow_le_pow_left₀ (by positivity) h2s'_r 10
          rw [mul_pow] at h; nlinarith only [h, pow_pos hs'_pos 10]
        have h10div : 216 / ((s : ℝ) ^ 10 * d) ≤ 108 / ((s' : ℝ) ^ 10 * d) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hpow10, hd]
        have h1 := hstep.1
        have h2 : (V l : ℝ) * (d + 216 / ((s : ℝ) ^ 10 * d)) + 108 * (V l : ℝ) / ((s' : ℝ) ^ 10 * d) ≤
            (V l : ℝ) * (d + 216 / ((s' : ℝ) ^ 10 * d)) := by
          have hm := mul_le_mul_of_nonneg_left h10div hV_pos.le
          have he1 : (V l : ℝ) * (d + 216 / ((s : ℝ) ^ 10 * d)) + 108 * (V l : ℝ) / ((s' : ℝ) ^ 10 * d) =
              (V l : ℝ) * d + (V l : ℝ) * (216 / ((s : ℝ) ^ 10 * d)) + (V l : ℝ) * (108 / ((s' : ℝ) ^ 10 * d)) := by ring
          have he2 : (V l : ℝ) * (d + 216 / ((s' : ℝ) ^ 10 * d)) =
              (V l : ℝ) * d + (V l : ℝ) * (108 / ((s' : ℝ) ^ 10 * d)) + (V l : ℝ) * (108 / ((s' : ℝ) ^ 10 * d)) := by ring
          linarith only [hm, he1, he2]
        linarith only [h1, hE, h2]
      have hA' : ∑ ωr : Ω × SeqRec M' (levelList l s').length, Ens'.prob ωr * ∑ Q : BIdx l s',
          ∑ z ∈ blockPlus l s' Q, q_site l (Ens'.state ωr) z (nBlock' ωr Q) ≤
          90000000000 * (V l : ℝ) * (s' : ℝ) ^ 2 * d := by
        refine (Finset.sum_le_sum fun ωr _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun Q _ => ?_) (Ens'.prob_nn ωr)).trans hstep.2.1
        have hnn : 0 ≤ ((block l s' Q).card : ℝ) *
            vnormSq (fun a => levelY l s' M' ωr.2 Q a - levelN l s' M' ωr.2 Q a) :=
          mul_nonneg (Nat.cast_nonneg _) (vnormSq_nonneg _)
        linarith
      rcases ih s' hs'_lt hs'_ge hs'_le_l h_s'd (Ω × SeqRec M' (levelList l s').length) Ens' proj'
        hmarg' nBlock' hnBlock' hE' hA' hstep.2.2.1 with
        ⟨sLast, hsLast_ge, hsLast_lt, hsLast_le, Ωm, instm, Em, projm, nLast, hnLast, hmargm, hEm_2d, hAm, hZm, hSigM⟩
      letI : Fintype Ωm := instm
      refine ⟨sLast, hsLast_ge, hsLast_lt, by omega, Ωm, instm, Em, projm, nLast, hnLast, hmargm, hEm_2d, hAm, ?_, ?_⟩
      · have hZ_comb : ∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
            (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega : 0 < sLast) (by omega : sLast ≤ l + 3) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
              vcross (nBlock ω (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) e.1))
                (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) ≤
            (∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
              (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
                vcross (nLast ωm (blockOf (by omega : 0 < sLast) (by omega : sLast ≤ l + 3) e.1))
                  (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
              (∑ ωr ∈ fiberSet proj' ω0,
                Ens'.prob ωr *
                  vcross (nBlock' ωr (blockOf (by omega : 0 < s') (by omega : s' ≤ l + 3) e.1))
                    (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) a))) +
            (∑ ω : Ω, ∑ e : E l, vnorm (fun a =>
              (∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                vcross (levelN l s' M' r (blockOf (by omega : 0 < s') (by omega : s' ≤ l + 3) e.1))
                  (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
              Ens.prob ω * vcross (nBlock ω (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) e.1))
                (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) := by
          have htri_pt : ∀ ω0 : Ω0, ∀ e : E l,
              vnorm (fun a =>
                (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
                  vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
                (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
                  vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) ≤
              vnorm (fun a =>
                (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
                  vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
                (∑ ωr ∈ fiberSet proj' ω0,
                  Ens'.prob ωr *
                    vcross (nBlock' ωr (blockOf (by omega) (by omega) e.1))
                      (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) a)) +
              ∑ ω ∈ fiberSet proj ω0, vnorm (fun a =>
                (∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                  vcross (levelN l s' M' r (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
                Ens.prob ω * vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) := fun ω0 e => by
            have h1 := vnorm_sub_le
              (fun a => ∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
                vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)
              (fun a => ∑ ωr ∈ fiberSet proj' ω0,
                Ens'.prob ωr * vcross (nBlock' ωr (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) a)
              (fun a => ∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
                vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)
            have hfib : (fun a =>
                (∑ ωr ∈ fiberSet proj' ω0,
                  Ens'.prob ωr * vcross (nBlock' ωr (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens'.state ωr) (J_bond l e.1 (tip e) c)) a) -
                (∑ ω ∈ fiberSet proj ω0, Ens.prob ω *
                  vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)) =
                fun a => ∑ ω ∈ fiberSet proj ω0,
                  ((∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                    vcross (levelN l s' M' r (blockOf (by omega) (by omega) e.1))
                      (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
                   Ens.prob ω * vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                     (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) := by
              funext a
              have hfilt : fiberSet proj' ω0 =
                  (fiberSet proj ω0) ×ˢ
                    (Finset.univ : Finset (SeqRec M' (levelList l s').length)) :=
                fiberSet_fst proj ω0
              rw [hfilt, Finset.sum_product, ← Finset.sum_sub_distrib]
            have h2 := vnorm_finset_sum_le (fiberSet proj ω0)
              (fun ω a => (∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                  vcross (levelN l s' M' r (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
                Ens.prob ω * vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a)
            rw [← hfib] at h2
            linarith
          refine (Finset.sum_le_sum fun ω0 _ => Finset.sum_le_sum fun e _ => htri_pt ω0 e).trans ?_
          simp_rw [Finset.sum_add_distrib]
          refine le_of_eq (congrArg (_ + ·) ?_)
          rw [Finset.sum_comm]
          have hfib_sum : ∀ e : E l,
              ∑ ω0 : Ω0, ∑ ω ∈ fiberSet proj ω0,
                vnorm (fun a =>
                  (∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                    vcross (levelN l s' M' r (blockOf (by omega) (by omega) e.1))
                      (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
                  Ens.prob ω * vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) =
              ∑ ω : Ω, vnorm (fun a =>
                  (∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) *
                    vcross (levelN l s' M' r (blockOf (by omega) (by omega) e.1))
                      (fun c => qExpR (Ens'.state (ω, r)) (J_bond l e.1 (tip e) c)) a) -
                  Ens.prob ω * vcross (nBlock ω (blockOf (by omega) (by omega) e.1))
                    (fun c => qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)) a) := fun e =>
            sum_fiberSet _ _
          simp_rw [hfib_sum]
          exact Finset.sum_comm
        have hp1 : 7000000 * (s' : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
            7000000 * (s' : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) ≤
            7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) := by
          have hnn : 0 ≤ 7000000 * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) := by positivity
          have hm := mul_le_mul_of_nonneg_right h2s'_r hnn
          linarith only [hm,
            show 2 * (s' : ℝ) * (7000000 * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β)) =
              7000000 * (s' : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) +
              7000000 * (s' : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) by ring,
            show (s : ℝ) * (7000000 * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β)) =
              7000000 * (s : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D_base / β) by ring]
        have hp2 : 4 / Real.sqrt (s : ℝ) ≤ 3 / Real.sqrt (s' : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos)]
          have hsq : (4 * Real.sqrt (s' : ℝ)) ^ 2 ≤ (3 * Real.sqrt (s : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hs'_pos.le, Real.sq_sqrt hs_pos.le]
            linarith only [h2s'_r, hs'_pos]
          nlinarith only [hsq, Real.sqrt_nonneg (s' : ℝ), Real.sqrt_nonneg (s : ℝ)]
        have hp2_full : 63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s' : ℝ) +
            252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s' : ℝ)) ≤
            252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s : ℝ)) := by
          have hnn : 0 ≤ 63000000000000 * (V l : ℝ) * Real.sqrt (d / β) := by positivity
          have hm := mul_le_mul_of_nonneg_left hp2 hnn
          linarith only [hm,
            show 63000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (4 / Real.sqrt (s : ℝ)) =
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (s : ℝ)) by ring,
            show 63000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (3 / Real.sqrt (s' : ℝ)) =
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (s' : ℝ)) -
              63000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s' : ℝ) by ring,
            show 252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s' : ℝ)) =
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ)) -
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (s' : ℝ)) by ring,
            show 252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s : ℝ)) =
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ)) -
              252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (s : ℝ)) by ring]
        have hp4 : 2 / (s : ℝ) ^ 4 ≤ 1 / (s' : ℝ) ^ 4 := by
          rw [div_le_div_iff₀ (pow_pos hs_pos 4) (pow_pos hs'_pos 4)]
          have h := pow_le_pow_left₀ (by positivity) h2s'_r 4
          rw [mul_pow] at h; nlinarith only [h, pow_pos hs'_pos 4]
        have hp8 : 2 / (s : ℝ) ^ 8 ≤ 1 / (s' : ℝ) ^ 8 := by
          rw [div_le_div_iff₀ (pow_pos hs_pos 8) (pow_pos hs'_pos 8)]
          have h := pow_le_pow_left₀ (by positivity) h2s'_r 8
          rw [mul_pow] at h; nlinarith only [h, pow_pos hs'_pos 8]
        have hp9 : 2 / (s : ℝ) ^ 9 ≤ 1 / (s' : ℝ) ^ 9 := by
          rw [div_le_div_iff₀ (pow_pos hs_pos 9) (pow_pos hs'_pos 9)]
          have h := pow_le_pow_left₀ (by positivity) h2s'_r 9
          rw [mul_pow] at h; nlinarith only [h, pow_pos hs'_pos 9]
        have hstepZ := hstep.2.2.2
        have hp4_full : 105000000 * (V l : ℝ) / (s' : ℝ) ^ 4 +
            210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s' : ℝ) ^ 4) ≤
            210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s : ℝ) ^ 4) := by
          have hm := mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 105000000 * (V l : ℝ))
          linarith only [hm,
            show 105000000 * (V l : ℝ) * (2 / (s : ℝ) ^ 4) = 210000000 * (V l : ℝ) * (1 / (s : ℝ) ^ 4) by ring,
            show 105000000 * (V l : ℝ) * (1 / (s' : ℝ) ^ 4) = 105000000 * (V l : ℝ) / (s' : ℝ) ^ 4 by ring,
            show 210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s' : ℝ) ^ 4) =
              210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4) - 2 * (105000000 * (V l : ℝ) / (s' : ℝ) ^ 4) by ring,
            show 210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s : ℝ) ^ 4) =
              210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4) - 210000000 * (V l : ℝ) * (1 / (s : ℝ) ^ 4) by ring]
        have hp8_full : 100000 * (V l : ℝ) / ((s' : ℝ) ^ 8 * Real.sqrt d) +
            200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / Real.sqrt d ≤
            200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / Real.sqrt d := by
          have hm := mul_le_mul_of_nonneg_left hp8 (by positivity : 0 ≤ 100000 * (V l : ℝ) / Real.sqrt d)
          linarith only [hm,
            show (100000 * (V l : ℝ) / Real.sqrt d) * (2 / (s : ℝ) ^ 8) =
              200000 * (V l : ℝ) * (1 / (s : ℝ) ^ 8) / Real.sqrt d by ring,
            show (100000 * (V l : ℝ) / Real.sqrt d) * (1 / (s' : ℝ) ^ 8) =
              100000 * (V l : ℝ) / ((s' : ℝ) ^ 8 * Real.sqrt d) by ring,
            show 200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / Real.sqrt d =
              200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8) / Real.sqrt d - 2 * (100000 * (V l : ℝ) / ((s' : ℝ) ^ 8 * Real.sqrt d)) by ring,
            show 200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / Real.sqrt d =
              200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8) / Real.sqrt d - 200000 * (V l : ℝ) * (1 / (s : ℝ) ^ 8) / Real.sqrt d by ring]
        have hp9_full : 25000 * (V l : ℝ) / ((s' : ℝ) ^ 9 * d) +
            50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s' : ℝ) ^ 9) / d ≤
            50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s : ℝ) ^ 9) / d := by
          have hm := mul_le_mul_of_nonneg_left hp9 (by positivity : 0 ≤ 25000 * (V l : ℝ) / d)
          linarith only [hm,
            show (25000 * (V l : ℝ) / d) * (2 / (s : ℝ) ^ 9) =
              50000 * (V l : ℝ) * (1 / (s : ℝ) ^ 9) / d by ring,
            show (25000 * (V l : ℝ) / d) * (1 / (s' : ℝ) ^ 9) =
              25000 * (V l : ℝ) / ((s' : ℝ) ^ 9 * d) by ring,
            show 50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s' : ℝ) ^ 9) / d =
              50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9) / d - 2 * (25000 * (V l : ℝ) / ((s' : ℝ) ^ 9 * d)) by ring,
            show 50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s : ℝ) ^ 9) / d =
              50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9) / d - 50000 * (V l : ℝ) * (1 / (s : ℝ) ^ 9) / d by ring]
        linarith only [hZ_comb, hZm, hstepZ, hp1, hp2_full, hp4_full, hp8_full, hp9_full]
      · intro ω0 x a
        have hstep_sig : |(∑ ωr ∈ fiberSet proj' ω0,
              Ens'.prob ωr * qExpR (Ens'.state ωr) (sigma l x a)) -
            (∑ ω ∈ fiberSet proj ω0,
              Ens.prob ω * qExpR (Ens.state ω) (sigma l x a))| ≤
            E0.prob ω0 * (544 / ((s' : ℝ) ^ 8 * d)) := by
          have hfilt : fiberSet proj' ω0 =
              (fiberSet proj ω0) ×ˢ
                (Finset.univ : Finset (SeqRec M' (levelList l s').length)) :=
            fiberSet_fst proj ω0
          rw [hfilt, Finset.sum_product, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hω : ∀ ω : Ω,
              |(∑ r : SeqRec M' (levelList l s').length, Ens'.prob (ω, r) * qExpR (Ens'.state (ω, r)) (sigma l x a)) -
                Ens.prob ω * qExpR (Ens.state ω) (sigma l x a)| ≤
              Ens.prob ω * (544 / ((s' : ℝ) ^ 8 * d)) := fun ω => by
            have hd1 := applyList_cond_supp_drift M' (levelList l s') Ens ω (sigma l x a) (isSupportedOn_sigma l x a)
            simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, sq_abs] at hd1
            have h1 : 2 * (4 : ℝ) * (M' : ℝ) ^ 2 * opNorm (sigma l x a) ≤ 8 * (M' : ℝ) ^ 2 := by
              nlinarith only [sigma_opNorm_le l x a, sq_nonneg (M' : ℝ), opNorm_nonneg (sigma l x a)]
            have hl2 := levelList_site_l2_le hs'_pos_nat hs'_le_l x
            have hls_nn : 0 ≤ ((levelList l s').map (fun wa => wa.1 x ^ 2)).sum := by
              rw [levelList_map_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hM2' := (M_of_bounds hd hs'_pos_nat h_s'd).2.2
            have hprod : 2 * (4 : ℝ) * (M' : ℝ) ^ 2 * opNorm (sigma l x a) *
                ((levelList l s').map (fun wa => wa.1 x ^ 2)).sum ≤ 544 / ((s' : ℝ) ^ 8 * d) := by
              have hm1 := mul_le_mul h1 hl2 hls_nn (by positivity)
              have hm2 := mul_le_mul_of_nonneg_right hM2' (by positivity : (0 : ℝ) ≤ 136 / (s' : ℝ) ^ 6)
              have hl : 8 * (M' : ℝ) ^ 2 * (17 / (s' : ℝ) ^ 6) = (M' : ℝ) ^ 2 * (136 / (s' : ℝ) ^ 6) := by ring
              have hr : 4 / ((s' : ℝ) ^ 2 * d) * (136 / (s' : ℝ) ^ 6) = 544 / ((s' : ℝ) ^ 8 * d) := by
                field_simp [hs'_pos.ne', hd.ne']; ring
              linarith only [hm1, hm2, hl, hr]
            exact hd1.trans (mul_le_mul_of_nonneg_left hprod (Ens.prob_nn ω))
          refine (Finset.sum_le_sum fun ω _ => hω ω).trans ?_
          rw [← Finset.sum_mul, hmarg ω0]
        have htri := abs_add_le
          ((∑ ωm ∈ fiberSet projm ω0, Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)) -
           (∑ ωr ∈ fiberSet proj' ω0,
              Ens'.prob ωr * qExpR (Ens'.state ωr) (sigma l x a)))
          ((∑ ωr ∈ fiberSet proj' ω0,
              Ens'.prob ωr * qExpR (Ens'.state ωr) (sigma l x a)) -
           (∑ ω ∈ fiberSet proj ω0, Ens.prob ω * qExpR (Ens.state ω) (sigma l x a)))
        have hcomb : ((∑ ωm ∈ fiberSet projm ω0, Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)) -
           (∑ ωr ∈ fiberSet proj' ω0,
              Ens'.prob ωr * qExpR (Ens'.state ωr) (sigma l x a))) +
          ((∑ ωr ∈ fiberSet proj' ω0,
              Ens'.prob ωr * qExpR (Ens'.state ωr) (sigma l x a)) -
           (∑ ω ∈ fiberSet proj ω0, Ens.prob ω * qExpR (Ens.state ω) (sigma l x a))) =
          (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)) -
          (∑ ω ∈ fiberSet proj ω0, Ens.prob ω * qExpR (Ens.state ω) (sigma l x a)) := by ring
        rw [hcomb] at htri
        have hp8 : 2 / (s : ℝ) ^ 8 ≤ 1 / (s' : ℝ) ^ 8 := by
          rw [div_le_div_iff₀ (pow_pos hs_pos 8) (pow_pos hs'_pos 8)]
          have h := pow_le_pow_left₀ (by positivity) h2s'_r 8
          rw [mul_pow] at h; nlinarith only [h, pow_pos hs'_pos 8]
        have hpot : 544 / ((s' : ℝ) ^ 8 * d) + 1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / d ≤
            1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / d := by
          have hm := mul_le_mul_of_nonneg_left hp8 (by positivity : 0 ≤ 544 / d)
          linarith only [hm,
            show (544 / d) * (2 / (s : ℝ) ^ 8) = 1088 * (1 / (s : ℝ) ^ 8) / d by ring,
            show (544 / d) * (1 / (s' : ℝ) ^ 8) = 544 / ((s' : ℝ) ^ 8 * d) by ring,
            show 1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / d =
              1088 * (1 / (sMin : ℝ) ^ 8) / d - 2 * (544 / ((s' : ℝ) ^ 8 * d)) by ring,
            show 1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s : ℝ) ^ 8) / d =
              1088 * (1 / (sMin : ℝ) ^ 8) / d - 1088 * (1 / (s : ℝ) ^ 8) / d by ring]
        have hsig_m := hSigM ω0 x a
        have hm := mul_le_mul_of_nonneg_left hpot (E0.prob_nn ω0)
        linarith only [htri, hstep_sig, hsig_m, hm,
          show E0.prob ω0 * (544 / ((s' : ℝ) ^ 8 * d) + 1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / d) =
            E0.prob ω0 * (544 / ((s' : ℝ) ^ 8 * d)) + E0.prob ω0 * (1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s' : ℝ) ^ 8) / d) by ring]

theorem multiscale_coarse_ensemble {l sMin s0 : ℕ} {β d : ℝ} {τ : Mat l} (hτ : IsDensity τ)
    (hβ : 0 < β) (hd : 0 < d) (hsMin : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (h_s0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (h_sMin_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hE_init : qExpR τ (H_R l) ≤ (V l : ℝ) * d) :
    let M0 : ℕ := M_of d s0
    let D0_bd : ℝ := relEntGibbs hτ.hermitian (H_R_herm l) β +
      3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
    ∃ (Ω0 : Type) (_ : Fintype Ω0) (E0 : Ensemble l Ω0)
      (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l),
      (∀ ω0 x, vnormSq (n0 ω0 x) = 1) ∧
      (∀ ω0 x, vnorm (mBar ω0 x) ≤ 1) ∧
      (E0.avgRelEnt β ≤ D0_bd + 108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) ∧
      (∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤
        90000000000 * (V l : ℝ) * (s0 : ℝ) ^ 2 * d) ∧
      (∀ ω0 x a, 0 < E0.prob ω0 →
        |mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)| ≤ 1088 / ((sMin : ℝ) ^ 8 * d)) ∧
      (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤
        30000000 * (V l : ℝ) * (sMin : ℝ) * d +
        4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D0_bd / β) +
          252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
          210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 +
          200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
          50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d))) ∧
      (∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
        |E0.avgExpR A - qExpR τ A| ≤
          136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A / ((s0 : ℝ) ^ 8 * d)) := by
  intro M0 D0_bd
  have hs0 : 1 ≤ s0 := by omega
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsMin_pos : (0 : ℝ) < (sMin : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
  rcases M_of_bounds hd hs0 h_s0_d with ⟨hM0_1, hM0_inv2, hM0_2⟩
  have h_s0_5d : 16 ≤ (s0 : ℝ) ^ 5 * d := by
    have h1 : (sMin : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge
    exact h_sMin_d.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsMin_pos.le h1 5) hd.le)
  have hs0_10d2 : (256 : ℝ) ≤ (s0 : ℝ) ^ 10 * d ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) h_s0_5d 2
    rw [mul_pow, ← pow_mul] at h1; norm_num at h1; exact h1
  set Ω0 := Unit × SeqRec M0 (levelList l s0).length
  set E0 : Ensemble l Ω0 := levelStep s0 M0 (Ensemble.singleton l hτ)
  let nBlock0 : Ω0 → BIdx l s0 → Vec3 := fun ω0 Q => levelN l s0 M0 ω0.2 Q
  have hnBlock0 : ∀ ω0 Q, vnormSq (nBlock0 ω0 Q) = 1 := fun ω0 Q => unitOfVec_vnormSq _
  have hsing_E : (Ensemble.singleton l hτ).avgExpR (H_R l) = qExpR τ (H_R l) := by
    simp [Ensemble.avgExpR, Ensemble.singleton]
  have hsing_D : (Ensemble.singleton l hτ).avgRelEnt β = relEntGibbs hτ.hermitian (H_R_herm l) β := by
    simp [Ensemble.avgRelEnt, Ensemble.singleton]
  have hM0_s8 : (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 8 ≤ 4 / ((s0 : ℝ) ^ 10 * d) := by
    have h1 := div_le_div_of_nonneg_right hM0_2 (by positivity : (0 : ℝ) ≤ (s0 : ℝ) ^ 8)
    exact h1.trans_eq (by field_simp [hs0_pos.ne', hd.ne'])
  have hM0_s6 : (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6 ≤ (4 / 256 : ℝ) * ((s0 : ℝ) ^ 2 * d) := by
    have h1 := div_le_div_of_nonneg_right hM0_2 (by positivity : (0 : ℝ) ≤ (s0 : ℝ) ^ 6)
    have h2 : 4 / ((s0 : ℝ) ^ 2 * d) / (s0 : ℝ) ^ 6 = 4 / ((s0 : ℝ) ^ 10 * d ^ 2) * ((s0 : ℝ) ^ 2 * d) := by
      field_simp [hs0_pos.ne', hd.ne']
    rw [h2] at h1
    have h3 : 4 / ((s0 : ℝ) ^ 10 * d ^ 2) ≤ 4 / 256 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0_10d2
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hE0_drift : E0.avgExpR (H_R l) - qExpR τ (H_R l) ≤ 108 * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by
    have hd0 := levelStep_H_R_drift (M := M0) hs0 hs0_le (Ensemble.singleton l hτ)
    rw [hsing_E] at hd0
    have hle := (le_abs_self _).trans hd0
    have h2 : 27 * (V l : ℝ) * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 8 ≤ 108 * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by
      rw [show 27 * (V l : ℝ) * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 8 = (27 * (V l : ℝ)) * ((M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 8) by ring]
      exact (mul_le_mul_of_nonneg_left hM0_s8 (by positivity)).trans_eq (by ring)
    linarith
  have hE0_bd : E0.avgExpR (H_R l) ≤ (V l : ℝ) * (d + 216 / ((s0 : ℝ) ^ 10 * d)) := by
    have hnn : 0 ≤ (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by positivity
    have hexp : (V l : ℝ) * (d + 216 / ((s0 : ℝ) ^ 10 * d)) =
        (V l : ℝ) * d + 216 * ((V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) := by ring
    have hexp2 : 108 * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) =
        108 * ((V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) := by ring
    linarith only [hE_init, hE0_drift, hnn, hexp, hexp2]
  have hE0_tight : E0.avgExpR (H_R l) ≤ (1 + 108 / 256 : ℝ) * (V l : ℝ) * d := by
    have h1a : 108 / ((s0 : ℝ) ^ 10 * d ^ 2) ≤ 108 / 256 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0_10d2
    have h1b : 108 * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) =
        (108 / ((s0 : ℝ) ^ 10 * d ^ 2)) * ((V l : ℝ) * d) := by
      field_simp [hs0_pos.ne', hd.ne']
    have h1 : 108 * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) ≤ (108 / 256 : ℝ) * (V l : ℝ) * d := by
      rw [h1b]; exact (mul_le_mul_of_nonneg_right h1a (by positivity)).trans_eq (by ring)
    linarith
  have hA0 : ∑ ω0 : Ω0, E0.prob ω0 * ∑ Q : BIdx l s0,
      ∑ z ∈ blockPlus l s0 Q, q_site l (E0.state ω0) z (nBlock0 ω0 Q) ≤
      90000000000 * (V l : ℝ) * (s0 : ℝ) ^ 2 * d := by
    have hfl7 := levelStep_fl7_bound hs0 hs0_le hM0_1 (Ensemble.singleton l hτ)
    have hle_fl7 : ∑ ω0 : Ω0, E0.prob ω0 * ∑ Q : BIdx l s0,
        ∑ z ∈ blockPlus l s0 Q, q_site l (E0.state ω0) z (nBlock0 ω0 Q) ≤
        4320 * (V l : ℝ) * (144 / (M0 : ℝ) ^ 2 + 9792 * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6) +
        35000000000 * (s0 : ℝ) ^ 2 * E0.avgExpR (H_R l) := by
      refine (Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun Q _ => ?_) (E0.prob_nn ω0)).trans hfl7
      have hnn : 0 ≤ ((block l s0 Q).card : ℝ) *
          vnormSq (fun a => levelY l s0 M0 ω0.2 Q a - levelN l s0 M0 ω0.2 Q a) :=
        mul_nonneg (Nat.cast_nonneg _) (vnormSq_nonneg _)
      linarith
    have hacc_b : 4320 * (V l : ℝ) * (144 / (M0 : ℝ) ^ 2 + 9792 * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6) ≤
        1300000 * (V l : ℝ) * (s0 : ℝ) ^ 2 * d := by
      have h1 : 144 / (M0 : ℝ) ^ 2 ≤ 144 * ((s0 : ℝ) ^ 2 * d) := by
        rw [show 144 / (M0 : ℝ) ^ 2 = 144 * (1 / (M0 : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hM0_inv2 (by norm_num)
      have h2 : 9792 * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6 ≤ 153 * ((s0 : ℝ) ^ 2 * d) := by
        rw [show 9792 * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6 = 9792 * ((M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6) by ring]
        exact (mul_le_mul_of_nonneg_left hM0_s6 (by norm_num)).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left (show 144 / (M0 : ℝ) ^ 2 + 9792 * (M0 : ℝ) ^ 2 / (s0 : ℝ) ^ 6 ≤
        297 * ((s0 : ℝ) ^ 2 * d) by linarith) (by positivity : (0 : ℝ) ≤ 4320 * (V l : ℝ))
      have hVsd_nn : 0 ≤ (V l : ℝ) * (s0 : ℝ) ^ 2 * d := by positivity
      linarith
    have hHR_b : 35000000000 * (s0 : ℝ) ^ 2 * E0.avgExpR (H_R l) ≤
        (35000000000 * (1 + 108 / 256 : ℝ)) * (V l : ℝ) * (s0 : ℝ) ^ 2 * d := by
      exact (mul_le_mul_of_nonneg_left hE0_tight (by positivity : (0 : ℝ) ≤ 35000000000 * (s0 : ℝ) ^ 2)).trans_eq (by ring)
    have hVsd_nn : 0 ≤ (V l : ℝ) * (s0 : ℝ) ^ 2 * d := by positivity
    linarith
  have hD0_rel : E0.avgRelEnt β ≤ D0_bd + 108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by
    have hru := levelStep_relEnt_uncond (M := M0) hs0 β (Ensemble.singleton l hτ)
    rw [hsing_D, hsing_E] at hru
    have hβE : β * (E0.avgExpR (H_R l) - qExpR τ (H_R l)) ≤ 108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) :=
      (mul_le_mul_of_nonneg_left hE0_drift hβ.le).trans_eq (by ring)
    linarith
  have hD0_bd_nn : 0 ≤ D0_bd := by
    have h1 := relEntGibbs_nonneg hτ (H_R_herm l) β
    have h2 : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
    have h3 : 0 ≤ 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hD0_rec : E0.avgRelEnt β ≤ D0_bd + 70000000000000 * (V l : ℝ) / (s0 : ℝ) ^ 3 +
      216 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by
    have h1 : 0 ≤ 70000000000000 * (V l : ℝ) / (s0 : ℝ) ^ 3 := by positivity
    have h2 : 0 ≤ β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) := by positivity
    have hexp : 216 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) =
        108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) + 108 * (β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) := by ring
    linarith only [hD0_rel, h1, h2, hexp]
  have hmarg0 : ∀ ω0 : Ω0,
      ∑ ω ∈ fiberSet id ω0, E0.prob ω = E0.prob ω0 := fun ω0 => by
    rw [fiberSet_id, Finset.sum_singleton]
  rcases multiscale_tower_rec hβ hd hsMin h_sMin_d E0 D0_bd hD0_bd_nn s0 hs0_ge hs0_le h_s0_d
    Ω0 E0 id hmarg0 nBlock0 hnBlock0 hE0_bd hA0 hD0_rec with
    ⟨sLast, hsLast_ge, hsLast_lt, hsLast_le, Ωm, instm, Em, projm, nLast, hnLast, hmargm, hEm_2d, hAm, hZm, hSigM⟩
  letI : Fintype Ωm := instm
  let n0 : Ω0 → X l → Vec3 := fun ω0 x => nBlock0 ω0 (blockOf (by omega) (by omega) x)
  let mBar : Ω0 → Field l := fun ω0 x a =>
    if 0 < E0.prob ω0 then
      (E0.prob ω0)⁻¹ * ∑ ωm ∈ fiberSet projm ω0,
        Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)
    else 0
  have hmBar_mul : ∀ ω0 : Ω0, ∀ x : X l, ∀ a : Fin 3,
      E0.prob ω0 * mBar ω0 x a =
        ∑ ωm ∈ fiberSet projm ω0,
          Em.prob ωm * qExpR (Em.state ωm) (sigma l x a) := fun ω0 x a => by
    dsimp only [mBar]
    by_cases hp : 0 < E0.prob ω0
    · rw [if_pos hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    · rw [if_neg hp, mul_zero]
      have h0 : E0.prob ω0 = 0 := le_antisymm (not_lt.mp hp) (E0.prob_nn ω0)
      have hfib0 := hmargm ω0
      rw [h0] at hfib0
      have hall0 : ∀ ωm ∈ fiberSet projm ω0, Em.prob ωm = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ωm _ => Em.prob_nn ωm).mp hfib0
      exact (Finset.sum_eq_zero fun ωm hωm => by rw [hall0 ωm hωm, zero_mul]).symm
  refine ⟨Ω0, inferInstance, E0, n0, mBar, fun ω0 x => hnBlock0 ω0 _, ?_, hD0_rel, ?_, ?_, ?_, ?_⟩
  · intro ω0 x
    dsimp only [mBar]
    by_cases hp : 0 < E0.prob ω0
    · simp only [if_pos hp]
      rw [vnorm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      have hsum_le : vnorm (fun a => ∑ ωm ∈ fiberSet projm ω0,
          Em.prob ωm * qExpR (Em.state ωm) (sigma l x a)) ≤ E0.prob ω0 := by
        refine (vnorm_finset_sum_le _ _).trans ?_
        calc ∑ ωm ∈ fiberSet projm ω0,
              vnorm (fun a => Em.prob ωm * qExpR (Em.state ωm) (sigma l x a))
            ≤ ∑ ωm ∈ fiberSet projm ω0, Em.prob ωm := by
              refine Finset.sum_le_sum fun ωm _ => ?_
              rw [vnorm_smul_vec, abs_of_nonneg (Em.prob_nn ωm)]
              have hv1 : vnorm (fun a => qExpR (Em.state ωm) (sigma l x a)) ≤ 1 := by
                have hsq : vnorm (fun a => qExpR (Em.state ωm) (sigma l x a)) ^ 2 ≤ 1 := by
                  rw [vnorm_sq]; exact qExpR_sigma_normSq_le_one l (Em.state_dens ωm) x
                nlinarith only [hsq, vnorm_nonneg (fun a => qExpR (Em.state ωm) (sigma l x a))]
              exact (mul_le_mul_of_nonneg_left hv1 (Em.prob_nn ωm)).trans_eq (mul_one _)
          _ = E0.prob ω0 := hmargm ω0
      calc (E0.prob ω0)⁻¹ * vnorm (fun a => ∑ ωm ∈ fiberSet projm ω0,
              Em.prob ωm * qExpR (Em.state ωm) (sigma l x a))
          ≤ (E0.prob ω0)⁻¹ * E0.prob ω0 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp.le)
        _ = 1 := inv_mul_cancel₀ hp.ne'
    · simp only [if_neg hp]; rw [vnorm_zero_vec]; exact zero_le_one
  · refine (Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left ?_ (E0.prob_nn ω0)).trans hA0
    have hcov : (Finset.univ : Finset (X l)) = (Finset.univ : Finset (BIdx l s0)).biUnion (block l s0) :=
      (block_cover l s0 (by omega) (by omega)).symm
    conv_lhs => rw [hcov]
    rw [Finset.sum_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne)]
    refine Finset.sum_le_sum fun Q _ => ?_
    have heq : ∑ x ∈ block l s0 Q, q_site l (E0.state ω0) x (n0 ω0 x) =
        ∑ x ∈ block l s0 Q, q_site l (E0.state ω0) x (nBlock0 ω0 Q) :=
      Finset.sum_congr rfl fun x hx => by
        dsimp only [n0]; rw [blockOf_eq_of_mem (by omega) (by omega) hx]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (block_subset_blockPlus hs0 hs0_le Q)
      (fun z _ _ => q_site_nonneg l (E0.state_dens ω0) z (unitOfVec_normSq _))
  · intro ω0 x a hp
    have hs := hSigM ω0 x a
    have hfilt0 : fiberSet id ω0 = {ω0} := fiberSet_id ω0
    rw [hfilt0, Finset.sum_singleton, ← hmBar_mul ω0 x a, ← mul_sub, abs_mul, abs_of_nonneg hp.le] at hs
    have hdiv := le_of_mul_le_mul_left hs hp
    have hinv_nn : 0 ≤ 1 / (s0 : ℝ) ^ 8 := by positivity
    have hle : 1088 * (1 / (sMin : ℝ) ^ 8 - 1 / (s0 : ℝ) ^ 8) / d ≤ 1088 / ((sMin : ℝ) ^ 8 * d) := by
      rw [show 1088 / ((sMin : ℝ) ^ 8 * d) = 1088 * (1 / (sMin : ℝ) ^ 8) / d by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hinv_nn]) hd.le
    exact hdiv.trans hle
  · have htc6 := level_end_tc6_bound (by omega : 1 ≤ sLast) (by omega : 8 * sLast ≤ l + 3) Em nLast hnLast
    have htc6_num : ∑ ωm : Ωm, Em.prob ωm * ∑ e : E l,
        vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
          4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
            (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) ≤
        30000000 * (V l : ℝ) * (sMin : ℝ) * d := by
      refine htc6.trans ?_
      have hprod : Em.avgExpR (H_R l) * (∑ ωm : Ωm, Em.prob ωm * ∑ Q : BIdx l sLast,
          ∑ z ∈ blockPlus l sLast Q, q_site l (Em.state ωm) z (nLast ωm Q)) ≤
          (900000 * (V l : ℝ) * (sMin : ℝ) * d) ^ 2 := by
        have hHR_nn : 0 ≤ Em.avgExpR (H_R l) := by
          rw [Ensemble.avgExpR_H_R_eq_sum]
          exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun ωm _ =>
            mul_nonneg (Em.prob_nn ωm) (qExpR_h_bond_nonneg (Em.state_dens ωm) _ _)
        have hAm_nn : 0 ≤ ∑ ωm : Ωm, Em.prob ωm * ∑ Q : BIdx l sLast,
            ∑ z ∈ blockPlus l sLast Q, q_site l (Em.state ωm) z (nLast ωm Q) :=
          Finset.sum_nonneg fun ωm _ => mul_nonneg (Em.prob_nn ωm)
            (Finset.sum_nonneg fun Q _ => Finset.sum_nonneg fun z _ =>
              q_site_nonneg l (Em.state_dens ωm) z (by
                have h := hnLast ωm Q; unfold vnormSq vdot at h
                exact (Finset.sum_congr rfl fun a _ => sq _).trans h))
        have hm := mul_le_mul hEm_2d hAm hAm_nn (by positivity)
        have hnn : 0 ≤ ((V l : ℝ) * (sMin : ℝ) * d) ^ 2 := by positivity
        linarith only [hm, hnn,
          show 2 * (V l : ℝ) * d * (360000000000 * (V l : ℝ) * (sMin : ℝ) ^ 2 * d) =
            720000000000 * ((V l : ℝ) * (sMin : ℝ) * d) ^ 2 by ring,
          show (900000 * (V l : ℝ) * (sMin : ℝ) * d) ^ 2 =
            810000000000 * ((V l : ℝ) * (sMin : ℝ) * d) ^ 2 by ring]
      have hsq : Real.sqrt (Em.avgExpR (H_R l) * (∑ ωm : Ωm, Em.prob ωm * ∑ Q : BIdx l sLast,
          ∑ z ∈ blockPlus l sLast Q, q_site l (Em.state ωm) z (nLast ωm Q))) ≤
          900000 * (V l : ℝ) * (sMin : ℝ) * d := by
        calc _ ≤ Real.sqrt ((900000 * (V l : ℝ) * (sMin : ℝ) * d) ^ 2) := Real.sqrt_le_sqrt hprod
          _ = 900000 * (V l : ℝ) * (sMin : ℝ) * d := Real.sqrt_sq (by positivity)
      have hnn : 0 ≤ (V l : ℝ) * (sMin : ℝ) * d := by positivity
      linarith only [hsq, hnn]
    have hsplit : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤
        (∑ ωm : Ωm, Em.prob ωm * ∑ e : E l,
          vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
            4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
              (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)) +
        4 * ∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
          (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
            vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
              (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
          (∑ ω ∈ fiberSet id ω0, E0.prob ω *
            vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
              (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a)) := by
      have hpt : ∀ ω0 : Ω0, ∀ e : E l,
          E0.prob ω0 * vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤
          (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
            vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
              4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)) +
          4 * vnorm (fun a =>
            (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet id ω0, E0.prob ω *
              vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a)) := fun ω0 e => by
        rw [← abs_of_nonneg (E0.prob_nn ω0), ← vnorm_smul_vec]
        have hfilt0 : fiberSet id ω0 = {ω0} := fiberSet_id ω0
        let u1 : Vec3 := fun a => ∑ ωm ∈ fiberSet projm ω0,
          Em.prob ωm * (gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
            4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
              (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)
        let u2 : Vec3 := fun a => (-4 : ℝ) *
          ((∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
           (∑ ω ∈ fiberSet id ω0, E0.prob ω *
              vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a))
        have heq : (fun a => E0.prob ω0 * (gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) =
            fun a => u1 a + u2 a := by
          funext a
          dsimp only [u1, u2, gradF]
          rw [hfilt0, Finset.sum_singleton, mul_add, mul_sub, hmBar_mul ω0 (tip e) a, hmBar_mul ω0 e.1 a]
          have h1 : ∀ ωm : Ωm, Em.prob ωm * ((qExpR (Em.state ωm) (sigma l (tip e) a) -
              qExpR (Em.state ωm) (sigma l e.1 a)) +
              4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) =
              Em.prob ωm * qExpR (Em.state ωm) (sigma l (tip e) a) -
              Em.prob ωm * qExpR (Em.state ωm) (sigma l e.1 a) +
              4 * (Em.prob ωm * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) := fun ωm => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          dsimp only [n0]
          ring
        rw [heq]
        have htri := vnorm_add_le u1 u2
        have hu1 : vnorm u1 ≤ ∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
            vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
              4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) := by
          refine (vnorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun ωm _ => ?_)
          rw [vnorm_smul_vec, abs_of_nonneg (Em.prob_nn ωm)]
        have hu2 : vnorm u2 = 4 * vnorm (fun a =>
            (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet id ω0, E0.prob ω *
              vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a)) := by
          dsimp only [u2]
          rw [vnorm_smul_vec]; norm_num
        linarith
      have hsum_all := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
        Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt ω0 e
      simp_rw [← Finset.mul_sum] at hsum_all
      have hr : ∑ ω0 : Ω0, ∑ e : E l,
          ((∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
            vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
              4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)) +
           4 * vnorm (fun a =>
            (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet id ω0, E0.prob ω *
              vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a))) =
          (∑ ωm : Ωm, Em.prob ωm * ∑ e : E l,
            vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
              4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a)) +
          4 * ∑ ω0 : Ω0, ∑ e : E l, vnorm (fun a =>
            (∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) -
            (∑ ω ∈ fiberSet id ω0, E0.prob ω *
              vcross (nBlock0 ω (blockOf (by omega) (by omega) e.1))
                (fun c => qExpR (E0.state ω) (J_bond l e.1 (tip e) c)) a)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hfib : ∀ e : E l,
            ∑ ω0 : Ω0, ∑ ωm ∈ fiberSet projm ω0, Em.prob ωm *
              vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
                4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) =
            ∑ ωm : Ωm, Em.prob ωm *
              vnorm (fun a => gradF (fun x a => qExpR (Em.state ωm) (sigma l x a)) e a +
                4 * vcross (nLast ωm (blockOf (by omega) (by omega) e.1))
                  (fun c => qExpR (Em.state ωm) (J_bond l e.1 (tip e) c)) a) := fun e =>
          sum_fiberSet _ _
        simp_rw [hfib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ωm _ => (Finset.mul_sum _ _ _).symm
      rw [hr] at hsum_all
      exact hsum_all
    have hZm_simp : 7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D0_bd / β) +
        252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s0 : ℝ)) +
        210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s0 : ℝ) ^ 4) +
        200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s0 : ℝ) ^ 8) / Real.sqrt d +
        50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s0 : ℝ) ^ 9) / d ≤
        7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D0_bd / β) +
        252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
        210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 +
        200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d) := by
      have h1 : 0 ≤ 252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s0 : ℝ) := by positivity
      have h2 : 0 ≤ 210000000 * (V l : ℝ) / (s0 : ℝ) ^ 4 := by positivity
      have h3 : 0 ≤ 200000 * (V l : ℝ) / ((s0 : ℝ) ^ 8 * Real.sqrt d) := by positivity
      have h4 : 0 ≤ 50000 * (V l : ℝ) / ((s0 : ℝ) ^ 9 * d) := by positivity
      have heq1 : 252000000000000 * (V l : ℝ) * Real.sqrt (d / β) * (1 / Real.sqrt (sMin : ℝ) - 1 / Real.sqrt (s0 : ℝ)) =
          252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) -
          252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (s0 : ℝ) := by ring
      have heq2 : 210000000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 4 - 1 / (s0 : ℝ) ^ 4) =
          210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 - 210000000 * (V l : ℝ) / (s0 : ℝ) ^ 4 := by ring
      have heq3 : 200000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 8 - 1 / (s0 : ℝ) ^ 8) / Real.sqrt d =
          200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) -
          200000 * (V l : ℝ) / ((s0 : ℝ) ^ 8 * Real.sqrt d) := by ring
      have heq4 : 50000 * (V l : ℝ) * (1 / (sMin : ℝ) ^ 9 - 1 / (s0 : ℝ) ^ 9) / d =
          50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d) -
          50000 * (V l : ℝ) / ((s0 : ℝ) ^ 9 * d) := by ring
      rw [heq1, heq2, heq3, heq4]; linarith only [h1, h2, h3, h4]
    linarith only [hsplit, htc6_num, hZm, hZm_simp]
  · intro S A hA
    have hd_avg := applyList_avg_supp_drift M0 (levelList l s0) (Ensemble.singleton l hτ) hA
    have hsing_A : (Ensemble.singleton l hτ).avgExpR A = qExpR τ A := by
      simp [Ensemble.avgExpR, Ensemble.singleton]
    rw [hsing_A] at hd_avg
    have hsum_S : ((levelList l s0).map (fun wa => (∑ x ∈ S, |wa.1 x|) ^ 2)).sum ≤
        17 * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6 := by
      have hpt : ∀ wa : (X l → ℝ) × Fin 3,
          (∑ x ∈ S, |wa.1 x|) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, wa.1 x ^ 2 := fun wa => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => |wa.1 x|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
        exact hcs
      have hlist_le : ∀ (L : List ((X l → ℝ) × Fin 3)),
          (L.map (fun wa => (∑ x ∈ S, |wa.1 x|) ^ 2)).sum ≤
          (S.card : ℝ) * ∑ x ∈ S, (L.map (fun wa => wa.1 x ^ 2)).sum := fun L => by
        induction L with
        | nil => simp
        | cons wa L' ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
          linarith [hpt wa]
      refine (hlist_le (levelList l s0)).trans ?_
      have hxs : ∑ x ∈ S, ((levelList l s0).map (fun wa => wa.1 x ^ 2)).sum ≤
          (S.card : ℝ) * (17 / (s0 : ℝ) ^ 6) := by
        calc ∑ x ∈ S, ((levelList l s0).map (fun wa => wa.1 x ^ 2)).sum
            ≤ ∑ _x ∈ S, (17 / (s0 : ℝ) ^ 6) := Finset.sum_le_sum fun x _ => levelList_site_l2_le hs0 hs0_le x
          _ = (S.card : ℝ) * (17 / (s0 : ℝ) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hxs (Nat.cast_nonneg _)).trans_eq (by ring)
    refine hd_avg.trans ?_
    have hcoeff_nn : 0 ≤ 2 * (4 : ℝ) ^ S.card * (M0 : ℝ) ^ 2 * opNorm A :=
      mul_nonneg (by positivity) (opNorm_nonneg A)
    have h1 := mul_le_mul_of_nonneg_left hsum_S hcoeff_nn
    have h2 : 2 * (4 : ℝ) ^ S.card * (M0 : ℝ) ^ 2 * opNorm A * (17 * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6) ≤
        136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A / ((s0 : ℝ) ^ 8 * d) := by
      have hm := mul_le_mul_of_nonneg_right hM0_2
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 34 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6) (opNorm_nonneg A))
      have hl : (M0 : ℝ) ^ 2 * (34 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6 * opNorm A) =
          2 * (4 : ℝ) ^ S.card * (M0 : ℝ) ^ 2 * opNorm A * (17 * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6) := by ring
      have hr : 4 / ((s0 : ℝ) ^ 2 * d) * (34 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 / (s0 : ℝ) ^ 6 * opNorm A) =
          136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A / ((s0 : ℝ) ^ 8 * d) := by
        field_simp [hs0_pos.ne', hd.ne']; ring
      rw [hl, hr] at hm
      exact hm
    exact h1.trans h2

private lemma gibbsState_poly {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    let ρ : Matrix n n ℂ := ((gibbsZ hH β : ℂ)⁻¹) • gibbsMat hH β
    ∃ hρ : IsDensity ρ, relEntGibbs hρ.hermitian hH β = 0 := by
  intro ρ
  have hZpos : 0 < gibbsZ hH β := gibbsZ_pos hH β
  have htr : ((1 : Matrix n n ℂ) * gibbsMat hH β).trace.re = gibbsZ hH β := by
    rw [Matrix.one_mul, gibbsMat_trace, Complex.ofReal_re]
  have h1 := sector_gibbs_relEnt hH Matrix.isHermitian_one (Matrix.one_mul 1)
    (by rw [Matrix.one_mul, Matrix.mul_one]) β (htr.symm ▸ hZpos)
  have hmat : ((((1 : Matrix n n ℂ) * gibbsMat hH β).trace.re : ℂ)⁻¹ •
      ((1 : Matrix n n ℂ) * gibbsMat hH β)) = ρ := by
    dsimp only [ρ]; rw [Matrix.one_mul, gibbsMat_trace, Complex.ofReal_re]
  rcases h1 with ⟨hd, hτ, heq⟩
  have hrhs : Real.log (gibbsZ hH β / ((1 : Matrix n n ℂ) * gibbsMat hH β).trace.re) = 0 := by
    rw [htr, div_self hZpos.ne', Real.log_one]
  rw [hrhs] at heq
  have hd' : IsDensity ρ := hmat ▸ hd
  refine ⟨hd', ?_⟩
  have hcongr : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → relEntGibbs hA hH β = relEntGibbs hB hH β := by
    rintro A _ hA hB rfl; rfl
  exact (hcongr hd'.hermitian hτ hmat.symm).trans heq

noncomputable def gibbsState_H_R (l : ℕ) (β : ℝ) : Mat l :=
  ((gibbsZ (H_R_herm l) β : ℂ)⁻¹) • gibbsMat (H_R_herm l) β

lemma gibbsState_H_R_dens (l : ℕ) (β : ℝ) : IsDensity (gibbsState_H_R l β) :=
  (gibbsState_poly (H_R_herm l) β).1

lemma gibbsState_H_R_relEnt (l : ℕ) (β : ℝ) :
    relEntGibbs (gibbsState_H_R_dens l β).hermitian (H_R_herm l) β = 0 :=
  (gibbsState_poly (H_R_herm l) β).2

theorem exists_coarse_polarized_state {l sMin s0 : ℕ} {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (hsMin : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (h_s0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (h_sMin_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hE_gibbs : qExpR (gibbsState_H_R l β) (H_R l) ≤ (V l : ℝ) * d) :
    let M0 : ℕ := M_of d s0
    let D0_bd : ℝ := 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
    let D_err : ℝ := (D0_bd + 108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l)
    let R_err : ℝ := R l * (30000000 * (sMin : ℝ) * d +
        4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))) +
          252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
          210000000 / (sMin : ℝ) ^ 4 +
          200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
          50000 / ((sMin : ℝ) ^ 9 * d)))
    let B_tot : ℝ := D_err + 90000000000 * (s0 : ℝ) ^ 2 * d + R_err + 14 * Real.sqrt D_err
    ∃ σ : Mat l, ∃ hσ : IsDensity σ,
      relEntGibbs hσ.hermitian (H_R_herm l) β / (β * R l) ≤ B_tot ∧
      1 - vnormSq (fun a => (V l : ℝ)⁻¹ * ∑ x : X l, qExpR σ (sigma l x a)) ≤
        2 * B_tot + 12000 / ((sMin : ℝ) ^ 8 * d) := by
  intro M0 D0_bd D_err R_err B_tot
  have hV_pos : (0 : ℝ) < (V l : ℝ) := V_real_pos l
  have hR_pos : 0 < R l := R_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := by
    unfold V; rw [← R_cast_eq]; push_cast; rfl
  have hgibbs_D : relEntGibbs (gibbsState_H_R_dens l β).hermitian (H_R_herm l) β = 0 :=
    gibbsState_H_R_relEnt l β
  rcases multiscale_coarse_ensemble (gibbsState_H_R_dens l β) hβ hd hsMin hs0_ge hs0_le
    h_s0_d h_sMin_d hE_gibbs with
    ⟨Ω0, inst0, E0, n0, mBar, hn0, hmBar, hE0_D, hE0_Q, hE0_drift, hE0_grad, _⟩
  rw [hgibbs_D, zero_add] at hE0_D hE0_grad
  have hD_avg : E0.avgRelEnt β / (β * R l) ≤ D_err :=
    div_le_div_of_nonneg_right hE0_D (by positivity)
  have hQ_avg : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤
      90000000000 * (s0 : ℝ) ^ 2 * d := by
    have h1 := mul_le_mul_of_nonneg_left hE0_Q (inv_nonneg.mpr hV_pos.le)
    exact h1.trans_eq (by field_simp [hV_pos.ne'])
  have hG_err : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤ R_err := by
    have h1 := mul_le_mul_of_nonneg_left hE0_grad (div_nonneg hR_pos.le hV_pos.le)
    refine h1.trans_eq ?_
    have hsqrt_V : Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) = Real.sqrt (D0_bd / (β * (V l : ℝ))) := by
      have hD0_nn : 0 ≤ D0_bd := by
        have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
        positivity
      have hsq : (Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ)) ^ 2 =
          Real.sqrt (D0_bd / (β * (V l : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hV_pos.ne', hβ.ne']
      have hnn1 : 0 ≤ Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (D0_bd / (β * (V l : ℝ))) := by positivity
      nlinarith
    dsimp only [R_err]
    have hdiv : ∀ x y : ℝ, (R l / (V l : ℝ)) * ((V l : ℝ) * x) = R l * x := fun x _ => by
      field_simp [hV_pos.ne']
    rw [show (R l / (V l : ℝ)) *
        (30000000 * (V l : ℝ) * (sMin : ℝ) * d +
         4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * D0_bd / β) +
           252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
           210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 +
           200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
           50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d))) =
        R l * (30000000 * (sMin : ℝ) * d +
         4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ)) +
           252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
           210000000 / (sMin : ℝ) ^ 4 +
           200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
           50000 / ((sMin : ℝ) ^ 9 * d))) by field_simp [hV_pos.ne'], hsqrt_V]
  have hJ_avg : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) ≤ 14 * Real.sqrt D_err := by
    have hcardE : (Fintype.card (E l) : ℝ) = 3 * (V l : ℝ) := by
      unfold E; rw [Fintype.card_prod, card_X, Fintype.card_fin]; push_cast; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω0 × E l))
      (fun p => Real.sqrt (E0.prob p.1))
      (fun p => Real.sqrt (E0.prob p.1) * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)))
    have hl : ∀ p : Ω0 × E l,
        Real.sqrt (E0.prob p.1) * (Real.sqrt (E0.prob p.1) *
          vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) =
        E0.prob p.1 * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)) := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn p.1)]
    have hr1 : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) ^ 2 = 3 * (V l : ℝ) := by
      simp_rw [Real.sq_sqrt (E0.prob_nn _)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, E0.prob_sum, mul_one, hcardE]
    have hr2 : ∑ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
        vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 ≤
        4 * (E0.avgRelEnt β / β) := by
      have h1 : ∀ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
          vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 =
          E0.prob p.1 * ∑ c : Fin 3, qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c) ^ 2 := fun p => by
        rw [mul_pow, Real.sq_sqrt (E0.prob_nn p.1), vnorm_sq]
        unfold vnormSq vdot
        exact congrArg (E0.prob p.1 * ·) (Finset.sum_congr rfl fun c _ => (sq _).symm)
      simp_rw [h1]
      rw [Fintype.sum_prod_type]
      calc ∑ ω0 : Ω0, ∑ e : E l, E0.prob ω0 * ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2
          = ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2 :=
            Finset.sum_congr rfl fun ω0 _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ ω0 : Ω0, E0.prob ω0 * (4 * (relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / β)) :=
            Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left
              (current_l2_bound l (E0.state_dens ω0) hβ) (E0.prob_nn ω0)
        _ = 4 * (E0.avgRelEnt β / β) := by
            unfold Ensemble.avgRelEnt; rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω0 _ => by ring
    simp_rw [hl] at hcs
    rw [hr1] at hcs
    have hD_err_nn : 0 ≤ D_err := (div_nonneg (E0.avgRelEnt_nonneg β) (by positivity)).trans hD_avg
    have hsum_eq : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) =
        4 * ∑ p : Ω0 × E l, E0.prob p.1 * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω0 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hsum_eq]
    have hsq_le : ((R l / (V l : ℝ)) * (4 * ∑ p : Ω0 × E l, E0.prob p.1 *
        vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)))) ^ 2 ≤
        (14 * Real.sqrt D_err) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD_err_nn]
      have h1 : (∑ p : Ω0 × E l, E0.prob p.1 *
          vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 ≤
          12 * (V l : ℝ) * (E0.avgRelEnt β / β) := by
        have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 3 * (V l : ℝ))
        linarith only [hcs, hm, show 3 * (V l : ℝ) * (4 * (E0.avgRelEnt β / β)) = 12 * (V l : ℝ) * (E0.avgRelEnt β / β) by ring]
      have h2 : (R l / (V l : ℝ)) ^ 2 * (16 * (12 * (V l : ℝ) * (E0.avgRelEnt β / β))) =
          192 * (E0.avgRelEnt β / (β * R l)) := by
        rw [hVR]; field_simp [hR_pos.ne', hβ.ne']; ring
      have h3 : (R l / (V l : ℝ)) ^ 2 * (4 ^ 2 * (∑ p : Ω0 × E l, E0.prob p.1 *
          vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2) ≤
          192 * (E0.avgRelEnt β / (β * R l)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (sq_nonneg _)
      linarith only [h3, hD_avg, hD_err_nn, show (14 : ℝ) ^ 2 = 196 by norm_num]
    have hnn1 : 0 ≤ (R l / (V l : ℝ)) * (4 * ∑ p : Ω0 × E l, E0.prob p.1 *
        vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) :=
      mul_nonneg (div_nonneg hR_pos.le hV_pos.le)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (E0.prob_nn p.1) (vnorm_nonneg _)))
    have hnn2 : 0 ≤ 14 * Real.sqrt D_err := by positivity
    nlinarith only [hsq_le, hnn1, hnn2]
  have hGrad_avg : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      vnorm (gradF (mBar ω0) e) ≤ R_err + 14 * Real.sqrt D_err := by
    have hpt : ∀ ω0 : Ω0, ∀ e : E l,
        vnorm (gradF (mBar ω0) e) ≤
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
        4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := fun ω0 e => by
      have h1 := vnorm_sub_le_add
        (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
        (fun a => 4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
      have heq : (fun a => (gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) -
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) =
          gradF (mBar ω0) e := funext fun a => by ring
      rw [heq, vnorm_smul_vec, show |(4 : ℝ)| = 4 by norm_num] at h1
      have hvn : vnorm (n0 ω0 e.1) = 1 := by unfold vnorm; rw [hn0 ω0 e.1, Real.sqrt_one]
      have hcr := (vnorm_vcross_le (n0 ω0 e.1)
        (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))).trans_eq (by rw [hvn, one_mul])
      linarith only [h1, hcr]
    have hsum := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt ω0 e) (E0.prob_nn ω0)
    have hsum_eq : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        (vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) =
        (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) +
        (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω0 _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
    rw [hsum_eq] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hR_pos.le hV_pos.le)
    rw [mul_add] at hm
    linarith only [hm, hG_err, hJ_avg]
  let f : Ω0 → ℝ := fun ω0 =>
    relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / (β * R l) +
    (V l : ℝ)⁻¹ * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) +
    (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e)
  have hf_avg : ∑ ω0 : Ω0, E0.prob ω0 * f ω0 ≤ B_tot := by
    have hrew : ∑ ω0 : Ω0, E0.prob ω0 * f ω0 =
        E0.avgRelEnt β / (β * R l) +
        (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) +
        (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e) := by
      dsimp only [f]
      have h1 : ∀ ω0 : Ω0, E0.prob ω0 *
          (relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / (β * R l) +
           (V l : ℝ)⁻¹ * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) +
           (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e)) =
          E0.prob ω0 * relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / (β * R l) +
          (V l : ℝ)⁻¹ * (E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x)) +
          (R l / (V l : ℝ)) * (E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := fun ω0 => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    rw [hrew]
    dsimp only [B_tot]
    linarith only [hD_avg, hQ_avg, hGrad_avg]
  have hex : ∃ ω0 : Ω0, 0 < E0.prob ω0 ∧ f ω0 ≤ B_tot := by
    by_contra hall
    push_neg at hall
    have hgt : B_tot < ∑ ω0 : Ω0, E0.prob ω0 * f ω0 := by
      have hpos_ex : ∃ ω1 : Ω0, 0 < E0.prob ω1 := by
        by_contra hnone
        push_neg at hnone
        have h0 : ∑ ω0 : Ω0, E0.prob ω0 = 0 :=
          Finset.sum_eq_zero fun ω0 _ => le_antisymm (hnone ω0) (E0.prob_nn ω0)
        linarith only [h0, E0.prob_sum]
      rcases hpos_ex with ⟨ω1, hω1⟩
      have hge : ∀ ω0 : Ω0, E0.prob ω0 * B_tot ≤ E0.prob ω0 * f ω0 := fun ω0 => by
        by_cases hp : 0 < E0.prob ω0
        · exact mul_le_mul_of_nonneg_left (hall ω0 hp).le hp.le
        · have h0 : E0.prob ω0 = 0 := le_antisymm (not_lt.mp hp) (E0.prob_nn ω0)
          rw [h0, zero_mul, zero_mul]
      have hstrict : E0.prob ω1 * B_tot < E0.prob ω1 * f ω1 :=
        mul_lt_mul_of_pos_left (hall ω1 hω1) hω1
      have hsum_lt := Finset.sum_lt_sum (fun ω0 _ => hge ω0) ⟨ω1, Finset.mem_univ ω1, hstrict⟩
      rw [← Finset.sum_mul, E0.prob_sum, one_mul] at hsum_lt
      exact hsum_lt
    linarith only [hgt, hf_avg]
  rcases hex with ⟨ω0, hω0_pos, hf_le⟩
  refine ⟨E0.state ω0, E0.state_dens ω0, ?_, ?_⟩
  · have hq_nn : 0 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) :=
      mul_nonneg (inv_nonneg.mpr hV_pos.le) (Finset.sum_nonneg fun x _ =>
        q_site_nonneg l (E0.state_dens ω0) x (by
          have h := hn0 ω0 x; unfold vnormSq vdot at h
          exact (Finset.sum_congr rfl fun a _ => sq _).trans h))
    have hg_nn : 0 ≤ (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e) :=
      mul_nonneg (div_nonneg hR_pos.le hV_pos.le) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)
    dsimp only [f] at hf_le
    linarith only [hf_le, hq_nn, hg_nn]
  · set δ : ℝ := 1088 / ((sMin : ℝ) ^ 8 * d)
    have hδ_nn : 0 ≤ δ := by positivity
    have hgp := global_polarization_bound (u := mBar ω0) (hmBar ω0)
    dsimp only at hgp
    set ubar : Vec3 := fun a => (V l : ℝ)⁻¹ * ∑ x : X l, mBar ω0 x a
    set mbar : Vec3 := fun a => (V l : ℝ)⁻¹ * ∑ x : X l, qExpR (E0.state ω0) (sigma l x a)
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 3]
    have h1_mBar : ∀ x : X l, 1 - vnorm (mBar ω0 x) ≤ q_site l (E0.state ω0) x (n0 ω0 x) + 2 * δ := fun x => by
      have hvn : vnorm (n0 ω0 x) = 1 := by unfold vnorm; rw [hn0 ω0 x, Real.sqrt_one]
      have hdot : vdot (n0 ω0 x) (mBar ω0 x) ≤ vnorm (mBar ω0 x) :=
        (vdot_le_vnorm_mul (n0 ω0 x) (mBar ω0 x)).trans_eq (by rw [hvn, one_mul])
      have hdiff_v : vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) ≤ 2 * δ :=
        (vnorm_le_of_coord_le _ hδ_nn (fun a => hE0_drift ω0 x a hω0_pos)).trans
          ((mul_le_mul_of_nonneg_left hsqrt3 hδ_nn).trans_eq (mul_comm δ 2))
      have hdot_diff : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
          vdot (n0 ω0 x) (mBar ω0 x) ≤ 2 * δ := by
        have heq : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
            vdot (n0 ω0 x) (mBar ω0 x) =
            vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) := by
          unfold vdot; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [heq]
        have hcs : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) ≤
            vnorm (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) :=
          (vdot_le_vnorm_mul (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a)).trans_eq
            (by rw [hvn, one_mul])
        have hsym : vnorm (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) =
            vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) := by
          rw [← vnorm_neg (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a))]
          congr 1; funext a; ring
        linarith only [hcs, hsym, hdiff_v]
      have hqs := q_site_eq_one_sub_vdot l (E0.state_dens ω0) x (n0 ω0 x)
      linarith only [hdot, hdot_diff, hqs]
    have hsum_1_mBar : (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnorm (mBar ω0 x)) ≤
        (V l : ℝ)⁻¹ * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) + 2 * δ := by
      calc (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnorm (mBar ω0 x))
          ≤ (V l : ℝ)⁻¹ * ∑ x : X l, (q_site l (E0.state ω0) x (n0 ω0 x) + 2 * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h1_mBar x) (inv_nonneg.mpr hV_pos.le)
        _ = (V l : ℝ)⁻¹ * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) + 2 * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul,
              mul_add, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
    have hubar_norm : vnorm ubar ≤ 1 := by
      dsimp only [ubar]
      rw [vnorm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
      have hs : vnorm (fun a => ∑ x : X l, mBar ω0 x a) ≤ (V l : ℝ) := by
        refine (vnorm_finset_sum_le Finset.univ (mBar ω0)).trans ?_
        calc ∑ x : X l, vnorm (mBar ω0 x) ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => hmBar ω0 x
          _ = (V l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
      calc (V l : ℝ)⁻¹ * vnorm (fun a => ∑ x : X l, mBar ω0 x a)
          ≤ (V l : ℝ)⁻¹ * (V l : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hV_pos.le)
        _ = 1 := inv_mul_cancel₀ hV_pos.ne'
    have hmbar_norm : vnorm mbar ≤ 1 := by
      dsimp only [mbar]
      rw [vnorm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
      have hs : vnorm (fun a => ∑ x : X l, qExpR (E0.state ω0) (sigma l x a)) ≤ (V l : ℝ) := by
        refine (vnorm_finset_sum_le Finset.univ (fun x a => qExpR (E0.state ω0) (sigma l x a))).trans ?_
        calc ∑ x : X l, vnorm (fun a => qExpR (E0.state ω0) (sigma l x a))
            ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              have hsq : vnorm (fun a => qExpR (E0.state ω0) (sigma l x a)) ^ 2 ≤ 1 := by
                rw [vnorm_sq]; exact qExpR_sigma_normSq_le_one l (E0.state_dens ω0) x
              nlinarith only [hsq, vnorm_nonneg (fun a => qExpR (E0.state ω0) (sigma l x a))]
          _ = (V l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
      calc (V l : ℝ)⁻¹ * vnorm (fun a => ∑ x : X l, qExpR (E0.state ω0) (sigma l x a))
          ≤ (V l : ℝ)⁻¹ * (V l : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hV_pos.le)
        _ = 1 := inv_mul_cancel₀ hV_pos.ne'
    have hdiff_bar : vnorm (fun a => ubar a - mbar a) ≤ 2 * δ := by
      refine (vnorm_le_of_coord_le _ hδ_nn fun a => ?_).trans ((mul_le_mul_of_nonneg_left hsqrt3 hδ_nn).trans_eq (mul_comm δ 2))
      dsimp only [ubar, mbar]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
      have hs : |∑ x : X l, (mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a))| ≤ (V l : ℝ) * δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ x : X l, |mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)|
            ≤ ∑ _x : X l, δ := Finset.sum_le_sum fun x _ => hE0_drift ω0 x a hω0_pos
          _ = (V l : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
      calc (V l : ℝ)⁻¹ * |∑ x : X l, (mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a))|
          ≤ (V l : ℝ)⁻¹ * ((V l : ℝ) * δ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hV_pos.le)
        _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
    have hsq_diff : vnormSq ubar - vnormSq mbar ≤ 4 * δ := by
      rw [← vnorm_sq ubar, ← vnorm_sq mbar]
      have htri : vnorm ubar - vnorm mbar ≤ vnorm (fun a => ubar a - mbar a) := by
        have h := vnorm_add_le (fun a => ubar a - mbar a) mbar
        have heq : (fun a => (ubar a - mbar a) + mbar a) = ubar := funext fun a => by ring
        rw [heq] at h; linarith only [h]
      have hsum_le : vnorm ubar + vnorm mbar ≤ 2 := by linarith only [hubar_norm, hmbar_norm]
      have hsum_nn : 0 ≤ vnorm ubar + vnorm mbar := by linarith only [vnorm_nonneg ubar, vnorm_nonneg mbar]
      have hfac : vnorm ubar ^ 2 - vnorm mbar ^ 2 = (vnorm ubar + vnorm mbar) * (vnorm ubar - vnorm mbar) := by ring
      rw [hfac]
      calc (vnorm ubar + vnorm mbar) * (vnorm ubar - vnorm mbar)
          ≤ (vnorm ubar + vnorm mbar) * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith only [htri, hdiff_bar]) hsum_nn
        _ ≤ 2 * (2 * δ) := mul_le_mul_of_nonneg_right hsum_le (by linarith only [hδ_nn])
        _ = 4 * δ := by ring
    have hD_nn : 0 ≤ relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / (β * R l) :=
      div_nonneg (relEntGibbs_nonneg (E0.state_dens ω0) (H_R_herm l) β) (by positivity)
    have hG_nn : 0 ≤ (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e) :=
      mul_nonneg (div_nonneg hR_pos.le hV_pos.le) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)
    dsimp only [f] at hf_le
    have h8δ : 8 * δ ≤ 12000 / ((sMin : ℝ) ^ 8 * d) := by
      dsimp only [δ]
      rw [show 8 * (1088 / ((sMin : ℝ) ^ 8 * d)) = 8704 / ((sMin : ℝ) ^ 8 * d) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hgp, hsum_1_mBar, hsq_diff, hf_le, hD_nn, hG_nn, h8δ]

end MultiscaleTower

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
