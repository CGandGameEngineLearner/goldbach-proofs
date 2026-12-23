import Conjectures.TriangleLogSaving.Mbr10.Moments

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset AnalyticNumberTheory.RiemannZeta
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

theorem reserve_ineq {c B T : ℝ} (hT : 1 < T) (hB : 0 < B) (hl : 2*B ≤ c^2 * log T) :
    B*(T*log T)*(1+T) ≤ (c*(T*log T))^2 := by
  have ht : 0 < T := by linarith
  have hL := log_pos hT
  calc
    _ ≤ B*(T*log T)*(2*T) := by gcongr; linarith
    _ = 2*B * (T*T*log T) := by ring
    _ ≤ c^2 * log T * (T*T*log T) := by gcongr
    _ = _ := by ring

theorem pick_reserve {ι : Type} (K : ℕ) (z : ι → ℝ) (U : Finset ι) {p B : ℝ}
    (hK : 2 ≤ K) (hB : 0 < B) (hp : 0 < p) (hp' : p*(B+1) ≤ 1/1000)
    (hl : 2*B ≤ (p/200000)^2 * log (ht K)) (hu : (U.card:ℝ) ≤ B*(ht K*log (ht K)))
    (hf : Frame U (fun i => jac K (z i)) (1/100000*(ht K*log (ht K)))) :
    ∃ R : Finset ι, R ⊆ U ∧ (R.card:ℝ) ≤ 1/100*mass (ht K) ∧
      Frame R (fun i => jac K (z i)) (p/200000*(ht K*log (ht K))) := by
  have hT := ht_gt hK
  have htp := ht_pos (by omega : 0 < K)
  have hL := log_pos hT
  let A := ht K * log (ht K)
  have ha : 0 < A := by unfold A; positivity
  have hp1 : p ≤ 1 := by nlinarith
  have hm : (U.card:ℝ)*(1+(K:ℝ)^2) ≤ (p/200000*A)^2 :=
    (mul_le_mul_of_nonneg_right hu (by positivity)).trans (reserve_ineq hT hB hl)
  obtain ⟨R,hR,hcard,hframe⟩ := pick_matrix U (fun i => jac K (z i)) hp.le hp1
    (show 0 ≤ p/200000*A by positivity) (fun i _ => jac_norm _ _) hm
  refine ⟨R,hR,?_,?_⟩
  · apply hcard.trans
    have hann : A ≤ 8*mass (ht K) := by
      rw [show A = 2*π*mass (ht K) from (mass_id _).symm]
      exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (mass_pos hT).le
    change (U.card:ℝ) ≤ B*A at hu
    linarith [mul_le_mul_of_nonneg_left hu hp.le, mul_le_mul_of_nonneg_right hp' ha.le,
      mul_pos hp ha,mass_pos hT]
  · intro w
    have hh := mul_le_mul_of_nonneg_left (hf w) hp.le
    have h := hframe w
    unfold A at *
    linarith

theorem reserved (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop, screened K sieveLevel →
      ∃ R : Finset ℕ, R ⊆ coreSet Z (ht K) ∧ (R.card:ℝ) ≤ 1/100*mass (ht K) ∧
        Frame R (fun i => jac K (height Z i)) (c*(ht K*log (ht K))) := by
  obtain ⟨B,hB,h⟩ := loc_data Z rh
  let p := 1/(1000*(B+1))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p*(B+1) ≤ 1/1000 := by
    exact le_of_eq (by unfold p; field_simp)
  have hcp : 0 < (p/200000)^2 := by positivity
  refine ⟨p/200000,by positivity,?_⟩
  filter_upwards [gram_frame Z rh,ht_tend.eventually h,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp ht_tend).eventually
      (eventually_ge_atTop (2*B/(p/200000)^2))] with K hfr hloc hK hl
  intro hs
  have hT := ht_pos (by omega : 0 < K)
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_le_card ((core_pop hT Z).trans (pop_wide hT Z)))
  exact pick_reserve K (height Z) _ hK hB hp hp' (by
    rw [mul_comm _ (log (ht K))]
    exact (div_le_iff₀ hcp).mp hl) (hc.trans hloc.2) (hfr hs)

structure Sites {ι : Type} [DecidableEq ι] (K : ℕ) (d B c : ℝ) (z : ι → ℝ)
    (U S R : Finset ι) : Prop where
  domain : ∀ i ∈ U, z i ∈ Set.Ico (ht K) (2*ht K)
  count : (U.card:ℝ) ≤ B*(ht K*log (ht K))
  localCount : Local z U (B*log (ht K))
  moving : S ⊆ U
  fixed : R ⊆ U
  disj : Disjoint S R
  buffer : ∀ i ∈ S ∪ R, z i ∈ Set.Icc (ht K+1) (2*ht K-1)
  number : 60/100*mass (ht K) ≤ (S.card:ℝ)
  spaced : Spaced z S (d/log (ht K))
  basis : Frame R (fun i => jac K (z i)) (c*(ht K*log (ht K)))

theorem enough_sites (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ d B c : ℝ, 0 < d ∧ d ≤ 1/1000 ∧ 0 < B ∧ 0 < c ∧
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel →
      ∃ S R : Finset ℕ, Sites K d B c (height Z) (pop Z (ht K)) S R := by
  obtain ⟨B,hB,hl⟩ := loc_data Z rh
  obtain ⟨c,hc,hr⟩ := reserved Z rh
  obtain ⟨d,hd⟩ := Close.exists_scale
  refine ⟨d,B,c,hd.1,hd.2.1,hB,hc,?_⟩
  filter_upwards [ht_tend.eventually (sep_core Z rh hd),hr,ht_tend.eventually hl,
      eventually_ge_atTop 2] with K hsep hres hloc hK
  intro hq
  obtain ⟨R,hR,hrc,hrf⟩ := hres hq
  obtain ⟨S,hS,hsc,hsp⟩ := hsep
  have hT := ht_pos (by omega : 0 < K)
  have hs := pop_wide hT Z
  have he : S \ R ⊆ coreSet Z (ht K) := sdiff_subset.trans hS
  refine ⟨S \ R,R,fun i hi => (mem_pop hT).mp hi,
    (Nat.cast_le.mpr (card_le_card hs)).trans hloc.2,hloc.1.mono hs,
    he.trans (core_pop hT Z),hR.trans (core_pop hT Z),sdiff_disjoint,
    fun i hi => (mem_core hT).mp (union_subset he hR hi),?_,hsp.mono sdiff_subset,hrf⟩
  have ha := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_inter S R)
  rw [Nat.cast_add] at ha
  linarith [(Nat.cast_le (α:=ℝ)).mpr (card_le_card (show S ∩ R ⊆ R from inter_subset_right))]

end MBR
end
