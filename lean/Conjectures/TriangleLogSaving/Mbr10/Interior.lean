import Conjectures.TriangleLogSaving.Mbr10.Separated

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset MBar MBarLog
open AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Classical
noncomputable section
namespace MBR

def slice {ι : Type*} (z : ι → ℝ) (S : Finset ι) (x : ℝ) :=
  S.filter fun i => z i ∈ Set.Icc x (x+1)

def Local {ι : Type*} (z : ι → ℝ) (S : Finset ι) (B : ℝ) :=
  ∀ x : ℝ, ((slice z S x).card:ℝ) ≤ B

theorem Local.mono {ι : Type*} {z : ι → ℝ} {S U : Finset ι} {B : ℝ}
    (h : Local z S B) (hs : U ⊆ S) : Local z U B := by
  intro x
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (h x)

theorem loc_data (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, Local (height Z) (wide Z T) (B*log T) ∧
      ((wide Z T).card:ℝ) ≤ B*(T*log T) := by
  obtain ⟨c,hc,hcount⟩ := unitBlock_card_le Z rh
  obtain ⟨e,he,htot⟩ := card_bound Z rh
  refine ⟨24*c+2*e,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hT hL
  have ht : 0 < T := by linarith
  have hl : 0 < log T := by linarith
  constructor
  · intro x
    rcases (slice (height Z) (wide Z T) x).eq_empty_or_nonempty with h|⟨n,hn⟩
    · rw [h,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hn
    have hz := (mem_wide ht).mp h1
    let m := ⌊x⌋
    have hm : (m:ℝ) ≤ x := Int.floor_le _
    have hn' : x < (m:ℝ)+1 := Int.lt_floor_add_one _
    have hb (p : ℤ) (hp : m ≤ p) (hp' : p ≤ m+1) :
        ((unitBlock Z p).card:ℝ) ≤ 12*c*log T := by
      have hpa : (m:ℝ) ≤ p := by exact_mod_cast hp
      have hpb : (p:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hp'
      have hpc : |(p:ℝ)| + 2 ≤ 3*T+3 := by
        rw [←le_sub_iff_add_le,abs_le]
        constructor <;> linarith [hz.1,hz.2]
      apply (hcount p).trans
      apply (mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity) hpc).trans (L_bound hT)) hc.le).trans
      rw [L]
      nlinarith
    have hs : slice (height Z) (wide Z T) x ⊆ unitBlock Z m ∪ unitBlock Z (m+1) := by
      intro i hi
      obtain ⟨_,ha,ha'⟩ := mem_filter.mp hi
      rw [mem_union,mem_unitBlock_iff,mem_unitBlock_iff,Int.cast_add,Int.cast_one]
      change ((m:ℝ) ≤ height Z i ∧ height Z i < _) ∨
        ((m:ℝ)+1 ≤ height Z i ∧ height Z i < _)
      rcases lt_or_ge (height Z i) ((m:ℝ)+1) with hi'|hi'
      · exact Or.inl ⟨hm.trans ha,hi'⟩
      · exact Or.inr ⟨hi',by linarith⟩
    have hcard := (card_le_card hs).trans (card_union_le _ _)
    have hreal := (Nat.cast_le (α:=ℝ)).mpr hcard
    rw [Nat.cast_add] at hreal
    nlinarith [hb m le_rfl (by omega),hb (m+1) (by omega) le_rfl]
  · apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    apply (htot T hT).trans
    rw [L]
    nlinarith [mul_nonneg (show 0 ≤ e*T by positivity) (sub_nonneg.mpr hL),
      show 0 < c*(T*log T) by positivity]

theorem fringe {Z : ZetaZeroEnumeration} {T B : ℝ} (hT : 0 < T)
    (h : Local (height Z) (wide Z T) B) :
    (((wide Z T \ coreSet Z T).card):ℝ) ≤ 2*B := by
  have hs : wide Z T \ coreSet Z T ⊆
      slice (height Z) (wide Z T) T ∪ slice (height Z) (wide Z T) (2*T-1) := by
    intro i hi
    obtain ⟨hw,hc⟩ := mem_sdiff.mp hi
    have ha := (mem_wide hT).mp hw
    rw [mem_core hT,Set.mem_Icc,not_and_or] at hc
    rw [mem_union,slice,slice,mem_filter,mem_filter]
    rcases hc with hl|hr
    · exact Or.inl ⟨hw,ha.1,le_of_not_ge hl⟩
    · exact Or.inr ⟨hw,le_of_not_ge hr,by linarith [ha.2]⟩
  have hreal := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hreal
  linarith [h T,h (2*T-1)]

theorem sep_core (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {d : ℝ} (hd : Close.eligible d) :
    ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℕ, S ⊆ coreSet Z T ∧
      61/100 * mass T ≤ (S.card:ℝ) ∧ Spaced (height Z) S (d/log T) := by
  obtain ⟨B,hB,h⟩ := loc_data Z rh
  filter_upwards [Close.many_isolated rh hd,h,eventually_gt_atTop (1:ℝ),
    mass_dominates (2*B) (by norm_num : (0:ℝ) < 1/100)] with T hi hloc hT hb
  have ht : 0 < T := by linarith
  obtain ⟨S,hs,hc,hsep⟩ := Close.embed_separated Z rh (d:=d) ht
  refine ⟨S ∩ coreSet Z T,inter_subset_right,?_,hsep.mono inter_subset_left⟩
  have he := fringe ht hloc.1
  have hss : S \ coreSet Z T ⊆ wide Z T \ coreSet Z T :=
    fun i hh => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩
  have hu := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hss)
  have had := congrArg (fun k : ℕ => (k:ℝ)) (card_sdiff_add_card_inter S (coreSet Z T))
  rw [Nat.cast_add,hc] at had
  nlinarith [mul_le_mul_of_nonneg_left (log_le_self ht.le) hB.le]

end MBR
end
