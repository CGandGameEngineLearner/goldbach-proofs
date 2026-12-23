import Conjectures.TriangleLogSaving.Mbr10.Clusters

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR
namespace Clusters

variable {ι : Type} {T B δ : ℝ} {E : Finset ι} {z : ι → ℝ}

theorem covered (hT : 1 < T) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : ∀ i ∈ E, z i ∈ Set.Icc T (2*T)) (hl : Local z E (B*log T)) :
    (E.card:ℝ) ≤ ((big E z T δ).card:ℝ)*(B*log T) + (1/10000)*(T*log T) := by
  have ht : 0 < T := by linarith
  have hL := log_pos hT
  have hu (i : ι) (hi : i ∈ E) : 0 ≤ z i := ht.le.trans (hz i hi).1
  let f (j : ℕ) := ((part E z δ j).card:ℝ)
  let p (j : ℕ) := rate δ * log T ≤ f j
  have hh : (E.card:ℝ) = ∑ j ∈ bins T δ, f j := by
    have hm : Set.MapsTo (fun i => bucket δ (z i)) E (bins T δ) := by
      intro i hi
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hz i hi).2 hd.le))
    unfold f part
    exact_mod_cast card_eq_sum_card_fiberwise hm
  rw [hh,←sum_filter_add_sum_filter_not _ p]
  apply add_le_add
  · change (∑ j ∈ big E z T δ, f j) ≤ _
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun j _ => part_size hd hd' hu hl j)
  · have hr := rate_pos hd
    have hnum := (Nat.cast_le (α:=ℝ)).mpr
      (card_filter_le (bins T δ) (fun j => ¬p j))
    calc
      _ ≤ ∑ _j ∈ (bins T δ).filter (fun j => ¬p j), rate δ * log T :=
        sum_le_sum fun _ hj => le_of_not_ge (mem_filter.mp hj).2
      _ ≤ ((2/δ+1)*T)*(rate δ * log T) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hnum.trans (bins_size hT hd)) (by positivity)
      _ = _ := by unfold rate; field_simp

theorem many (hT : 1 < T) (hd : 0 < δ) (hd' : δ ≤ 1) (hB : 0 < B)
    (hz : ∀ i ∈ E, z i ∈ Set.Icc T (2*T)) (hl : Local z E (B*log T))
    (he : 1/2000*(T*log T) ≤ E.card) : num B*T ≤ (big E z T δ).card := by
  have hcov := covered hT hd hd' hz hl
  have hL := log_pos hT
  have ht : 0 < T := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < B*log T by positivity)
  rw [show num B*T*(B*log T) = (1/10000)*(T*log T) by unfold num;field_simp]
  linarith [mul_pos ht hL]

structure Groups (T B δ : ℝ) (z : ι → ℝ) (D : Finset ι) (n : ℕ) where
  rows : Fin n → Finset ι
  center : Fin n → ι
  count : num B*T ≤ n
  sub : ∀ j, rows j ⊆ D
  mem : ∀ j, center j ∈ rows j
  unique : ∀ j k i, i ∈ rows j → i ∈ rows k → j = k
  close : ∀ j i, i ∈ rows j → |z i-z (center j)| ≤ δ
  large : ∀ j, rate δ*log T ≤ (rows j).card
  cap : ∀ j, ((rows j).card:ℝ) ≤ B*log T
  coherent : ∀ j, ((rows j).card:ℝ) ≤ 2*‖∑ i ∈ rows j, Kernel.osc T (z i)‖

theorem group_exists {D : Finset ι} (hT : 1 < T) (hd : 0 < δ) (hd' : δ ≤ 1) (hB : 0 < B)
    (hz : ∀ i ∈ D, z i ∈ Set.Icc T (2*T)) (hl : Local z D (B*log T))
    (hc : 3/100*mass T ≤ D.card) : ∃ n, Nonempty (Groups T B δ z D n) := by
  obtain ⟨E,he,he',hphase⟩ := Kernel.colorful D z hT hc
  let J := big E z T δ
  let e : Fin J.card ≃ ↥J := J.equivFin.symm
  let rows (j : Fin J.card) := part E z δ (e j).val
  have hsy (i : ι) (hi : i ∈ E) := hz i (he hi)
  have hnn (i : ι) (hi : i ∈ E) : 0 ≤ z i := by linarith [(hsy i hi).1]
  have hr (j : Fin J.card) : rate δ*log T ≤ (rows j).card := (mem_filter.mp (e j).property).2
  have hne (j : Fin J.card) : (rows j).Nonempty := by
    apply card_pos.mp
    have hp := (mul_pos (rate_pos hd) (log_pos hT)).trans_le (hr j)
    exact_mod_cast hp
  choose center hm using hne
  have hsub (j : Fin J.card) : rows j ⊆ E := filter_subset _ _
  refine ⟨J.card,⟨⟨rows,center,many hT hd hd' hB hsy (hl.mono he) he',
    fun j => (hsub j).trans he,hm,?_,?_,hr,?_,fun j => hphase _ (hsub j)⟩⟩⟩
  · intro j k i hij hik
    exact e.injective (Subtype.ext (((mem_filter.mp hij).2).symm.trans (mem_filter.mp hik).2))
  · intro j i hi
    exact part_dist hd hnn hi (hm j)
  · intro j
    exact part_size hd hd' hnn (hl.mono he) _

end Clusters
end MBR
end
