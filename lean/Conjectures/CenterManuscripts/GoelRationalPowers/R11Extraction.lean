import Conjectures.CenterManuscripts.GoelRationalPowers.R09Leading
import Conjectures.CenterManuscripts.GoelRationalPowers.R10Bases

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

variable {B n d : ℕ} {x : ℚ} {f : ℕ → ℚ}

def rootModel (B d : ℕ) := collectCost (termCost B d)
def rootNormal (B d : ℕ) := linkSize B (rootModel B d) d
def rootSize (B d : ℕ) := extracted (rootModel B d) (rootNormal B d)
def rootStart (B d : ℕ) :=
  1 + errStart (scale B d) + linkAt B (rootModel B d) d +
    extractAt (rootModel B d) (rootNormal B d)
def rootCut (B d : ℕ) :=
  rootStart (collectCost B) d + uniqueAt (B + powerCost (rootSize (collectCost B) d) d)

theorem large_value (hf : RootSeries B d f) (hne : f ≠ 0) (hd : 0 < d)
    (hn : rootStart (collectCost B) d ≤ n) (hx : f n = x^d) :
    ∃ w, Series (rootSize (collectCost B) d) w ∧ x = w n := by
  let C := collectCost B
  change rootStart C d ≤ n at hn
  have h1 : 1 ≤ n := by unfold rootStart at hn; omega
  have h2 : errStart (scale C d) ≤ n := by unfold rootStart at hn; omega
  have h3 : linkAt C (rootModel C d) d ≤ n := by unfold rootStart at hn; omega
  have h4 : extractAt (rootModel C d) (rootNormal C d) ≤ n := by unfold rootStart at hn; omega
  have hs : Series C f := hf.series.mono (Nat.le_add_right ..)
  obtain ⟨ι,_,a,b,r,inj,roots⟩ := hf.collect
  obtain ⟨k,hk,lead⟩ := exists_lead (r.ne_zero hne) inj
  obtain ⟨c,hc,pc,ec⟩ := roots k
  have ha : Box C (a k) := r.2.1 k
  have hb : Box C (b k) := r.2.2.1 k
  have pb : 0 < b k := r.2.2.2.1 k
  have habs : absLogHeight₁ |a k| ≤ C := by
    rcases le_total 0 (a k) with h|h
    · rw [abs_of_nonneg h]; exact ha.height
    · rw [abs_of_nonpos h,absLogHeight₁_neg]; exact ha.height
  obtain ⟨K,_,u,pu,eu,hu,hdeg,disc⟩ := field_root hd (abs_pos.mpr hk) habs
  obtain ⟨v,hv,err⟩ := approximation hs ha hb pb hc pc ec hd h2 hx (r.relative hk lead n) pu eu
  obtain ⟨κ,_,a',b',⟨size,ca,cb,bp,val⟩,inj'⟩ := hv.collect
  rw [val n] at err
  obtain ⟨z,hz,rel,small⟩ := link size ca cb bp hs hd hx h1 hu hdeg disc h3 err
  obtain ⟨w,hw,eq⟩ := extract_series size cb bp inj' hz rel small h4
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at eq
    exact ⟨w,hw,eq⟩
  · rw [abs_of_nonpos h] at eq
    exact ⟨_,hw.neg,by simp [← eq]⟩

theorem global_root (hf : RootSeries B d f) (hd : 0 < d)
    (hn : rootCut B d ≤ n) (hx : f n = x^d) :
    ∃ v, Series (rootSize (collectCost B) d) v ∧ ∀ m, f m = (v m)^d := by
  by_cases hz : f = 0
  · have h1 : 1 ≤ rootSize (collectCost B) d := by
      unfold rootSize extracted
      exact Nat.le_add_left_of_le (one_le_pow₀ (by decide))
    refine ⟨_,series_const (box_zero h1),?_⟩
    simp [hz,zero_pow hd.ne']
  have h1 := (Nat.le_add_right ..).trans hn
  have h2 := (Nat.le_add_left ..).trans hn
  obtain ⟨w,hw,eq⟩ := large_value hf hz hd h1 hx
  exact ⟨_,hw,fun m ↦ congrFun (hf.series.eq_of_value (series_pow hw d) h2 (by rw [← eq,hx])) m⟩

end SparseRat.Power
