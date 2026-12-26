import Conjectures.TriangleLogSaving.Of04.Core

namespace OF04
open Finset OA07Frame OF02Frame OF05
open scoped Classical
noncomputable section

def domain (t : Bool) := if t then posS else goodS

lemma toGood {t : Bool} {w} (hw : domain t w) : goodS w := by
  cases t
  · exact hw
  · exact goodS_of_posS hw

def works (t : Bool) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ oldS ∪ H, injS (domain t) ((oldS ∪ H).erase E)

def solutions (t : Bool) := (cutsS.powersetCard 2).filter (works t)

def hubs (t : Bool) (x : ℕ) :=
  (solutions t).filter fun H => ∀ C ∈ H, x ∈ C

def One (t : Bool) (C : Finset ℕ) := C ∈ cutsS ∧ injS (domain t) (insert C oldS)

def Basic (c : Edge) := c.1 ∈ D ∧ c.2 ∈ D ∧ c.1 < c.2

lemma in_list {t : Bool} {c : Edge} :
    c ∈ candidates t ↔ c.1 ∈ D ∧ c.2 ∈ D ∧ allow t c = true := by
  rcases c with ⟨a,b⟩
  simp [candidates, D, and_assoc]

lemma basic {t : Bool} {c : Edge} (hc : c ∈ candidates t) : Basic c := by
  obtain ⟨ha,hb,h⟩ := in_list.mp hc
  exact ⟨ha,hb,((eligible_iff ha hb).mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1⟩

lemma one_iff {t : Bool} {c : Edge} (h : Basic c) :
    c ∈ candidates t ↔ One t (pairSet c) := by
  obtain ⟨ha,hb,hl⟩ := h
  rw [in_list, and_iff_right ha, and_iff_right hb]
  simp only [allow, Bool.and_eq_true, eligible_iff ha hb, and_iff_right hl,
    okPosPair_iff hl.ne, Bool.or_eq_true, bne_iff_ne, and_assoc]
  unfold One pairSet
  refine and_congr_right fun hc => ?_
  cases t
  · have hne : c ≠ (88,92) ↔ ({c.1,c.2} : Finset ℕ) ≠ {88,92} := by
      rw [ne_eq, ne_eq, ← pair_eq_iff hl.ne (by decide : (88:ℕ) ≠ 92)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]
      omega
    rw [show domain false = goodS by rfl, goodS_iff hc, hne]
    simp
  · rw [show domain true = posS by rfl, posS_iff hc]
    simp

lemma one {t : Bool} {c : Edge} (h : c ∈ candidates t) : One t (pairSet c) :=
  (one_iff (basic h)).mp h

lemma from_cut {t : Bool} {C} (hc : One t C) :
    ∃ c ∈ candidates t, pairSet c = C := by
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp (mem_filter.mp hc.1).1
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  have ha : a ∈ D := hs (by simp)
  have hb : b ∈ D := hs (by simp)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨(a,b),(one_iff (c := (a,b)) ⟨ha,hb,h⟩).mpr hc,rfl⟩
  · rw [pair_comm] at hc
    exact ⟨(b,a),(one_iff (c := (b,a)) ⟨hb,ha,h⟩).mpr hc,pair_comm b a⟩

lemma edge_inj {c d : Edge} (hc : Basic c) (hd : Basic d)
    (h : pairSet c = pairSet d) : c = d := by
  have hh := (pair_eq_iff hc.2.2.ne hd.2.2.ne).mpr h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
  have := hc.2.2
  have := hd.2.2
  exact Prod.ext (by omega) (by omega)

lemma sep_iff {c d : Edge} : apart c d = true ↔ Disjoint (pairSet c) (pairSet d) := by
  simp only [apart, Bool.and_eq_true, bne_iff_ne, pairSet, disjoint_left,
    mem_insert, mem_singleton]
  grind

lemma new_cut {C} (h : C ∈ cutsS) : C ∉ oldS := (mem_filter.mp h).2.2

lemma must_one {t : Bool} {C E : Finset ℕ} (hc : C ∈ cutsS) (he : E ∈ cutsS)
    (hne : C ≠ E) (h : works t {C,E}) : One t C := by
  refine ⟨hc,?_⟩
  have hi := h E (by simp)
  have hh : (oldS ∪ {C,E}).erase E = insert C oldS := by
    ext U
    simp only [mem_erase,mem_union,mem_insert,mem_singleton]
    have := new_cut he
    grind
  rwa [hh] at hi

def equalSq (w v : ℕ → ℝ) (C : Finset ℕ) := (linS C w)^2 = (linS C v)^2

lemma works_iff {t : Bool} {C E} (hc : One t C) (he : One t E) (hneCE : C ≠ E) :
    works t {C,E} ↔ ∀ e ∈ I, ∀ w v, domain t w → domain t v → ¬ eqDS w v →
      RowsAgree e w v → equalSq w v C → equalSq w v E → False := by
  have hC := new_cut hc.1
  have hE := new_cut he.1
  constructor
  · intro h e hei w v hw hv hn hs h1 h2
    apply hn (h (R e) (mem_union_left _ (mem_image_of_mem R hei)) w v hw hv ?_)
    intro U hu
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    rcases mem_union.mp hu with hU | hU
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
      rw [linS,linS,readout,readout]
      exact hs i (mem_erase.mpr ⟨fun h => hne (congrArg R h),hi⟩)
    rcases mem_insert.mp hU with rfl | hU
    · exact h1
    · rw [mem_singleton.mp hU]; exact h2
  · intro h U hu w v hw hv hs
    rcases mem_union.mp hu with hU | hU
    · obtain ⟨e,hei,rfl⟩ := mem_image.mp hU
      by_contra hn
      apply h e hei w v hw hv hn
      · intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        rw [← readout,← readout]
        apply hs _ (mem_erase.mpr ⟨?_,mem_union_left _ (mem_image_of_mem R hi)⟩)
        exact fun hh => hne (OA07Frame.distinct hi hei hh)
      · exact hs _ (mem_erase.mpr ⟨fun hh => hC (hh.symm ▸ mem_image_of_mem R hei), by simp⟩)
      · exact hs _ (mem_erase.mpr ⟨fun hh => hE (hh.symm ▸ mem_image_of_mem R hei), by simp⟩)
    rcases mem_insert.mp hU with rfl | hU
    · apply he.2 w v hw hv
      intro V hV
      apply hs
      simp only [mem_insert] at hV
      simp only [mem_erase,mem_union,mem_insert,mem_singleton]
      grind
    · apply hc.2 w v hw hv
      intro V hV
      apply hs
      rw [mem_singleton] at hU
      simp only [mem_insert] at hV
      simp only [mem_erase,mem_union,mem_insert,mem_singleton]
      grind

end
end OF04
