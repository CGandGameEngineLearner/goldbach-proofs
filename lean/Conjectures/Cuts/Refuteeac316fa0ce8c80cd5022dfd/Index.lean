import Conjectures.Cuts.Refute684081f46c2133d98e1026ea

/- The two parity coordinates from RG02 are invariant under complements.
   We use the indexed form of these coordinates proved for KC04.
   Only the necessary condition for a singleton or a pair is needed here. -/
noncomputable section
namespace KC2Frame
open Finset

def Enc (U : Finset ℕ) : Prop :=
  ∃ V ∈ (range 169).powerset,
    (JNine.cut V).image JNine.idx = U ∨
    (JNine.cut V).image JNine.idx = range 171 \ U

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8192 in
lemma increasing : ∀ x ∈ JR11Code.D, ∀ y ∈ JR11Code.D,
    JR11Code.q y < JR11Code.q x ↔ y < x := by decide +kernel

lemma index_q {x : ℕ} (hx : x ∈ JR11Code.D) : JNine.idx (JR11Code.q x) = x := by
  have sub : range x ⊆ JR11Code.D :=
    range_mono (mem_range.mp hx).le
  have h : (JR11Code.D.filter fun y => JR11Code.q y < JR11Code.q x) = range x := by
    ext y
    exact ⟨fun a => mem_range.mpr ((increasing x hx y (mem_filter.mp a).1).mp
      (mem_filter.mp a).2),fun a => mem_filter.mpr
      ⟨sub a,(increasing x hx y (sub a)).mpr (mem_range.mp a)⟩⟩
  unfold JNine.idx
  rw [← JR11Code.imageQ,filter_image,h,card_image_of_injOn (JR11Code.distinct.mono sub),card_range]

lemma label_code {x : ℕ} (hx : x ∈ JR11Code.D) (i : ℕ) :
    JNine.label i x = if (RGTwo.code x).testBit i then 1 else 0 := by
  have e : JR11Code.q x ∈ RGTwo.stripe i ↔ (RGTwo.code x).testBit i = true := by
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      rw [← JR11Code.distinct (mem_filter.mp hy).1 hx eq]
      exact (mem_filter.mp hy).2
    · exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  have w := JNine.idxLabel (JR11Code.points x hx).2 i
  simpa only [index_q hx,e] using w

lemma clear_of_enc {U : Finset ℕ} (sub : U ⊆ range 171) (h : Enc U) : JNine.clear U := by
  obtain ⟨s,hs,e⟩ := h
  exact JNine.realizable (mem_powerset.mp hs) e sub

lemma six_code : RGTwo.code 6 = 2 := by decide +kernel

lemma six_not : ¬ Enc {6} := by
  intro h
  have ht := clear_of_enc (by decide : ({6} : Finset ℕ) ⊆ range 171) h 1
  rw [sum_singleton,label_code (by decide : 6 ∈ JR11Code.D),six_code,
    ite_eq_left (by decide : Nat.testBit 2 1 = true)] at ht
  exact one_ne_zero ht

lemma pair_six {y : ℕ} (hy : y ∈ range 171) (h : 6 = y ∨ Enc {6,y}) :
    RGTwo.code y = 2 := by
  rcases h with rfl|s
  · exact six_code
  by_cases he : 6 = y
  · exact he ▸ six_code
  have h6 : 6 ∈ JR11Code.D := by decide
  have sub : ({6,y} : Finset ℕ) ⊆ range 171 := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨h6,hy⟩
  apply Nat.eq_of_testBit_eq
  intro i
  have ht := clear_of_enc sub s i
  rw [sum_insert (by simpa only [mem_singleton] using he : 6 ∉ ({y} : Finset ℕ)),
    sum_singleton,CharTwo.add_eq_zero,label_code h6,label_code hy,six_code] at ht
  cases w : (RGTwo.code y).testBit i <;> cases z : Nat.testBit 2 i <;> simp_all only
    [Bool.false_eq_true, ite_false, ite_true, one_ne_zero, zero_ne_one]

end KC2Frame
end
