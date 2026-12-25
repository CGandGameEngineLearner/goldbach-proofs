import Conjectures.TriangleLogSaving.Oa02.Reduce
open Finset
namespace WOa02

def flipped (z : Zed) : Prop := ∃ w v : Wt, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
    ¬ (∀ x ∈ D, w x = v x) ∧ (∀ i ∈ I, (lin (tab z i) w)^2 = (lin (tab z i) v)^2) ∧
    ∀ i ∈ I, (lin (tab z i) w ≠ lin (tab z i) v ↔ i ∈ F)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
lemma largeCenter (d : Wt) : ∃ t : ℝ, ∀ x ∈ D, |d x| < vec centerV x * t := by
  let g (x : ℕ) := |d x| / vec centerV x
  refine ⟨(∑ x ∈ D, g x) + 1, ?_⟩
  intro x hx
  rw [mul_comm, ← div_lt_iff₀ (centerOK.1 x hx)]
  have hg : g x ≤ ∑ y ∈ D, g y := single_le_sum (f := g)
    (fun y hy => div_nonneg (abs_nonneg _) (centerOK.1 y hy).le) hx
  exact lt_of_le_of_lt hg (lt_add_one (∑ y ∈ D, g y))

lemma flip_iff (z : Zed) : flipped z ↔ candidate true z := by
  have a : tab z 86 = r0 86 := tab_fix z (by decide)
  have b : tab z 177 = r0 177 := tab_fix z (by decide)
  constructor
  · rintro ⟨w,v,_,_,hn,_,hf⟩
    refine ⟨fun x => w x - v x,?_,?_,?_⟩
    · push Not at hn
      obtain ⟨x,hx,he⟩ := hn; exact ⟨x,hx,sub_ne_zero.mpr he⟩
    · intro i hi
      obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
      rw [lin_sub]; exact sub_eq_zero.mpr (not_ne_iff.mp (mt (hf i hi).mp hni))
    · intro _; rw [← a,← b,lin_sub,lin_sub]
      exact ⟨sub_ne_zero.mpr ((hf 86 (by decide)).mpr (by decide)),
        sub_ne_zero.mpr ((hf 177 (by decide)).mpr (by decide))⟩
  · rintro ⟨d,⟨x,hx,hne⟩,ho,hf⟩
    obtain ⟨t,ht⟩ := largeCenter d
    let m : Wt := fun y => vec centerV y * t
    let w : Wt := fun y => m y + d y
    let v : Wt := fun y => m y - d y
    have h1 (i : ℕ) : lin (tab z i) w = lin (tab z i) m + lin (tab z i) d := lin_add _ _ _
    have h2 (i : ℕ) : lin (tab z i) v = lin (tab z i) m - lin (tab z i) d := lin_sub _ _ _
    have inside (i : ℕ) (hi : i ∈ F) : lin (tab z i) m = 0 ∧ lin (tab z i) d ≠ 0 := by
      unfold m; rw [lin_scale]; simp only [F,mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [a,centerOK.2.1,zero_mul]; exact ⟨rfl,(hf rfl).1⟩
      · rw [b,centerOK.2.2,zero_mul]; exact ⟨rfl,(hf rfl).2⟩
    refine ⟨w,v,?_,?_,?_,?_,?_⟩
    · intro y hy; change 0 < vec centerV y * t + d y
      linarith only [(abs_lt.mp (ht y hy)).1]
    · intro y hy; exact sub_pos.mpr (abs_lt.mp (ht y hy)).2
    · intro he; have hh := he x hx; unfold w v at hh; apply hne; linarith only [hh]
    · intro i hi; rw [h1,h2]; by_cases h : i ∈ F
      · rw [(inside i h).1]; ring
      · rw [ho i (mem_sdiff.mpr ⟨hi,h⟩),add_zero,sub_zero]
    · intro i hi; rw [h1,h2]; constructor
      · intro he; by_contra h; apply he; rw [ho i (mem_sdiff.mpr ⟨hi,h⟩),add_zero,sub_zero]
      · intro h he; apply (inside i h).2; linarith only [he]

lemma filter_iff (P : ℕ → Prop) [DecidablePred P] : I.filter P = F ↔ ∀ i ∈ I, (P i ↔ i ∈ F) := by
  have hs : F ⊆ I := by decide
  constructor
  · intro h i hi
    calc P i ↔ i ∈ I.filter P := ⟨fun hp => mem_filter.mpr ⟨hi,hp⟩,fun hm => (mem_filter.mp hm).2⟩
         _ ↔ i ∈ F := by rw [h]
  · intro h; ext i; rw [mem_filter]
    exact ⟨fun hm => (h i hm.1).mp hm.2,fun hi => ⟨hs hi,(h i (hs hi)).mpr hi⟩⟩
end WOa02
