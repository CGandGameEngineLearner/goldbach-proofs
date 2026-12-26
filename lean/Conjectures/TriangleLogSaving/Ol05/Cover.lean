import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Flip
import Conjectures.TriangleLogSaving.Ol05.Full

namespace F.Cert
open Finset
variable {V : Finset ℕ} {k a s t i : ℕ} {g : List ℕ}

theorem rot_live (h : s / 3 < 1167) : (rot s).1 ∈ I \ L ∧
    (rot s).2.1 ∈ I \ L ∧ (rot s).2.2 ∈ I \ L := by
  obtain ⟨ha,ha',hb,hb',hc,hc',_⟩ := ready (s / 3) h
  have hu := mem_sdiff.mpr ⟨ha,ha'⟩
  have hv := mem_sdiff.mpr ⟨hb,hb'⟩
  have hw := mem_sdiff.mpr ⟨hc,hc'⟩
  unfold rot
  dsimp only
  split
  · exact ⟨hv,hw,hu⟩
  split
  · exact ⟨hu,hw,hv⟩
  · exact ⟨hu,hv,hw⟩

theorem split_or (h : SplitAt V a) (hm : mixUp V (code i)) : SplitAt V (a ||| 2^i) := by
  intro j hj
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  rcases hj with he | rfl
  · exact h j he
  · exact hm

theorem force_of (hv : Valid V) (hs : Spans V) (ha : SplitAt V a)
    (ht : s / 3 < 1167) (hx : a.testBit (rot s).1) (hy : a.testBit (rot s).2.1) :
    monoAt V (code (rot s).2.2) := by
  obtain ⟨u,v,w⟩ := rot_live ht
  intro hm
  exact ban_of hv s ht (mix_of (ha _ hx) (hs _ u)) (mix_of (ha _ hy) (hs _ v))
    (mix_of hm (hs _ w))

theorem zero_pos : Pos V 0 := by simp [Pos]
theorem zero_neg : Neg V 0 := by simp [Neg]

set_option maxHeartbeats 1200000 in
theorem spread_sound (hv : Valid V) (hz : 0 ∉ V) (hs : Spans V)
    (hg : Settled V g) (ha : SplitAt V a) (h : spread k g a t) :
    V ∈ bigUnion ∨ Listed V := by
  induction k generalizing g a t with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread] at h
    dsimp only at h
    split at h
    · rw [Bool.and_eq_true] at h
      by_cases hm : mixUp V (code (t % 65536))
      · exact ih hg (split_or ha hm) h.2
      · exact ih (fuse_mono hg hm) ha h.1
    split at h
    · rw [Bool.and_eq_true] at h
      exact False.elim (holds_mono hg h.2 (ha _ h.1))
    split at h
    · exact .inl (apt_sound hv hz hg h)
    split at h
    · exact .inr (sweep_sound hv hg zero_pos zero_neg h)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ht,hx⟩,hy⟩,hr⟩ := h
    exact ih (fuse_mono hg (force_of hv hs ha ht hx hy)) ha hr

theorem wide_complete (hv : Valid V) (hz : 0 ∉ V) (hs : Spans V) :
    V ∈ bigUnion ∨ Listed V :=
  spread_sound hv hz hs (by simp [Settled]) (by simp [SplitAt]) covers

theorem complete {V : Finset ℕ} (hv : Valid V) (hz : 0 ∉ V) :
    V ∈ bigUnion ∨ Listed V := by
  by_cases hs : Spans V
  · exact wide_complete hv hz hs
  unfold Spans at hs
  push Not at hs
  obtain ⟨i,hi,hx⟩ := hs
  obtain ⟨t,ht⟩ := test_one i hi
  right
  rcases color_of hx with hp | hn
  · have hn' : Neg (D \ V) (rev i) := by
      intro x hd hx h
      exact (mem_sdiff.mp h).2 (hp x hd hx)
    have he := check_sound hv.swap zero_pos hn' ht
    unfold Listed at he
    rw [F.flip_twice hv.sub] at he
    exact Or.symm he
  · exact check_sound hv zero_pos hn ht
end F.Cert
