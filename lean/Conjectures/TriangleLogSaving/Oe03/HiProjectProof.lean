import Conjectures.TriangleLogSaving.Oe03.HiProject

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


lemma bands_bit (f : ℕ → ℕ) (r : ℕ) :
    (bands f).testBit r = true ↔ ∀ j < 8, (band j (f j)).testBit r = true := by
  simp only [bands,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ j hj
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by decide),h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩,
      h 4 (by decide)⟩,h 5 (by decide)⟩, h 6 (by decide)⟩,h 7 (by decide)⟩

lemma any_band {j r : ℕ} (hj : j < 8) (n : ℕ) (hr : (band j 0).testBit r = true) :
    (band j n).testBit r = true := by
  have hv : scale n < 8 := by unfold scale; split <;> omega
  have hh := layer_subset j (mem_range.mpr hj) (scale n) (mem_range.mpr hv)
  have ht := congrArg (fun z : ℕ => z.testBit r) hh
  change (layer j 7).testBit r = true at hr
  simpa only [band,Nat.testBit_and,hr,Bool.true_and] using ht

lemma active_of (z : ℕ) (p : Atom × Atom) (t q : ℕ) (hp : p ∈ bases) (ht : t ∈ L)
    (hu : usable p t = true) (hq : q < 8)
    (hd : ∀ j < 8, demand p t q j = 0 ∨ demand p t q j = pop (z ^^^ c j)) :
    active z = true := by
  have hn := existence p hp t ht hu q (mem_range.mpr hq)
  obtain ⟨r,hr⟩ : ∃ r, (bands (demand p t q)).testBit r = true := by
    by_contra! hx
    apply hn
    exact Nat.eq_of_testBit_eq (fun i => by simp [hx])
  apply bne_iff_ne.mpr
  intro he
  have hh : (bands (fun j => pop (z ^^^ c j))).testBit r = true := by
    apply (bands_bit _ _).mpr
    intro j hj
    have ht' := (bands_bit _ _).mp hr j hj
    rcases hd j hj with hz|hz
    · rw [hz] at ht'
      exact any_band hj _ ht'
    · rwa [hz] at ht'
  simp only [he,Nat.zero_testBit,Bool.false_eq_true] at hh

lemma active_label (h : Model U Y S) (m : Moves U M) {a b t z q : ℕ}
    (ha : a < 16) (hb : b < 16) (ht : t < 16) (ht0 : t ≠ 0) (hq : q < 8)
    (hz : U t = z ^^^ c q)
    (hp : (obj U Y a,obj U Y b) ∈ bases) (hu : pref (obj U Y a) (obj U Y b) t = true) :
    active z = true := by
  refine active_of z _ _ _ hp (mem_range.mpr ht)
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ht0,close_obj m ha hb⟩,hu⟩) hq ?_
  intro j _
  have hv : z ^^^ c j = U t ^^^ (c q ^^^ c j) := by
    rw [hz,Nat.xor_assoc,Nat.xor_xor_cancel_left]
  have val {i : ℕ} (hi : i < 16) :
      w (i ^^^ t) = pop (U t ^^^ U i) := by
    rw [Nat.xor_comm (U t),←h.xor _ hi _ ht,(w_spec _ (mem_range.mpr (lim hi ht))).1,
      pop_eq,pop_eq,h.weight _ (lim hi ht)]
  rw [hv]
  unfold demand
  dsimp only
  split
  · next he =>
      right
      rw [he,Nat.xor_zero,(w_spec _ (mem_range.mpr ht)).1,pop_eq,pop_eq,h.weight _ ht]
  split
  · next he => right; rw [he]; exact val ha
  split
  · next he => right; rw [he]; exact val hb
  split
  · next he =>
      right
      rw [he]
      change w ((a ^^^ b) ^^^ t) = pop (U t ^^^ (U a ^^^ U b))
      rw [←h.xor _ ha _ hb]
      exact val (lim ha hb)
  exact Or.inl rfl

end O3.Hi
