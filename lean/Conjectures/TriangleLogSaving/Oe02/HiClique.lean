import Conjectures.TriangleLogSaving.Oe02.HiFast

namespace OE.Hi

variable {U Y : ℕ → ℕ} {S : Finset ℕ}
open Finset

def agrees (a b : Atom) : Bool := pop (a.z ^^^ b.z) == w (a.t ^^^ b.t)

def after (a b : Atom) : Bool := decide (a.t < b.t) && agrees a b

def avoids : ℕ → List Atom → Bool
  | 0, _ => false
  | n+1, s => s.all fun a => avoids n (s.filter (after a))

lemma agrees_obj (h : Model U Y S) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    agrees (obj U Y i) (obj U Y j) = true := by
  unfold agrees obj
  dsimp only
  rw [beq_iff_eq, ← h.xor _ hi _ hj, (w_spec _ (mem_range.mpr (lim hi hj))).1,
      pop_eq, pop_eq, h.weight _ (lim hi hj)]

lemma size_lt (h : Model U Y S) (n : ℕ) (s : List Atom) (f : Finset ℕ)
    (hs : avoids n s = true) (hf : ∀ i ∈ f, i < 16 ∧ obj U Y i ∈ s) :
    f.card < n := by
  induction n generalizing s f with
  | zero => simp [avoids] at hs
  | succ n ih =>
    by_cases hne : f.Nonempty
    · let a := f.min' hne
      have ha : a ∈ f := f.min'_mem _
      obtain ⟨ha1,ha2⟩ := hf a ha
      rw [avoids] at hs
      have hnext := List.all_eq_true.mp hs _ ha2
      have hlt : (f.erase a).card < n := by
        apply ih _ _ hnext
        intro j hj
        obtain ⟨hne, hj⟩ := mem_erase.mp hj
        obtain ⟨hj1,hj2⟩ := hf j hj
        have hlt : a < j := lt_of_le_of_ne (f.min'_le _ hj) (Ne.symm hne)
        refine ⟨hj1,List.mem_filter.mpr ⟨hj2,?_⟩⟩
        rw [after, Bool.and_eq_true]
        exact ⟨decide_eq_true hlt, agrees_obj h ha1 hj1⟩
      rw [card_erase_of_mem ha] at hlt
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

def front (s : List Atom) : Bool := s.all (fun a => avoids 4 (ss.filter (after a)))

lemma join (n : ℕ) (hf : front ((ss.drop n).take 64) = true)
    (ht : front (ss.drop (n+64)) = true) : front (ss.drop n) = true := by
  have he : front (((ss.drop n).take 64) ++ ((ss.drop n).drop 64)) = true := by
    unfold front at *
    rw [List.all_append, List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at he

end OE.Hi
