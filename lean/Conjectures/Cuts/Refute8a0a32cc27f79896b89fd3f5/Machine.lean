import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Push

namespace OT03.Deduce
open Finset OR03.Sweep

/- A subtree is certified on both orientations. A split appends the
   least unset point to one of the two sides. Any choice of point is
   sound, so this tie breaker affects only the length of the tape. -/
def frontier (s : State) : ℕ :=
  let u := s.1 ||| s.2
  Nat.log2 (u ^^^ (u+1))

def left (s : State) : State := (s.1 ||| 2^(frontier s),s.2)
def right (s : State) : State := (s.1,s.2 ||| 2^(frontier s))

/- Low bits encode a propagation, a binary split with a 20-bit field
   giving the left block length, a previously checked subtree, a
   contradiction, or a completed assignment with its rejection test. -/
def runTree (reject : ℕ → ℕ → Bool) (ready : List State) : ℕ → State → ℕ → Bool
  | 0, _, _ => false
  | k+1, s, p =>
    if p % 2 = 0 then
      runTree reject ready k (push s ((p >>> 1) % 268435456)) (p >>> 29)
    else if p % 4 = 1 then
      let width := (p >>> 2) % 1048576
      let rem := p >>> 22
      runTree reject ready k (left s) (rem % (2^width)) &&
      runTree reject ready k (right s) (rem >>> width)
    else if p % 8 = 3 then ready.contains s
    else if p % 16 = 7 then (s.1 &&& s.2 &&& (2^171-1)) != 0
    else
      ((s.1 ||| s.2) == 2^171-1) &&
      reject ((p >>> 5) % 8) (if p.testBit 4 then s.2 else s.1)

structure Possible (reject : ℕ → ℕ → Bool) (X : Finset ℕ) : Prop where
  root : ∃ C ∈ E, ∀ m, lin X m = 0 → lin C m = 0
  part : X ⊆ D
  valid : ∀ i, reject i (mark X) = false
  other : ∀ i, reject i (complement (mark X)) = false

def sealed (reject : ℕ → ℕ → Bool) (s : State) : Prop :=
  ∀ X, Possible reject X → Known (mark X) s → False

private theorem mark_limited {X : Finset ℕ} (h : X ⊆ D) : Small (mark X) := by
  exact fun x hx => mem_range.mp (h ((mem_mark _ _).mp hx))

private lemma complete_left {d : ℕ} {s : State} (h : Known d s) (hlim : Small d)
    (e : s.1 ||| s.2 = 2^171-1) : s.1 = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  have occ := congrArg (fun n : ℕ => n.testBit i) e
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one] at occ
  by_cases v : i < 171
  · rw [decide_eq_true v,Bool.or_eq_true] at occ
    rcases occ with a|b
    · exact a.trans ((h i v).1 a).symm
    · rw [(h i v).2 b]
      exact Bool.eq_false_iff.mpr fun a =>
        Bool.false_ne_true (((h i v).2 b).symm.trans ((h i v).1 a))
  · have l : d.testBit i = false := Bool.eq_false_iff.mpr fun x => v (hlim _ x)
    rw [l]
    rw [decide_eq_false v,Bool.or_eq_false_iff] at occ
    exact occ.1

private lemma complete_right {d : ℕ} {s : State} (h : Known d s) (hlim : Small d)
    (e : s.1 ||| s.2 = 2^171-1) : s.2 = complement d := by
  have c : Small (complement d) := by
    intro i hi
    by_contra b
    have l : d.testBit i = false := Bool.eq_false_iff.mpr fun x => b (hlim _ x)
    rw [complement,Nat.testBit_xor,l,Nat.testBit_two_pow_sub_one,decide_eq_false b] at hi
    contradiction
  exact complete_left (swap_known h) c ((Nat.or_comm s.2 s.1).trans e)

set_option maxRecDepth 8192 in
theorem verified {reject : ℕ → ℕ → Bool} {ready : List State}
    (r : ∀ s ∈ ready, sealed reject s)
    {n : ℕ} {s : State} {p : ℕ} (h : runTree reject ready n s p = true) :
    sealed reject s := by
  induction n generalizing s p with
  | zero => simp [runTree] at h
  | succ n ih =>
    intro X g k
    rw [runTree] at h
    split at h
    · obtain ⟨C,hc,side⟩ := g.root
      exact ih h X g (preserve hc side k _)
    split at h
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      rcases branch (i := frontier s) k with a|b
      · exact ih hl X g a
      · exact ih hr X g b
    split at h
    · exact r s (List.contains_iff_mem.mp h) X g k
    split at h
    · exact (bne_iff_ne.mp h) (known_disjoint k)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have e := beq_iff_eq.mp a
    have lim := mark_limited g.part
    split at b
    · rw [complete_right k lim e,g.other] at b
      contradiction
    · rw [complete_left k lim e,g.valid] at b
      contradiction

theorem chunk {reject : ℕ → ℕ → Bool} {n : ℕ} {s : State} {p : ℕ}
    (h : runTree reject [] n s p = true) : sealed reject s :=
  verified (by simp) h

end OT03.Deduce
