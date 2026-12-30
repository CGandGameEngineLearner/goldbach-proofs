import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Cone

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set
variable {A : Data} {j : Stage} {c : Cone}

theorem Ready.new_sep (o : Old A j) (h : Ready A j c) (x : X) (hx : x ∈ Before j)
    (n : ℕ) : Stable (Sum.inr j) (c.row j) ((A x).B n) := by
  have ne : Sum.inr j ∉ (A x).B n :=
    fun a => lt_irrefl j (right_before.mp (o.sub hx a))
  by_cases hit : ∃ z ∈ (A x).B n, c.r = (A z).r
  · obtain ⟨z,hz,he⟩ := hit
    cases x with
    | inl g =>
      rw [o.single] at hz ⊢
      rw [mem_singleton_iff.mp hz] at he
      refine ⟨0,fun u hu => iff_of_false ?_ (by simp)⟩
      intro hu'
      rw [mem_singleton_iff.mp hu'] at hu
      rcases hu with e|⟨l,_,w⟩
      · cases e
      · exact h.out l _ w he
    | inr i =>
      exact (h.avoids _ (right_before.mp hx) z ((o.laws _ hx).dec (Nat.zero_le n) hz) he).elim
  push Not at hit
  obtain ⟨m,hm⟩ := (o.laws x hx).far n _ hit
  refine ⟨m,fun z hz => iff_of_false ?_ ne⟩
  rcases hz with e|⟨l,le,hz⟩
  · exact e ▸ ne
  · exact fun p => hm _ p ((h.near l z hz).down le)

theorem Ready.laws (h : Ready A j c) : Laws (put A j c) (Sum.inr j) := by
  constructor
  · rw [put_new]; exact h.inc
  · rw [put_new]; exact fun _ => Or.inl rfl
  · rw [put_new]
    intro n m le z hz
    rcases hz with e|⟨l,hl,w⟩
    · exact Or.inl e
    · exact Or.inr ⟨l,le.trans hl,w⟩
  · rw [put_new]
    apply ((countable_iUnion h.small).insert (Sum.inr j)).mono
    rintro z (e|⟨l,_,w⟩)
    · exact Or.inl e
    · exact Or.inr (mem_iUnion.mpr ⟨l,w⟩)
  · rw [put_new]
    rintro n z (rfl|⟨l,le,w⟩)
    · rw [put_new]; exact Near.self _ _
    · rw [put_old (h.sub l w)]
      exact (h.near _ _ w).down le
  · rw [put_new]
    rintro n z (rfl|⟨l,le,w⟩)
    · rw [put_new]; exact fun _ _ _ => rfl
    · rw [put_old (h.sub l w)]
      exact fun i hi b => h.levels l z w i (hi.trans_le le) (b.trans le)
  · rw [put_new]
    rintro n z (e|⟨l,le,w⟩) ne
    · exact (ne e).elim
    · rw [put_old (h.sub l w)]
      exact le.trans_lt (h.high l z w)
  · rw [put_new]
    intro n r miss
    have e : r ≠ c.r := by
      have a := miss _ (Or.inl rfl)
      rw [put_new] at a
      exact a
    obtain ⟨l,hl⟩ := apart e
    have part (p : ℕ) : ∃ m, ∀ z ∈ c.W p, n ≤ p → ¬Near m r (A z).r := by
      by_cases hp : n ≤ p
      · obtain ⟨m,hm⟩ := h.oldfar p r (by
          intro z w
          have a := miss z (Or.inr ⟨p,hp,w⟩)
          rw [put_old (h.sub p w)] at a
          exact a)
        exact ⟨m,fun z hz _ => hm z hz⟩
      · exact ⟨0,fun _ _ a => (hp a).elim⟩
    choose f hf using part
    let m := max l ((Finset.range l).sup f)
    have lm : l ≤ m := le_max_left _ _
    refine ⟨m,?_⟩
    rintro z (rfl|⟨p,le,w⟩)
    · rw [put_new]
      exact fun g => hl (g.down lm)
    rw [put_old (h.sub p w)]
    intro g
    rcases lt_or_ge p l with lt|ge
    · have fm : f p ≤ m :=
        (Finset.le_sup (f:=f) (Finset.mem_range.mpr lt)).trans (le_max_right _ _)
      exact hf p z w le (g.down fm)
    · exact hl ((g.down lm).trans ((h.near p z w).down ge).symm)
  · rw [put_new]
    rintro g (e|⟨l,_,w⟩)
    · cases e
    · exact h.miss g l w

theorem Ready.step (o : Old A j) (h : Ready A j c) : Step (put A j c) j := by
  refine ⟨h.laws,?_,?_,?_,?_,?_⟩
  · rw [put_new]
    rintro z (e|⟨l,_,w⟩)
    · exact Or.inl e
    · exact Or.inr (h.sub l w)
  · intro x hx
    rw [put_new,put_old hx]
    exact h.new_sep o x hx
  · intro x hx
    rw [put_new,put_old hx]
    exact h.old_sep o x hx
  · intro i hi
    rw [put_new,put_old (right_before.mpr hi)]
    exact h.avoids i hi _ ((o.laws _ (right_before.mpr hi)).contains 0)
  · intro q hq n
    obtain ⟨m,l,x,hx,w⟩ := h.target q (hq.copy eq_old.symm) n
    rw [put_new]
    exact ⟨m,l,x,hx,Or.inr ⟨n,le_rfl,w⟩⟩

end CylinderSpace
