import Conjectures.TriangleLogSaving.Oe02.HiClique

namespace OE.Hi
open Finset
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

def plus (a b : Atom) : Atom := ⟨a.t ^^^ b.t, a.z ^^^ b.z, a.y ^^^ b.y⟩

lemma plus_obj (h : Model U Y S) {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    plus (obj U Y a) (obj U Y b) = obj U Y (a ^^^ b) := by
  simp only [plus,obj,h.xor a ha b hb,h.yxor a ha b hb]

def enters (a b c d : Atom) : Bool :=
  agrees a d && agrees b d && agrees c d && agrees (plus a b) d &&
  agrees (plus a c) d && agrees (plus b c) d && agrees (plus (plus a b) c) d

lemma enters_obj (h : Model U Y S) {a b c d : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    enters (obj U Y a) (obj U Y b) (obj U Y c) (obj U Y d) = true := by
  unfold enters
  rw [plus_obj h ha hb, plus_obj h ha hc, plus_obj h hb hc, plus_obj h (lim ha hb) hc]
  simp only [agrees_obj h ha hd, agrees_obj h hb hd, agrees_obj h hc hd,
    agrees_obj h (lim ha hb) hd, agrees_obj h (lim ha hc) hd, agrees_obj h (lim hb hc) hd,
    agrees_obj h (lim (lim ha hb) hc) hd, Bool.and_self]

def spills (b c : Atom) (y : ℕ) : Bool :=
  y == b.y || y == c.y || y == (b.y ^^^ c.y) || decide (5 < pop (b.y ||| c.y ||| y))

def finalRow (a b c : Atom) (l : List ℕ) : Bool :=
  spills b c (mask l) || (cells l).all (fun d => !enters a b c d)

lemma not_final (h : Model U Y S) {a b c d : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (hdb : Y d ≠ Y b) (hdc : Y d ≠ Y c) (hdbc : Y d ≠ Y b ^^^ Y c)
    {l : List ℕ} (hm : obj U Y d ∈ cells l) :
    finalRow (obj U Y a) (obj U Y b) (obj U Y c) l ≠ true := by
  have hy : mask l = Y d := by
    unfold cells atomsAt at hm
    obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨t,_,he⟩ := List.mem_map.mp ht
    exact congrArg Atom.y he
  have he : pop (Y b ||| Y c ||| Y d) ≤ 5 := by
    rw [pop_eq,wt]
    apply le_trans _ h.small
    apply card_le_card
    intro x hx
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    have hi : x ∈ I := mem_range.mpr ((mem_range.mp hx).trans (by decide : 171 < 175))
    rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at hg
    rcases hg with (hg|hg)|hg
    · exact h.sub b hb (mem_filter.mpr ⟨hi,hg⟩)
    · exact h.sub c hc (mem_filter.mpr ⟨hi,hg⟩)
    · exact h.sub d hd (mem_filter.mpr ⟨hi,hg⟩)
  intro ht
  rw [finalRow, Bool.or_eq_true] at ht
  rcases ht with hbad|hh
  · simp [spills,obj,hy,hdb,hdc,hdbc,not_lt.mpr he] at hbad
  have ho := List.all_eq_true.mp hh _ hm
  rw [enters_obj h ha hb hc hd] at ho
  contradiction

lemma neighbor_obj (h : Model U Y S) {a b c : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    agrees (plus (obj U Y a) (obj U Y b)) (obj U Y c) = true := by
  rw [plus_obj h ha hb]
  exact agrees_obj h (lim ha hb) hc

end OE.Hi
