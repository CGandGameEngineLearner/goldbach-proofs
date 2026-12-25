import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3539041
import Conjectures.ArxivProblems.CurlingTermination.Part353848
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353904, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
section
namespace F3Trace.Restored
variable {w : Line} {a b c d x y k l : ℤ} (u : Restored w a b k)
include u
lemma swapEnds : Restored w b a k := by
  refine ⟨u.pos,u.copy.flip,u.left,?_⟩
  intro j gt cp low
  have := u.pos
  exact u.maximal _ gt cp.flip ((cp.letter (by omega) le_rfl).trans low)
lemma replaceLeft (same : Tail w w a c l) (fit : k ≤ l)
    (bound : ∀ j, k < j → Tail w w c b j → w (b-j) = 2 → j ≤ l) :
    Restored w c b k := by
  refine ⟨u.pos,(same.flip.sub fit).trans u.copy,u.low,?_⟩
  intro j gt cp low
  exact u.maximal _ gt ((same.sub (bound j gt cp low)).trans cp) low
lemma extendRight (same : Tail w w x y (x-a)) (step : x-a = y-b) (nn : 0 ≤ x-a) :
    Restored w x y (x-a+k) := by
  have := u.pos
  refine ⟨by omega,Alternating.putTail same u.copy step le_rfl,?_,?_⟩
  · rw [show y-(x-a+k) = b-k by omega]
    exact u.low
  intro j gt cp low
  have back := cp.back nn
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at back
  apply u.maximal (j-(x-a)) (by omega) back
  rwa [show b-(j-(x-a)) = y-j by omega]
end F3Trace.Restored

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J : ℕ}
namespace Twin
variable (u : Twin w A C a b x y c d z β)
include u
lemma offset (h : Both w A C R S B M L)
    (v : Restored w c d (2*(d-c)-(a+β-c))) :
    Restored w y b (b-a-(β-(d-c))) := by
  obtain ⟨eq,sz,_⟩ := u.sizes h.best.toBestPair
  have cp := h.best.toBestPair.chain u.long.out.span u.short.out.span eq.le
  have bound := (sharpSelf u.self u.long.out (flipStrong h.best)
    h.actual h.ac h.left v.copy.flip).2
  have mid := v.replaceLeft cp bound.le (by
    intro j _ f _
    have lim := (sharpSelf u.self u.short.out (flipStrong h.best)
      h.actual h.ac h.left f.flip).2
    omega)
  have atEnd := h.best.toBestPair.flip.chain u.last.span u.back.span sz.ge
  have := h.best.right.pos
  have := u.last.later
  rw [show b-a-(β-(d-c)) = y-z+(2*(d-c)-(a+β-c)) by omega]
  exact mid.extendRight (atEnd.sub (by omega)) sz.symm (by omega)
end Twin
end Alternating
end

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {i j r t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma longer (lt : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · have := h.self_short zero (j := j) (by omega)
    unfold spanLabel at this
    omega
  obtain ⟨_,u⟩ := h.positive pos
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact lt_of_not_ge (fun le => lt.not_ge ((tour_order h.best.toBestPair v u).mpr le))
lemma higherTail (lt : counts w C e i < counts w C e j) :
    Tail w w (e (i+1)) (e (j+1)) (e (i+1)-e i) := by
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact h.suffixToTour (h.step i) v (h.late i) (h.late (j+1)) (h.longer lt).le
lemma exactBoundary (lt : counts w C e i < counts w C e j) :
    ∃ t, LiveSpan w C A t (e (j+1)) ∧ depth w C t (e (j+1)) = counts w C e i + 1 ∧
      ∀ k, Tail w w (e (i+1)) (e (j+1)) k →
        k < e (i+1)-e i+A.len ∧ k < e (j+1)-t+C.len := by
  obtain ⟨z,v⟩ := h.positive (i := j) (by omega)
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · obtain ⟨_,p⟩ := h.zero zero
    obtain ⟨t,_,u⟩ := v.endLeg h.ready (h.late (j+1))
    refine ⟨t,u.span,by rw [depth_one u h.best.toEndPair,zero],?_⟩
    exact fun _ cp => sharpSelf p u h.best h.actual h.ca h.right cp
  obtain ⟨c,p⟩ := h.positive pos
  obtain ⟨t,r,_,u,eq,_⟩ := h.aligned p v (h.longer lt)
  refine ⟨t,u.span,?_,fun _ cp => h.sharpTour p u eq cp⟩
  rw [depth_step u,← (depth_eq h.best.toBestPair p.back u.piece).mpr eq]
  exact congrArg (fun n => n+1) (tour_tally p).symm
lemma replaceLater (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (gt : counts w C e i < counts w C e t) :
    Restored w (e (i+1)) (e (t+1)) d := by
  obtain ⟨a,u,x,m⟩ := h.exactBoundary lt
  obtain ⟨b,v,y,n⟩ := h.exactBoundary gt
  have eq := (depth_eq h.best.toBestPair u v).mp (x.trans y.symm)
  have cp := h.best.toBestPair.flip.chain u v eq.le
  refine (p.swapEnds.replaceLeft cp (m d p.copy).2.le ?_).swapEnds
  intro k _ f _
  have := (n k f.flip).2
  omega
lemma replaceEarlier (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r) :
    Restored w (e (r+1)) (e (j+1)) d := by
  obtain ⟨_,_,_,m⟩ := h.exactBoundary lt
  have eq := h.count_unique same
  obtain ⟨_,_,_,n⟩ := h.exactBoundary (i := r) (j := j) (by omega)
  obtain ⟨len,copy⟩ := (h.literal.code _ _).mp same
  have cp := copy.tail
  rw [show e i+(e (i+1)-e i) = e (i+1) by omega,
      show e r+(e (i+1)-e i) = e (r+1) by omega] at cp
  have full := putTail cp ((h.step i).start.same (h.step r).start) len le_rfl
  refine p.replaceLeft full (m d p.copy).1.le ?_
  intro k _ f _
  have := (n k f).1
  omega

theorem switchK (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r)
    (gt : counts w C e i < counts w C e t) :
    Restored w (e (r+1)) (e (t+1)) d :=
  h.replaceEarlier (h.replaceLater p lt gt) gt same
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i H k : ℕ}
lemma empty_return (w : Line) (i j : ℤ) : SameReturn w i i j j :=
  ⟨by omega,fun _ l r => by omega⟩
variable (h : Stream w A C R S B M L e)
include h
lemma before_two (ip : 0 < i) (hp : 0 < H)
    (a : counts w C e i = H) (b : counts w C e (i+1) = H)
    (c : 0 < counts w C e (i+2)) : counts w C e (i-1) < H := by
  by_contra! ge
  obtain ⟨x,f⟩ := h.positive (hp.trans_le ge)
  obtain ⟨y,g⟩ := h.positive (i := i) (by omega)
  obtain ⟨z,r⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨t,s⟩ := h.positive c
  unfold counts at ge a b
  rw [Nat.sub_add_cancel ip] at f ge
  rw [show i+1+1 = i+2 by omega] at b r
  exact h.toBoth.ordered f g r s.out (h.late _) le_rfl le_rfl le_rfl
    (by omega) (by omega) (empty_return _ _ _) (empty_return _ _ _)

theorem final_max (hp : 0 < H) (high : H < k)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = H ∧ counts w C e (i+1) = H ∧
      counts w C e (i+2) = k) : k = cap w C S := by
  obtain ⟨N,stable⟩ := h.live_segment A 3
  obtain ⟨i,lo,a,b,c⟩ := live N
  refine h.return_crest (n := 3) (i := i) (by omega) (by omega : 0 < k) c
    (stable _ lo) ?_ ?_
  · intro r lt
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · exact a.trans_lt high
    exact b.trans_lt high
  intro j jp lab
  have one : counts w C e j = H := (lab 0 (by omega)).trans a
  have two := (lab 1 (by omega)).trans b
  have last := (lab 2 (by omega)).trans c
  exact (h.before_two jp hp one two (by omega)).trans high
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H J k : ℕ}
lemma forbid_step (act : Actual w B M) (late : B ≤ c) (lt : c < d) (low : w c = 2)
    (old : Tail w w c d (d-c)) (next : Block w w c d (d-c+1)) : False := by
  have start := old (-(d-c)) le_rfl (by omega)
  rw [show d+ -(d-c) = c by omega,low] at start
  have hit := next (d-c) (by omega) (by omega)
  have same := next 0 le_rfl (by omega)
  rw [add_zero,add_zero,low] at same
  rw [show c+(d-c) = d by omega,← same] at hit
  have nn : 0 ≤ c+ -(d-c) := by
    by_contra! bad
    rw [act.pad _ bad] at start
    omega
  have cube : CuAt w (d+(d-c)) (d-c) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    rcases lt_or_ge j c with early|late'
    · have cp := old (j-c) (by omega) (by omega)
      rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
    have cp := next (j-c) (by omega) (by omega)
    rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
  have := act.force _ _ (by omega) (by omega) cube
  omega
lemma first_overlap (g : BestPair w A C)
    (u : Tour w A C a b c) (v : Tour w A C x y z)
    (first : Slice w C A c d b) (size : tally w C a b = tally w C x y + 1)
    (common : Block w w a x s) (fit : x+s < y) (early : d < a+s) :
    Block w w c d (d-c+1) := by
  rw [tour_tally u, tour_tally v, depth_step first] at size
  have len := (depth_eq g first.piece v.back).mp (by omega)
  have cp := g.flip.chain first.piece v.back len.le
  have eq := u.out.unique g v.out
  have := g.right.pos
  have := u.out.later
  intro j lo hi
  have f := common (c+j-a) (by omega) (by omega)
  have t := cp (d+j-b) (by omega) (by omega)
  rw [show a+(c+j-a) = c+j by omega,show x+(c+j-a) = y+(d+j-b) by omega] at f
  rw [show b+(d+j-b) = d+j by omega] at t
  exact f.trans t.symm
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma drop (g : Greatest (spanLabel e) price J) (pos : 0 < k)
    (le : k ≤ cap w C S) (size : k+1 = H)
    (exit_ : Exit w A e J (Q H) (Q k) i s) : H = 2 := by
  by_contra! ne
  have source := h.winner exit_.two
  have target := h.identifies pos le exit_.next
  obtain ⟨c,u⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨z,v⟩ := h.positive (i := i+3) (by omega)
  have low := h.lowFirst exit_.two u
  have dep : depth w C c (e (i+2+1)) = H := (tour_tally u).symm.trans source
  obtain ⟨d,p⟩ := split_depth h.best.toLivePair u.back (by omega)
  have := depth_step p
  obtain ⟨f,r⟩ := split_depth h.best.toLivePair p.piece (by omega)
  obtain ⟨t,ct,last⟩ := u.endLeg h.ready (h.late (i+3))
  have ft : f ≤ t := le_of_not_gt
    (fun lt => last.empty _ lt r.internal r.next.hit)
  have dist := h.best.right.distance p.next.hit last.fromA (r.next.later.trans_le ft)
  have lag := (h.last_lag g exit_ last).1
  have count : tally w C (e (i+2)) (e (i+3)) =
      tally w C (e (i+3)) (e (i+4)) + 1 :=
    source.trans (size.symm.trans (congrArg (fun n => n+1) target.symm))
  have same := first_overlap h.best.toBestPair u v p count
    exit_.fork.common.flip exit_.fork.bound (by omega)
  have earlier := (p.suffix (flipStrong h.best) h.actual h.ac h.left u.out).2.2
  have := h.late (i+2)
  have := u.out.later
  have := h.base
  have := h.actual.bp
  exact forbid_step h.actual (by omega) p.next.later low
    (earlier.flip.sub (le_max_left _ _)) same
end Book
end Alternating

namespace Alternating
open F1Rows F1Rows.Projection F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma Stream.tourFirst (h : Stream w A C R S B M L e)
    (sw : Switches w A C) (rank : Ranked w A e (spanLabel e) price)
    (i j : ℕ) (pos : 0 < counts w C e i) (zero : counts w C e j = 0) :
    price (spanLabel e i) < price (spanLabel e j) := by
  obtain ⟨a,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.zero zero
  have self := step_of_slice v
  have change_ := Edge.of_change u.out.toChange
  obtain ⟨d,s⟩ := switch_law h.toBoth sw (h.late j) (h.late i) self change_
  exact (rank.lower i j).mpr ⟨d,s.fork self change_ (h.step j) (h.step i)⟩

theorem Stream.book (h : Stream w A C R S B M L e) (sw : Switches w A C)
    (pref : Preferred w C A (cap w C S) H) :
    ∃ price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨price,rank⟩ := h.priced
  obtain ⟨Q,names⟩ := h.nameable
  have low := h.tourFirst sw rank
  refine ⟨price,Q,h,rank,names,low,pref.pos,pref.le,?_⟩
  intro i
  obtain ⟨j,_,hit⟩ := h.realize pref.pos pref.le 0
  have pos : 0 < counts w C e j := by rw [hit]; exact pref.pos
  have eq := names j pos
  rw [hit] at eq
  rw [← eq]
  rcases Nat.eq_zero_or_pos (counts w C e i) with self|tour
  · exact (low j i pos self).le
  by_cases same : counts w C e i = H
  · rw [eq,names i tour,same]
  obtain ⟨_,s⟩ := pref.beats _ tour (h.count_bound i) same
  obtain ⟨x,v⟩ := h.positive tour
  obtain ⟨y,u⟩ := h.positive pos
  have fo := s.at_tours h.best.toBestPair.flip v u rfl hit
  exact ((rank.lower j i).mpr ⟨_,fo⟩).le

theorem Both.book (h : Both w A C R S B M L)
    (sw : Switches w A C) (pref : Preferred w C A (cap w C S) H) :
    ∃ e price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨e,v,_⟩ := initial_stream h
  exact ⟨e,v.book sw pref⟩

theorem Both.one_side (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) :
    ∃ H, 2 ≤ H ∧ Preferred w C A (cap w C S) H ∧
      ∃ e price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨H,pref⟩ := preferred_exists h.flip
  have ne : H ≠ 1 := fun eq => other ((pref.one_iff h.flip).mp eq)
  have := pref.pos
  exact ⟨H,by omega,pref,h.book sw pref⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure BreakAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) : Prop where
  greatest : Greatest (spanLabel e) price J
  turn : Turn (spanLabel e) price J (Q H) (Q k)
  live : ∀ N, ∃ i s, N ≤ i ∧ Exit w A e J (Q H) (Q k) i s

def BreakAtSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) : Prop :=
  (GreatestSpec (spanLabel e) price J) ∧
  (TurnSpec (spanLabel e) price J (Q H) (Q k)) ∧
  (∀ N, ∃ i s, N ≤ i ∧ ExitSpec w A e J (Q H) (Q k) i s)

lemma BreakAt.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) :
    BreakAt w A e price Q J H k ↔ BreakAtSpec w A e price Q J H k := by
  unfold BreakAtSpec
  simp only [← Greatest.iff_spec, ← Turn.iff_spec, ← Exit.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J H k : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma turns (p : 0 < k) (lim : k ≤ cap w C S) (u : BreakAt w A e price Q J H k) :
    ∀ N, ∃ i, N ≤ i ∧ counts w C e i = H ∧ counts w C e (i+1) = H ∧
      counts w C e (i+2) = k := by
  intro N
  obtain ⟨i,s,late,v⟩ := u.live N
  exact ⟨i+1,by omega,h.winner v.one,h.winner v.two,h.identifies p lim v.next⟩

theorem branches (two : 2 ≤ H) :
    ∃ J, (H = 2 ∧ BreakAt w A e price Q J 2 1) ∨
      (H < cap w C S ∧ BreakAt w A e price Q J H (cap w C S)) := by
  obtain ⟨J,g⟩ := h.greatest
  obtain ⟨k,pos,le,alt,turn,live⟩ := h.pivot g two
  have info : BreakAt w A e price Q J H k := ⟨g,turn,live⟩
  refine ⟨J,?_⟩
  rcases alt with below|above
  · obtain ⟨i,s,_,v⟩ := live 0
    have low := h.drop g pos le below v
    have one : k = 1 := by omega
    rw [low,one] at info
    rw [low]
    exact Or.inl ⟨rfl,info⟩
  have eq := h.final_max h.pos above (h.turns pos le info)
  subst k
  exact Or.inr ⟨above,info⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J U : ℕ}
lemma Stream.labelSize (h : Stream w A C R S B M L e) (eq : spanLabel e i = U) :
    e (i+1)-e i = (U : ℤ) := by
  have := (h.step i).later
  unfold spanLabel at eq
  omega
lemma Twin.commonCut (u : Twin w A C a b x y c d z β)
    (g : BestPair w A C) (v : Restored w c d (2*(d-c)-(a+β-c)))
    (alpha : α = β-(d-c)) :
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (a+α-k) = 2 ∧ Tail w w (a+α) (a+β) k := by
  have facts := u.sizes g
  have := u.hi
  have cp := v.copy.back (k := d-(a+β)) (by omega)
  rw [show c-(d-(a+β)) = a+α by omega,show d-(d-(a+β)) = a+β by omega,
    show 2*(d-c)-(a+β-c)-(d-(a+β)) = d-c by omega] at cp
  rcases le_or_gt (d-c) (α+1) with le|gt
  · refine ⟨d-c,by omega,le,?_,cp⟩
    rw [show a+α-(d-c) = c-(2*(d-c)-(a+β-c)) by omega]
    exact v.left
  refine ⟨α+1,by omega,le_rfl,?_,cp.sub gt.le⟩
  rw [show a+α-(α+1) = a-1 by omega]
  exact u.long.out.fromA.low g.left

structure LowCase (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Book w A C R S B M L e price Q 2 where
  departure : BreakAt w A e price Q J 2 1
  alpha : 0 < α
  beta : α < β
  early : β+A.len < (Q 2 : ℤ)
  span : (Q 1 : ℤ)-α = (Q 2 : ℤ)-β
  sample : ∃ i, Exit w A e J (Q 2) (Q 1) i β ∧
    Restored w (e (i+4)) (e (i+3)) ((Q 2 : ℤ)-α) ∧
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (e (i+2)+α-k) = 2 ∧
      Tail w w (e (i+2)+α) (e (i+2)+β) k

def LowCaseSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop :=
  (BookSpec w A C R S B M L e price Q 2) ∧
  (BreakAtSpec w A e price Q J 2 1) ∧
  (0 < α) ∧
  (α < β) ∧
  (β+A.len < (Q 2 : ℤ)) ∧
  ((Q 1 : ℤ)-α = (Q 2 : ℤ)-β) ∧
  (∃ i, ExitSpec w A e J (Q 2) (Q 1) i β ∧
    RestoredSpec w (e (i+4)) (e (i+3)) ((Q 2 : ℤ)-α) ∧
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (e (i+2)+α-k) = 2 ∧
      Tail w w (e (i+2)+α) (e (i+2)+β) k)

lemma LowCase.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) :
    LowCase w A C R S B M L e price Q J α β ↔ LowCaseSpec w A C R S B M L e price Q J α β := by
  unfold LowCaseSpec
  simp only [← Book.iff_spec, ← BreakAt.iff_spec, ← Exit.iff_spec, ← Restored.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

lemma Book.low_case (h : Book w A C R S B M L e price Q 2)
    (g : BreakAt w A e price Q J 2 1) :
    ∃ α β, LowCase w A C R S B M L e price Q J α β := by
  obtain ⟨N,pay⟩ := h.insidePay
  obtain ⟨i,s,late,v⟩ := g.live N
  obtain ⟨c,d,z,u⟩ := h.twin g.greatest v
  obtain ⟨t,fo,fit⟩ := u.inner h.best.toBestPair
  have paid := pay (i+2) (by omega) v.two c d t _ u.long u.self fo fit
  have off := u.offset h.toBoth paid
  have len := h.labelSize v.two
  have short := h.labelSize v.next
  have facts := u.sizes h.best.toBestPair
  have := (h.last_lag g.greatest v u.back).2
  have : e (i+3+1) = e (i+4) := rfl
  have : e (i+2+1) = e (i+3) := rfl
  rw [len] at off
  exact ⟨s-(d-c),s,h,g,by omega,by omega,by omega,by omega,
    i,v,off,u.commonCut h.best.toBestPair paid rfl⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j a n k q r H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma cover_last (pos : 0 < counts w C e i)
    (cp : Block w w (e i) (e j) l)
    (room : e j+l < e (j+1)) (late : e (i+1) ≤ e i+l+A.len) :
    counts w C e i ≤ counts w C e j := by
  obtain ⟨c,v⟩ := h.positive pos
  obtain ⟨t,le,last⟩ := v.endLeg h.ready (h.late _)
  have size := (v.len h.best.toEndPair).1
  have left := last.toChange.toUntilEnd.room h.best.toEndPair.flip
  have hit := moveEnd cp last.fromA (by omega) (by omega)
  have := h.late j
  have := v.out.later
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have longer : spanLabel e i ≤ spanLabel e j := by unfold spanLabel; omega
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact ((h.self_short eq pos).not_ge longer).elim
  exact (h.label_le pos gt).mp longer
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma after_one (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) :
    ∃ a j l p s f, spanLabel e a = y 0 ∧ spanLabel e (a+1) = y 1 ∧
      spanLabel e j = Q H ∧ ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨N,settled⟩ := h.finite.settled 2
  obtain ⟨a,j,l,p,s,f,q,r,large,win,v⟩ := h.bid live least ne (N+1)
  have := v.positive
  have := v.tag
  have := v.width
  have oq : q = 1 := by omega
  have or' : r = 1 := by omega
  subst q
  subst r
  have start : spanLabel e a = y 0 := v.agree 0 (by omega)
  refine ⟨a,j,l,p,s,f,start,v.agree 1 le_rfl,win,v.initial,v.win,?_⟩
  by_contra! early
  have eq := h.copyOne v.win rfl v.initial.nn early
  have less := v.comparator h.rank
  change price (y 0) < price (y 1) at less
  apply less.not_ge
  apply least
  intro m
  obtain ⟨u,late,cp⟩ := settled (a-1) (by omega) m
  refine ⟨u,late,?_,?_⟩
  · intro i hi
    rw [show i = 0 by omega]
    exact (cp 0 (by omega)).trans (eq.symm.trans start)
  refine (cp 1 (by omega)).trans ?_
  change spanLabel e (a-1+1) = y 0
  rw [show a-1+1 = a by omega,start]
lemma step_up (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) (x : y 0 = Q n) (pos : 0 < n) (le : n ≤ cap w C S) :
    n ≤ H ∧ ∃ k, n < k ∧ k ≤ cap w C S ∧ y 1 = Q k ∧ k ≠ H := by
  obtain ⟨a,j,l,p,s,f,start,finish,win,fo,v,lg⟩ := h.after_one live least ne
  have lhs := h.identifies pos le (start.trans x)
  have first : 0 < counts w C e a := by omega
  have back := v.back
  have fork := v.fork
  rw [show a+1-1 = a by omega] at back fork
  have cp := (fork.common.flip.sub v.pay.shift).trans fo.common
  have old := h.cover_last first cp fo.before (by omega)
  rw [h.winner win,lhs] at old
  have lt : counts w C e a < counts w C e (a+1) := h.partial_target v first
  have exact_ := finish.symm.trans (h.names (a+1) (by omega))
  refine ⟨old,_,by rw [← lhs]; exact lt,h.count_bound _,exact_,?_⟩
  intro same
  rw [same] at exact_
  exact ne exact_
lemma choose (pos : 0 < n) (le : n ≤ cap w C S)
    (stop : ∀ k, n ≤ H → n < k → k ≤ cap w C S → k ≠ H → False) :
    Pair (spanLabel e) (Q n) (Q H) := by
  obtain ⟨y,live,start,least⟩ := (singleton (h.counted pos le)).extend h.finite price
  have x : y 0 = Q n := start 0 (by omega)
  have t : y 1 = Q H := by
    by_contra ne
    obtain ⟨small,k,gt,bound,_,diff⟩ := h.step_up live least ne x pos le
    exact stop k small gt bound diff
  intro N
  obtain ⟨a,l,eq⟩ := live N
  exact ⟨a,l,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans t⟩
lemma follows_one (two : H = 2) (maximal : cap w C S = 2) :
    Pair (spanLabel e) (Q 1) (Q H) :=
  h.choose (by omega) (by omega) (by intros; omega)
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j r t J X Y : ℕ}
lemma Stream.relocate (h : Stream w A C R S B M L e)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (hi : spanLabel e i = spanLabel e r) (lo : spanLabel e j = spanLabel e t) :
    ForkAt w A (e r) (e (r+1)) (e t) (e (t+1)) s :=
  forkMove fo (h.step r) (h.step t) ((h.literal.code _ _).mp hi)
    ((h.literal.code _ _).mp lo)
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma smallCount (d : spanLabel e i = Q 1) : counts w C e i = 1 :=
  h.identifies (by omega) (by have := h.valid; omega) d
lemma shortGap : Q 1 < Q 2 := h.order (by omega) (by omega) h.valid
lemma dw (d : spanLabel e i = Q 1) (u : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β := by
  obtain ⟨a,v,_⟩ := h.sample
  exact h.relocate v.fork (v.next.trans d.symm) (v.two.trans u.symm)
lemma kD (d : spanLabel e i = Q 1) (gt : 1 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-α) := by
  obtain ⟨a,v,k,_⟩ := h.sample
  have := h.smallCount v.next
  have := h.winner v.two
  exact h.switchK (i := a+3) (j := a+2) k (by omega)
    (v.next.trans d.symm) (by omega)
lemma kJ (g : spanLabel e i = J) (gt : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-β) := by
  obtain ⟨a,v,_⟩ := h.sample
  have := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have cp := v.restore
  rw [h.labelSize v.two] at cp
  exact h.switchK (i := a) (j := a+2) cp (by omega)
    (v.begin_.trans g.symm) (by omega)
lemma location (p : Tour w A C (e i) (e (i+1)) c) :
    c-C.len < e i+α ∧ e i+α < c := by
  obtain ⟨a,v,_⟩ := h.sample
  obtain ⟨u,d,z,twin⟩ := h.twin h.departure.greatest v
  have := twin.sizes h.best.toBestPair
  have := twin.lo
  have := twin.hi
  have := h.labelSize v.two
  have := h.labelSize v.next
  have := h.span
  have : e (a+2+1) = e (a+3) := rfl
  have : e (a+3+1) = e (a+4) := rfl
  have := p.out.unique h.best.toBestPair twin.long.out
  omega
lemma selfAt (d : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  by_contra! ne
  have := h.winner d
  obtain ⟨c,p⟩ := h.positive (i := i) (by omega)
  obtain ⟨b,u⟩ := h.positive (i := j) (by omega)
  have := (h.location p).2
  have cp := direct_copy h.best.toBestPair p.out u.out α h.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
lemma exitD (v : Exit w A e (Q 1) (Q 2) Y i s) :
    s = α ∧ counts w C e (i+3) = 0 := by
  have := h.winner v.two
  have k := h.kD v.begin_ (j := i+2) (by omega)
  have co := k.unique v.restore
  have := h.labelSize v.two
  have : e (i+2+1) = e (i+3) := rfl
  have eq : s = α := by omega
  subst s
  exact ⟨rfl,h.selfAt v.two v.fork⟩
lemma viaD (pair : Pair (spanLabel e) (Q 1) (Q 2)) :
    ∃ Y, Turn (spanLabel e) price (Q 1) (Q 2) Y ∧
      ∀ N, ∃ i, N ≤ i ∧ Exit w A e (Q 1) (Q 2) Y i α ∧ counts w C e (i+3) = 0 := by
  obtain ⟨Y,p,g⟩ := h.after_short h.shortGap pair
  refine ⟨Y,p,?_⟩
  intro N
  obtain ⟨i,s,late,v⟩ := g N
  obtain ⟨rfl,zero⟩ := h.exitD v
  exact ⟨i,late,v,zero⟩
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {i j n N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freeRun (small : n < cap w A R) (N : ℕ) :
    ∃ i, N ≤ i ∧ 0 < counts w C e i ∧ RunAt w A C e (i+1) n := by
  obtain ⟨x,q⟩ := h.best.oftenC.next (e N)
  have late := q.later
  have := h.late N
  obtain ⟨f,k,base⟩ := h.toBoth.flip.stream q.hit (by omega)
  obtain ⟨j,_,v⟩ := k.realize (n := n+1) (by omega) (by omega) 0
  obtain ⟨c,p⟩ := k.positive (i := j) (by omega)
  have := k.strict.monotone (Nat.zero_le j)
  obtain ⟨i,z,le,eq,_,u⟩ := h.locate (N := N) p.out.toChange.toUntilEnd (by omega)
  have dep : depth w A c (f (j+1)) = n+1 := (tour_tally p).symm.trans v
  refine ⟨i,le,?_,?_⟩
  · unfold counts
    rw [eq]
    exact tour_pos u
  unfold RunAt
  rw [eq]
  exact ⟨_,p.back,dep⟩
lemma oneBefore (small : n+1 < cap w A R) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 1 ∧ RunAt w A C e (i+1) n := by
  obtain ⟨a,b,_,sl,dep⟩ := proper_depth h.best.toLivePair.flip h.ac.line
    (n := n+1) (by omega) small
  obtain ⟨_,_,d⟩ := h.toBoth.flip.direct
  obtain ⟨x,y,late,lt,_,u,v,r,_⟩ := sl.doubled h.best h.actual h.ca h.right d (e N+1)
  have := h.late N
  have := r.later
  have direct : Direct w C A x (y-(R.c-b)) :=
    ⟨r,(h.ready.ca (by omega) r.toUntilEnd).2⟩
  have head : Head w C A x := ⟨_,u.fromA,u.toNextEnd⟩
  obtain ⟨i,le,eq,p⟩ := h.atHead (N := N) r.toUntilEnd (by omega) head
  have tail := h.ready.ac (by omega) v
  refine ⟨i,le,?_,?_⟩
  · unfold counts
    rw [eq,tour_tally p]
    exact depth_one direct h.best.toEndPair
  unfold RunAt
  rw [eq]
  exact ⟨y,tail,((depth_eq h.best.toBestPair.flip tail sl.piece).mpr (by omega)).trans dep⟩
lemma freeLabel (self : counts w C e i = 0) (N : ℕ) :
    ∃ j, N ≤ j ∧ 0 < counts w C e j ∧ spanLabel e (j+1) = spanLabel e i := by
  obtain ⟨n,p⟩ := h.run i
  cases n with
  | zero => exact ((h.run_zero.mp p).ne' self).elim
  | succ n =>
    obtain ⟨j,l,gt,v⟩ := h.freeRun (h.run_bound p) N
    exact ⟨j,l,gt,h.run_label v p⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f u α β : ℤ} {e : ℕ → ℤ} {price Q y D : Seq}
  {i j a q r H J X Y W : ℕ}
def KeyAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq) (Y : ℕ) (s : ℤ) : Prop :=
  ∀ i j, spanLabel e i = Y → price (spanLabel e j) < price Y →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
lemma Turn.spell (t : Turn D price X W Y) :
    ∃ x, Often D x 4 ∧ Cheapest D price x 3 ∧
      x 0 = X ∧ x 1 = W ∧ x 2 = W ∧ x 3 = Y := by
  let x : Seq := fun i => if i = 0 then X else if i = 3 then Y else W
  refine ⟨x,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro N
    obtain ⟨a,late,b,c,d,g⟩ := t.word N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact b
    · exact c
    · exact d
    exact g
  intro v freq
  apply t.least
  intro N
  obtain ⟨a,late,copy,next⟩ := freq N
  exact ⟨a,late,copy 0 (by omega),copy 1 (by omega),copy 2 (by omega),next⟩
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma exit_of_bid (d : Bid w A e (spanLabel e) y a 3 i l p s f B q r)
    (short : X < Q H) (b : y 0 = X)
    (c : y 1 = Q H) (z : y 2 = Q H) (last : y 3 = Y) :
    Exit w A e X (Q H) Y a s := by
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,z,b] at eq
    exact short.ne eq
  subst q
  have left := (d.agree 1 (by omega)).trans c
  have right := (d.agree 2 (by omega)).trans z
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner left
    have hi := h.winner right
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨(d.agree 0 (by omega)).trans b,left,right,(d.agree 3 (by omega)).trans last,fo,cp⟩
lemma lag_unique (fo : ForkAt w A (e i) (e (i+1)) (e a) (e (a+1)) s)
    (win : spanLabel e a = Q H)
    (init : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l) (le : l ≤ s) : l = s := by
  by_cases eq : spanLabel e j = Q H
  · exact forkUnique (h.relocate init rfl (eq.trans win.symm)) fo
  obtain ⟨d,fork⟩ := (h.rank.lower a j).mp (by rw [win]; exact h.higher eq)
  have := forkUnique fo (forkChain init fork)
  omega
lemma key_of_turn (t : Turn (spanLabel e) price X (Q H) Y) (short : X < Q H)
    (eq : ∀ i s, Exit w A e X (Q H) Y i s → s = u) :
    KeyAt w A e price Y u := by
  obtain ⟨x,live,cheap,b,c,z,last⟩ := t.spell
  obtain ⟨n,off⟩ := h.available
  intro i j first better
  obtain ⟨a,l,p,s,f,q,r,_,v⟩ := h.rank.bid h.finite off live cheap
    (i := j) (by rwa [last]) 0
  have t' := h.exit_of_bid v short b c z last
  have lag := h.lag_unique t'.fork t'.two v.initial v.win.pay.shift
  rw [← eq _ _ t',← lag]
  exact h.relocate v.initial (t'.next.trans first.symm) rfl
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H J Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfReceipt (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (fo : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) s)
    (pos : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) (2*(e (i+1)-e i)-s) := by
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,large,gt,eq⟩ := h.freeLabel self n
  have az := (h.count_unique eq).trans self
  have an : spanLabel e (a+1) ≠ J := fun e' => ne (eq.symm.trans e')
  have next := h.unique_next g self ne eq.symm
  have init := h.relocate fo next eq.symm
  obtain ⟨p,t,f,q,r,v⟩ := off (a+2) (by omega) _ _ init
  obtain ⟨rfl,rfl,_⟩ := h.local_step g az an v init.nn
  have hit := v.restoreOne h.actual h.basic rfl rfl
  have back := v.back
  have turn := v.fork
  rw [show a+2-1 = a+1 by omega] at hit back turn
  have lag := forkUnique turn init
  have len := ((h.literal.code _ _).mp eq).1
  have : e (a+1+1) = e (a+2) := rfl
  rw [show 2*p-t = 2*(e (i+1)-e i)-s by omega] at hit
  exact h.switchK (i := a+1) (j := a) hit.swapEnds (by omega) eq (by omega)
end Book

namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma keyR (turn : Turn (spanLabel e) price (Q 1) (Q 2) Y) :
    KeyAt w A e price Y α :=
  h.key_of_turn turn h.shortGap (fun _ _ u => (h.exitD u).1)
lemma shortJ : J < Q 2 := by
  obtain ⟨a,v,_⟩ := h.sample
  have low := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have lt := h.self_short low (j := a+2) (by omega)
  rwa [v.begin_,v.two] at lt
lemma keyD : KeyAt w A e price (Q 1) β := by
  refine h.key_of_turn h.departure.turn h.shortJ ?_
  intro i s v
  exact forkUnique v.fork (h.dw v.next v.two)
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x y p α β : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j t J : ℕ}
lemma half_impossible (g : HardEnd w A) (one : ReturnTo w A a b)
    (two : ReturnTo w A x y) (size : y-x = 2*(b-a))
    (near : b-a-α < A.len) (front : Block w w a x α)
    (back : Tail w w b y (2*(b-a)-α)) : False := by
  have := one.span g
  have := one.later
  have cp : Block w w a x (b-a) := by
    intro k lo hi
    rcases lt_or_ge k α with lt|ge
    · exact front _ lo lt
    have eq := one.hit.same one.start (k-(b-a)) (by omega) (by omega)
    have other := back (k-2*(b-a)) (by omega) (by omega)
    rw [show b+(k-(b-a)) = a+k by omega,
        show a+(k-(b-a)) = b+(k-2*(b-a)) by omega] at eq
    rw [show y+(k-2*(b-a)) = x+k by omega] at other
    exact eq.trans other
  have mid := moveEnd cp one.hit (by omega) (by omega)
  have := two.first _ (by omega) mid
  omega
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma noPenultimate (turn : Turn (spanLabel e) price (Q 1) (Q 2) J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) (end_ : spanLabel e (i+1) = J)
    (pos : 0 < counts w C e j)
    (paid : Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-β)) : False := by
  have rise := (h.selfRise h.departure.greatest z ne).2
  rw [end_] at rise
  have key := h.keyR turn
  have ft := key (i+1) i end_ rise
  have recpt := h.selfReceipt h.departure.greatest z ne ft pos
  have size := recpt.unique paid
  obtain ⟨a,u,_⟩ := h.sample
  have tiny := h.smallCount u.next
  have xd : 0 < counts w C e (a+3) := by omega
  have recD := h.selfReceipt h.departure.greatest z ne ft xd
  have lo := h.prefers (a+3) (i+1) xd (h.isSelf h.departure.greatest end_)
  rw [end_] at lo
  have fd := key (i+1) (a+3) end_ lo
  have gap := h.span
  have len := h.labelSize u.next
  obtain ⟨_,_,_,bound⟩ := h.exactBoundary (i := i) (j := a+3) (by omega)
  have := (bound _ recD.copy).1
  exact half_impossible h.best.left (h.step i) (h.step (a+3))
    (by omega) (by omega) (ft.common.flip.trans fd.common) recD.copy
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Routine (w : Line) (A : Marker) (e : ℕ → ℤ) (price y : Seq)
    (B : ℤ) (t : ℕ) : Prop where
  live : Often (spanLabel e) y (t+1)
  least : Cheapest (spanLabel e) price y t
  localize : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r → q = 1
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma bidAt (v : Routine w A e price y B t) (seen : Present (spanLabel e) X)
    (lo : price X ≤ price (y t)) (ne : y t ≠ X) :
    ∃ a i l p s f r, spanLabel e i = X ∧ Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨j,_,eq⟩ := v.live.present (i := t) (by omega) 0
  obtain ⟨i,_,hit⟩ := seen 0
  have lt : price (spanLabel e i) < price (y t) := by
    rw [hit]
    refine lt_of_le_of_ne lo ?_
    intro same
    exact ne (eq.symm.trans ((h.rank.separates _ _ (by rw [eq,hit,same])).trans hit))
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ := h.rank.bid h.finite off v.live v.least lt 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma endWinner (v : Routine w A e price y B t) (ne : y t ≠ Q H) :
    ∃ a i l p s f r, spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨a,i,l,p,s,f,q,r,_,hit,d⟩ := h.bid v.live v.least ne 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma nextGreatest (g : Greatest (spanLabel e) price J)
    (v : Routine w A e price y B (t+1)) (last : y t = J) : y (t+1) = Q H := by
  by_contra ne
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := h.endWinner v ne
  have lt := d.comparator h.rank
  obtain ⟨u,_,eq⟩ := v.live.present (i := t+1) (by omega) 0
  rw [Nat.add_sub_cancel,last,← eq] at lt
  exact lt.not_ge (g.peak u)
lemma nextShort (v : Routine w A e price y B (t+2))
    (low : y t < Q H) (last : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact low.ne ((d.copies h.literal (k := t) (by omega) (by omega)).trans last)
  have hit := (d.agree (t+1) (by omega)).trans last
  rw [← Nat.add_assoc] at hit
  have high := h.winner hit
  have gt : 0 < counts w C e (a+t+1) := by rw [high]; exact h.pos
  have win := d.win
  rw [← Nat.add_assoc] at win
  have rise := h.partial_one (i := a+t) win gt
  have le := (h.label_le gt (gt.trans rise)).mpr rise.le
  rw [hit,d.agree t (by omega)] at le
  exact low.not_ge le
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma localExit (d : Bid w A e (spanLabel e) y a (t+3) i l p s f B 1 r)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    Exit w A e X (Q H) (y (t+3)) (a+t) s := by
  have x := (d.agree (t+1) (by omega)).trans c
  have u := (d.agree (t+2) (by omega)).trans z
  have last := d.agree (t+3) le_rfl
  have win := d.win
  rw [← Nat.add_assoc] at x u last win
  have zero : r = 0 := by
    by_contra! bad
    have tag := d.tag
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner u
    have := h.partial_one (i := a+t+1) win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := win.completeFrom h.actual h.basic zero (u := a+t) (by omega)
  have fo := win.fork
  rw [show a+t+3-1 = a+t+2 by omega] at fo cp
  exact ⟨(d.agree t (by omega)).trans b,x,u,last,fo,cp⟩
lemma nextTurn (v : Routine w A e price y B (t+3))
    (turn : Turn (spanLabel e) price X (Q H) Y)
    (fixed : ∀ i s Z, Exit w A e X (Q H) Z i s → s = α)
    (key : KeyAt w A e price Y α)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    y (t+3) = Y := by
  by_contra ne
  have up := turn.least (y (t+3)) (by
    intro N
    obtain ⟨a,le,g⟩ := v.live N
    refine ⟨a+t,by omega,(g t (by omega)).trans b,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans c
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans z
    rw [Nat.add_assoc]
    exact g _ (by omega))
  have seen : Present (spanLabel e) Y := by
    intro N
    obtain ⟨a,le,_,_,_,last⟩ := turn.word N
    exact ⟨a+3,by omega,last⟩
  obtain ⟨a,i,l,p,s,f,r,eq,d⟩ := h.bidAt v seen up ne
  have ex := h.localExit d b c z
  have split := fixed _ _ _ ex
  have init := d.initial
  rw [← Nat.add_assoc] at init
  have tie := h.lag_unique ex.fork ex.two init d.win.pay.shift
  have gt := h.higher (i := i) (by
    intro same
    exact h.notTriple turn.word (eq.symm.trans same))
  have alt := key i (a+t+2) eq (by rwa [ex.two,← eq])
  have low := init.low
  rw [tie,split,alt.high] at low
  omega
end Book

namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma nextD (v : Routine w A e price y B (t+3)) (b : y t = J)
    (c : y (t+1) = Q 2) (z : y (t+2) = Q 2) : y (t+3) = Q 1 := by
  refine h.nextTurn v h.departure.turn ?_ h.keyD b c z
  intro i s Z u
  have eq := h.kJ u.begin_ (j := i+2) (by rw [h.winner u.two]; omega)
  have := eq.unique u.restore
  have := h.labelSize u.two
  have : e (i+2+1) = e (i+3) := rfl
  omega
lemma nextR (turn : Turn (spanLabel e) price (Q 1) (Q 2) Y)
    (v : Routine w A e price y B (t+3)) (b : y t = Q 1)
    (c : y (t+1) = Q 2) (z : y (t+2) = Q 2) : y (t+3) = Y :=
  h.nextTurn v turn (fun _ _ _ u => (h.exitD u).1) (h.keyR turn) b c z
lemma afterD (maximal : cap w C S = 2) (v : Routine w A e price y B (t+2))
    (b : y t = Q 2) (c : y (t+1) = Q 1) : y (t+2) = Q 2 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := d.copies h.literal (k := t) (by omega) (by omega)
    exact h.shortGap.ne (c.symm.trans (eq.symm.trans b))
  have gt := (d.agree (t+1) (by omega)).trans c
  have := h.smallCount gt
  have rise := h.partial_target d.win (by rw [show a+(t+2)-1 = a+(t+1) by omega,this]; omega)
  rw [show a+(t+2)-1 = a+(t+1) by omega] at rise
  have := h.count_bound (a+(t+2))
  have eq := h.atCount (i := a+(t+2)) (n := 2) (by omega) (by omega)
  exact ne ((d.agree _ le_rfl).symm.trans eq)
end LowCase
end Alternating

namespace CurlingWheel
open CurlingWords CurlingCycle

structure Plan (b : Seq) (n δ X W D : ℕ) : Prop where
  seed : (n = 0 ∧ δ = 1 ∧ X ≠ W) ∨ (0 < n ∧ δ = 0 ∧ X = D)
  different : D ≠ W
  away : ∀ i, i ≤ n → b i ≠ W ∧ b i ≠ D
  unique : ∀ i j, i ≤ n → j ≤ n → b i = b j → i = j
def phase (n δ i : ℕ) : ℕ :=
  if i < δ+(n+6) then i-δ else
  if i < δ+2*(n+6) then i-(δ+(n+6)) else i-(δ+2*(n+6))
def face (b : Seq) (n W D i : ℕ) : ℕ :=
  if i ≤ n then b i else if i = n+3 then D else W
def wheel (b : Seq) (n δ X W D : ℕ) : Seq := fun i =>
  if i = 0 then X else face b n W D (phase n δ i)
variable {b : Seq} {n δ X W D i j t q r : ℕ}
lemma phase_size (hi : i < δ+3*(n+6)) : phase n δ i < n+6 := by
  unfold phase
  split_ifs <;> omega
lemma phase_at (lo : δ ≤ i) :
    i = δ+phase n δ i ∨ i = δ+(n+6)+phase n δ i ∨
      i = δ+2*(n+6)+phase n δ i := by
  unfold phase
  split_ifs <;> omega
lemma phase_next (lo : δ ≤ i) (hi : i+1 < δ+3*(n+6)) :
    phase n δ (i+1) = phase n δ i + 1 ∨
      (phase n δ i = n+5 ∧ phase n δ (i+1) = 0) := by
  unfold phase
  split_ifs <;> omega
lemma phase_step (lo : δ ≤ i) (hi : i < δ+2*(n+6)) :
    phase n δ (i+(n+6)) = phase n δ i := by
  unfold phase
  split_ifs <;> omega
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma shift : δ ≤ 1 := by have := h.seed; omega
lemma first : wheel b n δ X W D 1 ≠ W := by
  have := h.seed
  have k : phase n δ 1 ≤ n := by unfold phase; split_ifs <;> omega
  rw [wheel,ite_eq_right (by omega),face,ite_eq_left k]
  exact (h.away _ k).1
lemma changed : wheel b n δ X W D 0 ≠ wheel b n δ X W D (n+6) := by
  change X ≠ _
  rw [wheel,ite_eq_right (by omega),face]
  rcases h.seed with ⟨e,d,x⟩|⟨_,d,x⟩
  · rw [show phase n δ (n+6) = 5 by unfold phase; split_ifs <;> omega,
        ite_eq_right (by omega),ite_eq_right (by omega)]
    exact x
  rw [show phase n δ (n+6) = 0 by unfold phase; split_ifs <;> omega,
      ite_eq_left (by omega),x]
  exact (h.away _ (Nat.zero_le n)).2.symm
lemma two : wheel b n δ X W D 0 ≠ wheel b n δ X W D 2 := by
  change X ≠ _
  rw [wheel,ite_eq_right (by omega),face]
  have := h.shift
  rw [show phase n δ 2 = 2-δ by unfold phase; split_ifs <;> omega]
  rcases h.seed with ⟨e,d,x⟩|⟨_,d,x⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact x
  rw [x]
  split_ifs with lo
  · exact (h.away _ lo).2.symm
  · omega
  exact h.different
lemma same_face (_hi : i ≤ n+5) (_hj : j ≤ n+5)
    (ne : face b n W D i ≠ W) (eq : face b n W D i = face b n W D j) : i = j := by
  unfold face at ne eq
  by_cases li : i ≤ n
  · rw [ite_eq_left li] at eq
    split_ifs at eq with lj
    · exact h.unique i j li lj eq
    · exact ((h.away i li).2 eq).elim
    exact ((h.away i li).1 eq).elim
  rw [ite_eq_right li] at ne eq
  have ix : i = n+3 := by
    by_contra bad
    exact ne (ite_eq_right bad)
  rw [ite_eq_left ix] at eq
  split_ifs at eq with lj
  · exact ((h.away j lj).2 eq.symm).elim
  · omega
  exact (h.different eq).elim
lemma atW (hi : i ≤ n+5) (eq : face b n W D i = W) :
    i = n+1 ∨ i = n+2 ∨ i = n+4 ∨ i = n+5 := by
  unfold face at eq
  split_ifs at eq with lo
  · exact ((h.away _ lo).1 eq).elim
  · exact (h.different eq).elim
  omega
end Plan
end CurlingWheel

namespace CurlingWheel
open CurlingWords CurlingCycle
variable {b : Seq} {n δ X W D i j t q r : ℕ}
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma unique_shift (pos : 0 < i) (hi : i+q < 3*(n+6))
    (ne : wheel b n δ X W D i ≠ W)
    (same : wheel b n δ X W D i = wheel b n δ X W D (i+q)) : n+6 ∣ q := by
  unfold wheel at ne same
  rw [ite_eq_right pos.ne'] at ne same
  rw [ite_eq_right (by omega)] at same
  have f : phase n δ i < n+6 := phase_size (by omega)
  have g : phase n δ (i+q) < n+6 := phase_size (by omega)
  have eq := h.same_face (by omega) (by omega) ne same
  have := h.shift
  have := phase_at (n := n) (show δ ≤ i by omega)
  have := phase_at (n := n) (show δ ≤ i+q by omega)
  rcases (show q = 0 ∨ q = n+6 ∨ q = 2*(n+6) by omega) with a|a|a
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩
lemma cannot_run (pos : 0 < i) (hi : i+2 < 3*(n+6))
    (x : wheel b n δ X W D i = W) (y : wheel b n δ X W D (i+1) = W)
    (z : wheel b n δ X W D (i+2) = W) : False := by
  have := h.shift
  have f (k : ℕ) (lo : i ≤ k) (le : k ≤ i+2)
      (eq : wheel b n δ X W D k = W) :
      phase n δ k = n+1 ∨ phase n δ k = n+2 ∨
        phase n δ k = n+4 ∨ phase n δ k = n+5 := by
    rw [wheel,ite_eq_right (by omega)] at eq
    have l : phase n δ k < n+6 := phase_size (by omega)
    exact h.atW (by omega) eq
  have := f i le_rfl (by omega) x
  have := f (i+1) (by omega) (by omega) y
  have := f (i+2) (by omega) le_rfl z
  have := phase_next (n := n) (show δ ≤ i by omega) (by omega)
  have : phase n δ (i+1+1) = phase n δ (i+2) := rfl
  have := phase_next (n := n) (show δ ≤ i+1 by omega) (by omega)
  omega
lemma spelling (stop : t ≤ 3*(n+6)) : Spelling (wheel b n δ X W D) W t (n+6) :=
  ⟨by omega,stop,h.first,h.changed,
    fun _ _ pos hi => h.unique_shift pos (hi.trans_le stop),
    fun _ pos hi => h.cannot_run pos (hi.trans_le stop)⟩
lemma nearEnd (lo : 2*(n+6) ≤ i+1) (hi : i ≤ 2*(n+6))
    (short : i < 2*(n+6)+δ) : wheel b n δ X W D i = W := by
  have := h.shift
  have mid : phase n δ i = n+4 ∨ phase n δ i = n+5 := by
    unfold phase
    split_ifs <;> omega
  rw [wheel,ite_eq_right (by omega),face,ite_eq_right (by omega),ite_eq_right (by omega)]
lemma window (stop : t < δ+3*(n+6)) (test : Test (wheel b n δ X W D) t q r) :
    q = n+6 ∧ 3*q ≤ t+r ∧ wheel b n δ X W D (t-q) = W := by
  have := h.shift
  rcases test.window (h.spelling (by omega)) with ⟨_,_,_,bad⟩|⟨eq,bound⟩
  · exact (h.two bad).elim
  have := test.tag
  exact ⟨eq,by omega,h.nearEnd (by omega) (by omega) (by omega)⟩
lemma repeats (pos : 0 < i) (hi : i < δ+2*(n+6)) :
    wheel b n δ X W D i = wheel b n δ X W D (i+(n+6)) := by
  have := h.shift
  unfold wheel
  rw [ite_eq_right pos.ne',ite_eq_right (by omega),phase_step (by omega) hi]
end Plan
end CurlingWheel

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel

structure Circuit (w : Line) (C : Marker) (e : ℕ → ℤ) (price Q b : Seq)
    (J n δ X : ℕ) : Prop extends Plan b n δ X (Q 2) (Q 1) where
  finish : b n = J
  turn : Turn (spanLabel e) price (Q 1) (Q 2) (b 0)
  path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1)
  self : ∀ i, spanLabel e i = b 0 → counts w C e i = 0
  prior : n = 0 → ∀ i, spanLabel e i = X → counts w C e i = 0 ∧ spanLabel e i ≠ J
  often : Often (spanLabel e) (wheel b n δ X (Q 2) (Q 1)) (δ+n+1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y b : Seq}
  {a i j u n k q r t J δ X : ℕ}
lemma Stream.selfSource (h : Stream w A C R S B M L e)
    (zero : counts w C e u = 0) (pos : 0 < counts w C e j)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Tail w w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) :
    counts w C e j ≤ counts w C e i + 1 := by
  obtain ⟨_,p⟩ := h.zero zero
  obtain ⟨_,v⟩ := h.positive pos
  obtain ⟨_,_,last⟩ := v.endLeg h.ready (h.late (j+1))
  have := sharpSelf p last h.best h.actual h.ca h.right cp
  exact copy_count h.best.toEndPair (h.step j) last fo.common.flip (by omega) fo.bound
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma endOfWheel (maximal : cap w C S = 2)
    (g : Turn (spanLabel e) price (Q 1) (Q 2) J)
    (z : counts w C e u = 0) (ne : spanLabel e u ≠ J) (end_ : spanLabel e (u+1) = J)
    (win : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have two := h.winner win
  have := h.selfSource z (by omega : 0 < counts w C e j) fo cp.copy
  have := h.count_bound i
  have notW := h.literal.different fo
  have one : counts w C e i = 1 := by
    by_contra! bad
    exact notW ((h.atCount (i := i) (n := 2) (by omega) (by omega)).trans win.symm)
  have eq := forkUnique fo (h.dw (h.atCount one (by omega)) win)
  rw [eq,h.labelSize win] at cp
  exact h.noPenultimate g z ne end_ (by omega : 0 < counts w C e j) cp
lemma localWheel (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X)
    (stop : t < δ+3*(n+6)) (prefix_ : ∀ k, k < t → y k = wheel b n δ X (Q 2) (Q 1) k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := v.positive
  have test := v.test h.literal (by omega)
  have obs : CurlingCycle.Test (wheel b n δ X (Q 2) (Q 1)) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← prefix_ k (by omega),← prefix_ (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨size,bound,mid⟩ := c.toPlan.window stop obs
  have := v.tag
  have atW : spanLabel e (a+t-q) = Q 2 := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega),prefix_ _ (by omega),mid]
  have eq := h.winner atW
  have zero : r = 0 := by
    have tag := v.tag
    by_contra! bad'
    have : r = 1 := by omega
    subst r
    have := h.partial_target v.win (by omega)
    have := h.count_bound (a+t)
    omega
  have := c.toPlan.shift
  have empty : n = 0 := by have := c.seed; omega
  have off : δ = 1 := by have := c.seed; omega
  have first : spanLabel e a = X :=
    (v.agree 0 (by omega)).trans (prefix_ 0 (by omega))
  obtain ⟨z,ne⟩ := c.prior empty _ first
  have last : b 0 = J := by rw [← empty]; exact c.finish
  have next : spanLabel e (a+1) = J := by
    rw [v.agree 1 (by omega),prefix_ 1 (by omega),empty,off]
    exact last
  have turn := c.turn
  rw [last] at turn
  exact h.endOfWheel maximal turn z ne next atW v.win.fork
    (v.win.completeFrom h.actual h.basic zero (by omega))
end LowCase
end Alternating

namespace CurlingWheel
open CurlingWords

structure Moves (b y : Seq) (n W D t : ℕ) : Prop where
  self : ∀ k, k < n → 1 ≤ t → y (t-1) = b k → y t = b (k+1)
  last : 1 ≤ t → y (t-1) = b n → y t = W
  jw : 2 ≤ t → y (t-2) = b n → y (t-1) = W → y t = W
  dw : 2 ≤ t → y (t-2) = D → y (t-1) = W → y t = W
  wd : 2 ≤ t → y (t-2) = W → y (t-1) = D → y t = W
  jww : 3 ≤ t → y (t-3) = b n → y (t-2) = W → y (t-1) = W → y t = D
  dww : 3 ≤ t → y (t-3) = D → y (t-2) = W → y (t-1) = W → y t = b 0
variable {b y : Seq} {n δ X W D t : ℕ}
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma look (lo : δ+n+1 ≤ t) (stop : t < δ+3*(n+6))
    (prefix_ : ∀ i, i < t → y i = wheel b n δ X W D i)
    (k j : ℕ) (pos : 0 < k) (past : k < t) (fit : j < n+6)
    (step : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
    y (t-k) = face b n W D j := by
  have := h.shift
  have a := phase_at (n := n) (show δ ≤ t-k by omega)
  have u := phase_at (n := n) (show δ ≤ t by omega)
  have s : phase n δ (t-k) < n+6 := phase_size (by omega)
  rw [prefix_ _ (by omega),wheel,ite_eq_right (by omega),
    show phase n δ (t-k) = j by omega]
lemma read (lo : δ+n+1 ≤ t) (stop : t < δ+3*(n+6))
    (prefix_ : ∀ i, i < t → y i = wheel b n δ X W D i)
    (rule : Moves b y n W D t) : y t = wheel b n δ X W D t := by
  have seed := h.seed
  have large := phase_at (n := n) (show δ ≤ t by omega)
  have size := phase_size stop
  have seen := h.look lo stop prefix_
  have letter (k j : ℕ) (pos : 0 < k) (past : k < t) (small : j ≤ n)
      (hit : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
      y (t-k) = b j := by rw [seen k j pos past (by omega) hit,face,ite_eq_left small]
  have low (k j : ℕ) (pos : 0 < k) (past : k < t)
      (fit : n < j ∧ j < n+6 ∧ j ≠ n+3)
      (hit : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
      y (t-k) = W := by
    rw [seen k j pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_right fit.2.2]
  have middle (k : ℕ) (pos : 0 < k) (past : k < t)
      (hit : n+3+k = phase n δ t ∨ n+3+k = n+6+phase n δ t) :
      y (t-k) = D := by
    rw [seen k (n+3) pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_left rfl]
  rw [wheel,ite_eq_right (by omega),face]
  rcases Nat.eq_zero_or_pos (phase n δ t) with z|p
  · rw [ite_eq_left (by omega),z]
    exact rule.dww (by omega) (middle 3 (by omega) (by omega) (by omega))
      (low 2 (n+4) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+5) (by omega) (by omega) (by omega) (by omega))
  by_cases le : phase n δ t ≤ n
  · rw [ite_eq_left le]
    have step := rule.self (phase n δ t-1) (by omega) (by omega)
      (letter 1 _ (by omega) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel p] at step
  rw [ite_eq_right le]
  by_cases hit : phase n δ t = n+3
  · rw [ite_eq_left hit]
    exact rule.jww (by omega) (letter 3 n (by omega) (by omega) le_rfl (by omega))
      (low 2 (n+1) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+2) (by omega) (by omega) (by omega) (by omega))
  rw [ite_eq_right hit]
  rcases (show phase n δ t = n+1 ∨ phase n δ t = n+2 ∨
      phase n δ t = n+4 ∨ phase n δ t = n+5 by omega) with a|a|a|a
  · exact rule.last (by omega) (letter 1 n (by omega) (by omega) le_rfl (by omega))
  · exact rule.jw (by omega) (letter 2 n (by omega) (by omega) le_rfl (by omega))
      (low 1 (n+1) (by omega) (by omega) (by omega) (by omega))
  · exact rule.wd (by omega) (low 2 (n+2) (by omega) (by omega) (by omega) (by omega))
      (middle 1 (by omega) (by omega) (by omega))
  exact rule.dw (by omega) (middle 2 (by omega) (by omega) (by omega))
    (low 1 (n+4) (by omega) (by omega) (by omega) (by omega))
end Plan
end CurlingWheel

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q y b : Seq} {n t J δ X : ℕ}
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma moves (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X)
    (v : Routine w A e price y B t) : Moves b y n (Q 2) (Q 1) t := by
  have short : b n < Q 2 := by rw [c.finish]; exact h.shortJ
  constructor
  · intro k lt le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel]
    intro eq
    obtain ⟨a,_,copy⟩ := v.live 0
    have atK := c.path k lt (a+j) ((copy j (by omega)).trans eq)
    rw [← copy (j+1) (by omega),← Nat.add_assoc]
    exact atK
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel,c.finish]
    exact h.nextGreatest h.departure.greatest v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact short)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact h.shortGap)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact h.afterD maximal v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
    rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega,c.finish]
    exact h.nextD v
  intro le
  obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
  rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega]
  exact h.nextR c.turn v
lemma wheelLive (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X) :
    Often (spanLabel e) (wheel b n δ X (Q 2) (Q 1)) (δ+3*(n+6)) := by
  obtain ⟨z,live,start,cheap⟩ := c.often.walk h.finite price (k := δ+3*(n+6)) (by omega)
  apply live.change
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro stop
    by_cases small : t < δ+n+1
    · exact start _ small
    have pre : ∀ i, i < t → z i = wheel b n δ X (Q 2) (Q 1) i :=
      fun i lt => ih i lt (by omega)
    have v : Routine w A e price z B t :=
      ⟨live.shortenWord (by omega),cheap t (by omega) stop,
        fun {_ _ _ _ _ _ _ _} d => h.localWheel maximal c stop pre d⟩
    exact c.toPlan.read (by omega) stop pre (h.moves maximal c v)
end LowCase
end Alternating

namespace F1
namespace FourReturns
open EventWidth

inductive Token
  | W | D | N | J
  deriving DecidableEq
open Token
instance : Fintype Token := ⟨{W, D, N, J}, by intro t; cases t <;> simp⟩
end FourReturns
end F1

namespace F3Trace.Four
open F1.FourReturns
open F1.FourReturns.Token
def count : F1.FourReturns.Token → ℕ
  | J => 0
  | D => 1
  | W => 2
  | N => 3
end F3Trace.Four

section
namespace F1Rows
namespace Triple
open F3Trace
open F1.FourReturns.Token
abbrev Letter := F1.FourReturns.Token
def lag (α β : ℤ) (x : Letter) : ℤ := if x = J then α else β
def cut (e : ℕ → ℤ) (x : ℕ → Letter) (α β : ℤ) (i : ℕ) : ℤ :=
  e i + lag α β (x i)
def cost (α β t : ℤ) (x : Letter) := if x = J then t-β else t-α
def origin (e : ℕ → ℤ) (x : ℕ → Letter) (α β t : ℤ) (i : ℕ) : ℤ :=
  e (i+1) - cost α β t (x i)
def paid (x : ℕ → Letter) (i : ℕ) := x i ≠ W

structure Shape (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → Letter)
    (α β k : ℤ) : Prop extends Coding w A e x where
  alphabet : ∀ i, x i ≠ N
  pos : 0 < α
  order : α < β
  suffix : 0 < k ∧ k ≤ α+1
  exampleW : ∃ j, x j = W ∧ w (e j+α-k) = 2 ∧ Tail w w (e j+α) (e j+β) k
  early : ∀ i, x i = W → β+A.len ≤ e (i+1)-e i
  starts : ∀ i, x i = D → w (e i) = 2
  dw : ∀ i j, x i = D → x j = W →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β
  js : ∀ i j, x i = J → x j ≠ J →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α
  span : ∀ i j, x i = D → x j = W → e (i+1)-e i-α = e (j+1)-e j-β
  nested : ∀ i j, x i = D → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (i+1)-e i)
  short : ∀ i j, x i = J → x j = W →
    ¬ Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-α)
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → Letter}
  {i j u a b n q r : ℕ} {B M α β k t s d f l p : ℤ}
lemma lower_at {t : ℕ → ℤ} (h : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (eq : t i = e i+s) : Lower w e t i j := by
  have := h.nn
  exact ⟨by omega,by rw [eq,show e i+s-e i = s by omega]; exact h.common,
    by rw [eq,show e i+s-e i = s by omega]; exact h.low⟩
lemma fork_tail (h : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (g : HardEnd w A) (le : k ≤ s+1) : Tail w w (e i+s) (e j+s) k :=
  h.join.sub (by have := g.pos; omega)
lemma restored_room (h : Coding w A e x)
    (match_ : Restored w (e (i+1)) (e (j+1)) d)
    (le : d ≤ e (j+1)-e j) : d < e (i+1)-e i+A.len := by
  by_contra! bad
  have span := (h.step i).span h.hard
  have step := (h.step i).later
  have := h.hard.pos
  have atI := (h.step i).start.copy match_.copy (by omega) step.le
  have := (h.step j).first _ (by omega) atI
  omega
namespace Shape
variable (h : Shape w A e x α β k)
include h
lemma split (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    (x i = J ∧ x j ≠ J ∧ s = α) ∨ (x i = D ∧ x j = W ∧ s = β) := by
  have neq := h.different f
  by_cases hi : x i = J
  · have nj : x j ≠ J := fun v => neq (hi.trans v.symm)
    exact Or.inl ⟨hi,nj,forkUnique f (h.js _ _ hi nj)⟩
  by_cases hj : x j = J
  · exact (forkOpposite f (h.js _ _ hj hi)).elim
  have ni := h.alphabet i
  have nj := h.alphabet j
  have pair : (x i = W ∧ x j = D) ∨ (x i = D ∧ x j = W) := by
    cases ei : x i <;> cases ej : x j <;> simp [ei,ej] at hi hj ni nj neq ⊢
  rcases pair with ⟨wi,dj⟩|⟨di,wj⟩
  · exact (forkOpposite f (h.dw _ _ dj wi)).elim
  exact Or.inr ⟨di,wj,forkUnique f (h.dw _ _ di wj)⟩
lemma versus (jW : x j = W) (pay : paid x i) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (lag α β (x i)) := by
  have hi := h.alphabet i
  unfold paid at pay
  have ne : x j ≠ J := by simp [jW]
  cases eq : x i with
  | N => exact (hi eq).elim
  | W => exact (pay eq).elim
  | D => exact h.dw _ _ eq jW
  | J => exact h.js _ _ eq ne
lemma decide_at (ne : x i ≠ x j) :
    (paid x i ∧ Lower w e (cut e x α β) i j) ∨
    (paid x j ∧ Lower w e (cut e x α β) j i) := by
  by_cases wi : x i = W
  · have d : paid x j := fun e => ne (wi.trans e.symm)
    exact Or.inr ⟨d,lower_at (h.versus wi d) rfl⟩
  by_cases wj : x j = W
  · exact Or.inl ⟨wi,lower_at (h.versus wj wi) rfl⟩
  by_cases ji : x i = J
  · exact Or.inl ⟨wi,lower_at (h.js i j ji (fun v => ne (ji.trans v.symm)))
      (by simp [cut,lag,ji])⟩
  have jj : x j = J := by
    have ni := h.alphabet i
    have nj := h.alphabet j
    cases ei : x i <;> cases ej : x j <;> simp [ei,ej] at wi wj ni nj ne ji ⊢
  exact Or.inr ⟨wj,lower_at (h.js j i jj ji) (by simp [cut,lag,jj])⟩
lemma at_sample (wj : x j = W) (same : Tail w w (e j+α) (e j+β) k)
    (pay : paid x i) : Tail w w (e j+α) (cut e x α β i) k := by
  have le := h.suffix.2
  have ord := h.order
  have enough : k ≤ lag α β (x i)+1 := by unfold lag; split <;> omega
  have tail := fork_tail (h.versus wj pay) h.hard enough
  unfold cut
  by_cases ji : x i = J
  · simpa only [lag,ite_eq_left ji] using tail.flip
  have eq : lag α β (x i) = β := ite_eq_right ji
  rw [eq] at tail ⊢
  exact same.trans tail.flip
lemma common (pa : paid x a) (pb : paid x b) :
    ∃ d, 0 < d ∧ w (cut e x α β a-d) = 2 ∧
      Tail w w (cut e x α β a) (cut e x α β b) d := by
  obtain ⟨j,wj,low,same⟩ := h.exampleW
  have left := h.at_sample wj same pa
  have right := h.at_sample wj same pb
  refine ⟨k,h.suffix.1,?_,left.flip.trans right⟩
  have eq := left (-k) le_rfl (by have := h.suffix.1; omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,low] at eq
  exact eq.symm
lemma ordered (hi : paid x i) (lt : i < j) : cut e x α β i < cut e x α β j := by
  obtain ⟨u,wu,_⟩ := h.exampleW
  have upper := (h.versus wu hi).bound
  have next := h.strict.monotone (show i+1 ≤ j by omega)
  have := h.pos
  have := h.order
  unfold cut
  have : 0 ≤ lag α β (x j) := by unfold lag; split <;> omega
  omega
end Shape
end Triple
end F1Rows
end

section
namespace F1Rows
namespace Triple
namespace Shape
open F3Trace
open F1.FourReturns.Token
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → Letter}
  {i j u a b n q r m : ℕ} {B M α β k s d f l p : ℤ}
  (h : Shape w A e x α β k)
include h
lemma complete (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    s = lag α β (x i) ∧ 0 < s ∧ s+A.len ≤ e (j+1)-e j := by
  have pa := h.pos
  have lt := h.order
  rcases h.split fork with ⟨ji,ne,rfl⟩|⟨di,wj,rfl⟩
  · refine ⟨by simp [lag,ji],pa,?_⟩
    by_cases wj : x j = W
    · have := h.early _ wj
      omega
    have nj := h.alphabet j
    have dj : x j = D := by cases ej : x j <;> simp [ej] at nj ne wj ⊢
    obtain ⟨v,wv,_⟩ := h.exampleW
    have := h.early v wv
    have := h.span j v dj wv
    omega
  exact ⟨by simp [lag,di],by omega,h.early j wj⟩
lemma too_long (hit : Restored w (e (u+1)) (e (j+1)) d)
    (du : x u = D) (wj : x j = W) (shorter : d < e (u+1)-e u) : False := by
  have overlap := h.nested u j du wj
  have low : w (e (j+1)-(e (u+1)-e u)) = 2 := by
    rw [sub_eq_add_neg,← overlap _ le_rfl (by have := (h.step u).later; omega),
       show e (u+1)+ -(e (u+1)-e u) = e u by omega]
    exact h.starts _ du
  exact hit.maximal _ shorter overlap low
lemma key (wm : x m = W)
    (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (hit : Restored w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) :
    paid x u ∧ cost α β (e (m+1)-e m) (x u) = e (j+1)-e j-s := by
  have nu := h.alphabet u
  have pos := (h.complete fork).2.1
  have ne := h.extended hit (by omega)
  rcases h.split fork with ⟨_,nj,rfl⟩|⟨_,wj,rfl⟩
  · by_cases wj : x j = W
    · have size := ((h.code j m).mp (wj.trans wm.symm)).1
      have noJ : x u ≠ J := fun ju => h.short _ _ ju wj hit.copy
      have du : x u = D := by
        cases eu : x u <;> simp [eu,wj] at nu ne noJ ⊢
      exact ⟨by simp [paid,du],by simp only [cost,du]; simp [size]⟩
    have dj : x j = D := by
      have := h.alphabet j
      cases ej : x j <;> simp [ej] at nj wj this ⊢
    have noW : x u ≠ W := by
      intro wu
      refine hit.maximal _ (show e (j+1)-e j-s < e (j+1)-e j by omega)
        (h.nested j u dj wu).flip ?_
      rw [show e (j+1)-(e (j+1)-e j) = e j by omega]
      exact h.starts _ dj
    have ju : x u = J := by
      cases eu : x u <;> simp [eu,dj] at nu ne noW ⊢
    exact ⟨by simp [paid,ju],by simpa [cost,ju] using (h.span j m dj wm).symm⟩
  have noD : x u ≠ D := by
    intro du
    have := h.span u j du wj
    have := h.pos
    exact h.too_long hit du wj (by omega)
  have ju : x u = J := by
    cases eu : x u <;> simp [eu,wj] at nu ne noD ⊢
  have size := ((h.code j m).mp (wj.trans wm.symm)).1
  exact ⟨by simp [paid,ju],by simp [cost,ju,size]⟩
lemma bill (v : Actual w B M) (start : 4*B ≤ e 0) (wm : x m = W)
    (win : F3Trace.Window w A e n l p s f B q r) :
    ∃ u, Receipt w e (cut e x α β) (origin e x α β (e (m+1)-e m)) (paid x) B n u := by
  have bound := v.bp
  have ff := win.fork
  obtain ⟨offset,positive,enough⟩ := h.complete ff
  have full : r = 0 := by
    have := win.next
    have := win.back
    rcases win.clip with ok|bad
    · exact ok.1
    omega
  have fits := win.fits
  let u := n-3*q
  have total : n = u+3*q := by dsimp [u]; omega
  have restored := win.completeFrom v (by omega) full total
  obtain ⟨charged,costEq⟩ := h.key wm ff restored
  have source := win.complete full
  rw [show n+1-3*q = u+1 by omega,win.next] at source
  have prior := win.back
  have atCut : cut e x α β n = e n+s := by unfold cut; rw [offset]
  have atSource : cut e x α β n-3*p = origin e x α β (e (m+1)-e m) u := by
    unfold origin
    rw [costEq,atCut]
    omega
  have late := win.late
  refine ⟨u,by omega,charged,?_,p,by rw [atCut]; exact win.pay.endpoint,
    by rw [atCut]; omega,atSource⟩
  by_cases zero : u = 0
  · rw [← atSource,atCut,zero,Nat.zero_sub]
    exact late.le
  have room := restored_room h.toCoding restored (by omega)
  have prev := (h.step (u-1)).span h.hard
  rw [show u-1+1 = u by omega] at prev
  unfold origin
  rw [costEq]
  omega

theorem impossible (v : Actual w B M) (start : 4*B ≤ e 0) : False := by
  obtain ⟨n,offers⟩ := h.toTrace.offers v h.hard start
  obtain ⟨m,wm,_⟩ := h.exampleW
  have bp := v.bp
  have base : B ≤ e 0 := by omega
  suffices result : Charges w e (cut e x α β) (origin e x α β (e (m+1)-e m))
      x (paid x) B n from result.impossible v
  refine ⟨h.strict,base,fun i j => (h.code i j).mp,
    fun u _ q => h.noCube v base u q,?_,?_,?_,?_⟩
  · intro a ha pa
    obtain ⟨p,s,f,q,r,win⟩ := offers a ha m _ (h.versus wm pa)
    exact h.bill v start wm win
  · intro a b _ _ _ ne
    exact h.decide_at ne
  · intro a b _ _ pa pb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact (ne_of_lt (h.ordered pa lt) eq).elim
    · exact same
    exact (ne_of_lt (h.ordered pb gt) eq.symm).elim
  intro a b _ _ _ pa pb _ _
  exact h.common pa pb
end Shape
end Triple
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
def shade (n : ℕ) : F1.FourReturns.Token :=
  if n = 0 then .J else if n = 1 then .D else if n = 2 then .W else .N
lemma shade_zero : shade n = .J ↔ n = 0 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_one : shade n = .D ↔ n = 1 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_two : shade n = .W ↔ n = 2 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_many : shade n = .N ↔ 2 < n := by
  unfold shade
  split_ifs <;> simp <;> omega
lemma shade_count (le : n ≤ 3) : F3Trace.Four.count (shade n) = n := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl
def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma codeSmall (sole : Sole w C e J) (small : cap w C S ≤ 3) :
    Coding w A e (fun i => shade (counts w C e i)) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  constructor
  · intro eq
    have same := congrArg F3Trace.Four.count eq
    change F3Trace.Four.count (shade (counts w C e i)) =
      F3Trace.Four.count (shade (counts w C e j)) at same
    rw [shade_count ((h.count_bound i).trans small),
        shade_count ((h.count_bound j).trans small)] at same
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact (sole i zero).trans (sole j (same.symm.trans zero)).symm
    exact (h.names i pos).trans (h.atCount same.symm pos).symm
  exact fun eq => congrArg shade (h.count_unique eq)
lemma fromJ (sole : Sole w C e J) (pair : Pair (spanLabel e) (Q 1) (Q 2))
    (zero : counts w C e i = 0) (pos : 0 < counts w C e j) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α := by
  obtain ⟨Y,_,v⟩ := h.viaD pair
  obtain ⟨a,_,v,first⟩ := v 0
  obtain ⟨c,x⟩ := h.positive pos
  obtain ⟨z,y⟩ := h.positive (i := a+2) (by have := h.winner v.two; omega)
  have f := h.relocate v.fork ((sole _ first).trans (sole _ zero).symm)
    (show spanLabel e (a+2) = spanLabel e (a+2) from rfl)
  have cp := direct_copy h.best.toBestPair y.out x.out
  have := (h.location x).2
  have := (h.location y).2
  have := x.back.1.later
  refine ⟨h.step i,h.step j,f.nn,f.bound,by omega, f.common.trans (cp.sub (by omega)),
    f.high,?_⟩
  exact (cp α f.nn (by omega)).symm.trans f.low
lemma tooShort (sj : spanLabel e i = J) (wj : spanLabel e j = Q 2) :
    ¬ Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-α) := by
  intro cp
  have := h.winner wj
  have k := h.kJ sj (j := j) (by omega)
  obtain ⟨_,v,_⟩ := h.sample
  have low := (h.kD v.next (j := j) (by omega)).low
  have len := h.labelSize wj
  rw [len] at cp
  exact k.maximal _ (by have := h.beta; omega) cp low
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J : ℕ}
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma atW (u : shade (counts w C e i) = .W) : spanLabel e i = Q 2 :=
  h.atCount (shade_two.mp u) (by omega)
lemma atD (d : shade (counts w C e i) = .D) : spanLabel e i = Q 1 :=
  h.atCount (shade_one.mp d) (by omega)
lemma earlyAt (u : shade (counts w C e i) = .W) : β+A.len ≤ e (i+1)-e i := by
  rw [h.labelSize (h.atW u)]
  exact h.early.le
lemma forkAtDW (d : shade (counts w C e i) = .D) (u : shade (counts w C e j) = .W) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β :=
  h.dw (h.atD d) (h.atW u)
lemma triple (sole : Sole w C e J) (maximal : cap w C S = 2) :
    ∃ k, Triple.Shape w A e (fun i => shade (counts w C e i)) α β k := by
  obtain ⟨a,v,_,k,pos,le,low,cp⟩ := h.sample
  have pair := h.follows_one rfl maximal
  refine ⟨k,h.codeSmall sole (by omega),?_,h.alpha,h.beta,⟨pos,le⟩,
    ⟨a+2,shade_two.mpr (h.winner v.two),low,cp⟩,fun _ => h.earlyAt,?_,
    fun _ _ => h.forkAtDW,?_,?_,?_,?_⟩
  · intro i eq
    have := shade_many.mp eq
    have := h.count_bound i
    omega
  · intro i d
    exact h.lowTour (by rw [shade_one.mp d]; omega)
  · intro i j x ne
    exact h.fromJ sole pair (shade_zero.mp x) (Nat.pos_of_ne_zero (fun z => ne (shade_zero.mpr z)))
  · intro i j d u
    rw [h.labelSize (h.atD d),h.labelSize (h.atW u)]
    exact h.span
  · intro i j d u
    exact h.higherTail (by rw [shade_one.mp d,shade_two.mp u]; omega)
  intro i j x u
  exact h.tooShort (sole i (shade_zero.mp x)) (h.atW u)

theorem noSingle (sole : Sole w C e J) (maximal : cap w C S = 2) : False := by
  obtain ⟨_,u⟩ := h.triple sole maximal
  exact u.impossible h.actual (h.base.trans h.initial)
lemma second_self (maximal : cap w C S = 2) :
    ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J := by
  by_contra! bad
  exact h.noSingle bad maximal
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i q n H J δ X : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma allLow (g : Greatest (spanLabel e) price J)
    (v : ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J) (i : ℕ) : w (e i) = 2 := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · by_cases last : spanLabel e i = J
    · obtain ⟨k,self,ne⟩ := v
      exact h.topLow g self ne last
    exact (h.low_step g z last).1
  exact h.lowTour pos
lemma orderBan (low : ∀ i, w (e i) = 2) (pos : 0 < q)
    (gt : counts w C e (a+q) < counts w C e a)
    (path : Trail (spanLabel e) a q) : False := by
  have cp := (h.higherTail gt).flip
  have left := (h.step (a+q)).later
  have enough := fitsOfLow h.actual cp (by omega)
    (by rw [show e (a+q+1)-(e (a+q+1)-e (a+q)) = e (a+q) by omega]; exact low _)
  have bad := h.literal.force h.actual h.basic (s := 0) (by omega) pos path
    (by rwa [sub_zero]) (by intro t lo hi; omega) (by rwa [sub_zero])
  rw [add_zero,low] at bad
  omega
end Book

namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma wheelBan (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X) : False := by
  obtain ⟨a,_,copy⟩ := h.wheelLive maximal c 0
  let q := n+6
  have size : q = n+6 := rfl
  have eq (i : ℕ) (lo : 0 < i) (hi : i < δ+2*q) :
      spanLabel e (a+i) = spanLabel e (a+i+q) := by
    rw [Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
    exact c.toPlan.repeats lo (by omega)
  rcases c.seed with ⟨_,off,_⟩|⟨_,off,head⟩
  · apply h.literal.noCube h.actual h.basic (a+1) q (by omega)
    intro i hi
    rw [Nat.add_assoc]
    exact eq (1+i) (by omega) (by omega)
  have path : Trail (spanLabel e) a q := by
    intro i lo hi
    have tie := eq (i-a) (by omega) (by omega)
    rwa [show a+(i-a) = i by omega] at tie
  have one : spanLabel e a = Q 1 := (copy 0 (by omega)).trans head
  have self : spanLabel e (a+q) = b 0 := by
    rw [copy _ (by omega),wheel,ite_eq_right (by omega),face,
      show phase n δ q = 0 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
  have := h.smallCount one
  have := c.self _ self
  exact h.orderBan (h.allLow h.departure.greatest (h.second_self maximal))
    (by omega) (by omega) path
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i j k n H J : ℕ}
lemma Rise.before (u : Rise w A C e price J i n) (lt : j < k) (le : k ≤ n) :
    price (spanLabel e (i+j)) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := u.inc k (by omega)
    rcases lt_or_eq_of_le (show j ≤ k by omega) with l|r
    · exact (ih l (by omega)).trans step
    subst j
    exact step
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma penultimate (g : Greatest (spanLabel e) price J)
    (v : ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J) :
    ∃ j, counts w C e j = 0 ∧ spanLabel e j ≠ J ∧ spanLabel e (j+1) = J := by
  obtain ⟨i,self,ne⟩ := v
  obtain ⟨n,x⟩ := h.block g self
  have pos : 0 < n := by
    by_contra! bad
    have := x.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  have last : spanLabel e (i+(n-1)+1) = J := by
    rw [show i+(n-1)+1 = i+n by omega,x.last]
  have lt := x.inc (n-1) (by omega)
  rw [last] at lt
  exact ⟨_,x.self (n-1) (by omega),fun eq => lt.ne (congrArg price eq),last⟩
lemma enterBlock (x : Rise w A C e price J i n) (N : ℕ) :
    ∃ j, N ≤ j ∧ spanLabel e j = Q 1 ∧
      ∀ k, 0 < k → k ≤ n → spanLabel e (j+k) = spanLabel e (i+k) := by
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨j,l,one,u⟩ := h.oneBefore (h.run_bound p.run) N
  refine ⟨j,l,h.atCount one (by omega),?_⟩
  intro k lo hi
  have past := h.run_tail p.run (k := k) (by omega)
  have future := h.run_tail u (k := k-1) (by omega)
  rw [show j+1+(k-1) = j+k by omega,show n-(k-1) = n-k+1 by omega] at future
  rw [show n+1-k = n-k+1 by omega] at past
  exact (h.run_label future past).trans (p.copy k hi)
lemma repeatPenultimate (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (last : spanLabel e (i+1) = J) :
    Pair (spanLabel e) (spanLabel e i) J := by
  have v := h.repeat_self (i := i) (n := 2) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with z|p
    · subst j
      exact self
    rw [show j = 1 by omega]
    exact h.isSelf g last)
  intro N
  obtain ⟨j,le,eq⟩ := v N
  exact ⟨j,le,eq 0 (by omega),(eq 1 (by omega)).trans last⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j k n J δ X : ℕ}
def blockWord (e : ℕ → ℤ) (i : ℕ) : Seq := fun k => spanLabel e (i+k)
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma fill (x : Rise w A C e price J i n)
    (turn : Turn (spanLabel e) price (Q 1) (Q 2) (spanLabel e i))
    (seed : (n = 0 ∧ δ = 1 ∧ X ≠ Q 2) ∨ (0 < n ∧ δ = 0 ∧ X = Q 1))
    (prior : n = 0 → ∀ j, spanLabel e j = X → counts w C e j = 0 ∧ spanLabel e j ≠ J)
    (often : Often (spanLabel e) (wheel (blockWord e i) n δ X (Q 2) (Q 1)) (δ+n+1)) :
    Circuit w C e price Q (blockWord e i) J n δ X := by
  refine ⟨⟨seed,h.shortGap.ne,?_,?_⟩,x.last,turn,?_,?_,prior,often⟩
  · intro k hk
    have := x.self k hk
    change spanLabel e (i+k) ≠ Q 2 ∧ spanLabel e (i+k) ≠ Q 1
    exact ⟨fun eq => by have := h.winner eq; omega,
      fun eq => by have := h.smallCount eq; omega⟩
  · intro a b ha hb same
    change spanLabel e (i+a) = spanLabel e (i+b) at same
    rcases lt_trichotomy a b with lt|eq|gt
    · exact ((x.before lt hb).ne (congrArg price same)).elim
    · exact eq
    exact ((x.before gt ha).ne (congrArg price same.symm)).elim
  · intro k lt j eq
    have ne : spanLabel e (i+k) ≠ J :=
      fun bad => (x.before lt le_rfl).ne (congrArg price (bad.trans x.last.symm))
    exact (h.unique_next h.departure.greatest (x.self k lt.le) ne eq.symm).symm
  intro j eq
  exact (h.count_unique eq).trans (x.self 0 (by omega))
lemma circuit (maximal : cap w C S = 2) :
    ∃ b n δ X, Circuit w C e price Q b J n δ X := by
  have g := h.departure.greatest
  obtain ⟨Y,t,o⟩ := h.viaD (h.follows_one rfl maximal)
  obtain ⟨a,_,v,self⟩ := o 0
  obtain ⟨n,x⟩ := h.block g self
  rw [← v.next] at t
  rcases Nat.eq_zero_or_pos n with zero|pos
  · subst n
    obtain ⟨j,z,ne,last⟩ := h.penultimate g (h.second_self maximal)
    have diff : spanLabel e j ≠ Q 2 := fun eq => by have := h.winner eq; omega
    refine ⟨_,_,1,spanLabel e j,h.fill x t (Or.inl ⟨rfl,rfl,diff⟩) ?_ ?_⟩
    · intro _ k eq
      exact ⟨(h.count_unique eq).trans z,fun bad => ne (eq.symm.trans bad)⟩
    intro N
    obtain ⟨k,le,first,next⟩ := h.repeatPenultimate g z last N
    refine ⟨k,le,?_⟩
    intro r hr
    rcases Nat.eq_zero_or_pos r with eq|gt
    · subst r
      exact first
    rw [show r = 1 by omega]
    exact next.trans x.last.symm
  refine ⟨_,_,0,Q 1,h.fill x t (Or.inr ⟨pos,rfl,rfl⟩) (by intros; omega) ?_⟩
  intro N
  obtain ⟨j,le,first,rest⟩ := h.enterBlock x N
  refine ⟨j,le,?_⟩
  intro k hk
  rcases Nat.eq_zero_or_pos k with eq|gt
  · subst k
    exact first
  rw [wheel,ite_eq_right gt.ne',face,show phase n 0 k = k by unfold phase; split_ifs <;> omega,
      ite_eq_left (by omega)]
  exact rest k gt (by omega)

theorem notTop : 2 < cap w C S := by
  have := h.valid
  by_contra! bad
  have eq : cap w C S = 2 := by omega
  obtain ⟨_,_,_,_,c⟩ := h.circuit eq
  exact h.wheelBan eq c
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d b y α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma Stream.reopen (h : Stream w A C R S B M L e) (u : LiveSpan w C A c b) :
    ∃ i z, counts w C e i = depth w C c b ∧
      Tour w A C (e i) (e (i+1)) z ∧ e (i+1)-z = b-c ∧
      Block w w z c (b-c) := by
  obtain ⟨i,_,eq⟩ := h.realize (depth_pos u) (h.upper u) 0
  obtain ⟨z,v⟩ := h.positive (i := i) (by rw [eq]; exact depth_pos u)
  have tie := (tour_tally v).symm.trans eq
  have len := (depth_eq h.best.toBestPair v.back u).mp tie
  have cp := h.best.toBestPair.flip.chain u v.back len.ge
  have := h.best.right.pos
  refine ⟨i,z,eq,v,len,?_⟩
  apply Tail.block
  rw [show c+(b-c) = b by omega,show z+(b-c) = e (i+1) by omega]
  exact cp.flip.sub (by omega)
lemma Book.minimal_suffix (h : Book w A C R S B M L e price Q H)
    (u : LiveSpan w C A c b) (v : LiveSpan w C A d y)
    (best : depth w C c b = H) (nn : 0 ≤ α) (hi : c+α < b) (lo : d+α < y)
    (cp : Block w w c d α) (high : w (c+α) = 3) (low : w (d+α) = 2) : False := by
  obtain ⟨i,x,eq,p,len,f⟩ := h.reopen u
  obtain ⟨j,z,_,q,size,g⟩ := h.reopen v
  have direct := direct_copy h.best.toBestPair p.out q.out
  have same := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have label := h.atCount (eq.trans best) h.pos
  apply h.cheapest label (h.step j) (h.strict.monotone (Nat.zero_le _))
    (s := x-e i+α)
  refine ⟨h.step i,h.step j,by omega,by omega,by omega,?_,?_,?_⟩
  · intro k left right
    rcases lt_or_ge k (x-e i) with lt|ge
    · exact direct _ left lt
    rw [show e i+k = x+(k-(x-e i)) by omega,
        show e j+k = z+(k-(x-e i)) by omega]
    exact (f _ (by omega) (by omega)).trans
      ((cp _ (by omega) (by omega)).trans (g _ (by omega) (by omega)).symm)
  · rw [show e i+(x-e i+α) = x+α by omega]
    exact (f _ nn (by omega)).trans high
  rw [show e j+(x-e i+α) = z+α by omega]
  exact (g _ nn (by omega)).trans low
lemma Book.cannot_pass (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) d)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β)
    (hit : C.ends w b) (start : c ≤ b)
    (best : depth w C b (e (i+1)) = H) : e i+β < b := by
  by_contra! le
  have := (p.len h.best.toEndPair).1
  have later := p.out.later
  have end_ := fo.bound
  have past := fo.before
  have atD := moveEnd fo.common hit (by omega) le
  have next := q.out.first _ (by omega) atD
  have u := span_inside p.back start (by omega) hit
  have v := span_inside q.back next (by omega) atD
  apply h.minimal_suffix u v best (α := e i+β-b) (by omega) (by omega) (by omega)
  · intro t tl tr
    rw [show b+t = e i+(b-e i+t) by omega,show e j+(b-e i)+t = e j+(b-e i+t) by omega]
    exact fo.common _ (by omega) (by omega)
  · rw [show b+(e i+β-b) = e i+β by omega]
    exact fo.high
  rw [show e j+(b-e i)+(e i+β-b) = e j+β by omega]
  exact fo.low
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H J k : ℕ}
lemma twoParts (w : Line) (C : Marker) (left : a < c) (right : c ≤ b) :
    tally w C a (c-1) + depth w C c b ≤ tally w C a b := by
  classical
  have sub : spots w C (c-1) b ⊆ spots w C a b := by
    intro k hk
    obtain ⟨l,hit⟩ := spot.mp hk
    exact spot.mpr ⟨by omega,hit⟩
  have bound : (spots w C a (c-1)).card ≤
      (spots w C a b \ spots w C (c-1) b).card := by
    apply Finset.card_le_card_of_injOn (fun k => k+(b-(c-1)).toNat)
    · intro k hk
      obtain ⟨lo,hit⟩ := spot.mp hk
      change k+(b-(c-1)).toNat ∈ spots w C a b \ spots w C (c-1) b
      rw [Finset.mem_sdiff,spot,spot,
        show b-↑(k+(b-(c-1)).toNat) = c-1-k by omega]
      exact ⟨⟨lo,hit⟩,fun g => by have := g.1; omega⟩
    exact fun _ _ _ _ eq => Nat.add_right_cancel eq
  unfold depth tally
  have := Finset.card_sdiff_add_card_eq_card sub
  omega
lemma Book.twice (h : Book w A C R S B M L e price Q H)
    (g : Greatest (spanLabel e) price J) (v : Exit w A e J (Q H) (Q k) i s)
    (high : H < k) (le : k ≤ cap w C S) : 2*H ≤ k+1 := by
  have lo := h.winner v.two
  have hi := h.identifies (h.pos.trans high) le v.next
  obtain ⟨d,u⟩ := h.positive (i := i+2) (by rw [lo]; exact h.pos)
  obtain ⟨c,p⟩ := h.positive (i := i+3) (by omega)
  obtain ⟨t,dt,last⟩ := u.endLeg h.ready (h.late _)
  have lag := (h.last_lag g v last).1
  have size := (u.len h.best.toEndPair).1
  have dep : H < depth w C c (e (i+3+1)) := by
    rw [← tour_tally p]
    exact lt_of_lt_of_eq high hi.symm
  obtain ⟨a,b,before,cut,level⟩ := proper_depth h.best.toLivePair p.back h.pos dep
  have cb := before.trans cut.next.later.le
  have limit := h.cannot_pass p u v.fork cut.next.hit cb level
  have pr := copy_count h.best.toEndPair (h.step (i+2)) last
    (v.fork.common.flip.sub (show t-C.len-e (i+2) ≤ s by omega))
    (by omega) (y := b-1) (by omega)
  have split := twoParts w C (a := e (i+3)) (b := e (i+3+1)) (c := b)
    (p.out.later.trans_le cb) cut.internal.le
  unfold counts at lo hi
  omega

theorem Book.topRoom (h : Book w A C R S B M L e price Q H)
    (v : BreakAt w A e price Q J H (cap w C S)) (high : H < cap w C S) :
    2*H ≤ cap w C S+1 := by
  obtain ⟨_,_,_,ex⟩ := v.live 0
  exact h.twice v.greatest ex high le_rfl
end Alternating

namespace Alternating
open F1Rows F1Rows.Projection F3Trace CurlingWords

structure Interior (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Book w A C R S B M L e price Q H where
  sw : Switches w A C
  pref : Preferred w C A (cap w C S) H
  two : 2 ≤ H
  high : H < cap w C S
  peak : Greatest (spanLabel e) price J

def InteriorSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop :=
  (BookSpec w A C R S B M L e price Q H) ∧
  (SwitchesSpec w A C) ∧
  (PreferredSpec w C A (cap w C S) H) ∧
  (2 ≤ H) ∧
  (H < cap w C S) ∧
  (GreatestSpec (spanLabel e) price J)

lemma Interior.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) :
    Interior w A C R S B M L e price Q H J ↔ InteriorSpec w A C R S B M L e price Q H J := by
  unfold InteriorSpec
  simp only [← Book.iff_spec, ← Switches.iff_spec, ← Preferred.iff_spec, ← Greatest.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

structure UpperCase (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Interior w A C R S B M L e price Q H J where
  top : BreakAt w A e price Q J H (cap w C S)
  room : 2*H ≤ cap w C S+1

def UpperCaseSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop :=
  (InteriorSpec w A C R S B M L e price Q H J) ∧
  (BreakAtSpec w A e price Q J H (cap w C S)) ∧
  (2*H ≤ cap w C S+1)

lemma UpperCase.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) :
    UpperCase w A C R S B M L e price Q H J ↔ UpperCaseSpec w A C R S B M L e price Q H J := by
  unfold UpperCaseSpec
  simp only [← Interior.iff_spec, ← BreakAt.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q : Seq} {H J k d : ℕ}

theorem Both.interior (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) :
    ∃ e price Q J,
      (∃ α β, Interior w A C R S B M L e price Q 2 J ∧
        LowCase w A C R S B M L e price Q J α β) ∨
      ∃ H, UpperCase w A C R S B M L e price Q H J := by
  obtain ⟨H,two,pref,f,p,U,b⟩ := h.one_side sw other
  obtain ⟨j,alt⟩ := b.branches two
  refine ⟨f,p,U,j,?_⟩
  rcases alt with ⟨rfl,g⟩|⟨lt,g⟩
  · obtain ⟨α,β,u⟩ := b.low_case g
    exact Or.inl ⟨α,β,⟨b,sw,pref,two,u.notTop,g.greatest⟩,u⟩
  exact Or.inr ⟨H,⟨b,sw,pref,two,lt,g.greatest⟩,g,b.topRoom g lt⟩
end Alternating

/-- At least one of the two directions prefers to switch markers. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ ∨ F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩

/-- The upper exit in the asymmetric case is impossible. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (price Q : ℕ → ℕ) (h j : ℕ),
    Alternating.UpperCaseSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q h j → False

/-- The low exit in the asymmetric case is impossible. -/
def H3 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (price Q : ℕ → ℕ) (j : ℕ) (α β : ℤ),
    Alternating.InteriorSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q 2 j →
    Alternating.LowCaseSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q j α β → False

/-- The two directions cannot both prefer to switch markers. -/
def H4 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ →
    F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩ → False

theorem forbid_single (upper : H2) (lower : H3)
    (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (path : Alternating.Both w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L)
    (sw : F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩)
    (other : ¬ F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩) : False := by
  obtain ⟨e,price,Q,j,out⟩ := path.interior
    ((F1Rows.Projection.Switches.iff_spec w _ _).mpr sw)
    (mt (F1Rows.Projection.Switches.iff_spec w _ _).mp other)
  rcases out with ⟨α,β,inside,low⟩|⟨i,high⟩
  · exact lower w B M a k c l x y u v L e price Q j α β
      ((Alternating.Interior.iff_spec w _ _ _ _ B M L e price Q 2 j).mp inside)
      ((Alternating.LowCase.iff_spec w _ _ _ _ B M L e price Q j α β).mp low)
  exact upper w B M a k c l x y u v L e price Q i j
    ((Alternating.UpperCase.iff_spec w _ _ _ _ B M L e price Q i j).mp high)

theorem assemble (switchCase : H1) (upper : H2) (lower : H3) (clash : H4) :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    RowInside w k x y → RowInside w l u v → False := by
  intro w B M a k c l x y u v orbit best ac ca left right
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have act : Actual w B M := actual_spec.mpr orbit
  have g : StrongPair w A C := strongPair_spec.mpr best
  have p : LiveRow w A C R := liveRow_spec.mpr ⟨rfl,rfl,ac⟩
  have q : LiveRow w C A S := liveRow_spec.mpr ⟨rfl,rfl,ca⟩
  obtain ⟨L,h⟩ := Alternating.setup act g p q left right
  have path := (Alternating.Both.iff_spec w A C R S B M L).mp h
  rcases switchCase w B M a k c l x y u v L path with first|second
  · by_cases reverse : F1Rows.Projection.SwitchesSpec w C A
    · exact clash w B M a k c l x y u v L path first reverse
    exact forbid_single upper lower w B M a k c l x y u v L h first reverse
  by_cases forward : F1Rows.Projection.SwitchesSpec w A C
  · exact clash w B M a k c l x y u v L path forward second
  exact forbid_single upper lower w B M c l a k u v x y L h.flip second forward

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3.H2 := by
  exact assemble

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
