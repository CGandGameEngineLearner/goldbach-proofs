import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540590
import Conjectures.ArxivProblems.CurlingTermination.Part353902
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354059, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H3
namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j n r u : ℕ}

structure Ascent (D : ℕ → ℕ) (i n : ℕ) : Prop where
  pos : 0 < n
  high : D (i + 1 + n) < D i
  low : ∀ r, r < n → D (i + 1 + r) < D (i + 1 + n)
  seen : Seen D i (n + 2)
def crest (A : Marker) (S : Row) (e : ℕ → ℤ) (i n : ℕ) :=
  piece A (e i + S.span) (e (i + 1 + n + 1))

structure Placed (w : Line) (A : Marker) (S : Row) (e : ℕ → ℤ)
    (i n a : ℕ) : Prop where
  start : (threshold A S e i).ends w (e a)
  steps : ∀ r, r ≤ n → weight e (a + r) = weight e (i + 1 + r)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma headSpan (i : ℕ) : (threshold A S e i).len ≤ e (i + 1) - e i := by
  have := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i
  omega
lemma crestSpan (i n : ℕ) :
    (printed C e (i + 1) (n + 1)).len ≤ (crest A S e i n).len := by
  have := (h.cleanThreshold i).1
  change C.len ≤ e (i + 1) - (e i + S.span) + A.len at this
  change e (i + 1 + (n + 1)) - e (i + 1) + C.len ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
  rw [← Nat.add_assoc]
  omega
lemma crestLive (p : Ascent (weight e) i n) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p.seen
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + 1 + n + 1 = i + (n + 2) by omega]
  omega

theorem place (cp : (crest A S e i n).ends w t)
    (late : e 1 + (crest A S e i n).len ≤ t) :
    ∃ a, 0 < a ∧ e (a + n + 1) = t ∧
      t - (crest A S e i n).len = e a - (threshold A S e i).len ∧
      Placed w A S e i n a := by
  have sub := h.crestSpan i n
  have short : (printed C e (i + 1) (n + 1)).ends w t := Tail.sub cp sub
  obtain ⟨a,pos,end_,left,eq⟩ := h.readPrinted short (by omega)
  rw [← Nat.add_assoc] at end_
  rw [← Nat.add_assoc] at left
  refine ⟨a,pos,end_,?_,?_,fun r hr => eq r (by omega)⟩
  · change t - (e (i + 1 + n + 1) - (e i + S.span) + A.len) =
      e a - (e (i + 1) - (e i + S.span) + A.len)
    omega
  have hi := h.inc.monotone (show i + 1 ≤ i + 1 + n + 1 by omega)
  change Tail w w (e (i + 1 + n + 1)) t (e (i + 1 + n + 1) - (e i + S.span) + A.len) at cp
  have head : (threshold A S e i).ends w (e (i + 1)) := (threshold A S e i).here w
  rw [left]
  refine head.copy cp ?_ hi
  change e (i + 1 + n + 1) - (e (i + 1 + n + 1) - (e i + S.span) + A.len)
    ≤ e (i + 1) - (e (i + 1) - (e i + S.span) + A.len)
  omega
lemma inCrest (v : Placed w A S e i n a)
    (hit : (threshold A S e u).ends w x)
    (early : ∀ r, r < n → weight e (i + 1 + r) < weight e u)
    (lt : x < e (a + n + 1)) : x ≤ e a := by
  by_contra! bad
  have atX := (h.cleanThreshold u).occurs hit
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + n + 1) atX
    ((h.inc.monotone (Nat.zero_le a)).trans bad.le) lt.le
  have ab : a < b := h.inc.lt_iff_lt.mp (by omega)
  have bn : b < a + n + 1 := h.inc.lt_iff_lt.mp (by omega)
  have l := early (b - 1 - a) (by omega)
  rw [← v.steps _ (by omega),show a + (b - 1 - a) = b - 1 by omega] at l
  have big : weight e u ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact hit
  exact l.not_ge big
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x d : ℤ}
variable {e : ℕ → ℤ} {a b i j n r u : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma crestRoom (i n : ℕ) : A.len + C.len < (crest A S e i n).len :=
  (h.printedRoom (i + 1) n).trans_le (h.crestSpan i n)
lemma crestLast (p : Ascent (weight e) i n) :
    e (i + 1 + n + 1) - e (i + 1 + n) < (threshold A S e i).len := by
  have live : (fragment (e (i + 1 + n)) (e (i + 1 + n + 1))).recurs w := by
    refine tail_recur (h.crestLive p) ((fragment _ _).here w) ?_
    have := h.inc.monotone (show i + 1 ≤ i + 1 + n by omega)
    have := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := (h.layout.rest (h.step i) (h.late i)).later
    have := h.layout.best.left.pos
    change e (i + 1 + n + 1) - e (i + 1 + n) ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
    omega
  have := p.high
  have := h.val (i + 1 + n)
  have := h.val i
  exact (h.layout.strict (h.step (i + 1 + n)) (h.step i) (h.late _) (h.late _) live
    (by omega)).1
lemma crestMiddle (p : Ascent (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) (mid : e (a + n + 1) - d = e a) : False := by
  have pos := p.pos
  have room := h.inc.monotone (show a + 1 ≤ a + n by omega)
  have span := (h.step a).span h.layout.best.right
  have last := (h.step (a + n)).later
  have hit := (h.step (a + n)).start.copy sq.tail.flip (by omega) last.le
  have len := h.crestLast p
  have := v.steps n le_rfl
  have := h.val (a + n)
  have := h.val (i + 1 + n)
  have := (h.cleanThreshold i).2.2 _ _ v.start hit (by omega)
  omega

theorem crestHard (p : Ascent (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) :
    (threshold A S e i).len + e (a + n + 1) - e a ≤ d := by
  have atEnd := (h.highIff (i + 1 + n) (a + n)).mpr (v.steps n le_rfl).ge
  have hard := (h.cleanThreshold (i + 1 + n)).hardEnd h.layout.best.right
  have mid := (atEnd.square hard sq).2
  have pos := sq.1
  have before := h.inCrest v mid p.low (by omega)
  rcases before.eq_or_lt with eq|lt
  · exact False.elim (h.crestMiddle p v sq eq)
  have hit := (h.cleanThreshold (i + 1 + n)).occurs mid
  have := (h.cleanThreshold i).2.2 _ _ v.start hit lt
  omega

theorem crestLate (p : Ascent (weight e) i n) : LateWord w (crest A S e i n) := by
  have room := h.crestRoom i n
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  refine ⟨h.crestLive p,by omega,(h.step (i + 1 + n)).hit.low h.layout.best.right,
    e 1 + (crest A S e i n).len,?_⟩
  intro t l cp d sq
  obtain ⟨a,_,rfl,len,v⟩ := h.place cp l
  have := h.crestHard p v sq
  omega
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L d : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j n r u : ℕ}

structure NewEnd (D : ℕ → ℕ) (i n : ℕ) : Prop where
  pos : 0 < n
  high : D (i + 1 + n) < D i
  diff : ∀ r, r < n → D (i + 1 + r) ≠ D (i + 1 + n)
  rise : D (i + n) < D (i + 1 + n)
  seen : Seen D i (n + 2)
lemma Ascent.newEnd (p : Ascent D i n) : NewEnd D i n := by
  have := p.pos
  have u := p.low (n - 1) (by omega)
  rw [show i + 1 + (n - 1) = i + n by omega] at u
  exact ⟨p.pos,p.high,fun r l => (p.low r l).ne,u,p.seen⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freshLive (p : NewEnd (weight e) i n) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p.seen
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + (n + 2) = i + 1 + n + 1 by omega]
  omega
lemma freshMiddle (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d)
    (mark : (threshold A S e u).ends w (e b))
    (high : weight e (i + 1 + n) < weight e u)
    (lt : b < a + n) (mid : e (a + n + 1) - d = e b) : False := by
  have live : (fragment (e (i + 1 + n)) (e (i + 1 + n + 1))).recurs w := by
    refine tail_recur (h.freshLive p) ((fragment _ _).here w) ?_
    have := h.inc.monotone (show i + 1 ≤ i + 1 + n by omega)
    have := (h.layout.rest (h.step i) (h.late i)).later
    have := h.layout.best.left.pos
    change e (i + 1 + n + 1) - e (i + 1 + n) ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
    omega
  have room := h.inc.monotone (show b + 1 ≤ a + n by omega)
  have span := (h.step b).span h.layout.best.right
  have last := (h.step (a + n)).later
  have hit := (h.step (a + n)).start.copy sq.tail.flip (by omega) last.le
  have := h.val u
  have := h.val (i + 1 + n)
  have len : e (i + 1 + n + 1) - e (i + 1 + n) < (threshold A S e u).len :=
    (h.layout.strict (h.step (i + 1 + n)) (h.step u) (h.late _) (h.late _) live (by omega)).1
  have := v.steps n le_rfl
  have := h.val (a + n)
  have := (h.cleanThreshold u).2.2 _ _ mark hit (by omega)
  omega

theorem freshHard (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) :
    (threshold A S e i).len + e (a + n + 1) - e a ≤ d := by
  have atEnd := (h.highIff (i + 1 + n) (a + n)).mpr (v.steps n le_rfl).ge
  have hard := (h.cleanThreshold (i + 1 + n)).hardEnd h.layout.best.right
  have mid := (atEnd.square hard sq).2
  have hit := (h.cleanThreshold (i + 1 + n)).occurs mid
  have pos := sq.1
  have := p.pos
  rcases lt_trichotomy (e (a + n + 1) - d) (e a) with lt|eq|gt
  · have := (h.cleanThreshold i).2.2 _ _ v.start hit lt
    omega
  · exact False.elim (h.freshMiddle p v sq v.start p.high (by omega) eq)
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + n + 1) hit
    ((h.inc.monotone (Nat.zero_le a)).trans gt.le) (by omega)
  have ab : a < b := h.inc.lt_iff_lt.mp (by omega)
  have bn : b ≤ a + n := by
    have := h.inc.lt_iff_lt.mp (show e b < e (a + n + 1) by omega)
    omega
  have le : weight e (i + 1 + n) ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact mid
  have same := v.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at same
  have diff := p.diff (b - 1 - a) (by omega)
  have high : weight e (i + 1 + n) < weight e (b - 1) := by omega
  have before : b < a + n := by
    by_contra! ge
    have := p.rise
    rw [show i + 1 + (b - 1 - a) = i + n by omega] at same
    omega
  have mk : (threshold A S e (b - 1)).ends w (e b) := by
    have start := (threshold A S e (b - 1)).here w
    change (threshold A S e (b - 1)).ends w (e (b - 1 + 1)) at start
    rwa [show b - 1 + 1 = b by omega] at start
  exact False.elim (h.freshMiddle p v sq mk high before be.symm)
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r u : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem freshLate (p : NewEnd (weight e) i n) : LateWord w (crest A S e i n) := by
  have room := h.crestRoom i n
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  refine ⟨h.freshLive p,by omega,(h.step (i + 1 + n)).hit.low h.layout.best.right,
    e 1 + (crest A S e i n).len,?_⟩
  intro t l cp d sq
  obtain ⟨a,_,rfl,len,v⟩ := h.place cp l
  have := h.freshHard p v sq
  omega
lemma freshAlign (v : Placed w A S e i n a)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e u)
    (hit : (threshold A S e u).ends w t)
    (lo : e a - (threshold A S e i).len < t)
    (up : t - (threshold A S e u).len < e (a + n + 1)) : t = e a := by
  rcases lt_trichotomy t (e (a + n + 1)) with lt|eq|gt
  · have le := h.inCrest v hit (fun r l => hi r l.le) lt
    refine le.antisymm (le_of_not_gt ?_)
    intro early
    exact lo.not_ge ((h.cleanThreshold i).2.2 _ _ v.start ((h.cleanThreshold u).occurs hit) early)
  · subst t
    have le := (h.highIff u (a + n)).mp hit
    have := v.steps n le_rfl
    have := hi n le_rfl
    omega
  exact False.elim (up.not_ge ((h.cleanThreshold u).2.2 _ _ hit (h.step (a + n)).hit gt))

theorem sameNew (p : NewEnd (weight e) i n) (q : NewEnd (weight e) j m)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e j)
    (hj : ∀ r, r ≤ m → weight e (j + 1 + r) < weight e i)
    (r : ℕ) (l : r ≤ n) (s : r ≤ m) :
    weight e (i + 1 + r) = weight e (j + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.freshLate q).pos
  let T := max (e 1 + (crest A S e i n).len) (e 1 + (crest A S e j m).len)
  obtain ⟨x,y,lx,ly,f,g,lo,up⟩ := meet h.layout.best (h.freshLate p)
    (h.freshLate q) (by omega) T
  obtain ⟨a,_,ea,left,v⟩ := h.place f ((le_max_left _ _).trans lx)
  obtain ⟨b,_,eb,right,d⟩ := h.place g ((le_max_right _ _).trans ly)
  have same : e a = e b := by
    rcases le_total (e a) (e b) with le|le
    · have := (h.thresholdLive i).pos
      exact (h.freshAlign v hi d.start (by omega) (by omega)).symm
    have := (h.thresholdLive j).pos
    exact h.freshAlign d hj v.start (by omega) (by omega)
  rw [← v.steps r l,← d.steps r s,h.inc.injective same]

theorem raiseNew (p : NewEnd (weight e) i n)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e u) (N : ℕ) :
    ∃ b, N ≤ b ∧ weight e u ≤ weight e b ∧
      ∀ r, r ≤ n → weight e (b + 1 + r) = weight e (i + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.thresholdLive u).pos
  obtain ⟨x,t,l,_,cp,hit,left,right⟩ := meet h.layout.best (h.freshLate p)
    (h.thresholdLive u) (by omega) (e (N + 1) + (crest A S e i n).len)
  have := h.inc.monotone (show 1 ≤ N + 1 by omega)
  obtain ⟨a,_,_,_,v⟩ := h.place cp (by omega)
  have aligned := h.freshAlign v hi hit (by omega) (by omega)
  have := (h.thresholdLive i).pos
  have na : N + 1 ≤ a := h.inc.le_iff_le.mp (by omega)
  refine ⟨a - 1,by omega,?_,?_⟩
  · rw [← h.highIff,show a - 1 + 1 = a by omega,← aligned]
    exact hit
  rw [show a - 1 + 1 = a by omega]
  exact v.steps
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g t u k m B M L : ℤ}
variable {e : ℕ → ℤ} {i j x y : ℕ}
lemma reverse (z : Restored w b d k) : Restored w d b k := by
  refine ⟨z.pos,z.copy.flip,z.left,?_⟩
  intro h gt cp low
  apply z.maximal h gt cp.flip
  have := z.pos
  rw [sub_eq_add_neg,cp _ le_rfl (by omega),← sub_eq_add_neg,low]
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma below (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    k < g - (f + S.span) + A.len := by
  rcases le_total (d - c) (g - f) with le|le
  · have := (h.slot p q l r lt z).2
    omega
  by_contra! bad
  exact h.noLonger p v l s more ((h.terminal v q s r le).trans (z.copy.flip.sub bad))
lemma limited (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (lt : b - a < d - c) (z : Restored w b d k) : k < b - a + C.len := by
  by_contra! bad
  have := p.span h.best.right
  have := h.best.right.pos
  have cp := p.start.copy z.copy (by omega) (by omega)
  have := q.first _ (by omega) cp
  omega
lemma transferShort (p : ReturnTo w C a b) (v : ReturnTo w C f g)
    (l : L ≤ a) (s : L ≤ f) (eq : b - a = g - f)
    (fit : k ≤ b - a + C.len) : Tail w w b g k := by
  have tail := ((h.same p v l s).mpr eq).2.tail
  rw [show a + (b - a) = b by omega,show f + (b - a) = g by omega] at tail
  intro i lo hi
  by_cases last : -(b - a) ≤ i
  · exact tail i last hi
  have cp := p.start.same v.start (b - a + i) (by omega) (by omega)
  rwa [show a + (b - a + i) = b + i by omega,show f + (b - a + i) = g + i by omega] at cp
lemma transferLong (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    Tail w w d g k := by
  rcases le_total (d - c) (g - f) with le|le
  · exact (h.terminal q v r s le).sub (h.slot p q l r lt z).2.le
  exact (h.terminal v q s r le).flip.sub (h.below p q v l r s lt more z).le
end Layout

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma less (lt : weight e i < weight e j) : e (i + 1) - e i < e (j + 1) - e j := by
  rw [← h.val,← h.val]
  exact Int.ofNat_lt.mpr lt
lemma below (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    k < e (x + 1) - (e x + S.span) + A.len :=
  h.layout.below (h.step i) (h.step j) (h.step x) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less more) z
lemma transport (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    Tail w w (e (x + 1)) (e (y + 1)) k ∧ w (e (y + 1) - k) = 2 := by
  have p := h.step i
  have q := h.step j
  have lim := h.layout.limited p q (h.less lt) z
  have same := ((h.literal i x).mpr eq).1
  have short := h.layout.transferShort p (h.step x) (h.late _) (h.late _) same lim.le
  have long := h.layout.transferLong p q (h.step y) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less (lt_of_eq_of_lt eq other)) z
  refine ⟨short.flip.trans (z.copy.trans long),?_⟩
  have := z.pos
  rw [sub_eq_add_neg,← long _ le_rfl (by omega),← sub_eq_add_neg,z.low]

theorem unique (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k = m := by
  obtain ⟨s,l⟩ := h.transport lt other eq z
  obtain ⟨t,r⟩ := h.transport other lt eq.symm v
  exact le_antisymm (v.le s l) (z.le t r)
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d B M L : ℤ}
variable {e : ℕ → ℤ} {i j n p : ℕ}
lemma trim_cube (v : Actual w B M) (late : 4 * B ≤ a) (fit : c - b ≤ b - a)
    (pos : b < c) (eq : d - c = c - b) (low : w d = 2)
    (x : Tail w w b c (c - b)) (y : Tail w w c d (d - c)) : False := by
  have cube : CuAt w d (c - b) := by
    refine ⟨by omega,?_⟩
    intro i lo hi
    by_cases early : i < b
    · have e := x (i - b) (by omega) (by omega)
      rwa [show b + (i - b) = i by omega,show c + (i - b) = i + (c - b) by omega] at e
    have e := y (i - c) (by omega) (by omega)
    rwa [show c + (i - c) = i by omega,show d + (i - c) = i + (c - b) by omega] at e
  have := v.bp
  have := v.force _ _ (by omega) (by omega) cube
  omega

structure EndsLike (w : Line) (a b c d : ℤ) : Prop where
  le : b - a ≤ d - c
  same : Tail w w b d (b - a)
lemma EndsLike.append {x y : ℤ} (s : EndsLike w a b c d)
    (t : EndsLike w b x d y) (eq : x - b = y - d) : EndsLike w a x c y := by
  have := s.le
  refine ⟨by omega,?_⟩
  intro k l r
  by_cases inside : -(x - b) ≤ k
  · exact t.same k inside r
  have lit := s.same (x - b + k) (by omega) (by omega)
  rwa [show b + (x - b + k) = x + k by omega,
    show d + (x - b + k) = y + k by omega] at lit
lemma EndsLike.impossible (v : Actual w B M) (late : 4 * B ≤ a)
    (pos : b < c) (low : w d = 2)
    (x : EndsLike w b c a b) (y : EndsLike w b c c d)
    (z : EndsLike w c d b c) : False :=
  trim_cube v late x.le pos (le_antisymm z.le y.le) low x.same.flip z.same.flip
namespace Stream
open Layout
variable (h : Stream w A C R S B M L e)
include h
lemma gap (i : ℕ) : cut S (e (i + 1)) - cut S (e i) = (weight e i : ℤ) := by
  rw [h.val]
  unfold cut
  omega
lemma one (i j : ℕ) (le : weight e i ≤ weight e j) :
    EndsLike w (cut S (e i)) (cut S (e (i + 1))) (cut S (e j)) (cut S (e (j + 1))) := by
  have intLe : (weight e i : ℤ) ≤ (weight e j : ℤ) := Int.ofNat_le.mpr le
  constructor
  · rwa [h.gap,h.gap]
  rw [h.gap,h.val]
  rw [h.val,h.val] at intLe
  exact h.layout.nested (h.step i) (h.step j) (h.late i) (h.late j) intLe
lemma stack (i j n : ℕ) (first : weight e i ≤ weight e j)
    (copy : ∀ r, 0 < r → r < n → weight e (i + r) = weight e (j + r)) :
    EndsLike w (cut S (e i)) (cut S (e (i + n))) (cut S (e j)) (cut S (e (j + n))) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun _ l r => by omega⟩
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      exact h.one i j first
    have prev := ih (fun r l u => copy r l (Nat.lt_succ_of_lt u))
    have eq := copy n (Nat.pos_of_ne_zero zero) (Nat.lt_succ_self n)
    have last := h.one (i + n) (j + n) eq.le
    rw [Nat.add_succ,Nat.add_succ]
    exact prev.append last (by rw [h.gap,h.gap,eq])
lemma cut_late (i : ℕ) : 4 * B ≤ cut S (e i) := by
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := h.layout.start.trans (h.late i)
  unfold cut
  omega
lemma cut_inc {i j : ℕ} (lt : i < j) : cut S (e i) < cut S (e j) := by
  have := h.inc lt
  unfold cut
  omega

theorem ordered (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, 0 < r → r < 2 * p → weight e (i + r) = weight e (i + p + r)) :
    weight e i < weight e (i + p) := by
  by_contra! bad
  have mid : weight e (i + p) = weight e (i + p + p) := eq p hp (by omega)
  have later (r : ℕ) (_lo : 0 < r) (lt : r < p) :
      weight e (i + p + r) = weight e (i + p + p + r) := by
    rw [Nat.add_assoc i p r,Nat.add_assoc (i + p) p r]
    exact eq _ (by omega) (by omega)
  exact EndsLike.impossible h.layout.actual (h.cut_late i)
    (h.cut_inc (show i + p < i + p + p by omega))
    (h.layout.two (h.step (i + p + p + p)).start (h.late _))
    (h.stack (i + p) i p bad (fun r l u => (eq r l (by omega)).symm))
    (h.stack (i + p) (i + p + p) p mid.le later)
    (h.stack (i + p + p) (i + p) p mid.ge (fun r l u => (later r l u).symm))

theorem cube_free (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, r < 2 * p → weight e (i + r) = weight e (i + r + p)) : False := by
  have lt := h.ordered i p hp (by
    intro r _ hi
    rw [show i + p + r = i + r + p by omega]
    exact eq r hi)
  exact lt.ne (eq 0 (by omega))
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j s p f : ℤ}
variable {e : ℕ → ℤ} {i n q r u t x y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma offers : ∃ N, Offers w C e B N :=
  h.coding.toTrace.offers h.layout.actual h.layout.best.right (h.layout.start.trans (h.late 0))
lemma firstCopy (lt : weight e i < weight e t) :
    Tail w w (e (i + 1)) (e (t + 1)) (e (i + 1) - (e i + S.span) + A.len + 1) ∧
    w (e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1)) = 2 := by
  have gap := h.less lt
  have v := h.layout
  have u := h.step i
  have a := v.firstA u.start (h.late i)
  have cp := v.terminal u (h.step t) (h.late i) (h.late t) gap.le
  have b := (v.rest u (h.late i)).transfer v.best.toEndPair cp
  have lo := preceded v.actual v.best v.live a.hit ((h.late i).trans a.later.le)
  have := h.late t
  have := a.later
  have hi := preceded v.actual v.best v.live b.fromA (by omega)
  have := v.best.left.pos
  refine ⟨joinLeft cp (a.hit.same b.fromA) (by omega) (by omega) lo hi,?_⟩
  rwa [show e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1) =
    e (t + 1) - (e (i + 1) - (e i + S.span)) - A.len - 1 by omega]
lemma rise (pos : 0 < q) (path : Trail (weight e) u q) :
    weight e u < weight e (u + q) := by
  apply h.ordered u q pos
  intro r l m
  rw [show u + q + r = u + r + q by omega]
  exact path _ (by omega) (by omega)
lemma copyPrefix (a : weight e i = weight e x) (b : weight e t = weight e y)
    (li : e i + s < e (i + 1)) (lt : e t + s < e (t + 1))
    (cp : Block w w (e i) (e t) s) : Block w w (e x) (e y) s := by
  have left := (h.coding.code _ _).mp a
  have right := (h.coding.code _ _).mp b
  intro k lo hi
  rw [← left.2 k lo (by omega),← right.2 k lo (by omega)]
  exact cp k lo hi

theorem safe (pos : 0 < q) (path : Trail (weight e) u q)
    (common : Block w w (e (u + 2 * q)) (e (u + 3 * q)) s) :
    e (u + 1) - (e u + S.span) + A.len < e (u + q + 1) - e (u + q) - s := by
  have up := h.rise pos path
  have strict := h.less up
  obtain ⟨cp,low⟩ := h.firstCopy up
  have eq : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have first := (h.coding.code _ _).mp eq
  let k := e (u + 1) - (e u + S.span) + A.len + 1
  let lag := e (u + q + 1) - e (u + q) - k
  have hk : k = e (u + 1) - (e u + S.span) + A.len + 1 := rfl
  have hl : lag = e (u + q + 1) - e (u + q) - k := rfl
  change w (e (u + q + 1) - k) = 2 at low
  change Tail w w (e (u + 1)) (e (u + q + 1)) k at cp
  have room := (h.layout.firstA (h.step u).start (h.late u)).room h.layout.best.toEndPair.flip
  have inside := (h.layout.rest (h.step u) (h.late u)).later
  have pa := h.layout.best.left.pos
  have nn : 0 ≤ lag := by omega
  have fit := fitsOfLow h.layout.actual cp (by omega) low
  by_contra! bad
  have lt : lag < s := by omega
  have high := h.coding.force h.layout.actual h.good (s := lag) (by omega) pos path
    (by rwa [show e (u + q + 1) - e (u + q) - lag = k by omega])
    (fun i lo hi => common i lo (hi.trans lt)) (by omega)
  rw [← common lag nn lt,← first.2 lag nn (by omega),
    show e (u + q) + lag = e (u + q + 1) - k by omega,low] at high
  omega
omit h in
lemma copiedTrail (path : Trail (weight e) u q)
    (same : Copy (weight e) u t (3 * q)) : Trail (weight e) t q := by
  intro k l r
  have first := same (k - t) (by omega) (by omega)
  have second := same (k - t + q) (by omega) (by omega)
  rw [show t + (k - t) = k by omega] at first
  rw [show t + (k - t + q) = k + q by omega,← Nat.add_assoc] at second
  exact first.symm.trans ((path _ (by omega) (by omega)).trans second)

theorem complete (v : F3Trace.Window w C e n j p s f B q 0) (start : n = u + 3 * q) :
    CurlingAudit.Delay.Complete (weight e) u q := by
  subst n
  have pos := v.pos
  have path := v.trail h.coding rfl (u := u) rfl
  have inc := h.rise pos path
  have mid : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have pay := v.completeFrom h.layout.actual h.good rfl (u := u) rfl
  have fork := v.fork
  rw [show u + 3 * q - q = u + 2 * q by omega] at pay fork
  refine ⟨⟨pos,?_⟩,inc,?_⟩
  · intro a l r
    rw [show u + q + a = u + a + q by omega]
    exact path _ (by omega) (by omega)
  intro t same
  by_contra! bad
  have top := h.below (lt_of_lt_of_eq inc mid) bad pay
  have at2 := same (2 * q) (by omega) (by omega)
  have at3 := same (3 * q) (by omega) le_rfl
  have pref := h.copyPrefix at2 at3 fork.before fork.bound fork.common.flip
  have other := h.safe pos (copiedTrail path same) pref
  have at1 := same q pos (by omega)
  have ident := ((h.coding.code _ _).mp (mid.symm.trans at1)).1
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {a b c d k m B M L j p s f : ℤ}
variable {j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {i n q r u t x y n' q' : ℕ}
lemma untrim (cp : Tail w w b d m) (low : w (b - m) = 2) (nn : 0 ≤ k) (lt : k < m)
    (left : Tail w w (b - k) a (m - k)) (right : Tail w w (d - k) c (m - k)) :
    w (a - (m - k)) = 2 ∧ Tail w w a c (m - k) := by
  constructor
  · rw [sub_eq_add_neg,← left _ le_rfl (by omega),
      show b - k + -(m - k) = b - m by omega,low]
  apply left.flip.trans
  refine Tail.trans ?_ right
  intro j l h
  have eq := cp (j - k) (by omega) (by omega)
  rwa [show b + (j - k) = b - k + j by omega,show d + (j - k) = d - k + j by omega] at eq
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atMostOne (v : ReturnPayment w C (e n) (e (n + 1)) j p s f B)
    (u' : ReturnPayment w C (e n') (e (n' + 1)) j' p' s' f' B)
    (late : e 0 < e n + s - 3 * p)
    (start : e n + s - 3 * p = e n' + s' - 3 * p')
    (l : f - k = e n - p + s) (r' : f' - k = e n' - p' + s')
    (before : k < m) (size : m - k ≤ C.len + s) (size' : m - k ≤ C.len + s')
    (cp : Tail w w f f' m) (low : w (f - m) = 2) : n = n' := by
  have left := v.fork.join.flip.sub size
  have right := u'.fork.join.flip.sub size'
  rw [← l] at left
  rw [← r'] at right
  have clip := v.fork.before
  obtain ⟨lo,eq⟩ := untrim cp low (by omega) before left right
  have := h.layout.start.trans (h.late 0)
  have := h.layout.actual.bp
  have same := v.endpoint.same_tail u'.endpoint h.layout.actual (by omega)
    start (by omega) lo eq
  have := v.fork.nn
  have := u'.fork.nn
  have := v.fork.bound
  have := u'.fork.bound
  rcases lt_trichotomy n n' with lt|yes|gt
  · have := h.inc.monotone (show n + 1 ≤ n' by omega)
    omega
  · exact yes
  have := h.inc.monotone (show n' + 1 ≤ n by omega)
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g j k B M L : ℤ}
variable {e : ℕ → ℤ} {u v x y t i n : ℕ}
def Earlier (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAt w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

def EarlierSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAtSpec w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

lemma Earlier.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) :
    Earlier w C e x y ↔ EarlierSpec w C e x y := by
  unfold Earlier EarlierSpec
  simp only [← ForkAt.iff_spec]

noncomputable def predecessors (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (2 * B).toNat).filter fun x => Earlier w C e x y
noncomputable def price (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :=
  (predecessors w C e B y).card

noncomputable def costOf (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (y : ℕ) : ℕ := by
  classical
  exact ((Finset.range (2 * B).toNat).filter fun x => EarlierSpec w C e x y).card

lemma costOf_eq (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) :
    price w C e B = costOf w C e B := by
  classical
  funext y
  unfold price costOf predecessors
  apply congrArg Finset.card
  exact Finset.filter_congr (fun x _ => Earlier.iff_spec w C e x y)

lemma relay (h : ForkAt w C a b c d j) (q : ForkAt w C c d f g k) :
    ∃ s, ForkAt w C a b f g s := by
  rcases lt_trichotomy j k with lt|eq|gt
  · have := q.before
    refine ⟨j,h.left,q.right,h.nn,h.bound,by omega,?_,h.high,?_⟩
    · intro i lo hi
      exact (h.common i lo hi).trans (q.common i lo (hi.trans lt))
    exact (q.common _ h.nn lt).symm.trans h.low
  · subst k
    have := h.low
    have := q.high
    omega
  have := h.bound
  refine ⟨k,h.left,q.right,q.nn,by omega,q.before,?_,?_,q.low⟩
  · intro i lo hi
    exact (h.common i lo (hi.trans gt)).trans (q.common i lo hi)
  exact (h.common _ q.nn gt).trans q.high
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finite : CurlingWords.FiniteLetters (weight e) := by
  refine ⟨(2 * B).toNat,?_⟩
  intro i
  have := h.small i
  omega
lemma moveFork (fork : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j)
    (l : weight e u = weight e x) (r : weight e v = weight e y) :
    ForkAt w C (e x) (e (x + 1)) (e y) (e (y + 1)) j := by
  obtain ⟨left,cp⟩ := (h.literal _ _).mpr l
  obtain ⟨right,diff⟩ := (h.literal _ _).mpr r
  have := fork.bound
  have := fork.before
  refine ⟨h.step x,h.step y,fork.nn,by omega,by omega,
    h.copyPrefix l r fork.bound fork.before fork.common,?_,?_⟩
  · exact (cp _ fork.nn (by omega)).symm.trans fork.high
  exact (diff _ fork.nn (by omega)).symm.trans fork.low
lemma earlierTrans (p : Earlier w C e x y) (q : Earlier w C e y t) :
    Earlier w C e x t := by
  obtain ⟨i,m,j,lo,hi,fork⟩ := p
  obtain ⟨l,n,k,eq,top,g⟩ := q
  have left := h.moveFork g (x := n) (y := m) rfl (eq.trans hi.symm)
  obtain ⟨s,v⟩ := relay left fork
  exact ⟨i,n,s,lo,top,v⟩
lemma earlierNe (p : Earlier w C e x y) : x ≠ y := by
  obtain ⟨i,m,_,lo,hi,fork⟩ := p
  intro eq
  exact h.coding.different fork (hi.trans (eq.symm.trans lo.symm))
lemma pred (x y : ℕ) : x ∈ predecessors w C e B y ↔ Earlier w C e x y := by
  classical
  unfold predecessors
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨i,_,_,lo,_⟩ := p
  have := h.small i
  omega
lemma cost (p : Earlier w C e x y) : price w C e B x < price w C e B y := by
  unfold price
  apply Finset.card_lt_card
  constructor
  · intro b hb
    exact (h.pred _ _).mpr (h.earlierTrans ((h.pred _ _).mp hb) p)
  intro rev
  have bad := (h.pred x x).mp (rev ((h.pred x y).mpr p))
  exact h.earlierNe bad rfl
lemma forkPrice (f : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j) :
    price w C e B (weight e v) < price w C e B (weight e u) :=
  h.cost ⟨v,u,j,rfl,rfl,f⟩
lemma priceFork (lt : price w C e B (weight e v) < price w C e B (weight e u)) :
    ∃ j, ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j := by
  have ne : e (u + 1) - e u ≠ e (v + 1) - e v := by
    intro eq
    rw [(h.literal u v).mp ((h.layout.same (h.step u) (h.step v)
      (h.late _) (h.late _)).mpr eq)] at lt
    exact lt_irrefl _ lt
  obtain ⟨j,_,f⟩ := h.layout.fork (h.step u) (h.step v) (h.late _) (h.late _) ne
  rcases f with yes|bad
  · exact ⟨j,yes⟩
  exact False.elim (lt_asymm lt (h.forkPrice bad))
lemma priceEq (eq : price w C e B (weight e v) = price w C e B (weight e u)) :
    weight e v = weight e u := by
  by_contra diff
  have ne : e (v + 1) - e v ≠ e (u + 1) - e u := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,f⟩ := h.layout.fork (h.step v) (h.step u) (h.late _) (h.late _) ne
  rcases f with left|right
  · exact (h.forkPrice left).ne eq.symm
  exact (h.forkPrice right).ne eq
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t : ℕ}

structure Chosen (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (x : ℕ → ℕ) (a n : ℕ) : Prop where
  text : ∀ i, i ≤ n → weight e (a + i) = x i
  offers : ∀ b j, ForkAt w C (e (a + n)) (e (a + n + 1)) (e b) (e (b + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e (a + n) j p s f B q r
  fit : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → 2 * q ≤ n + r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma chooseWord (actual : Often (weight e) x (n + 1))
    (least : Cheapest (weight e) (price w C e B) x n) (N : ℕ) :
    ∃ a, N ≤ a ∧ Chosen w C e B x a n := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨J,ok⟩ := h.finite.settled (n + 1)
  obtain ⟨a,late,text⟩ := actual (N + K + 3 * J + n + 2)
  refine ⟨a,by omega,fun i l => text i (by omega),off _ (by omega),?_⟩
  intro j p s f q r v
  by_contra! short
  have bit := v.small
  have len := v.fits
  have pos := v.pos
  have after : J ≤ a - q := by omega
  have other := (ok (a - q) after).next (i := n) (by omega)
  have prefixEq (i : ℕ) (l : i < n) : weight e (a - q + i) = x i := by
    have copy := h.trail v (i := a - q + i) (by omega) (by omega)
    rw [show a - q + i + q = a + i by omega] at copy
    exact copy.trans (text i (by omega))
  have low := least _ (other.change prefixEq)
  change price w C e B (x n) ≤ price w C e B (weight e (a - q + n)) at low
  rw [← text n (by omega),show a - q + n = a + n - q by omega] at low
  exact (h.forkPrice v.fork).not_ge low
lemma chosenTest (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Test x n q r := by
  refine ⟨v.small,big,u.fit _ _ _ _ _ _ v,?_⟩
  intro i lo hi
  rw [← u.text i (by omega),← u.text (i + q) hi.le,← Nat.add_assoc]
  exact h.trail v (by omega) (by omega)
lemma completeLess (v : F3Trace.Window w C e n j p s f B q 0) :
    weight e (n - 3 * q) < weight e (n - q) := by
  have fit := v.fits
  have pos := v.pos
  have g := h.complete v (u := n - 3 * q) (by omega)
  have eq := g.eqn q pos (by omega)
  rw [show n - q = n - 3 * q + q + q by omega,← eq]
  exact g.lower

theorem chosenPaid (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Paid x n q r := by
  refine ⟨h.chosenTest u v big,?_,?_⟩
  · intro full fit
    subst r
    have cmp := h.completeLess v
    rw [show a + n - 3 * q = a + (n - 3 * q) by omega,
      show a + n - q = a + (n - q) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
    exact cmp
  intro partial_ fit
  subst r
  have cmp := h.after v big
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,
    show a + n + 1 - 3 * q = a + (n + 1 - 3 * q) by omega,
    u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localFull (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 0) :
    2 ≤ n ∧ x (n - 2) = x (n - 1) ∧
      (3 ≤ n → x (n - 3) < x (n - 1)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.trail v (i := a + (n - 2)) (by omega) (by omega)
  rw [show a + (n - 2) + 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.completeLess v
  rw [show a + n - 3 * 1 = a + (n - 3) by omega,
    show a + n - 1 = a + (n - 1) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localPart (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 1) :
    1 ≤ n ∧ x (n - 1) < x n ∧ (2 ≤ n → x (n - 1) < x (n - 2)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.higher v
  rw [show a + n - 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.oneAfter v
  rw [show a + n - 1 = a + (n - 1) by omega,
    show a + n - 2 = a + (n - 2) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u v y z : ℕ}

structure Preferred (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  least : ∀ i t j, ForkAt w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z

def PreferredSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∀ i t j, ForkAtSpec w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z)

lemma Preferred.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) :
    Preferred w C e z ↔ PreferredSpec w C e z := by
  unfold PreferredSpec
  simp only [← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma preferredFork (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j := by
  obtain ⟨t,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (t + 1) - e t := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step t) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨t,j,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma windowAt (v : Preferred w C e z) (g : Chosen w C e B x a n) (ne : x n ≠ z) :
    ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r := by
  obtain ⟨t,j,fork⟩ := h.preferredFork v (n := a + n) (by rwa [g.text _ le_rfl])
  exact ⟨j,g.offers _ _ fork⟩
end Stream
end Isolated

namespace Isolated
open F1.EventWidth F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r d k N : ℕ}
def Witness (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (a b i : ℕ) : Prop :=
  ∃ j p s f q r, F3Trace.Window w C e a j p s f B q r ∧
    a + r = i + 3 * q ∧ ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanBound (a k : ℕ) : (k : ℤ) ≤ e (a + k) - e a ∧
    e (a + k) - e a ≤ (k : ℤ) * (2 * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have low := (h.step (a + k)).later
    have up := h.small (a + k)
    rw [h.val] at up
    rw [Nat.cast_succ,add_mul,one_mul]
    change (k:ℤ)+1 ≤ e (a+k+1)-e a ∧ e (a+k+1)-e a ≤ (k:ℤ)*(2*B)+2*B
    omega
lemma conflict (v : F3Trace.Window w C e a j p s f B q r)
    (fork : ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j)
    (ha : k ≤ a) (hb : k ≤ b) (bound : 3 * p ≤ k)
    (same : PastEq (weight e) a b k) : False := by
  have spell : Spells w e (weight e) := fun i l => (h.literal i l).mpr
  obtain ⟨len,match_⟩ := spell.past ha hb same
  have step := (h.spanBound (a - k) k).1
  rw [Nat.sub_add_cancel ha] at step
  have nn := fork.nn
  have copy : Tail w w (e a + j) (e b + j) (3 * p) := by
    intro t lo hi
    rw [add_assoc,add_assoc]
    by_cases late : 0 ≤ j + t
    · exact fork.common _ late (by omega)
    exact match_ _ (by omega) (by omega)
  have start := h.good.trans (h.inc.monotone (Nat.zero_le (b - k)))
  have bp := h.layout.actual.bp
  have force := h.layout.actual.force _ _ (by omega) (by omega)
    (copy.cube v.pay.witness.1 le_rfl)
  have := fork.low
  omega
lemma shortConflict (v : Witness w C e B a b i) (near : a ≤ i + d)
    (ha : k ≤ a) (hb : k ≤ b) (size : 3 * (((d : ℤ) + 1) * (2 * B)).toNat ≤ k)
    (same : PastEq (weight e) a b k) : False := by
  obtain ⟨j,p,s,f,q,r,g,rel,fork⟩ := v
  have length := (h.spanBound (a - q) q).2
  rw [Nat.sub_add_cancel g.le,g.back] at length
  have bp := h.layout.actual.bp
  have bit := g.small
  have high := mul_le_mul_of_nonneg_right (show (q : ℤ) ≤ (d : ℤ) + 1 by omega)
    (show 0 ≤ 2 * B by omega)
  exact h.conflict g fork ha hb (by omega) same
end Stream
end Isolated

section
variable {w : Line} {A : Marker} {B M : ℤ}

theorem Actual.hard_length (v : Actual w B M) (u : A.recurs w)
    (h : EventuallyHard w A) : A.len ≤ cutoff B M :=
  OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3.marker_length (w := w) (B := B) (M := M)
    (t := A.stop) (n := A.len) (actual_spec.mp v) u h
end

namespace Isolated
open F1Rows CurlingAudit.Delay CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {i j n r u c z m k : ℕ}
def Settled (D : ℕ → ℕ) (k : ℕ) := ∀ i, Seen D i k
lemma Settled.short (h : Settled D k) (i : ℕ) (l : n ≤ k) : Seen D i n :=
  Often.shortenWord (h i) l
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem skippedBound (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) : n + 1 ≤ (cutoff B M).toNat := by
  have v := h.skippedLate d seen
  have bound := h.layout.actual.hard_length v.live v.hard
  change e (i + (n + 1)) - e i + C.len ≤ cutoff B M at bound
  have := h.layout.best.right.pos
  have := (h.spanBound i (n + 1)).1
  omega
lemma afterLarge (seen : Seen (weight e) i (n + 1))
    (low : ∀ r, r < n → weight e (i + r) < weight e (i + n))
    (test : (cutoff B M).toNat < n + 1 ∨ ∃ j, weight e (i + n) < weight e j) :
    ∃ a, weight e (i + n) ≤ weight e a ∧
      ∀ r, r ≤ n → weight e (a + 1 + r) = weight e (i + r) := by
  by_contra bad
  have d : Skipped (weight e) (weight e (i + n)) i n :=
    ⟨low,le_rfl,fun a l eq => bad ⟨a,l,eq⟩⟩
  rcases test with big|⟨j,lt⟩
  · exact big.not_ge (h.skippedBound d seen)
  exact lt.not_ge (h.skippedTop d seen j)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z : ℕ}

structure FirstPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  pay : ∃ n j p s f, F3Trace.Window w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def FirstPaySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∃ n j p s f, F3Trace.WindowSpec w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma FirstPay.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :
    FirstPay w C e B z t y ↔ FirstPaySpec w C e B z t y := by
  unfold FirstPaySpec
  simp only [← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

structure Follower (D cost : ℕ → ℕ) (t y : ℕ) : Prop where
  seen : CurlingWords.Pair D t y
  least : ∀ b, CurlingWords.Pair D t b → cost y ≤ cost b
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma againstPreferred (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ i j, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j := by
  obtain ⟨i,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨i,j,hit,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma fromOne (v : Preferred w C e z) (g : Chosen w C e B x a n)
    (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → q = 1 ∧ r = 1) :
    FirstPay w C e B z (x (n - 1)) (x n) := by
  obtain ⟨i,j,eq,fork⟩ := h.againstPreferred v (n := a + n) (by rwa [g.text _ le_rfl])
  obtain ⟨p,s,f,q,r,d⟩ := g.offers _ _ fork
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  have := (h.localPart g d).1
  exact ⟨v.sample,a + n,j,p,s,f,d,by
    rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega)],g.text _ le_rfl,
    i,eq,fork⟩
lemma payRise (u : FirstPay w C e B z t y) : t < y ∧ price w C e B t < price w C e B y := by
  obtain ⟨n,_,_,_,_,d,rfl,rfl,_⟩ := u.pay
  exact ⟨h.higher d,h.forkPrice d.fork⟩

theorem firstFollower (v : Preferred w C e z) (seen : Present (weight e) t) :
    ∃ y, Follower (weight e) (price w C e B) t y ∧ (y = z ∨ FirstPay w C e B z t y) := by
  have one : Often (weight e) (fun _ => t) 1 := by
    intro T
    obtain ⟨a,l,eq⟩ := seen T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega]; exact eq⟩
  obtain ⟨x,word,cp,cheap⟩ := one.extend h.finite (price w C e B)
  have eq : x 0 = t := cp 0 (by decide)
  refine ⟨x 1,⟨by rw [← eq]; exact word.pair (i := 0) (by decide),?_⟩,?_⟩
  · intro b hb
    apply cheap
    intro T
    obtain ⟨a,l,old,last⟩ := hb T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega,eq]; exact old,last⟩
  by_cases yes : x 1 = z
  · exact Or.inl yes
  obtain ⟨a,_,g⟩ := h.chooseWord word cheap 0
  right
  rw [← eq]
  refine h.fromOne v g yes ?_
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
lemma afterPair (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (diff : x 0 ≠ x 1) (ne : x 2 ≠ z) :
    FirstPay w C e B z (x 1) (x 2) ∧ x 1 < x 0 := by
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (a + 2) j p s f B q r) : q = 1 ∧ r = 1 := by
    have := g.fit _ _ _ _ _ _ d
    have := d.pos
    have := d.small
    have one : q = 1 := by omega
    subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim (diff (h.localFull g d).2.1)
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,d⟩ := h.windowAt v g ne
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  exact ⟨h.fromOne v g ne only,(h.localPart g d).2.2 le_rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n k m z : ℕ}

structure BaseRow (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends Preferred w C e z where
  maxSeen : ∃ i, weight e i = m
  top : ∀ i, weight e i ≤ m
  steady : Settled (weight e) ((cutoff B M).toNat + 4)

def BaseRowSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (PreferredSpec w C e z) ∧
  (∃ i, weight e i = m) ∧
  (∀ i, weight e i ≤ m) ∧
  (Settled (weight e) ((cutoff B M).toNat + 4))

lemma BaseRow.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    BaseRow w C e B M z m ↔ BaseRowSpec w C e B M z m := by
  unfold BaseRowSpec
  simp only [← Preferred.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace BaseRow
variable (v : BaseRow w C e B M z m)
include v
lemma short (i : ℕ) (l : n ≤ 4) : Seen (weight e) i n := v.steady.short i (by omega)
lemma present (i : ℕ) : Present (weight e) (weight e i) :=
  Often.present (v.short i (by decide : 1 ≤ 4)) (i := 0) (by decide)
lemma pair (i : ℕ) : CurlingWords.Pair (weight e) (weight e i) (weight e (i + 1)) :=
  Often.pair (v.short i (by decide : 2 ≤ 4)) (i := 0) (by decide)
lemma maximum : Present (weight e) m := by
  obtain ⟨i,rfl⟩ := v.maxSeen
  exact v.present i
end BaseRow
end Isolated

namespace Isolated
open F3Trace F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {i n q u n' q' : ℕ}
def second (n q : ℕ) := if q = 1 then n - 1 else n - q + 1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma secondLt (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) : weight e (second n q) < weight e u := by
  have pos := v.pos
  by_cases one : q = 1
  · subst q
    rw [second,ite_eq_left rfl,show u = n - 2 by omega]
    exact h.oneAfter v
  rw [second,ite_eq_right one,show u = n + 1 - 3 * q by omega]
  exact h.after v (by omega)
lemma partFacts (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) :
    Restored w (e (second n q + 1)) (e (u + 1)) (e (u + 1) - (e n + s - 3 * p)) ∧
    e (u + 1) - (e n + s - 3 * p) = (weight e (second n q) : ℤ) + (f - (e n - p + s)) := by
  have pos := v.pos
  have rest := v.restore h.layout.actual h.good
  have last : min n (n - q + 1 + 1) = second n q + 1 := by
    unfold second
    split
    · omega
    omega
  rw [show n + 1 + 1 - 3 * q = u + 1 by omega,last] at rest
  refine ⟨reverse rest,?_⟩
  rw [h.val]
  by_cases one : q = 1
  · subst q
    have back := v.back
    have next := v.next
    rw [show n - 1 + 1 = n by omega] at next
    rw [second,ite_eq_left rfl,show n - 1 + 1 = n by omega,show u + 1 = n - 1 by omega]
    omega
  have end_ := v.partialEnd rfl (by omega)
  rw [show n + 2 - 3 * q = u + 1 by omega,
    show n - q + 2 = n - q + 1 + 1 by omega] at end_
  have := v.next
  rw [second,ite_eq_right one]
  omega
lemma beforeBoth (v : F3Trace.Window w C e n j p s f B q 1)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 1) :
    Tail w w f f' (C.len + 1) ∧ w (f - (C.len + 1)) = 2 := by
  have lo := h.late (n - q + 1)
  have hi := h.late (n' - q' + 1)
  rw [← v.next] at lo
  rw [← v'.next] at hi
  have x := v.pay.copied.hit
  have y := v'.pay.copied.hit
  have cx := preceded h.layout.actual (flipStrong h.layout.best) h.layout.live x lo
  have cy := preceded h.layout.actual (flipStrong h.layout.best) h.layout.live y hi
  refine ⟨?_,by rwa [show f - (C.len + 1) = f - C.len - 1 by omega]⟩
  intro i l r
  by_cases last : -C.len ≤ i
  · exact x.same y i last r
  rw [show f + i = f - C.len - 1 by omega,show f' + i = f' - C.len - 1 by omega,cx,cy]

theorem partUnique (v : F3Trace.Window w C e n j p s f B q 1)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 1)
    (st : n + 1 = u + 3 * q) (st' : n' + 1 = u + 3 * q')
    (same : weight e (second n q) = weight e (second n' q')) : n = n' := by
  obtain ⟨u1,len⟩ := h.partFacts v st
  obtain ⟨u2,len'⟩ := h.partFacts v' st'
  have k := h.unique (h.secondLt v st) (h.secondLt v' st') same u1 u2
  rw [same] at len
  obtain ⟨cp,low⟩ := h.beforeBoth v v'
  have clip : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,ok⟩
    · omega
    exact ok
  have := v.pay.fork.before
  have := v.pay.fork.nn
  have := v'.pay.fork.nn
  exact h.atMostOne v.pay v'.pay v.late (by omega) (k := f - (e n - p + s))
    (by omega) (by omega) (by omega) (by omega) (by omega) cp low
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z k : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipSame (d : F3Trace.Window w C e n j p s f B q 1)
    (d' : F3Trace.Window w C e i j' p' s' f' B k 1)
    (same : weight e (n - q) = weight e (i - k))
    (next : weight e (second n q) = weight e (second i k)) : s = s' := by
  have := d.fits
  have := d'.fits
  have l : n + 1 = n + 1 - 3 * q + 3 * q := by omega
  have r : i + 1 = i + 1 - 3 * k + 3 * k := by omega
  obtain ⟨f1,e1⟩ := h.partFacts d l
  obtain ⟨f2,e2⟩ := h.partFacts d' r
  have eq := h.unique (h.secondLt d l) (h.secondLt d' r) next f1 f2
  have gap := ((h.literal _ _).mpr same).1
  rw [d.back,← d.next,d'.back,← d'.next] at gap
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma stopSix (word : Often (weight e) x 7) (a : x 1 = x 3) (b : x 2 = x 4)
    (c : x 3 = x 5) (d : x 4 = x 6) : False := by
  obtain ⟨i,_,cp⟩ := word 0
  apply h.cube_free (i + 1) 2 (by decide)
  intro t ht
  rw [Nat.add_assoc i 1 t,Nat.add_assoc i (1 + t) 2,cp _ (by omega),cp _ (by omega)]
  rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d
end Stream
end Isolated

section
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k N : ℤ}

structure Change (w : Line) (A C : Marker) (a c : ℤ) : Prop
    extends UntilEnd w A C a c where
  empty : ∀ i, a < i → i < c → ¬ A.ends w i
end F1Rows
end

section
namespace F1Rows
variable {w : Line} {A C D E H : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k l N : ℤ}

structure Direct (w : Line) (A C : Marker) (a c : ℤ) : Prop
    extends Change w A C a c where
  live : (piece A a c).recurs w
lemma Direct.span (f : Direct w A C a c) : LiveSpan w A C a c :=
  ⟨f.toChange.toUntilEnd,f.live⟩
lemma Slice.piece (h : Slice w A C a b c) : LiveSpan w A C b c :=
  span_inside h.span h.next.later.le h.internal h.next.hit
end F1Rows
end

namespace Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}

/- The alternative in which both markers can repeat -/

noncomputable def spots (w : Line) (C : Marker) (a b : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (b-a).toNat).filter (fun k => C.ends w (b-k))
noncomputable def tally (w : Line) (C : Marker) (a b : ℤ) : ℕ :=
  (spots w C a b).card
noncomputable def depth (w : Line) (C : Marker) (c b : ℤ) : ℕ :=
  tally w C (c-1) b
lemma spot {k : ℕ} : k ∈ spots w C a b ↔ a < b-k ∧ C.ends w (b-k) := by
  classical
  rw [spots, Finset.mem_filter, Finset.mem_range]
  exact and_congr (by omega) Iff.rfl
lemma initialSpot (u : LiveSpan w C A c b) : (b-c).toNat ∈ spots w C (c-1) b := by
  have := u.1.later
  exact spot.mpr ⟨by omega,by rw [show b-↑(b-c).toNat = c by omega]; exact u.1.fromA⟩
lemma depth_pos (u : LiveSpan w C A c b) : 0 < depth w C c b :=
  Finset.card_pos.mpr ⟨_,initialSpot u⟩
lemma spot_subset (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y)
    (le : b-c ≤ y-z) : spots w C (c-1) b ⊆ spots w C (z-1) y := by
  intro k hk
  obtain ⟨early,hit⟩ := spot.mp hk
  have cp := hit.copy (g.flip.chain u v le) (by omega) (by omega)
  rw [show y-(b-(b-k)) = y-k by omega] at cp
  exact spot.mpr ⟨by omega,cp⟩
lemma depth_le (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b ≤ depth w C z y ↔ b-c ≤ y-z := by
  constructor
  · intro le
    by_contra! gt
    have ss : spots w C (z-1) y ⊂ spots w C (c-1) b := by
      refine ⟨spot_subset g v u gt.le, ?_⟩
      intro bad
      have := (spot.mp (bad (initialSpot u))).1
      omega
    exact (not_lt_of_ge le) (Finset.card_lt_card ss)
  exact fun le => Finset.card_le_card (spot_subset g u v le)
lemma depth_eq (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b = depth w C z y ↔ b-c = y-z := by
  constructor
  · intro e
    exact le_antisymm ((depth_le g u v).mp e.le) ((depth_le g v u).mp e.ge)
  intro e
  exact le_antisymm ((depth_le g u v).mpr e.le) ((depth_le g v u).mpr e.ge)
lemma depth_step (s : Slice w C A a b c) :
    depth w C a c = depth w C b c + 1 := by
  have lt := s.next.later
  have le := s.internal
  have eq : spots w C (a-1) c = insert (c-a).toNat (spots w C (b-1) c) := by
    ext k
    rw [Finset.mem_insert,spot,spot]
    constructor
    · rintro ⟨lo,h⟩
      by_cases first : c-k = a
      · exact Or.inl (by omega)
      have := s.next.first _ (by omega) h
      exact Or.inr ⟨by omega,h⟩
    rintro (rfl | ⟨lo,h⟩)
    · exact spot.mp (initialSpot s.span)
    exact ⟨by omega,h⟩
  have no : (c-a).toNat ∉ spots w C (b-1) c := by
    intro hit
    have := (spot.mp hit).1
    omega
  unfold depth tally
  rw [eq, Finset.card_insert_of_notMem no]
lemma depth_one (u : Direct w C A c b) (g : EndPair w A C) : depth w C c b = 1 := by
  have lt := u.later
  have eq : spots w C (c-1) b = {(b-c).toNat} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro mem
      obtain ⟨lo,hit⟩ := spot.mp mem
      have := g.apart _ _ u.hit hit
      have := g.left.pos
      have := g.right.pos
      by_contra ne
      exact u.empty _ (by omega) (by omega) hit
    rintro rfl
    exact initialSpot u.span
  unfold depth tally
  rw [eq, Finset.card_singleton]
lemma split_depth (g : LivePair w A C) (u : LiveSpan w C A c b)
    (two : 2 ≤ depth w C c b) : ∃ x, Slice w C A c x b := by
  obtain ⟨x,h⟩ := g.oftenC.next c
  by_cases lt : x < b
  · exact ⟨x,u,h,lt⟩
  have r : Direct w C A c b := by
    refine ⟨⟨u.1,?_⟩,u.2⟩
    intro i lo hi hit
    have := h.first _ lo hit
    omega
  have := depth_one r g.toEndPair
  omega
end Alternating

namespace Isolated
open Alternating F1Rows
def Level (w : Line) (A C : Marker) (n : ℕ) (d : ℤ) : Prop :=
  ∃ a b, LiveSpan w A C a b ∧ depth w A a b = n ∧ b-a = d
noncomputable def countOf (w : Line) (A C : Marker) (S : Row) (u : ℕ) : ℕ := by
  classical
  exact if e : ∃ n, Level w A C n (u-S.span) then e.choose else 0
def literalStep (w : Line) (a b : ℤ) : ℤ × Line :=
  (b-a, fun i => if 0 ≤ i ∧ i < b-a then w (a+i) else 0)
def IsStep (w : Line) (A C : Marker) (k : ℕ) (s : ℤ × Line) : Prop :=
  ∃ a r b, Slice w A C a r b ∧ depth w A a b = k ∧ literalStep w a r = s
noncomputable def selfList (w : Line) (A C : Marker) (n i : ℕ) : ℤ × Line := by
  classical
  exact if e : ∃ s, IsStep w A C (n-i) s then e.choose else (0,fun _ => 0)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d r t : ℤ}
  {e : ℕ → ℤ} {n k i j u v : ℕ}
lemma Level.le (h : Level w A C n r) (s : Level w A C k t)
    (g : BestPair w A C) : n ≤ k ↔ r ≤ t := by
  obtain ⟨a,b,p,rfl,rfl⟩ := h
  obtain ⟨c,d,q,rfl,rfl⟩ := s
  exact depth_le g.flip p q
lemma Level.label (h : Level w A C n (u-S.span)) (g : BestPair w A C) :
    countOf w A C S u = n := by
  have ex : ∃ k, Level w A C k (u-S.span) := ⟨n,h⟩
  rw [countOf,dite_eq_left ex]
  exact le_antisymm ((ex.choose_spec.le h g).mpr le_rfl) ((h.le ex.choose_spec g).mpr le_rfl)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma visit (i : ℕ) : LiveSpan w A C (e i+S.span) (e (i+1)) :=
  h.layout.liveAC (h.layout.rest (h.step i) (h.late i))
    ((h.late i).trans (h.layout.firstA (h.step i).start (h.late i)).later.le)
lemma levelAt (i : ℕ) : Level w A C (depth w A (e i+S.span) (e (i+1)))
    (weight e i - S.span) :=
  ⟨_,_,h.visit i,rfl,by have := h.val i; omega⟩
lemma count_val (i : ℕ) :
    countOf w A C S (weight e i) = depth w A (e i+S.span) (e (i+1)) :=
  (h.levelAt i).label h.layout.best.toBestPair
lemma count_pos (i : ℕ) : 0 < countOf w A C S (weight e i) :=
  (h.count_val i).symm ▸ depth_pos (h.visit i)
lemma count_le (i j : ℕ) :
    countOf w A C S (weight e i) ≤ countOf w A C S (weight e j) ↔ weight e i ≤ weight e j := by
  rw [h.count_val,h.count_val,(h.levelAt i).le (h.levelAt j) h.layout.best.toBestPair]
  omega
lemma count_lt (i j : ℕ) :
    countOf w A C S (weight e i) < countOf w A C S (weight e j) ↔ weight e i < weight e j := by
  rw [← not_le,h.count_le,not_le]
lemma count_eq (i j : ℕ) :
    countOf w A C S (weight e i) = countOf w A C S (weight e j) ↔ weight e i = weight e j := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=weight e i),h.count_le,h.count_le]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows
variable {w : Line} {A C : Marker} {a b c d r s i j t : ℤ} {n k : ℕ}
lemma matchA (u : A.ends w a) (v : A.ends w c) (e : Block w w a c j)
    (l : a ≤ t) (h : t ≤ a+j) (m : A.ends w t) : A.ends w (c+(t-a)) := by
  intro z lo hi
  rw [m _ lo hi,add_assoc c]
  by_cases lt : t-a+z < 0
  · have f := u.same v (t-a+z) (by omega) lt
    rwa [show a+(t-a+z) = t+z by omega] at f
  have f := e (t-a+z) (by omega) (by omega)
  rwa [show a+(t-a+z) = t+z by omega] at f
lemma literal_eq (p : literalStep w a r = literalStep w c s) :
    SameReturn w a r c s := by
  have len : r-a = s-c := congrArg Prod.fst p
  refine ⟨len,?_⟩
  intro i l h
  simpa only [literalStep,ite_eq_left (And.intro l h),ite_eq_left (And.intro l (h.trans_eq len))]
    using congrFun (congrArg Prod.snd p) i
lemma self_step (g : BestPair w A C) (u : Slice w A C a r b) :
    selfList w A C (depth w A a b) 0 = literalStep w a r := by
  have ex : ∃ s, IsStep w A C (depth w A a b) s := ⟨_,a,r,b,u,rfl,rfl⟩
  rw [selfList,Nat.sub_zero,dite_eq_left ex]
  obtain ⟨c,s,d,v,count,eq⟩ := ex.choose_spec
  rw [← eq]
  have same := (depth_eq g.flip v.span u.span).mp count
  have other := (depth_eq g.flip v.piece u.piece).mp
    (by rw [depth_step u,depth_step v] at count; omega)
  have cp := g.chain v.span u.span same.le
  have := g.left.pos
  have := v.internal
  have le : s-c = r-a := by omega
  unfold literalStep
  apply Prod.ext le
  funext i
  dsimp only
  rw [← le]
  split
  · have x := cp (c-d+i) (by omega) (by omega)
    rwa [show d+(c-d+i) = c+i by omega,show b+(c-d+i) = a+i by omega] at x
  rfl
lemma self_next (u : Slice w A C a r b) (i : ℕ) :
    selfList w A C (depth w A a b) (i+1) = selfList w A C (depth w A r b) i := by
  unfold selfList
  rw [depth_step u,show depth w A r b+1-(i+1) = depth w A r b-i by omega]
lemma same_step (g : LivePair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a < t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    ∃ r s, Slice w A C a r b ∧ Slice w A C c s d ∧
      r-a = s-c ∧ r ≤ t ∧ Block w w r s (j-(r-a)) := by
  obtain ⟨r,x⟩ := g.oftenA.next a
  obtain ⟨s,y⟩ := g.oftenA.next c
  have f := x.first t lt hit
  have l := x.later
  have h := y.first _ (by omega : c < c+(r-a))
    (matchA u.1.fromA v.1.fromA e l.le (by omega) x.hit)
  have q := y.later
  have m := x.first _ (by omega : a < a+(s-c))
    (matchA v.1.fromA u.1.fromA e.flip q.le (by omega) y.hit)
  refine ⟨r,s,⟨u,x,by omega⟩,⟨v,y,by omega⟩,by omega,f,?_⟩
  intro i lo hi
  have z := e (r-a+i) (by omega) (by omega)
  rwa [show a+(r-a+i) = r+i by omega,show c+(r-a+i) = s+i by omega] at z

theorem read_self (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a ≤ t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
      ∀ i, i < depth w A a b - depth w A t b →
        selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i := by
  suffices aux : ∀ n : ℕ, t-a ≤ (n:ℤ) →
      depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
        ∀ i, i < depth w A a b - depth w A t b →
          selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i from
    aux (t-a).toNat (by omega)
  intro n
  induction n generalizing a c j with
  | zero =>
    intro hi
    have := depth_pos v
    rw [show a = t by omega]
    rw [sub_self,add_zero]
    exact ⟨by omega,by omega,fun i l => by omega⟩
  | succ n ih =>
    intro hi
    rcases lt.eq_or_lt with rfl|l
    · have := depth_pos v
      rw [sub_self,add_zero]
      exact ⟨by omega,by omega,fun i k => by omega⟩
    obtain ⟨r,s,p,q,eq,bound,copy⟩ := same_step g.toLivePair u v e past l rt le hit
    have := p.next.later
    obtain ⟨balance,short,same⟩ := ih p.piece q.piece copy (by omega) bound (by omega) (by omega)
    have := depth_step p
    have := depth_step q
    rw [show c+(t-a) = s+(t-r) by omega]
    refine ⟨by omega,by omega,?_⟩
    intro i lo
    cases i with
    | zero =>
        rw [self_step g p,self_step g q]
        unfold literalStep
        apply Prod.ext eq
        funext k
        dsimp only
        rw [← eq]
        split
        · exact e k (by omega) (by omega)
        rfl
    | succ i =>
      rw [self_next p,self_next q]
      exact same i (by omega)
end Isolated

namespace CurlingRotation
open CurlingComb

structure ForkList {α : Type*} (f : ℕ → α) (z t w : ℕ) : Prop where
  pos : 0 < t
  middle : t < w
  bigger : w < z
  outer : HasStep f (z-1) (z-t)
  same : Agree f (z-w) (t-1)
  diff : f (t-1) ≠ f (t-1+(z-w))
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}
lemma ForkList.unique (r : ForkList f z t w) (h : ForkList f z u w) : t = u := by
  have := r.pos
  have := h.pos
  rcases lt_trichotomy t u with l|e|l
  · exact (r.diff (h.same _ (by omega))).elim
  · exact e
  exact (h.diff (r.same _ (by omega))).elim
end CurlingRotation

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j x : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}
lemma self_shift (le : b ≤ z) (i : ℕ) :
    selfList w A C b i = selfList w A C z (i + (z-b)) := by
  unfold selfList
  rw [show z-(i+(z-b)) = b-i by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma read_return (prefixEq : Block w w (e v) (e n) j)
    (endLt : e n+j < e (n+1)) (lo : e v+S.span ≤ x)
    (hi : x < e (v+1)) (copied : x ≤ e v+j) (hit : A.ends w x) :
    countOf w A C S (weight e v) + depth w A (e n+(x-e v)) (e (n+1)) =
      countOf w A C S (weight e n) + depth w A x (e (v+1)) ∧
    countOf w A C S (weight e v) - depth w A x (e (v+1)) < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S (weight e v) - depth w A x (e (v+1)) →
        selfList w A C (countOf w A C S (weight e v)) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [h.count_val,h.count_val]
  rw [show e n+(x-e v) = e n+S.span+(x-(e v+S.span)) by omega]
  refine read_self h.layout.best.toBestPair (h.visit v) (h.visit n) (j:=j-S.span)
    ?_ (by omega) lo hi (by omega) hit
  intro k l r
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  rw [add_assoc,add_assoc]
  exact prefixEq _ (by omega) (by omega)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k x y : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}

structure LastOn (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v : ℕ) (x : ℤ) : Prop where
  start : e v+S.span ≤ x
  fine : x < e (v+1)
  hit : A.ends w x
  last : ∀ t, x < t → A.ends w t → e (v+1) ≤ t
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma last_on (v : ℕ) : ∃ x, LastOn w A C S e v x := by
  obtain ⟨x,l,r,m,t⟩ := h.layout.lastA (h.step v) (h.late v)
  exact ⟨x,l,r,m,t⟩
lemma one_left (s : LastOn w A C S e v x) : depth w A x (e (v+1)) = 1 := by
  have span := span_inside (h.visit v) s.start s.fine s.hit
  exact depth_one (show Direct w A C x (e (v+1)) from
    ⟨⟨span.1,fun t l r hit => r.not_ge (s.last _ l hit)⟩,span.2⟩) h.layout.best.toEndPair.flip
lemma last_before (s : LastOn w A C S e v x) (late : e (v+1)-C.len ≤ e v+j) :
    x ≤ e v+j := by
  have := h.layout.best.apart _ _ s.hit (h.step v).hit
  have := s.fine
  have := h.layout.best.left.pos
  omega

theorem read_edge (s : LastOn w A C S e v x) (pre : Block w w (e v) (e n) j)
    (past : e n+j < e (n+1)) (bound : e v+j < e (v+1))
    (edge : x ≤ e v+j) (lt : weight e v < weight e n) :
    (∀ i, i < countOf w A C S (weight e v)-1 →
        selfList w A C (countOf w A C S (weight e v)) i =
        selfList w A C (countOf w A C S (weight e n)) i) ∧
    ∃ r, e n+j < r ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e v)-1) =
      literalStep w (e n+(x-e v)) r := by
  obtain ⟨bal,_,cp⟩ := h.read_return pre past s.start s.fine edge s.hit
  rw [h.one_left s] at bal cp
  have inc := (h.count_lt v n).mpr lt
  have len := (h.layout.firstA (h.step v).start (h.late v)).room h.layout.best.toEndPair.flip
  have lo := s.start
  have atN := s.hit.copy pre.tail (by omega) edge
  rw [show e n+j-(e v+j-x) = e n+(x-e v) by omega] at atN
  have span := span_inside (h.visit n) (by omega) (by omega) atN
  obtain ⟨r,q⟩ := split_depth h.layout.best.toLivePair.flip span (by omega)
  refine ⟨cp,r,?_,?_⟩
  · by_contra! bad
    have := q.next.later
    have back := q.next.hit.copy pre.tail.flip (by omega) bad
    have := s.last _ (by omega) back
    omega
  have eq := self_step h.layout.best.toBestPair q
  have := h.count_pos v
  unfold selfList at eq ⊢
  rw [Nat.sub_zero] at eq
  rwa [show countOf w A C S (weight e n) - (countOf w A C S (weight e v)-1) =
    depth w A (e n+(x-e v)) (e (n+1)) by omega]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
  {e : ℕ → ℤ} {n q v i : ℕ}

structure SharedEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v n i : ℕ)
    (j : ℤ) : Prop where
  late : ∃ x, LastOn w A C S e v x ∧ x ≤ e v+j
  bound : e v+j < e (v+1)
  one : Block w w (e v) (e n) j
  two : Block w w (e v) (e i) j
  pre : e n+j < e (n+1)
  post : e i+j < e (i+1)
  diff : w (e n+j) ≠ w (e i+j)
lemma SharedEnd.flip (u : SharedEnd w A C S e v n i j) : SharedEnd w A C S e v i n j :=
  ⟨u.late,u.bound,u.two,u.one,u.post,u.pre,u.diff.symm⟩
noncomputable def TripFork (w : Line) (A C : Marker) (S : Row) (z t y : ℕ) : Prop :=
  ForkList (selfList w A C (countOf w A C S z))
    (countOf w A C S z) (countOf w A C S t) (countOf w A C S y)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipped (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    SharedEnd w A C S e (n-q) n i j := by
  obtain ⟨x,t⟩ := h.last_on (n-q)
  have cut := (u.clip.resolve_left (by omega)).2
  have := u.back
  have := u.next
  have hi := h.last_before t (j:=s) (by omega)
  have gap := u.pay.shift
  have e1 : Block w w (e (n-q)) (e n) j := fun k l b => u.fork.common.flip k l (by omega)
  have early : x ≤ e (n-q)+j := by
    by_contra! bad
    have eq := u.fork.common.flip (x-1-e (n-q)) (by have := r.nn; omega) (by omega)
    rw [show e (n-q)+(x-1-e (n-q)) = x-1 by omega,t.hit.low h.layout.best.left] at eq
    exact u.pay.gap _ (by omega) (by omega) eq.symm
  exact ⟨⟨x,t,early⟩,by have := u.fork.before; omega,e1,
    fun k l b => (e1 k l b).trans (r.common k l b),r.bound,r.before,by rw [r.high,r.low]; decide⟩
lemma share_le (u : SharedEnd w A C S e v n i j) : weight e v ≤ weight e i := by
  obtain ⟨x,t,l⟩ := u.late
  have le := (h.read_return u.two u.post t.start t.fine l t.hit).2.1
  rw [h.one_left t] at le
  exact (h.count_le _ _).mp (by omega)
lemma share_ne (u : SharedEnd w A C S e v n i j) : weight e n ≠ weight e i := by
  intro eq
  obtain ⟨x,t,l⟩ := u.late
  have lo := t.start
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  have := u.pre
  exact u.diff (((h.literal n i).mpr eq).2 j (by omega) (by omega))

theorem share_fork (u : SharedEnd w A C S e v n i j)
    (mid : weight e v < weight e n) (big : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e v) (weight e n) := by
  obtain ⟨x,t,l⟩ := u.late
  obtain ⟨a,r,hr,eqr⟩ := h.read_edge t u.one u.pre u.bound l mid
  obtain ⟨b,d,hd,eqd⟩ := h.read_edge t u.two u.post u.bound l (mid.trans big)
  have sm := (h.count_lt v n).mpr mid
  have lg := (h.count_lt n i).mpr big
  have pos := h.count_pos v
  refine ⟨pos,sm,lg,?_,?_,?_⟩
  · intro k lo
    exact (b k (by omega)).symm.trans (self_shift (sm.trans lg).le k)
  · intro k lo
    exact (b k lo).symm.trans ((a k lo).trans (self_shift lg.le k))
  intro bad
  rw [← self_shift lg.le,eqr,eqd] at bad
  have same := (literal_eq bad).2 (e v+j-x) (by omega) (by omega)
  rw [show e i+(x-e v)+(e v+j-x) = e i+j by omega,
    show e n+(x-e v)+(e v+j-x) = e n+j by omega] at same
  exact u.diff same.symm

theorem clipped_le (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    weight e (n-q) ≤ weight e i ∧ weight e (n-q) < weight e n ∧ weight e n ≠ weight e i :=
  ⟨h.share_le (h.clipped u r),h.higher u,h.share_ne (h.clipped u r)⟩
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {q t y z b u v : ℕ}
def ClipPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (q z t y : ℕ) : Prop :=
  ∃ n j p s f, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n-q) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j
lemma FirstPay.clip (p : FirstPay w C e B z t y) : ClipPay w C e B 1 z t y := p.pay
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clip_le (p : ClipPay w C e B q z t y) : t ≤ z ∧ t < y ∧ y ≠ z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_le d r
lemma clip_flip (p : ClipPay w C e B q z t y) (lo : t < z) (hi : z < y) :
    TripFork w A C S y t z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.share_fork (h.clipped d r).flip lo hi

theorem first_le (p : FirstPay w C e B z t y) : t ≤ z ∧ t < y ∧ y ≠ z :=
  h.clip_le p.clip
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u y z : ℕ}
def LocalOnly (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (n : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r → q = 1
lemma Chosen.twoLocal (g : Chosen w C e B x a 2) : LocalOnly w C e B (a + 2) := by
  intro _ _ _ _ _ _ d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma onlyClip (g : Chosen w C e B x a n) (loc : LocalOnly w C e B (a + n))
    (diff : x (n - 2) ≠ x (n - 1))
    (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 ∧ r = 1 := by
  have one := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (diff (h.localFull g d).2.1)
  exact ⟨rfl,rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c d i t u y z : ℕ}
lemma twoOften (p : CurlingWords.Pair D a b) :
    Often D (fun i => if i = 0 then a else b) 2 := by
  intro N
  obtain ⟨j,l,x,y⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact x
  exact y
lemma threeOften (p : Triple D a b c) :
    Often D (fun i => if i = 0 then a else if i = 1 then b else c) 3 := by
  intro N
  obtain ⟨j,l,x,y,r⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact x
  · exact y
  exact r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma pickPair (p : CurlingWords.Pair (weight e) a b) :
    ∃ x i, Often (weight e) x 3 ∧ x 0 = a ∧ x 1 = b ∧ Chosen w C e B x i 2 := by
  obtain ⟨x,o,g,least⟩ := (twoOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),v⟩
lemma increasingPair (v : Preferred w C e z) (p : CurlingWords.Pair (weight e) a b)
    (lt : a < b) : Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ : x 2 = z := by
    by_contra bad
    have := (h.afterPair v g (by omega) bad).2
    omega
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
end Stream
end Isolated

namespace CurlingLaps
abbrev Place := ℕ × ℕ
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t y z : ℕ}
lemma BaseRow.triple (v : BaseRow w C e B M z m) (i : ℕ) :
    Triple (weight e) (weight e i) (weight e (i + 1)) (weight e (i + 2)) :=
  Often.triple (v.short i (by decide : 3 ≤ 4)) (i := 0) (by decide)
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b c i k m n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma pickTriple (p : Triple (weight e) a b c) :
    ∃ x i, Often (weight e) x 4 ∧ x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ Chosen w C e B x i 3 := by
  obtain ⟨x,o,g,least⟩ := (threeOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),g 2 (by decide),v⟩
lemma threeLocal (u : Chosen w C e B x a 3) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (a + 3) := by
  intro j p l f q r d
  have := d.pos
  have := u.fit _ _ _ _ _ _ d
  have := d.small
  by_contra diff
  have eq : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest u d (by decide)).copies 0 (by omega) (by decide))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {a b i k n q q' r t u x y z : ℕ}
def slotIndex (n q r : ℕ) := if r = 0 then n - 3 * q else second n q
def Slot (e : ℕ → ℤ) (n q r k t a : ℕ) :=
  r = k ∧ weight e (n - q) = t ∧ weight e (slotIndex n q r) = a
def Via (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :=
  ∃ p s f q, F3Trace.Window w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

def ViaSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) : Prop :=
  ∃ p s f q, F3Trace.WindowSpec w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

lemma Via.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :
    Via w C e B k t a n j ↔ ViaSpec w C e B k t a n j := by
  unfold Via ViaSpec
  simp only [← F3Trace.Window.iff_spec]

structure SelectAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop where
  hit : ∃ j, Via w C e B k t a n j
  unique : ∀ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    price w C e B t ≤ price w C e B (weight e i) → Via w C e B k t a n j

def SelectAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop :=
  (∃ j, ViaSpec w C e B k t a n j) ∧
  (∀ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    costOf w C e B t ≤ costOf w C e B (weight e i) → ViaSpec w C e B k t a n j)

lemma SelectAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) :
    SelectAt w C e B k t a n ↔ SelectAtSpec w C e B k t a n := by
  unfold SelectAtSpec
  simp only [← Via.iff_spec, ← ForkAt.iff_spec, ← costOf_eq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

def Selection (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :=
  ∃ n, SelectAt w C e B k t a n ∧ weight e n = y

def SelectionSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) : Prop :=
  ∃ n, SelectAtSpec w C e B k t a n ∧ weight e n = y

lemma Selection.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :
    Selection w C e B k t a y ↔ SelectionSpec w C e B k t a y := by
  unfold Selection SelectionSpec
  simp only [← SelectAt.iff_spec]

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectOffset (d : F3Trace.Window w C e n j p s f B q k)
    (d' : F3Trace.Window w C e i j' p' s' f' B q' k)
    (cmp : weight e (n - q) = weight e (i - q'))
    (aux : weight e (slotIndex n q k) = weight e (slotIndex i q' k)) : s = s' := by
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := d.fits
    have := d'.fits
    have src : weight e (n - 3 * q) = weight e (i - 3 * q') := aux
    have eq := h.unique (h.completeLess d) (h.completeLess d') src
      (d.completeFrom h.layout.actual h.good rfl (by omega))
      (d'.completeFrom h.layout.actual h.good rfl (by omega))
    have gap := ((h.literal _ _).mpr cmp).1
    omega
  exact h.clipSame d d' cmp aux
lemma sameOffer (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (l : Via w C e B k t a n j) (r' : Via w C e B k t a i j') : False := by
  obtain ⟨_,s,_,q,g,c1,b1⟩ := l
  obtain ⟨_,s',_,q',g',c2,b2⟩ := r'
  have cmp := c1.trans c2.symm
  have eq := h.selectOffset g g' cmp (b1.trans b2.symm)
  have fork := h.moveFork g'.fork (x := i) (y := n - q) rfl cmp.symm
  rw [← eq] at fork
  rcases g.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (g.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma viaPrice (d : Via w C e B k t a n j) :
    price w C e B t < price w C e B (weight e n) := by
  obtain ⟨_,_,_,_,g,rfl,_⟩ := d
  exact h.forkPrice g.fork
lemma selectPrice (p : Selection w C e B k t a y) :
    price w C e B t < price w C e B y := by
  obtain ⟨_,d,rfl⟩ := p
  exact h.viaPrice (Classical.choose_spec d.hit)
lemma cheapestVia (p : Selection w C e B k t a y) (d : Via w C e B k t a n j) :
    price w C e B y ≤ price w C e B (weight e n) := by
  obtain ⟨i,g,rfl⟩ := p
  by_contra! lt
  obtain ⟨l,fork⟩ := h.priceFork lt
  exact h.sameOffer fork (g.unique _ _ fork (h.viaPrice d).le) d
lemma selected (p : Selection w C e B k t a y) (r' : Selection w C e B k t a x) :
    y = x := by
  obtain ⟨i,g,rfl⟩ := p
  obtain ⟨n,d,rfl⟩ := r'
  obtain ⟨_,v⟩ := g.hit
  obtain ⟨_,u'⟩ := d.hit
  exact h.priceEq (le_antisymm (h.cheapestVia ⟨i,g,rfl⟩ u') (h.cheapestVia ⟨n,d,rfl⟩ v))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i k n q r t u v y z : ℕ}
lemma via_of_slot (d : F3Trace.Window w C e n j p s f B q r)
    (g : Slot e n q r k t a) : Via w C e B k t a n j := by
  obtain ⟨rfl,cmp,src⟩ := g
  exact ⟨p,s,f,q,d,cmp,src⟩
lemma Chosen.oneSlot (g : Chosen w C e B x i n) (pos : 0 < n) (last : x (n - 1) = t) :
    Slot e (i + n) 1 1 1 t t := by
  have cmp : weight e (i + n - 1) = t := by
    rw [show i + n - 1 = i + (n - 1) by omega,g.text _ (by omega),last]
  exact ⟨rfl,cmp,by simpa [slotIndex,second] using cmp⟩
lemma Selection.present (d : Selection w C e B k t a y) : ∃ i, weight e i = y := by
  obtain ⟨i,_,eq⟩ := d
  exact ⟨i,eq⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma bySlot (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k t a) : Selection w C e B k t a (x n) := by
  obtain ⟨j,_,_,_,_,_,d⟩ := h.windowAt row g ne
  refine ⟨i + n,⟨⟨j,via_of_slot d (only _ _ _ _ _ _ d)⟩,?_⟩,g.text _ le_rfl⟩
  intro l j fork _
  obtain ⟨_,_,_,_,_,u'⟩ := g.offers l j fork
  exact via_of_slot u' (only _ _ _ _ _ _ u')
lemma byOther (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (base : Selection w C e B k z a y)
    (options : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k z a ∨ Slot e (i + n) q r c y b) :
    x n = y ∨ Selection w C e B c y b (x n) := by
  obtain ⟨l,d,eq⟩ := base
  subst y
  have le : price w C e B (weight e l) ≤ price w C e B (weight e (i + n)) := by
    obtain ⟨_,_,_,_,_,_,pay⟩ := h.windowAt row g ne
    rcases options _ _ _ _ _ _ pay with left|right
    · exact h.cheapestVia ⟨l,d,rfl⟩ (via_of_slot pay left)
    exact (h.viaPrice (via_of_slot pay right)).le
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl ((g.text _ le_rfl).symm.trans (h.priceEq eq).symm)
  have aux (u : ℕ) (j : ℤ)
      (fork : ForkAt w C (e (i + n)) (e (i + n + 1)) (e u) (e (u + 1)) j)
      (high : price w C e B (weight e l) ≤ price w C e B (weight e u)) :
      Via w C e B c (weight e l) b (i + n) j := by
    obtain ⟨p,s,f,q,r,pay⟩ := g.offers _ _ fork
    rcases options _ _ _ _ _ _ pay with left|right
    · obtain ⟨j',via⟩ := d.hit
      have paid := via_of_slot pay left
      obtain ⟨_,_,_,q',d1,cmp1,src1⟩ := paid
      obtain ⟨_,_,_,q'',d2,cmp2,src2⟩ := via
      have offset := h.selectOffset d1 d2 (cmp1.trans cmp2.symm) (src1.trans src2.symm)
      have ref := h.moveFork d2.fork (x := l) (y := i + n - q') rfl (cmp2.trans cmp1.symm)
      rw [← offset] at ref
      have late := d1.pay.shift
      have lt' : price w C e B (weight e u) < price w C e B (weight e l) := by
        apply h.forkPrice (j := j)
        refine ⟨h.step _,h.step _,fork.nn,by have := ref.bound; omega,fork.before,?_,?_,fork.low⟩
        · intro a lo hi
          exact (ref.common _ lo (hi.trans_le late)).trans
            ((d1.fork.common _ lo (hi.trans_le late)).symm.trans (fork.common _ lo hi))
        rcases late.eq_or_lt with hit|strict
        · rw [hit]
          exact ref.high
        exact (ref.common _ fork.nn strict).trans
          ((d1.fork.common _ fork.nn strict).symm.trans fork.high)
      exact False.elim (lt'.not_ge high)
    exact via_of_slot pay right
  obtain ⟨j',fork⟩ := h.priceFork lt
  exact Or.inr ⟨i + n,⟨⟨j',aux l j' fork le_rfl⟩,aux⟩,g.text _ le_rfl⟩
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {B M L j k : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n a b z m y v : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_price (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (q : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) k) (l : j < k) :
    price w C e B (weight e b) < price w C e B (weight e a) := by
  apply h.forkPrice (j:=j)
  exact ⟨p.left,q.left,p.nn,p.bound,by have := q.bound; omega,
    fun t lt hi => (p.common _ lt hi).trans (q.common _ lt (hi.trans l)).symm,
    p.high,(q.common _ p.nn l).trans p.low⟩
lemma in_last (d : FirstPay w C e B z z v)
    (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (tag : weight e i = z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    e (i+1) < e i + j + C.len := by
  obtain ⟨n,_,_,s,_,win,cmp,rfl,_⟩ := d.pay
  have base := cmp.trans tag.symm
  have f := h.moveFork win.fork (x:=n) (y:=i) rfl base
  have order := le_of_not_gt fun lt => le.not_gt (h.split_price p f lt)
  have := ((h.literal _ _).mpr base).1
  have := win.next
  have := win.back
  have := (win.clip.resolve_left (by omega)).2
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n p t v y z : ℕ}

structure FirstRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop where
  row : BaseRow w C e B M z m
  pay : FirstPay w C e B z z v
  pick : Selection w C e B 1 z z v
  lt : z < v
  le : v ≤ m

def FirstRiseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (FirstPaySpec w C e B z z v) ∧
  (SelectionSpec w C e B 1 z z v) ∧
  (z < v) ∧
  (v ≤ m)

lemma FirstRise.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    FirstRise w C e B M z v m ↔ FirstRiseSpec w C e B M z v m := by
  unfold FirstRiseSpec
  simp only [← BaseRow.iff_spec, ← FirstPay.iff_spec, ← Selection.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordOrder (o : Often (weight e) x n) (i p : ℕ) (pos : 0 < p) (fit : i + 3 * p ≤ n)
    (eq : ∀ r, 0 < r → r < 2 * p → x (i + r) = x (i + p + r)) : x i < x (i + p) := by
  obtain ⟨a,_,g⟩ := o 0
  have lt := h.ordered (a + i) p pos (by
    intro r l hi
    rw [Nat.add_assoc a i r,Nat.add_assoc a i p,Nat.add_assoc a (i + p) r,
      g _ (by omega),g _ (by omega)]
    exact eq _ l hi)
  rwa [Nat.add_assoc a i p,g i (by omega),g _ (by omega)] at lt
lemma wordDouble (g : Chosen w C e B x i n) (len : 2 ≤ n)
    (high : x (n - 1) ≤ x (n - 2)) : x n ≠ x (n - 1) := by
  intro eq
  have lt := h.ordered (i + (n - 2)) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega,show i + (n - 2) + 1 = i + (n - 1) by omega,
      show i + (n - 1) + 1 = i + n by omega,g.text _ (by omega),g.text _ le_rfl,eq])
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,g.text _ (by omega),
    g.text _ (by omega)] at lt
  omega
lemma highBase (row : Preferred w C e z) (l : Present (weight e) a) (gt : z < a) :
    CurlingWords.Pair (weight e) a z := by
  obtain ⟨b,d,rfl|other⟩ := h.firstFollower row l
  · exact d.seen
  exact False.elim (gt.not_ge (h.first_le other).1)
lemma localBase (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (diff : x (n - 2) ≠ x (n - 1))
    (gt : z < x (n - 1)) : x n = z := by
  by_contra ne
  have pay := h.fromOne row g ne (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  exact gt.not_ge (h.first_le pay).1
lemma localUp (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) :
    FirstPay w C e B z z (x n) ∧ Selection w C e B 1 z z (x n) := by
  have ne : x n ≠ z := by rw [← last]; exact h.wordDouble g len (by omega)
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (i + n) j p s f B q r) : q = 1 ∧ r = 1 :=
    h.onlyClip g loc (by omega) d
  have pay := h.fromOne row g ne only
  rw [last] at pay
  refine ⟨pay,h.bySlot row g ne ?_⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := only j p s f q r d
  exact g.oneSlot (by omega) last
lemma nextUp (d : FirstRise w C e B M z v m) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) : x n = v :=
  h.selected (h.localUp d.row.toPreferred g loc len gt last).2 d.pick

theorem highTriple (d : FirstRise w C e B M z v m) (l : Present (weight e) a)
    (gt : z < a) : Triple (weight e) a z v := by
  obtain ⟨x,i,o,left,right,g⟩ := h.pickPair (h.highBase d.row.toPreferred l gt)
  have end_ := h.nextUp d g g.twoLocal le_rfl (show z < x 0 by omega) right
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [left,right,end_] at tr
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j m n r t u v z : ℕ}

structure Interior (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends FirstRise w C e B M z v m where
  below : v < m

def InteriorSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z v m) ∧
  (v < m)

lemma Interior.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Interior w C e B M z v m ↔ InteriorSpec w C e B M z v m := by
  unfold InteriorSpec
  simp only [← FirstRise.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma NewEnd.copy (p : NewEnd D i n) (hi : D i ≤ D j)
    (same : ∀ r, r ≤ n → D (j + 1 + r) = D (i + 1 + r))
    (seen : Seen D j (n + 2)) : NewEnd D j n := by
  have := p.pos
  refine ⟨p.pos,?_,?_,?_,seen⟩
  · rw [same n le_rfl]
    exact p.high.trans_le hi
  · intro r l
    rw [same r l.le,same n le_rfl]
    exact p.diff r l
  have prior := same (n - 1) (by omega)
  rw [show j + 1 + (n - 1) = j + n by omega,show i + 1 + (n - 1) = i + n by omega] at prior
  rw [prior,same n le_rfl]
  exact p.rise
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma liftFresh (row : BaseRow w C e B M z m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    ∃ j, NewEnd (weight e) j n ∧ weight e j = m ∧
      ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + 1 + r) := by
  obtain ⟨u,hit⟩ := row.maxSeen
  have go (N : ℕ) := h.raiseNew p (u := u) (by rwa [hit]) N
  obtain ⟨j,_,le,same⟩ := go 0
  have eq := le_antisymm (row.top j) (hit.ge.trans le)
  refine ⟨j,p.copy ((row.top i).trans eq.ge) same ?_,eq,same⟩
  intro N
  obtain ⟨a,l,ha,d⟩ := go N
  refine ⟨a,l,?_⟩
  intro r hr
  cases r with
  | zero => exact (le_antisymm (row.top a) (hit.ge.trans ha)).trans eq.symm
  | succ r =>
    change weight e (a + (r + 1)) = weight e (j + (r + 1))
    rw [show a + (r + 1) = a + 1 + r by omega,show j + (r + 1) = j + 1 + r by omega,
      d _ (by omega),same _ (by omega)]
lemma prefixRise (d : Interior w C e B M z v m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    weight e (i + 1) = z ∧ weight e (i + 2) = v := by
  obtain ⟨j,q,top,copy⟩ := h.liftFresh d.row p low
  have := d.lt
  have := d.below
  have := p.pos
  obtain ⟨a,_,a0,a1,a2⟩ := h.highTriple d.toFirstRise d.row.maximum (by omega) 0
  have s : NewEnd (weight e) a 1 :=
    ⟨by decide,show weight e (a + 2) < weight e a by omega,
      fun r l => by rw [show r = 0 by omega]; exact ne_of_lt (show weight e (a + 1) < weight e (a + 2) by omega),
      show weight e (a + 1) < weight e (a + 2) by omega,d.row.short _ (by decide)⟩
  have left (r : ℕ) (l : r ≤ n) : weight e (j + 1 + r) < weight e a := by
    rw [copy r l,a0]
    exact low r l
  have right (r : ℕ) (l : r ≤ 1) : weight e (a + 1 + r) < weight e j := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a1 (by omega)
    exact lt_of_eq_of_lt a2 (by omega)
  have eq := h.sameNew q s left right
  exact ⟨(copy 0 (by omega)).symm.trans ((eq 0 (by omega) (by decide)).trans a1),
    (copy 1 (by omega)).symm.trans ((eq 1 (by omega) le_rfl).trans a2)⟩
lemma onlyValley (d : Interior w C e B M z v m)
    (p : Triple (weight e) a b c) (lo : b < c) (hi : c < a) : b = z ∧ c = v := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  have := d.row.top i
  have path : Ascent (weight e) i 1 := by
    refine ⟨by decide,show weight e (i + 2) < weight e i by omega,?_,d.row.short _ (by decide)⟩
    intro r l
    rw [show r = 0 by omega]
    change weight e (i + 1) < weight e (i + 2)
    omega
  have low (r : ℕ) (l : r ≤ 1) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  have := h.prefixRise d path.newEnd low
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma abovePair (row : Preferred w C e z)
    (p : CurlingWords.Pair (weight e) a b) (diff : a ≠ b) (high : z < b) :
    Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ := h.localBase row g g.twoLocal (show x 0 ≠ x 1 by omega)
    (show z < x 1 by omega)
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma aboveFour (d : FirstRise w C e B M z v m) (p : CurlingWords.Pair (weight e) a b)
    (diff : a ≠ b) (high : z < b) (lead : a ≠ z) : Four (weight e) a b z v := by
  obtain ⟨x,i,o,l,r,u,g⟩ := h.pickTriple (h.abovePair d.row.toPreferred p diff high)
  have loc := h.threeLocal g (by omega)
  have last := h.nextUp d g loc (by decide) (show z < x 1 by omega) u
  intro N
  obtain ⟨j,k,eq⟩ := o N
  exact ⟨j,k,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,
    (eq 2 (by decide)).trans u,(eq 3 (by decide)).trans last⟩
lemma lowFollowing (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (high : z < a) (lo : b < z) :
    ∃ y, Triple (weight e) a b y ∧ a ≤ y ∧ FirstPay w C e B z b y := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have ne : x 2 ≠ z := by
    intro eq
    rw [eq] at tr
    exact lo.ne (h.onlyValley d tr lo high).1
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [r] at pay
  refine ⟨_,tr,?_,pay⟩
  by_contra! small
  exact lo.ne (h.onlyValley d tr (h.first_le pay).2.1 small).1
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i j k m n r t u v y z : ℕ}
def gapDepth (B M : ℤ) := (cutoff B M).toNat + 8
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem flipUnique (p : FirstPay w C e B z a y) (q : FirstPay w C e B z b y)
    (l : a < z) (r : b < z) (hi : z < y) : a = b := by
  have eq := CurlingRotation.ForkList.unique (h.clip_flip p.clip l hi) (h.clip_flip q.clip r hi)
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := q.pay
  exact (h.count_eq _ _).mp eq
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
def reach (B M : ℤ) := 16 * gapDepth B M + 128

structure Spaced (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Interior w C e B M z v m where
  fixed : Settled (weight e) (reach B M)
  near : ∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m

def SpacedSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (InteriorSpec w C e B M z v m) ∧
  (Settled (weight e) (reach B M)) ∧
  (∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m)

lemma Spaced.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Spaced w C e B M z v m ↔ SpacedSpec w C e B M z v m := by
  unfold SpacedSpec
  simp only [← Interior.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩
namespace Spaced
variable (d : Spaced w C e B M z v m)
include d
lemma seen (i : ℕ) (len : n ≤ 16 * gapDepth B M + 128) : Seen (weight e) i n :=
  d.fixed.short i len
lemma firstAfter (p : ℕ → Prop) (hit : p m) (i : ℕ) :
    ∃ n, n < gapDepth B M ∧ p (weight e (i + n)) ∧ ∀ r, r < n → ¬ p (weight e (i + r)) := by
  obtain ⟨k,l,top⟩ := d.near i
  obtain ⟨n,yes,no⟩ := leastIndex (fun j => p (weight e (i + j))) ⟨k,by rwa [top]⟩
  have le : n ≤ k := le_of_not_gt fun lt => no k lt (by rwa [top])
  exact ⟨n,by omega,yes,no⟩
end Spaced
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C E H : Marker} {R S : Row} {B M L N : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k n u t v z : ℕ}

structure Flag (D : ℕ → ℕ) (z v u : ℕ) : Prop where
  lt : z < v
  high : v < D u
  first : D (u + 1) = z
  last : D (u + 2) = v
  seen : Seen D u 3

structure SpanTo (D : ℕ → ℕ) (z v t i k : ℕ) : Prop where
  pos : 0 < k
  start : v < D i
  first : D (i + 1) = v
  low : ∀ r, r < k → D (i + 1 + r) ≤ v
  high : v < t
  last : D (i + 1 + k) = t
  left : D (i + 1 + k + 1) = z
  right : D (i + 1 + k + 2) = v
  seen : Seen D i (k + 2 + 2)
lemma Flag.ascent (p : Flag D z v u) : Ascent D u 1 := by
  refine ⟨by decide,lt_of_eq_of_lt p.last p.high,?_,p.seen⟩
  intro r l
  rw [show r = 0 by omega]
  change D (u + 1) < D (u + 2)
  rw [p.first,p.last]
  exact p.lt
lemma endingLate (h : LateWord w H) (live : E.recurs w) (le : H.len ≤ E.len)
    (final_ : H.ends w E.stop)
    (fits : ∀ t x, N ≤ t → E.ends w t → H.ends w x → x < t → x ≤ t - E.len) :
    OnlyAtEnd w H E N := by
  obtain ⟨K,hard⟩ := h.hard
  have last (t : ℤ) (p : E.ends w t) : H.ends w t := final_.transfer p le
  refine ⟨⟨live,h.pos.trans_le le,?_,max K N,?_⟩,last,fits⟩
  · have eq := final_ (-1) (by have := h.pos; omega) (by omega)
    rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
    exact eq.symm
  intro t l p d sq
  have hit := last t p
  have prior := hit.transfer sq.tail.flip (hard _ (by omega) hit d sq)
  have := sq.1
  have := fits t _ (by omega) p prior (by omega)
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanLive (p : Seen (weight e) i (n + 2)) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + (n + 2) = i + 1 + n + 1 by omega]
  omega
lemma flagBlock (p : Flag (weight e) z v u) (l : weight e (b + 1) = z)
    (r : weight e (b + 2) = v) :
    e (u + 3) - e (u + 1) = e (b + 3) - e (b + 1) ∧
      Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1)) := by
  have left := p.first.trans l.symm
  have right := p.last.trans r.symm
  have a1 := ((h.literal _ _).mpr left).1
  have a2 := ((h.literal _ _).mpr right).1
  change e (u + 2) - e (u + 1) = e (b + 2) - e (b + 1) at a1
  change e (u + 3) - e (u + 2) = e (b + 3) - e (b + 2) at a2
  refine ⟨by omega,?_⟩
  have pair := h.printedCopy (i := u + 1) (j := b + 1) (n := 2) (by
    intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact left
    exact right)
  change Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1) + C.len) at pair
  exact pair.sub (by have := h.layout.best.right.pos; omega)
lemma flagEnd (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v t i k)
    (le : weight e u ≤ t) :
    (crest A S e u 1).len ≤ (crest A S e i (k + 2)).len ∧
    (crest A S e u 1).ends w (crest A S e i (k + 2)).stop := by
  let b := i + 1 + k
  have hi : weight e u ≤ weight e b := le.trans d.last.ge
  have cp := (h.highIff u b).mpr hi
  have room := h.thresholdRoom (i := i + 1) (n := k) hi
  change e (u + 1) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 1)) - e (i + 1) + C.len at room
  rw [show i + 1 + (k + 1) = b + 1 by unfold b; omega] at room
  have left := h.crestSpan i (k + 2)
  change e (i + 1 + (k + 2) + 1) - e (i + 1) + C.len ≤ e (i + 1 + (k + 2) + 1) -
    (e i + S.span) + A.len at left
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega] at left
  obtain ⟨len,tail⟩ := h.flagBlock p (b := b) d.left d.right
  change e (u + 3) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 2) + 1) - (e i + S.span) +
    A.len ∧ Tail w w (e (u + 3)) (e (i + 1 + (k + 2) + 1)) (e (u + 3) - (e u + S.span) + A.len)
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega]
  refine ⟨by omega,?_⟩
  change Tail w w (e (u + 1)) (e (b + 1)) (e (u + 1) - (e u + S.span) + A.len) at cp
  intro j lo up
  by_cases right : e (u + 1) ≤ e (u + 3) + j
  · exact tail j (by omega) up
  have eq := cp (e (u + 3) - e (u + 1) + j) (by omega) (by omega)
  rwa [show e (u + 1) + (e (u + 3) - e (u + 1) + j) = e (u + 3) + j by omega,
    show e (b + 1) + (e (u + 3) - e (u + 1) + j) = e (b + 3) + j by omega] at eq
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {a b c i j k n r u v y z : ℕ}
def flagLimit (A : Marker) (S : Row) (e : ℕ → ℤ) (u i k : ℕ) :=
  e 1 + (crest A S e u 1).len + (crest A S e i (k + 2)).len
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma placedHigh (g : Placed w A S e i n a) (pos : 0 < a) :
    weight e i ≤ weight e (a - 1) := by
  rw [← h.highIff,show a - 1 + 1 = a by omega]
  exact g.start
lemma noEarlierFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (f : Placed w A S e u 1 b) (pb : 0 < b) (lt : b + 2 < a + (k + 2) + 1) :
    b + 2 < a := by
  have ha := d.start.trans_le (h.placedHigh g pa)
  have hb := p.high.trans_le (h.placedHigh f pb)
  have f0 : weight e b = z := (f.steps 0 (by decide)).trans p.first
  have f1 : weight e (b + 1) = v := (f.steps 1 le_rfl).trans p.last
  have g0 : weight e a = v := (g.steps 0 (by omega)).trans d.first
  have := p.lt
  by_contra! bad
  by_cases low : b < a
  · rcases show a - 1 = b ∨ a - 1 = b + 1 by omega with eq|eq
    · rw [eq] at ha
      omega
    rw [eq] at ha
    omega
  by_cases same : b = a
  · subst b
    omega
  have prior := g.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at prior
  have bound := d.low (b - 1 - a) (by omega)
  omega

theorem terminalFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (le : weight e u ≤ y) :
    OnlyAtEnd w (crest A S e u 1) (crest A S e i (k + 2)) (flagLimit A S e u i k) := by
  obtain ⟨room,last⟩ := h.flagEnd p d le
  have flag := h.crestLate p.ascent
  apply endingLate flag (h.spanLive d.seen) room last
  intro t x l cp f lt
  by_contra! bad
  unfold flagLimit at l
  have := flag.pos
  obtain ⟨a,pa,ea,left,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  change e (b + 2) = x at eb
  have early := h.noEarlierFlag p d g pa h' pb (h.inc.lt_iff_lt.mp (by omega))
  have before := h.inc early
  have : e (b+1+1) = e (b+2) := rfl
  have clean := (h.cleanThreshold i).2.2 _ _ g.start (h.step (b + 1)).hit before
  omega
lemma placedLow (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (q : SpanTo (weight e) z v c j n) (f : Placed w A S e j (n + 2) b)
    (end_ : a + (k + 2) + 1 = b + (n + 2) + 1) : a ≤ b := by
  by_contra! bad
  have hi := d.start.trans_le (h.placedHigh g pa)
  have eq := f.steps (a - 1 - b) (by omega)
  rw [show b + (a - 1 - b) = a - 1 by omega] at eq
  have := q.low (a - 1 - b) (by omega)
  omega

theorem sameSpan (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (q : SpanTo (weight e) z v c j n) (l : weight e u ≤ y) (r : weight e u ≤ c) :
    k = n ∧ y = c ∧ ∀ b, b < k → weight e (i + 1 + b) = weight e (j + 1 + b) := by
  obtain ⟨t,lt,rt,cp,f⟩ := OnlyAtEnd.join h.layout.best (h.terminalFlag p d l)
    (h.terminalFlag p q r) (h.crestRoom _ _)
  have := (h.crestLate p.ascent).pos
  unfold flagLimit at lt rt
  obtain ⟨a,pa,ea,_,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  have end_ := h.inc.injective (ea.trans eb.symm)
  have eq := le_antisymm (h.placedLow d g pa q h' end_) (h.placedLow q h' pb d g end_.symm)
  have size : k = n := by omega
  subst n
  subst b
  have same (r : ℕ) (hr : r ≤ k) :
      weight e (i + 1 + r) = weight e (j + 1 + r) :=
    (g.steps r (by omega)).symm.trans (h'.steps r (by omega))
  exact ⟨rfl,d.last.symm.trans ((same k le_rfl).trans q.last),fun b l => same b l.le⟩
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i k m n q r u v z : ℕ}

structure Across (x : ℕ → ℕ) (v n : ℕ) : Prop where
  size : 2 ≤ n
  start : v < x 0
  first : x 1 = v
  low : ∀ r, 0 < r → r < n → x r ≤ v
  high : v < x n
lemma Across.copy (d : Across x v n) (eq : ∀ i, i < n + 1 → y i = x i) : Across y v n := by
  have := d.size
  exact ⟨d.size,by rw [eq 0 (by omega)]; exact d.start,(eq 1 (by omega)).trans d.first,
    fun i l r => le_of_eq_of_le (eq _ (by omega)) (d.low _ l r),
    by rw [eq n (by omega)]; exact d.high⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma shortGap (d : Interior w C e B M z v m)
    (g : Chosen w C e B x a 3) (mid : x 1 = v) (high : v < x 2)
    (pay : F3Trace.Window w C e (a + 3) j p s f B 2 1) : False := by
  have := pay.fits
  have hi := h.after pay (by decide)
  rw [show a + 3 - 2 + 1 = a + 2 by omega,show a + 3 + 1 - 3 * 2 = a - 2 by omega] at hi
  have prev := h.trail pay (i := a - 1) (by omega) (by omega)
  have cmp := h.trail pay (i := a) (by omega) (by omega)
  rw [show a - 1 + 2 = a + 1 by omega,g.text 1 (by decide),mid] at prev
  have tr := d.row.triple (a - 2)
  rw [show a - 2 + 1 = a - 1 by omega,show a - 2 + 2 = a by omega,prev,cmp] at tr
  have up : v < weight e (a + 2) := by rw [g.text 2 (by decide)]; exact high
  exact d.lt.ne' (h.onlyValley d tr up hi).1
lemma afterGap (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 1))
    (gap : Across x v n) : x (n + 1) = z := by
  have sz := gap.size
  have end_ := gap.high
  have prior := gap.low (n - 1) (by omega) (by omega)
  have := d.lt
  refine h.localBase d.row.toPreferred g ?_ (by
    rw [show n + 1 - 2 = n - 1 by omega,show n + 1 - 1 = n by omega]
    omega) (by rw [show n + 1 - 1 = n by omega]; omega)
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases tiny : n = 2
  · subst n
    have two : q = 2 := by omega
    have one : r = 1 := by omega
    subst q
    subst r
    exact h.shortGap d g gap.first gap.high pay
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
lemma afterGapZ (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 2))
    (gap : Across x v n) (last : x (n + 1) = z) : x (n + 2) = v := by
  have sz := gap.size
  have end_ := gap.high
  have := d.lt
  refine h.nextUp d.toFirstRise g ?_ (by omega) (by rw [show n + 2 - 2 = n by omega]; omega)
    (by rwa [show n + 2 - 1 = n + 1 by omega])
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases full : n = q
  · subst q
    have cp := test.copies 1 (by omega) (by omega)
    rw [gap.first,show 1 + n = n + 1 by omega,last] at cp
    omega
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
def GapSeen (D : ℕ → ℕ) (v t k : ℕ) :=
  ∃ x, Often D x (k + 1 + 1) ∧ Across x v (k + 1) ∧ x (k + 1) = t
lemma GapSeen.first (d : GapSeen D v t k) :
    ∃ a, v < a ∧ CurlingWords.Pair D a v := by
  obtain ⟨x,o,p,_⟩ := d
  have := p.size
  have pair := o.pair (i := 0) (by omega)
  change CurlingWords.Pair _ (x 0) (x 1) at pair
  rw [p.first] at pair
  exact ⟨_,p.start,pair⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma flagOf (d : FirstRise w C e B M z v m)
    (p : Present (weight e) t) (gt : v < t) :
    ∃ u, Flag (weight e) z v u ∧ weight e u = t := by
  obtain ⟨u,_,hit,l,r⟩ := h.highTriple d p (d.lt.trans gt) 0
  exact ⟨u,⟨d.lt,by omega,l,r,d.row.short _ (by decide)⟩,hit⟩

theorem spanOf (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    ∃ i, SpanTo (weight e) z v t i k := by
  obtain ⟨x,o,u,hit⟩ := p
  have := u.size
  obtain ⟨y,word,copy,least⟩ := o.walk h.finite (price w C e B) (k := k + 2 + 2) (by omega)
  have gap := u.copy copy
  obtain ⟨_,_,g⟩ := h.chooseWord (word.shortenWord (k := k + 1 + 1 + 1) (by omega))
    (least _ le_rfl (by omega)) 0
  have left := h.afterGap d g gap
  obtain ⟨_,_,g'⟩ := h.chooseWord word (least (k + 1 + 2) (by omega) (by omega)) 0
  have right := h.afterGapZ d g' gap left
  obtain ⟨i,_,text⟩ := word 0
  have last := (copy (k + 1) (by omega)).trans hit
  have start : v < weight e i := lt_of_lt_of_eq gap.start (text 0 (by omega)).symm
  refine ⟨i,by omega,start,(text 1 (by omega)).trans gap.first,?_,
    lt_of_lt_of_eq gap.high last,?_,?_,?_,word.change (fun r hr => (text r hr).symm)⟩
  · intro r l
    rw [show i + 1 + r = i + (r + 1) by omega,text _ (by omega)]
    exact gap.low _ (by omega) (by omega)
  · rw [show i + 1 + k = i + (k + 1) by omega,text _ (by omega),last]
  · rw [show i + 1 + k + 1 = i + (k + 1 + 1) by omega,text _ (by omega),left]
  rw [show i + 1 + k + 2 = i + (k + 1 + 2) by omega,text _ (by omega),right]

theorem commonGap (d : Interior w C e B M z v m)
    (p : GapSeen (weight e) v t k) (q : GapSeen (weight e) v y n) :
    k = n ∧ t = y := by
  obtain ⟨i,g⟩ := h.spanOf d p
  obtain ⟨j,f⟩ := h.spanOf d q
  have live : Present (weight e) (min t y) := by
    rcases le_total t y with l|r
    · rw [min_eq_left l,← g.last]
      exact d.row.present _
    rw [min_eq_right r,← f.last]
    exact d.row.present _
  obtain ⟨u,flag,eq⟩ := h.flagOf d.toFirstRise live (lt_min g.high f.high)
  obtain ⟨one,two,_⟩ := h.sameSpan flag g f (by rw [eq]; exact min_le_left _ _)
    (by rw [eq]; exact min_le_right _ _)
  exact ⟨one,two⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
lemma Chosen.bigSlot (g : Chosen w C e B x i n) (long : 2 ≤ q) (fit : q ≤ n)
    (cmp : x (n - q) = a) (next : x (n - q + 1) = b) :
    Slot e (i + n) q 1 1 a b := by
  refine ⟨rfl,?_,?_⟩
  · rw [show i + n - q = i + (n - q) by omega,g.text _ (by omega),cmp]
  have eq : slotIndex (i + n) q 1 = i + (n - q + 1) := by
    simp only [slotIndex,second,ite_eq_right (show q ≠ 1 by omega),ite_eq_right (by decide : 1 ≠ 0)]
    omega
  rw [eq,g.text _ (by omega),next]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectHigher (sel : Selection w C e B 1 a b t) : a < t := by
  obtain ⟨i,d,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,pay,rfl,_⟩ := d.hit
  exact h.higher pay
lemma fourLocal (g : Chosen w C e B x i 4) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (i + 4) := by
  intro _ _ _ _ q _ d
  have := d.pos
  have := d.small
  have := g.fit _ _ _ _ _ _ d
  by_contra bad
  have two : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest g d (by decide)).copies 0 (by omega) (by decide))
lemma fiveLong (g : Chosen w C e B x i 5) (ne : x 0 ≠ x 2) (diff : x 1 ≠ x 4)
    (d : F3Trace.Window w C e (i + 5) j p s f B q r) (long : 2 ≤ q) : q = 2 ∧ r = 1 := by
  have test := h.chosenTest g d long
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · refine ⟨rfl,?_⟩
    by_contra bad
    exact ne (test.copies 0 (by omega) (by decide))
  exact False.elim (diff (test.copies 1 (by omega) (by decide)))

theorem fiveUp (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a v z) (gt : z < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = v ∧ x 2 = z ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = v := c 1 (by decide)
  have h2 : x 2 = z := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide)
    (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨i,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    rw [← h4]
    exact h.wordDouble g (by decide) (show x 4 ≤ x 3 by omega)
  have diff : x 5 ≠ v := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,Or.resolve_left (h.byOther d.row.toPreferred g ne d.pick ?_) diff⟩
  intro j p s f q r pay
  by_cases one : q = 1
  · subst q
    rcases pay.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g pay).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) h4)
  have := pay.pos
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) pay (by omega)
  exact Or.inr (g.bigSlot (by decide) (by decide) h3 h4)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma forcedGap (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a v) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) ∧ GapSeen (weight e) v (x 5) 4 := by
  obtain ⟨x,o,a0,a1,a2,a3,a4,sel⟩ := h.fiveUp d.toFirstRise
    (h.abovePair d.row.toPreferred p gt.ne' d.lt) (d.lt.trans gt)
  refine ⟨x,o,a3,a4,sel,x,o,⟨by decide,lt_of_lt_of_eq gt a0.symm,a1,?_,h.selectHigher sel⟩,rfl⟩
  intro r lo hi
  have := d.lt
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega with rfl|rfl|rfl|rfl
  all_goals omega

theorem gapFour (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    k = 4 ∧ Selection w C e B 1 v z t ∧ Triple (weight e) v z t := by
  obtain ⟨a,gt,pair⟩ := p.first
  obtain ⟨x,o,l,r,sel,q⟩ := h.forcedGap d pair gt
  obtain ⟨size,last⟩ := h.commonGap d p q
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [l,r] at tr
  rw [last]
  exact ⟨size,sel,tr⟩
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n q r t u v y z : ℕ}
def LateSplit (w : Line) (C : Marker) (e : ℕ → ℤ) (a b : ℕ) :=
  ∃ i n j, weight e i = a ∧ weight e n = b ∧
    ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j ∧ e (i + 1) < e i + j + C.len
lemma LateSplit.ofWindow (d : F3Trace.Window w C e n j p s f B q 1) :
    LateSplit w C e (weight e (n - q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact ⟨_,_,s,rfl,rfl,d.fork,by omega⟩
lemma Selection.late (d : Selection w C e B 1 a b y) : LateSplit w C e a y := by
  obtain ⟨i,g,rfl⟩ := d
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact LateSplit.ofWindow win
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lateHigher (d : LateSplit w C e a b) : a < b := by
  obtain ⟨_,_,_,rfl,rfl,g,lt⟩ := d
  exact h.clippedHigher g lt
lemma latePrice (d : LateSplit w C e a b) : price w C e B a < price w C e B b := by
  obtain ⟨_,_,_,rfl,rfl,g,_⟩ := d
  exact h.forkPrice g
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
lemma extendLate (l : LateSplit w C e a b) (r' : LateSplit w C e b c) :
    LateSplit w C e a c := by
  obtain ⟨i,u,j,rfl,rfl,g,lt⟩ := l
  obtain ⟨v,n,k,eq,rfl,d,late⟩ := r'
  have cp := h.moveFork d (x := n) (y := u) rfl eq
  have := ((h.literal _ _).mpr eq).1
  have low := h.clippedHigher g lt
  obtain ⟨_,after,room,_⟩ := h.layout.split g.right g.left (h.late i) (h.late u)
    (h.less low) g.common.flip
  have before : j < k := by omega
  refine ⟨i,n,j,rfl,rfl,?_,lt⟩
  refine ⟨h.step n,h.step i,g.nn,by have := cp.bound; omega,g.before,?_,?_,g.low⟩
  · intro t l r
    exact (cp.common _ l (r.trans before)).trans (g.common _ l r)
  exact (cp.common _ g.nn before).trans g.high
lemma lateFloor (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (d : F3Trace.Window w C e n j p s f B q r) : weight e i ≤ weight e (n - q) := by
  have late := h.lateAt l g
  by_contra! low
  have past := d.pay.shift
  have cp : Block w w (e (n - q)) (e i) j := by
    intro t lo hi
    exact (d.fork.common _ lo (hi.trans_le past)).symm.trans (g.common _ lo hi)
  obtain ⟨_,after,room,_⟩ := h.layout.split (h.step (n - q)) (h.step i)
    (h.late _) (h.late _) (h.less low) cp
  omega
lemma noEarlyPay (pay : FirstPay w C e B z t y) (low : t < z)
    (l : LateSplit w C e z y) : False := by
  obtain ⟨n,j,_,_,_,d,rfl,rfl,i,rfl,g⟩ := pay.pay
  exact low.not_ge (h.lateFloor l g d)
lemma fullApart (l : LateSplit w C e (weight e (n - q)) (weight e n))
    (d : F3Trace.Window w C e n j p s f B q 0) : False := by
  have := h.lateAt l d.fork
  have := d.back
  have := d.next
  rcases d.clip with ⟨_,lo⟩|⟨bad,_⟩
  · omega
  omega
lemma selectApart (sel : Selection w C e B 0 a b y) (l : LateSplit w C e a y) : False := by
  obtain ⟨i,g,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact h.fullApart l win
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i k m n t u v y z : ℕ}

/- Restricting the labels above the first rise -/

structure SoleHigh (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Spaced w C e B M z v m where
  above : ∀ i, v < weight e i → weight e i = m

def SoleHighSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (SpacedSpec w C e B M z v m) ∧
  (∀ i, v < weight e i → weight e i = m)

lemma SoleHigh.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    SoleHigh w C e B M z v m ↔ SoleHighSpec w C e B M z v m := by
  unfold SoleHighSpec
  simp only [← Spaced.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma SoleHigh.only (d : SoleHigh w C e B M z v m) (p : Present (weight e) a)
    (lt : v < a) : a = m := by
  obtain ⟨i,_,hit⟩ := p 0
  exact hit.symm.trans (d.above i (by omega))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma dearJump (d : FirstRise w C e B M z v m) (pay : FirstPay w C e B z t y)
    (l : t < z) : price w C e B v < price w C e B y := by
  by_contra! le
  obtain ⟨n,j,_,_,_,win,cmp,rfl,i,base,fork⟩ := pay.pay
  have last := h.in_last d.pay fork base le
  have late : LateSplit w C e (weight e i) (weight e n) := ⟨i,n,j,rfl,rfl,fork,last⟩
  have := h.lateFloor late fork win
  omega
lemma noLowRise (d : Interior w C e B M z v m) (p : CurlingWords.Pair (weight e) a b)
    (lt : a < b) (lo : b < z) : False := by
  obtain ⟨i,_,i0,i1,i2⟩ := h.increasingPair d.row.toPreferred p lt 0
  have := d.lt.trans d.below
  have low (r : ℕ) (l : r < 2) : weight e (i + r) < weight e (i + 2) := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i0 (by omega)
    exact lt_of_eq_of_lt i1 (by omega)
  obtain ⟨u,top⟩ := d.row.maxSeen
  obtain ⟨j,high,copy⟩ := h.afterLarge (d.row.short i (by decide)) low (Or.inr ⟨u,by omega⟩)
  have left : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have right : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := d.row.triple j
  rw [left,right] at tr
  exact (lt.trans lo).ne (h.onlyValley d tr lt (by omega)).1
lemma lowToMiddle (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (lo : a < z)
    (hi : z < b) (small : b < v) : False := by
  obtain ⟨i,_,i0,i1,i2,i3⟩ := h.aboveFour d.toFirstRise p (lo.trans hi).ne hi lo.ne 0
  have low (r : ℕ) (l : r < 3) : weight e (i + r) < weight e (i + 3) := by
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i0 (by omega)
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  obtain ⟨u,top⟩ := d.row.maxSeen
  have := d.below
  obtain ⟨j,high,copy⟩ := h.afterLarge (d.row.short i (by decide)) low (Or.inr ⟨u,by omega⟩)
  have left : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have right : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := d.row.triple j
  rw [left,right] at tr
  exact lo.ne (h.onlyValley d tr (lo.trans hi) (by omega)).1
lemma lowExit (d : SoleHigh w C e B M z v m) (p : CurlingWords.Pair (weight e) a t)
    (high : z < a) (low : t < z) : Triple (weight e) a t m ∧ FirstPay w C e B z t m := by
  obtain ⟨b,tr,le,pay⟩ := h.lowFollowing d.toInterior p high low
  have lt : v < b := by
    rcases lt_trichotomy b v with l|eq|g
    · exact False.elim (h.lowToMiddle d.toInterior (a := t) (b := b)
        ((threeOften tr).pair (i := 1) (by decide))
        low (high.trans_le le) l)
    · have := h.dearJump d.toFirstRise pay low
      rw [eq] at this
      exact (lt_irrefl _ this).elim
    exact g
  have same := d.only (a := b) ((threeOften tr).present (i := 2) (by decide)) lt
  rw [same] at tr pay
  exact ⟨tr,pay⟩
end Stream
end Isolated


end OMA.CurlingR3H1R1H3
