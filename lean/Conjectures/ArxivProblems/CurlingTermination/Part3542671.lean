import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3542670
import Conjectures.ArxivProblems.CurlingTermination.Part354052
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354267, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H2R1H1
namespace Isolated
open F1Rows
variable {w : Line} {A C D E H : Marker} {R S : Row} {B M L N K t x : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r u : ℕ}

structure OnlyAtEnd (w : Line) (H D : Marker) (N : ℤ) : Prop extends LateWord w D where
  last : ∀ t, D.ends w t → H.ends w t
  first : ∀ t x, N ≤ t → D.ends w t → H.ends w x → x < t → x ≤ t - D.len
lemma OnlyAtEnd.join (g : StrongPair w A C) (d : OnlyAtEnd w H D N) (s : OnlyAtEnd w H E K)
    (room : A.len + C.len < D.len) :
    ∃ t, N ≤ t ∧ K ≤ t ∧ D.ends w t ∧ E.ends w t := by
  have := s.pos
  obtain ⟨x,y,lo,hi,p,q,l,r⟩ := meet g d.toLateWord s.toLateWord (by omega) (max N K)
  have nx := (le_max_left N K).trans lo
  have ky := (le_max_right N K).trans hi
  rcases lt_trichotomy x y with lt|eq|gt
  · exact False.elim (l.not_ge (s.first y x ky q (d.last x p) lt))
  · subst y
    exact ⟨x,nx,ky,p,q⟩
  exact False.elim (r.not_ge (d.first x y nx p (s.last y q) gt))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma printedOnly (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) :
    OnlyAtEnd w (threshold A S e u) (printed C e i (n + 1))
      (e 1 + (printed C e i (n + 1)).len) := by
  have last : (threshold A S e u).ends w (e (i + (n + 1))) := by
    rw [← Nat.add_assoc]
    exact (h.highIff _ _).mpr d.last
  exact ⟨h.skippedLate d seen,fun _ cp => last.transfer cp (h.thresholdRoom d.last),
    fun _ _ => h.skippedClean d⟩
lemma thresholdOnly (le : weight e u ≤ weight e j) :
    OnlyAtEnd w (threshold A S e u) (threshold A S e j) 0 := by
  have size : (threshold A S e u).len ≤ (threshold A S e j).len := by
    have := h.val u
    have := h.val j
    change e (u + 1) - (e u + S.span) + A.len ≤ e (j + 1) - (e j + S.span) + A.len
    omega
  exact ⟨h.thresholdLive j,fun _ cp => ((h.highIff u j).mpr le).transfer cp size,
    fun _ _ _ cp hit => (h.cleanThreshold j).2.2 _ _ cp ((h.cleanThreshold u).occurs hit)⟩

theorem skippedTop (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) (j : ℕ) :
    weight e j ≤ weight e (i + n) := by
  by_contra! gt
  obtain ⟨t,lo,_,p,q⟩ := OnlyAtEnd.join h.layout.best (h.printedOnly d seen)
    (h.thresholdOnly (d.last.trans gt.le)) (h.printedRoom i n)
  obtain ⟨a,_,end_,_,eq⟩ := h.readPrinted p lo
  rw [← end_,← Nat.add_assoc] at q
  have le := (h.highIff j _).mp q
  rw [eq n (by omega)] at le
  exact gt.not_ge le

theorem chain (d : Skipped (weight e) (weight e u) i n)
    (s : Skipped (weight e) (weight e u) j m)
    (left : Seen (weight e) i (n + 1)) (right : Seen (weight e) j (m + 1))
    (le : m ≤ n) (r : ℕ) (lt : r ≤ m) :
    weight e (i + (n - m + r)) = weight e (j + r) := by
  obtain ⟨t,lo,hi,p,q⟩ := OnlyAtEnd.join h.layout.best (h.printedOnly d left)
    (h.printedOnly s right) (h.printedRoom i n)
  obtain ⟨a,_,ea,_,l⟩ := h.readPrinted p lo
  obtain ⟨b,_,eb,_,f⟩ := h.readPrinted q hi
  have same := h.inc.injective (ea.trans eb.symm)
  rw [← l _ (by omega),← f _ (by omega),show a + (n - m + r) = b + r by omega]
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {a b c d t u B M L : ℤ}
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma clear (x : ReturnTo w C a b) (l : L ≤ a) (late : L + (b - a) ≤ t)
    (copy : (fragment a b).ends w t) (hit : C.ends w u) (before : u < t) :
    u ≤ t - (b - a) := by
  have span := (h.firstA x.start l).room h.best.toEndPair.flip
  have pieceCopy : Tail w w b t (b - (a + S.span) + A.len) :=
    Tail.sub copy (show b - (a + S.span) + A.len ≤ b - a by omega)
  have atA := (h.rest x l).transfer h.best.toEndPair pieceCopy
  by_contra! bad
  have f := h.firstA hit (by omega)
  have up : u < t - (b - (a + S.span)) := by
    have := h.best.apart _ _ atA.fromA hit
    have := h.best.left.pos
    have := h.best.right.pos
    by_contra! ge
    have := atA.first _ (by omega) hit
    omega
  have := f.first _ up atA.fromA
  omega
lemma lateReturn (x : ReturnTo w C a b) (l : L ≤ a)
    (live : (fragment a b).recurs w) : LateWord w (fragment a b) := by
  exact late_clean h.best.right live (x.span h.best.right) x.hit (L + (b - a))
    (fun _ _ late lit hit before => h.clear x l late lit hit before)
lemma meetEnd (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (live : (fragment a b).recurs w) :
    ∃ t, (fragment a b).ends w t ∧ (piece A (c + S.span) d).ends w t := by
  have short := h.lateReturn x l live
  have v := h.rest y r
  have span := h.liveAC v (r.trans (h.firstA y.start r).later.le)
  have long := late_piece h.best.toEndPair span
  have size := v.room h.best.toEndPair
  have len := x.span h.best.right
  have := h.best.right.pos
  obtain ⟨i,j,li,_,f,g,lo,hi⟩ := meet h.best short long
    (show A.len + C.len < b - a + (d - (c + S.span) + A.len) by omega) (L + (b - a))
  change j - (d - (c + S.span) + A.len) < i at lo
  change i - (b - a) < j at hi
  rcases lt_trichotomy i j with lt|eq|gt
  · have atI := x.hit.transfer f len
    have := (v.clean h.best.toEndPair).2.2 _ _ g atI lt
    change i ≤ j - (d - (c + S.span) + A.len) at this
    omega
  · subst j
    exact ⟨i,f,g⟩
  have atJ := (v.transfer h.best.toEndPair g).hit
  have := h.clear x l li f atJ gt
  omega

theorem strict (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (live : (fragment a b).recurs w)
    (lt : b - a < d - c) :
    b - a < d - (c + S.span) + A.len ∧ Tail w w b d (b - a) := by
  obtain ⟨t,u,v⟩ := h.meetEnd x y l r live
  change Tail w w b t (b - a) at u
  change Tail w w d t (d - (c + S.span) + A.len) at v
  have big : b - a < d - (c + S.span) + A.len := by
    by_contra! le
    have f := (h.rest y r).transfer h.best.toEndPair (v.trans (u.flip.sub le))
    have := h.best.left.pos
    have := (h.firstA x.start l).first _ (by omega) f.fromA
    omega
  exact ⟨big,u.trans (v.flip.sub big.le)⟩
end Layout
end Isolated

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

theorem crestAlign (p : Ascent (weight e) i n) (v : Placed w A S e i n a)
    (hi : weight e (i + 1 + n) < weight e u)
    (hit : (threshold A S e u).ends w t)
    (lo : e a - (threshold A S e i).len < t)
    (up : t - (threshold A S e u).len < e (a + n + 1)) : t = e a := by
  rcases lt_trichotomy t (e (a + n + 1)) with lt|eq|gt
  · have le := h.inCrest v hit (fun r l => (p.low r l).trans hi) lt
    refine le.antisymm (le_of_not_gt ?_)
    intro early
    exact lo.not_ge ((h.cleanThreshold i).2.2 _ _ v.start ((h.cleanThreshold u).occurs hit) early)
  · subst t
    have le := (h.highIff u (a + n)).mp hit
    have := v.steps n le_rfl
    omega
  exact False.elim (up.not_ge ((h.cleanThreshold u).2.2 _ _ hit (h.step (a + n)).hit gt))
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {i j n m u r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem raiseAscent (p : Ascent (weight e) i n)
    (hi : weight e (i + 1 + n) < weight e u) (N : ℕ) :
    ∃ b, N ≤ b ∧ weight e u ≤ weight e b ∧
      ∀ r, r ≤ n → weight e (b + 1 + r) = weight e (i + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.thresholdLive u).pos
  obtain ⟨x,t,l,_,cp,hit,left,right⟩ := meet h.layout.best (h.crestLate p)
    (h.thresholdLive u) (by omega) (e (N + 1) + (crest A S e i n).len)
  have := h.inc.monotone (show 1 ≤ N + 1 by omega)
  obtain ⟨a,ap,end_,len,v⟩ := h.place cp (by omega)
  have aligned := h.crestAlign p v hi hit (by omega) (by omega)
  have := (h.thresholdLive i).pos
  have na : N + 1 ≤ a := h.inc.le_iff_le.mp (by omega)
  refine ⟨a - 1,by omega,?_,?_⟩
  · rw [← h.highIff,show a - 1 + 1 = a by omega,← aligned]
    exact hit
  rw [show a - 1 + 1 = a by omega]
  exact v.steps

theorem sameAscent (p : Ascent (weight e) i n) (q : Ascent (weight e) j m)
    (hi : weight e (i + 1 + n) < weight e j)
    (hj : weight e (j + 1 + m) < weight e i)
    (r : ℕ) (l : r ≤ n) (s : r ≤ m) :
    weight e (i + 1 + r) = weight e (j + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.crestLate q).pos
  let T := max (e 1 + (crest A S e i n).len) (e 1 + (crest A S e j m).len)
  obtain ⟨x,y,lx,ly,f,g,lo,up⟩ := meet h.layout.best (h.crestLate p)
    (h.crestLate q) (by omega) T
  obtain ⟨a,_,ea,left,v⟩ := h.place f ((le_max_left _ _).trans lx)
  obtain ⟨b,_,eb,right,d⟩ := h.place g ((le_max_right _ _).trans ly)
  have same : e a = e b := by
    rcases le_total (e a) (e b) with le|le
    · have := (h.thresholdLive i).pos
      exact (h.crestAlign p v hi d.start (by omega) (by omega)).symm
    have := (h.thresholdLive j).pos
    exact h.crestAlign q d hj v.start (by omega) (by omega)
  rw [← v.steps r l,← d.steps r s,h.inc.injective same]

theorem riseUnique (a : weight e (i + 1) < weight e (i + 2))
    (b : weight e (j + 1) < weight e (j + 2))
    (l : weight e (i + 2) < weight e i) (k : weight e (j + 2) < weight e j)
    (hi : weight e (i + 2) < weight e j) (hj : weight e (j + 2) < weight e i)
    (p : Seen (weight e) i 3) (q : Seen (weight e) j 3) :
    weight e (i + 1) = weight e (j + 1) ∧ weight e (i + 2) = weight e (j + 2) := by
  have one : Ascent (weight e) i 1 :=
    ⟨by decide,l,fun r hr => by rw [show r = 0 by omega]; exact a,p⟩
  have two : Ascent (weight e) j 1 :=
    ⟨by decide,k,fun r hr => by rw [show r = 0 by omega]; exact b,q⟩
  exact ⟨h.sameAscent one two hi hj 0 (by decide) (by decide),
    h.sameAscent one two hi hj 1 le_rfl le_rfl⟩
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
lemma above (lt : weight e i < weight e j)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    e (i + 1) - (e i + S.span) + A.len < k :=
  (h.layout.slot (h.step i) (h.step j) (h.late _) (h.late _) (h.less lt) z).1
lemma separated (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (other : weight e x < weight e y) (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k < m :=
  (h.below lt more z).trans (h.above other v)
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

theorem partialPay (v : F3Trace.Window w C e n j p s f B q 1)
    (two : 2 ≤ q) (start : n + 1 = u + 3 * q) : Partial (weight e) u q := by
  have upper := h.after v two
  rw [show n - q + 1 = u + q + q by omega,show n + 1 - 3 * q = u by omega] at upper
  refine ⟨two,?_,?_⟩
  · rw [h.trail v (i := u + q) (by omega) (by omega)]
    exact upper
  intro a l r
  rw [show u + q + a = u + a + q by omega]
  exact h.trail v (by omega) (by omega)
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
lemma shared (le : weight e x ≤ weight e y) :
    Tail w w (e (x + 1)) (e (y + 1)) (e (x + 1) - (e x + S.span) + A.len + 1) ∧
    w (e (x + 1) - (e (x + 1) - (e x + S.span) + A.len + 1)) = 2 := by
  have a := h.layout.firstA (h.step x).start (h.late x)
  have b := h.layout.firstA (h.step y).start (h.late y)
  have va := h.val x
  have vb := h.val y
  have cp := h.layout.terminal (h.step x) (h.step y) (h.late x) (h.late y) (by omega)
  have t := (h.layout.rest (h.step x) (h.late x)).transfer h.layout.best.toEndPair cp
  have lo := preceded h.layout.actual h.layout.best h.layout.live a.hit
    ((h.late x).trans a.later.le)
  have := b.later
  have := h.late y
  have hi := preceded h.layout.actual h.layout.best h.layout.live t.fromA (by omega)
  have := h.layout.best.left.pos
  refine ⟨joinLeft cp (a.hit.same t.fromA) (by omega) (by omega) lo hi,?_⟩
  rwa [show e (x + 1) - (e (x + 1) - (e x + S.span) + A.len + 1) =
    e x + S.span - A.len - 1 by omega]
lemma fullFacts (v : F3Trace.Window w C e n j p s f B q 0)
    (start : n = u + 3 * q) :
    weight e u < weight e (n - q) ∧
    Restored w (e (u + 1)) (e (n - q + 1)) (f - (e n - p + s)) ∧
    e (u + 1) - (f - (e n - p + s)) = e n + s - 3 * p := by
  have pos := v.pos
  have c := h.complete v start
  have eq := c.eqn q pos (by omega)
  have stop := v.complete rfl
  rw [show n + 1 - 3 * q = u + 1 by omega] at stop
  have z := v.restoreC h.layout.actual h.good rfl
  rw [show n + 1 - 3 * q = u + 1 by omega] at z
  refine ⟨?_,?_,by omega⟩
  · rw [show n - q = u + q + q by omega,← eq]
    exact c.lower
  rwa [← v.next]
lemma fullLe (v : F3Trace.Window w C e n j p s f B q 0)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 0)
    (st : n = u + 3 * q) (st' : n' = u + 3 * q')
    (le : weight e (n - q) ≤ weight e (n' - q')) : n = n' := by
  obtain ⟨lt,z,src⟩ := h.fullFacts v st
  obtain ⟨lt',z',src'⟩ := h.fullFacts v' st'
  have eq := h.unique lt lt' rfl z z'
  have room := h.below lt lt z
  obtain ⟨cp,low⟩ := h.shared le
  have len := (h.layout.firstA (h.step (n - q)).start (h.late _)).room
    h.layout.best.toEndPair.flip
  have := h.layout.best.right.pos
  have := h.val (n - q)
  have := h.val (n' - q')
  have := v.back
  have := v'.back
  rw [← v.next,← v'.next] at cp
  rw [← v.next] at low room
  have := v.next
  have := v'.next
  exact h.atMostOne v.pay v'.pay v.late (by omega) (k := f - (e n - p + s))
    (by omega) (by omega) (by omega) (by omega) (by omega) cp low

theorem fullUnique (v : F3Trace.Window w C e n j p s f B q 0)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 0)
    (st : n = u + 3 * q) (st' : n' = u + 3 * q') : n = n' := by
  rcases le_total (weight e (n - q)) (weight e (n' - q')) with le|le
  · exact h.fullLe v v' st st' le
  exact (h.fullLe v' v st' st le).symm
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g j k B M L : ℤ}
variable {e : ℕ → ℤ} {u v x y t i n : ℕ}
def Earlier (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAt w C (e v) (e (v + 1)) (e u) (e (u + 1)) j
noncomputable def predecessors (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (2 * B).toNat).filter fun x => Earlier w C e x y
noncomputable def price (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :=
  (predecessors w C e B y).card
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

structure KeyAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop where
  high : weight e n ≠ z
  sample : ∃ i, weight e i = z
  offer : ∀ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e n j p s f B q r
  only : ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a
  existsFork : ∃ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def KeyAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop :=
  (weight e n ≠ z) ∧
  (∃ i, weight e i = z) ∧
  (∀ t j, ForkAtSpec w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.WindowSpec w C e n j p s f B q r) ∧
  (∀ j p s f q r, F3Trace.WindowSpec w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a) ∧
  (∃ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma KeyAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) :
    KeyAt w C e B z a n ↔ KeyAtSpec w C e B z a n := by
  unfold KeyAtSpec
  simp only [← ForkAt.iff_spec, ← F3Trace.Window.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

def Key (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAt w C e B z a n ∧ weight e n = b

def KeySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAtSpec w C e B z a n ∧ weight e n = b

lemma Key.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) :
    Key w C e B z a b ↔ KeySpec w C e B z a b := by
  unfold Key KeySpec
  simp only [← KeyAt.iff_spec]

structure SplitAt (w : Line) (C : Marker) (e : ℕ → ℤ) (z a n u v : ℕ) (s : ℤ) : Prop where
  fork : ForkAt w C (e n) (e (n + 1)) (e v) (e (v + 1)) s
  source : weight e u = a
  base : weight e v = z
  lt : weight e u < weight e v
  offset : Restored w (e (u + 1)) (e (v + 1)) (e (v + 1) - e v - s)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma keySplit (g : KeyAt w C e B z a n)
    (d : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j) :
    ∃ i l s, j ≤ s ∧ SplitAt w C e z a n i l s := by
  obtain ⟨p,s,f,q,r,v⟩ := g.offer _ _ d
  obtain ⟨rfl,cmp,src⟩ := g.only _ _ _ _ _ _ v
  have := v.fits
  exact ⟨n - 3 * q,n - q,s,v.pay.shift,v.fork,src,cmp,h.completeLess v,
    v.completeFrom h.layout.actual h.good rfl (by omega)⟩
lemma keyHit (g : KeyAt w C e B z a n) : ∃ i l s, SplitAt w C e z a n i l s := by
  obtain ⟨_,_,d⟩ := g.existsFork
  obtain ⟨i,l,s,_,cp⟩ := h.keySplit g d
  exact ⟨i,l,s,cp⟩
lemma keyApart (g : KeyAt w C e B z a n) (g' : KeyAt w C e B z a i)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) : False := by
  obtain ⟨b,c,s,le,r⟩ := h.keySplit g d
  obtain ⟨b',c',s',r'⟩ := h.keyHit g'
  have src := r.source.trans r'.source.symm
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have len := h.unique r.lt r'.lt src r.offset r'.offset
  have shift : s' = s := by omega
  subst s'
  have fork := h.moveFork r'.fork (x := i) (y := c) rfl base.symm
  rcases le.eq_or_lt with eq|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (r.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma keyRight (left : Key w C e B z a b) (right : Key w C e B z a y) : b = y := by
  obtain ⟨n,g,rfl⟩ := left
  obtain ⟨i,g',rfl⟩ := right
  by_contra ne
  have d : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,cp⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) d
  exact cp.elim (h.keyApart g g') (h.keyApart g' g)
lemma keyLeft (left : Key w C e B z a y) (right : Key w C e B z b y) : a = b := by
  obtain ⟨n,g,eq⟩ := left
  obtain ⟨i,g',eq'⟩ := right
  obtain ⟨x,t,s,r⟩ := h.keyHit g
  obtain ⟨x',t',s',r'⟩ := h.keyHit g'
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork r.fork (x := i) (y := t') (eq.trans eq'.symm) base
  have same := forkUnique fork r'.fork
  rw [← r.source,← r'.source]
  rcases lt_trichotomy (weight e x) (weight e x') with lt|yes|gt
  · have := h.separated r.lt lt r'.lt r.offset r'.offset
    omega
  · exact yes
  have := h.separated r'.lt gt r.lt r'.offset r.offset
  omega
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
lemma double (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (low : x 0 < z) (next : x 1 = z) : x 2 = z := by
  by_contra ne
  obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v g ne
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have one : q = 1 := by omega
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq : x 0 = x 1 := (h.localFull g d).2.1
    omega
  have lt : x 1 < x 0 := (h.localPart g d).2.2 le_rfl
  omega
lemma third (g : Chosen w C e B x a 3) (low : x 0 < z)
    (first : x 1 = z) (last : x 2 = z)
    (d : F3Trace.Window w C e (a + 3) j p s f B q r) : q = 1 ∧ r = 0 := by
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  by_cases one : q = 1
  · subst q
    refine ⟨rfl,?_⟩
    by_contra ne
    have bit : r = 1 := by omega
    subst r
    have lt : x 2 < x 1 := (h.localPart g d).2.2 (by decide)
    omega
  have two : q = 2 := by omega
  subst q
  have test := h.chosenTest g d (by decide)
  have eq : x 0 = x 2 := test.copies 0 (by omega) (by decide)
  omega
lemma thirdKey (v : Preferred w C e z) (g : Chosen w C e B x a 3)
    (low : x 0 < z) (first : x 1 = z) (last : x 2 = z) :
    Key w C e B z (x 0) (x 3) := by
  have high : weight e (a + 3) ≠ z := by
    intro bad
    have ban := h.ordered (a + 1) 1 (by decide) (by
      intro i l r
      rw [show i = 1 by omega]
      exact (g.text 2 (by decide)).trans (last.trans bad.symm))
    rw [g.text 1 (by decide),first] at ban
    have eq : weight e (a + 1 + 1) = z := (g.text 2 (by decide)).trans last
    omega
  refine ⟨a + 3,⟨high,v.sample,g.offers,?_,h.preferredFork v high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := h.third g low first last d
  rw [show a + 3 - 1 = a + 2 by omega,show a + 3 - 3 * 1 = a + 0 by omega]
  exact ⟨rfl,(g.text 2 (by decide)).trans last,g.text 0 (by decide)⟩

theorem regular (v : Preferred w C e z) (low : b < z)
    (seen : CurlingWords.Pair (weight e) b z) :
    ∃ y, Four (weight e) b z z y ∧ Key w C e B z b y := by
  let base (i : ℕ) := if i = 0 then b else z
  have occur : Often (weight e) base 2 := by
    intro N
    obtain ⟨a,l,x,y⟩ := seen N
    refine ⟨a,l,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact x
    exact y
  obtain ⟨w',walk,agree,cheap⟩ := occur.walk h.finite (price w C e B) (k := 4) (by decide)
  have zero : w' 0 = b := agree _ (by decide)
  have one : w' 1 = z := agree _ (by decide)
  obtain ⟨_,_,g⟩ := h.chooseWord (walk.shortenWord (k := 3) (by decide))
    (cheap 2 le_rfl (by decide)) 0
  have first : w' 0 < z := by omega
  have two := h.double v g first one
  obtain ⟨_,_,g'⟩ := h.chooseWord walk (cheap 3 (by decide) (by decide)) 0
  have key := h.thirdKey v g' first one two
  rw [zero] at key
  refine ⟨w' 3,?_,key⟩
  intro N
  obtain ⟨a,l,d⟩ := walk N
  exact ⟨a,l,(d 0 (by decide)).trans zero,(d 1 (by decide)).trans one,
    (d 2 (by decide)).trans two,d 3 (by decide)⟩
end Stream
end Isolated

namespace Isolated
open F1.EventWidth F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r d k N : ℕ}
def Witness (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (a b i : ℕ) : Prop :=
  ∃ j p s f q r, F3Trace.Window w C e a j p s f B q r ∧
    a + r = i + 3 * q ∧ ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j
def Distinguish (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (pay : ℕ → Prop) (link : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  pay a ∧ ∃ i, link a i ∧ Witness w C e B a b i

structure Balance (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (pay : ℕ → Prop) (link : ℕ → ℕ → Prop) (N : ℕ) : Prop where
  issue : ∀ a, N ≤ a → pay a → ∃ i, link a i
  back : ∀ a i, N ≤ a → pay a → link a i → i ≤ a ∧ pay i
  unique : ∀ a b i, N ≤ a → N ≤ b → pay a → pay b → link a i → link b i → a = b
  differ : ∀ a b, N + 2 ≤ a → N + 2 ≤ b →
    weight e (a - 1) = weight e (b - 1) → weight e (a - 2) = weight e (b - 2) →
    weight e a ≠ weight e b →
    Distinguish w C e B pay link a b ∨ Distinguish w C e B pay link b a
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

theorem impossible {pay : ℕ → Prop} {link : ℕ → ℕ → Prop}
    (law : Balance w C e B pay link N) : False := by
  classical
  let src (a : ℕ) := if hit : ∃ i, link a i then Nat.find hit else a
  have chosen (a : ℕ) (ha : N ≤ a) (pa : pay a) : link a (src a) := by
    have ex := law.issue a ha pa
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_spec ex
  have earliest (a i : ℕ) (edge : link a i) : src a ≤ i := by
    have ex : ∃ j, link a j := ⟨i,edge⟩
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_min' ex edge
  let x (i : ℕ) : Fin (2 * B).toNat := ⟨weight e i,by have := h.small i; omega⟩
  have ban : NoCube x N := by
    intro a _ p pos same
    exact h.cube_free a p pos (fun j l => congrArg Fin.val (same j l))
  apply F1.EventWidth.paid (f := src) ban pay
  · exact fun a ha pa => law.back a _ ha pa (chosen a ha pa)
  · intro a ha b hb pa pb eq
    have left := chosen a ha pa
    rw [eq] at left
    exact law.unique a b _ ha hb pa pb left (chosen b hb pb)
  intro d
  let k := 3 * (((d : ℤ) + 1) * (2 * B)).toNat + 2
  have large : 3 * (((d : ℤ) + 1) * (2 * B)).toNat ≤ k := by dsimp [k]; omega
  have two : 2 ≤ k := by dsimp [k]; omega
  refine ⟨k,?_⟩
  intro a b ha hb sa sb same
  have cp : PastEq (weight e) a b k := fun i l => congrArg Fin.val (same i l)
  apply Fin.ext
  change weight e a = weight e b
  by_contra ne
  rcases law.differ a b (by omega) (by omega) (cp 0 (by omega)) (cp 1 (by omega)) ne
    with ⟨pa,i,edge,v⟩ | ⟨pb,i,edge,v⟩
  · have := earliest a i edge
    have := sa pa
    exact h.shortConflict v (by omega) (by omega) (by omega) large cp
  have := earliest b i edge
  have := sb pb
  exact h.shortConflict v (by omega) (by omega) (by omega) large cp.symm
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

structure Heads (D : ℕ → ℕ) (c z m : ℕ) : Prop where
  high : z < m
  heads : ∀ i, D i = m → D (i + 1) = c ∨ D (i + 1) = z
  forced : ∀ i, D i = m → D (i + 1) = z → D (i + 2) = m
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
lemma longHead (g : Heads (weight e) c z m) (top : ∀ j, weight e j ≤ m)
    (seen : Seen (weight e) i (n + 1)) (early : ∀ r, r < n → weight e (i + r) ≠ m)
    (last : weight e (i + n) = m) (big : (cutoff B M).toNat < n + 1) (len : 1 < n) :
    weight e i = c ∧ weight e (i + 1) ≠ c := by
  have low (r : ℕ) (l : r < n) : weight e (i + r) < weight e (i + n) := by
    rw [last]
    exact lt_of_le_of_ne (top _) (early r l)
  obtain ⟨a,l,eq⟩ := h.afterLarge seen low (Or.inl big)
  have atM : weight e a = m := le_antisymm (top _) (last.ge.trans l)
  have first : weight e (a + 1) = weight e i := eq 0 (by omega)
  have second : weight e (a + 2) = weight e (i + 1) := eq 1 (by omega)
  rcases g.heads a atM with yes|bad
  · refine ⟨first.symm.trans yes,?_⟩
    intro wrong
    have rise := h.ordered a 1 (by decide) (by
      intro r lo hi
      rw [show r = 1 by omega]
      exact yes.trans (second.trans wrong).symm)
    have := top (a + 1)
    omega
  exact False.elim (early 1 len (second.symm.trans (g.forced a atM bad)))

theorem missingSeen (g : Heads (weight e) c z m) (top : ∀ j, weight e j ≤ m)
    (steady : Settled (weight e) ((cutoff B M).toNat + 4))
    (d : Missing (weight e) m i n) : Seen (weight e) i (n + 1) := by
  by_cases short : n + 1 ≤ (cutoff B M).toNat + 4
  · exact steady.short i short
  let k := (cutoff B M).toNat + 2
  have key (j r : ℕ) (l : j + r = n) (fit : k ≤ r) (hi : r ≤ k + 1) :
      weight e (i + j) = c ∧ weight e (i + j + 1) ≠ c := by
    dsimp [k] at fit hi
    refine h.longHead g top (steady.short _ (n := r + 1) (by omega)) ?_ ?_ (by omega) (by omega)
    · intro s ls
      rw [Nat.add_assoc]
      exact d.first _ (by omega)
    rw [Nat.add_assoc,l]
    exact d.last
  have room : k + 1 ≤ n := by unfold k; omega
  have one := key (n - (k + 1)) (k + 1) (by omega) (by omega) le_rfl
  have two := key (n - k) k (by omega) le_rfl (by omega)
  exact False.elim (one.2 (by rw [show i + (n - (k + 1)) + 1 = i + (n - k) by omega,two.1]))
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z : ℕ}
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
lemma le : z ≤ m := by
  obtain ⟨i,rfl⟩ := v.sample
  exact v.top i
lemma short (i : ℕ) (l : n ≤ 4) : Seen (weight e) i n := v.steady.short i (by omega)
lemma present (i : ℕ) : Present (weight e) (weight e i) :=
  Often.present (v.short i (by decide : 1 ≤ 4)) (i := 0) (by decide)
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
lemma keyedSplit (left : Key w C e B z a (weight e n))
    (v : Preferred w C e z)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    ∃ b, weight e b = z ∧ ForkAt w C (e n) (e (n + 1)) (e b) (e (b + 1)) j := by
  obtain ⟨t,g,eq⟩ := left
  have fork := h.moveFork d (x := t) (y := i) eq.symm rfl
  obtain ⟨u,b,s,le,r⟩ := h.keySplit g fork
  have high := h.moveFork r.fork (x := n) (y := b) eq rfl
  rcases le.eq_or_lt with hit|lt
  · subst j
    exact ⟨b,r.base,high⟩
  exfalso
  refine v.least b i j ?_ r.base
  refine ⟨h.step _,h.step _,d.nn,by have := high.before; omega,d.before,?_,?_,d.low⟩
  · intro x lo hi
    exact (high.common x lo (hi.trans lt)).symm.trans (d.common x lo hi)
  exact (high.common _ d.nn lt).symm.trans d.high
end Stream
end Isolated

namespace CurlingFlow

theorem onto_tail {N : ℕ} {f : ℕ → ℕ} (back : ∀ i, N ≤ i → f i ≤ i)
    (inj : ∀ i j, N ≤ i → N ≤ j → f i = f j → i = j) :
    ∃ L, ∀ a, L ≤ a → ∃ i, N ≤ i ∧ f i = a := by
  classical
  by_contra! bad
  choose g hg using bad
  let e : ℕ → ℕ := Nat.rec (g 0) (fun _ t => g (t + 1))
  have step (i : ℕ) : e i < e (i + 1) := (hg (e i + 1)).1
  have mono : StrictMono e := strictMono_nat_of_lt_succ step
  have miss (i t : ℕ) (ht : N ≤ t) : f t ≠ e i := by
    cases i with
    | zero => exact (hg 0).2 t ht
    | succ i => exact (hg (e i + 1)).2 t ht
  let n := e N + N + 1
  let h (i : ℕ) := if i ≤ N then e i else f (i - 1)
  have small (i : ℕ) (hi : i ≤ n) : h i < n := by
    dsimp [h]
    split
    · rename_i le
      have := mono.monotone le
      dsimp [n]
      omega
    have := back (i - 1) (by omega)
    omega
  let v : Fin (n + 1) → Fin n := fun i => ⟨h i.val,small i.val (by omega)⟩
  have one : Function.Injective v := by
    intro i j eq
    have same : h i.val = h j.val := congrArg Fin.val eq
    apply Fin.ext
    unfold h at same
    by_cases li : i.val ≤ N
    · rw [ite_eq_left li] at same
      by_cases lj : j.val ≤ N
      · rw [ite_eq_left lj] at same
        exact mono.injective same
      rw [ite_eq_right lj] at same
      exact False.elim (miss _ _ (by omega) same.symm)
    rw [ite_eq_right li] at same
    by_cases lj : j.val ≤ N
    · rw [ite_eq_left lj] at same
      exact False.elim (miss _ _ (by omega) same)
    rw [ite_eq_right lj] at same
    have := inj _ _ (by omega) (by omega) same
    omega
  have := Fintype.card_le_of_injective v one
  simp at this

theorem saturation {N : ℕ} (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop)
    (need : ∀ i, N ≤ i → pay i → ∃ a, edge i a)
    (prior : ∀ i a, N ≤ i → pay i → edge i a → a ≤ i ∧ pay a)
    (unique : ∀ i j a, N ≤ i → N ≤ j → pay i → pay j → edge i a → edge j a → i = j) :
    ∃ L, ∀ a, L ≤ a → pay a → ∃ i, N ≤ i ∧ pay i ∧ edge i a := by
  classical
  have existsLink (i : ℕ) (late : N ≤ i) :
      ∃ a, (pay i ∧ edge i a) ∨ (¬ pay i ∧ a = i) := by
    by_cases ok : pay i
    · obtain ⟨a,f⟩ := need i late ok
      exact ⟨a,Or.inl ⟨ok,f⟩⟩
    exact ⟨i,Or.inr ⟨ok,rfl⟩⟩
  choose! f hf using existsLink
  have back (i : ℕ) (hi : N ≤ i) : f i ≤ i := by
    rcases hf i hi with ⟨p,h⟩|⟨_,h⟩
    · exact (prior i _ hi p h).1
    exact h.le
  have inj (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (eq : f i = f j) : i = j := by
    rcases hf i hi with ⟨p,h⟩|⟨p,h⟩
    · have occupied := (prior i _ hi p h).2
      rw [eq] at h occupied
      rcases hf j hj with ⟨q,g⟩|⟨q,g⟩
      · exact unique i j _ hi hj p q h g
      exact False.elim (q (g ▸ occupied))
    rcases hf j hj with ⟨q,g⟩|⟨_,g⟩
    · have occupied := (prior j _ hj q g).2
      rw [← eq,h] at occupied
      exact False.elim (p occupied)
    exact h.symm.trans (eq.trans g)
  obtain ⟨L,covers⟩ := onto_tail back inj
  refine ⟨L,?_⟩
  intro a la pa
  obtain ⟨i,hi,rfl⟩ := covers a la
  rcases hf i hi with ⟨p,h⟩|⟨p,h⟩
  · exact ⟨i,hi,p,h⟩
  exact False.elim (p (h ▸ pa))
end CurlingFlow

namespace CurlingMotion
variable {D t w g back : ℕ → ℕ} {lo : ℕ → Prop}
def Exit (D : ℕ → ℕ) (z c m : ℕ) : Prop :=
  ∃ j, D j = c ∧ D (j+1) = z ∧ D (j+2) = c ∧ D (j+3) = m
end CurlingMotion

namespace CurlingAudit.Delay

structure General (D : Word) (c z M : ℕ) : Prop where
  small : c < z
  high : z < M
  heads : ∀ i, D i = M → D (i+1) = c ∨ D (i+1) = z
  forced : ∀ i, D i = M → D (i+1) = z → D (i+2) = M
  suffix : ∀ i j n, Missing D M i (n+1) → Missing D M j n → D (i+1) = D j
  nodouble : ∀ i, D i = c → D (i+1) ≠ c
  tie : ∀ i j n, Missing D M i (n+1) → Missing D M j (n+1) → D (i+1) = D (j+1)
def PaysDifferent (D : Word) (z i : ℕ) : Prop :=
  ∃ q, Complete D i q ∧ D (i+q) ≤ z ∧ D (i+3*q) < z ∧ D (i+q) ≠ D (i+3*q)
variable {D : Word} {c z M a p t i j n q k : ℕ}

theorem General.apart (R : General D c z M)
    (hn : 0 < n) (iz : D i = z) (uv : D (i+1) < D (j+1)) (vz : D (j+1) ≤ z)
    (same : ∀ r, r < n → D (i+2+r) = D (j+2+r))
    (none : ∀ r, r < n → D (i+2+r) ≠ M)
    (stop : D (i+2+n) = M) (stop' : D (j+2+n) = M) :
    D (j+1) = c ∧ D j = M := by
  have high := R.high
  have left : Missing D M i (n+1+1) := by
    refine ⟨?_, by rwa [show i+(n+1+1) = i+2+n by omega], ?_⟩
    · intro r hr
      cases r with
      | zero => simpa only [Nat.add_zero, iz] using high.ne
      | succ r =>
        cases r with
        | zero => exact ((lt_of_lt_of_le uv vz).trans high).ne
        | succ r =>
          rw [show i+(r+1+1) = i+2+r by omega]
          exact none r (by omega)
    · intro b bm hit
      have bz : D (b+1) = z := (hit 0 (by omega)).trans iz
      have bu : D (b+2) = D (i+1) := hit 1 (by omega)
      have bad := R.forced b bm bz
      omega
  have right : ∀ r, r < n+1 → D (j+1+r) ≠ M := by
    intro r hr
    cases r with
    | zero => exact (lt_of_le_of_lt vz high).ne
    | succ r =>
      rw [show j+1+(r+1) = j+2+r by omega, ← same r (by omega)]
      exact none r (by omega)
  have vc : D (j+1) = c := by
    by_contra ne
    apply uv.ne
    apply R.suffix i (j+1) (n+1) left
    refine ⟨right, by rwa [show j+1+(n+1) = j+2+n by omega], ?_⟩
    intro b bm hit
    have bj : D (b+1) = D (j+1) := hit 0 (by omega)
    rcases R.heads b bm with bc | bz
    · exact ne (bj.symm.trans bc)
    have bad := R.forced b bm bz
    exact right 1 (by omega) ((hit 1 (by omega)).symm.trans bad)
  refine ⟨vc,?_⟩
  by_contra ne
  apply uv.ne
  apply R.tie i j (n+1) left
  refine ⟨?_,by rwa [show j+(n+1+1) = j+2+n by omega],?_⟩
  · intro r hr
    cases r with
    | zero => exact ne
    | succ r =>
      rw [show j+(r+1) = j+1+r by omega]
      exact right r (by omega)
  intro b bm hit
  have bc : D (b+2) = c := (hit 1 (by omega)).trans vc
  rcases R.heads b bm with low | mid
  · exact R.nodouble (b+1) low bc
  have := R.forced b bm mid
  have := R.small
  omega

theorem General.cross (R : General D c z M)
    (iz : D i = z) (T : Complete D (i+1) q) (vz : D (i+1+q) ≤ z)
    (ne : D (i+1+q) ≠ D (i+1+3*q)) (low : D (i+1+3*q) < z)
    (past : i+1 < t) (endM : D t = M) (before : t < i+1+3*q) :
    D (i+2) = M := by
  classical
  have existsGap : ∃ k, 0 < k ∧ D (i+1+k) = M := by
    refine ⟨t-(i+1), by omega, ?_⟩
    rwa [show i+1+(t-(i+1)) = t by omega]
  let k := Nat.find existsGap
  obtain ⟨pos, finish⟩ : 0 < k ∧ D (i+1+k) = M := Nat.find_spec existsGap
  have le : k ≤ t-(i+1) := Nat.find_min' existsGap (by
    refine ⟨by omega, ?_⟩
    rwa [show i+1+(t-(i+1)) = t by omega])
  have first : ∀ r, 0 < r → r < k → D (i+1+r) ≠ M := by
    intro r pr lt eq
    have aux : k ≤ r := Nat.find_min' existsGap ⟨pr, eq⟩
    omega
  have inside := T.toSquareTail.earlier (lt_of_le_of_lt vz R.high).ne
    pos (by omega) finish first
  by_cases one : k = 1
  · rw [one] at finish
    exact finish
  exfalso
  have uv : D (i+1) < D (i+q+1) := by
    rw [show i+q+1 = i+1+q by omega]
    exact T.lower
  have v : D (i+q+1) ≤ z := by rwa [show i+q+1 = i+1+q by omega]
  obtain ⟨vc,prior⟩ := R.apart (n := k-1) (by omega) iz uv v
    (by
      intro r hr
      rw [show i+2+r = i+1+(r+1) by omega,
          show i+q+2+r = i+1+q+(r+1) by omega]
      exact T.eqn (r+1) (by omega) (by omega))
    (by
      intro r hr
      rw [show i+2+r = i+1+(r+1) by omega]
      exact first (r+1) (by omega) (by omega))
    (by rwa [show i+2+(k-1) = i+1+k by omega])
    (by
      rw [show i+q+2+(k-1) = i+1+q+k by omega]
      exact (T.eqn k pos (by omega)).symm.trans finish)
  have mid := T.eqn (q-1) (by omega) (by omega)
  have last := T.eqn (2*q-1) (by omega) (by omega)
  rw [show i+1+(q-1) = i+q by omega,show i+1+q+(q-1) = i+2*q by omega] at mid
  rw [show i+1+(2*q-1) = i+2*q by omega,
      show i+1+q+(2*q-1) = i+3*q by omega] at last
  have endM' := (mid.trans last).symm.trans prior
  have target := R.heads _ endM'
  rw [show i+3*q+1 = i+1+3*q by omega] at target
  rw [show i+q+1 = i+1+q by omega] at vc
  omega

theorem General.no_mixed (R : General D c z M)
    (terminal : ∀ i, D i < z → D (i+1) = M → D i = k)
    (ban : ∀ i, D i = k → D (i+1) = z → D (i+2) = k → D (i+3) ≠ M)
    (h : Partial D a p) (paid : PaysDifferent D z (a+2*p))
    (cmp : D (a+2*p-1) = z) (low : D (a+2*p) < z)
    (atC : D (a+3*p-2) = k) (atM : D (a+3*p-1) = M) : False := by
  let b := a+2*p-2
  have two := h.two
  have pre : D b = k := by
    have step := h.eqn (2*p-2) (by omega) (by omega)
    rw [show a+(2*p-2) = b by unfold b; omega,
        show a+p+(2*p-2) = a+3*p-2 by omega] at step
    exact step.trans atC
  have middle : D (b+1) = z := by
    rwa [show b+1 = a+2*p-1 by unfold b; omega]
  have id₂ : b+2 = a+2*p := by unfold b; omega
  rw [← id₂] at low paid
  obtain ⟨q, edge, vz, small, changed⟩ := paid
  have lag := h.delay_second (q := q) (by rwa [← id₂])
  have high := R.high
  have ne : b+2+3*q ≠ a+3*p-1 := by
    intro eq
    rw [eq, atM] at small
    omega
  have next : D (b+3) = M := by
    exact R.cross (i := b+1) middle edge vz changed small (by omega) atM (by omega)
  exact ban b pre middle (terminal (b+2) low next) next

theorem General.final_source (R : General D c z M)
    (above : ∀ i, z < D i → D i = M)
    (no3 : ∀ i, D i = z → D (i+1) = z → D (i+2) ≠ z)
    (h : Partial D a p) (cmp : D (a+2*p-1) = z) (d : D (a+2*p) = z)
    (atC : D (a+3*p-2) = k) (kz : k < z) : D a = M ∧ D (a+1) = c := by
  have two := h.two
  have gt := h.larger
  rw [h.same, d] at gt
  have am := above a gt
  refine ⟨am, ?_⟩
  rcases R.heads a am with yes | bad
  · exact yes
  · have three : 3 ≤ p := by
      by_contra! hp
      rw [show a+3*p-2 = a+2*p by omega, d] at atC
      omega
    have eq := h.eqn 1 (by omega) (by omega)
    have eq' := h.eqn (p+1) (by omega) (by omega)
    rw [show a+(p+1) = a+p+1 by omega, show a+p+(p+1) = a+2*p+1 by omega] at eq'
    have ban := no3 (a+2*p-1) cmp (by rwa [show a+2*p-1+1 = a+2*p by omega])
    rw [show a+2*p-1+2 = a+2*p+1 by omega] at ban
    exact (ban ((eq.trans eq').symm.trans bad)).elim
end CurlingAudit.Delay

namespace Isolated
open F3Trace CurlingAudit.Delay

structure Clusters (D : ℕ → ℕ) (c k z m : ℕ) : Prop
    extends CurlingAudit.Delay.General D c z m where
  low : k < z
  above : ∀ i, z < D i → D i = m
  terminal : ∀ i, D i < z → D (i + 1) = m → D i = k
  entry : ∀ i, D (i + 2) = m → D (i + 1) = k ∨ D i = m ∧ D (i + 1) = z
  noExit : ¬ CurlingMotion.Exit D z k m

structure LastRow (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m N : ℕ) : Prop where
  sample : ∃ t, weight e t = z
  cheaper : ∀ a b j, ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j →
    weight e a ≠ z ∧ (weight e a = m → weight e b = z ∧ e (b + 1) < e b + j + C.len)
  low : ∀ n j p s f q r, N ≤ n → weight e n < z →
    F3Trace.Window w C e n j p s f B q r → r = 0 ∧ weight e (n - q) ≤ z
def LowEdge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z n u : ℕ) : Prop :=
  ∃ j p s f q, F3Trace.Window w C e n j p s f B q 0 ∧
    n = u + 3 * q ∧ weight e (n - q) ≤ z
def FirstEdge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (c z m n u : ℕ) : Prop :=
  weight e u = m ∧ weight e (u + 1) = c ∧
    ∃ j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
      n + 1 = u + 3 * q ∧ weight e (second n q) = z
def Edge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (c z m n u : ℕ) : Prop :=
  (weight e n < z ∧ LowEdge w C e B z n u) ∨
  (weight e n = m ∧ (FirstEdge w C e B c z m n u ∨
    (weight e u = m ∧ weight e (u + 1) = z ∧ n = u + 2)))
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b c k m n q r u t z N K Y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma fromLeast (v : LastRow w C e B z m N) (ne : weight e n ≠ z) :
    ∃ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j := by
  obtain ⟨t,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (t + 1) - e t := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step t) (h.late _) (h.late _) diff
  rcases fork with up|bad
  · exact ⟨t,j,up⟩
  exact False.elim ((v.cheaper _ _ _ bad).1 hit)
lemma lowSource (d : LowEdge w C e B z n u) :
    u ≤ n ∧ weight e u < z ∧ ∃ q, CurlingAudit.Delay.Complete (weight e) u q ∧
      weight e (u + q) ≤ z ∧ n = u + 3 * q ∧ weight e (u + q) ≠ weight e n := by
  obtain ⟨j,p,s,f,q,v,st,lo⟩ := d
  have g := h.complete v st
  have pos := g.pos
  have cp := g.eqn q pos (by omega)
  have diff := (h.coding.different v.fork).symm
  rw [show n - q = u + q + q by omega,← cp] at lo diff
  exact ⟨by omega,g.lower.trans_le lo,q,g,lo,st,diff⟩
lemma lowUnique (d : LowEdge w C e B z a u) (b' : LowEdge w C e B z b u) :
    a = b := by
  obtain ⟨_,_,_,_,_,v,st,_⟩ := d
  obtain ⟨_,_,_,_,_,v',st',_⟩ := b'
  exact h.fullUnique v v' st st'
lemma lowSaturation (v : LastRow w C e B z m N) (off : Offers w C e B K) :
    ∃ Y, ∀ u, Y ≤ u → weight e u < z → PaysDifferent (weight e) z u := by
  have need (n : ℕ) (late : N + K ≤ n) (small : weight e n < z) :
      ∃ u, LowEdge w C e B z n u := by
    obtain ⟨i,j,fork⟩ := h.fromLeast v small.ne
    obtain ⟨p,s,f,q,r,g⟩ := off n (by omega) i j fork
    obtain ⟨rfl,lo⟩ := v.low _ _ _ _ _ _ _ (by omega) small g
    have := g.fits
    exact ⟨n - 3 * q,j,p,s,f,q,g,by omega,lo⟩
  obtain ⟨Y,allPaid⟩ := CurlingFlow.saturation (fun i => weight e i < z)
    (LowEdge w C e B z) need
    (fun _ _ _ _ d => ⟨(h.lowSource d).1,(h.lowSource d).2.1⟩)
    (fun _ _ _ _ _ _ _ x y => h.lowUnique x y)
  refine ⟨Y,?_⟩
  intro u late small
  obtain ⟨n,_,lo,edge⟩ := allPaid u late small
  obtain ⟨_,_,q,g,cmp,rfl,diff⟩ := h.lowSource edge
  exact ⟨q,g,cmp,lo,diff⟩
lemma noThree (i : ℕ) (l : weight e i = z) (r : weight e (i + 1) = z) :
    weight e (i + 2) ≠ z := by
  intro bad
  have ban := h.ordered i 1 (by decide) (by
    intro t lo hi
    rw [show t = 1 by omega,r]
    exact bad.symm)
  omega
lemma firstBill (g : Clusters (weight e) c k z m)
    (paid : ∀ u, Y ≤ u → weight e u < z → PaysDifferent (weight e) z u)
    (v : F3Trace.Window w C e n j p s f B q 1) (late : 3 * Y + 2 ≤ n)
    (atC : weight e (n - 1) = k) (atM : weight e n = m)
    (cmp : weight e (n - q) = z) (st : n + 1 = u + 3 * q) :
    FirstEdge w C e B c z m n u := by
  have cz := g.low
  have two : 2 ≤ q := by
    have := v.pos
    by_contra! tiny
    rw [show q = 1 by omega] at cmp
    omega
  have d := h.partialPay v two st
  rw [show n - q = u + 2 * q - 1 by omega] at cmp
  rw [show n - 1 = u + 3 * q - 2 by omega] at atC
  have last : weight e (u + 3 * q - 1) = m := by
    rwa [show u + 3 * q - 1 = n by omega]
  have eq : weight e (u + 2 * q) = z := by
    rcases lt_trichotomy (weight e (u + 2 * q)) z with low|yes|high
    · have pay := paid _ (by omega) low
      exact False.elim (g.toGeneral.no_mixed g.terminal
        (fun i x y z' r => g.noExit ⟨i,x,y,z',r⟩) d pay cmp low atC last)
    · exact yes
    have up := g.above _ high
    have gt := d.larger
    rw [d.same] at gt
    have := g.above u (by omega)
    omega
  obtain ⟨x,y⟩ := g.toGeneral.final_source g.above (fun i => h.noThree i) d cmp eq atC g.low
  refine ⟨x,y,j,p,s,f,q,v,st,?_⟩
  rwa [second,ite_eq_right (show q ≠ 1 by omega),show n - q + 1 = u + 2 * q by omega]
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i n q r t u m N z : ℕ}

structure Ordinary (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (x : ℕ → ℕ) (n : ℕ) : Prop where
  two : 2 ≤ n
  prior : x (n - 1) = z → x (n - 2) ≤ z
  predict : (x (n - 2) ≠ x (n - 1) ∧ x n = z) ∨
    (3 ≤ n ∧ x (n - 2) = z ∧ x (n - 1) = z ∧ Key w C e B z (x (n - 3)) (x n))

structure Signed (x : ℕ → ℕ) (z n q r : ℕ) : Prop
    extends CurlingCycle.Paid x n q r where
  against : r = 1 → x (n - q) = z

structure Deviation (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (x y : ℕ → ℕ) (z m N a n : ℕ) : Prop where
  row : LastRow w C e B z m N
  above : ∀ i, z < weight e i → weight e i = m
  base : Ordinary w C e B z x n
  actual : Chosen w C e B y a n
  late : N ≤ a
  before : ∀ i, i < n → y i = x i
  change : y n ≠ x n
lemma LastRow.pref (v : LastRow w C e B z m N) : Preferred w C e z :=
  ⟨v.sample,fun _ _ _ h => (v.cheaper _ _ _ h).1⟩
lemma Deviation.text (v : Deviation w C e B x y z m N a n) (i : ℕ) (l : i < n) :
    weight e (a + i) = x i := (v.actual.text i l.le).trans (v.before i l)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma changedHigh (v : Deviation w C e B x y z m N a n) : weight e (a + n) ≠ z := by
  rw [v.actual.text _ le_rfl]
  rcases v.base.predict with ⟨_,eq⟩|⟨fit,l,r,_⟩
  · rw [← eq]
    exact v.change
  intro bad
  have no := h.noThree (z := z) (a + (n - 2)) ((v.text _ (by omega)).trans l)
    (by rw [show a + (n - 2) + 1 = a + (n - 1) by omega,v.text _ (by omega),r])
  apply no
  rw [show a + (n - 2) + 2 = a + n by omega,v.actual.text _ le_rfl,bad]
omit h in
lemma clippedChange (v : Deviation w C e B x y z m N a n)
    (d : F3Trace.Window w C e (a + n) j p s f B q 1) :
    y n = m ∧ x (n - q) = z := by
  have pos := d.pos
  have fit := v.actual.fit _ _ _ _ _ _ d
  have := v.late
  have last : weight e (a + n) = m := by
    rcases lt_or_gt_of_ne (v.row.cheaper _ _ _ d.fork).1 with low|high
    · have := (v.row.low _ _ _ _ _ _ _ (by omega) low d).1
      omega
    exact v.above _ high
  have cmp := ((v.row.cheaper _ _ _ d.fork).2 last).1
  rw [show a + n - q = a + (n - q) by omega,v.text _ (by omega)] at cmp
  exact ⟨(v.actual.text _ le_rfl).symm.trans last,cmp⟩
lemma signed (v : Deviation w C e B x y z m N a n)
    (d : F3Trace.Window w C e (a + n) j p s f B q r) (long : 2 ≤ q) :
    Signed x z n q r := by
  have pay := h.chosenPaid v.actual d long
  refine ⟨⟨⟨pay.tag,pay.long,pay.fits,?_⟩,?_,?_⟩,?_⟩
  · intro i lo hi
    rw [← v.before i (by omega),← v.before _ hi]
    exact pay.copies i lo hi
  · intro full fit
    rw [← v.before (n - 3 * q) (by omega),← v.before (n - q) (by omega)]
    exact pay.complete full fit
  · intro partial_ fit
    rw [← v.before (n - q + 1) (by omega),← v.before (n + 1 - 3 * q) (by omega)]
    exact pay.partialSource partial_ fit
  intro tag
  subst r
  exact (clippedChange v d).2
lemma oneChange (v : Deviation w C e B x y z m N a n)
    (d : F3Trace.Window w C e (a + n) j p s f B 1 r) :
    r = 0 ∧ x (n - 2) = x (n - 1) := by
  have size := v.base.two
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have cp := (h.localFull v.actual d).2.1
    rw [v.before _ (by omega),v.before _ (by omega)] at cp
    exact ⟨rfl,cp⟩
  have bad := (h.localPart v.actual d).2.2 size
  rw [v.before _ (by omega),v.before _ (by omega)] at bad
  have eq := (clippedChange v d).2
  have := v.base.prior eq
  omega
lemma keyBy (v : Deviation w C e B x y z m N a n)
    (allFull : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r →
      r = 0 ∧ weight e (a + n - q) = z ∧ weight e (a + n - 3 * q) = b) :
    Key w C e B z b (y n) :=
  ⟨a + n,⟨h.changedHigh v,v.row.sample,v.actual.offers,allFull,
    h.preferredFork v.row.pref (h.changedHigh v)⟩,v.actual.text _ le_rfl⟩

theorem nonlocalChange (v : Deviation w C e B x y z m N a n) :
    ∃ q r, Signed x z n q r ∧ (r = 1 → y n = m) := by
  classical
  by_contra bad
  have localOnly (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 := by
    have := d.pos
    by_contra ne
    exact bad ⟨q,r,h.signed v d (by omega),fun eq => by
      subst r
      exact (clippedChange v d).1⟩
  rcases v.base.predict with ⟨diff,_⟩|⟨size,_,last,key⟩
  · obtain ⟨_,_,_,_,_,_,d⟩ := h.windowAt v.row.pref v.actual
      (by rw [← v.actual.text _ le_rfl]; exact h.changedHigh v)
    rw [localOnly _ _ _ _ _ _ d] at d
    exact diff (h.oneChange v d).2
  apply v.change
  refine h.keyRight ?_ key
  apply h.keyBy v
  intro j p s f q r d
  have eq := localOnly _ _ _ _ _ _ d
  subst q
  rw [show a + n - 1 = a + (n - 1) by omega,
    show a + n - 3 * 1 = a + (n - 3) by omega]
  exact ⟨(h.oneChange v d).1,(v.text _ (by omega)).trans last,v.text _ (by omega)⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a i k n q r t u m N z : ℕ}
def retained (k z m i : ℕ) := if i = 0 then m else if i = 1 ∨ i % 3 = 0 then k else z
lemma retainedStep (key : Key w C e B z k k) (small : k < z)
    (l : 4 ≤ n) (r : n < 11) : Ordinary w C e B z (retained k z m) n := by
  have other (a b : ℕ) (ab : a ≠ b) (le : a ≤ z)
      (one : retained k z m (n - 2) = a) (two : retained k z m (n - 1) = b)
      (next : retained k z m n = z) : Ordinary w C e B z (retained k z m) n := by
    refine ⟨by omega,fun _ => le_of_eq_of_le one le,Or.inl ⟨?_,next⟩⟩
    rwa [one,two]
  rcases show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact other z k small.ne' le_rfl rfl rfl rfl
  · exact other k z small.ne small.le rfl rfl rfl
  · exact ⟨by decide,fun _ => le_rfl,Or.inr ⟨by decide,rfl,rfl,key⟩⟩
  · exact other z k small.ne' le_rfl rfl rfl rfl
  · exact other k z small.ne small.le rfl rfl rfl
  · exact ⟨by decide,fun _ => le_rfl,Or.inr ⟨by decide,rfl,rfl,key⟩⟩
  exact other z k small.ne' le_rfl rfl rfl rfl

theorem retainedOnly (d : Signed (retained k z m) z n q r)
    (small : k < z) (high : z < m) (l : 4 ≤ n) (u : n < 11) :
    n = 10 ∧ q = 3 ∧ r = 0 := by
  have len := d.long
  have bit := d.tag
  have room := d.fits
  have first (lo : n + 1 + r ≤ 3 * q) : False := by
    have eq := d.copies 0 (by omega) (by omega)
    have km := small.trans high
    rw [Nat.zero_add] at eq
    change m = retained k z m q at eq
    unfold retained at eq
    split at eq
    · omega
    split at eq
    · omega
    omega
  have later : 3 * q < n + 1 + r := lt_of_not_ge first
  by_cases two : q = 2
  · subst q
    exfalso
    by_cases tiny : n ≤ 5
    · have eq := d.against (by omega)
      rw [show n - 2 = 3 by omega] at eq
      exact small.ne eq
    by_cases early : n ≤ 7
    · exact small.ne (d.copies 3 (by omega) (by omega))
    by_cases eight : n = 8
    · exact small.ne' (d.copies 4 (by omega) (by omega))
    exact small.ne (d.copies 6 (by omega) (by omega))
  have three : q = 3 := by omega
  subst q
  by_cases early : n + r ≤ 9
  · exact False.elim (small.ne (d.copies 1 (by omega) (by omega)))
  by_cases nine : n = 9
  · subst n
    exact False.elim (small.ne (d.against (by omega)))
  have ten : n = 10 := by omega
  subst n
  by_cases one : r = 1
  · have bad : z < z := d.partialSource one (by decide)
    exact (lt_irrefl _ bad).elim
  exact ⟨rfl,rfl,by omega⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma depart (v : LastRow w C e B z m N)
    (above : ∀ i, z < weight e i → weight e i = m)
    (word : Often (weight e) x t) (fit : t ≤ u)
    (ban : ¬ Often (weight e) x u)
    (steps : ∀ n, t ≤ n → n < u → Ordinary w C e B z x n) :
    ∃ a n y, t ≤ n ∧ n < u ∧ Deviation w C e B x y z m N a n := by
  classical
  obtain ⟨y,walk,start,choices⟩ := word.walk h.finite (price w C e B) fit
  have ex : ∃ n, n < u ∧ y n ≠ x n := by
    by_contra! agree
    exact ban (walk.change agree)
  let n := Nat.find ex
  have spec : n < u ∧ y n ≠ x n := Nat.find_spec ex
  have lo : t ≤ n := le_of_not_gt fun lt => spec.2 (start n lt)
  have before (i : ℕ) (hi : i < n) : y i = x i := by
    by_contra ne
    exact Nat.find_min ex hi ⟨hi.trans spec.1,ne⟩
  obtain ⟨a,late,chosen⟩ := h.chooseWord (n := n) (walk.shortenWord spec.1)
    (choices n lo spec.1) N
  exact ⟨a,n,y,lo,spec.1,v,above,steps n lo spec.1,chosen,late,before,spec.2⟩
lemma retainedBan (k z m : ℕ) : ¬ Often (weight e) (retained k z m) 11 := by
  intro occurs
  obtain ⟨a,_,f⟩ := occurs 0
  apply h.cube_free (a + 2) 3 (by decide)
  intro i hi
  rw [Nat.add_assoc a 2 i,Nat.add_assoc a (2 + i) 3,f _ (by omega),f _ (by omega)]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

theorem noRetained (v : LastRow w C e B z m N)
    (above : ∀ i, z < weight e i → weight e i = m)
    (key : Key w C e B z k k) (small : k < z) (high : z < m)
    (noKK : ∀ i, weight e i = k → weight e (i + 1) ≠ k) :
    ¬ Four (weight e) m k z k := by
  intro seen
  have seed : Often (weight e) (retained k z m) 4 := by
    intro T
    obtain ⟨a,l,h0,h1,h2,h3⟩ := seen T
    refine ⟨a,l,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    exact h3
  obtain ⟨a,n,y,lo,hi,d⟩ := h.depart v above seed (by decide : 4 ≤ 11)
    (h.retainedBan k z m) (fun _ => retainedStep key small)
  obtain ⟨q,r,pay,_⟩ := h.nonlocalChange d
  obtain ⟨rfl,_,_⟩ := retainedOnly pay small high lo hi
  have second : Key w C e B z k (y 10) := by
    apply h.keyBy d
    intro j p s f q r word
    have long : 2 ≤ q := by
      have := word.pos
      by_contra! tiny
      have one : q = 1 := by omega
      subst q
      exact small.ne' (h.oneChange d word).2
    obtain ⟨_,rfl,rfl⟩ := retainedOnly (h.signed d word long) small high lo hi
    rw [show a + 10 - 3 = a + 7 by omega,show a + 10 - 3 * 3 = a + 1 by omega]
    exact ⟨rfl,d.text 7 (by decide),d.text 1 (by decide)⟩
  have last := h.keyRight second key
  exact noKK (a + 9) (d.text 9 (by decide)) ((d.actual.text 10 le_rfl).trans last)
end Stream
end Isolated

namespace CurlingLaps
variable {lo : ℕ → Prop} {g back o : ℕ → ℕ} {a b z k n : ℕ}

structure Perm (lo : ℕ → Prop) (g : ℕ → ℕ) (z : ℕ) : Prop where
  small : ∀ a, lo a → a < z
  next : ∀ a, lo a → lo (g a)
  inj : ∀ a b, lo a → lo b → g a = g b → a = b

structure Ring (lo : ℕ → Prop) (g : ℕ → ℕ) (b k : ℕ) (o : ℕ → ℕ) : Prop where
  pos : 0 < k
  start : o 0 = b
  stays : ∀ i, lo (o i)
  step : ∀ i, o (i + 1) = g (o i)
  turn : ∀ i, o (i + k) = o i
  unique : ∀ i p, o i = o (i + p) → k ∣ p

theorem Perm.lap (v : Perm lo g z) (hb : lo b) :
    ∃ k o, Ring lo g b k o := by
  classical
  let f : ℕ → ℕ := Nat.rec b (fun _ x => g x)
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have stays (i : ℕ) : lo (f i) := by
    induction i with
    | zero => exact hb
    | succ i ih => exact v.next _ ih
  have cancel (i p : ℕ) (same : f i = f (i + p)) : f p = b := by
    induction i with
    | zero =>
      rw [Nat.zero_add] at same
      exact same.symm
    | succ i ih =>
      rw [Nat.succ_add] at same
      exact ih (v.inj _ _ (stays i) (stays (i + p)) same)
  have rep : ∃ p, 0 < p ∧ f p = b := by
    let F (i : Fin (z + 1)) : Fin z := ⟨f i.val,v.small _ (stays _)⟩
    have bad : ¬ Function.Injective F := by
      intro one
      have := Fintype.card_le_of_injective F one
      simp at this
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    have same : f i.val = f j.val := congrArg Fin.val eq
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine ⟨j.val - i.val,by omega,cancel i.val _ ?_⟩
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    refine ⟨i.val - j.val,by omega,cancel j.val _ ?_⟩
    rw [show j.val + (i.val - j.val) = i.val by omega]
    exact same.symm
  have minP (P : ℕ → Prop) (s : ∃ n, P n) : ∃ n, P n ∧ ∀ i, P i → n ≤ i :=
    ⟨Nat.find s,Nat.find_spec s,fun i hi => Nat.find_min' s hi⟩
  obtain ⟨h,⟨pos,root⟩,mn⟩ := minP _ rep
  have turn (i : ℕ) : f (i + h) = f i := by
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact root
    | succ i ih =>
      rw [Nat.succ_add]
      exact congrArg g ih
  have divides (p : ℕ) (hit : f p = b) : h ∣ p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases zero : p = 0
      · rw [zero]
        exact dvd_zero _
      have le : h ≤ p := mn p ⟨by omega,hit⟩
      have earlier := turn (p - h)
      rw [Nat.sub_add_cancel le,hit] at earlier
      have div := ih (p - h) (by omega) earlier.symm
      have add : h ∣ p - h + h := dvd_add div (dvd_refl h)
      rwa [Nat.sub_add_cancel le] at add
  exact ⟨h,f,pos,rfl,stays,step,turn,fun i p eq => divides p (cancel i p eq)⟩
lemma Ring.prev (v : Ring lo g b k o) : g (o (k - 1)) = b := by
  have pos := v.pos
  have hit := v.turn 0
  rw [Nat.zero_add,v.start] at hit
  rw [← v.step,show k - 1 + 1 = k by omega,hit]
def spelling (o : ℕ → ℕ) (z a i : ℕ) :=
  if i = 0 then a else if i % 3 = 2 then o (i / 3) else z
lemma spelling_pos (o : ℕ → ℕ) (z a : ℕ) (pos : 0 < n) :
    spelling o z a n = if n % 3 = 2 then o (n / 3) else z :=
  ite_eq_right pos.ne'
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o : ℕ → ℕ} {a c i k n q r m N z : ℕ}
def Low (D : ℕ → ℕ) (z i : ℕ) := Present D i ∧ i < z
def entryWord (o : ℕ → ℕ) (z m i : ℕ) :=
  if i = 0 then m else if i % 3 = 1 then o (i / 3) else z

structure Orbit (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (g o : ℕ → ℕ) (z c k : ℕ) : Prop extends Ring (Low (weight e) z) g c k o where
  keys : ∀ i, Key w C e B z (o i) (o (i + 1))
lemma entryLow (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (low : n % 3 = 1) :
    entryWord o z m n = o (n / 3) := by
  rw [entryWord,ite_eq_right pos.ne',ite_eq_left low]
lemma entryBase (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (base : n % 3 ≠ 1) :
    entryWord o z m n = z := by
  rw [entryWord,ite_eq_right pos.ne',ite_eq_right base]
namespace Orbit
variable (v : Orbit w C e B g o z c k)
include v
lemma periodic (m : ℕ) (l : 0 < i) :
    entryWord o z m (i + 3 * k) = entryWord o z m i := by
  by_cases low : i % 3 = 1
  · rw [entryLow _ _ _ (by omega) (by omega),entryLow _ _ _ l low,
      show (i + 3 * k) / 3 = i / 3 + k by omega,v.turn]
  rw [entryBase _ _ _ (by omega) (by omega),entryBase _ _ _ l low]
lemma spelling (high : z < m) (fit : n ≤ 9 * k) :
    CurlingCycle.Spelling (entryWord o z m) z n (3 * k) := by
  have size := v.pos
  have small (j : ℕ) := (v.stays j).2
  refine ⟨by omega,by omega,(small 0).ne,?_,?_,?_⟩
  · rw [entryBase o z m (n := 3 * k) (by omega) (by omega)]
    exact high.ne'
  · intro i p lo _ ne eq
    have fi : i % 3 = 1 := by
      by_contra bad
      exact ne (entryBase _ _ _ lo bad)
    have fj : (i + p) % 3 = 1 := by
      by_contra bad
      exact ne (eq.trans (entryBase _ _ _ (by omega) bad))
    rw [entryLow _ _ _ lo fi,entryLow _ _ _ (by omega) fj,
      show (i + p) / 3 = i / 3 + p / 3 by omega] at eq
    obtain ⟨d,hit⟩ := v.unique _ _ eq
    refine ⟨d,?_⟩
    rw [Nat.mul_assoc,← hit]
    omega
  intro i lo _ first next
  have no (j : ℕ) (l : 0 < j) (eq : entryWord o z m j = z) : j % 3 ≠ 1 := by
    intro yes
    rw [entryLow _ _ _ l yes] at eq
    exact (small _).ne eq
  have := no i lo first
  have := no (i + 1) (by omega) next
  rw [entryLow _ _ _ (by omega) (by omega)]
  exact (small _).ne
lemma only (high : z < m) (fit : n < 9 * k)
    (d : Signed (entryWord o z m) z n q r) :
    n + 1 = 9 * k ∧ q = 3 * k ∧ r = 1 := by
  have tag := d.tag
  rcases d.toTest.window (v.spelling high fit.le) with ⟨_,_,_,eq⟩|⟨eq,le⟩
  · exact False.elim (high.ne' (show m = z from eq))
  omega
lemma ordinary (high : z < m) (fit : 2 ≤ n) :
    Ordinary w C e B z (entryWord o z m) n := by
  have small (j : ℕ) := (v.stays j).2
  by_cases two : n = 2
  · subst n
    have low := small 0
    exact ⟨fit,fun e => (low.ne e).elim,Or.inl ⟨(low.trans high).ne',rfl⟩⟩
  by_cases low : n % 3 = 1
  · have last := entryBase o z m (n := n - 1) (by omega) (by omega)
    have prev := entryBase o z m (n := n - 2) (by omega) (by omega)
    refine ⟨fit,fun _ => prev.le,Or.inr ⟨by omega,prev,last,?_⟩⟩
    rw [entryLow o z m (n := n - 3) (by omega) (by omega),entryLow _ _ _ (by omega) low,
      show n / 3 = (n - 3) / 3 + 1 by omega]
    exact v.keys _
  refine ⟨fit,?_,Or.inl ⟨?_,entryBase _ _ _ (by omega) low⟩⟩
  · intro _
    by_cases vtx : (n - 2) % 3 = 1
    · rw [entryLow _ _ _ (by omega) vtx]
      exact (small _).le
    rw [entryBase _ _ _ (by omega) vtx]
  by_cases vtx : (n - 2) % 3 = 1
  · rw [entryLow _ _ _ (by omega) vtx,entryBase _ _ _ (by omega) (by omega)]
    exact (small _).ne
  rw [entryBase _ _ _ (by omega) vtx,entryLow _ _ _ (by omega) (by omega)]
  exact (small _).ne'
lemma ban (h : Stream w A C R S B M L e) (high : z < m) :
    ¬ Often (weight e) (entryWord o z m) (9 * k) := by
  intro word
  obtain ⟨a,_,text⟩ := word 0
  have := v.pos
  have rise := h.ordered a (3 * k) (by omega) (by
    intro r p u
    rw [show a + 3 * k + r = a + (r + 3 * k) by omega,
      text _ (by omega),text _ (by omega),v.periodic m p])
  have zero : weight e a = m := text 0 (by omega)
  rw [zero,text _ (by omega),entryBase _ _ _ (by omega) (by omega)] at rise
  omega

theorem exit (h : Stream w A C R S B M L e) (row : LastRow w C e B z m N)
    (above : ∀ i, z < weight e i → weight e i = m)
    (high : z < m) (seen : CurlingWords.Pair (weight e) m c) :
    ∃ i, weight e i = z ∧ weight e (i + 1) = z ∧
      weight e (i + 2) = o (k - 1) ∧ weight e (i + 3) = m := by
  have seed : Often (weight e) (entryWord o z m) 2 := by
    intro T
    obtain ⟨a,l,h0,h1⟩ := seen T
    refine ⟨a,l,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact h0
    exact h1.trans v.start.symm
  have size := v.pos
  obtain ⟨a,n,y,_,hi,d⟩ := h.depart row above seed (by omega) (v.ban h high)
    (fun _ fit _ => v.ordinary high fit)
  obtain ⟨q,r,pay,last⟩ := h.nonlocalChange d
  obtain ⟨end_,_,tag⟩ := v.only high hi pay
  refine ⟨a + (n - 3),?_,?_,?_,?_⟩
  · rw [d.text _ (by omega),entryBase _ _ _ (by omega) (by omega)]
  · rw [show a + (n - 3) + 1 = a + (n - 2) by omega,d.text _ (by omega),
      entryBase _ _ _ (by omega) (by omega)]
  · rw [show a + (n - 3) + 2 = a + (n - 1) by omega,d.text _ (by omega),
      entryLow _ _ _ (by omega) (by omega),show (n - 1) / 3 = k - 1 + k + k by omega,
      v.turn,v.turn]
  rw [show a + (n - 3) + 3 = a + n by omega,d.actual.text _ le_rfl,last tag]
end Orbit
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b c k m n q r u t z N K Y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma edgeBack (g : Clusters (weight e) c k z m) (d : Edge w C e B c z m n u) :
    u ≤ n ∧ weight e u ≠ z := by
  have zm := g.high
  rcases d with ⟨_,d⟩|⟨_,⟨atM,_,_,_,_,_,_,v,st,_⟩|⟨atM,_,st⟩⟩
  · obtain ⟨le,lt,_⟩ := h.lowSource d
    exact ⟨le,lt.ne⟩
  · have := v.pos
    omega
  omega
lemma edgeUnique (g : Clusters (weight e) c k z m) (d : Edge w C e B c z m a u)
    (f : Edge w C e B c z m b u) : a = b := by
  have zm := g.high
  have cz := g.small
  rcases d with ⟨_,d⟩|⟨_,d⟩
  · rcases f with ⟨_,f⟩|⟨_,f⟩
    · exact h.lowUnique d f
    have := (h.lowSource d).2.1
    rcases f with ⟨x,_⟩|⟨x,_⟩
    · omega
    omega
  rcases f with ⟨_,f⟩|⟨_,f⟩
  · have := (h.lowSource f).2.1
    rcases d with ⟨x,_⟩|⟨x,_⟩
    · omega
    omega
  rcases d with ⟨_,x,_,_,_,_,_,v,st,good⟩|⟨_,x,st⟩
  · rcases f with ⟨_,_,_,_,_,_,_,v',st',good'⟩|⟨_,bad,_⟩
    · exact h.partUnique v v' st st' (good.trans good'.symm)
    omega
  rcases f with ⟨_,bad,_⟩|⟨_,_,st'⟩
  · omega
  exact st.trans st'.symm
lemma bill (g : Clusters (weight e) c k z m) (v : LastRow w C e B z m N)
    (off : Offers w C e B K)
    (paid : ∀ u, Y ≤ u → weight e u < z → PaysDifferent (weight e) z u)
    (late : N + K + 3 * Y + 2 ≤ a)
    (fork : ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j) :
    Distinguish w C e B (fun i => weight e i ≠ z) (Edge w C e B c z m) a b ∨
    (weight e a = m ∧ weight e b = z ∧ weight e (a - 2) = m ∧ weight e (a - 1) = z) := by
  obtain ⟨diff,top⟩ := v.cheaper _ _ _ fork
  obtain ⟨p,s,f,q,r,d⟩ := off a (by omega) b j fork
  rcases lt_or_gt_of_ne diff with low|high
  · obtain ⟨rfl,le⟩ := v.low _ _ _ _ _ _ _ (by omega) low d
    have := d.fits
    exact Or.inl ⟨diff,a - 3 * q,Or.inl ⟨low,j,p,s,f,q,d,by omega,le⟩,
      j,p,s,f,q,0,d,by omega,fork⟩
  have atM := g.above a high
  have entry := g.entry (a - 2) (by rwa [show a - 2 + 2 = a by omega])
  rw [show a - 2 + 1 = a - 1 by omega] at entry
  rcases entry with atC|⟨prior,prev⟩
  · obtain ⟨cmp,clip⟩ := (v.cheaper _ _ _ d.fork).2 atM
    rw [d.back,← d.next] at clip
    have tag : r = 1 := by
      rcases d.clip with ⟨_,no⟩|⟨yes,_⟩
      · omega
      exact yes
    subst r
    have := d.fits
    have st : a + 1 = a + 1 - 3 * q + 3 * q := by omega
    have edge := h.firstBill g paid d (by omega) atC atM cmp st
    exact Or.inl ⟨diff,_,Or.inr ⟨atM,Or.inl edge⟩,j,p,s,f,q,1,d,st,fork⟩
  exact Or.inr ⟨atM,(top atM).1,prior,prev⟩
lemma distinguish (g : Clusters (weight e) c k z m) (v : LastRow w C e B z m N)
    (off : Offers w C e B K)
    (paid : ∀ u, Y ≤ u → weight e u < z → PaysDifferent (weight e) z u)
    (late : N + K + 3 * Y + 2 ≤ a) (lb : 2 ≤ b)
    (last : weight e (a - 1) = weight e (b - 1))
    (prior : weight e (a - 2) = weight e (b - 2))
    (fork : ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j) :
    Distinguish w C e B (fun i => weight e i ≠ z) (Edge w C e B c z m) a b := by
  rcases h.bill g v off paid late fork with yes|⟨_,bad,l,r⟩
  · exact yes
  have forced := g.forced (b - 2) (prior.symm.trans l) (by
    rw [show b - 2 + 1 = b - 1 by omega,← last,r])
  rw [show b - 2 + 2 = b by omega] at forced
  have := g.high
  omega

theorem noClusters (g : Clusters (weight e) c k z m)
    (v : LastRow w C e B z m N) : False := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨Y,paid⟩ := h.lowSaturation v off
  apply h.impossible (pay := fun i => weight e i ≠ z) (link := Edge w C e B c z m)
    (N := N + K + 3 * Y + 2)
  refine ⟨?_,fun _ _ _ _ d => h.edgeBack g d,
    fun _ _ _ _ _ _ _ d f => h.edgeUnique g d f,?_⟩
  · intro a late ne
    obtain ⟨b,j,fork⟩ := h.fromLeast v ne
    rcases h.bill g v off paid late fork with ⟨_,i,edge,_⟩|⟨atM,_,prev,last⟩
    · exact ⟨i,edge⟩
    refine ⟨a - 2,Or.inr ⟨atM,Or.inr ⟨prev,?_,by omega⟩⟩⟩
    rwa [show a - 2 + 1 = a - 1 by omega]
  intro a b la lb first second ne
  have diff : e (a + 1) - e a ≠ e (b + 1) - e b := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step a) (h.step b) (h.late _) (h.late _) diff
  rcases fork with left|right
  · exact Or.inl (h.distinguish g v off paid (by omega) (by omega) first second left)
  exact Or.inr (h.distinguish g v off paid (by omega) (by omega) first.symm second.symm right)
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a c k m N z : ℕ}

structure Pattern (D : ℕ → ℕ) (c k z m : ℕ) : Prop
    extends CurlingAudit.Delay.General D c z m where
  low : k < z
  above : ∀ i, z < D i → D i = m
  terminal : ∀ i, D i < z → D (i + 1) = m → D i = k
  entry : ∀ i, D (i + 2) = m → D (i + 1) = k ∨ D i = m ∧ D (i + 1) = z
  regular : ∀ a, Low D z a → CurlingWords.Pair D a z
  mc : CurlingWords.Pair D m c
  steady : ∀ i, Often D (fun j => D (i + j)) 4
  same : ∀ i j, Missing D m i 3 → Missing D m j 3 → D i = D j
lemma Pattern.retain (p : Pattern D c k z m)
    (exit : ∃ i, D i = z ∧ D (i + 1) = z ∧ D (i + 2) = k ∧ D (i + 3) = m)
    (other : CurlingMotion.Exit D z k m) :
    k = c ∧ Four D m k z k := by
  obtain ⟨i,iz,iz',ik,im⟩ := exit
  obtain ⟨j,jk,jz,jk',jm⟩ := other
  have high := p.high
  have low := p.low
  have left : Missing D m i 3 := by
    refine ⟨?_,im,?_⟩
    · intro r hr
      rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
      · rw [Nat.add_zero]; omega
      all_goals omega
    intro b bm eq
    have bz : D (b + 1) = z := (eq 0 (by decide)).trans iz
    exact high.ne' ((p.forced b bm bz).symm.trans ((eq 1 (by decide)).trans iz'))
  have occurs : ∃ b, D b = m ∧ ∀ r, r ≤ 3 → D (b + 1 + r) = D (j + r) := by
    by_contra bad
    have right : Missing D m j 3 := by
      refine ⟨?_,jm,fun b bm text => bad ⟨b,bm,text⟩⟩
      intro r hr
      rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
      · rw [Nat.add_zero]; omega
      all_goals omega
    have := p.same i j left right
    omega
  obtain ⟨b,bm,eq⟩ := occurs
  have bk : D (b + 1) = k := (eq 0 (by decide)).trans jk
  have bz : D (b + 2) = z := (eq 1 (by decide)).trans jz
  have bk' : D (b + 3) = k := (eq 2 (by decide)).trans jk'
  have start := p.heads b bm
  refine ⟨by omega,?_⟩
  intro T
  obtain ⟨a,l,text⟩ := p.steady b T
  exact ⟨a,l,(text 0 (by decide)).trans bm,(text 1 (by decide)).trans bk,
    (text 2 (by decide)).trans bz,(text 3 (by decide)).trans bk'⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma nextLow (p : Pattern (weight e) c k z m) (v : LastRow w C e B z m N)
    (a : ℕ) (l : Low (weight e) z a) :
    ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
  obtain ⟨y,seen,key⟩ := h.regular v.pref l.2 (p.regular a l)
  refine ⟨y,⟨?_,?_⟩,key⟩
  · intro T
    obtain ⟨i,r,_,_,_,f⟩ := seen T
    exact ⟨i + 3,by omega,f⟩
  obtain ⟨n,u,rfl⟩ := key
  rcases lt_or_gt_of_ne u.high with yes|gt
  · exact yes
  obtain ⟨i,_,_,first,last,eq⟩ := seen 0
  have high := p.high
  have low := p.low
  rcases p.entry (i + 1) (eq.trans (p.above n gt)) with lt|⟨bad,_⟩
  · rw [show i+1+1 = i+2 by omega] at lt
    omega
  omega

theorem cyclicExit (p : Pattern (weight e) c k z m) (v : LastRow w C e B z m N) :
    Key w C e B z k c ∧ ∃ i, weight e i = z ∧ weight e (i + 1) = z ∧
      weight e (i + 2) = k ∧ weight e (i + 3) = m := by
  classical
  have next (a : ℕ) (l : Low (weight e) z a) :
      ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
    obtain ⟨y,ok⟩ := h.nextLow p v a l
    exact ⟨y,ok⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ l => l.2,fun a l => (hg a l).1,?_⟩
    intro a b l r eq
    have key := (hg a l).2
    rw [eq] at key
    exact h.keyLeft key (hg b r).2
  have hc : Low (weight e) z c := by
    refine ⟨?_,p.small⟩
    intro T
    obtain ⟨i,r,_,hit⟩ := p.mc T
    exact ⟨i + 1,by omega,hit⟩
  obtain ⟨t,o,ring⟩ := perm.lap hc
  have orbit : Orbit w C e B g o z c t := by
    refine ⟨ring,?_⟩
    intro i
    rw [ring.step]
    exact (hg _ (ring.stays i)).2
  obtain ⟨i,f,s,l,mx⟩ := orbit.exit h v p.above p.high p.mc
  have lt := (ring.stays (t - 1)).2
  have last := p.terminal (i + 2) (by omega) mx
  have key := (hg _ (ring.stays (t - 1))).2
  rw [ring.prev,← l,last] at key
  exact ⟨key,i,f,s,last,mx⟩

theorem noPure (p : Pattern (weight e) c k z m) (v : LastRow w C e B z m N) : False := by
  obtain ⟨key,exit⟩ := h.cyclicExit p v
  refine h.noClusters (c := c) (k := k) ?_ v
  refine ⟨p.toGeneral,p.low,p.above,p.terminal,p.entry,?_⟩
  intro bad
  obtain ⟨rfl,seen⟩ := p.retain exit bad
  exact h.noRetained v p.above key p.low p.high p.nodouble seen
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i k m n q r z N : ℕ}

structure Upper (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m N : ℕ) : Prop
    extends LastRow w C e B z m N where
  above : ∀ i, z < weight e i → weight e i = m
  high : z < m
  maxSeen : ∃ i, weight e i = m
  steady : Settled (weight e) ((cutoff B M).toNat + 4)
lemma LastRow.fullNe (v : LastRow w C e B z m N)
    (d : F3Trace.Window w C e n j p s f B q 0) : weight e n ≠ m := by
  intro eq
  have clip := ((v.cheaper _ _ _ d.fork).2 eq).2
  rw [← d.next,d.back] at clip
  rcases d.clip with ⟨_,le⟩|⟨bad,_⟩
  · omega
  omega
lemma LastRow.notKey (v : LastRow w C e B z m N) (d : Key w C e B z a m) : False := by
  obtain ⟨i,u,hit⟩ := d
  obtain ⟨b,t,fork⟩ := u.existsFork
  obtain ⟨p,s,f,q,r,pay⟩ := u.offer b t fork
  obtain ⟨rfl,_⟩ := u.only _ _ _ _ _ _ pay
  exact v.fullNe pay hit
namespace Upper
variable (v : Upper w C e B M z m N)
include v
lemma top (i : ℕ) : weight e i ≤ m := by
  have := v.high
  exact le_of_not_gt fun gt => gt.ne (v.above i (by omega)).symm
lemma full (late : N ≤ n) (d : F3Trace.Window w C e n j p s f B q 0) :
    weight e n < z ∧ weight e (n - q) ≤ z := by
  rcases lt_or_gt_of_ne (v.cheaper _ _ _ d.fork).1 with lt|gt
  · exact ⟨lt,(v.low _ _ _ _ _ _ _ late lt d).2⟩
  exact False.elim (v.toLastRow.fullNe d (v.above n gt))
lemma part (late : N ≤ n) (d : F3Trace.Window w C e n j p s f B q 1) :
    weight e n = m ∧ weight e (n - q) = z := by
  rcases lt_or_gt_of_ne (v.cheaper _ _ _ d.fork).1 with lt|gt
  · have := (v.low _ _ _ _ _ _ _ late lt d).1
    omega
  have eq := v.above n gt
  exact ⟨eq,((v.cheaper _ _ _ d.fork).2 eq).1⟩
lemma smallSeen (i : ℕ) (l : n ≤ 4) : Seen (weight e) i n :=
  v.steady.short i (by omega)
lemma present (i : ℕ) : Present (weight e) (weight e i) :=
  Often.present (v.smallSeen i (by decide : 1 ≤ 4)) (i := 0) (by decide)
lemma pair (i : ℕ) : CurlingWords.Pair (weight e) (weight e i) (weight e (i + 1)) :=
  Often.pair (v.smallSeen i (by decide : 2 ≤ 4)) (i := 0) (by decide)
end Upper

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma allRegular (v : Upper w C e B M z m N) (l : Low (weight e) z b) :
    CurlingWords.Pair (weight e) b z := by
  have seen : Often (weight e) (fun _ => b) 1 := by
    intro T
    obtain ⟨i,lo,hit⟩ := l.1 T
    refine ⟨i,lo,?_⟩
    intro r lt
    rw [show r = 0 by omega]
    exact hit
  obtain ⟨y,word,fst,least⟩ := seen.extend h.finite (price w C e B)
  have yb : y 0 = b := fst 0 (by decide)
  have yz : y 1 = z := by
    by_contra ne
    obtain ⟨a,late,g⟩ := h.chooseWord word least N
    obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v.toLastRow.pref g ne
    have fit := g.fit _ _ _ _ _ _ d
    have := d.pos
    have := d.small
    obtain ⟨rfl,rfl⟩ : q = 1 ∧ r = 1 := by omega
    have cmp := (v.part (by omega) d).2
    rw [Nat.add_sub_cancel] at cmp
    exact l.2.ne (yb.symm.trans ((g.text 0 (by decide)).symm.trans cmp))
  rw [← yz,← yb]
  exact word.pair (i := 0) (by decide)

theorem lowOrbit (v : Upper w C e B M z m N) (l : Low (weight e) z b) :
    ∃ g o k, Orbit w C e B g o z b k := by
  classical
  have next (a : ℕ) (ha : Low (weight e) z a) :
      ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
    obtain ⟨y,_,key⟩ := h.regular v.toLastRow.pref ha.2 (h.allRegular v ha)
    refine ⟨y,⟨?_,key⟩⟩
    obtain ⟨i,d,rfl⟩ := key
    refine ⟨v.present i,?_⟩
    rcases lt_or_gt_of_ne d.high with lt|gt
    · exact lt
    exact False.elim (v.toLastRow.notKey ⟨i,d,v.above i gt⟩)
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ x => x.2,fun a x => (hg a x).1,?_⟩
    intro i j li lj eq
    have key := (hg i li).2
    rw [eq] at key
    exact h.keyLeft key (hg j lj).2
  obtain ⟨k,o,ring⟩ := perm.lap l
  refine ⟨g,o,k,ring,?_⟩
  intro i
  rw [ring.step]
  exact (hg _ (ring.stays i)).2
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {g o : ℕ → ℕ} {b i k m n q r z N : ℕ}
lemma shiftLow (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (low : n % 3 = 2) :
    CurlingLaps.spelling o z m n = o (n / 3) := by
  rw [spelling_pos _ _ _ pos,ite_eq_left low]
lemma shiftBase (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (base : n % 3 ≠ 2) :
    CurlingLaps.spelling o z m n = z := by
  rw [spelling_pos _ _ _ pos,ite_eq_right base]
namespace Orbit
variable {e : ℕ → ℤ}
variable (v : Orbit w C e B g o z b k)
include v
lemma shifted (high : z < m) (fit : n ≤ 9 * k) :
    CurlingCycle.Shifted (CurlingLaps.spelling o z m) z n (3 * k) := by
  have size := v.pos
  have small (j : ℕ) := (v.stays j).2
  refine ⟨by omega,by omega,high.ne',rfl,small 0,rfl,?_,?_,?_,?_,?_⟩
  · rw [shiftBase o z m (n := 3 * k) (by omega) (by omega)]
    exact high.ne'
  · intro i p lo _ ne eq
    have fi : i % 3 = 2 := by
      by_contra bad
      exact ne (shiftBase _ _ _ lo bad)
    have fj : (i + p) % 3 = 2 := by
      by_contra bad
      exact ne (eq.trans (shiftBase _ _ _ (by omega) bad))
    rw [shiftLow _ _ _ lo fi,shiftLow _ _ _ (by omega) fj,
      show (i + p) / 3 = i / 3 + p / 3 by omega] at eq
    obtain ⟨d,hit⟩ := v.unique _ _ eq
    refine ⟨d,?_⟩
    rw [Nat.mul_assoc,← hit]
    omega
  · intro i lo _ first next
    have no (j : ℕ) (l : 0 < j) (eq : CurlingLaps.spelling o z m j = z) : j % 3 ≠ 2 := by
      intro yes
      rw [shiftLow _ _ _ l yes] at eq
      exact (small _).ne eq
    have := no _ lo first
    have := no _ (by omega) next
    rw [shiftLow _ _ _ (by omega) (by omega)]
    exact (small _).ne
  · exact fun _ => shiftBase _ _ _ (by omega) (by omega)
  exact fun _ => shiftBase _ _ _ (by omega) (by omega)
lemma shiftedStep (m : ℕ) (fit : 3 ≤ n) :
    Ordinary w C e B z (CurlingLaps.spelling o z m) n := by
  have small (j : ℕ) := (v.stays j).2
  by_cases low : n % 3 = 2
  · have last := shiftBase o z m (n := n - 1) (by omega) (by omega)
    have prev := shiftBase o z m (n := n - 2) (by omega) (by omega)
    refine ⟨by omega,fun _ => prev.le,Or.inr ⟨fit,prev,last,?_⟩⟩
    rw [shiftLow o z m (n := n - 3) (by omega) (by omega),shiftLow _ _ _ (by omega) low,
      show n / 3 = (n - 3) / 3 + 1 by omega]
    exact v.keys _
  refine ⟨by omega,?_,Or.inl ⟨?_,shiftBase _ _ _ (by omega) low⟩⟩
  · intro _
    by_cases vert : (n - 2) % 3 = 2
    · rw [shiftLow _ _ _ (by omega) vert]
      exact (small _).le
    rw [shiftBase _ _ _ (by omega) vert]
  by_cases vert : (n - 2) % 3 = 2
  · rw [shiftLow _ _ _ (by omega) vert,shiftBase _ _ _ (by omega) (by omega)]
    exact (small _).ne
  rw [shiftBase _ _ _ (by omega) vert,shiftLow _ _ _ (by omega) (by omega)]
  exact (small _).ne'
lemma shiftedBan (h : Stream w A C R S B M L e) (high : z < m) :
    ¬ Often (weight e) (CurlingLaps.spelling o z m) (9 * k) := by
  intro word
  obtain ⟨a,_,text⟩ := word 0
  have := v.pos
  have rise := h.ordered a (3 * k) (by omega) (by
    intro r p u
    rw [show a + 3 * k + r = a + (r + 3 * k) by omega,
      text _ (by omega),text _ (by omega),spelling_pos _ _ _ p,spelling_pos _ _ _ (by omega),
      show (r + 3 * k) % 3 = r % 3 by omega,
      show (r + 3 * k) / 3 = r / 3 + k by omega,v.turn])
  have zero : weight e a = m := text 0 (by omega)
  rw [zero,text _ (by omega),shiftBase _ _ _ (by omega) (by omega)] at rise
  omega
lemma noShift (h : Stream w A C R S B M L e) (row : Upper w C e B M z m N)
    (seen : Triple (weight e) m z b) : False := by
  have start : Often (weight e) (CurlingLaps.spelling o z m) 3 := by
    intro T
    obtain ⟨a,l,first,mid,last⟩ := seen T
    refine ⟨a,l,?_⟩
    intro j lt
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact first
    · exact mid
    exact last.trans v.start.symm
  have := v.pos
  obtain ⟨_,n,_,_,hi,d⟩ := h.depart row.toLastRow row.above start
    (by omega : 3 ≤ 9 * k) (v.shiftedBan h row.high) (fun _ l _ => v.shiftedStep m l)
  obtain ⟨q,r,test,_⟩ := h.nonlocalChange d
  obtain ⟨period,last,clip,_⟩ := test.toPaid.fromHigh (v.shifted row.high hi.le) row.high
  have eq := test.against clip
  rw [shiftLow _ _ _ (by omega) (by omega)] at eq
  exact (v.stays _).2.ne eq
end Orbit
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem forcedM (v : Upper w C e B M z m N)
    (first : weight e i = m) (mid : weight e (i + 1) = z) :
    weight e (i + 2) = m := by
  rcases lt_trichotomy (weight e (i + 2)) z with lt|eq|gt
  · obtain ⟨_,_,_,ring⟩ := h.lowOrbit v ⟨v.present _,lt⟩
    exfalso
    apply ring.noShift h v
    intro T
    obtain ⟨a,l,cp⟩ := v.smallSeen i (by decide : 3 ≤ 4) T
    exact ⟨a,l,(cp 0 (by decide)).trans first,(cp 1 (by decide)).trans mid,cp 2 (by decide)⟩
  · have rise := h.ordered i 1 (by decide) (by
      intro r l u
      rw [show r = 1 by omega]
      exact mid.trans eq.symm)
    have := v.high
    omega
  exact v.above _ gt
lemma forceWord (v : Upper w C e B M z m N)
    (word : Often (weight e) x 7) (fit : i + 2 < 7)
    (first : x i = m) (next : x (i + 1) = z) : x (i + 2) = m := by
  obtain ⟨a,_,cp⟩ := word 0
  rw [← cp _ fit,← Nat.add_assoc]
  exact h.forcedM v ((cp i (by omega)).trans first)
    (by rw [Nat.add_assoc,cp _ (by omega),next])

theorem afterM (v : Upper w C e B M z m N) (late : N ≤ a)
    (g : Chosen w C e B x a n) (lo : 2 ≤ n) (hi : n ≤ 6)
    (last : x (n - 1) = m) (back : 5 ≤ n → x (n - 3) = m)
    (start : 4 ≤ n → n ≤ 5 → x 0 ≠ x 2)
    (d : F3Trace.Window w C e (a + n) j p s f B q r) :
    n = 6 ∧ q = 2 ∧ r = 0 := by
  have fit := g.fit _ _ _ _ _ _ d
  have pos := d.pos
  have bit := d.small
  have high := v.high
  have cmp : weight e (a + n - q) ≤ z := by
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (v.full (by omega) d).2
    exact (v.part (by omega) d).2.le
  rw [show a + n - q = a + (n - q) by omega,g.text _ (by omega)] at cmp
  have two : q = 2 := by
    rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl|yes|rfl
    · omega
    · exact yes
    have := back (by omega)
    omega
  subst q
  have zero : r = 0 := by
    by_contra bad
    have eq : r = 1 := by omega
    subst r
    have lt := h.after d (by decide)
    rw [show a + n - 2 + 1 = a + (n - 1) by omega,g.text _ (by omega),last] at lt
    exact lt.not_ge (v.top _)
  refine ⟨?_,rfl,zero⟩
  by_contra bad
  have test := h.chosenTest g d (by decide)
  exact start (by omega) (by omega) (test.copies 0 (by omega) (by omega))
lemma shortM (v : Upper w C e B M z m N)
    (word : Often (weight e) x 7)
    (least : Cheapest (weight e) (price w C e B) x n) (lo : 2 ≤ n) (hi : n ≤ 5)
    (last : x (n - 1) = m) (back : 5 ≤ n → x (n - 3) = m)
    (start : 4 ≤ n → x 0 ≠ x 2) : x n = z := by
  by_contra ne
  obtain ⟨a,l,g⟩ := h.chooseWord (word.shortenWord (by omega : n + 1 ≤ 7)) least N
  obtain ⟨_,_,_,_,_,_,d⟩ := h.windowAt v.toLastRow.pref g ne
  have := (h.afterM v l g lo (by omega) last back (fun x _ => start x) d).1
  omega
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

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem beforeZM (v : Upper w C e B M z m N)
    (mid : weight e (i + 1) = z) (last : weight e (i + 2) = m) : weight e i = m := by
  by_contra bad
  obtain ⟨x,word,old,walk⟩ := Often.walk (v.smallSeen i (by decide : 3 ≤ 4))
    h.finite (price w C e B) (by decide : 3 ≤ 7)
  have zero : x 0 = weight e i := old 0 (by decide)
  have one : x 1 = z := (old 1 (by decide)).trans mid
  have two : x 2 = m := (old 2 (by decide)).trans last
  have ne : x 0 ≠ x 2 := by rw [zero,two]; exact bad
  have three := h.shortM v word (walk 3 le_rfl (by decide)) (by decide) (by decide)
    two (by omega) (fun _ => ne)
  have four : x 4 = m := h.forceWord v word (i := 2) (by decide) two three
  have five := h.shortM v word (walk 5 (by decide) (by decide)) (by decide) le_rfl
    four (fun _ => two) (fun _ => ne)
  have six : x 6 = m := h.forceWord v word (i := 4) (by decide) four five
  exact h.stopSix word (one.trans three.symm) (two.trans four.symm)
    (three.trans five.symm) (four.trans six.symm)
lemma sixthKey (v : Upper w C e B M z m N) (word : Often (weight e) x 7)
    (least : Cheapest (weight e) (price w C e B) x 6)
    (one : x 1 = m) (two : x 2 = z) (three : x 3 = m) (four : x 4 = z)
    (five : x 5 = m) : x 0 < z ∧ x 6 < z ∧ Key w C e B z (x 0) (x 6) := by
  have ne : x 6 ≠ z := by
    intro six
    exact h.stopSix word (one.trans three.symm) (two.trans four.symm)
      (three.trans five.symm) (four.trans six.symm)
  obtain ⟨a,l,g⟩ := h.chooseWord word least N
  have high : weight e (a + 6) ≠ z := by rwa [g.text _ le_rfl]
  obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v.toLastRow.pref g ne
  obtain ⟨_,rfl,rfl⟩ := h.afterM v l g (by decide) le_rfl five (fun _ => three) (by omega) d
  have src := h.completeLess d
  have low := (v.full (by omega) d).1
  rw [show a + 6 - 3 * 2 = a + 0 by omega,show a + 6 - 2 = a + 4 by omega,
    g.text 0 (by decide),g.text 4 (by decide),four] at src
  rw [g.text _ le_rfl] at low
  refine ⟨src,low,a + 6,⟨high,v.sample,g.offers,?_,h.preferredFork v.toLastRow.pref high⟩,
    g.text _ le_rfl⟩
  intro j p s f q r u
  obtain ⟨_,rfl,rfl⟩ := h.afterM v l g (by decide) le_rfl five (fun _ => three) (by omega) u
  rw [show a + 6 - 3 * 2 = a + 0 by omega,show a + 6 - 2 = a + 4 by omega]
  exact ⟨rfl,(g.text 4 (by decide)).trans four,g.text 0 (by decide)⟩

theorem turnM (v : Upper w C e B M z m N)
    (ne : weight e i ≠ z) (last : weight e (i + 1) = m) :
    weight e i < z ∧ ∃ c, c < z ∧ CurlingWords.Pair (weight e) m c ∧
      Key w C e B z (weight e i) c := by
  obtain ⟨x,word,old,walk⟩ := Often.walk (v.smallSeen i (by decide : 2 ≤ 4))
    h.finite (price w C e B) (by decide : 2 ≤ 7)
  have zero : x 0 = weight e i := old 0 (by decide)
  have one : x 1 = m := (old 1 (by decide)).trans last
  have two := h.shortM v word (walk 2 le_rfl (by decide)) le_rfl (by decide) one
    (by omega) (by omega)
  have three : x 3 = m := h.forceWord v word (i := 1) (by decide) one two
  have diff : x 0 ≠ x 2 := by rw [zero,two]; exact ne
  have four := h.shortM v word (walk 4 (by decide) (by decide)) (by decide) (by decide)
    three (by omega) (fun _ => diff)
  have five : x 5 = m := h.forceWord v word (i := 3) (by decide) three four
  obtain ⟨src,low,key⟩ := h.sixthKey v word (walk 6 (by decide) (by decide))
    one two three four five
  rw [zero] at src key
  refine ⟨src,x 6,low,?_,key⟩
  rw [← five]
  exact word.pair (i := 5) (by decide)
end Stream
end Isolated


end OMA.CurlingR3H1R1H2R1H1
