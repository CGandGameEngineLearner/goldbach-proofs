import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540841
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354084, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H2
namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u : ℤ} {i j k m n : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma return_mark (hit : E.ends w (e i)) (clean : Clean w A E)
    (v : HighMark w A C D e k) (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (pos : e i-E.len < t) (stop : t < e (i+n)) (atT : D.ends w t) : t = e i := by
  rcases lt_trichotomy t (e i) with lt|eq|gt
  · exact False.elim <| (not_le_of_gt pos) (clean.2.2 _ _ hit (v.atA atT) lt)
  · exact eq
  obtain ⟨j,lo,atJ⟩ := h.index (v.atA atT) gt
  have short := h.strict.lt_iff_lt.mp (atJ.trans_lt stop)
  have high := (v.level j).mp (by rwa [atJ])
  have := low (j-i) (by omega)
  rw [show i+(j-i) = j by omega] at this
  omega
lemma return_hard (v : HighMark w A C D e k) (pos : 0 < n)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      ¬ D.ends w (e j)) : LateWord w (segment A e i n) := by
  have end_ : i+(n-1)+1 = i+n := by omega
  have len := v.room h.toTrace term.ge
  rw [end_] at len
  have le := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have pa := h.best.left.pos
  refine late_clean v.hard live (by change D.len ≤ e (i+n)-e i+A.len; omega)
    (by change D.ends w (e (i+n)); rw [← end_]; exact (v.level _).mpr term.ge)
    (e 1+(segment A e i n).len) ?_
  intro t u late cp hit lt
  by_contra! bad
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start cp late
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab r (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at bad
  have atU := h.return_mark first_ h.best.left.clean v lo (by omega) (by omega) hit
  exact ban j l lab (by rwa [← atU])

theorem return_crest (pos : 0 < n) (kp : 0 < k)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      counts w C e (j-1) < k) : k = cap w C S := by
  have bound : k ≤ cap w C S := term ▸ h.count_bound (i+(n-1))
  obtain ⟨D,v⟩ := h.high_mark kp bound
  have base (j : ℕ) (jp : 0 < j)
      (lab : ∀ r < n, counts w C e (j+r) = counts w C e (i+r)) : ¬ D.ends w (e j) := by
    intro hit
    have low' := ban j jp lab
    exact (not_le_of_gt low') ((v.level _).mp (by rwa [Nat.sub_add_cancel jp]))
  have hard := h.return_hard v pos term live low base
  obtain ⟨E,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  have span := p.span
  have ppos := hard.pos
  obtain ⟨t,u,lt,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e 1+(segment A e i n).len)
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start raw lt
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have end_ : j+(n-1)+1 = j+n := by omega
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by rwa [end_,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < cap w C S := by
    intro r small
    rw [lab _ (by omega)]
    exact (low _ small).trans_le bound
  change t-(e (i+n)-e i+A.len) < u at ut
  have atJ := h.return_mark first_ h.best.left.clean p lo (by omega) (by omega) atU
  have high := (p.level (j-1)).mp (by rwa [Nat.sub_add_cancel l,← atJ])
  have := ban j l lab
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

structure Valley (w : Line) (C D : Marker) (e : ℕ → ℤ) (i n k : ℕ) : Prop where
  length : 2 ≤ n
  live : (segment D e i n).recurs w
  head : D.ends w (e i)
  peak : counts w C e (i+(n-1)) = k
  dip : ∀ r, r+1 < n → counts w C e (i+r) < k
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u p : ℤ} {i j k m n d a b r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma valley_read (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ t-(segment D e i n).len = e j-D.len ∧
      D.ends w (e j) ∧ counts w C e (j-1) = cap w C S ∧
      counts w C e (j+(n-1)) = k ∧
      (∀ r, r+1 < n → counts w C e (j+r) < k) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  obtain ⟨j,pos,eq,start,hit,lab⟩ := h.read_segment v.clean.1 q.head cp late
  have := q.length
  have top := (v.level (j-1)).mp (by rwa [Nat.sub_add_cancel pos])
  refine ⟨j,pos,eq,?_,hit,le_antisymm (h.count_bound _) top,
    (lab _ (by omega)).trans q.peak,?_,lab⟩
  · change t-(e (i+n)-e i+D.len) = e j-D.len
    omega
  intro r l
  rw [lab r (by omega)]
  exact q.dip _ l
lemma valley_mid (jp : 0 < j) (pn : 2 ≤ n)
    (high : counts w C e (j+(n-1)) < counts w C e (j-1))
    (sq : SqAt w (e (j+n)) p) (eq : e (j+n)-p = e j) : False := by
  have short := h.short_return high
  rw [Nat.sub_add_cancel jp,show j+(n-1)+1 = j+n by omega] at short
  have lt := h.strict (show j < j+(n-1) by omega)
  have room := h.best.left.distance (h.step j).start (h.step (j+(n-1))).start lt
  have cp := sq.tail.flip
  rw [eq] at cp
  have hit := (h.step (j+(n-1))).start.copy cp (by omega) (h.strict.monotone (by omega))
  have order := h.strict (show j+(n-1) < j+n by omega)
  have bad := (h.step (j-1)).first _ (by omega) hit
  rw [Nat.sub_add_cancel jp] at bad
  omega

theorem valley_hard (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kp : 0 < k) (kl : k < cap w C S) : LateWord w (segment D e i n) := by
  obtain ⟨E,r⟩ := h.high_mark kp kl.le
  have pn := q.length
  have last := q.peak
  have suffix_ := r.room h.toTrace last.ge
  rw [show i+(n-1)+1 = i+n by omega] at suffix_
  have := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have := v.hard.pos
  have size : E.len ≤ (segment D e i n).len := by
    change E.len ≤ e (i+n)-e i+D.len
    omega
  have final_ : E.ends w (segment D e i n).stop := by
    change E.ends w (e (i+n))
    rw [show i+n = i+(n-1)+1 by omega]
    exact (r.level _).mpr last.ge
  refine ⟨q.live,r.hard.pos.trans_le size,final_.low r.hard,e 1+(segment D e i n).len,?_⟩
  intro t hi cp p sq
  by_contra! bad
  obtain ⟨j,jp,eq,origin,atJ,top,term,low,_⟩ := h.valley_read v q cp hi
  obtain ⟨_,prior⟩ := (final_.transfer cp size).square r.hard sq
  have := sq.1
  have middle := h.return_mark atJ v.clean r low (by omega) (by omega) prior
  subst t
  exact h.valley_mid jp pn (by rwa [term,top]) sq middle
lemma valley_front (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kl : k < cap w C S) (cp : (segment D e i n).ends w t)
    (late : e 1+(segment D e i n).len ≤ t) (atU : D.ends w u)
    (l : t-(segment D e i n).len < u) (s : u-D.len < t) :
    ∃ j, e j = u ∧ counts w C e j = counts w C e i := by
  obtain ⟨j,_,eq,origin,atJ,_,term,low,lab⟩ := h.valley_read v q cp late
  have pn := q.length
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have lt : u < t := by
    rcases lt_trichotomy u t with lt|same|gt
    · exact lt
    · have high := (v.level (j+(n-1))).mp (by
        rw [show j+(n-1)+1 = j+n by omega,eq,← same]
        exact atU)
      omega
    exact ((not_le_of_gt s) (v.clean.2.2 _ _ atU atT gt)).elim
  have at_ := h.return_mark atJ v.clean v (n := n)
    (fun r hr => (low r hr).trans kl) (by omega) (by omega) atU
  exact ⟨j,at_.symm,lab 0 (by omega)⟩

theorem valley_agree (v : HighMark w A C D e (cap w C S))
    (q : Valley w C D e i n k) (r : Valley w C D e j d m)
    (kp : 0 < k) (kl : k < cap w C S) (mp : 0 < m) (ml : m < cap w C S) :
    counts w C e i = counts w C e j := by
  have qh := h.valley_hard v q kp kl
  have rh := h.valley_hard v r mp ml
  have long : A.len+C.len < (segment D e i n).len+(segment D e j d).len := by
    have := v.span
    have := h.strict.monotone (show i ≤ i+n by omega)
    have := rh.pos
    change A.len+C.len < e (i+n)-e i+D.len+(segment D e j d).len
    omega
  obtain ⟨t,u,lt,lu,p,s,tu,ut⟩ := F1Rows.meet h.best qh rh long
    (e 1+max (segment D e i n).len (segment D e j d).len)
  obtain ⟨a,_,_,lo,atA,_,_,_,left⟩ := h.valley_read v q p (by omega)
  obtain ⟨b,_,_,hi,atB,_,_,_,right⟩ := h.valley_read v r s (by omega)
  have := q.length
  have := r.length
  have := v.hard.pos
  rcases le_total (e a) (e b) with le|le
  · obtain ⟨c,eq,lab⟩ := h.valley_front v q kl p (by omega) atB (by omega) (by omega)
    have := h.strict.injective eq
    subst c
    exact lab.symm.trans (right 0 (by omega))
  obtain ⟨c,eq,lab⟩ := h.valley_front v r ml s (by omega) atA (by omega) (by omega)
  have := h.strict.injective eq
  subst c
  exact (left 0 (by omega)).symm.trans lab
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {H i k d : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma reference_valley (v : HighMark w A C D e (cap w C S))
    (abc : Three w C A (cap w C S) (cap w A R) H) (hp : 0 < H) :
    ∃ i, Valley w C D e i (cap w A R) H ∧ counts w C e i = 0 := by
  obtain ⟨N,stable⟩ := h.live_segment D (cap w A R)
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three abc N
  have size := h.toBoth.flip.cap_two
  refine ⟨j+1,⟨size,stable _ (by omega),(v.level j).mpr head.ge,?_,?_⟩,
    zero 1 (by omega) (by omega)⟩
  · rwa [show j+1+(cap w A R-1) = j+cap w A R by omega]
  intro r le
  rw [Nat.add_assoc,zero _ (by omega) (by omega)]
  exact hp

theorem extended (abc : Three w C A (cap w C S) (cap w A R) H)
    (hp : 0 < H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,v⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,p,zero⟩ := h.reference_valley v abc hp
  obtain ⟨N,stable⟩ := h.live_segment D d
  obtain ⟨i,late,head,next,stop,low⟩ := live N
  have le := h.count_bound (i+d)
  by_contra ne
  have q : Valley w C D e (i+1) d k := by
    refine ⟨size,stable _ (by omega),(v.level i).mpr head.ge,?_,?_⟩
    · rwa [show i+1+(d-1) = i+d by omega]
    intro r small
    rw [Nat.add_assoc]
    exact (low _ (by omega) (by omega)).trans_lt high
  have := h.valley_agree v q p (by omega) (by omega) hp (by omega)
  omega

theorem valley (best : Preferred w C A (cap w C S) H) (sw : Switches w A C)
    (two : 2 ≤ H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  obtain ⟨i,_,_,_,stop,_⟩ := live 0
  have := h.count_bound (i+d)
  exact h.extended (three_top h.toBoth sw best two (by omega)) (by omega) high size live
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}

/- At least one direction must prefer a switch -/

lemma direct_copy (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C x z) :
    Block w w a x (c-a) := by
  have eq := u.unique g v
  have cp := (g.chain u.span v.span eq.le).sub
    (show c-a ≤ c-a+A.len by have := g.left.pos; omega)
  apply Tail.block
  rwa [show a+(c-a) = c by omega,show x+(c-a) = z by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma first_after : ∃ i c, Tour w A C (e i) (e (i+1)) c ∧ w c = 2 := by
  obtain ⟨t,late,atT,low,_⟩ := h.actual.double_follower h.best.right h.best.oftenC L
  obtain ⟨a,next⟩ := h.best.oftenA.next t
  have u := h.ready.ca (late.trans next.later.le)
    (show UntilEnd w C A t a from ⟨next,atT⟩)
  obtain ⟨i,_,eq⟩ := h.realize (depth_pos u) (h.upper u) 0
  have pos := depth_pos u
  obtain ⟨c,v⟩ := h.positive (i := i) (by omega)
  have len := (depth_eq h.best.toBestPair v.back u).mp ((tour_tally v).symm.trans eq)
  have cp := h.best.toBestPair.flip.chain v.back u len.le
  have := v.back.1.later
  have := h.best.right.pos
  have same := cp (c-e (i+1)) (by omega) (by omega)
  rw [show e (i+1)+(c-e (i+1)) = c by omega,
    show a+(c-e (i+1)) = t by omega] at same
  exact ⟨i,c,v,same.trans low⟩
lemma same_first (u : Tour w A C (e i) (e (i+1)) c)
    (v : Tour w A C (e j) (e (j+1)) d) : w (e i) = w (e j) := by
  have := u.out.later
  simpa only [add_zero] using
    (direct_copy h.best.toBestPair u.out v.out) 0 le_rfl (by omega)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma lowTour (pos : 0 < counts w C e i) : w (e i) = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have high := h.winner eq
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨d,v⟩ := h.positive (i := j) (by rw [high]; exact h.pos)
  exact (h.same_first u v).trans (h.first22 eq).1
lemma lowFirst (eq : spanLabel e i = Q H)
    (u : Tour w A C (e i) (e (i+1)) c) : w c = 2 := by
  obtain ⟨j,d,v,low⟩ := h.first_after
  have := h.base
  have := h.late i
  have := h.actual.bp
  have := u.out.later
  rcases h.actual.after_two (i := c) (by omega) (u.out.hit.low h.best.right) with ok|hi
  · exact ok
  have len := u.out.unique h.best.toBestPair v.out
  have := u.back.1.later
  have := v.back.1.later
  have fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (c-e i) :=
    ⟨h.step i,h.step j,by omega,by omega,by omega,
      direct_copy h.best.toBestPair u.out v.out,
      by rwa [show e i+(c-e i) = c by omega],by rwa [show e j+(c-e i) = d by omega]⟩
  have lt := (h.rank.lower j i).mpr ⟨_,fork⟩
  rw [eq] at lt
  exact (lt.not_ge (h.minimum j)).elim
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n m H J t : ℕ}

structure FinalCopy (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n a : ℕ) : Prop where
  run : RunAt w A C e a (n+1)
  copy : ∀ r, r ≤ n → spanLabel e (a+r) = spanLabel e (i+r)

structure Rise (w : Line) (A C : Marker) (e : ℕ → ℤ) (price : Seq) (J i n : ℕ) : Prop where
  self : ∀ k, k ≤ n → counts w C e (i+k) = 0
  last : spanLabel e (i+n) = J
  inc : ∀ k, k < n → price (spanLabel e (i+k)) < price (spanLabel e (i+k+1))
  suffix : ∃ a, FinalCopy w A C e i n a
lemma Rise.lt (v : Rise w A C e price J i n) (pos : 0 < k) (le : k ≤ n) :
    price (spanLabel e i) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have next := v.inc k (by omega)
    rcases Nat.eq_zero_or_pos k with eq|gt
    · subst k
      exact next
    exact (ih gt (by omega)).trans next
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfRise (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    counts w C e (i+1) = 0 ∧ price (spanLabel e i) < price (spanLabel e (i+1)) := by
  have next : counts w C e (i+1) = 0 := by
    by_contra! pos
    exact ne (h.lastSelf g self (by omega))
  refine ⟨next,?_⟩
  have freq := h.repeat_self (i := i) (n := 2) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with eq|gt
    · subst j
      exact self
    rw [show j = 1 by omega]
    exact next)
  obtain ⟨y,live,agree,least⟩ := (singleton (h.present i)).extend h.finite price
  have x : y 0 = spanLabel e i := agree 0 (by omega)
  have diff : y 1 ≠ Q H := by
    intro same
    obtain ⟨a,_,left,right⟩ := live.pair (i := 0) (by omega) 0
    rw [x] at left
    have step := h.winner (i := a+1) (right.trans same)
    have a0 := (h.count_unique left).trans self
    exact ne (left.symm.trans (h.lastSelf g a0 (by rw [step]; exact h.pos)))
  have lt := h.rise live least diff
  rw [x] at lt
  refine lt.trans_le (least _ ?_)
  apply (freq.next (i := 1) (by omega)).change
  intro j hj
  rw [show j = 0 by omega,Nat.add_zero,x]
lemma afterJ (g : Greatest (spanLabel e) price J)
    (freq : Often (spanLabel e) y (n+1)) (last : y n = J)
    (prior : ∀ j, j+2 ≤ n → y j ≠ J) :
    Next (spanLabel e) y (n+1) (Q H) := by
  obtain ⟨x,live,eq,least⟩ := freq.extend h.finite price
  have same : x n = J := (eq n (by omega)).trans last
  have win : x (n+1) = Q H := by
    by_contra ne
    obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live least ne 0
    have tag := v.tag
    have pos := v.positive
    have room := v.width
    by_cases one : q = 1
    · have lt := v.comparator h.rank
      rw [one,show n+1-1 = n by omega,same] at lt
      obtain ⟨b,_,hp⟩ := live.present (i := n+1) (by omega) 0
      rw [← hp] at lt
      exact lt.not_ge (g.peak b)
    have match_ := v.copies h.literal (k := n-q) (by omega) (by omega)
    rw [show n-q+q = n by omega,same,eq _ (by omega)] at match_
    exact prior _ (by omega) match_
  rw [← win]
  exact (live.next (i := n+1) (by omega)).change eq
lemma finish (g : Greatest (spanLabel e) price J)
    (z : ∀ k, k ≤ n → counts w C e (i+k) = 0) (last : spanLabel e (i+n) = J)
    (prior : ∀ j, j+2 ≤ n → spanLabel e (i+j) ≠ J) (N : ℕ) :
    ∃ a, N ≤ a ∧ FinalCopy w A C e i n a ∧ spanLabel e (a+(n+1)) = Q H := by
  have freq := h.repeat_self (i := i) (n := n+1) (fun k lt => z k (by omega))
  obtain ⟨a,le,copy,win⟩ := h.afterJ g freq last prior N
  refine ⟨a,le,⟨?_,fun j l => copy _ (by omega)⟩,win⟩
  have tr := h.winner win
  have end_ := (h.run_zero (i := a+(n+1))).mpr (by rw [tr]; exact h.pos)
  have self (j : ℕ) (lt : j < n+1) : counts w C e (a+j) = 0 :=
    (h.count_unique (copy _ lt)).trans (z j (by omega))
  simpa only [Nat.zero_add] using h.run_full self end_
lemma block (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0) :
    ∃ n, Rise w A C e price J i n := by
  classical
  have ex : ∃ n, spanLabel e (i+n) = J := by
    obtain ⟨j,le,eq⟩ := g.live i
    exact ⟨j-i,by rwa [show i+(j-i) = j by omega]⟩
  let n := Nat.find ex
  have last : spanLabel e (i+n) = J := Nat.find_spec ex
  have earlier (j : ℕ) (lt : j < n) : spanLabel e (i+j) ≠ J :=
    Nat.find_min ex lt
  have zeros (j : ℕ) (le : j ≤ n) : counts w C e (i+j) = 0 := by
    induction j with
    | zero => exact self
    | succ j ih => exact (h.selfRise g (ih (by omega)) (earlier j (by omega))).1
  obtain ⟨a,_,v,_⟩ := h.finish g zeros last (fun j l => earlier j (by omega)) 0
  exact ⟨n,zeros,last,fun j l => (h.selfRise g (zeros j l.le) (earlier j l)).2,a,v⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j a b k n m H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copy_suffix (x : FinalCopy w A C e i n a) (y : FinalCopy w A C e j m b)
    (ik : k ≤ n) (jm : k ≤ m) :
    spanLabel e (i+(n-k)) = spanLabel e (j+(m-k)) := by
  rw [← x.copy (n-k) (by omega), ← y.copy (m-k) (by omega)]
  have first := h.run_tail x.run (k := n-k) (by omega)
  have second := h.run_tail y.run (k := m-k) (by omega)
  rw [show n+1-(n-k) = k+1 by omega] at first
  rw [show m+1-(m-k) = k+1 by omega] at second
  exact h.run_label first second
lemma rise_le (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n ≤ m := by
  by_contra! lt
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := m) lt.le le_rfl
  rw [Nat.sub_self,Nat.add_zero,← eq] at tie
  have := x.lt (k := n-m) (by omega) (by omega)
  rw [tie] at this
  exact lt_irrefl _ this
lemma rise_eq (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n = m :=
  le_antisymm (h.rise_le x y eq) (h.rise_le y x eq.symm)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma unique_next (g : Greatest (spanLabel e) price J) (z : counts w C e i = 0)
    (ne : spanLabel e i ≠ J) (eq : spanLabel e i = spanLabel e j) :
    spanLabel e (i+1) = spanLabel e (j+1) := by
  obtain ⟨n,x⟩ := h.block g z
  obtain ⟨m,y⟩ := h.block g ((h.count_unique eq).symm.trans z)
  have same := h.rise_eq x y eq
  subst m
  have pos : 0 < n := by
    by_contra! bad
    have := x.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := n-1) (by omega) (by omega)
  rwa [show n-(n-1) = 1 by omega] at tie
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j k q r H J : ℕ}
lemma sameEnd (v : ReturnTo w A a c) (u : ReturnTo w A b c) : a = b := by
  rcases lt_trichotomy a b with lt|eq|lt
  · exact (u.later.not_ge (v.first b lt u.start)).elim
  · exact eq
  exact (v.later.not_ge (u.first a lt v.start)).elim
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copyOne (v : F3Trace.Window w A e (i+1) l p s f B q r) (one : q = 1)
    (nn : 0 ≤ l) (fits : l + A.len ≤ p) :
    spanLabel e i = spanLabel e (i-1) := by
  have back := v.back
  rw [one,show i+1-1 = i by omega] at back
  have := v.fits
  have := v.small
  have cp : Tail w w (e (i+1)-p) (e (i+1)) (2*p-l) := by
    have m := v.pay.witness.1.2.tail (i := e (i+1)-p) (h := 2*p-l)
      (by omega) (by omega)
    rwa [sub_add_cancel] at m
  have prior := returnCopy (h.step i)
    (t := e i) (by rw [back]; exact cp.flip.sub (by omega))
  have past := h.step (i-1)
  rw [show i-1+1 = i by omega] at past
  have eq := sameEnd prior past
  unfold spanLabel
  rw [show i-1+1 = i by omega]
  omega
lemma begins (eq : spanLabel e i = spanLabel e j) : w (e i) = w (e j) := by
  have cp := ((h.literal.code i j).mp eq).2
  have := (h.step i).later
  simpa only [add_zero] using cp 0 le_rfl (by omega)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma local_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (v : F3Trace.Window w A e (i+1) l p s f B q r) (nn : 0 ≤ l) :
    q = 1 ∧ r = 1 ∧ p < l+A.len := by
  have pos := v.pos
  have tag := v.small
  have fit := v.fits
  have diff := h.literal.different v.fork
  have bad : ¬ 1+r ≤ q := by
    intro le
    have same := (h.literal.code _ _).mpr (v.matched (i := i-q) (by omega) (by omega))
    rw [show i-q+q = i by omega] at same
    apply diff
    rw [show i+1-q = i-q+1 by omega]
    exact h.unique_next g z ne same.symm
  have one : q = 1 := by omega
  refine ⟨one,by omega,?_⟩
  by_contra! fail
  have eq := h.copyOne v one nn fail
  apply diff
  rw [show i+1-q = i-1+1 by omega]
  exact h.unique_next g z ne eq
lemma cheaperTour (self : counts w C e i = 0) :
    ∃ j l, spanLabel e j = Q H ∧ ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have := h.winner eq
  have lower := h.prefers j i (by rw [this]; exact h.pos) self
  obtain ⟨l,fo⟩ := (h.rank.lower j i).mp lower
  exact ⟨j,l,eq,fo⟩
lemma payment (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) (N : ℕ) :
    ∃ a j l p s f, N ≤ a ∧ spanLabel e a = spanLabel e i ∧
      spanLabel e (a+1) = spanLabel e (i+1) ∧ spanLabel e j = Q H ∧
      ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨m,off⟩ := h.available
  obtain ⟨a,late,eq⟩ := h.present i (max m N)
  have az := (h.count_unique eq).trans z
  have an : spanLabel e a ≠ J := fun bad => ne (eq.symm.trans bad)
  have next := h.unique_next g az an eq
  obtain ⟨j,l,win,fork⟩ := h.cheaperTour (h.selfRise g az an).1
  obtain ⟨p,s,f,q,r,v⟩ := off (a+1) (by omega) j l fork
  obtain ⟨rfl,rfl,inside⟩ := h.local_step g az an v fork.nn
  exact ⟨a,j,l,p,s,f,by omega,eq,next,win,fork,v,inside⟩
lemma low_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    w (e i) = 2 ∧ w (e (i+1)) = 2 := by
  obtain ⟨a,j,l,p,s,f,_,eq,next,win,fork,v,inside⟩ := h.payment g z ne 0
  have pp := v.pay.period h.best.left
  have ls := v.pay.shift
  have high : w (e (a+1)) = 2 := by
    have cp := fork.common 0 le_rfl (by omega)
    simpa only [add_zero,(h.first22 win).1] using cp
  have raw := v.fork.common 0 le_rfl (by omega)
  have low : w (e a) = 2 := by
    rw [show a+1-1 = a by omega,add_zero,add_zero,high] at raw
    exact raw.symm
  exact ⟨(h.begins eq).symm.trans low,(h.begins next).symm.trans high⟩
lemma topLow (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (eq : spanLabel e j = J) : w (e j) = 2 := by
  obtain ⟨n,u⟩ := h.block g z
  have pos : 0 < n := by
    by_contra! bad
    have := u.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  have lt := u.inc (n-1) (by omega)
  rw [show i+(n-1)+1 = i+n by omega,u.last] at lt
  have before : spanLabel e (i+(n-1)) ≠ J :=
    fun tie => lt.ne (congrArg price tie)
  have last := (h.low_step g (u.self (n-1) (by omega)) before).2
  rw [show i+(n-1)+1 = i+n by omega] at last
  exact (h.begins (eq.trans u.last.symm)).trans last
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma lift_fork (g : HardEnd w A)
    (u : ReturnTo w A a b) (v : ReturnTo w A x y)
    (cp : Block w w a x l) (low : w (x+l) = 2) (high : w (a+l) = 3)
    (nn : 0 ≤ l) (short : a+l < b) : ForkAt w A a b x y l := by
  refine ⟨u,v,nn,short,?_,cp,high,low⟩
  by_contra! le
  have len := v.span g
  have atY := moveEnd cp.flip v.hit (by omega) le
  have := v.later
  have := u.first _ (by omega) atY
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma cheapest (eq : spanLabel e i = Q H) (p : ReturnTo w A x y)
    (late : e 0 ≤ x) (fo : ForkAt w A (e i) (e (i+1)) x y s) : False := by
  obtain ⟨j,_,u,v⟩ := h.atReturn p late
  rw [← u,← v] at fo
  have lt := (h.rank.lower j i).mpr ⟨_,fo⟩
  rw [eq] at lt
  exact lt.not_ge (h.minimum j)
lemma stay (eq : spanLabel e i = Q H) (ord : e i < d)
    (v : ReturnPayment w C d t l p s f B) (late : e 0 < d+s-3*p)
    (inside : d+l < e (i+1)) : e i < d-p := by
  have u := h.step i
  have earlier := v.copied.start
  have ca := h.best.apart _ _ u.start earlier
  have := h.best.left.pos
  have := h.best.right.pos
  have sp := v.inside
  have nn := v.fork.nn
  by_contra! bad
  have fit : d-p ≤ e i-A.len := by omega
  have atX := u.start.copy v.copy.flip (by omega) ord.le
  rw [show d-p-(d-e i) = e i-p by omega] at atX
  obtain ⟨b,nx⟩ := h.best.oftenA.next (e i-p)
  have q : ReturnTo w A (e i-p) b := ⟨nx,atX⟩
  have last : d+s < e (i+1) := by
    by_contra! no
    exact v.gap (e (i+1)-1) (by omega) (by omega) (u.hit.low h.best.left)
  have cp : Block w w (e i) (e i-p) (d+s-e i) := by
    intro k lk hk
    have r := v.endpoint.least.1.2 (e i-p+k) (by omega) (by omega)
    rwa [show e i-p+k+p = e i+k by omega,eq_comm] at r
  refine h.cheapest eq q (by omega) (lift_fork h.best.left u q cp ?_ ?_ (by omega) (by omega))
  · rw [show e i-p+(d+s-e i) = d-p+s by omega]
    exact v.fork.low
  rw [show e i+(d+s-e i) = d+s by omega]
  exact v.fork.high
lemma pin (eq : spanLabel e i = Q H)
    (u : Tour w A C (e i) (e (i+1)) c)
    (r : Slice w C A c d (e (i+1))) (fo : ForkAt w C d t c d l)
    (v : ReturnPayment w C d t l p s f B) (late : e 0 < d+s-3*p)
    (inside : d+l < e (i+1)) : d-p = c ∧ p = d-c ∧ s = l := by
  have := u.out.later
  have := r.next.later
  have below := h.stay eq (by omega) v late inside
  have le := u.out.first _ below v.copied.start
  have pp := v.endpoint.least.1.1
  have same : d-p = c := by
    by_contra! ne
    have := r.next.first _ (by omega) v.copied.start
    omega
  have old := v.copied.toNextEnd
  have cmp := v.fork
  rw [same] at old cmp
  have later := old.unique r.next
  subst f
  exact ⟨same,by omega,forkUnique cmp fo⟩
lemma insidePay :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H →
    ∀ c d t l, Tour w A C (e i) (e (i+1)) c → Slice w C A c d (e (i+1)) →
      ForkAt w C d t c d l → d+l < e (i+1) →
      Restored w c d (2*(d-c)-l) := by
  obtain ⟨K,_,pay⟩ := h.actual.late_payments (e 0)
  obtain ⟨N,bound⟩ := h.beyond K
  refine ⟨N,?_⟩
  intro i le eq c d t l u r fo inside
  have := h.strict.monotone le
  have := h.base
  have := h.late i
  have := u.out.later
  have := r.next.later
  obtain ⟨p,s,f,v,late⟩ := pay C _ _ _ _ _ (by omega) (by omega)
    h.best.right h.best.oftenC fo
  obtain ⟨prior,_,tie⟩ := h.pin eq u r fo v late inside
  have pos := v.inside
  have raw := v.endpoint.least.1
  have low := v.fork.low
  have := v.fork.nn
  have := h.basic
  rw [show 2*(d-c)-l = c-(d+s-3*p) by omega]
  exact restoreBefore (t := d+s-3*p) h.actual (by omega)
    (p := p) (by rwa [sub_add_cancel])
    (by rwa [show d+s-3*p+2*p = d-p+s by omega])
    (by omega) (by omega) (Or.inl (by omega))
end Book
end Alternating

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
lemma carry (same : Tail w w a c l) (fit : k < l) (low : w (a-l) = 2) :
    Restored w c b k := by
  refine u.replaceLeft same fit.le ?_
  intro j _ cp _
  by_contra! lt
  have := u.pos
  have f := same.trans (cp.sub lt.le)
  exact u.maximal _ fit f ((f.letter (by omega) le_rfl).symm.trans low)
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
lemma count_diff (x : 0 < counts w C e i) (y : 0 < counts w C e j)
    (ne : spanLabel e i ≠ spanLabel e j) : counts w C e i ≠ counts w C e j := by
  intro eq
  exact ne (le_antisymm ((h.label_le x y).mpr eq.le) ((h.label_le y x).mpr eq.ge))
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
lemma follows_high (high : H < n) (le : n ≤ cap w C S) :
    Pair (spanLabel e) (Q n) (Q H) :=
  h.choose (h.pos.trans high) le (by intros; omega)
lemma follows_top : Pair (spanLabel e) (Q (cap w C S)) (Q H) :=
  h.choose (h.pos.trans_le h.valid) le_rfl (by intros; omega)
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
end Alternating

namespace CurlingWheel
open CurlingWords CurlingCycle
def phase (n δ i : ℕ) : ℕ :=
  if i < δ+(n+6) then i-δ else
  if i < δ+2*(n+6) then i-(δ+(n+6)) else i-(δ+2*(n+6))
end CurlingWheel

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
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
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma nearTrail (eq : spanLabel e (i+1) = spanLabel e (i+2)) :
    Trail (spanLabel e) i 1 := by
  intro k lo hi
  rw [show k = i+1 by omega]
  exact eq
lemma afterDouble (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2)) : w (e (i+3)) = 3 := by
  have cp := (h.higherTail gt).flip
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := 0) (by omega)
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (by rwa [sub_zero])
    (by intro _ l r; omega) (by omega)
  rw [add_zero,show i+3*1 = i+3 by omega] at high
  exact (h.actual.after_two (i := e (i+3))
    (by have := h.late (i+3); omega) ((h.step (i+3)).start.low h.best.left)).resolve_left
    (by omega)
lemma uniqueSelf (g : Greatest (spanLabel e) price J) (hi : w (e i) = 3) :
    Sole w C e J := by
  intro j z
  by_contra ne
  have low := h.allLow g ⟨j,z,ne⟩ i
  omega
lemma shortRow (sole : Sole w C e J) : cap w A R = 2 := by
  have := h.toBoth.flip.cap_two
  by_contra! ne
  obtain ⟨a,_,gt,u⟩ := h.freeRun (n := 2) (by omega) 0
  obtain ⟨x,v⟩ := h.run_step.mp u
  obtain ⟨y,f⟩ := h.run_step.mp v
  have low := h.lowTour (h.run_zero.mp f)
  have hi := h.afterDouble (i := a) (by omega) ((sole _ x).trans (sole _ y).symm)
  exact (by decide : (2 : ℤ) ≠ 3) (low.symm.trans hi)
lemma plateau (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2))
    (pos : 0 < counts w C e (i+1)) :
    Restored w (e (i+1)) (e (i+2)) (e (i+2)-e (i+1)) := by
  have cp := (h.higherTail gt).flip
  have len := (h.step (i+1)).later
  refine ⟨sub_pos.mpr len,cp,?_,?_⟩
  · rw [show e (i+2)-(e (i+2)-e (i+1)) = e (i+1) by omega]
    exact h.lowTour pos
  intro k longer more _
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := -1) le_rfl
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (more.sub (by omega))
    (by intro _ l r; omega) (by omega)
  rw [show i+3*1 = i+3 by omega,← sub_eq_add_neg,(h.step (i+3)).start.low h.best.left] at high
  omega
end Book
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
lemma Interior.valley_end (h : Interior w A C R S B M L e price Q H J)
    (lt : H < k) (size : 2 ≤ d)
    (v : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S :=
  h.valley h.pref h.sw h.two lt size v
lemma Interior.top_count (h : Interior w A C R S B M L e price Q H J)
    {i : ℕ} (v : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (h.pos.trans h.high) le_rfl v
lemma Interior.short_self (h : Interior w A C R S B M L e price Q H J) : J < Q H := by
  obtain ⟨i,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,v⟩ := h.head 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by rw [h.winner v]; exact h.pos)
  rwa [x,v] at lt
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Crown (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Interior w A C R S B M L e price Q H J where
  sole : Sole w C e J
  highJ : ∀ i, spanLabel e i = J → w (e i) = 3
  row : cap w A R = 2
  whole : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (Q H : ℤ)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j H J a k : ℕ}
namespace Interior
variable (h : Interior w A C R S B M L e price Q H J)
include h
lemma crown_of_double (hot : H < counts w C e a)
    (one : spanLabel e (a+1) = Q H) (two : spanLabel e (a+2) = Q H) :
    Crown w A C R S B M L e price Q H J := by
  have hit := h.winner one
  have gt : counts w C e (a+1) < counts w C e a := by omega
  have high := h.afterDouble gt (one.trans two.symm)
  have sole := h.uniqueSelf h.peak high
  have self : counts w C e (a+3) = 0 := by
    by_contra! ne
    have := h.lowTour (i := a+3) (by omega)
    omega
  refine ⟨h,sole,?_,h.shortRow sole,?_⟩
  · intro i eq
    exact (h.begins (eq.trans (sole _ self).symm)).trans high
  intro i j eq big
  have cp := h.plateau gt (one.trans two.symm) (by rw [hit]; exact h.pos)
  rw [h.labelSize one] at cp
  exact h.switchK (i := a+1) (j := a) cp.swapEnds gt (one.trans eq.symm) (by omega)
lemma crown (v : CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q H) (Q H)) :
    Crown w A C R S B M L e price Q H J := by
  obtain ⟨a,_,x,y,z⟩ := v 0
  exact h.crown_of_double (a := a) (by rw [h.top_count x]; exact h.high) y z
lemma after_top (v : Often (spanLabel e) y 3)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (eq : y 2 = Q k)
    (big : H < k) (le : k ≤ cap w C S) : k = cap w C S := by
  apply h.valley_end big (d := 2) (by omega)
  intro N
  obtain ⟨a,late,g⟩ := v N
  have mid := h.winner ((g 1 (by omega)).trans one)
  refine ⟨a,late,h.top_count ((g 0 (by omega)).trans x),
    by rw [mid]; exact h.pos,h.identifies (h.pos.trans big) le ((g 2 (by omega)).trans eq),?_⟩
  intro i lo hi
  rw [show i = 1 by omega,mid]
lemma top_choice (v : Often (spanLabel e) y 3) (cheap : Cheapest (spanLabel e) price y 2)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (ne : y 2 ≠ Q H) :
    y 2 = Q (cap w C S) ∧ ∃ a l p s f,
      spanLabel e a = Q (cap w C S) ∧ spanLabel e (a+1) = Q H ∧
      spanLabel e (a+2) = Q (cap w C S) ∧ F3Trace.Window w A e (a+2) l p s f B 1 1 := by
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid v cheap ne 0
  have := d.positive
  have := d.tag
  have := d.width
  have : q = 1 := by omega
  subst q
  have mid := (d.agree 1 (by omega)).trans one
  have end_ := d.agree 2 le_rfl
  have z : r = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    have lt := h.order h.pos h.high le_rfl
    exact lt.ne (one.symm.trans (eq.symm.trans x))
  subst r
  have high := h.winner mid
  have more := h.partial_target d.win (by
    rw [show a+2-1 = a+1 by omega,high]
    exact h.pos)
  rw [show a+2-1 = a+1 by omega,high] at more
  have label := h.names (a+2) (h.pos.trans more)
  have same := h.after_top v x one (end_.symm.trans label) more (h.count_bound _)
  rw [same] at label
  exact ⟨end_.symm.trans label,a,l,p,s,f,(d.agree 0 (by omega)).trans x,mid,label,d.win⟩
end Interior
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L β s : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j H J a t k Z : ℕ}
namespace Interior
variable (h : Interior w A C R S B M L e price Q H J)
include h
lemma k_at_J (v : Exit w A e J (Q H) Z a β)
    (sj : spanLabel e i = J) (gt : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q H : ℤ)-β) := by
  have := h.isSelf h.peak v.begin_
  have := h.winner v.two
  have := h.pos
  have cp := v.restore
  rw [h.labelSize v.two] at cp
  exact h.switchK (i := a) (j := a+2) cp (by omega)
    (v.begin_.trans sj.symm) (by omega)
lemma lag_at_J (v : Exit w A e J (Q H) Z a β)
    (u : Exit w A e J (Q H) k i s) : s = β := by
  have cp := h.k_at_J v u.begin_ (j := i+2) (by rw [h.winner u.two]; exact h.pos)
  have := cp.unique u.restore
  have := h.labelSize u.two
  have : e (i+2+1) = e (i+3) := rfl
  omega
lemma afterJWW (g : BreakAt w A e price Q J H k) (v : Routine w A e price y B (t+3))
    (x : y t = J) (z : y (t+1) = Q H) (u : y (t+2) = Q H) :
    y (t+3) = Q k := by
  obtain ⟨_,_,_,f⟩ := g.live 0
  have key := h.key_of_turn g.turn h.short_self (fun _ _ d => h.lag_at_J f d)
  exact h.nextTurn v g.turn (fun _ _ _ d => h.lag_at_J f d) key x z u
lemma shortSplit (g : BreakAt w A e price Q J H k) (top : spanLabel e i = Q k)
    (win : spanLabel e j = Q H)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    e j+s+A.len < e (j+1) := by
  obtain ⟨a,β,_,v⟩ := g.live 0
  have tie := forkUnique fo
    (h.relocate v.fork (v.next.trans top.symm) (v.two.trans win.symm))
  have := h.atLeast (h.step a).hit (h.step (a+2)).hit
    (h.late (a+1)) (h.late (a+3)) v.restore
  have len := ((h.literal.code _ _).mp (v.two.trans win.symm)).1
  have : e (a+2+1) = e (a+3) := rfl
  omega
end Interior

namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma tripleTop : CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q H) (Q H) := by
  obtain ⟨y,v,eq,least⟩ := (often_pair h.follows_top).extend h.finite price
  have start : y 0 = Q (cap w C S) := eq 0 (by omega)
  have mid : y 1 = Q H := eq 1 (by omega)
  have last : y 2 = Q H := by
    by_contra ne
    obtain ⟨_,a,l,p,s,f,_,u,x,d⟩ := h.top_choice v least start mid ne
    have fo := d.fork
    have back := d.back
    have len := d.next
    rw [show a+2-1 = a+1 by omega] at fo back len
    have := h.shortSplit h.top x u fo
    have := (d.clip.resolve_left (by omega)).2
    omega
  intro N
  obtain ⟨a,le,r⟩ := v N
  exact ⟨a,le,(r 0 (by omega)).trans start,(r 1 (by omega)).trans mid,
    (r 2 (by omega)).trans last⟩
lemma settledTop : Crown w A C R S B M L e price Q H J := h.crown h.tripleTop
end UpperCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {n t k i j a H J q r : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noTiny (d : F3Trace.Window w A e (a+2) l p s f B 1 1)
    (mid : spanLabel e (a+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_one d (by rw [win]; exact h.pos)
  have cp := d.restoreOne h.actual h.basic rfl rfl
  have back := d.back
  rw [show a+2-1 = a+1 by omega] at cp back
  have len := h.labelSize mid
  have : e (a+1+1) = e (a+2) := rfl
  have equal := (h.whole (a+1) a mid (by omega)).unique cp.swapEnds
  have := d.pay.inside
  omega
lemma noLater (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_many d big (by rw [win]; exact h.pos)
  have cp := d.restoreP h.actual h.basic rfl big
  have := d.fits
  rw [show n+2-3*q = n+1-3*q+1 by omega] at cp
  have eq := (h.whole _ _ mid (by omega : H < counts w C e (n+1-3*q))).unique cp.swapEnds
  have len := h.labelSize mid
  have := d.pay.fork.before
  have := d.next
  have : e (n-q+1+1) = e (n-q+2) := rfl
  omega
lemma nextW (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q H) (mid : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  have win := d.win
  have eq := (d.agree (t+1) (by omega)).trans mid
  rw [← Nat.add_assoc] at win eq
  exact h.noTiny win eq
lemma noMax (d : F3Trace.Window w A e n l p s f B q 1)
    (mid : spanLabel e (n-q) = Q (cap w C S)) : False := by
  have eq := h.top_count mid
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound n
  omega
lemma nextMax (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q (cap w C S)) (mid : y (t+1) = Q (cap w C S)) :
    y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  apply h.noMax d.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,d.agree _ (by omega),mid]
lemma nextJ (v : Often (spanLabel e) y (t+4)) (gt : H < k) (le : k ≤ cap w C S)
    (hot : y t = Q k) (one : y (t+1) = Q H) (two : y (t+2) = Q H) : y (t+3) = J := by
  obtain ⟨a,_,g⟩ := v 0
  have first := h.identifies (h.pos.trans gt) le ((g t (by omega)).trans hot)
  have u := (g (t+1) (by omega)).trans one
  have z := (g (t+2) (by omega)).trans two
  have last := g (t+3) (by omega)
  rw [← Nat.add_assoc] at u z last
  have := h.winner u
  have high := h.afterDouble (i := a+t) (by omega) (u.trans z.symm)
  refine last.symm.trans (h.sole _ ?_)
  by_contra! bad
  have := h.lowTour (i := a+t+3) (by omega)
  omega
end Crown
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t z l : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H : ℕ}
lemma beforeSwitch (g : EndPair w A C) (r : Slice w C A c d b)
    (u : LiveSpan w C A t b) (cp : Block w w c t l) (le : c+l ≤ d) :
    t+l < b := by
  by_contra! bad
  have := u.1.room g.flip
  have := u.1.later
  have hit := moveEnd cp.flip u.1.hit (by omega) (by omega)
  have := r.span.1.first _ (by omega) hit
  have := r.internal
  omega
lemma Book.challenge (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (level : depth w C c (e (i+1)) = H) (r : Slice w C A c d (e (i+1)))
    (lo : c ≤ t) (u : LiveSpan w C A t (e (i+1))) :
    (∃ z, Slice w C A t z (e (i+1)) ∧ SameReturn w c d t z) ∨
    (∃ z l, ForkAt w C t z c d l ∧ t+l < e (i+1)) := by
  obtain ⟨z,next⟩ := h.best.oftenC.next t
  have first : ReturnTo w C c d := ⟨r.next,p.out.hit⟩
  have second : ReturnTo w C t z := ⟨next,u.1.fromA⟩
  by_cases same : SameReturn w c d t z
  · have fit := beforeSwitch h.best.toEndPair r u same.2 (by omega)
    have := same.1
    exact Or.inl ⟨z,⟨u,next,by omega⟩,same⟩
  have := h.late i
  have := h.base
  have := p.out.later
  obtain ⟨s,fo|fo⟩ := h.actual.fork h.best.right first second (by omega) (by omega) same
  · have fit := beforeSwitch h.best.toEndPair r u fo.common fo.bound.le
    exact (h.minimal_suffix p.back u level fo.nn (fo.bound.trans r.internal)
      fit fo.common fo.high fo.low).elim
  exact Or.inr ⟨z,s,fo,beforeSwitch h.best.toEndPair r u fo.common.flip fo.before.le⟩
end Alternating

namespace CurlingSix
open CurlingWords CurlingCycle
def six (X W J N δ : ℕ) : Seq := fun i =>
  if i = 0 then X else if (i+δ) % 6 = 0 then N else if (i+δ) % 6 = 3 then J else W

structure Pattern (X W J N : ℕ) : Prop where
  first : X ≠ W
  second : X ≠ J
  third : X ≠ N
  small : J < W
  big : W < N
variable {X W J N δ i t q r : ℕ}
lemma repeats (pos : 0 < i) :
    six X W J N δ i = six X W J N δ (i+6) := by
  unfold six
  rw [ite_eq_right pos.ne',ite_eq_right (show i+6 ≠ 0 by omega),show (i+6+δ) % 6 = (i+δ) % 6 by omega]
namespace Pattern
variable (h : Pattern X W J N)
include h
lemma unique (pos : 0 < i) : six X W J N δ 0 ≠ six X W J N δ i := by
  unfold six
  rw [ite_eq_left rfl,ite_eq_right pos.ne']
  split_ifs
  · exact h.third
  · exact h.second
  exact h.first
lemma aligned (pos : 0 < i) (eq : six X W J N δ i = six X W J N δ (i+q)) :
    q % 6 = 0 ∨ ((i+δ) % 3 ≠ 0 ∧ (i+q+δ) % 3 ≠ 0) := by
  have := h.small
  have := h.big
  unfold six at eq
  rw [ite_eq_right pos.ne',ite_eq_right (show i+q ≠ 0 by omega)] at eq
  split_ifs at eq <;> omega
lemma window (stop : t ≤ 18) (test : Test (six X W J N δ) t q r) :
    q = 6 ∧ 18 ≤ t+r := by
  have := test.fits
  have := test.tag
  have := test.long
  have lb : 3*q < t+1+r := by
    by_contra! bad
    exact h.unique (by omega : 0 < 0+q) (test.copies 0 (by omega) (by omega))
  let a := t+1+r-3*q
  have one := h.aligned (by omega : 0 < a) (test.copies a (by omega) (by omega))
  have two := h.aligned (by omega : 0 < a+1) (test.copies (a+1) (by omega) (by omega))
  by_cases small : q = 2
  · omega
  have three := h.aligned (by omega : 0 < a+2) (test.copies (a+2) (by omega) (by omega))
  omega
end Pattern
end CurlingSix

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a n t i X H J q r δ : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noHigh (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H ∨ spanLabel e (n-q+1) = Q (cap w C S)) :
    False := by
  rcases mid with win|top
  · exact h.noLater d big win
  have eq := h.top_count top
  have := h.partial_many d big (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound (n+1-3*q)
  omega
lemma sixPay (pat : Pattern X (Q H) J (Q (cap w C S))) (shift : δ = 0 ∨ δ = 5)
    (stop : t ≤ 18) (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    t = 18 ∧ q = 6 ∧ r = 0 := by
  have test := v.test h.literal big
  have obs : CurlingCycle.Test (six X (Q H) J (Q (cap w C S)) δ) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← pre k (by omega),← pre (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨rfl,bound⟩ := pat.window stop obs
  have := v.tag
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  exfalso
  apply h.noHigh v.win big
  rw [show a+t-6+1 = a+(t-6+1) by omega,v.agree _ (by omega),pre _ (by omega)]
  rcases shift with rfl|rfl <;> rcases (show t = 17 ∨ t = 18 by omega) with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  exact Or.inr rfl
lemma sixLocal (pat : Pattern X (Q H) J (Q (cap w C S))) (shift : δ = 0 ∨ δ = 5)
    (stop : t < 18) (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  have := v.positive
  by_contra! bad
  have := (h.sixPay pat shift stop.le pre v (by omega)).1
  omega
end Crown
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {t X H J δ : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma laterSix (v : Routine w A e price y B (t+4))
    (pre : ∀ k, k < t+4 → y k = six X (Q H) J (Q (cap w C S)) δ k) :
    y (t+4) = six X (Q H) J (Q (cap w C S)) δ (t+4) := by
  have c := h.settledTop
  have lt := h.order h.pos h.high le_rfl
  have low := h.short_self
  have jw (k : ℕ) (pos : 0 < k) (le : k < t+4)
      (x : (k+δ) % 6 ≠ 0) (z : (k+δ) % 6 ≠ 3) : y k = Q H := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_right x,ite_eq_right z]
  have j (k : ℕ) (pos : 0 < k) (le : k < t+4) (x : (k+δ) % 6 = 3) : y k = J := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_right (by omega),ite_eq_left x]
  have n (k : ℕ) (pos : 0 < k) (le : k < t+4) (x : (k+δ) % 6 = 0) :
      y k = Q (cap w C S) := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_left x]
  rw [six,ite_eq_right (by omega)]
  split_ifs with top self
  · exact h.afterJWW (t := t+1) h.top v
      (j _ (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
  · exact c.nextJ (t := t+1) v.live h.high le_rfl
      (n _ (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
  rcases (show (t+4+δ) % 6 = 1 ∨ (t+4+δ) % 6 = 2 ∨
      (t+4+δ) % 6 = 4 ∨ (t+4+δ) % 6 = 5 by omega) with u|u|u|u
  · refine c.nextMax (t := t+2) v ?_ (n _ (by omega) (by omega) (by omega))
    rw [jw (t+2) (by omega) (by omega) (by omega) (by omega)]
    exact lt.ne
  · refine c.nextW (t := t+2) v ?_ (jw _ (by omega) (by omega) (by omega) (by omega))
    rw [n (t+2) (by omega) (by omega) (by omega)]
    exact lt.ne'
  · exact h.nextGreatest (t := t+3) h.peak v (j _ (by omega) (by omega) (by omega))
  refine c.nextW (t := t+2) v ?_ (jw _ (by omega) (by omega) (by omega) (by omega))
  rw [j (t+2) (by omega) (by omega) (by omega)]
  exact low.ne
lemma startSix (pat : Pattern X (Q H) J (Q (cap w C S)))
    (mode : (δ = 0 ∧ ∃ k, H < k ∧ k < cap w C S ∧ X = Q k) ∨ δ = 5)
    (le : 2 ≤ t) (v : Routine w A e price y B t)
    (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k) :
    y t = six X (Q H) J (Q (cap w C S)) δ t := by
  have c := h.settledTop
  rcases (show t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl|rfl|big
  · rcases mode with ⟨rfl,_⟩|rfl
    · exact c.nextW (t := 0) v (fun eq => pat.first ((pre 0 (by omega)).symm.trans eq)) (pre 1 (by omega))
    exact c.nextMax (t := 0) v (fun eq => pat.third ((pre 0 (by omega)).symm.trans eq)) (pre 1 (by omega))
  · rcases mode with ⟨rfl,k,gt,lt,rfl⟩|rfl
    · exact c.nextJ (t := 0) v.live gt lt.le (pre 0 (by omega)) (pre 1 (by omega))
        (pre 2 (by omega))
    refine c.nextW (t := 1) v ?_ (pre 2 (by omega))
    exact fun eq => pat.big.ne (eq.symm.trans (pre 1 (by omega)))
  obtain ⟨a,rfl⟩ : ∃ a, t = a+4 := ⟨t-4,by omega⟩
  exact h.laterSix v pre
end UpperCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix

structure SixBreak (w : Line) (A : Marker) (e : ℕ → ℤ) (y : Seq) (a : ℕ) (s : ℤ) :
    Prop where
  live : Often (spanLabel e) y 19
  copy : ∀ i, i ≤ 18 → spanLabel e (a+i) = y i
  fork : ForkAt w A (e (a+18)) (e (a+19)) (e (a+12)) (e (a+13)) s
  rest : Restored w (e (a+1)) (e (a+13)) (e (a+13)-e (a+12)-s)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {k X H J δ : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma sixBreak (pat : Pattern X (Q H) J (Q (cap w C S)))
    (mode : (δ = 0 ∧ ∃ k, H < k ∧ k < cap w C S ∧ X = Q k) ∨ δ = 5)
    (start : Often (spanLabel e) (six X (Q H) J (Q (cap w C S)) δ) 2) :
    ∃ z a s, SixBreak w A e z a s ∧
      ∀ i, i < 18 → z i = six X (Q H) J (Q (cap w C S)) δ i := by
  have c := h.settledTop
  have shift : δ = 0 ∨ δ = 5 := mode.imp_left And.left
  obtain ⟨z,live,agree,cheap⟩ := start.walk h.finite price (k := 19) (by omega)
  have pre : ∀ t, t < 18 → z t = six X (Q H) J (Q (cap w C S)) δ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro stop
      by_cases small : t < 2
      · exact agree _ small
      have prev : ∀ i, i < t → z i = six X (Q H) J (Q (cap w C S)) δ i :=
        fun i lt => ih i lt (by omega)
      have v : Routine w A e price z B t :=
        ⟨live.shortenWord (by omega),cheap t (by omega) (by omega),
          fun {_ _ _ _ _ _ _ _} d => c.sixLocal pat shift stop prev d⟩
      exact h.startSix pat mode (by omega) v prev
  by_cases ok : Routine w A e price z B 18
  · have last := h.startSix pat mode (by omega) ok pre
    have all : Often (spanLabel e) (six X (Q H) J (Q (cap w C S)) δ) 19 := by
      apply live.change
      intro t hi
      by_cases small : t < 18
      · exact pre _ small
      rwa [show t = 18 by omega]
    obtain ⟨a,_,copy⟩ := all 0
    exfalso
    apply h.literal.noCube h.actual h.basic (a+1) 6 (by omega)
    intro i hi
    rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
    exact CurlingSix.repeats (by omega)
  by_contra fail
  apply ok
  refine ⟨live,cheap _ (by omega) (by omega),?_⟩
  intro a i l p s f q r d
  by_contra! bad
  have := d.positive
  obtain ⟨_,rfl,rfl⟩ := c.sixPay pat shift le_rfl pre d (by omega)
  have fo := d.win.fork
  have cp := d.sourceC h.actual h.basic rfl (by omega)
  rw [show a+18-6 = a+12 by omega] at fo cp
  exact fail ⟨z,a,s,⟨live,d.agree,fo,cp⟩,pre⟩
lemma highBreak (gt : H < k) (lt : k < cap w C S) :
    ∃ z a s, SixBreak w A e z a s ∧
      ∀ i, i < 18 → z i = six (Q k) (Q H) J (Q (cap w C S)) 0 i := by
  have small := h.short_self
  have mid := h.order h.pos gt lt.le
  have diff := h.order (h.pos.trans gt) lt le_rfl
  refine h.sixBreak ⟨mid.ne',(small.trans mid).ne',diff.ne,small,mid.trans diff⟩
    (Or.inl ⟨rfl,k,gt,lt,rfl⟩) ?_
  apply (often_pair (h.follows_high gt lt.le)).change
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
end UpperCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d f s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u v H J : ℕ}
lemma Stream.restShort (h : Stream w A C R S B M L e)
    (lt : counts w C e i < counts w C e j)
    (cp : Tail w w (e (i+1)) (e (j+1)) d) : d < e (j+1)-e j := by
  obtain ⟨c,tour⟩ := h.positive (i := j) (by omega)
  have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) (h.longer lt) cp
  have := (tour.len h.best.toEndPair).1
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma restLong (pos : 0 < counts w C e i) (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) d) : e (i+1)-e i ≤ d := by
  apply cp.swapEnds.le (h.higherTail lt).flip
  rw [show e (i+1)-(e (i+1)-e i) = e i by omega]
  exact h.lowTour pos
end Book

lemma Crown.positiveChoice (h : Crown w A C R S B M L e price Q H J)
    (gt : 0 < counts w C e j) (pos : 0 < s)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e i := by
  by_contra! bad
  have hi := h.highJ _ (h.sole i (by omega))
  have lo := h.lowTour gt
  have same := fo.common 0 le_rfl pos
  rw [add_zero,add_zero,lo,hi] at same
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
def Payment (w : Line) (A C : Marker) (e : ℕ → ℤ) (k m b : ℕ) (s : ℤ) : Prop :=
  ∃ i j u, counts w C e i = k ∧ counts w C e j = m ∧ counts w C e u = b ∧
    ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {k H J a : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma targetLow (lt : k < cap w C S) (start : 0 < k)
    (v : SixBreak w A e y a s)
    (head : y 0 = Q k) (top : y 12 = Q (cap w C S))
    (one : y 16 = Q H) (two : y 17 = Q H) :
    0 < counts w C e (a+18) ∧ counts w C e (a+18) < H := by
  have first := h.identifies (i := a) start lt.le ((v.copy 0 (by omega)).trans head)
  have mid := h.top_count ((v.copy 12 (by omega)).trans top)
  have bound := h.restShort (i := a) (j := a+12) (by omega) v.rest.copy
  have : e (a+12+1) = e (a+13) := rfl
  have pos := h.settledTop.positiveChoice (i := a+18) (j := a+12) (by omega) (by omega) v.fork
  refine ⟨pos,?_⟩
  have less := (h.rank.lower (a+12) (a+18)).mpr ⟨s,v.fork⟩
  by_contra! ge
  rcases eq_or_lt_of_le ge with eq|gt
  · rw [h.atCount eq.symm h.pos] at less
    exact less.not_ge (h.minimum _)
  have same : counts w C e (a+18) = cap w C S := by
    apply h.final_max h.pos gt
    intro N
    obtain ⟨b,late,g⟩ := v.live N
    have last := h.count_unique ((g 18 (by omega)).trans (v.copy 18 le_rfl).symm)
    exact ⟨b+16,by omega,h.winner ((g 16 (by omega)).trans one),
      h.winner ((g 17 (by omega)).trans two),last⟩
  have := h.pos.trans h.high
  rw [h.atCount same this,h.atCount mid this] at less
  exact lt_irrefl _ less
lemma egressWord (gt : H < k) (lt : k < cap w C S) :
    ∃ b s z, 0 < b ∧ b < H ∧ Payment w A C e k (cap w C S) b s ∧
      Often (spanLabel e) z 19 ∧ z 18 = Q b ∧
      ∀ i, i < 18 → z i = six (Q k) (Q H) J (Q (cap w C S)) 0 i := by
  obtain ⟨z,a,s,v,pre⟩ := h.highBreak gt lt
  have start := h.pos.trans gt
  have hit : z 0 = Q k := pre _ (by omega)
  have top : z 12 = Q (cap w C S) := pre _ (by omega)
  have first := h.identifies start lt.le ((v.copy 0 (by omega)).trans hit)
  have mid := h.top_count ((v.copy 12 (by omega)).trans top)
  obtain ⟨pos,small⟩ := h.targetLow lt start v hit top (pre 16 (by omega)) (pre 17 (by omega))
  exact ⟨_,s,z,pos,small,⟨a,a+12,a+18,first,mid,rfl,v.fork,v.rest⟩,v.live,
    (v.copy 18 le_rfl).symm.trans (h.names _ pos),pre⟩
lemma egress (gt : H < k) (lt : k < cap w C S) :
    ∃ b, 0 < b ∧ b < H ∧ ∃ s, Payment w A C e k (cap w C S) b s := by
  obtain ⟨b,s,_,pos,small,f,_⟩ := h.egressWord gt lt
  exact ⟨b,pos,small,s,f⟩
end UpperCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z r l s k : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H : ℕ}
lemma cancelRestored (u : Restored w x y k) (eq : x-a = y-b)
    (pos : 0 ≤ x-a) (large : x-a < k) : Restored w a b (k-(x-a)) := by
  have cp := u.copy.back pos
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at cp
  refine ⟨by omega,cp,?_,?_⟩
  · rw [show b-(k-(x-a)) = y-k by omega]
    exact u.low
  intro t hi sub low
  apply u.maximal (x-a+t) (by omega) (putTail u.copy sub eq large.le)
  rwa [show y-(x-a+t) = b-t by omega]
lemma Both.changeEntry (h : Both w A C R S B M L)
    (u : Direct w A C a b) (v : Direct w A C x y) (p : Slice w C A c d z)
    (cp : Restored w b d k) : Restored w y d k := by
  have same := h.best.toBestPair.chain u.span v.span (u.unique h.best.toBestPair v).le
  have bound := (sharpSelf p u (flipStrong h.best) h.actual h.ac h.left cp.copy.flip).2
  refine cp.replaceLeft same bound.le ?_
  intro j _ f _
  exact (sharpSelf p v (flipStrong h.best) h.actual h.ac h.left f.flip).2.le.trans
    (by have := u.unique h.best.toBestPair v; omega)
lemma Book.cancelTour (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (piece : LiveSpan w C A d (e (j+1)))
    (eq : counts w C e i = depth w C d (e (j+1)))
    (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    Restored w c d (d-e j-s) := by
  have pos := tour_pos p
  have size := (depth_eq h.best.toBestPair p.back piece).mp ((tour_tally p).symm.trans eq)
  have := h.restLong pos lt cp
  have := p.out.later
  have := p.back.1.later
  rw [show d-e j-s = e (j+1)-e j-s-(e (i+1)-c) by omega]
  exact cancelRestored cp size (by omega) (by omega)
lemma fork_before (u : ForkAt w A a b x y l) (v : ForkAt w A c d a b s)
    (early : s < l) : ForkAt w A c d x y s := by
  have := u.before
  exact ⟨v.left,u.right,v.nn,v.bound,by omega,
    fun i lo hi => (v.common i lo hi).trans (u.common i lo (hi.trans early)),
    v.high,(u.common _ v.nn early).symm.trans v.low⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a c d s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {k m b j H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma payHere (v : Payment w A C e k m b s)
    (start : 0 < k) (lt : k < m) (here : counts w C e j = m) :
    0 < s ∧ ∃ i u, counts w C e i = k ∧ counts w C e u = b ∧
      ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
      Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s) := by
  obtain ⟨i,t,u,x,y,z,fo,cp⟩ := v
  have gt := start.trans lt
  have eq := (h.atCount y gt).trans (h.atCount here gt).symm
  have len := ((h.literal.code _ _).mp eq).1
  have less : counts w C e i < counts w C e t := by omega
  have := h.restShort less cp.copy
  refine ⟨by omega,i,u,x,z,h.relocate fo rfl eq,?_⟩
  rw [← len]
  exact h.replaceLater cp less (by omega)
lemma charge (v : Payment w A C e k m b s)
    (head : Direct w A C a c) (here : counts w C e j = m)
    (piece : LiveSpan w C A d (e (j+1))) (dep : depth w C d (e (j+1)) = k)
    (lt : k < m) :
    0 < s ∧ Restored w c d (d-e j-s) ∧
      ∃ u, counts w C e u = b ∧ ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s := by
  have pos := depth_pos piece
  obtain ⟨early,i,u,x,y,fo,cp⟩ := h.payHere v (by omega) lt here
  obtain ⟨z,p⟩ := h.positive (i := i) (by omega)
  obtain ⟨r,q⟩ := h.positive (i := j) (by omega)
  have size : depth w C d (e (j+1)) < depth w C r (e (j+1)) := by
    rw [← tour_tally q]
    change depth w C d (e (j+1)) < counts w C e j
    omega
  have dist : r < d := by
    by_contra! bad
    exact size.not_ge ((depth_le h.best.toBestPair q.back piece).mpr (by omega))
  obtain ⟨t,_,sl⟩ := previous q.back piece.1.fromA dist piece.1.later
  have suffix_ := h.cancelTour p piece (by omega) (by omega) cp
  exact ⟨early,h.changeEntry p.out head sl suffix_,u,y,fo⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker}
  {a b c d x y z l : ℤ}
lemma beforeCount (g : EndPair w A C) (p : ReturnTo w A a b)
    (cp : Block w w a x l) (lo : a < c)
    (short : c ≤ a+l) (fit : x+l < y) :
    tally w C a b - depth w C c b ≤
      tally w C x y - depth w C (x+(c-a)) y := by
  classical
  have ss (i j k : ℤ) (lt : i < j) : spots w C (j-1) k ⊆ spots w C i k := by
    intro m hm
    obtain ⟨before,hit⟩ := spot.mp hm
    exact spot.mpr ⟨by omega,hit⟩
  unfold depth tally
  rw [← Finset.card_sdiff_of_subset (ss a c b lo),
    ← Finset.card_sdiff_of_subset (ss x (x+(c-a)) y (by omega))]
  let F (k : ℕ) := (y-(x+(b-k-a))).toNat
  have seen (k : ℕ) (hk : k ∈ spots w C a b \ spots w C (c-1) b) :
      a < b-k ∧ b-k < c ∧ C.ends w (b-k) ∧ y-(F k : ℤ) = x+(b-k-a) := by
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨left,hit⟩ := spot.mp m
    have : b-k < c := by
      by_contra! bad
      exact n (spot.mpr ⟨by omega,hit⟩)
    exact ⟨left,this,hit,by unfold F; omega⟩
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    obtain ⟨left,right,hit,eq⟩ := seen k hk
    have := g.apart _ _ p.start hit
    have := g.left.pos
    have := g.right.pos
    have moved := moveEnd cp hit (by omega) (by omega)
    apply Finset.mem_sdiff.mpr
    refine ⟨spot.mpr ⟨by omega,by rwa [eq]⟩,?_⟩
    intro bad
    have := (spot.mp bad).1
    omega
  intro k hk j hj same
  have f := (seen k hk).2.2.2
  have r := (seen j hj).2.2.2
  rw [same] at f
  omega
lemma equalBefore (g : EndPair w A C) (p : ReturnTo w A a b) (q : ReturnTo w A x y)
    (cp : Block w w a x l) (lo : a < c) (short : c ≤ a+l)
    (fit : x+l < y) (fit' : a+l < b) :
    tally w C a b - depth w C c b =
      tally w C x y - depth w C (x+(c-a)) y := by
  apply le_antisymm (beforeCount g p cp lo short fit)
  have v := beforeCount g q cp.flip (c := x+(c-a)) (by omega) (by omega) fit'
  rwa [show a+(x+(c-a)-x) = c by omega] at v
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Roof (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J i j : ℕ) (c l : ℤ) : Prop
    extends UpperCase w A C R S B M L e price Q H J where
  chosen : spanLabel e i = Q H
  tourW : Tour w A C (e i) (e (i+1)) c
  level : depth w C c (e (i+1)) = H
  maximal : counts w C e j = cap w C S
  split : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) l
  early : ∀ d, c ≤ d → LiveSpan w C A d (e (i+1)) →
    2 ≤ depth w C d (e (i+1)) → d < e i+l
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma UpperCase.roof (h : UpperCase w A C R S B M L e price Q H J) (N : ℕ) :
    ∃ i j c l, N ≤ i ∧ Roof w A C R S B M L e price Q H J i j c l := by
  obtain ⟨u,s,le,v⟩ := h.top.live N
  have lo := h.winner v.two
  have hi := h.top_count v.next
  obtain ⟨x,p⟩ := h.positive (i := u+2) (by rw [lo]; exact h.pos)
  obtain ⟨t,ct,last⟩ := p.endLeg h.ready (h.late _)
  have lag := (h.last_lag h.peak v last).1
  refine ⟨u+2,u+3,x,s,by omega,h,v.two,p,(tour_tally p).symm.trans lo,hi,v.fork,?_⟩
  intro d _ piece two
  have lt : d < t := by
    rcases lt_trichotomy d t with lt|eq|gt
    · exact lt
    · subst d
      have := depth_one last h.best.toEndPair
      omega
    exact (last.empty _ gt piece.1.later piece.1.fromA).elim
  have := h.best.right.distance piece.1.fromA last.fromA lt
  omega
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma copyDepth (lo : c < d) (p : LiveSpan w C A d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    LiveSpan w C A (e j+(d-e i)) (e (j+1)) ∧
    cap w C S - depth w C (e j+(d-e i)) (e (j+1)) =
      H - depth w C d (e (i+1)) := by
  have early := h.early d lo.le p two
  have := (h.tourW.len h.best.toEndPair).1
  have later := h.tourW.out.later
  have fit := h.split.bound
  have hit := moveEnd h.split.common.flip p.1.fromA (by omega) early.le
  obtain ⟨x,q⟩ := h.positive (i := j) (by rw [h.maximal]; exact h.pos.trans h.high)
  have start := q.out.first _ (by omega) hit
  refine ⟨span_inside q.back start (by omega) hit,?_⟩
  rw [← h.maximal,← h.winner h.chosen]
  exact (equalBefore h.best.toEndPair (h.step i) (h.step j) h.split.common.flip
    (c := d) (by omega) early.le fit h.split.before).symm
end Roof
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u H J : ℕ}
lemma Stream.afterEntry (h : Stream w A C R S B M L e)
    (pos : 0 < counts w C e u)
    (v : Tour w A C (e i) (e (i+1)) c)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s) :
    c ≤ e i+s := by
  obtain ⟨x,p⟩ := h.positive pos
  by_contra! bad
  have eq := direct_copy h.best.toBestPair v.out p.out s fo.nn (by omega)
  rw [fo.low,fo.high] at eq
  omega
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma inside (lo : c < d) (p : LiveSpan w C A d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u < H ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧ c ≤ e i+s ∧
      Restored w c d (d-e i-s) := by
  have low : depth w C d (e (i+1)) < H := by
    rw [← h.level]
    exact lt_of_not_ge (fun le =>
      (show e (i+1)-d < e (i+1)-c by omega).not_ge
        ((depth_le h.best.toBestPair h.tourW.back p).mp le))
  obtain ⟨piece,eq⟩ := h.copyDepth lo p two
  have := h.room
  have bound := h.upper piece
  obtain ⟨b,pos,short,s,v⟩ := h.egress
    (k := depth w C (e j+(d-e i)) (e (j+1))) (by omega) (by omega)
  obtain ⟨early,cp,u,ct,fo⟩ := h.charge v h.tourW.out h.maximal piece rfl (by omega)
  have late := h.early _ lo.le p two
  have len := cp.pos
  have choice := fork_before h.split fo (by omega)
  refine ⟨u,s,by omega,by omega,choice,h.afterEntry (by omega) h.tourW choice,?_⟩
  have later := h.tourW.out.later
  have pref := (h.split.common.sub (show d-e i ≤ l by omega)).tail
  rw [show e i+(d-e i) = d by omega] at pref
  rw [show e j+(d-e i)-e j-s = d-e i-s by omega] at cp
  refine (cp.swapEnds.carry pref (by omega) ?_).swapEnds
  rw [show e j+(d-e i)-(d-e i) = e j by omega]
  exact h.lowTour (by rw [h.maximal]; exact h.pos.trans h.high)
lemma site (lo : c ≤ t) (p : Slice w C A t d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u < H ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧ c ≤ e i+s ∧
      t-C.len < e i+s ∧ Restored w c d (d-e i-s) := by
  obtain ⟨u,s,a,b,fo,good,cp⟩ := h.inside (lo.trans_lt p.next.later) p.piece two
  have := (sharpSelf p h.tourW.out (flipStrong h.best)
    h.actual h.ac h.left cp.copy.flip).1
  exact ⟨u,s,a,b,fo,good,by omega,cp⟩
end Roof
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Opening (w : Line) (A C : Marker) (c d t b : ℤ) : Prop where
  first : Slice w C A c d b
  second : Slice w C A d t b
  same : SameReturn w c d d t
  low : w c = 2
  high : w t = 3
  exactK : Restored w c d (d-c)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t k l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Opening.next (v : Opening w A C c d t b) : w d = 2 := by
  have eq := v.same.2 0 le_rfl (by have := v.first.next.later; omega)
  rwa [add_zero,add_zero,v.low,eq_comm] at eq
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma firstK (eq : spanLabel e i = Q H) (p : Tour w A C (e i) (e (i+1)) c)
    (r : Slice w C A c d (e (i+1))) (cp : Restored w c d k) : d-c ≤ k := by
  have same := (r.suffix (flipStrong h.best) h.actual h.ac h.left p.out).2.2
  apply cp.swapEnds.le (same.sub (le_max_left _ _))
  have low := h.lowFirst eq p
  have := r.next.later
  have atD := same (-(d-c)) (by omega) (by omega)
  rw [show d+ -(d-c) = c by omega,low] at atD
  rwa [sub_eq_add_neg,eq_comm]
lemma opening :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H →
      ∀ c d k, Tour w A C (e i) (e (i+1)) c → Slice w C A c d (e (i+1)) →
        Restored w c d k → k ≤ d-c → ∃ t, Opening w A C c d t (e (i+1)) := by
  obtain ⟨N,pay⟩ := h.insidePay
  refine ⟨N,?_⟩
  intro i le eq c d k p r cp bound
  have low := h.lowFirst eq p
  have exact_ := le_antisymm bound (h.firstK eq p r cp)
  subst k
  have level := (tour_tally p).symm.trans (h.winner eq)
  rcases h.challenge p level r r.next.later.le r.piece with ⟨z,q,same⟩|⟨z,s,fo,fit⟩
  · have := h.late i
    have := h.base
    have := h.actual.bp
    have := p.out.later
    have := q.next.later
    have size := same.1
    refine ⟨z,r,q,same,low,?_,cp⟩
    rcases h.actual.after_two (i := z) (by omega) (q.next.hit.low h.best.right) with bad|ok
    · exfalso
      apply forbid_step h.actual (by omega) r.next.later low cp.copy
      intro a lo hi
      by_cases small : a < d-c
      · exact same.2 a lo small
      have mid := same.2 0 le_rfl (by have := r.next.later; omega)
      rw [add_zero,add_zero,low] at mid
      rw [show c+a = d by omega,show d+a = z by omega,bad,← mid]
    exact ok
  have p' := pay i le eq c d z s p r fo fit
  have := cp.unique p'
  have := fo.before
  omega
end Book

lemma UpperCase.hasOpening (h : UpperCase w A C R S B M L e price Q H J)
    (three : 3 ≤ H) (N : ℕ) :
    ∃ i j c l d t, N ≤ i ∧ Roof w A C R S B M L e price Q H J i j c l ∧
      Opening w A C c d t (e (i+1)) := by
  obtain ⟨n,go⟩ := h.opening
  obtain ⟨a,r,x,s,le,v⟩ := h.roof (max n N)
  have := v.level
  obtain ⟨y,p⟩ := split_depth h.best.toLivePair v.tourW.back (by omega)
  have := depth_step p
  obtain ⟨_,u,_,_,_,late,cp⟩ := v.inside p.next.later p.piece (by omega)
  obtain ⟨z,q⟩ := go a (by omega) v.chosen x y _ v.tourW p cp (by omega)
  exact ⟨a,r,x,s,y,z,by omega,v,q⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y u p s l f : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H i : ℕ}
lemma Opening.earlier (v : Opening w A C c d t b) (hit : C.ends w u)
    (lo : c ≤ u) (hi : u < t) : w u = 2 := by
  rcases eq_or_lt_of_le lo with eq|gt
  · rw [← eq,v.low]
  have le := v.first.next.first _ gt hit
  have : u = d := by
    by_contra! ne
    have := v.second.next.first _ (by omega) hit
    omega
  rw [this,v.next]
lemma rewindHigh (g : EndPair w A C) (a : ℤ) (tour : Tour w A C a b c)
    (v : Opening w A C c d t b) (start : a < x-p)
    (pos : 0 < p) (lt : t < x) (hi : x < b)
    (cp : Tail w w (x-p) x (x-t+C.len)) : False := by
  have pt := g.right.pos
  have pa := g.left.pos
  have hit := v.second.next.hit.copy cp.flip (by omega) (by omega)
  rw [show x-p-(x-t) = t-p by omega] at hit
  have later : a < t-p := by
    by_contra! bad
    have := g.apart _ _ tour.out.fromA hit
    have mid := tour.out.fromA.copy cp (by omega) (by omega)
    have := (tour.step g).first _ (by omega) mid
    omega
  have le := tour.out.first _ later hit
  have low := v.earlier hit le (by omega)
  have same := cp (t-x) (by omega) (by omega)
  rw [show x-p+(t-x) = t-p by omega,show x+(t-x) = t by omega,low,v.high] at same
  omega
lemma fullAtHigh (v : ReturnPayment w C x y l p s f B)
    (fo : ForkAt w C x y c d l) (low : w c = 2) (high : w (x-p) = 3) :
    Tail w w (x-p) x (2*p) := by
  have zero : l = 0 := by
    have := fo.nn
    have := v.shift
    by_contra! ne
    have a := fo.common 0 le_rfl (by omega)
    have b := v.fork.common 0 le_rfl (by omega)
    rw [add_zero,add_zero,low] at a
    rw [add_zero,add_zero,high] at b
    omega
  have cu := v.witness.1
  rw [zero,add_zero] at cu
  intro j lo hi
  have eq := cu.2 (x-p+j) (by omega) (by omega)
  rwa [show x-p+j+p = x+j by omega] at eq
lemma Book.pastHigh (h : Book w A C R S B M L e price Q H)
    (eq : spanLabel e i = Q H) (tour : Tour w A C (e i) (e (i+1)) c)
    (o : Opening w A C c d t (e (i+1))) (lt : t < x)
    (fo : ForkAt w C x y c d l) (fit : x+l < e (i+1))
    (v : ReturnPayment w C x y l p s f B) (late : e 0 < x+s-3*p) :
    t < x-p := by
  have := tour.out.later
  have := o.first.next.later
  have := o.second.next.later
  have := fo.nn
  have start := h.stay eq (by omega) v late fit
  have pos := v.endpoint.least.1.1
  by_contra! bad
  apply rewindHigh h.best.toEndPair _ tour o start pos lt (by omega)
  rcases eq_or_lt_of_le bad with same|before
  · have := v.period h.best.right
    exact (fullAtHigh v fo o.low (by rw [same,o.high])).sub (by omega)
  have := h.best.right.distance v.copied.start o.second.next.hit before
  have := v.inside
  exact v.copy.sub (by omega)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Beyond (w : Line) (e : ℕ → ℤ) (i : ℕ) (d : ℤ) (u : ℕ) : Prop where
  copy : Block w w (e i) (e u) (d+1-e i)
  fit : e u+(d+1-e i) < e (u+1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i u v H : ℕ}
lemma beyondFork (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (late : d < e i+s) : Beyond w e i d u :=
  ⟨fo.common.flip.sub (by omega),by have := fo.bound; omega⟩
lemma depth_start (g : HardEnd w C) (hit : C.ends w c) :
    depth w C (c-C.len+1) b = depth w C c b := by
  have := g.pos
  have eq : spots w C (c-C.len+1-1) b = spots w C (c-1) b := by
    ext k
    rw [spot,spot]
    refine ⟨?_,fun h => ⟨by have := h.1; omega,h.2⟩⟩
    rintro ⟨lo,p⟩
    refine ⟨?_,p⟩
    by_contra! bad
    have := g.distance p hit (by omega)
    omega
  unfold depth tally
  rw [eq]
lemma Stream.kept (h : Stream w A C R S B M L e)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (hit : C.ends w c) (lo : e i < c)
    (late : c-C.len < e i+s) :
    counts w C e i ≤ counts w C e u + depth w C c (e (i+1)) := by
  have := h.best.apart _ _ (h.step i).start hit
  have := h.best.left.pos
  have cp := beforeCount h.best.toEndPair (h.step i) fo.common.flip
    (c := c-C.len+1) (by omega) (by omega) fo.bound
  rw [depth_start h.best.right hit] at cp
  unfold counts
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sharedLow (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (cd : c < d) (a : Beyond w e i d u)
    (q : Tour w A C (e u) (e (u+1)) b) : w b = 2 := by
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have cp := a.copy (c-e i) (by omega) (by omega)
  rw [show e i+(c-e i) = c by omega,show e u+(c-e i) = b by omega,low] at cp
  exact cp.symm
lemma skipOne (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (r : Slice w C A c d (e (i+1))) (a : Beyond w e i d u) (b : Beyond w e i d v)
    (pos : 0 < counts w C e v) (diff : counts w C e u = counts w C e v + 1) :
    False := by
  obtain ⟨x,q⟩ := h.positive (i := u) (by omega)
  obtain ⟨y,z⟩ := h.positive pos
  have size := (tour_tally q).symm.trans diff
  obtain ⟨t,sl⟩ := split_depth h.best.toLivePair q.back (by omega)
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have := r.next.later
  have := (r.room h.best.toEndPair.flip).1
  have hit := moveEnd a.copy r.next.hit (by omega) (by omega)
  have := sl.next.first _ (by omega) hit
  have copy : Block w w (e u) (e v) (d+1-e i) :=
    fun j lo hi => (a.copy j lo hi).symm.trans (b.copy j lo hi)
  have same := first_overlap h.best.toBestPair q z sl diff copy b.fit (by omega)
  have tail := (sl.suffix (flipStrong h.best) h.actual h.ac h.left q.out).2.2
  have := h.actual.bp
  have := h.base
  have := h.late u
  have := q.out.later
  exact forbid_step h.actual (by omega) sl.next.later (h.sharedLow p low r.next.later a q)
    (tail.flip.sub (le_max_left _ _)) same
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t x y l s k : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j u n : ℕ}
lemma Book.fullEntry (h : Book w A C R S B M L e price Q H)
    (v : Tour w A C (e i) (e (i+1)) c)
    (p : Slice w C A x y (e (i+1))) (cp : Restored w c y k) :
    c-e i ≤ k := by
  have same := (p.suffix (flipStrong h.best) h.actual h.ac h.left v.out).2.2
  apply cp.swapEnds.le (same.sub (le_max_right _ _))
  rw [show c-(c-e i) = e i by omega]
  exact h.lowTour (i := i) (tour_pos v)
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma skipTwo (v : Opening w A C c d t (e (i+1)))
    (a : Beyond w e i d u) (pos : 0 < counts w C e u)
    (two : H = counts w C e u + 2) : False := by
  obtain ⟨b,q⟩ := h.positive pos
  have low := h.sharedLow h.tourW v.low v.first.next.later a q
  have := h.level
  have := depth_step v.first
  have := depth_step v.second
  have dep := (tour_tally q).symm
  change depth w C b (e (u+1)) = counts w C e u at dep
  have same := (depth_eq h.best.toBestPair q.back v.second.piece).mp (by omega)
  have cp := h.best.toBestPair.flip.chain q.back v.second.piece same.le
  have := h.best.right.pos
  have := q.back.1.later
  have eq := cp (b-e (u+1)) (by omega) (by omega)
  rw [show e (u+1)+(b-e (u+1)) = b by omega,
      show e (i+1)+(b-e (u+1)) = t by omega,low,v.high] at eq
  omega
lemma narrow (v : Opening w A C c d t (e (i+1)))
    (a : Beyond w e i d u) (pos : 0 < counts w C e u)
    (lt : counts w C e u < H) : counts w C e u + 3 ≤ H := by
  have := v.second.next.later
  have := v.second.internal
  have self : Beyond w e i d i := ⟨fun _ _ _ => rfl,by omega⟩
  have win := h.winner h.chosen
  have ne : H ≠ counts w C e u+1 :=
    fun eq => h.skipOne h.tourW v.low v.first self a pos (win.trans eq)
  have ne' : H ≠ counts w C e u+2 := h.skipTwo v a pos
  omega
lemma shortSite (v : Opening w A C c d t (e (i+1)))
    (p : Slice w C A x y (e (i+1))) (dep : depth w C y (e (i+1)) = n)
    (lo : 2 ≤ n) (hi : n+3 ≤ H) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u + 3 ≤ H ∧
      H ≤ counts w C e u + n+1 ∧ Beyond w e i d u ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧
      x-C.len < e i+s ∧ e i+s ≤ y-C.len ∧ Restored w c y (y-e i-s) := by
  have first := v.first.next.later
  have := h.level
  have := depth_step v.first
  have := depth_step p
  have dx : d < x := by
    by_contra! bad
    have := (depth_le h.best.toBestPair v.first.piece p.span).mpr (by omega)
    omega
  obtain ⟨a,r,pos,small,fo,_,late,cp⟩ := h.site (by omega) p (by omega)
  have := h.best.right.distance v.first.next.hit p.span.1.fromA dx
  have match_ := beyondFork (d := d) fo (by omega)
  have := (h.tourW.len h.best.toEndPair).1
  have := h.fullEntry h.tourW p cp
  have := h.tourW.out.later
  have := h.kept fo p.span.1.fromA (by omega) late
  have := h.winner h.chosen
  exact ⟨a,r,pos,h.narrow v match_ pos small,by omega,match_,fo,late,by omega,cp⟩
end Roof
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma Roof.five (h : Roof w A C R S B M L e price Q H J i j c l)
    (v : Opening w A C c d t (e (i+1))) : H ≤ 5 := by
  by_contra! large
  have := h.level
  obtain ⟨x,y,_,p,lv⟩ := proper_depth h.best.toLivePair h.tourW.back
    (n := 3) (by omega) (by omega)
  obtain ⟨z,q⟩ := split_depth h.best.toLivePair p.piece (by omega)
  have := depth_step q
  obtain ⟨a,r,pa,fa,ga,ua,fo,_,late,_⟩ := h.shortSite v p lv (by omega) (by omega)
  obtain ⟨b,s,pb,fb,gb,ub,go,early,_,_⟩ :=
    h.shortSite v q (n := 2) (by omega) (by omega) (by omega)
  have ne : counts w C e a ≠ counts w C e b := by
    intro eq
    have same := (h.names a pa).trans ((congrArg Q eq).trans (h.names b pb).symm)
    have := forkUnique (h.relocate fo same (r := b) (t := i) rfl) go
    omega
  exact h.skipOne h.tourW v.low v.first ub ua pa (by omega)

theorem UpperCase.five (h : UpperCase w A C R S B M L e price Q H J) : H ≤ 5 := by
  by_cases small : H < 3
  · omega
  obtain ⟨_,_,_,_,_,_,_,p,v⟩ := h.hasOpening (by omega) 0
  exact p.five v
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
def LaterPay (w : Line) (C : Marker) (B b c d t : ℤ) : Prop :=
  ∀ x y l, t < x → ForkAt w C x y c d l → x+l < b →
    ∃ p s f, ReturnPayment w C x y l p s f B ∧ t < x-p ∧ B ≤ x+s-3*p
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y z p s l f r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Book.laterPay (h : Book w A C R S B M L e price Q H) :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H → ∀ c d t,
      Tour w A C (e i) (e (i+1)) c → Opening w A C c d t (e (i+1)) →
      LaterPay w C B (e (i+1)) c d t := by
  obtain ⟨K,_,pay⟩ := h.actual.late_payments (e 0)
  obtain ⟨N,bound⟩ := h.beyond K
  refine ⟨N,?_⟩
  intro i le eq c d t tour o x y l lt fo fit
  have := h.strict.monotone le
  have := h.base
  have := h.late i
  have := tour.out.later
  have := o.first.next.later
  have := o.second.next.later
  obtain ⟨p,s,f,v,late⟩ := pay C _ _ _ _ _ (by omega) (by omega)
    h.best.right h.best.oftenC fo
  exact ⟨p,s,f,v,h.pastHigh eq tour o lt fo fit v late,h.basic.trans late.le⟩
lemma Roof.fourth (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t)
    (third : Slice w C A t x (e (i+1))) :
    ∃ y, Slice w C A x y (e (i+1)) ∧ SameReturn w c d x y := by
  have := o.first.next.later
  have := o.second.next.later
  have lt := third.next.later
  rcases h.challenge h.tourW h.level o.first (by omega) third.piece with same|⟨z,l,fo,fit⟩
  · exact same
  obtain ⟨p,s,f,v,after_,_⟩ := pay _ _ _ lt fo fit
  have := third.next.first _ after_ v.copied.start
  have := v.endpoint.least.1.1
  omega
lemma UpperCase.notFour (h : UpperCase w A C R S B M L e price Q H J) :
    H ≠ 4 := by
  intro four
  obtain ⟨N,pay⟩ := h.laterPay
  obtain ⟨a,b,x,s,y,z,le,v,o⟩ := h.hasOpening (by omega) N
  have := v.level
  have := depth_step o.first
  have := depth_step o.second
  obtain ⟨u,t⟩ := split_depth h.best.toLivePair o.second.piece (by omega)
  obtain ⟨r,q,_⟩ := v.fourth o (pay a le v.chosen x y z v.tourW o) t
  have := depth_step t
  have := depth_step q
  have := depth_pos q.piece
  omega
lemma oneRest (act : Actual w B M) (v : ReturnPayment w C y z l p s f B)
    (fo : ForkAt w C y z c d l) (start : y-p = x)
    (past : NextEnd w C x y) (eq : SameReturn w c d x y)
    (good : B ≤ y+s-3*p) : Restored w x y (2*(y-x)-l) := by
  have old := v.copied.toNextEnd
  rw [start] at old
  have same : f = y := old.unique past
  have tie := v.noSlide fo (Or.inr (by rw [start,same]; exact eq.flip))
  have := v.inside
  have := v.fork.nn
  have := v.endpoint.least.1.1
  rw [show 2*(y-x)-l = x-(y+s-3*p) by omega]
  exact restoreBefore (t := y+s-3*p) act good
    (p := p) (by rw [sub_add_cancel]; exact v.endpoint.least.1)
    (by rw [show y+s-3*p+2*p = y-p+s by omega]; exact v.fork.low)
    (by omega) (by omega) (Or.inl (by omega))
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y z l r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Roof.fifth (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t)
    (third : Slice w C A t x (e (i+1))) (fourth : Slice w C A x y (e (i+1)))
    (same : SameReturn w c d x y) (one : depth w C y (e (i+1)) = 1) :
    ∃ z l, ForkAt w C y z c d l ∧ y+l < e (i+1) ∧
      Restored w x y (2*(y-x)-l) := by
  have := o.first.next.later
  have := o.second.next.later
  have := third.next.later
  have := fourth.next.later
  rcases h.challenge h.tourW h.level o.first (by omega) fourth.piece with
    ⟨_,p,_⟩|⟨z,l,fo,fit⟩
  · have := depth_step p
    have := depth_pos p.piece
    omega
  obtain ⟨p,s,f,v,past,good⟩ := pay _ _ _ (by omega) fo fit
  have := third.next.first _ past v.copied.start
  have := v.endpoint.least.1.1
  have exact_ : y-p = x := by
    by_contra! ne
    have := fourth.next.first _ (by omega) v.copied.start
    omega
  exact ⟨z,l,fo,fit,oneRest h.actual v fo exact_ fourth.next same good⟩
lemma fifthFork {a f u v : ℤ} (g : BestPair w A C)
    (p : Tour w A C a b c) (q : Tour w A C f u v)
    (o : Opening w A C c d t b)
    (short : LiveSpan w C A x b)
    (sz : depth w C x b = depth w C v u) (same : SameReturn w c d x y)
    (fo : ForkAt w C y z c d l) (fit : y+l < b) :
    ForkAt w A f u a b (d-a+l) := by
  have len := (depth_eq g short q.back).mp sz
  have cp := g.flip.chain short q.back len.le
  have eq := p.out.unique g q.out
  have low := fo.nn
  have up := fo.before
  have lt := p.out.later
  have := o.first.next.later
  have := o.second.internal
  have := o.same.1
  have := same.1
  have := g.right.pos
  have lift (i : ℤ) (lo : c-a ≤ i) (hi : i ≤ d-a+l) :
      w (f+i) = w (x+(i-(c-a))) := by
    have h := cp (f+i-u) (by omega) (by omega)
    rwa [show b+(f+i-u) = x+(i-(c-a)) by omega,show u+(f+i-u) = f+i by omega,eq_comm] at h
  refine ⟨q.step g.toEndPair,p.step g.toEndPair,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i lo hi
    rcases lt_or_ge i (c-a) with before|after_
    · have pr := direct_copy g q.out p.out
      exact pr _ lo (by omega)
    rw [lift i after_ hi.le]
    rcases lt_or_ge i (d-a) with early|late
    · rw [← same.2 (i-(c-a)) (by omega) (by omega),show c+(i-(c-a)) = a+i by omega]
    rw [show x+(i-(c-a)) = y+(i-(d-a)) by omega,
        fo.common (i-(d-a)) (by omega) (by omega),o.same.2 (i-(d-a)) (by omega) (by omega),
        show d+(i-(d-a)) = a+i by omega]
  · rw [lift (d-a+l) (by omega) le_rfl,show x+(d-a+l-(c-a)) = y+l by omega,fo.high]
  rw [show a+(d-a+l) = d+l by omega,← o.same.2 l low (by omega),fo.low]
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d t x y z p q l r s k : ℤ}
lemma shortSquare (g : HardEnd w C) (u : C.ends w t) (v : C.ends w x)
    (tx : t < x) (pos : x-t < y-x) (small : y-x-(x-t) < C.len)
    (cp : Tail w w x y (2*(y-x)-(x-t))) : False := by
  let gap := y-x-(x-t)
  have sq : SqAt w t gap := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    have f := cp (j-x) (by omega) (by omega)
    have h := v.same u (y+(j-x)-x) (by omega) (by omega)
    rw [show x+(j-x) = j by omega] at f
    rw [show x+(y+(j-x)-x) = y+(j-x) by omega,show t+(y+(j-x)-x) = j+gap by omega] at h
    exact f.trans h
  exact small.not_ge (g.hard t u gap sq)
lemma Both.sameRest (h : Both w A C R S B M L)
    (head : Direct w A C a c) (o : Opening w A C c d t b)
    (four : Slice w C A x y b) (same : SameReturn w c d x y) :
    Restored w c y (d-c) := by
  have len := same.1
  have cp := same.2.tail
  rw [show c+(d-c) = d by omega,show x+(d-c) = y by omega] at cp
  have full := putTail cp (o.first.span.1.fromA.same four.span.1.fromA) len le_rfl
  have := h.best.right.pos
  refine (o.exactK.swapEnds.replaceLeft full (by omega) ?_).swapEnds
  intro j _ eq _
  have := (sharpSelf four head (flipStrong h.best) h.actual h.ac h.left eq).1
  omega
lemma Both.threeEnds (h : Both w A C R S B M L)
    (head : Direct w A C a c) (o : Opening w A C c d t b)
    (third : Slice w C A t x b) (four : Slice w C A x y b)
    (same : SameReturn w c d x y)
    (late : t-C.len < d+l) (early : c+l < d)
    (xz : Restored w c x (x-d-l)) (xy : Restored w x y (2*(y-x)-l)) :
    False := by
  have len := same.1
  have len' := o.same.1
  have cy := h.sameRest head o four same
  have cx := cy.swapEnds.carry xy.copy.flip (by omega) xy.low
  have := xz.unique cx.swapEnds
  have eq : l = x-t := by omega
  rw [eq] at xy
  exact shortSquare h.best.right third.span.1.fromA third.next.hit third.next.later (by omega) (by omega) xy.copy
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma Roof.notFive (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t) (size : H = 5) : False := by
  have := h.level
  have := depth_step o.first
  have := depth_step o.second
  obtain ⟨x,third⟩ := split_depth h.best.toLivePair o.second.piece (by omega)
  obtain ⟨y,four,same⟩ := h.fourth o pay third
  have := depth_step third
  have := depth_step four
  obtain ⟨z,l,fo,fit,xy⟩ := h.fifth o pay third four same (by omega)
  obtain ⟨u,s,pos,low,large,_,a,late,_,cx⟩ :=
    h.shortSite o third (n := 2) (by omega) (by omega) (by omega)
  obtain ⟨v,q⟩ := h.positive pos
  have dep : depth w C v (e (u+1)) = counts w C e u := (tour_tally q).symm
  have shift := forkUnique a (fifthFork h.best.toBestPair h.tourW q o third.piece
    (by omega) same fo fit)
  rw [show x-e i-s = x-d-l by omega] at cx
  exact h.threeEnds h.tourW.out o third four same (by omega) fo.before cx xy

theorem UpperCase.notFive (h : UpperCase w A C R S B M L e price Q H J) :
    H ≠ 5 := by
  intro eq
  obtain ⟨N,pay⟩ := h.laterPay
  obtain ⟨a,b,x,s,y,z,le,v,o⟩ := h.hasOpening (by omega) N
  exact v.notFive o (pay a le v.chosen x y z v.tourW o) eq

theorem UpperCase.small (h : UpperCase w A C R S B M L e price Q H J) :
    H = 2 ∨ H = 3 := by
  have := h.two
  have := h.notFour
  have := h.notFive
  have := h.five
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t x y k b l s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u r n H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma appendSteps (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) x)
    (r : Slice w C A t y (e (i+1))) (dep : depth w C y (e (i+1)) = counts w C e j)
    (cp : Restored w c y k) :
    e (j+1)-e j = e (i+1)-e i-(y-c) ∧
    Restored w (e (j+1)) (e (i+1)) (e (i+1)-y+k) := by
  have first := p.out.unique h.best.toBestPair q.out
  have equal := (depth_eq h.best.toBestPair q.back r.piece).mp
    ((tour_tally q).symm.trans dep.symm)
  have old := h.changeEntry p.out q.out r cp
  have tail := h.best.toBestPair.flip.chain q.back r.piece equal.le
  have := q.back.1.later
  have := h.best.right.pos
  refine ⟨by omega,?_⟩
  rw [← equal]
  exact old.extendRight (tail.sub (by omega)) equal (by omega)
lemma uniformFork (f : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (lo : 0 < n) (hi : counts w C e u = n) (win : spanLabel e i = Q H)
    (a : counts w C e r = n) (b : counts w C e j = H) :
    ForkAt w A (e r) (e (r+1)) (e j) (e (j+1)) s :=
  h.relocate f ((h.atCount hi lo).trans (h.atCount a lo).symm)
    (win.trans (h.atCount b h.pos).symm)
lemma uniformRest (cp : Restored w (e (u+1)) (e (i+1)) k)
    (lo : 0 < n) (lt : n < H) (hi : counts w C e u = n) (win : spanLabel e i = Q H)
    (a : counts w C e r = n) (b : counts w C e j = H) :
    Restored w (e (r+1)) (e (j+1)) k := by
  have := h.winner win
  exact h.switchK (i := u) (j := i) cp (by omega)
    ((h.atCount hi lo).trans (h.atCount a lo).symm) (by omega)
lemma startHigh (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) x)
    (v : LiveSpan w C A t (e (i+1))) (dep : depth w C t (e (i+1)) = counts w C e j)
    (low : w c = 2) (high : w t = 3) :
    ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) (c-e i) := by
  have equal := (depth_eq h.best.toBestPair q.back v).mp
    ((tour_tally q).symm.trans dep.symm)
  have first := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have := p.back.1.later
  have := q.back.1.later
  have := h.best.right.pos
  have tail := h.best.toBestPair.flip.chain q.back v equal.le
  have cp := tail (x-e (j+1)) (by omega) (by omega)
  rw [show e (j+1)+(x-e (j+1)) = x by omega,
    show e (i+1)+(x-e (j+1)) = t by omega,high] at cp
  refine ⟨h.step j,h.step i,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [first]
    exact direct_copy h.best.toBestPair q.out p.out
  · rw [show e j+(c-e i) = x by omega,cp]
  rw [show e i+(c-e i) = c by omega,low]
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {a i j u H J b : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma noCold (two : H = 2) (v : Payment w A C e 1 H b s) : False := by
  obtain ⟨N,go⟩ := h.opening
  obtain ⟨r,le,eq⟩ := h.head N
  have hi := h.winner eq
  obtain ⟨c,q⟩ := h.positive (i := r) (by omega)
  have dep : depth w C c (e (r+1)) = H := (tour_tally q).symm.trans hi
  obtain ⟨d,sl⟩ := split_depth h.best.toLivePair q.back (by omega)
  have := depth_step sl
  obtain ⟨pos,cp,t,_,fo⟩ := h.charge v q.out hi sl.piece (by omega) (by omega)
  have live := h.settledTop.positiveChoice (i := t) (j := r) (by omega) pos fo
  have := h.afterEntry live q fo
  obtain ⟨z,p⟩ := go r le eq c d _ q sl cp (by omega)
  have := depth_step p.second
  have := depth_pos p.second.piece
  omega
lemma noDW (two : H = 2) (v : Pair (spanLabel e) (Q 1) (Q H)) : False := by
  have short := h.order (show 0 < 1 by omega) (show 1 < H by omega) h.valid
  obtain ⟨_,_,path⟩ := h.after_short short v
  obtain ⟨a,l,_,u⟩ := path 0
  exact h.noCold two (b := counts w C e (a+3)) (s := l)
    ⟨a,a+2,a+3,h.identifies (by omega) (by have := h.valid; omega) u.begin_,
      h.winner u.two,rfl,u.fork,u.restore⟩
lemma noDN (two : H = 2) (v : Pair (spanLabel e) (Q 1) (Q (cap w C S))) :
    False := by
  have hi := h.high
  have short := h.order (show 0 < 1 by omega) (show 1 < H by omega) h.valid
  have long := h.order h.pos hi le_rfl
  have self : J < Q 1 := by
    obtain ⟨a,_,x⟩ := h.peak.live 0
    obtain ⟨j,_,y⟩ := h.realize (n := 1) (by omega) (by omega) 0
    rw [← x,← h.atCount y (by omega)]
    exact h.self_short (h.isSelf h.peak x) (by omega)
  have pat : Pattern (Q 1) (Q H) J (Q (cap w C S)) :=
    ⟨short.ne,self.ne',(short.trans long).ne,h.short_self,long⟩
  have start : Often (spanLabel e) (six (Q 1) (Q H) J (Q (cap w C S)) 5) 2 := by
    apply (often_pair v).change
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> rfl
  obtain ⟨z,a,l,p,pre⟩ := h.sixBreak pat (Or.inr rfl) start
  have x : spanLabel e a = Q 1 := (p.copy 0 (by omega)).trans (pre 0 (by omega))
  have y : spanLabel e (a+12) = Q H := (p.copy 12 (by omega)).trans (pre 12 (by omega))
  exact h.noCold two (b := counts w C e (a+18)) (s := l)
    ⟨a,a+12,a+18,h.identifies (by omega) (by omega) x,h.winner y,rfl,p.fork,p.rest⟩
end UpperCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i t k H J : ℕ}
lemma Book.lastFresh (h : Book w A C R S B M L e price Q H)
    (live : Often (spanLabel e) y (t+2)) (cheap : Cheapest (spanLabel e) price y (t+1))
    (now : y t = Q k) (pos : 0 < k) (le : k ≤ cap w C S)
    (absent : ∀ j, j < t → y j ≠ y t) (ne : y (t+1) ≠ Q H) :
    ∃ n, k < n ∧ n ≤ cap w C S ∧ y (t+1) = Q n := by
  obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.width
  have := v.positive
  have := v.tag
  have tag : q = 1 ∧ r = 1 := by
    by_contra! bad
    have eq := v.copies h.literal (k := t-q) (by omega) (by omega)
    rw [show t-q+q = t by omega] at eq
    exact absent _ (by omega) eq
  obtain ⟨rfl,rfl⟩ := tag
  have start := h.identifies pos le ((v.agree t (by omega)).trans now)
  have back : a+(t+1)-1 = a+t := by omega
  have rise := h.partial_target v.win (by rw [back,start]; exact pos)
  rw [back,start] at rise
  exact ⟨_,rise,h.count_bound _,(v.agree _ le_rfl).symm.trans (h.names _ (pos.trans rise))⟩
lemma UpperCase.fromD (h : UpperCase w A C R S B M L e price Q H J) (two : H = 2)
    (live : Often (spanLabel e) y (t+2)) (cheap : Cheapest (spanLabel e) price y (t+1))
    (now : y t = Q 1) (absent : ∀ j, j < t → y j ≠ y t) :
    ∃ k, H < k ∧ k < cap w C S ∧ y (t+1) = Q k := by
  have pair := live.pair (i := t) (by omega)
  rw [now] at pair
  have ne : y (t+1) ≠ Q H := by
    intro eq
    rw [eq] at pair
    exact h.noDW two pair
  obtain ⟨k,gt,le,hit⟩ := h.lastFresh live cheap now (by omega)
    (by have := h.valid; omega) absent ne
  have mid : k ≠ H := by
    intro eq
    rw [eq] at hit
    exact ne hit
  have lt : k ≠ cap w C S := by
    intro eq
    rw [hit,eq] at pair
    exact h.noDN two pair
  exact ⟨k,by omega,by omega,hit⟩
end Alternating


end OMA.CurlingR3H2R1H2
