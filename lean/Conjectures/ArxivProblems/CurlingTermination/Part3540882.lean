import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540881
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354088, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H3
section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
lemma predecessor (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R) :
    ∃ j, Twins w C A j i := by
  obtain ⟨n,fixed⟩ := stable_choices (fun j => Past2 w C A j i) (cap w C S)
  obtain ⟨e,r,_⟩ := initial_stream h
  obtain ⟨t,u,lo,p⟩ := run_exists h pos le (max n (e 0+1))
  obtain ⟨x,s⟩ := p.left
  obtain ⟨j,y,_,_,_,q⟩ := r.locate s.toChange.toUntilEnd (N := 0) (by omega)
  have v : BlockRun w C A (e j) t (Alternating.tally w C (e j) x) :=
    ⟨y,x,q,s,rfl⟩
  have := p.lt
  exact ⟨_,twins_of_freq h.flip (fixed _ (v.bound h.flip) u (by omega)
    ⟨t,⟨e j,trivial,v⟩,p⟩)⟩
lemma follows (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h (by omega : 0 < i) le
  exact (q.extend h.flip best big).last
lemma inverse_crown (h : Layout w A C R S B M L e x) :
    OftenBits x (inv (crown (cap w C S))) (cap w C S) := by
  intro n
  obtain ⟨k,lo,s⟩ := h.reverse.maximum n
  refine ⟨k,lo,?_⟩
  intro j le
  have f := congrArg Bool.not (s _ le)
  simpa [inv] using f
lemma meet_top (h : Layout w A C R S B M L e x)
    (p : MatchBits x (a+1) (crown (cap w A R)) (cap w A R))
    (q : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S))
    (lo : a ≤ b) (hi : b+1 ≤ a+1+cap w A R) : b = a+cap w A R := by
  have zero := h.cap_two
  have bit := inv_false.mp (q.head (k := b+1) le_rfl (by omega))
  by_contra ne
  rw [p.head (by omega) (by omega)] at bit
  contradiction
lemma inv_rigid (h : Rigid x k) : Rigid (inv x) k := by
  have eq (a b : ℕ) (e : inv x a = inv x b) : x a = x b := by
    simpa [inv] using congrArg Bool.not e
  exact ⟨fun e => h.mixed (eq _ _ e),
    fun i l cp => h.border i l (fun j r => eq _ _ (cp j r)),
    fun i l a cp => h.square i l a (fun j r => eq _ _ (cp j r))⟩

theorem adjacent (h : Both w A C R S B M L) :
    Twins w A C (cap w A R) (cap w C S) ∨ Twins w C A (cap w C S) (cap w A R) := by
  obtain ⟨e,x,s⟩ := layout h
  by_contra! bad
  obtain ⟨n,none⟩ := not_forall.mp bad.1
  obtain ⟨m,none'⟩ := not_forall.mp bad.2
  obtain ⟨z,late⟩ := s.beyond (max n m)
  have ha := h.flip.cap_two
  have hc := h.cap_two
  obtain ⟨a,b,la,lb,p,q,ab,ba⟩ := s.meet h.best h.actual s.maximum (inverse_crown s)
    (crown_rigid (by omega)) (inv_rigid (crown_rigid (by omega))) (z+1)
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have r : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S) := by
        intro j le
        simpa [inv] using congrArg Bool.not (q j le)
      have pc := s.read (s.full p)
      have rc := s.reverse.read (s.reverse.full r)
      rcases le_total a b with le|le
      · have eq := meet_top s p r le ba
        subst b
        exact none ⟨_,_,_,(le_max_left _ _).trans (late.trans
          (s.strict.monotone (show z ≤ a by omega))),pc,rc⟩
      have eq := meet_top s.reverse r (by rw [inv_inv]; exact p) le ab
      subst a
      exact none' ⟨_,_,_,(le_max_right _ _).trans (late.trans
        (s.strict.monotone (show z ≤ b by omega))),rc,pc⟩
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
def RunAt (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n : ℕ) : Prop :=
  ∃ c, LiveSpan w A C (e i) c ∧ depth w A (e i) c = n+1
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {i j k n m t : ℕ}
lemma RunAt.unique (x : RunAt w A C e i n) (y : RunAt w A C e i m) : n = m := by
  obtain ⟨c,u,h⟩ := x
  obtain ⟨d,v,k⟩ := y
  have eq := u.1.toNextEnd.unique v.1.toNextEnd
  subst d
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run (i : ℕ) : ∃ n, RunAt w A C e i n := by
  obtain ⟨c,q⟩ := h.best.oftenC.next (e i)
  have u : LiveSpan w A C (e i) c :=
    h.ready.ac ((h.late i).trans q.later.le) ⟨q,(h.step i).start⟩
  have := depth_pos u
  exact ⟨depth w A (e i) c - 1,c,u,by omega⟩
lemma run_zero : RunAt w A C e i 0 ↔ 0 < counts w C e i := by
  constructor
  · rintro ⟨c,u,eq⟩
    by_contra! bad
    obtain ⟨d,s⟩ := h.zero (i := i) (by omega)
    have : d = c := s.span.1.toNextEnd.unique u.1.toNextEnd
    subst d
    have := depth_pos s.piece
    have := depth_step s
    omega
  intro positive
  obtain ⟨c,v⟩ := h.positive positive
  exact ⟨c,v.out.span,depth_one v.out h.best.toEndPair.flip⟩
lemma run_step : RunAt w A C e i (n+1) ↔
    counts w C e i = 0 ∧ RunAt w A C e (i+1) n := by
  constructor
  · intro p
    have z : counts w C e i = 0 := by
      by_contra! bad
      have := p.unique (h.run_zero.mpr (by omega))
      omega
    obtain ⟨c,s⟩ := h.zero z
    obtain ⟨d,u,eq⟩ := p
    have : d = c := u.1.toNextEnd.unique s.span.1.toNextEnd
    subst d
    have := depth_step s
    exact ⟨z,c,s.piece,by omega⟩
  rintro ⟨z,d,u,eq⟩
  obtain ⟨c,s⟩ := h.zero z
  have : d = c := u.1.toNextEnd.unique s.piece.1.toNextEnd
  subst d
  have := depth_step s
  exact ⟨c,s.span,by omega⟩
lemma run_tail (p : RunAt w A C e i n) (le : k ≤ n) :
    RunAt w A C e (i+k) (n-k) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    have v := ih (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at v
    exact (h.run_step.mp v).2
lemma run_full (allSelf : ∀ j, j < n → counts w C e (i+j) = 0)
    (end_ : RunAt w A C e (i+n) m) : RunAt w A C e i (m+n) := by
  induction n generalizing m with
  | zero => exact end_
  | succ n ih =>
    have v := (h.run_step (i := i+n) (n := m)).mpr ⟨allSelf n (by omega),end_⟩
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (fun j hj => allSelf j (by omega)) v
lemma run_label (x : RunAt w A C e i (n+1)) (y : RunAt w A C e j (n+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s⟩ := h.zero (h.run_step.mp x).1
  obtain ⟨d,v⟩ := h.zero (h.run_step.mp y).1
  obtain ⟨a,p,dp⟩ := x
  obtain ⟨b,q,dq⟩ := y
  have : a = c := p.1.toNextEnd.unique s.span.1.toNextEnd
  subst a
  have : b = d := q.1.toNextEnd.unique v.span.1.toNextEnd
  subst b
  have := depth_step s
  have := depth_step v
  have front := (depth_eq h.best.toBestPair.flip s.span v.span).mp (by omega)
  have back := (depth_eq h.best.toBestPair.flip s.piece v.piece).mp (by omega)
  unfold spanLabel
  omega
lemma run_again (p : RunAt w A C e i n) (N : ℕ) :
    ∃ j, N ≤ j ∧ RunAt w A C e j n := by
  obtain ⟨c,u,dep⟩ := p
  obtain ⟨d,late,cp⟩ := u.2 (e N+(c-e i))
  have v := u.1.transfer h.best.toEndPair cp
  obtain ⟨j,le,eq⟩ := h.locateA (i := N) v.fromA (by omega)
  have := u.1.later
  have := h.late N
  have s := h.ready.ac (by omega) v
  rw [← eq] at s
  exact ⟨j,le,d,s,((depth_eq h.best.toBestPair.flip s u).mpr (by omega)).trans dep⟩
lemma repeat_self (z : ∀ j, j < n → counts w C e (i+j) = 0) :
    Often (spanLabel e) (fun j => spanLabel e (i+j)) n := by
  obtain ⟨m,end_⟩ := h.run (i+n)
  have x := h.run_full z end_
  intro N
  obtain ⟨a,le,y⟩ := h.run_again x N
  refine ⟨a,le,?_⟩
  intro j lt
  have u := h.run_tail y (k := j) (by omega)
  have v := h.run_tail x (k := j) (by omega)
  rw [show m+n-j = m+n-j-1+1 by omega] at u v
  exact h.run_label u v
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t u : ℤ} {i j k m n z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run_count (p : BlockRun w C A (e i) t m) : counts w C e i = m := by
  obtain ⟨c,d,v,_,eq⟩ := p
  have stop := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  unfold counts
  rwa [stop]
lemma run_span (p : BlockRun w C A (e i) t m) (q : BlockRun w A C t u n) :
    e (i+n) = u ∧ ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨a,b,v,first_,_⟩ := p
  obtain ⟨x,y,s,last,len⟩ := q
  have atB := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  have eq := first_.toNextEnd.unique s.out.toNextEnd
  subst x
  subst b
  have le := tour_inside s last
  obtain ⟨j,lo,atJ⟩ := h.locateA last.fromA le
  have self (k : ℕ) (lk : i+1 ≤ k) (kj : k < j) : counts w C e k = 0 := by
    by_contra! bad
    obtain ⟨d,r⟩ := h.positive (i := k) (by omega)
    have sub := h.strict.monotone lk
    have high := h.strict kj
    have step := r.out.later
    have before := s.back.1.first _ (by omega) r.out.hit
    have := last.later
    exact r.out.empty u (by omega) (by omega) last.fromA
  have run : RunAt w A C e (i+1) (n-1) := by
    rw [tour_tally s] at len
    exact ⟨y,s.back,by have := depth_pos s.back; omega⟩
  have tail : RunAt w A C e j 0 := by
    unfold RunAt
    rw [atJ]
    exact ⟨y,last.span,depth_one last h.best.toEndPair.flip⟩
  have r := h.run_full (i := i+1) (n := j-(i+1)) (m := 0)
    (fun k lk => self _ (by omega) (by omega))
    (by rwa [show i+1+(j-(i+1)) = j by omega])
  have unique := run.unique r
  have := tour_pos s
  have sj : i+n = j := by omega
  rw [sj]
  exact ⟨atJ,fun r l k => self _ (by omega) (by omega)⟩
lemma read_three (p : Three w C A m n z) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = m ∧ counts w C e (i+n) = z ∧
      ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨t,u,a,b,lo,v,r,s⟩ := p (e N)
  obtain ⟨i,hi,eq⟩ := h.locateA v.begins lo
  subst t
  obtain ⟨atA,zero⟩ := h.run_span v r
  subst a
  exact ⟨i,hi,h.run_count v,h.run_count s,zero⟩
end Stream

lemma three_top (h : Both w A C R S B M L) (sw : Switches w A C)
    (best : Preferred w C A (cap w C S) z) (zp : 2 ≤ z) (hi : z < cap w C S) :
    Three w C A (cap w C S) (cap w A R) z := by
  obtain ⟨i,r⟩ := preferred_exists h
  have one := (r.one_iff h).mpr sw
  subst i
  have big := h.flip.cap_two
  have hc := h.cap_two
  rcases adjacent h with p|p
  · have q := follows h best big le_rfl
    have e := (p.extend h r hc).unique_descent (q.extend h r zp) h (by omega) hc (by omega) zp
    omega
  exact p.extend h.flip best big
end Alternating

namespace Alternating
open F1Rows F3Trace
def segment (D : Marker) (e : ℕ → ℤ) (i n : ℕ) : Marker :=
  ⟨e (i+n),e (i+n)-e i+D.len⟩
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t : ℤ} {i j k m n r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma interval_length (i n : ℕ) : e (i+n)-e i ≤ ↑n*(2*B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (h.bounds (h.step (i+n)) (h.late _)).2
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    omega
lemma live_segment (D : Marker) (n : ℕ) :
    ∃ N, ∀ i, N ≤ i → (segment D e i n).recurs w := by
  obtain ⟨m,supply⟩ := h.actual.recurrent_tail (↑n*(2*B)+D.len)
  obtain ⟨N,l⟩ := h.beyond m
  refine ⟨N,?_⟩
  intro i lo
  have := h.interval_length i n
  exact supply (e (i+n)) (l.trans (h.strict.monotone (by omega)))
    (e (i+n)-e i+D.len) (by omega)
lemma segment_step (span : A.len ≤ D.len) (cp : (segment D e i n).ends w t) (lt : r < n) :
    ReturnTo w A (t-(e (i+n)-e (i+r))) (t-(e (i+n)-e (i+(r+1)))) := by
  have lo := h.strict.monotone (show i ≤ i+r by omega)
  have hi := h.strict.monotone (show i+r+1 ≤ i+n by omega)
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at cp
  have sub := cp.back (k := e (i+n)-e (i+r+1)) (by omega)
  rw [show e (i+n)-(e (i+n)-e (i+r+1)) = e (i+r+1) by omega] at sub
  have turn := returnCopy (h.step (i+r)) (sub.sub (by omega))
  rw [show t-(e (i+n)-e (i+r+1))-(e (i+r+1)-e (i+r)) = t-(e (i+n)-e (i+r)) by omega,
    Nat.add_assoc i r 1] at turn
  exact turn

theorem read_segment (span : A.len ≤ D.len) (start : D.ends w (e i))
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ e j = t-(e (i+n)-e i) ∧ D.ends w (e j) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  have le := h.strict.monotone (show i ≤ i+n by omega)
  have len := h.best.left.pos
  have first_ := cp
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at first_
  change e 1+(e (i+n)-e i+D.len) ≤ t at late
  have mark := start.copy first_ (by omega) le
  have hit := (h.step i).start.copy first_ (by omega) le
  obtain ⟨j,lo,eq⟩ := h.locateA hit (i := 1) (by omega)
  have match_ (k : ℕ) (small : k ≤ n) :
      e (j+k) = t-(e (i+n)-e (i+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have u := (h.step (j+k)).toNextEnd
      rw [ih (by omega)] at u
      exact u.unique (h.segment_step span cp small).toNextEnd
  refine ⟨j,by omega,by simpa using match_ n le_rfl,eq,by rwa [eq],?_⟩
  intro r hi
  have back := match_ r hi.le
  have next := match_ (r+1) hi
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  apply h.count_unique
  unfold spanLabel
  omega
end Stream
end Alternating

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
open F1Rows F1Rows.Projection F3Trace CurlingWords

structure Twin (w : Line) (A C : Marker) (a b x y c d z β : ℤ) : Prop where
  long : Tour w A C a b c
  self : Slice w C A c d b
  back : Direct w C A d b
  short : Tour w A C x y z
  last : Direct w C A z y
  fo : ForkAt w A x y a b β
  lo : d-C.len < a+β
  hi : a+β < d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J : ℕ}
lemma singleton_depth (u : LiveSpan w C A d b) (g : BestPair w A C)
    (one : depth w C d b = 1) : Direct w C A d b := by
  refine ⟨⟨u.1,?_⟩,u.2⟩
  intro t lo hi hit
  have r := span_inside u lo.le hi hit
  have pos := depth_pos r
  have le := (depth_le g r u).mpr (by omega)
  have := (depth_eq g r u).mp (by omega)
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q 2)
include h
lemma twin (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q 2) (Q 1) i β) :
    ∃ c d z, Twin w A C (e (i+2)) (e (i+3)) (e (i+3)) (e (i+4)) c d z β := by
  have src := h.winner u.two
  have small := h.valid
  have tgt := h.identifies (n := 1) (by omega) (by omega) u.next
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨z,f⟩ := h.positive (i := i+3) (by omega)
  have dep : depth w C c (e (i+2+1)) = 2 := (tour_tally v).symm.trans src
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair v.back dep.ge
  have one : depth w C d (e (i+2+1)) = 1 := by have := depth_step r; omega
  have old : Direct w C A d (e (i+3)) := singleton_depth r.piece h.best.toBestPair one
  have high : e (i+2)+β < d := by
    by_contra! bad
    have := h.later_split v old r.next.later.le u.fork bad
    omega
  exact ⟨c,d,z,v,r,old,f,singleton_exit f tgt,u.fork,(h.last_lag g u old).1,high⟩
end Book

namespace Twin
variable (u : Twin w A C a b x y c d z β)
include u
lemma sizes (g : BestPair w A C) :
    c-a = z-x ∧ b-d = y-z ∧ 0 < d-c ∧ d-c < β ∧ c < a+β := by
  have := u.long.out.unique g u.short.out
  have := u.back.unique g.flip u.last
  have := (u.long.len g.toEndPair).1
  have := (u.self.room g.toEndPair.flip).1
  have := u.self.next.later
  have := u.lo
  omega
end Twin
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
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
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
open CurlingWords

structure Moves (b y : Seq) (n W D t : ℕ) : Prop where
  self : ∀ k, k < n → 1 ≤ t → y (t-1) = b k → y t = b (k+1)
  last : 1 ≤ t → y (t-1) = b n → y t = W
  jw : 2 ≤ t → y (t-2) = b n → y (t-1) = W → y t = W
  dw : 2 ≤ t → y (t-2) = D → y (t-1) = W → y t = W
  wd : 2 ≤ t → y (t-2) = W → y (t-1) = D → y t = W
  jww : 3 ≤ t → y (t-3) = b n → y (t-2) = W → y (t-1) = W → y t = D
  dww : 3 ≤ t → y (t-3) = D → y (t-2) = W → y (t-1) = W → y t = b 0
end CurlingWheel

namespace F1
namespace FourReturns
open EventWidth

inductive Token
  | W | D | N | J
  deriving DecidableEq
open Token
instance : Fintype Token := ⟨{W, D, N, J}, by intro t; cases t <;> simp⟩
variable {x : ℕ → Token} {a b k m q s t cut : ℕ}

structure MatchAt (x : ℕ → Token) (s m : ℕ) : Prop where
  pos : 0 < m
  mid : x (s+m) = W
  shift : ∀ i, 0 < i → i < 2*m → x (s+i) = x (s+i+m)
lemma MatchAt.copy (r : MatchAt x s m) (i : ℕ) (hi : 0 < i) (end_ : i < 2*m) :
    x (s+i) = x (s+m+i) := by
  rw [show s+m+i = s+i+m by omega]
  exact r.shift i hi end_
lemma MatchAt.collision (r : MatchAt x s m) (h : MatchAt x s q)
    (ban : NoCube x 0) (lt : m < q) (different : x (s+3*m) ≠ W) : False := by
  have pos := r.pos
  by_cases le : q ≤ 2*m
  · apply different
    have last := h.copy (3*m-q) (by omega) (by omega)
    rw [show s+q+(3*m-q) = s+3*m by omega] at last
    rw [← last]
    by_cases eq : q = 2*m
    · rw [show 3*m-q = m by omega]
      exact r.mid
    have left := r.copy (2*m-q) (by omega) (by omega)
    have right := h.copy (2*m-q) (by omega) (by omega)
    rw [show s+m+(2*m-q) = s+(3*m-q) by omega] at left
    rw [show s+q+(2*m-q) = s+m+m by omega] at right
    exact left.symm.trans (right.trans ((r.shift m pos (by omega)).symm.trans r.mid))
  · apply ban (s+q) (by omega) m pos
    intro i hi
    have right := h.copy (i+m) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at right
    by_cases zero : i = 0
    · subst i
      simp only [Nat.add_zero] at right ⊢
      exact h.mid.trans (r.mid.symm.trans right)
    exact (h.copy i (by omega) (by omega)).symm.trans
      ((r.shift i (by omega) hi).trans right)
lemma MatchAt.transfer (r : MatchAt x s m) (end_ : a = s+3*m)
    (fits : 3*m ≤ k) (hb : k ≤ b) (same : PastEq x a b k) :
    MatchAt x (b-3*m) m ∧ x (b-3*m) = x s := by
  have pos := r.pos
  have tr (i : ℕ) (hi : i < 3*m) : x (b-3*m+i) = x (s+i) := by
    have e := same (3*m-i-1) (by omega)
    rw [show a-(3*m-i-1+1) = s+i by omega,
        show b-(3*m-i-1+1) = b-3*m+i by omega] at e
    exact e.symm
  refine ⟨⟨pos,(tr m (by omega)).trans r.mid,?_⟩,by simpa using tr 0 (by omega)⟩
  intro i ip ih
  rw [Nat.add_assoc (b-3*m) i m,tr i (by omega),tr (i+m) (by omega),
    ← Nat.add_assoc s i m]
  exact r.shift i ip ih

structure Data (x : ℕ → Token) (cut : ℕ) : Prop where
  ban : NoCube x 0
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  needJ : ∀ t ≥ cut, x t = J → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = N
  needD : ∀ t ≥ cut, x t = D → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = J
  forceJ : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = N → x (s+3*m) = J
  forbidW : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = J → x (s+3*m) ≠ W
def Paid (x : ℕ → Token) (t : ℕ) : Prop := x t = J ∨ x t = D
def Bill (x : ℕ → Token) (t c : ℕ) : Prop :=
  ∃ s m, t = s+3*m ∧ MatchAt x s m ∧
    ((x t = J ∧ x s = N ∧ c = s-1) ∨ (x t = D ∧ x s = J ∧ c = s))
lemma Data.pay (h : Data x cut) (ht : cut ≤ t) (p : Paid x t) :
    ∃ c, Bill x t c := by
  rcases p with e|e
  · obtain ⟨u,v,eq,r,src⟩ := h.needJ t ht e
    exact ⟨u-1,u,v,eq,r,Or.inl ⟨e,src,rfl⟩⟩
  · obtain ⟨u,v,eq,r,src⟩ := h.needD t ht e
    exact ⟨u,u,v,eq,r,Or.inr ⟨e,src,rfl⟩⟩
lemma Bill.back {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    c ≤ t ∧ Paid x c := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,rfl⟩|⟨_,src,rfl⟩
  · exact ⟨by omega,Or.inr ((h.pair u).mp src).2⟩
  · exact ⟨by omega,Or.inl src⟩
lemma Bill.raw {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    ∃ u v, t = u+3*v ∧ MatchAt x u v ∧ x t ≠ W ∧
      u = (if x c = D then c+1 else c) := by
  obtain ⟨u,v,e,r,either⟩ := p
  refine ⟨u,v,e,r,?_⟩
  rcases either with ⟨ans,src,rfl⟩|⟨ans,src,rfl⟩
  · obtain ⟨pos,prev⟩ := (h.pair u).mp src
    rw [ite_eq_left prev]
    exact ⟨by simp [ans],by omega⟩
  · simp [src,ans]
lemma Bill.unique {c : ℕ} (p : Bill x a c) (r : Bill x b c)
    (h : Data x cut) : a = b := by
  obtain ⟨u,v,ea,f,da,eu⟩ := p.raw h
  obtain ⟨y,z,eb,g,db,ey⟩ := r.raw h
  have same := eu.trans ey.symm
  rw [← same] at g eb
  rw [ea] at da
  rw [eb] at db
  rcases lt_trichotomy v z with lt|eq|lt
  · exact (f.collision g h.ban lt da).elim
  · omega
  · exact (g.collision f h.ban lt db).elim
lemma Bill.toJ {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = J) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b = J := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,ec⟩|⟨ans,_,_⟩
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forceJ (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final
  · simp [ans] at eq
lemma Bill.notW {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = D) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b ≠ W := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨ans,_,_⟩|⟨_,src,ec⟩
  · simp [ans] at eq
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forbidW (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final

theorem impossible (h : Data x cut) : False := by
  classical
  have one (t : ℕ) (lower : cut ≤ t) (hit : Paid x t) :
      ∃ c, Bill x t c := by
    exact h.pay lower hit
  choose! f bill using one
  have free : NoCube x cut := fun a _ => h.ban a (Nat.zero_le a)
  apply EventWidth.paid (f := f) free (Paid x)
  · intro t ht pt
    exact (bill t ht pt).back h
  · intro a ha b hb pa pb eq
    have left := bill a ha pa
    rw [eq] at left
    exact left.unique (bill b hb pb) h
  · intro d
    refine ⟨d+1,?_⟩
    intro a b ha hb sa sb same
    have aj (e : x a = J) : x b = J :=
      (bill a (by omega) (Or.inl e)).toJ h e (sa (Or.inl e)) hb same
    have bj (e : x b = J) : x a = J :=
      (bill b (by omega) (Or.inl e)).toJ h e (sb (Or.inl e)) ha same.symm
    have ad (e : x a = D) : x b ≠ W :=
      (bill a (by omega) (Or.inr e)).notW h e (sa (Or.inr e)) hb same
    have bd (e : x b = D) : x a ≠ W :=
      (bill b (by omega) (Or.inr e)).notW h e (sb (Or.inr e)) ha same.symm
    have prev : x (a-1) = x (b-1) := same 0 (by omega)
    have paired : x a = N ↔ x b = N := by
      rw [h.pair a,h.pair b,prev]
      exact ⟨fun e => ⟨by omega,e.2⟩,fun e => ⟨by omega,e.2⟩⟩
    cases ea : x a <;> cases eb : x b <;> simp [ea,eb] at aj bj ad bd paired ⊢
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

structure Shape (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → F1.FourReturns.Token) (δ : ℤ)
    : Prop extends Coding w A e x where
  existsW : ∃ i, x i = W
  existsD : ∃ i, x i = D
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  starts : ∀ i, x i ≠ J → w (e i) = 2
  jump : ∀ i, x i = J → w (e i) = 3
  early : ∀ i, x i = W → δ+A.len ≤ e (i+1)-e i
  dw : ∀ i j, x i = D → x j = W →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ
  nd : ∀ i j, x i = N → x j = D →
    ∃ s, ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
  order : ∀ i j, Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j) → count (x j) ≤ count (x i)
  fullW : ∀ i j, x i = N → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j)
  partW : ∀ i j, x i = J → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ)
  extraD : ∀ i j, 1 < count (x i) → x j = D →
    ∃ k, e (j+1)-e j < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
  extraW : ∀ i j, x i = D → x j = W →
    ∃ k, e (j+1)-e j-δ < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → F1.FourReturns.Token}
  {i j n q r u cut : ℕ} {B M δ l s p f : ℤ}
lemma matchTrail (m : MatchAt x u q) : Trail x u q := by
  intro i il ih
  have cp := m.shift (i-u) (by omega) (by omega)
  rwa [show u+(i-u) = i by omega] at cp
lemma matchFrom (h : Shape w A e x δ) (v : Window w A e n l p s f B q r)
    (full : r = 0) (atU : n = u+3*q) (mid : x (n-q) = W) : MatchAt x u q := by
  have path := v.trail h.toCoding full atU.symm
  have pos := v.pos
  refine ⟨pos, ?_, ?_⟩
  · rw [path _ (by omega) (by omega), show u+q+q = n-q by omega]
    exact mid
  intro k kl kh
  exact path _ (by omega) (by omega)
namespace Shape
variable (h : Shape w A e x δ)
include h
lemma sourceJ (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j)) :
    x j = W ∧ x i = N := by
  have ne := h.extended cp le_rfl
  have order := h.order i j cp.copy
  have nD : x j ≠ D := by
    intro eq
    have big : 1 < count (x i) := by
      rw [eq] at order ne
      cases he : x i <;> simp [he, count] at order ne ⊢
    obtain ⟨k, gt, m, low⟩ := h.extraD i j big eq
    exact cp.maximal k gt m low
  have nj : x j ≠ J := by
    intro eq
    have hi := h.jump j eq
    have lo := cp.low
    rw [show e (j+1)-(e (j+1)-e j) = e j by omega] at lo
    omega
  cases ei : x i <;> cases ej : x j <;> simp [ei, ej, count] at ne order nD nj ⊢
lemma comparatorD (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (di : x i = D) : x j = W ∧ s = δ := by
  cases ej : x j with
  | W => exact ⟨rfl, forkUnique fork (h.dw i j di ej)⟩
  | D => exact (h.different fork (di.trans ej.symm)).elim
  | N =>
    obtain ⟨t, flip⟩ := h.nd j i ej di
    exact (forkOpposite fork flip).elim
  | J =>
    have flip := h.forkZero (h.jump j ej) (h.starts i (by simp [di]))
    exact (forkOpposite fork flip).elim
lemma sourceD (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ))
    (wj : x j = W) (pos : 0 < δ) : x i = J := by
  cases ei : x i with
  | W => exact (h.extended cp (by omega) (ei.trans wj.symm)).elim
  | D =>
    obtain ⟨k,gt,m,low⟩ := h.extraW i j ei wj
    exact (cp.maximal k gt m low).elim
  | N =>
    have lo := h.starts j (by simp [wj])
    exact (cp.maximal _ (by omega) (h.fullW i j ei wj)
      (by rwa [show e (j+1)-(e (j+1)-e j) = e j by omega])).elim
  | J => rfl
lemma needJ (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (jn : x n = J) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = N := by
  obtain ⟨k,wk⟩ := h.existsW
  have hi := h.jump n jn
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k 0
    (h.forkZero hi (h.starts k (by simp [wk])))
  have less : x (n-q) ≠ J := fun eq => h.different v.fork (jn.trans eq.symm)
  have zero := forkUnique v.fork (h.forkZero hi (h.starts _ less))
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have := v.pay.copied.span h.hard
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [zero, sub_zero] at cp
  obtain ⟨mid, src⟩ := h.sourceJ cp
  exact ⟨_, _, start, matchFrom h v all start mid, src⟩
lemma needD (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (dn : x n = D) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = J := by
  obtain ⟨k,wk⟩ := h.existsW
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k δ (h.dw n k dn wk)
  obtain ⟨mid, eq⟩ := h.comparatorD v.fork dn
  have pos : 0 < δ := by
    have nn := v.fork.nn
    have hi := v.fork.high
    have lo := h.starts n (by simp [dn])
    by_contra! bad
    rw [show s = 0 by omega, add_zero, lo] at hi
    omega
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have small := h.early _ mid
    rw [v.back, ← v.next] at small
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [eq] at cp
  exact ⟨_, _, start, matchFrom h v all start mid, h.sourceD cp mid pos⟩
lemma forceJ (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (nu : x u = N) : x (u+3*q) = J := by
  have cp := h.fullW _ _ nu m.mid
  have enough := fitsOfLow act cp (by have := (h.step (u+q)).later; omega)
    (by rw [show e (u+q+1)-(e (u+q+1)-e (u+q)) = e (u+q) by omega]
        exact h.starts _ (by simp [m.mid]))
  have high := h.force act good (s := 0) (by omega) m.pos (matchTrail m)
    (by rwa [sub_zero]) (by intro i lo hi; omega) (by rwa [sub_zero])
  by_contra bad
  rw [add_zero, h.starts _ bad] at high
  omega
lemma forbidW (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (ju : x u = J) : x (u+3*q) ≠ W := by
  intro endW
  have cp := h.partW _ _ ju m.mid
  obtain ⟨i, di⟩ := h.existsD
  have fork := h.dw i _ di m.mid
  have lo := fork.low
  have nn := fork.nn
  have enough := fitsOfLow act cp (by have := fork.before; omega)
    (by rwa [show e (u+q+1)-(e (u+q+1)-e (u+q)-δ) = e (u+q)+δ by omega])
  have pos := m.pos
  have midW : x (u+2*q) = W := by
    have eq := m.shift q pos (by omega)
    rw [show u+q+q = u+2*q by omega, m.mid] at eq
    exact eq.symm
  have shift := ((h.code (u+2*q) (u+3*q)).mp (midW.trans endW.symm)).2
  have high := h.force act good (s := δ) (by omega) pos (matchTrail m) cp
    (by intro k kl kh; exact shift k kl (by have := (h.dw i _ di midW).before; omega)) enough
  have := (h.dw i _ di endW).low
  omega

theorem impossible (act : Actual w B M) (base : 4*B ≤ e 0) : False := by
  have good : B ≤ e 0 := by have := act.bp; omega
  obtain ⟨T, off⟩ := h.offers act h.hard base
  apply F1.FourReturns.impossible (x := x) (cut := T)
  exact ⟨fun u _ q => h.noCube act good u q, h.pair,
    fun _ => h.needJ act good off, fun _ => h.needD act good off,
    fun _ _ _ => h.forceJ act good, fun _ _ _ => h.forbidW act good⟩
end Shape
end F3Trace.Four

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
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j k n J δ X : ℕ}
def blockWord (e : ℕ → ℤ) (i : ℕ) : Seq := fun k => spanLabel e (i+k)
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
end Crown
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
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a b i k n H J : ℕ}
def Below (Q : Seq) (H J X : ℕ) : Prop :=
  X = J ∨ ∃ r, 0 < r ∧ r ≤ H ∧ X = Q r
lemma Interior.wordValley (h : Interior w A C R S B M L e price Q H J)
    (live : Often (spanLabel e) y n) (gap : a+2 ≤ b) (fit : b < n)
    (top : y a = Q (cap w C S)) (next : y (a+1) = Q H)
    (small : ∀ i, a < i → i < b → Below Q H J (y i))
    (high : H < k) (le : k ≤ cap w C S) (last : y b = Q k) :
    k = cap w C S := by
  apply h.valley_end high (d := b-a) (by omega)
  intro N
  obtain ⟨u,late,eq⟩ := live N
  refine ⟨u+a,by omega,h.top_count ((eq a (by omega)).trans top),?_,?_,?_⟩
  · rw [Nat.add_assoc,h.winner ((eq (a+1) (by omega)).trans next)]
    exact h.pos
  · rw [Nat.add_assoc,Nat.add_sub_of_le (by omega : a ≤ b)]
    exact h.identifies (h.pos.trans high) le ((eq b fit).trans last)
  intro j pos lim
  rw [Nat.add_assoc]
  have hit := eq (a+j) (by omega)
  rcases small (a+j) (by omega) (by omega) with self|⟨r,p,l,hl⟩
  · rw [h.isSelf h.peak (hit.trans self)]
    exact Nat.zero_le _
  rw [h.identifies p (l.trans h.valid) (hit.trans hl)]
  exact l
lemma Interior.shorterJ (h : Interior w A C R S B M L e price Q H J)
    (pos : 0 < i) (le : i ≤ cap w C S) : J < Q i := by
  obtain ⟨a,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,u⟩ := h.realize pos le 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by omega)
  rwa [x,h.atCount u pos] at lt
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
def RangeAt (w : Line) (C : Marker) (S : Row) (e : ℕ → ℤ) (H Y : ℕ) : Prop :=
  ∀ i, spanLabel e i = Y → counts w C e i ≤ H ∨ counts w C e i = cap w C S
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
def HigherAt (w : Line) (A : Marker) (e : ℕ → ℤ) (X Y : ℕ) (δ : ℤ) : Prop :=
  ∃ i j, spanLabel e i = Y ∧ spanLabel e j = X ∧
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ

structure FirstAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq)
    (X Y : ℕ) (δ : ℤ) : Prop where
  rises : HigherAt w A e X Y δ
  least : ∀ Z, HigherAt w A e X Z δ → price Y ≤ price Z
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sameChoice (m : FirstAt w A e price X Y δ) (n : FirstAt w A e price X Z δ) :
    Y = Z := by
  have eq := le_antisymm (m.least _ n.rises) (n.least _ m.rises)
  obtain ⟨i,_,u,_⟩ := m.rises
  obtain ⟨j,_,v,_⟩ := n.rises
  exact u.symm.trans ((h.rank.separates i j (by rw [u,v,eq])).trans v)
lemma firstAt (live : Often (spanLabel e) y (t+1)) (cheap : Cheapest (spanLabel e) price y t)
    (ne : y t ≠ Q H)
    (fixed : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r →
      spanLabel e (a+t-q) = X ∧ s = δ) :
    FirstAt w A e price X (y t) δ := by
  constructor
  · obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid live cheap ne 0
    obtain ⟨eq,rfl⟩ := fixed d
    exact ⟨_,_,d.agree _ le_rfl,eq,d.win.fork⟩
  rintro Z ⟨i,j,top,low,fo⟩
  by_contra! bad
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ :=
    h.rank.bid h.finite off live cheap (i := i) (by rwa [top]) 0
  obtain ⟨eq,lag⟩ := fixed d
  have other := h.relocate fo (r := i) rfl (low.trans eq.symm)
  rw [← lag] at other
  have := forkUnique d.win.fork (forkChain d.initial other)
  have := d.win.pay.shift
  have hi := other.high
  rw [show s = l by omega,d.initial.low] at hi
  omega
lemma singleTag (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B 1 r)
    (diff : y t ≠ y (t+1)) : r = 1 := by
  by_contra ne
  have := d.tag
  exact diff (d.copies h.literal (k := t) (by omega) (by omega))
lemma singleLag (v : Routine w A e price y B (t+2))
    (cmp : y (t+1) = X) (diff : y t ≠ X)
    (rest : ∀ a, spanLabel e a = y t → spanLabel e (a+1) = X →
      Restored w (e (a+1)) (e (a+2)) (2*(X : ℤ)-δ))
    (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B q r) :
    spanLabel e (a+(t+2)-q) = X ∧ s = δ := by
  have := v.localize d
  subst q
  have := h.singleTag d (by rwa [cmp])
  subst r
  have eq := (d.agree (t+1) (by omega)).trans cmp
  have u := rest (a+t) (d.agree _ (by omega)) (by rwa [Nat.add_assoc])
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+(t+2)-1 = a+(t+1) by omega] at cp back ⊢
  rw [← Nat.add_assoc,← Nat.add_assoc] at cp
  have := u.unique cp
  have := h.labelSize eq
  have : e (a+(t+1)+1) = e (a+(t+2)) := by rw [Nat.add_assoc]
  exact ⟨eq,by omega⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Plain (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Crown w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β

structure ExtendedLow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β δ : ℤ) : Prop
    extends Interior w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β
  lateSplit : (Q 2 : ℤ) < δ+A.len
  inside : δ < (Q 2 : ℤ)
  extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-δ)
  choice : FirstAt w A e price (Q 2) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}

theorem Interior.divide (h : Interior w A C R S B M L e price Q 2 J)
    (u : LowCase w A C R S B M L e price Q J α β) :
    Plain w A C R S B M L e price Q J α β ∨
      ∃ d, ExtendedLow w A C R S B M L e price Q J α β d := by
  obtain ⟨x,v,eq,least⟩ := (often_pair h.follows_top).extend h.finite price
  have start : x 0 = Q (cap w C S) := eq 0 (by omega)
  have mid : x 1 = Q 2 := eq 1 (by omega)
  by_cases rep : x 2 = Q 2
  · left
    obtain ⟨i,_,g⟩ := v 0
    have hot := h.top_count (i := i) ((g 0 (by omega)).trans start)
    exact ⟨h.crown_of_double (a := i) (by rw [hot]; exact h.high)
      ((g 1 (by omega)).trans mid) ((g 2 (by omega)).trans rep),u⟩
  obtain ⟨last,a,l,p,d,f,top,win,_,z⟩ := h.top_choice v least start mid rep
  have cp := z.restoreOne h.actual h.basic rfl rfl
  have back := z.back
  have end_ := z.next
  rw [show a+2-1 = a+1 by omega] at cp back end_
  have len := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  have same : p = (Q 2 : ℤ) := by omega
  rw [same] at cp
  have extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
      Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-d) := by
    intro i j hit gt
    have := h.winner win
    have := h.top_count top
    have := h.high
    exact h.switchK (i := a+1) (j := a) cp.swapEnds (by omega)
      (win.trans hit.symm) (by omega)
  have cut := (z.clip.resolve_left (by omega)).2
  refine Or.inr ⟨d,h,u,by omega,by have := z.pay.inside; omega,extra,?_⟩
  rw [← last]
  have routine : Routine w A e price x B 2 := by
    refine ⟨v,least,?_⟩
    intro _ _ _ _ _ _ _ _ b
    have := b.width
    have := b.tag
    have := b.positive
    omega
  have diff : x 0 ≠ Q 2 := by rw [start]; exact (h.order h.pos h.high le_rfl).ne'
  refine h.firstAt v least rep (fun {_ _ _ _ _ _ _ _} b =>
    h.singleLag (t := 0) routine mid diff ?_ b)
  intro i hit small
  exact (extra (i+1) i small (by rw [h.top_count (hit.trans start)]; exact h.high)).swapEnds
lemma Plain.noDW (h : Plain w A C R S B M L e price Q J α β) :
    ¬ Pair (spanLabel e) (Q 1) (Q 2) := by
  intro pair
  obtain ⟨_,_,more⟩ := h.low.viaD pair
  obtain ⟨i,_,d,zero⟩ := more 0
  have := h.winner d.two
  have := h.positiveChoice (i := i+3) (j := i+2) (by omega) h.low.alpha d.fork
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Duet (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) (δ : ℤ) : Prop
    extends Book w A C R S B M L e price Q H where
  high : H < cap w C S
  inside : δ < (Q H : ℤ)
  extra : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q H : ℤ)-δ)
  choice : FirstAt w A e price (Q H) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
lemma ExtendedLow.duet (h : ExtendedLow w A C R S B M L e price Q J α β δ) :
    Duet w A C R S B M L e price Q 2 δ :=
  ⟨h.toBook,h.high,h.inside,h.extra,h.choice⟩
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma rise (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Often (spanLabel e) y (t+3)) : y (t+2) ≠ Q H := by
  intro eq
  obtain ⟨a,_,g⟩ := v 0
  have src := h.identifies (h.pos.trans high) le ((g t (by omega)).trans hot)
  have win := (g (t+1) (by omega)).trans mid
  have last := (g (t+2) (by omega)).trans eq
  rw [← Nat.add_assoc] at win last
  have := h.winner win
  have cp := h.plateau (i := a+t) (by omega) (win.trans last.symm) (by have := h.pos; omega)
  have := cp.unique (h.extra _ (a+t) win (by omega)).swapEnds
  have := h.labelSize win
  have : e (a+t+1+1) = e (a+t+2) := rfl
  have := h.inside
  omega
lemma takeN (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Routine w A e price y B (t+2)) : y (t+2) = Q (cap w C S) := by
  refine h.sameChoice ?_ h.choice
  have ne := h.rise hot mid high le v.live
  have diff : y t ≠ Q H := by rw [hot]; exact (h.order h.pos high le).ne'
  refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} d =>
    h.singleLag v mid diff ?_ d)
  intro a one two
  have src := h.identifies (h.pos.trans high) le (one.trans hot)
  exact (h.extra _ a two (by omega)).swapEnds
lemma full (d : F3Trace.Window w A e t l p s f B q 1)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  have eq := h.identifies (h.pos.trans h.high) le_rfl cmp
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound t
  omega
lemma takeW (u : Routine w A e price y B (t+2)) (one : y t = Q H)
    (two : y (t+1) = Q (cap w C S)) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner u ne
  have diff : y t ≠ y (t+1) := by rw [one,two]; exact (h.order h.pos h.high le_rfl).ne
  have := h.singleTag b diff
  subst r
  apply h.full b.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,b.agree _ (by omega),two]
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma test (gt : H < k) (lt : k < cap w C S) (hi : t ≤ 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j % 2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,start,pre _ (by omega) (by omega)] at eq
    split at eq
    · exact (h.order (h.pos.trans gt) lt le_rfl).ne eq
    exact (h.order h.pos gt lt.le).ne' eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have top : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.identifies (h.pos.trans h.high) le_rfl cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])
lemma early (gt : H < k) (lt : k < cap w C S) (hi : t < 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j % 2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := b.positive
  have := (h.test gt lt hi.le start pre b (by omega)).1
  omega
lemma noEnd (live : Often (spanLabel e) y 7)
    (one : y 1 = Q H) (two : y 2 = Q (cap w C S)) (three : y 3 = Q H)
    (four : y 4 = Q (cap w C S)) (five : y 5 = Q H)
    (six : y 6 = Q (cap w C S)) : False := by
  obtain ⟨a,_,copy⟩ := live 0
  apply h.literal.noCube h.actual h.basic (a+1) 2 (by omega)
  intro i hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact one.trans three.symm
  · exact two.trans four.symm
  · exact three.trans five.symm
  exact four.trans six.symm
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h

theorem payTwo (gt : H < k) (lt : k < cap w C S) :
    ∃ z a i l p s f, Often (spanLabel e) z 7 ∧ Cheapest (spanLabel e) price z 6 ∧
      z 0 = Q k ∧ z 1 = Q H ∧ z 2 = Q (cap w C S) ∧ z 3 = Q H ∧
      z 4 = Q (cap w C S) ∧ z 5 = Q H ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  obtain ⟨z,live,eq,cheap⟩ := (often_pair (h.follows_high gt lt.le)).walk h.finite price
    (k := 7) (by omega)
  have start : z 0 = Q k := eq 0 (by omega)
  have step (t : ℕ) (lo : 2 ≤ t) (hi : t < 6)
      (pre : ∀ j, 0 < j → j < t → z j = if j % 2 = 0 then Q (cap w C S) else Q H) :
      Routine w A e price z B t :=
    ⟨live.shortenWord (by omega),cheap _ lo (by omega),
      fun {_ _ _ _ _ _ _ _} b => h.early gt lt hi start pre b⟩
  have pre : ∀ t, 0 < t → t < 6 → z t = if t % 2 = 0 then Q (cap w C S) else Q H := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro lo hi
      by_cases small : t = 1
      · subst t
        exact eq 1 (by omega)
      have old : ∀ j, 0 < j → j < t → z j = if j % 2 = 0 then Q (cap w C S) else Q H :=
        fun j pos le => ih j le pos (by omega)
      have v := step t (by omega) hi old
      rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl|rfl|rfl|rfl
      · exact h.takeN (t := 0) start (old 1 (by omega) (by omega)) gt lt.le v
      · exact h.takeW (t := 1) v (old 1 (by omega) (by omega)) (old 2 (by omega) (by omega))
      · exact h.takeN (t := 2) (old 2 (by omega) (by omega)) (old 3 (by omega) (by omega))
          h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have one : z 1 = Q H := pre 1 (by omega) (by omega)
  have two : z 2 = Q (cap w C S) := pre 2 (by omega) (by omega)
  have three : z 3 = Q H := pre 3 (by omega) (by omega)
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q H := pre 5 (by omega) (by omega)
  have least := cheap 6 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live one two three four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,least,?_⟩
  intro a i l p s f q r b
  by_contra! ne
  have := b.positive
  obtain ⟨_,rfl,rfl⟩ := h.test gt lt le_rfl start pre b (by omega)
  exact bad ⟨z,a,i,l,p,s,f,live,least,start,one,two,three,four,five,b⟩
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x y' z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma nw (top : spanLabel e i = Q (cap w C S)) (win : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ := by
  obtain ⟨_,_,a,b,f⟩ := h.choice.rises
  exact h.relocate f (a.trans top.symm) (b.trans win.symm)
lemma afterSecond (win : spanLabel e i = Q 2)
    (p : Slice w C A c d (e (i+1))) : d < e i+δ := by
  have := h.lateSplit
  have := h.labelSize win
  have := p.piece.1.room h.best.toEndPair.flip
  omega
lemma room : 4 ≤ cap w C S := by
  obtain ⟨a,v,_⟩ := h.low.sample
  obtain ⟨b,t,y,u⟩ := h.twin h.peak v
  obtain ⟨r,_,n⟩ := h.counted (h.pos.trans h.high) le_rfl 0
  have nx := h.top_count n
  have win := h.winner v.two
  have fo := h.nw n v.two
  have far := h.afterSecond v.two u.self
  have low := h.lowFirst v.two u.long
  have := h.high
  by_contra! bad
  refine h.skipOne (u := r) (v := a+2) u.long low u.self (beyondFork fo far) ?_
    (by omega) (by omega)
  have := fo.before
  exact ⟨fun _ _ _ => rfl,by omega⟩
lemma second (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ t-e j = d-e i ∧ Tail w w d t (d-e i) := by
  have f := h.nw top win
  have far := h.afterSecond win r
  have := p.out.later
  have := r.next.later
  have := (p.len h.best.toEndPair).1
  have := u.out.unique h.best.toBestPair p.out
  have pick := moveEnd f.common.flip r.next.hit (by omega) far.le
  have nx := (tour_tally u).symm.trans (h.top_count top)
  have := h.high
  obtain ⟨t,s⟩ := split_depth h.best.toLivePair u.back (by omega)
  have short := s.next.first _ (by omega) pick
  have := s.next.later
  have := (u.len h.best.toEndPair).1
  have second := moveEnd f.common s.next.hit (by omega) (by omega)
  have := r.next.first _ (by omega) second
  have eq : t-e j = d-e i := by omega
  have cp := (f.common.flip.sub (show d-e i ≤ δ by omega)).tail
  rw [show e i+(d-e i) = d by omega,show e j+(d-e i) = t by omega] at cp
  exact ⟨t,s,eq,cp⟩
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma entryK (win : spanLabel e i = Q 2)
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1))) :
    Restored w c d (d-e i-α) := by
  obtain ⟨a,_,one⟩ := h.realize (n := 1) (by omega) (by have := h.high; omega) 0
  obtain ⟨y,q⟩ := h.positive (i := a) (by omega)
  have dep := (tour_tally p).symm.trans (h.winner win)
  have := depth_step r
  have eq : counts w C e a = depth w C d (e (i+1)) := by omega
  have := h.winner win
  have cp := h.low.kD (h.atCount one (by omega)) (j := i) (by omega)
  rw [← h.labelSize win] at cp
  exact h.changeEntry q.out p.out r (h.cancelTour q r.piece eq (by omega) cp)
lemma secondK (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ Restored w x t (t-e j-α) := by
  obtain ⟨t,g,len,cp⟩ := h.second win top p r u
  have old := h.entryK win p r
  have bound := (sharpSelf r p.out (flipStrong h.best) h.actual h.ac h.left old.copy.flip).1
  have := (p.len h.best.toEndPair).1
  have := p.out.unique h.best.toBestPair u.out
  have next := old.swapEnds.replaceLeft cp (by omega) (by
    intro k _ eq _
    have := (sharpSelf g p.out (flipStrong h.best) h.actual h.ac h.left eq).1
    omega)
  refine ⟨t,g,?_⟩
  rw [len]
  exact h.changeEntry p.out u.out g next.swapEnds
lemma penultimateK (src : spanLabel e i = Q (cap w C S - 1))
    (top : spanLabel e j = Q (cap w C S)) :
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-α) := by
  have := h.room
  have size := h.identifies (n := cap w C S - 1) (by omega) (by omega) src
  have high := h.top_count top
  obtain ⟨a,_,win⟩ := h.head 0
  have count := h.winner win
  obtain ⟨c,p⟩ := h.positive (i := a) (by omega)
  obtain ⟨x,u⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,q⟩ := h.positive (i := i) (by omega)
  have := (tour_tally p).symm.trans count
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair p.back (by omega)
  obtain ⟨t,g,cp⟩ := h.secondK win top p r u
  have := (tour_tally u).symm.trans high
  have := depth_step g
  have dep : depth w C t (e (j+1)) = counts w C e i := by omega
  have paid := (h.appendSteps u q g dep cp).2
  rwa [show e (j+1)-t+(t-e j-α) = e (j+1)-e j-α by omega] at paid
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma early : β < δ := by
  have := h.lateSplit
  have := h.low.early
  omega
lemma atFirst (top : spanLabel e j = Q (cap w C S))
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  obtain ⟨a,_,win⟩ := h.head 0
  have pair := forkChain fo (h.nw top win)
  rw [min_eq_left (h.low.beta.trans h.early).le] at pair
  exact h.low.selfAt win pair
lemma changeKey (k : FirstAt w A e price (Q (cap w C S)) X α) :
    FirstAt w A e price (Q 2) X α := by
  obtain ⟨i,j,hi,nx,fo⟩ := k.rises
  obtain ⟨a,_,win⟩ := h.head 0
  have early := h.low.beta.trans h.early
  constructor
  · have pay := forkChain fo (h.nw nx win)
    rw [min_eq_left early.le] at pay
    exact ⟨i,a,hi,win,pay⟩
  rintro Z ⟨u,v,x,y,f⟩
  have trail := h.nw nx y
  have := trail.bound
  have := f.before
  refine k.least Z ⟨u,j,x,nx,f.left,trail.left,f.nn,f.bound,by omega,?_,f.high,?_⟩
  · exact f.common.trans (trail.common.flip.sub early.le)
  exact (trail.common _ f.nn early).trans f.low
lemma twoLag (start : y 0 = Q (cap w C S-1)) (four : y 4 = Q (cap w C S))
    (b : Bid w A e (spanLabel e) y a 6 i l p s f B 2 0) :
    s = α ∧ counts w C e (a+6) = 0 := by
  have src : spanLabel e a = Q (cap w C S-1) := (b.agree 0 (by omega)).trans start
  have top := (b.agree 4 (by omega)).trans four
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+6-2 = a+4 by omega] at cp fo
  have := (h.penultimateK src top).unique cp
  have : s = α := by omega
  subst s
  exact ⟨rfl,h.atFirst top fo⟩
lemma firstR :
    ∃ X, CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q 2) X ∧
      FirstAt w A e price (Q 2) X α ∧ ∀ j, spanLabel e j = X → counts w C e j = 0 := by
  have := h.room
  obtain ⟨z,a,i,l,p,s,f,live,cheap,start,one,two,three,four,five,b⟩ :=
    h.duet.payTwo (k := cap w C S-1) (by omega) (by omega)
  have zero := (h.twoLag start four b).2
  have self (j : ℕ) (x : spanLabel e j = z 6) : counts w C e j = 0 :=
    (h.count_unique (x.trans (b.agree _ le_rfl).symm)).trans zero
  refine ⟨z 6,?_,h.changeKey ?_,self⟩
  · intro N
    obtain ⟨u,le,g⟩ := live N
    exact ⟨u+4,by omega,(g 4 (by omega)).trans four,(g 5 (by omega)).trans five,g 6 (by omega)⟩
  have ne : z 6 ≠ Q 2 := by
    intro eq
    have := h.winner ((b.agree 6 le_rfl).trans eq)
    omega
  refine h.firstAt live cheap ne ?_
  intro u j m p' v g q r d
  have := d.positive
  by_cases small : q = 1
  · subst q
    have tag := h.singleTag (t := 4) d (by rw [four,five]; exact (h.order h.pos h.high le_rfl).ne')
    subst r
    have win : counts w C e (u+6-1) = 2 := by
      rw [show u+6-1 = u+5 by omega]
      exact h.winner ((d.agree 5 (by omega)).trans five)
    have := h.partial_target d.win (by omega)
    have := self _ (d.agree 6 le_rfl)
    omega
  have pre : ∀ k, 0 < k → k < 6 → z k = if k % 2 = 0 then Q (cap w C S) else Q 2 := by
    intro k lo hi
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact one
    · exact two
    · exact three
    · exact four
    exact five
  obtain ⟨_,rfl,rfl⟩ := h.duet.test (by omega) (by omega) le_rfl start pre d (by omega)
  exact ⟨by rw [show u+6-2 = u+4 by omega,d.agree _ (by omega),four],(h.twoLag start four d).1⟩
end ExtendedLow
end Alternating


end OMA.CurlingR3H2R1H3
