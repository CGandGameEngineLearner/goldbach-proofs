import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540921
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354092, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H4
namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j a q r H J X W Y : ℕ}
def pairSeq (X W : ℕ) : Seq := fun n => if n = 0 then X else W
lemma often_pair (u : Pair D X W) : Often D (pairSeq X W) 2 := by
  intro N
  obtain ⟨a,late,x,z⟩ := u N
  refine ⟨a,late,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with eq|gt
  · subst i
    exact x
  rw [show i = 1 by omega]
  exact z

structure Turn (D price : Seq) (X W Y : ℕ) : Prop where
  word : Four D X W W Y
  least : ∀ v, Four D X W W v → price Y ≤ price v

structure Exit (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop where
  begin_ : spanLabel e a = X
  one : spanLabel e (a+1) = W
  two : spanLabel e (a+2) = W
  next : spanLabel e (a+3) = Y
  fork : ForkAt w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s
  restore : Restored w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s)
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma prefer_short (live : Often (spanLabel e) y 3)
    (cheap : Cheapest (spanLabel e) price y 2) (short : y 0 < Q H) (eq : y 1 = Q H) :
    y 2 = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.width
  have := v.positive
  have := v.tag
  have one : q = 1 := by omega
  subst q
  rcases v.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.copies h.literal (k := 0) (by omega) (by omega)
    exact short.ne (this.trans eq)
  have high := h.winner ((v.agree 1 (by omega)).trans eq)
  have low : spanLabel e a < spanLabel e (a+1) := by
    have t := v.agree 0 (by omega)
    rw [Nat.add_zero] at t
    rwa [t,v.agree 1 (by omega),eq]
  have bigger := h.partial_one v.win (by rw [high]; exact h.pos)
  have := h.pos
  exact low.not_ge ((h.label_le (i := a+1) (j := a) (by omega)
    (by omega)).mpr bigger.le)
lemma double (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    Often (spanLabel e) (pairSeq X (Q H)) 3 := by
  obtain ⟨y,v,eq,least⟩ := (often_pair pair).extend h.finite price
  have next := h.prefer_short v least (by rw [eq 0 (by omega)]; exact short)
    (eq 1 (by omega))
  apply v.change
  intro i hi
  rcases lt_or_ge i 2 with lt|ge
  · exact eq _ lt
  rw [show i = 2 by omega]
  exact next
lemma notTriple (word : Four (spanLabel e) X W W Y) : Y ≠ W := by
  intro eq
  obtain ⟨a,_,_,x,y,z⟩ := word 0
  apply h.literal.noCube h.actual h.basic (a+1) 1 (by omega)
  intro t lt
  rcases Nat.eq_zero_or_pos t with zero|pos
  · subst t
    exact x.trans y.symm
  rw [show t = 1 by omega]
  exact y.trans (z.trans eq).symm
omit h in
lemma turn (live : Often (spanLabel e) y 4) (cheap : Cheapest (spanLabel e) price y 3)
    (x : y 0 = X) (u : y 1 = W) (v : y 2 = W) : Turn (spanLabel e) price X W (y 3) := by
  constructor
  · intro N
    obtain ⟨a,le,eq⟩ := live N
    exact ⟨a,le,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans u,
      (eq 2 (by omega)).trans v,eq 3 (by omega)⟩
  intro c p
  apply cheap
  intro N
  obtain ⟨a,le,f,g,r,s⟩ := p N
  refine ⟨a,le,?_,s⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact f.trans x.symm
  · exact g.trans u.symm
  · exact r.trans v.symm
lemma forced_exit (live : Often (spanLabel e) y 4)
    (cheap : Cheapest (spanLabel e) price y 3) (short : y 0 < Q H)
    (u : y 1 = Q H) (v : y 2 = Q H) (N : ℕ) :
    ∃ a s, N ≤ a ∧ Exit w A e (y 0) (Q H) (y 3) a s := by
  have ne := h.notTriple (turn live cheap rfl u v).word
  obtain ⟨a,i,l,p,s,f,q,r,le,_,d⟩ := h.bid live cheap ne N
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,v] at eq
    exact short.ne eq
  subst q
  have x := (d.agree 1 (by omega)).trans u
  have z := (d.agree 2 (by omega)).trans v
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner z
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨a,s,le,d.agree 0 (by omega),x,z,d.agree 3 (by omega),fo,cp⟩
lemma after_short (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    ∃ Y, Turn (spanLabel e) price X (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e X (Q H) Y a s := by
  obtain ⟨y,v,eq,cheap⟩ := (h.double short pair).extend h.finite price
  have first : y 0 = X := eq 0 (by omega)
  have one : y 1 = Q H := eq 1 (by omega)
  have two : y 2 = Q H := eq 2 (by omega)
  refine ⟨y 3,turn v cheap first one two,?_⟩
  rw [← first]
  exact h.forced_exit v cheap (by rwa [first]) one two
lemma first_exit (g : Greatest (spanLabel e) price J) :
    ∃ Y, Turn (spanLabel e) price J (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e J (Q H) Y a s := by
  have pair := h.first_pair g
  obtain ⟨a,_,x,y⟩ := pair 0
  have hi := h.winner y
  have lt := h.self_short (h.isSelf g x) (j := a+1) (by rw [hi]; exact h.pos)
  rw [x,y] at lt
  exact h.after_short lt pair
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t s : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j n H J Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma last_lag (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q H) Y i s)
    (last : Direct w C A t (e (i+3))) :
    t-C.len < e (i+2)+s ∧ e (i+2)+s < e (i+3)-A.len := by
  obtain ⟨c,p⟩ := h.zero (h.isSelf g u.begin_)
  have lim := sharpSelf p last h.best h.actual h.ca h.right u.restore.copy
  have := h.atLeast (h.step i).hit (h.step (i+2)).hit
    (h.late (i+1)) (h.late (i+3)) u.restore
  omega
end Book
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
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

section
namespace F1Rows
open F1.EventWidth
variable {α β : Type} {w : Line} {e t src : ℕ → ℤ} {x : ℕ → α}
  {pay : ℕ → Prop} {kind : ℕ → β} {B M : ℤ} {n : ℕ}
lemma Spells.no_cube (h : Spells w e x) (act : Actual w B M)
    (step : StrictMono e) (start : B ≤ e 0)
    (low : ∀ i, w (e i-1) = 2) (N : ℕ) : NoCube x N := by
  intro a _ p pos same
  have span (r : ℕ) (le : r ≤ 2*p) :
      e (a+r)-e a = e (a+r+p)-e (a+p) ∧
      Tail w w (e (a+r)) (e (a+r+p)) (e (a+r)-e a) := by
    have old : PastEq x (a+r) (a+r+p) r := by
      intro i hi
      rw [show a+r-(i+1) = a+(r-(i+1)) by omega,
        show a+r+p-(i+1) = a+(r-(i+1))+p by omega]
      exact same _ (by omega)
    have pair := h.past (by omega) (by omega) old
    rwa [show a+r-r = a by omega,show a+r+p-r = a+p by omega] at pair
  obtain ⟨both,cp⟩ := span (2*p) le_rfl
  have one := (span p (by omega)).1
  rw [show a+p+p = a+2*p by omega] at one
  have := step (show a < a+p by omega)
  have := step.monotone (Nat.zero_le a)
  have := act.bp
  have cube : CuAt w (e (a+2*p+p)-1) (e (a+p)-e a) := by
    refine ⟨by omega,?_⟩
    intro j l r
    by_cases first_ : j = e a-1
    · rw [first_,show e a-1+(e (a+p)-e a) = e (a+p)-1 by omega,low,low]
    have eq := cp (j-e (a+2*p)) (by omega) (by omega)
    rwa [show e (a+2*p)+(j-e (a+2*p)) = j by omega,
      show e (a+2*p+p)+(j-e (a+2*p)) = j+(e (a+p)-e a) by omega] at eq
  have := act.force _ _ (by omega) (by omega) cube
  have := low (a+2*p+p)
  omega

structure Ledger (w : Line) (e t src : ℕ → ℤ) (x : ℕ → α) (kind : ℕ → β)
    (pay : ℕ → Prop) (B : ℤ) (n : ℕ) : Prop where
  step : StrictMono e
  start : B ≤ e 0
  spell : Spells w e x
  low : ∀ i, w (e i-1) = 2
  issue : ∀ a ≥ n, pay a → ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i
  differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
    (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)
  same : ∀ a b, n ≤ a → n ≤ b → pay a → pay b → kind a = kind b →
    t a-e a = t b-e b ∧ ∃ d, 0 < d ∧ w (t a-d) = 2 ∧ Tail w w (t a) (t b) d

theorem Ledger.impossible [Fintype α] (h : Ledger w e t src x kind pay B n)
    (v : Actual w B M) : False := by
  classical
  have one (a : ℕ) (lower : n ≤ a) (hit : pay a) :
      ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i := by
    exact h.issue _ lower hit
  choose! f bill using one
  apply F1.EventWidth.paid (f := f) (h.spell.no_cube v h.step h.start h.low n) pay
  · intro a ha pa
    have u := (bill a ha pa).2
    exact ⟨u.prior,u.occupied⟩
  · intro a ha b hb pa pb eq
    obtain ⟨left,u⟩ := bill a ha pa
    obtain ⟨right,z⟩ := bill b hb pb
    rw [eq] at left u
    obtain ⟨len,d,lo,low,same⟩ := h.same a b ha hb pa pb (left.trans right.symm)
    obtain ⟨p,r,late,start⟩ := u.exit
    obtain ⟨q,g,_,other⟩ := z.exit
    have := r.same_tail g v late (start.trans other.symm) lo low same
    exact h.step.injective (by omega)
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  by_contra ne
  have prev : x (a-1) = x (b-1) := past 0 (by omega)
  rcases h.differs a b (by omega) (by omega) prev ne with ⟨pa,l⟩|⟨pb,l⟩
  · exact (bill a (by omega) pa).2.conflict v h.step h.start h.spell past
      (by omega) (by omega) (sa pa) l
  exact (bill b (by omega) pb).2.conflict v h.step h.start h.spell past.symm
    (by omega) (by omega) (sb pb) l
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
lemma run_bound (p : RunAt w A C e i n) : n < cap w A R := by
  obtain ⟨_,u,dep⟩ := p
  have := h.toBoth.flip.upper u
  omega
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

theorem Both.both_sides (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 := by
  obtain ⟨H,pref⟩ := preferred_exists h.flip
  have := (pref.one_iff h.flip).mpr other
  subst H
  exact h.book sw pref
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
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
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
open F1Rows F3Trace
open F1Rows.Projection CurlingWords
def Shadow (w : Line) (A : Marker) (L : ℤ) : Prop :=
  ∀ ⦃a⦄, L ≤ a → A.ends w a → w a = 2

structure Bright (w : Line) (A C : Marker) (L : ℤ) : Prop where
  low : ∀ ⦃a b⦄, Direct w A C a b → w a = 2
  high : ∀ ⦃a b⦄, L ≤ a → Edge w A C false false a b → w a = 3
  same : ∀ ⦃a b c d⦄, L ≤ a → L ≤ c → Edge w A C false false a b →
    Edge w A C false false c d → SameReturn w a b c d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H : ℕ}
lemma Both.full_book (h : Both w A C R S B M L) (sw : Switches w A C)
    (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 ∧
      ∀ a b, L ≤ a → ReturnTo w A a b → ∃ j, e j = a ∧ e (j+1) = b := by
  obtain ⟨k,p⟩ := preferred_exists h.flip
  have := (p.one_iff h.flip).mpr other
  subst k
  obtain ⟨e,q,cover⟩ := initial_stream h
  obtain ⟨u,v,r⟩ := q.book sw p
  exact ⟨e,u,v,r,cover⟩
lemma Book.direct_low (h : Book w A C R S B M L e price Q H)
    (u : Direct w A C a b) : w a = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have pos : 0 < counts w C e j := by rw [h.winner eq]; exact h.pos
  obtain ⟨c,v⟩ := h.positive pos
  have cp := direct_copy h.best.toBestPair u v.out 0 le_rfl (sub_pos.mpr u.later)
  simpa only [add_zero] using cp.trans (by rw [add_zero]; exact h.lowTour pos)
lemma Stream.zero_of_edge (h : Stream w A C R S B M L e)
    (u : Edge w A C false false (e i) (e (i+1))) : counts w C e i = 0 := by
  obtain ⟨_,s⟩ := u.slice h.best.toLivePair h.ready (h.late i)
  exact slice_tally s

theorem Both.dusk (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    Shadow w A L ∨ Bright w A C L := by
  by_cases all : Shadow w A L
  · exact Or.inl all
  right
  unfold Shadow at all
  push Not at all
  obtain ⟨t,lt,hit,ne⟩ := all
  have hi := (h.actual.after_two (i := t)
    (by have := h.base; have := h.actual.bp; omega) (hit.low h.best.left)).resolve_left ne
  obtain ⟨e,u,v,q,cover⟩ := h.full_book sw other
  obtain ⟨b,next⟩ := h.best.oftenA.next t
  obtain ⟨i,rfl,rfl⟩ := cover _ b lt ⟨next,hit⟩
  obtain ⟨J,g⟩ := q.greatest
  have sole := q.uniqueSelf g hi
  have z : counts w C e i = 0 := by
    by_contra! ng
    have := q.lowTour (i := i) (by omega)
    omega
  refine ⟨fun _ _ v => q.direct_low v,?_,?_⟩
  · intro a b la r
    obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
    exact (q.begins ((sole _ (q.toStream.zero_of_edge r)).trans (sole _ z).symm)).trans hi
  intro a b c d la lc r s
  obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
  obtain ⟨k,rfl,rfl⟩ := cover _ _ lc s.self
  exact (q.literal.code j k).mp ((sole _ (q.toStream.zero_of_edge r)).trans
    (sole _ (q.toStream.zero_of_edge s)).symm)
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J Y : ℕ}

theorem Book.inner_exit (h : Book w A C R S B M L e price Q 1)
    (v : Shadow w C L) (g : Greatest (spanLabel e) price J)
    (u : Exit w A e J (Q 1) Y i s) :
    (∃ c, Direct w A C (e (i+2)) c ∧ Direct w C A c (e (i+3)) ∧
      c-C.len < e (i+2)+s ∧ e (i+2)+s < c) ∧
    0 < s ∧ w (e (i+3)) = 2 ∧ counts w C e (i+3) = 0 := by
  have one := h.winner u.two
  obtain ⟨c,r⟩ := h.positive (i := i+2) (by omega)
  have last := singleton_exit r one
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have start := (h.last_lag g u last).1
  have pos : 0 < s := by omega
  have early : e (i+2)+s < c := by
    by_contra! bad
    have hit := moveEnd u.fork.common.flip r.out.hit (by omega) bad
    obtain ⟨_,z⟩ := h.zero (h.isSelf g u.begin_)
    have cp := (z.suffix h.best h.actual h.ca h.right last).2.2
    have lim := u.restore.le (cp.sub (le_max_right _ _))
      (by rw [sub_sub_cancel]; exact h.lowFirst u.two r)
    have : e (i+2+1) = e (i+3) := rfl
    rw [show c-e (i+2) = s by omega] at hit
    have lo := v (by have := h.late (i+3); omega) hit
    have := u.fork.high
    omega
  refine ⟨⟨c,r.out,last,start,early⟩,pos,?_,?_⟩
  · have cp := u.fork.common 0 le_rfl pos
    rw [add_zero,add_zero] at cp
    exact cp.trans (h.first22 u.two).1
  by_contra! ne
  obtain ⟨d,z⟩ := h.positive (i := i+3) (by omega)
  have cp := direct_copy h.best.toBestPair r.out z.out s pos.le (by omega)
  have := u.fork.low
  have := u.fork.high
  omega

theorem Both.coupled (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) (v : Shadow w C L) :
    Shadow w A L := by
  rcases h.dusk sw other with low|high
  · exact low
  obtain ⟨e,p,Q,q⟩ := h.both_sides sw other
  obtain ⟨J,g⟩ := q.greatest
  obtain ⟨Y,_,live⟩ := q.first_exit g
  obtain ⟨i,s,_,u⟩ := live 0
  obtain ⟨_,_,lo,z⟩ := q.inner_exit v g u
  obtain ⟨_,r⟩ := q.zero z
  have := high.high (q.late (i+3)) (step_of_slice r)
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace

structure Slope (w : Line) (A : Marker) (x y z k l : ℤ) : Prop where
  split : ForkAt w A y z x y k
  first : w x = 2
  inside : y-x-A.len < k
  beyond : z-y-A.len < k
  later : z-y-A.len < l
  stop : l < z-y
  suffix : Tail w w y z (2*(z-y)-l)
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma copy (lo : y-(2*(z-y)-l) ≤ i) (hi : i < y) : w i = w (i+(z-y)) := by
  have cp := h.suffix (i-y) (by omega) (by omega)
  rwa [show y+(i-y) = i by omega,show z+(i-y) = i+(z-y) by omega] at cp
lemma short (hard : HardEnd w A) : z-y < y-x+A.len := by
  by_contra! bad
  have := hard.pos
  have := h.stop
  have hit := h.split.right.start.copy h.suffix (by omega) h.split.right.later.le
  have := h.split.left.first _ (by omega) hit
  have := h.split.right.later
  omega
lemma reverse (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x)
    (pos : 0 < v) (eq : z-y = y-x+v) : False := by
  have := h.split.before
  have := h.beyond
  have := h.stop
  have := h.split.right.span hard
  have := h.short hard
  have := act.bp
  have cu : CuAt w (y+v+k) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases neg : j < y
    · have left := h.split.right.start.same h.split.right.hit (j-y) (by omega) (by omega)
      rw [show y+(j-y) = j by omega] at left
      have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
      rw [show x+(j-y)+(z-y) = j+v by omega] at cp
      exact left.symm.trans cp
    have left := h.split.common (j-y) (by omega) (by omega)
    rw [show y+(j-y) = j by omega] at left
    have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
    rw [show x+(j-y)+(z-y) = j+v by omega] at cp
    exact left.trans cp
  have high := act.force _ _ (by omega) (by omega) cu
  have cp := h.copy (i := x+k) (by omega) (by omega)
  rw [show x+k+(z-y) = y+v+k by omega,h.split.low] at cp
  omega

theorem shorter (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x) :
    z-y < y-x := by
  rcases lt_trichotomy (z-y) (y-x) with lt|eq|gt
  · exact lt
  · have := h.stop
    have := h.split.nn
    have cp := h.copy (i := x+k) (by omega) h.split.before
    rw [show x+k+(z-y) = y+k by omega,h.split.low,h.split.high] at cp
    omega
  exact (h.reverse act hard good (sub_pos.mpr gt) (by omega)).elim
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma lead (eq : y-x = z-y+v) (lo : -(z-y-l) ≤ i) (hi : i < z-y) :
    w (x+v+i) = w (y+i) := by
  have cp := h.copy (i := x+v+i) (by omega) (by omega)
  rwa [show x+v+i+(z-y) = y+i by omega] at cp
lemma period (eq : y-x = z-y+v) (lo : 0 ≤ i) (hi : i < k) :
    w (x+i) = w (x+i+v) := by
  have := h.stop
  have := h.split.bound
  rw [show x+i+v = x+v+i by omega]
  exact (h.split.common i lo hi).symm.trans (h.lead eq (by omega) (by omega)).symm
lemma tail_short (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : z-y-l < v := by
  have := h.split.left.span hard
  have := h.inside
  have := h.later
  have := h.split.bound
  by_contra! big
  have cu : CuAt w (x+2*v) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases small : j < x
    · have left := h.split.right.start.same h.split.right.hit (j-x) (by omega) (by omega)
      rw [show x+(j-x) = j by omega] at left
      have cp := h.lead eq (i := j-x) (by omega) (by omega)
      rw [show x+v+(j-x) = j+v by omega] at cp
      exact left.trans cp.symm
    have cp := h.period eq (i := j-x) (by omega) (by omega)
    rwa [show x+(j-x) = j by omega] at cp
  have high := act.force _ _ (by omega) (by omega) cu
  have a := h.period eq (i := 0) le_rfl (by omega)
  have b := h.period eq (i := v) pos.le (by omega)
  rw [add_zero,h.first] at a
  rw [show x+v+v = x+2*v by omega] at b
  omega
lemma lag_long (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : v < l := by
  have := h.tail_short act hard good fit pos eq
  have := h.split.left.span hard
  have := h.split.bound
  have := h.inside
  have := h.later
  by_contra! bad
  have sq : SqAt w z (z-y-v) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    have cp := h.lead eq (i := j-(y+v)) (by omega) (by omega)
    have left := h.split.common (j-y) (by omega) (by omega)
    have end_ := h.split.left.start.same h.split.left.hit (j-(y+v))
      (by omega) (by omega)
    rw [show x+v+(j-(y+v)) = x+(j-y) by omega] at cp
    rw [show y+(j-y) = j by omega] at left
    rw [show z+(j-(y+v)) = j+(z-y-v) by omega] at end_
    exact left.trans (cp.trans end_)
  have := (h.split.left.hit.square hard sq).1
  omega
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {a x y z d k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A a x y d k)
include h
lemma prefix_copy (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ a) (fit : A.len ≤ a)
    (pos : 0 < v) (eq : x-a = y-x+v) (lo : 0 ≤ i) (hi : i < y-x-k) :
    w (x+(v-(y-x-k)+i)) = w (x+k+i) := by
  have := h.tail_short act hard good fit pos eq
  have := h.inside
  have := h.later
  have := h.split.left.span hard
  have left := h.split.common (v-(y-x-k)+i) (by omega) (by omega)
  have cp := h.lead eq (i := -(y-x-k)+i) (by omega) (by omega)
  have same := h.split.left.start.same h.split.left.hit (-(y-x-k)+i)
    (by omega) (by omega)
  rw [show a+v+(-(y-x-k)+i) = a+(v-(y-x-k)+i) by omega] at cp
  rw [show y+(-(y-x-k)+i) = x+k+i by omega] at same
  exact left.trans (cp.trans same)

theorem impossible (q : Slope w A x y z k l) (act : Actual w B M)
    (hard : HardEnd w A) (good : B ≤ a) (fit : A.len ≤ a) : False := by
  let r := x-a-(y-x)
  let s := y-x-(z-y)
  have rp : 0 < r := sub_pos.mpr (h.shorter act hard good)
  have sp : 0 < s := sub_pos.mpr (q.shorter act hard (good.trans h.split.right.later.le))
  have left : x-a = y-x+r := by unfold r; omega
  have right : y-x = z-y+s := by unfold s; omega
  have := h.lag_long act hard good fit rp left
  have := h.tail_short act hard good fit rp left
  have := q.split.bound
  have := q.stop
  have u := h.prefix_copy act hard good fit rp left (i := 0) le_rfl (by omega)
  have v := h.prefix_copy act hard good fit rp left (i := s) sp.le (by omega)
  have cycle := q.period right (i := r-(y-x-k)) (by omega) (by omega)
  have cross := q.lead right (i := k) (by have := q.split.nn; omega) (by omega)
  rw [add_zero,add_zero,q.split.low] at u
  rw [show x+s+k = x+k+s by omega,q.split.high] at cross
  rw [← add_assoc x] at v
  exact (by decide : (2 : ℤ) ≠ 3) (u.symm.trans (cycle.trans (v.trans cross)))
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d k : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i n J H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma below_peak (g : Greatest (spanLabel e) price J)
    (lt : price (spanLabel e i) < price (spanLabel e (i+1))) : spanLabel e i ≠ J := by
  intro eq
  rw [eq] at lt
  exact lt.not_ge (g.peak _)
lemma slope (g : Greatest (spanLabel e) price J) (off : Offers w A e B n)
    (late : n ≤ i) (self : counts w C e i = 0)
    (first : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) d)
    (second : ForkAt w A (e (i+2)) (e (i+3)) (e (i+1)) (e (i+2)) k) :
    Slope w A (e i) (e (i+1)) (e (i+2)) d k := by
  have one := (h.rank.lower i (i+1)).mpr ⟨d,first⟩
  have two := (h.rank.lower (i+1) (i+2)).mpr ⟨k,second⟩
  have ne := below_peak g one
  have next := (h.selfRise g self ne).1
  obtain ⟨p,_,_,_,_,v⟩ := off (i+1) (by omega) i _ first
  obtain ⟨rfl,_,early⟩ := h.local_step g self ne v first.nn
  have back := v.back
  rw [show i+1-1 = i by omega] at back
  obtain ⟨l,t⟩ := (h.rank.lower i (i+2)).mp (one.trans two)
  obtain ⟨q,s,_,_,_,r⟩ := off (i+2) (by omega) i _ t
  obtain ⟨rfl,rfl,lim⟩ := h.local_step g next (below_peak g two) r t.nn
  have eq := r.back
  have f := r.fork
  have cp := r.restoreOne h.actual h.basic rfl rfl
  rw [show i+2-1 = i+1 by omega] at eq f cp
  have shift := r.pay.shift
  have same := forkUnique f second
  have earlier : l ≤ d := by
    by_contra! after
    have left := t.common d first.nn after
    have right := f.common d first.nn (by omega)
    rw [first.low] at left
    rw [first.high] at right
    omega
  rw [show 2*q-s = 2*(e (i+2)-e (i+1))-k by omega] at cp
  exact ⟨first,(h.low_step g self ne).1,by omega,by omega,by omega,
    by have := second.before; omega,cp.copy⟩

theorem rise_bound (g : Greatest (spanLabel e) price J)
    (u : Rise w A C e price J i n) : n ≤ 2 := by
  by_contra! bad
  obtain ⟨m,off⟩ := h.available
  obtain ⟨b,room⟩ := h.toTrace.beyond A.len
  obtain ⟨a,large,eq⟩ := h.present i (max m b)
  have zero : counts w C e a = 0 := (h.count_unique eq).trans (u.self 0 (by omega))
  obtain ⟨r,v⟩ := h.block g zero
  have := h.rise_eq v u eq
  obtain ⟨d,fd⟩ := (h.rank.lower a (a+1)).mp (v.inc 0 (by omega))
  obtain ⟨k,fk⟩ := (h.rank.lower (a+1) (a+2)).mp (v.inc 1 (by omega))
  obtain ⟨l,fl⟩ := (h.rank.lower (a+2) (a+3)).mp (v.inc 2 (by omega))
  have left := h.slope g off (by omega) zero fd fk
  have right := h.slope g off (i := a+1) (by omega) (v.self 1 (by omega)) fk fl
  exact left.impossible right h.actual h.best.left
    (h.basic.trans (h.strict.monotone (Nat.zero_le a)))
    (room.trans (h.strict.monotone (by omega)))
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i k j a m N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basin
    (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (large : 1 < k)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      counts w C e (i+1) = 1 ∧ counts w C e (i+2) = k) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,u⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨n,stable⟩ := h.live_segment D m
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three p n
  have r : Valley w C D e (j+1) m 1 := by
    refine ⟨mid,stable _ (by omega),(u.level j).mpr head.ge,?_,?_⟩
    · rwa [show j+1+(m-1) = j+m by omega]
    intro t lt
    rw [Nat.add_assoc,zero _ (by omega) (by omega)]
    omega
  obtain ⟨l,later⟩ := h.live_segment D 2
  obtain ⟨i,hi,maxi,single,up⟩ := live l
  have := h.count_bound (i+2)
  by_contra ne
  have q : Valley w C D e (i+1) 2 k := by
    refine ⟨by omega,later _ (by omega),(u.level i).mpr maxi.ge,up,?_⟩
    intro t lt
    rw [show t = 0 by omega,Nat.add_zero,single]
    exact large
  have eq := h.valley_agree u q r (by omega) (by omega) (by omega) (by omega)
  rw [zero 1 (by omega) (by omega),single] at eq
  omega
end Stream

structure Bank (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q y : Seq) : Prop extends Book w A C R S B M L e price Q 1 where
  text3 : Often (spanLabel e) y 3
  cheap : CurlingWords.Cheapest (spanLabel e) price y 2
  top : y 0 = Q (cap w C S)
  once : y 1 = Q 1
  again : y 2 = Q (cap w C S)
namespace Book
variable (h : Book w A C R S B M L e price Q 1)
include h
lemma peak_count (eq : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (by have := h.cap_two; omega) le_rfl eq
lemma pair_bid {l p s f : ℤ} {q r : ℕ}
    (x : y 0 = Q (cap w C S)) (z : y 1 = Q 1)
    (u : Bid w A e (spanLabel e) y a 2 i l p s f B q r) : q = 1 ∧ r = 1 := by
  have := u.positive
  have := u.width
  have := u.tag
  have one : q = 1 := by omega
  subst q
  refine ⟨rfl,?_⟩
  by_contra! bad
  have eq := u.copies h.literal (k := 0) (by omega) (by omega)
  have lt := h.order h.pos (show 1 < cap w C S by have := h.cap_two; omega) le_rfl
  exact lt.ne (z.symm.trans (eq.symm.trans x))

theorem bank (low : Shadow w A L) (p : Three w C A (cap w C S) m 1)
    (mid : 2 ≤ m) : ∃ y, Bank w A C R S B M L e price Q y := by
  obtain ⟨y,v,head,least⟩ := (often_pair h.follows_top).extend h.finite price
  have x : y 0 = Q (cap w C S) := head 0 (by omega)
  have z : y 1 = Q 1 := head 1 (by omega)
  refine ⟨y,h,v,least,x,z,?_⟩
  have ne : y 2 ≠ Q 1 := by
    intro eq
    obtain ⟨i,_,cp⟩ := v 0
    have first := h.peak_count (i := i) ((cp 0 (by omega)).trans x)
    have next := (cp 1 (by omega)).trans z
    have more := (cp 2 (by omega)).trans eq
    have hi := h.afterDouble (i := i)
      (by rw [first,h.winner next]; exact h.cap_two) (next.trans more.symm)
    have := low (h.late (i+3)) (h.step (i+3)).start
    omega
  obtain ⟨a,i,l,p',s,f,q,r,_,_,d⟩ := h.bid v least ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid x z d
  have one := h.winner ((d.agree 1 (by omega)).trans z)
  have gt := h.partial_target d.win (by rw [show a+2-1 = a+1 by omega,one]; omega)
  rw [show a+2-1 = a+1 by omega,one] at gt
  have name := (d.agree 2 le_rfl).symm.trans (h.names (a+2) (by omega))
  suffices eq : counts w C e (a+2) = cap w C S by rwa [eq] at name
  apply h.basin p mid gt
  intro N
  obtain ⟨j,late,cp⟩ := v N
  exact ⟨j,late,h.peak_count ((cp 0 (by omega)).trans x),
    h.winner ((cp 1 (by omega)).trans z),h.count_unique
      ((cp 2 (by omega)).trans (d.agree 2 le_rfl).symm)⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d k : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma cuts (top : spanLabel e i = Q (cap w C S))
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    ∃ t s, spanLabel e t = Q 1 ∧ k ≤ s ∧
      ForkAt w A (e i) (e (i+1)) (e t) (e (t+1)) s := by
  have lt := (h.rank.lower j i).mpr ⟨k,f⟩
  rw [top,← h.again] at lt
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,u,q,r,_,v⟩ := h.rank.bid h.finite off h.text3 h.cheap lt 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have same := (v.agree 2 le_rfl).trans (h.again.trans top.symm)
  have eq := forkUnique (h.relocate v.initial same rfl) f
  have cmp := v.win.fork
  rw [show a+2-1 = a+1 by omega] at cmp
  exact ⟨a+1,s,(v.agree 1 (by omega)).trans h.once,by have := v.win.pay.shift; omega,
    h.relocate cmp same rfl⟩
lemma early (top : spanLabel e i = Q (cap w C S))
    (r : Tour w A C (e i) (e (i+1)) c)
    (lt : c < d) (hit : C.ends w d)
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    e i+k < d := by
  obtain ⟨t,s,one,le,fo⟩ := h.cuts top f
  have cnt := h.winner one
  obtain ⟨x,u⟩ := h.positive (i := t) (by omega)
  have last := singleton_exit u cnt
  have size := r.out.unique h.best.toBestPair u.out
  have := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have := fo.before
  by_contra! bad
  have move := moveEnd fo.common hit (by omega) (by omega)
  exact last.empty _ (by omega) (by omega) move
end Bank

lemma glue_prefix {a b t u x z : ℤ}
    (p : SameReturn w a b t u) (q : SameReturn w b x u z) (_lo : a ≤ b) :
    SameReturn w a x t z := by
  have := p.1
  have := q.1
  refine ⟨by omega,?_⟩
  intro i hi le
  by_cases short : i < b-a
  · exact p.2 i hi short
  rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
  exact q.2 _ (by omega) (by omega)
lemma before_split {a b t u x z g l : ℤ}
    (p : SameReturn w a b t u) (q : Split w b x u z k) (lo : a ≤ b)
    (v : ReturnTo w A a g) (r : ReturnTo w A t l) (fit : x ≤ g) (fit' : z ≤ l) :
    ForkAt w A a g t l (b-a+k) := by
  have := p.1
  have := q.nn
  have := q.bound
  have := q.before
  refine ⟨v,r,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i hi le
    by_cases short : i < b-a
    · exact p.2 i hi short
    rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
    exact q.common _ (by omega) (by omega)
  · rw [show a+(b-a+k) = b+k by omega,q.high]
  rw [show t+(b-a+k) = u+k by omega,q.low]
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a : ℤ} {e f : ℕ → ℤ} {price Q y : Seq} {i j n k m : ℕ}
namespace Stream
variable (h : Stream w C A S R B M L f)
include h
lemma through_run (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (le : k ≤ n) :
    LiveSpan w C A (f (i+k)) a := by
  induction k with
  | zero => exact v
  | succ k ih =>
    have past := ih (by omega)
    have u := h.run_tail p (k := k) (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at u
    obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
    have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
    subst b
    exact s.piece
lemma last_direct (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) : Direct w C A (f (i+n)) a := by
  have step := h.through_run v p le_rfl
  have u := h.run_tail p le_rfl
  rw [Nat.sub_self] at u
  obtain ⟨c,r⟩ := h.positive (h.run_zero.mp u)
  have eq := step.1.toNextEnd.unique r.out.toChange.toUntilEnd.toNextEnd
  subst c
  exact r.out
lemma next_self (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (lt : k < n) :
    Edge w C A false false (f (i+k)) (f (i+k+1)) ∧ f (i+k+1) < a := by
  have past := h.through_run v p lt.le
  have u := h.run_tail p lt.le
  rw [show n-k = n-(k+1)+1 by omega] at u
  obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
  have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
  subst b
  exact ⟨step_of_slice s,s.internal⟩
lemma agree_run (same : ∀ t < k, spanLabel f (i+t) = spanLabel f (j+t)) :
    SameReturn w (f i) (f (i+k)) (f j) (f (j+k)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero]
    refine ⟨by omega,?_⟩
    intro d l r
    omega
  | succ k ih =>
    exact glue_prefix (ih (fun t lt => same t (by omega)))
      ((h.literal.code _ _).mp (same k (by omega))) (h.strict.monotone (by omega))
lemma visit (b : Stream w A C R S B M L e) (small : n < cap w C S) :
    ∃ i j, counts w C e i = n+1 ∧
      Tour w A C (e i) (e (i+1)) (f j) ∧ RunAt w C A f j n := by
  obtain ⟨N,base⟩ := b.toTrace.beyond (f 0)
  obtain ⟨i,large,eq⟩ := b.realize (n := n+1) (by omega) small N
  obtain ⟨c,v⟩ := b.positive (i := i) (by omega)
  obtain ⟨j,_,hit⟩ := h.locateA (i := 0) v.out.hit
    ((base.trans (b.strict.monotone large)).trans v.out.later.le)
  subst c
  exact ⟨i,j,eq,v,_,v.back,(tour_tally v).symm.trans eq⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq} {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma no_cut (r : Stream w C A S R B M L f) (sw : Switches w C A)
    (top : spanLabel e i = Q (cap w C S))
    (u : Tour w A C (e i) (e (i+1)) (f j)) (next : RunAt w C A f j m)
    (v : RunAt w C A f k (n+1))
    (cp : ∀ t ≤ n, spanLabel f (k+t) = spanLabel f (j+t)) : m ≤ n+1 := by
  by_contra! bad
  obtain ⟨a,b,_,p,q⟩ := r.visit h.toStream (r.run_bound v)
  have agree : SameReturn w (f j) (f (j+(n+1))) (f b) (f (b+(n+1))) := by
    apply r.agree_run
    intro t lt
    have x := r.run_tail v lt.le
    have z := r.run_tail q lt.le
    rw [show n+1-t = n-t+1 by omega] at x z
    exact (cp t (by omega)).symm.trans (r.run_label x z)
  have full := glue_prefix (direct_same h.best.toBestPair u.out p.out) agree u.out.later.le
  obtain ⟨self,fit⟩ := r.next_self u.back next bad
  have last := r.last_direct p.back q
  obtain ⟨d,s⟩ := switch_law r.toBoth sw (r.late _) (r.late _)
    self (Edge.of_change last.toChange)
  have fo := before_split full s
    (u.out.later.le.trans (r.strict.monotone (by omega))) (h.step i) (h.step a) fit.le le_rfl
  have early := h.early top u (r.strict (by omega : j < j+(n+1))) (r.step _).start fo
  have := s.nn
  omega
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq}
  {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma above_top (maxi : spanLabel e j = Q (cap w C S))
    (lt : price (spanLabel e j) < price (spanLabel e i)) :
    counts w C e i = 0 ∨ 1 < counts w C e i ∧ counts w C e i < cap w C S := by
  rw [maxi] at lt
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|p
  · exact Or.inl z
  rw [h.names _ p] at lt
  have le := h.count_bound i
  have ne : counts w C e i ≠ cap w C S := fun eq => by rw [eq] at lt; omega
  have gt : counts w C e i ≠ 1 := by
    intro eq
    rw [eq] at lt
    have u := h.minimum j
    rw [maxi] at u
    omega
  exact Or.inr ⟨by omega,by omega⟩
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
def Payment (w : Line) (A C : Marker) (e : ℕ → ℤ) (k m b : ℕ) (s : ℤ) : Prop :=
  ∃ i j u, counts w C e i = k ∧ counts w C e j = m ∧ counts w C e u = b ∧
    ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)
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
open F1Rows F3Trace
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem duet : ∃ δ, Duet w A C R S B M L e price Q 1 δ := by
  have hi : 1 < cap w C S := h.cap_two
  have ne : y 2 ≠ Q 1 := by rw [h.again]; exact (h.order h.pos hi le_rfl).ne'
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid h.text3 h.cheap ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once d
  have cmp := d.win.fork
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+2-1 = a+1 by omega] at cmp cp back
  have win := (d.agree 1 (by omega)).trans h.once
  have before := h.peak_count (i := a) ((d.agree 0 (by omega)).trans h.top)
  have size := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  refine ⟨s,h.toBook,hi,by have := d.win.pay.inside; omega,?_,?_⟩
  · intro j k eq gt
    rw [show 2*p-s = 2*(Q 1 : ℤ)-s by omega] at cp
    exact h.switchK (i := a+1) (j := a) cp.swapEnds
      (by rw [h.winner win,before]; exact hi) (win.trans eq.symm)
      (by rw [h.winner win]; exact gt)
  rw [← h.again]
  refine h.firstAt h.text3 h.cheap ne ?_
  intro b j l' p' s' f' q' r' v
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have second := v.win.fork
  rw [show b+2-1 = b+1 by omega] at second ⊢
  exact ⟨(v.agree 1 (by omega)).trans h.once,
    forkUnique second (h.relocate cmp
      ((d.agree 2 le_rfl).trans (v.agree 2 le_rfl).symm)
      ((d.agree 1 (by omega)).trans (v.agree 1 (by omega)).symm))⟩
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {i j k m t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma self_clip (p : Payment w A C e k m 0 s) (lt : k < m) : m = k+1 := by
  obtain ⟨i,j,u,left,right,zero,fo,cp⟩ := p
  obtain ⟨x,visit⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,r⟩ := h.zero zero
  have edge := step_of_slice r
  have cross := Edge.of_change visit.out.toChange
  have short := (edge.split_self h.best.toEndPair cross fo).before
  obtain ⟨t,v,dep,limit⟩ := h.exactBoundary (i := i) (j := j) (by omega)
  have cut := (limit _ cp.copy).2
  have start : e j < t := by
    have := h.best.apart _ _ (h.step j).start v.1.fromA
    have := h.best.left.pos
    have := h.best.right.pos
    have := (h.step j).later
    by_contra! bad
    have := v.1.first _ (by omega : t < e j) (h.step j).start
    omega
  have early := visit.out.first _ start v.1.fromA
  have eq : t = x := by
    by_contra! ne
    have := h.best.right.distance visit.out.hit v.1.fromA (by omega)
    omega
  subst t
  have same := (tour_tally visit).trans dep
  exact right.symm.trans (same.trans (by rw [left]))
end Stream

namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma escape (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z (t+3))
    (top : z t = Q (cap w C S)) (win : z (t+1) = Q 1)
    (end_ : spanLabel e i = z (t+2))
    (up : price (Q (cap w C S)) < price (z (t+2))) :
    counts w C e i = 0 := by
  obtain ⟨j,_,eq⟩ := h.counted (n := cap w C S) (by have := h.cap_two; omega) le_rfl 0
  rcases h.above_top (i := i) eq (by rwa [eq,end_]) with done|⟨gt,small⟩
  · exact done
  apply False.elim
  apply small.ne
  apply h.basin p mid gt
  intro N
  obtain ⟨a,late,g⟩ := live N
  refine ⟨a+t,by omega,h.peak_count ((g t (by omega)).trans top),?_,?_⟩
  · rw [Nat.add_assoc]
    exact h.winner ((g (t+1) (by omega)).trans win)
  rw [Nat.add_assoc]
  exact h.count_unique ((g (t+2) (by omega)).trans end_.symm)
end Bank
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
open F1Rows F3Trace
open F1Rows.Projection

structure Gleam (w : Line) (A C : Marker) (L B a d u : ℤ) : Prop where
  hit : C.ends w u
  before : u < a
  prior : ∀ {t b}, L ≤ t → Edge w A C b true t u → b = true ∧ t-C.len < u-d
  exit : ∃ p, ExitAt w a p ∧ 2*B ≤ a-3*p ∧ a-3*p = u-d
def Leg (w : Line) (A C : Marker) (d : ℤ) : Prop :=
  ∀ ⦃a b⦄, Direct w A C a b → b-a = d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b d y f p s : ℤ}
lemma Both.leg (h : Both w A C R S B M L) : ∃ d, Leg w A C d := by
  obtain ⟨a,b,_,u⟩ := direct_exists h.best.toLivePair h.ready
  exact ⟨b-a,fun _ _ r => r.unique h.best.toBestPair u⟩
lemma Both.gleam (h : Both w A C R S B M L) (dur : Leg w A C d)
    (q : ReturnPayment w A a b 0 p 0 f B) (late : L < a-3*p)
    (r : Tour w A C (a-p) f y) : Gleam w A C L B a d (y-2*p) := by
  have size := dur r.out
  have := q.before
  have := q.inside
  have := r.out.later
  have := r.back.1.later
  have := h.base
  have := h.actual.bp
  have restore : Restored w (y-2*p) y d := by
    have cu := q.endpoint.least.1
    have low := q.fork.low
    rw [add_zero] at cu low
    rw [show d = y-2*p-(a-3*p) by omega]
    exact restoreBefore (t := a-3*p) h.actual (by omega) (p := p)
      (by rwa [sub_add_cancel]) (by rwa [show a-3*p+2*p = a-p by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  refine ⟨r.out.hit.transfer restore.copy.flip (by omega),by omega,?_,p,
    by simpa only [add_zero] using q.endpoint,by omega,by omega⟩
  intro t v lt edge
  cases v
  · have z := edge.direct h.ready (lt.trans edge.lt.le)
    have eq := dur z
    have tail := h.best.toBestPair.chain z.span r.out.span (by omega)
    have := h.best.left.pos
    have := restore.le (tail.sub (show d+1 ≤ y-2*p-t+A.len by omega))
      (by rw [show y-(d+1) = a-p-1 by omega]; exact r.out.fromA.low h.best.left)
    omega
  have z : Edge w C A false false t (y-2*p) := edge.flip
  have := (z.suffix h.flip.best h.actual h.ac h.left h.ready.flip lt r.out).2.1
  exact ⟨rfl,by omega⟩
lemma Bright.no_slide (v : Bright w A C L) (h : Both w A C R S B M L)
    (now : Edge w A C false false a b) (q : ReturnPayment w A a b 0 p s f B)
    (late : L < a+s-3*p) : s = 0 ∧ ∃ y, Tour w A C (a-p) f y := by
  have := q.inside
  have := q.fork.nn
  rcases h.casesOf q.copied (by omega) with ⟨_,z⟩|⟨y,r⟩
  · have eq := v.same (by omega) (by omega) now (step_of_slice z)
    have := eq.2 s q.fork.nn (by have := q.fork.bound; omega)
    have := q.fork.high
    have := q.fork.low
    omega
  refine ⟨?_,y,r⟩
  by_contra! bad
  have cp := q.fork.common 0 le_rfl (by omega)
  rw [add_zero,add_zero] at cp
  have := v.high (by omega) now
  have := v.low r.out
  omega

theorem Bright.supply (v : Bright w A C L) (h : Both w A C R S B M L)
    (dur : Leg w A C d) {N : ℤ} (start : L ≤ N) :
    ∃ T, ∀ {a b}, T ≤ a → Edge w A C false false a b →
      ∃ u, N < u ∧ N < u-d ∧ Gleam w A C L B a d u := by
  obtain ⟨T,_,give⟩ := h.actual.late_payments N
  obtain ⟨t,u,lt,m⟩ := direct_exists h.best.toLivePair h.ready
  obtain ⟨c,r⟩ := h.best.oftenA.next t
  refine ⟨max T N,?_⟩
  intro a b la now
  have fork : ForkAt w A a b t c 0 := by
    have := now.lt
    have := r.later
    exact ⟨now.self,⟨r,m.fromA⟩,le_rfl,by omega,by omega,by intro _ l k; omega,
      by rw [add_zero]; exact v.high (by omega) now,by rw [add_zero]; exact v.low m⟩
  obtain ⟨p,s,f,q,late⟩ := give A a b t c 0 (by omega) (h.base.trans lt)
    h.best.left h.best.oftenA fork
  obtain ⟨rfl,y,z⟩ := v.no_slide h now q (by omega)
  have := dur z.out
  have := z.out.later
  exact ⟨_,by omega,by omega,h.gleam dur q (by omega) z⟩
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
def couple (x : ℕ → Bool) (i : ℕ) := (x i,x (i+1))
abbrev glint (x : ℕ → Bool) (i : ℕ) := x i = x (i+1)
def sourceCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)

structure Glow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, Tape w A C e x where
  initial : L ≤ e 0
  signs : ∀ b, Bright w (tag A C b) (tag C A b) L
  lengths : ∀ b, Leg w (tag A C b) (tag C A b) (d (!b))
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v : Bool}
lemma Edge.on_self (h : Edge w A C v v t u) :
    Edge w (tag A C v) (tag C A v) false false t u := by
  cases v
  · exact h
  exact h.flip
lemma Edge.on_turn (h : Edge w A C v (!v) t u) :
    Edge w (tag A C v) (tag C A v) false true t u := by
  cases v
  · exact h
  exact h.flip
lemma bool_other {b c : Bool} (ne : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma late (i : ℕ) : L ≤ e i := h.initial.trans (h.toTape.strict.monotone (Nat.zero_le i))
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.toTape.hit i).low (hard h.best.toEndPair _)
lemma paid_edge (p : glint x i) :
    Edge w (tag A C (x i)) (tag C A (x i)) false false (e i) (e (i+1)) := by
  have u := h.edge i
  unfold glint at p
  rw [← p] at u
  exact u.on_self
lemma free_edge (p : ¬ glint x i) :
    Direct w (tag A C (x i)) (tag C A (x i)) (e i) (e (i+1)) := by
  have u := h.edge i
  rw [bool_other p] at u
  exact u.on_turn.direct (on_side h.toBoth _).ready (h.late _)
lemma spells : Spells w e (couple x) := by
  intro i j eq
  have start : x i = x j := congrArg Prod.fst eq
  have stop : x (i+1) = x (j+1) := congrArg Prod.snd eq
  have mode : glint x i ↔ glint x j := by unfold glint; rw [start,stop]
  by_cases z : glint x i
  · have left := h.paid_edge z
    rw [start] at left
    exact (h.signs _).same (h.late _) (h.late _) left (h.paid_edge (mode.mp z))
  have left := h.free_edge z
  rw [start] at left
  exact direct_same (on_side h.toBoth _).best.toBestPair left
    (h.free_edge (mt mode.mpr z))
lemma free_low (i : ℕ) (p : ¬ glint x j) : Lower w e e i j := by
  exact ⟨le_rfl,by intro _ l r; omega,
    by rw [sub_self,add_zero]; exact (h.signs _).low (h.free_edge p)⟩
lemma differs (ip : 0 < i) (jp : 0 < j)
    (prev : couple x (i-1) = couple x (j-1)) (ne : couple x i ≠ couple x j) :
    (glint x i ∧ Lower w e e i j) ∨ (glint x j ∧ Lower w e e j i) := by
  have start : x (i-1+1) = x (j-1+1) := congrArg Prod.snd prev
  rw [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp] at start
  have bad : x (i+1) ≠ x (j+1) := fun eq => ne (Prod.ext start eq)
  by_cases s : glint x i
  · exact Or.inl ⟨s,h.free_low i (fun z => bad (s.symm.trans (start.trans z)))⟩
  right
  refine ⟨?_,h.free_low j s⟩
  by_contra f
  exact bad ((bool_other s).trans (by rw [start,← bool_other f]))
end Glow
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u a k : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v b : Bool}
lemma prior_side (g : Gleam w (tag A C v) (tag C A v) L B a k u)
    (late : L ≤ t) (q : Edge w A C b (!v) t u) :
    b = !v ∧ t-(tag A C b).len < u-k := by
  cases v
  · obtain ⟨eq,z⟩ := g.prior late q
    rw [eq]
    exact ⟨rfl,z⟩
  obtain ⟨eq,z⟩ := g.prior late q.flip
  have zero : b = false := by cases b <;> simp_all
  rw [zero]
  exact ⟨rfl,z⟩
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma record (lo : e 0 < u) (start : e 0 < u-d (!x i))
    (g : Gleam w (tag A C (x i)) (tag C A (x i)) L B (e i) (d (!x i)) u) :
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have hit : (tag A C (!x i)).ends w u := by rw [neg_tag]; exact g.hit
  obtain ⟨m,eq,label⟩ := h.toTape.cover h.best.toEndPair hit lo.le
  cases m with
  | zero => exact (lo.ne eq).elim
  | succ j =>
    have q := h.edge j
    rw [eq,label] at q
    obtain ⟨side_,bound⟩ := prior_side g (h.late j) q
    have earlier := h.toTape.strict.lt_iff_lt.mp (eq.trans_lt g.before)
    have cut : sourceCut e x d j = u-d (!x i) := by unfold sourceCut; rw [eq,side_]
    refine ⟨j,by omega,side_.trans label.symm,?_,?_⟩
    · rw [cut]
      rcases Nat.eq_zero_or_pos j with z|p
      · rw [z, Nat.zero_sub]
        exact start.le
      have room := space h.best.toEndPair (h.toTape.hit (j-1)) (h.toTape.hit j)
        (h.toTape.strict (by omega))
      exact (room.trans bound.le)
    rw [cut]
    exact g.exit
lemma supply : ∃ n, ∀ i ≥ n, glint x i →
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have give (v : Bool) := (h.signs v).supply (on_side h.toBoth v) (h.lengths v) h.initial
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi p
  have := h.toTape.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  obtain ⟨_,lo,start,g⟩ := ready _ late (h.paid_edge p)
  exact h.record lo start g

theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.supply
  have := h.base
  have := h.initial
  have := h.actual.bp
  have ledger : Ledger w e e (sourceCut e x d) (couple x) (fun _ => ()) (glint x) B n := by
    refine ⟨h.toTape.strict,by omega,h.spells,h.start_low,?_,
      fun _ _ a b => h.differs (by omega) (by omega),?_⟩
    · intro i hi p
      obtain ⟨j,r⟩ := pay i hi p
      exact ⟨j,rfl,r⟩
    intro i j _ _ _ _ _
    refine ⟨by omega,1,by omega,h.start_low i,?_⟩
    intro k lk hk
    rw [show k = -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,h.start_low,h.start_low]
  exact ledger.impossible h.actual
end Glow

theorem no_bright (h : Both w A C R S B M L)
    (p : Bright w A C L) (q : Bright w C A L) : False := by
  obtain ⟨t,r⟩ := h.best.oftenA.next L
  obtain ⟨e,x,eq,_,v⟩ := build (b := false) h.best.toLivePair r.hit
  obtain ⟨a,g⟩ := h.leg
  obtain ⟨c,f⟩ := h.flip.leg
  have z : Glow w A C R S B M L e x (side c a) := by
    refine ⟨h,v,by rw [eq]; exact r.later.le,?_,?_⟩
    · intro b
      cases b
      · exact p
      exact q
    intro b
    cases b
    · exact g
    exact f
  exact z.impossible

theorem both_low (h : Both w A C R S B M L)
    (p : Switches w A C) (q : Switches w C A) : Shadow w A L ∧ Shadow w C L := by
  rcases h.dusk p q with x|x
  · exact ⟨x,h.flip.coupled q p x⟩
  rcases h.flip.dusk q p with y|y
  · exact ⟨h.coupled p q y,y⟩
  exact (no_bright h x y).elim
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {m j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem paid (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (more : 2 < cap w C S) :
    ∃ s, Payment w A C e 2 (cap w C S) 0 s := by
  obtain ⟨δ,d⟩ := h.duet
  obtain ⟨z,a,i,l,P,s,f,v,_,head,_,_,_,top,win,u⟩ :=
    d.payTwo (k := 2) (by omega) more
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have last := h.escape (t := 4) p mid v top win (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  exact ⟨s,a,a+4,a+6,h.identifies (by omega) more.le ((u.agree 0 (by omega)).trans head),
    h.peak_count ((u.agree 4 (by omega)).trans top),last,split,cp⟩

theorem three (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m) :
    cap w C S ≤ 3 := by
  rcases le_or_gt (cap w C S) 2 with le|more
  · omega
  obtain ⟨s,paid⟩ := h.paid p mid more
  exact (h.self_clip paid more).le
end Bank

theorem Both.at_high (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A j m) (one : 2 ≤ j) (mid : 2 ≤ m) :
    ∃ e price Q y, Bank w A C R S B M L e price Q y ∧
      Three w C A (cap w C S) m 1 ∧ cap w C S ≤ 3 := by
  obtain ⟨_,low⟩ := both_low h.flip other sw
  obtain ⟨H,p⟩ := preferred_exists h.flip
  have eq := (p.one_iff h.flip).mpr other
  subst H
  have ref := (v.extend h.flip p mid).promote h.flip (by omega) mid
  obtain ⟨e,r,Q,b⟩ := h.both_sides sw other
  obtain ⟨y,g⟩ := b.bank low ref mid
  exact ⟨e,r,Q,y,g,ref,g.three ref mid⟩
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q 1 δ)
include h

/- The six-trip case -/

lemma gate_test (lo : 3 ≤ t) (hi : t ≤ 6)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (pre : ∀ j, 0 < j → j < t → z j = if j % 2 = 0 then Q (cap w C S) else Q 1)
    (b : Bid w A e (spanLabel e) z a t i l p s f B q r) :
    q = 1 ∨ t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have := b.positive
  by_cases small : q = 1
  · exact Or.inl small
  right
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,pre q (by omega) (by omega)] at eq
    split at eq
    · exact top eq
    exact one eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have maxi : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.peak_count cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])

theorem gate_bid (live : Often (spanLabel e) z 7)
    (cheap : ∀ j, 3 ≤ j → j < 7 → Cheapest (spanLabel e) price z j)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (win : z 1 = Q 1) (next : z 2 = Q (cap w C S)) :
    ∃ a i l p s f, z 4 = Q (cap w C S) ∧ z 5 = Q 1 ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  have pre : ∀ j, 0 < j → j < 6 → z j = if j % 2 = 0 then Q (cap w C S) else Q 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro pos hi
      by_cases first : j = 1
      · subst j
        exact win
      by_cases second : j = 2
      · subst j
        exact next
      have old : ∀ k, 0 < k → k < j → z k = if k % 2 = 0 then Q (cap w C S) else Q 1 :=
        fun k gt lt => ih k lt gt (by omega)
      have v : Routine w A e price z B j := by
        refine ⟨live.shortenWord (by omega),cheap _ (by omega) (by omega),?_⟩
        intro a i l p s f q r b
        exact (h.gate_test (by omega) (by omega) one top old b).resolve_right (by omega)
      rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl|rfl|rfl
      · exact h.takeW (t := 1) v win next
      · exact h.takeN (t := 2) next (old 3 (by omega) (by omega)) h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q 1 := pre 5 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live win next (pre 3 (by omega) (by omega)) four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,cheap 6 (by omega) (by omega),?_⟩
  intro a i l p s f q r b
  rcases h.gate_test (by omega) le_rfl one top pre b with eq|⟨_,rfl,rfl⟩
  · exact eq
  exact (bad ⟨a,i,l,p,s,f,four,five,b⟩).elim
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem no_gate (p₀ : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z n) (fit : t+2 < n)
    (prev : z t = spanLabel e j) (self : counts w C e j = 0)
    (win : z (t+1) = Q 1) (peak : z (t+2) = Q (cap w C S)) : False := by
  obtain ⟨δ,d⟩ := h.duet
  have seed := live.shift (i := t) (k := 3) (by omega)
  obtain ⟨x,v,old,least⟩ := seed.walk h.finite price (k := 7) (by omega)
  have head : x 0 = spanLabel e j := (old 0 (by omega)).trans prev
  have one : x 0 ≠ Q 1 := fun eq => by
    have := h.winner (head.symm.trans eq)
    omega
  have top : x 0 ≠ Q (cap w C S) := fun eq => by
    have := h.peak_count (head.symm.trans eq)
    have := h.cap_two
    omega
  obtain ⟨a,i,l,p,s,f,four,five,u⟩ := d.gate_bid v least one top
    ((old 1 (by omega)).trans win) ((old 2 (by omega)).trans peak)
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,four] at up
  have last := h.escape (t := 4) p₀ mid v four five (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  have pay : Payment w A C e 0 (cap w C S) 0 s :=
    ⟨a,a+4,a+6,(h.count_unique ((u.agree 0 (by omega)).trans head)).trans self,
      h.peak_count ((u.agree 4 (by omega)).trans four),last,split,cp⟩
  have := h.cap_two
  have := h.self_clip pay (by omega)
  omega
end Bank
end Alternating


end OMA.CurlingR3H2R1H4
