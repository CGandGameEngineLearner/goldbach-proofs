import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3539040
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353904, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
section
namespace F1Rows
variable {w : Line} {A C : Marker} {R S : Row}
variable {B M t x y u a b c p q i j k N : ℤ}

structure Entry (w : Line) (A C : Marker) (a b c t u : ℤ) : Prop where
  self : Slice w A C a b c
  switched : Direct w C A u (t-(c-b))
  retained : Tail w w c t (c-a)
  live : (Marker.mk t (c-a+A.len)).recurs w
  short : u-C.len < t-(c-a)

theorem Slice.entry (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats) (n : ℤ) :
    ∃ t u, n ≤ t ∧ Entry w A C a b c t u := by
  obtain ⟨m,r⟩ := ready v g.toLivePair
  obtain ⟨j,live⟩ := v.recurrent_tail (c-a+A.len)
  obtain ⟨t,u,late,tail,_,step,small⟩ := h.first g v row repeatC (max n (max j (m+(c-b))))
  exact ⟨t,u,by omega,h,⟨step,(r.ca (by omega) step.toUntilEnd).2⟩,
    tail,live t (by omega) _ le_rfl,small⟩
lemma Entry.hit (h : Entry w A C a b c t u) (g : EndPair w A C) :
    (piece A b c).ends w t := by
  have room := (h.self.room g).1
  exact h.retained.sub (show c-b+A.len ≤ c-a by omega)
lemma Entry.differ (h : Entry w A C a b c t u) (g : EndPair w A C) :
    ¬ Tail w w c t (min (c-a+A.len) (t-u+C.len)) := by
  intro agree
  have pa := g.left.pos
  have pc := g.right.pos
  have earlier := h.self.next.later
  have stop := h.self.internal
  have begin_ := h.switched.later
  have left := h.short
  rcases le_total (c-a+A.len) (t-u+C.len) with le|le
  · rw [min_eq_left le] at agree
    have moved := h.self.span.1.transfer g agree
    have := g.apart _ _ moved.fromA h.switched.fromA
    have := h.switched.first _ (show u < t-(c-a) by omega) moved.fromA
    omega
  · rw [min_eq_right le] at agree
    have moved := h.switched.fromA.copy agree.flip (by omega) (by omega)
    have := g.apart _ _ h.self.span.1.fromA moved
    have := h.self.span.1.first _ (show a < c-(t-u) by omega) moved
    omega
lemma Entry.close (h : Entry w A C a b c t u) (g : StrongPair w A C) :
    NearEnds w (piece A b c) (min (c-a+A.len) (t-u+C.len)) := by
  let m := min (c-a+A.len) (t-u+C.len)
  have limit : m ≤ c-a+A.len := min_le_left _ _
  have size := h.self.room g.toEndPair
  have long := h.switched.toChange.toUntilEnd.room g.toEndPair.flip
  have pa := g.left.pos
  have pc := g.right.pos
  have lo : c-b+A.len ≤ m := by dsimp [m]; omega
  have same := agree_or_close (d := m) g (h.self.hard g.toEndPair) (by omega) lo
    ((piece A b c).here w) (h.hit g.toEndPair)
    (tail_recur h.self.span.2 ((Marker.mk c m).here w) limit)
    (tail_recur h.live ((Marker.mk t m).here w) limit)
  exact same.resolve_left (h.differ g.toEndPair)
lemma Entry.twice (h : Entry w A C a b c t u) (g : StrongPair w A C)
    (r : Ready w A C N) (n : ℤ) :
    ∃ x y, n ≤ x ∧ x < y ∧ y-x = t-u ∧ t-u < c-a+A.len ∧
      (piece A b c).ends w x ∧ (piece A b c).ends w y ∧
      Change w C A x (y-(c-b)) := by
  obtain ⟨x,y,hi,lt,sm,s,e⟩ := h.close g (max n N)
  have endC := (h.self.piece.1.clean g.toEndPair).occurs s
  have shape := (h.self.gap g.toBestPair h.switched r (by omega) lt endC e).2
    (by omega) (by omega)
  exact ⟨x,y,by omega,lt,by omega,by omega,s,e,shape.2⟩
lemma Entry.matching (h : Entry w A C a b c t u) (g : StrongPair w A C)
    (r : Ready w A C N) (atX : (piece A b c).ends w x)
    (live : (Marker.mk x (t-u)).recurs w) : Tail w w c x (t-u) := by
  obtain ⟨_,_,_,_,_,lt,_⟩ := h.twice g r N
  have close := h.self.spaced g.toBestPair h.switched r
  rw [show c-b+(t-(c-b)-u) = t-u by omega] at close
  have room := h.self.room g.toEndPair
  have pa := g.left.pos
  have pc := g.right.pos
  have size := h.switched.toChange.toUntilEnd.room g.toEndPair.flip
  have fits : (piece A b c).len ≤ t-u := by
    change c-b+A.len ≤ t-u
    omega
  have prior : (Marker.mk c (t-u)).recurs w :=
    tail_recur h.self.span.2 ((Marker.mk c (t-u)).here w) lt.le
  exact (agree_or_close g (h.self.hard g.toEndPair) (by omega) fits
    ((piece A b c).here w) atX prior live).resolve_right close

theorem Slice.suffix (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats)
    (d : Direct w C A p q) :
    b-a < q-p+C.len ∧ q-p < b-a+A.len ∧
    Tail w w b q (max (b-a) (q-p)) := by
  obtain ⟨t,u,_,e⟩ := h.entry g v row repeatC 0
  obtain ⟨n,r⟩ := ready v g.toLivePair
  have eq := e.switched.unique g.toBestPair.flip d
  obtain ⟨_,_,_,_,_,lt,_⟩ := e.twice g r n
  have small := e.short
  have raw := e.matching g r (e.hit g.toEndPair)
    (tail_recur e.live ((Marker.mk t (t-u)).here w) lt.le)
  have ac := h.internal
  have bound := g.right.pos
  have both : Tail w w c t (max (c-a) (t-u)) := by
    rcases le_total (c-a) (t-u) with le|le
    · rw [max_eq_right le]
      exact raw
    rw [max_eq_left le]
    exact e.retained
  have sub : Tail w w b (t-(c-b)) (max (b-a) (q-p)) := by
    intro i l z
    have hit := both (i-(c-b)) (by omega) (by omega)
    rwa [show c+(i-(c-b)) = b+i by omega,show t+(i-(c-b)) = t-(c-b)+i by omega] at hit
  have change_ := g.toBestPair.flip.chain e.switched.span d.span eq.le
  exact ⟨by omega,by omega,sub.trans (change_.sub (by omega))⟩

theorem Slice.doubled (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats)
    (d : Direct w C A p q) (n : ℤ) :
    ∃ x y, n ≤ x ∧ x < y ∧ y-x = c-b+(q-p) ∧
      UntilEnd w A C (x-(c-b)) x ∧ UntilEnd w A C (y-(c-b)) y ∧
      Change w C A x (y-(c-b)) ∧ Tail w w x y (y-x) := by
  obtain ⟨t,u,_,e⟩ := h.entry g v row repeatC 0
  obtain ⟨i,r⟩ := ready v g.toLivePair
  have eq := e.switched.unique g.toBestPair.flip d
  obtain ⟨l,live⟩ := v.recurrent_tail (t-u)
  obtain ⟨x,y,late,lt,dist,_,atX,atY,jump⟩ := e.twice g r (max n l)
  have same := (e.matching g r atX (live _ (by omega) _ le_rfl)).flip.trans
    (e.matching g r atY (live _ (by omega) _ le_rfl))
  exact ⟨x,y,by omega,lt,by omega,h.piece.1.transfer g.toEndPair atX,
    h.piece.1.transfer g.toEndPair atY,jump,by rwa [dist]⟩
end F1Rows
end

namespace F3Trace
open CurlingWords
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {D price : ℕ → ℕ}
  {B M a b c d u v i j r s : ℤ}
lemma forkChain (h : ForkAt w A a b c d r) (k : ForkAt w A c d u v s) :
    ForkAt w A a b u v (min r s) := by
  have rn := h.nn
  have sn := k.nn
  have ra := h.bound
  have sv := k.before
  refine ⟨h.left,k.right,by omega,by omega,by omega,?_,?_,?_⟩
  · intro t lo hi
    exact (h.common t lo (by omega)).trans (k.common t lo (by omega))
  · rcases le_or_gt r s with le | gt
    · rw [min_eq_left le]
      exact h.high
    rw [min_eq_right gt.le, h.common s sn gt, k.high]
  rcases le_or_gt s r with le | gt
  · rw [min_eq_right le]
    exact k.low
  rw [min_eq_left gt.le, ← k.common r rn gt, h.low]
lemma forkMove (h : ForkAt w A a b c d s)
    (left : ReturnTo w A i j) (right : ReturnTo w A u v)
    (x : SameReturn w a b i j) (y : SameReturn w c d u v) :
    ForkAt w A i j u v s := by
  have bound := h.bound
  have before := h.before
  have xl := x.1
  have yl := y.1
  refine ⟨left,right,h.nn,by omega,by omega,?_,?_,?_⟩
  · intro t lo hi
    exact (x.2 t lo (by omega)).symm.trans
      ((h.common t lo hi).trans (y.2 t lo (by omega)))
  · exact (x.2 s h.nn (by omega)).symm.trans h.high
  exact (y.2 s h.nn (by omega)).symm.trans h.low

structure Ranked (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) : Prop
    extends Coding w A e D where
  lower : ∀ i j, price (D i) < price (D j) ↔
    ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s
  separates : ∀ i j, price (D i) = price (D j) → D i = D j

def RankedSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) : Prop :=
  (CodingSpec w A e D) ∧
  (∀ i j, price (D i) < price (D j) ↔
    ∃ s, ForkAtSpec w A (e j) (e (j+1)) (e i) (e (i+1)) s) ∧
  (∀ i j, price (D i) = price (D j) → D i = D j)

lemma Ranked.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) :
    Ranked w A e D price ↔ RankedSpec w A e D price := by
  unfold RankedSpec
  simp only [← Coding.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

namespace Coding
variable (h : Coding w A e D)
include h
lemma compare (act : Actual w B M) (base : 4*B ≤ e 0)
    (i j : ℕ) (ne : D i ≠ D j) :
    ∃ s, ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s ∨
      ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s :=
  act.fork h.hard (h.step i) (h.step j)
    (base.trans (h.strict.monotone (Nat.zero_le _)))
    (base.trans (h.strict.monotone (Nat.zero_le _)))
    (fun eq => ne ((h.code i j).mpr eq))

theorem prices (finite : FiniteLetters D) (act : Actual w B M)
    (base : 4*B ≤ e 0) : ∃ price, Ranked w A e D price := by
  classical
  obtain ⟨K, cap⟩ := finite
  let rel (x y : ℕ) := ∃ i j, D i = x ∧ D j = y ∧
    ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s
  have move (i j : ℕ) (lt : rel (D i) (D j)) :
      ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s := by
    obtain ⟨a,b,lo,hi,t,f⟩ := lt
    exact ⟨t,forkMove f (h.step j) (h.step i)
      ((h.code b j).mp hi) ((h.code a i).mp lo)⟩
  let below (x : ℕ) := (Finset.range K).filter (fun y => rel y x)
  let cost (x : ℕ) := (below x).card
  have price_lt (i j : ℕ) (t : ℤ)
      (f : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) t) :
      cost (D i) < cost (D j) := by
    apply Finset.card_lt_card
    constructor
    · intro x hx
      obtain ⟨inK, r⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨inK, ?_⟩
      obtain ⟨a,b,ha,hb,s,g⟩ := r
      have g' := forkMove g (h.step i) (h.step a)
        ((h.code b i).mp hb) ((h.code a a).mp rfl)
      exact ⟨a,j,ha,rfl,_,forkChain f g'⟩
    intro back
    have hit : D i ∈ below (D j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cap i),i,j,rfl,rfl,t,f⟩
    obtain ⟨_,bad⟩ := move i i (Finset.mem_filter.mp (back hit)).2
    exact h.different bad rfl
  refine ⟨cost,h,?_,?_⟩
  · intro i j
    constructor
    · intro lt
      have ne : D i ≠ D j := fun v => lt.ne (congrArg cost v)
      obtain ⟨s,f | f⟩ := h.compare act base i j ne
      · exact (not_lt_of_ge lt.le (price_lt j i s f)).elim
      exact ⟨s,f⟩
    rintro ⟨s,f⟩
    exact price_lt i j s f
  intro i j eq
  by_contra ne
  obtain ⟨s,f | f⟩ := h.compare act base i j ne
  · exact (price_lt j i s f).ne eq.symm
  exact (price_lt i j s f).ne eq
end Coding
end F3Trace

namespace Alternating
open F1Rows F3Trace

/- The alternative in which both markers can repeat -/

structure Both (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop where
  actual : Actual w B M
  best : StrongPair w A C
  ac : LiveRow w A C R
  ca : LiveRow w C A S
  left : R.repeats
  right : S.repeats
  base : 4*B ≤ L
  ready : Ready w A C L
  live : ∀ x, L ≤ x → ∀ d, d ≤ 4*B → (Marker.mk x d).recurs w

def BothSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop :=
  (Admissible w B M) ∧
  (StrongPairSpec w A C) ∧
  (LiveRowSpec w A C R) ∧
  (LiveRowSpec w C A S) ∧
  (R.repeats) ∧
  (S.repeats) ∧
  (4*B ≤ L) ∧
  (ReadySpec w A C L) ∧
  (∀ x, L ≤ x → ∀ d, d ≤ 4*B → (Marker.mk x d).recurs w)

lemma Both.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) :
    Both w A C R S B M L ↔ BothSpec w A C R S B M L := by
  unfold BothSpec
  simp only [← actual_spec, ← strongPair_spec, ← liveRow_spec, ← Ready.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

structure Tour (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  out : Direct w A C a c
  back : LiveSpan w C A c b

def TourSpec (w : Line) (A C : Marker) (a b c : ℤ) : Prop :=
  (DirectSpec w A C a c) ∧
  (LiveSpanSpec w C A c b)

lemma Tour.iff_spec (w : Line) (A C : Marker) (a b c : ℤ) :
    Tour w A C a b c ↔ TourSpec w A C a b c := by
  unfold TourSpec
  simp only [← Direct.iff_spec, ← LiveSpan.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {a b c d x y z t i j : ℤ}

theorem setup (act : Actual w B M) (g : StrongPair w A C)
    (p : LiveRow w A C R) (q : LiveRow w C A S)
    (h : R.repeats) (k : S.repeats) : ∃ L, Both w A C R S B M L := by
  obtain ⟨n,f⟩ := F1Rows.ready act g.toLivePair
  obtain ⟨l,live⟩ := act.recurrent_tail (4*B)
  refine ⟨max (4*B) (max n l),act,g,p,q,h,k,by omega,?_,?_⟩
  · exact ⟨fun {_ _} lo => f.ac (by omega), fun {_ _} lo => f.ca (by omega)⟩
  intro u lo
  exact live u (by omega)
lemma Tour.step (h : Tour w A C a b c) (g : EndPair w A C) : ReturnTo w A a b := by
  have lt := h.out.later
  have after_ := h.back.1.later
  refine ⟨⟨by omega,h.back.1.hit,?_⟩,h.out.fromA⟩
  intro i lo hit
  rcases lt_trichotomy i c with first | eq | last
  · exact (h.out.empty i lo first hit).elim
  · subst i
    have := g.apart _ _ hit h.out.hit
    have := g.left.pos
    have := g.right.pos
    omega
  exact h.back.1.first i last hit
lemma Tour.len (h : Tour w A C a b c) (g : EndPair w A C) :
    C.len ≤ c-a ∧ A.len ≤ b-c :=
  ⟨h.out.toChange.toUntilEnd.room g, h.back.1.room g.flip⟩
lemma Tour.endLeg (h : Tour w A C a b c)
    (f : Ready w A C L) (late : L ≤ b) :
    ∃ t, c ≤ t ∧ Direct w C A t b := by
  have head : Head w A C b := ⟨c,h.out.hit,h.back.1.toNextEnd⟩
  obtain ⟨t,leg⟩ := head.change
  exact ⟨t,le_of_not_gt (fun lt => leg.empty c lt h.back.1.later h.out.hit),
    leg,(f.ca late leg.toUntilEnd).2⟩
lemma Tour.same (h : Tour w A C a b c) (k : Tour w A C x y z)
    (g : BestPair w A C) (len : b-a = y-x) : SameReturn w a b x y := by
  have eq := h.out.unique g k.out
  have prefix_ := g.chain h.out.span k.out.span eq.le
  have suffix_ := g.flip.chain h.back k.back (by omega)
  have := g.left.pos
  have := g.right.pos
  refine ⟨len, ?_⟩
  intro t tl tr
  rcases lt_or_ge (a+t) c with lt | ge
  · have cp := prefix_ (a+t-c) (by omega) (by omega)
    rwa [show c+(a+t-c) = a+t by omega, show z+(a+t-c) = x+t by omega] at cp
  have cp := suffix_ (a+t-b) (by omega) (by omega)
  rwa [show b+(a+t-b) = a+t by omega, show y+(a+t-b) = x+t by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma flip : Both w C A S R B M L :=
  ⟨h.actual, flipStrong h.best, h.ca,h.ac,h.right,h.left,h.base,h.ready.flip,h.live⟩
lemma casesOf (u : ReturnTo w A a b) (late : L ≤ a) :
    (∃ c, Slice w A C a b c) ∨ ∃ c, Tour w A C a b c := by
  obtain ⟨c,r⟩ := h.best.oftenC.next a
  have before := r.later
  have span := h.ready.ac (by omega : L ≤ c) (show UntilEnd w A C a c from ⟨r,u.start⟩)
  rcases lt_trichotomy b c with lt | eq | gt
  · exact Or.inl ⟨c,span,u.toNextEnd,lt⟩
  · subst c
    have := h.best.apart _ _ u.hit r.hit
    have := h.best.left.pos
    have := h.best.right.pos
    omega
  right
  have after_ : UntilEnd w C A c b := ⟨u.toNextEnd.middle before.le gt,r.hit⟩
  refine ⟨c,⟨⟨span.1,?_⟩,span.2⟩,h.ready.ca (by omega) after_⟩
  intro i lo hi hit
  have := u.first i lo hit
  omega
lemma direct : ∃ a b, Direct w A C a b := by
  obtain ⟨a,late,hit⟩ := h.best.oftenA L
  obtain ⟨b,nx⟩ := h.best.oftenC.next a
  have head : Head w C A b := ⟨a,hit,nx⟩
  obtain ⟨u,r⟩ := head.change
  have := nx.later
  exact ⟨u,b,r,(h.ready.ac (by omega) r.toUntilEnd).2⟩
lemma bounds (u : ReturnTo w A a b) (late : L ≤ a) : A.len ≤ b-a ∧ b-a < 2*B := by
  refine ⟨u.span h.best.left,?_⟩
  have := h.actual.bp
  have := h.best.left.pos
  have := h.best.right.pos
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,v⟩
  · have := s.span.1.short h.actual.toHistory h.best.toEndPair h.best.oftenA
    have := s.internal
    omega
  have := v.out.toChange.toUntilEnd.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  omega
lemma viaLonger (u : Slice w A C a b c) (v : Tour w A C x y z)
    (late : L ≤ y) :
    b-a < y-x ∧ Tail w w b y (b-a) := by
  obtain ⟨t,le,d⟩ := v.endLeg h.ready late
  obtain ⟨short,_,cp⟩ := u.suffix h.best h.actual h.ca h.right d
  have := (v.len h.best.toEndPair).1
  exact ⟨by omega,cp.sub (le_max_left _ _)⟩
lemma sameSelf (u : Slice w A C a b c) (v : Slice w A C x y z)
    (len : b-a = y-x) : SameReturn w a b x y := by
  obtain ⟨p,q,d⟩ := h.flip.direct
  have r := (u.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  have s := (v.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  rw [← len] at s
  refine ⟨len,Tail.block ?_⟩
  rw [show a+(b-a) = b by omega,show x+(b-a) = y by omega]
  exact r.trans s.flip
lemma same (u : ReturnTo w A a b) (v : ReturnTo w A x y)
    (late : L ≤ a) (later : L ≤ x) : b-a = y-x ↔ SameReturn w a b x y := by
  refine ⟨fun len => ?_,fun cp => cp.1⟩
  have := u.later
  have := v.later
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,p⟩ <;>
    rcases h.casesOf v later with ⟨z,r⟩ | ⟨z,q⟩
  · exact h.sameSelf s r len
  · have := (h.viaLonger s q (by omega)).1
    omega
  · have := (h.viaLonger r p (by omega)).1
    omega
  exact p.same q h.best.toBestPair len
end Both
def spanLabel (e : ℕ → ℤ) (i : ℕ) : ℕ := (e (i+1)-e i).toNat

structure Stream (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop extends Both w A C R S B M L, Trace w A e where
  initial : L ≤ e 0

def StreamSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop :=
  (BothSpec w A C R S B M L) ∧
  (TraceSpec w A e) ∧
  (L ≤ e 0)

lemma Stream.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) :
    Stream w A C R S B M L e ↔ StreamSpec w A C R S B M L e := by
  unfold StreamSpec
  simp only [← Both.iff_spec, ← Trace.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

variable {e : ℕ → ℤ}
lemma Both.stream (h : Both w A C R S B M L) (start : A.ends w a) (late : L ≤ a) :
    ∃ e, Stream w A C R S B M L e ∧ e 0 = a := by
  choose next hn using h.best.oftenA.next
  let e (i : ℕ) := Nat.rec (motive := fun _ => ℤ) a (fun _ z => next z) i
  have hit (i : ℕ) : A.ends w (e i) := by
    cases i with
    | zero => exact start
    | succ i => exact (hn (e i)).hit
  exact ⟨e,⟨h,⟨fun i => ⟨hn (e i),hit i⟩⟩,late⟩,rfl⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma late (k : ℕ) : L ≤ e k :=
  h.initial.trans (h.strict.monotone (Nat.zero_le k))
lemma literal : Coding w A e (spanLabel e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro m n
  rw [← h.same (h.step m) (h.step n) (h.late m) (h.late n)]
  have := (h.step m).later
  have := (h.step n).later
  unfold spanLabel
  omega
lemma finite : CurlingWords.FiniteLetters (spanLabel e) := by
  refine ⟨(2*B).toNat,?_⟩
  intro i
  have := h.bounds (h.step i) (h.late i)
  have := (h.step i).later
  unfold spanLabel
  omega
lemma priced : ∃ price, Ranked w A e (spanLabel e) price :=
  h.literal.prices h.finite h.actual (h.base.trans h.initial)
end Stream
end Alternating

namespace Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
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
lemma tour_tally (h : Tour w A C a b c) : tally w C a b = depth w C c b := by
  have := h.out.later
  have eq : spots w C a b = spots w C (c-1) b := by
    ext k
    rw [spot,spot]
    constructor
    · rintro ⟨lo,hit⟩
      have := h.out.first _ lo hit
      exact ⟨by omega,hit⟩
    rintro ⟨lo,hit⟩
    exact ⟨by omega,hit⟩
  unfold depth tally
  rw [eq]
lemma slice_tally (s : Slice w A C a b c) : tally w C a b = 0 := by
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.notMem_empty, iff_false]
  intro hit
  obtain ⟨lo,cp⟩ := spot.mp hit
  have := s.span.1.first _ lo cp
  have := s.internal
  omega
lemma tour_pos (v : Tour w A C a b c) : 0 < tally w C a b := by
  rw [tour_tally v]
  exact depth_pos v.back
lemma tour_order (g : BestPair w A C) (h : Tour w A C a b c) (k : Tour w A C x y z) :
    tally w C a b ≤ tally w C x y ↔ b-a ≤ y-x := by
  rw [tour_tally h, tour_tally k, depth_le g h.back k.back]
  have := h.out.unique g k.out
  omega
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
lemma proper_depth (g : LivePair w A C) (u : LiveSpan w C A c b) {n : ℕ}
    (pos : 0 < n) (lt : n < depth w C c b) :
    ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n := by
  suffices ∀ k : ℕ, depth w C c b = n + 1 + k →
      ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n from
    this (depth w C c b - (n+1)) (by omega)
  clear lt
  intro k
  induction k generalizing c with
  | zero =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    exact ⟨c,x,le_rfl,r,by omega⟩
  | succ k ih =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    obtain ⟨z,t,le,v,h⟩ := ih r.piece (by omega)
    exact ⟨z,t,r.next.later.le.trans le,v,h⟩
noncomputable def cap (w : Line) (C : Marker) (S : Row) : ℕ :=
  depth w C S.a S.c
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma cap_two : 2 ≤ cap w C S := by
  obtain ⟨i,lo,hi,hit⟩ := h.right
  rw [h.ca.word] at hit
  obtain ⟨x,r⟩ := h.best.oftenC.next S.a
  have le := r.first i lo (h.ca.hit.mp hit)
  have u : Slice w C A S.a x S.c := ⟨h.ca.line,r,by omega⟩
  have := depth_pos u.piece
  unfold cap
  rw [depth_step u]
  omega
lemma upper (u : LiveSpan w C A c b) : depth w C c b ≤ cap w C S :=
  (depth_le h.best.toBestPair u h.ca.line).mpr (h.ca.max u)
lemma limit (u : ReturnTo w A a b) (late : L ≤ a) : tally w C a b ≤ cap w C S := by
  rcases h.casesOf u late with ⟨_,s⟩ | ⟨_,v⟩
  · rw [slice_tally s]
    exact Nat.zero_le _
  rw [tour_tally v]
  exact h.upper v.back
end Both
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

/- Restricting the labels above the first rise -/

noncomputable def counts (w : Line) (C : Marker) (e : ℕ → ℤ) (i : ℕ) : ℕ :=
  tally w C (e i) (e (i+1))
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
  {e : ℕ → ℤ} {N n i j : ℕ}
variable (h : Stream w A C R S B M L e)
include h
lemma index (hit : A.ends w b) (late : e N < b) :
    ∃ i, N ≤ i ∧ e (i+1) = b := by
  obtain ⟨k,le⟩ := h.beyond b
  obtain ⟨i,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le N)).trans late.le) le
  have lt : N < i := h.strict.lt_iff_lt.mp (by rwa [eq])
  exact ⟨i-1,by omega,by rwa [show i-1+1 = i by omega]⟩
lemma locate (u : UntilEnd w C A c b) (late : e N < c) :
    ∃ i z, N ≤ i ∧ e (i+1) = b ∧ z ≤ c ∧ Tour w A C (e i) b z := by
  obtain ⟨i,le,eq⟩ := h.index u.hit (late.trans u.later)
  have r := h.step i
  rw [eq] at r
  have lt : e i < c := by
    rcases lt_trichotomy (e i) c with lo | tie | hi
    · exact lo
    · have := h.best.apart _ _ r.start u.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := u.first _ hi r.start
    have := r.later
    omega
  rcases h.casesOf r (h.late i) with ⟨t,s⟩ | ⟨z,v⟩
  · have := s.span.1.first _ lt u.fromA
    have := s.internal
    have := u.later
    omega
  exact ⟨i,z,le,eq,v.out.first _ lt u.fromA,v⟩
lemma atHead (u : UntilEnd w C A c b) (late : e N < c) (first : Head w C A c) :
    ∃ i, N ≤ i ∧ e (i+1) = b ∧ Tour w A C (e i) b c := by
  obtain ⟨i,z,le,eq,lo,v⟩ := h.locate u late
  obtain ⟨a,atA,next⟩ := first
  have l : a ≤ e i := by
    by_contra! lt
    have := (v.step h.best.toEndPair).first _ lt atA
    have := u.later
    have := next.later
    omega
  have hi := next.first _ (l.trans_lt v.out.later) v.out.hit
  have tie : z = c := le_antisymm lo hi
  exact ⟨i,le,eq,tie ▸ v⟩
lemma realize (pos : 0 < n) (le : n ≤ cap w C S) : Present (counts w C e) n := by
  intro N
  rcases eq_or_lt_of_le le with eq | lt
  · obtain ⟨b,late,hit⟩ := h.ca.line.2 (e N+(S.c-S.a)+1)
    have r := h.ca.line.1.transfer h.best.toEndPair.flip hit
    obtain ⟨i,z,li,copy,lz,v⟩ := h.locate (N := N) r (by omega)
    have top := h.ca.max v.back
    unfold Row.span at top
    refine ⟨i,li,?_⟩
    unfold counts
    rw [copy,tour_tally v,eq]
    exact (depth_eq h.best.toBestPair v.back h.ca.line).mpr (by omega)
  obtain ⟨a,c,_,u,dep⟩ := proper_depth h.best.toLivePair h.ca.line pos lt
  obtain ⟨b,late,hit,first⟩ :=
    u.head (flipStrong h.best) h.actual h.ac h.left (e N+(S.c-c)+1)
  have r := u.copy h.best.toEndPair.flip hit
  obtain ⟨i,li,copy,v⟩ := h.atHead (N := N) r (by omega) first
  refine ⟨i,li,?_⟩
  unfold counts
  rw [copy,tour_tally v,← dep]
  exact (depth_eq h.best.toBestPair v.back u.piece).mpr (by omega)
lemma count_bound (i : ℕ) : counts w C e i ≤ cap w C S :=
  h.limit (h.step i) (h.late i)
lemma positive (hi : 0 < counts w C e i) :
    ∃ c, Tour w A C (e i) (e (i+1)) c := by
  rcases h.casesOf (h.step i) (h.late i) with ⟨c,u⟩ | v
  · exact (hi.ne' (slice_tally u)).elim
  exact v
lemma zero (hi : counts w C e i = 0) :
    ∃ c, Slice w A C (e i) (e (i+1)) c := by
  rcases h.casesOf (h.step i) (h.late i) with u | ⟨c,v⟩
  · exact u
  exact ((tour_pos v).ne' hi).elim
lemma label_le (hi : 0 < counts w C e i) (hj : 0 < counts w C e j) :
    spanLabel e i ≤ spanLabel e j ↔ counts w C e i ≤ counts w C e j := by
  obtain ⟨c,u⟩ := h.positive hi
  obtain ⟨z,v⟩ := h.positive hj
  unfold counts spanLabel
  rw [tour_order h.best.toBestPair u v]
  have := (h.step i).later
  have := (h.step j).later
  omega
lemma self_short (hi : counts w C e i = 0) (hj : 0 < counts w C e j) :
    spanLabel e i < spanLabel e j := by
  obtain ⟨c,u⟩ := h.zero hi
  obtain ⟨z,v⟩ := h.positive hj
  have := (h.viaLonger u v (h.late (j+1))).1
  have := (h.step i).later
  unfold spanLabel
  omega
lemma count_unique (eq : spanLabel e i = spanLabel e j) :
    counts w C e i = counts w C e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with a|a <;>
    rcases Nat.eq_zero_or_pos (counts w C e j) with b|b
  · exact a.trans b.symm
  · exact ((h.self_short a b).ne eq).elim
  · exact ((h.self_short b a).ne eq.symm).elim
  exact le_antisymm ((h.label_le a b).mp eq.le) ((h.label_le b a).mp eq.ge)
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ}
lemma sharpSelf (s : Slice w A C a b c) (o : Direct w C A x y) (g : StrongPair w A C)
    (act : Actual w B M) (row : LiveRow w C A S) (rep : S.repeats)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-x+C.len := by
  obtain ⟨sa,sx,_⟩ := s.suffix g act row rep o
  have ba := s.next.later
  have yx := o.later
  have pa := g.left.pos
  have pc := g.right.pos
  constructor
  · by_contra! le
    have hit := s.span.1.fromA.copy cp (by omega) ba.le
    have := g.apart _ _ hit o.fromA
    have := o.first _ (by omega) hit
    omega
  by_contra! le
  have hit := o.fromA.copy cp.flip (by omega) yx.le
  have := g.apart _ _ s.span.1.fromA hit
  have := s.span.1.first _ (by omega) hit
  have := s.internal
  omega
lemma previous (s : LiveSpan w C A z y) (hit : C.ends w r) (lo : z < r) (hi : r < y) :
    ∃ t, z ≤ t ∧ Slice w C A t r y := by
  classical
  have ex : ∃ n : ℕ, z ≤ r-n ∧ r-n < r ∧ C.ends w (r-n) := by
    refine ⟨(r-z).toNat,by omega,by omega,?_⟩
    rw [show r-↑(r-z).toNat = z by omega]
    exact s.1.fromA
  obtain ⟨left,right,atT⟩ := Nat.find_spec ex
  refine ⟨_,left,span_inside s left (right.trans hi) atT,⟨right,hit,?_⟩,hi⟩
  intro j late atJ
  by_contra! lt
  have := Nat.find_min' ex (m := (r-j).toNat)
    ⟨by omega,by omega,by rwa [show r-↑(r-j).toNat = j by omega]⟩
  omega
lemma putTail (v : Tail w w b y d) (s : Tail w w c z k)
    (eq : b-c = y-z) (le : b-c ≤ d) : Tail w w b y (b-c+k) := by
  intro i lo hi
  rcases le_or_gt c (b+i) with l | l
  · exact v _ (by omega) hi
  rw [show b+i = c+(b+i-c) by omega,show y+i = z+(b+i-c) by omega]
  exact s _ (by omega) (by omega)
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma aligned (v : Tour w A C a b c) (p : Tour w A C x y z)
    (lt : b-a < y-x) :
    ∃ t r, z ≤ t ∧ Slice w C A t r y ∧ b-c = y-r ∧
      Tail w w b y (b-c+C.len) := by
  have eq := v.out.unique h.best.toBestPair p.out
  have cp := h.best.toBestPair.flip.chain v.back p.back (by omega)
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  obtain ⟨t,le,s⟩ := previous p.back hit.fromA (by omega) hit.later
  exact ⟨t,_,le,s,by omega,cp⟩
lemma nested (v : Tour w A C a b c) (p : Tour w A C x y z)
    (le : b-a ≤ y-x) : Tail w w b y (b-a) := by
  rcases eq_or_lt_of_le le with eq|lt
  · have cp := (v.same p h.best.toBestPair eq).2.tail
    rwa [show a+(b-a) = b by omega,show x+(b-a) = y by omega] at cp
  obtain ⟨t,r,_,s,len,cp⟩ := h.aligned v p lt
  have pref := (s.suffix (flipStrong h.best) h.actual h.ac h.left v.out).2.2
  have := h.best.right.pos
  exact (putTail cp pref.flip len (by omega)).sub (by omega)
lemma sharpTour (v : Tour w A C a b c) (s : Slice w C A t r y)
    (eq : b-c = y-r) (cp : Tail w w b y d) :
    d < b-a+A.len ∧ d < y-t+C.len := by
  have := v.back.1.later
  have mid := cp.back (k := b-c) (by omega)
  rw [show b-(b-c) = c by omega,show y-(b-c) = r by omega] at mid
  have := sharpSelf s v.out (flipStrong h.best) h.actual h.ac h.left mid.flip
  omega
lemma sharp (v : Tour w A C a b c) (p : Tour w A C x y z)
    (lt : b-a < y-x) (cp : Tail w w b y d) :
    d < b-a+A.len ∧ d < y-z+C.len := by
  obtain ⟨t,r,l,s,eq,_⟩ := h.aligned v p lt
  have := h.sharpTour v s eq cp
  omega
lemma sharpVia (s : Slice w A C a b c) (v : Tour w A C x y z) (late : L ≤ y)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-z+C.len := by
  obtain ⟨t,le,o⟩ := v.endLeg h.ready late
  have := sharpSelf s o h.best h.actual h.ca h.right cp
  omega
lemma suffixToTour (p : ReturnTo w A a b) (v : Tour w A C x y z)
    (early : L ≤ a) (late : L ≤ y) (le : b-a ≤ y-x) :
    Tail w w b y (b-a) := by
  rcases h.casesOf p early with ⟨_,s⟩|⟨_,u⟩
  · exact (h.viaLonger s v late).2
  exact h.nested u v le
lemma shortToTour (p : ReturnTo w A a b) (v : Tour w A C x y z)
    (early : L ≤ a) (late : L ≤ y) (lt : b-a < y-x)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-z+C.len := by
  rcases h.casesOf p early with ⟨_,s⟩|⟨_,u⟩
  · exact h.sharpVia s v late cp
  exact h.sharp u v lt cp
end Both
end Alternating

section
namespace F1Rows
namespace Projection

/- Excluding a return strictly between the preferred label and its first rise -/

def tag (A C : Marker) (v : Bool) : Marker := if v then C else A
variable {w : Line} {A C : Marker} {b b' : Bool} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {a c d r t u v : ℤ}
lemma hard (g : EndPair w A C) (b : Bool) : HardEnd w (tag A C b) := by
  cases b
  · exact g.left
  · exact g.right
lemma same (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w t) : b = b' := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · rfl
  · have := g.apart t t p q
    omega
  · have := g.apart t t q p
    omega
  · rfl
lemma space (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w u) (lt : t < u) : t ≤ u-(tag A C b').len := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · exact g.left.distance p q lt
  · change t ≤ u-C.len
    have := g.apart t u p q
    omega
  · change t ≤ u-A.len
    have := g.apart u t q p
    omega
  · exact g.right.distance p q lt

structure Edge (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop where
  left : (tag A C b).ends w t
  right : (tag A C b').ends w u
  lt : t < u
  gap : ∀ i, t < i → i < u → ∀ s, ¬ (tag A C s).ends w i

def taggedHit (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :=
  if b then C.ends w t else A.ends w t

lemma taggedHit_iff (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :
    (tag A C b).ends w t ↔ taggedHit w A C b t := by
  cases b <;> rfl

def EdgeSpec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop :=
  (taggedHit w A C b t) ∧
  (taggedHit w A C b' u) ∧
  (t < u) ∧
  (∀ i, t < i → i < u → ∀ s, ¬ taggedHit w A C s i)

lemma Edge.iff_spec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) :
    Edge w A C b b' t u ↔ EdgeSpec w A C b b' t u := by
  unfold EdgeSpec
  simp only [← taggedHit_iff]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

lemma Edge.copy (h : Edge w A C b b' t u) (g : EndPair w A C)
    (cp : Tail w w a c d) (lo : a-d ≤ t-(tag A C b).len) (hi : u ≤ a) :
    Edge w A C b b' (c-(a-t)) (c-(a-u)) := by
  have pos := (hard g b).pos
  have order := h.lt
  have room := space g h.left h.right order
  have left := h.left.copy cp lo (by omega)
  have right := h.right.copy cp (by omega) hi
  refine ⟨left,right,by omega,?_⟩
  intro i l r s hit
  have hold := space g left hit l
  have moved := hit.copy cp.flip (by omega) (by omega)
  exact h.gap _ (by omega) (by omega) s moved
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {b b' : Bool} {R S : Row}
  {a c i j t u v B M L : ℤ}
lemma tag_live (g : LivePair w A C) (b : Bool) :
    LivePair w (tag A C b) (tag A C (!b)) := by
  cases b
  · exact g
  · exact g.flip
lemma Edge.self (h : Edge w A C b b t u) : ReturnTo w (tag A C b) t u :=
  ⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r b e)⟩,h.left⟩
lemma Edge.change (h : Edge w A C b (!b) t u) :
    Change w (tag A C b) (tag A C (!b)) t u :=
  ⟨⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r (!b) e)⟩,h.left⟩,
    fun i l r => h.gap i l r b⟩
lemma Edge.of_change (h : Change w A C t u) : Edge w A C false true t u := by
  refine ⟨h.fromA,h.hit,h.later,?_⟩
  intro i l r s hit
  cases s
  · exact h.empty i l r hit
  · exact (not_le_of_gt r) (h.first _ l hit)
lemma Edge.turn (h : Edge w A C false true t u) : Change w A C t u :=
  Edge.change (b := false) h
lemma Edge.direct (h : Edge w A C false true t u)
    (r : Ready w A C L) (hi : L ≤ u) : Direct w A C t u :=
  ⟨h.turn,(r.ac hi h.turn.toUntilEnd).2⟩
lemma Edge.slice (h : Edge w A C false false t u) (g : LivePair w A C)
    (r : Ready w A C L) (hi : L ≤ t) : ∃ c, Slice w A C t u c := by
  obtain ⟨c,p⟩ := g.oftenC.next t
  have lt := p.later
  have step := h.lt
  have cut : u < c := by
    have pc := g.right.pos
    have pa := g.left.pos
    have := g.apart _ _ h.right p.hit
    by_contra! small
    exact h.gap c lt (by omega) true p.hit
  exact ⟨c,r.ac (by omega) ⟨p,h.left⟩,h.self.toNextEnd,cut⟩
lemma direct_exists (g : LivePair w A C) (r : Ready w A C L) :
    ∃ t u, L ≤ t ∧ Direct w A C t u := by
  obtain ⟨y,late,atY⟩ := g.oftenA L
  obtain ⟨u,first_⟩ := g.oftenC.next y
  have head : Head w C A u := ⟨_,atY,first_⟩
  obtain ⟨t,change_⟩ := head.change
  have lateT : y ≤ t := by
    by_contra! bad
    exact change_.empty y bad first_.later atY
  exact ⟨t,u,late.trans lateT,change_,(r.ac (late.trans first_.later.le) change_.toUntilEnd).2⟩
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection

structure Split (w : Line) (t u a c d : ℤ) : Prop where
  nn : 0 ≤ d
  bound : t+d < u
  before : a+d < c
  common : Block w w t a d
  high : w (t+d) = 3
  low : w (a+d) = 2

def SplitSpec (w : Line) (t u a c d : ℤ) : Prop :=
  (0 ≤ d) ∧
  (t+d < u) ∧
  (a+d < c) ∧
  (Block w w t a d) ∧
  (w (t+d) = 3) ∧
  (w (a+d) = 2)

lemma Split.iff_spec (w : Line) (t u a c d : ℤ) :
    Split w t u a c d ↔ SplitSpec w t u a c d := by
  unfold SplitSpec
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

def Switches (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
    Edge w A C false true a c → ∃ d, Split w t u a c d

def SwitchesSpec (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → EdgeSpec w A C false false t u →
    EdgeSpec w A C false true a c → ∃ d, SplitSpec w t u a c d

lemma Switches.iff_spec (w : Line) (A C : Marker) :
    Switches w A C ↔ SwitchesSpec w A C := by
  unfold Switches SwitchesSpec
  simp only [← Edge.iff_spec, ← Split.iff_spec]

variable {w : Line} {A C : Marker} {b b' s : Bool} {t u a c d i j r v f B M : ℤ}
lemma Edge.prefix_free (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (le : u-t ≤ c-a) (cp : Block w w t a (u-t)) :
    u-t = c-a ∧ b' = s := by
  have room := space g h.left h.right h.lt
  have order := h.lt
  have e := cp.tail
  rw [show t+(u-t) = u by omega] at e
  have hit := h.right.transfer e (by omega)
  have eq : a+(u-t) = c := by
    by_contra ne
    exact k.gap _ (by omega) (by omega) _ hit
  rw [eq] at hit
  exact ⟨by omega,same g hit k.right⟩
lemma Edge.same_prefix (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (lo : u-t ≤ r ∨ c-a ≤ r) (cp : Block w w t a r) :
    SameReturn w t u a c ∧ b' = s := by
  rcases le_total (u-t) (c-a) with le|le
  · have p := cp.sub (show u-t ≤ r by omega)
    have f := h.prefix_free g k le p
    exact ⟨⟨f.1,p⟩,f.2⟩
  have p := cp.flip.sub (show c-a ≤ r by omega)
  have f := k.prefix_free g h le p
  exact ⟨SameReturn.flip ⟨f.1,p⟩,f.2.symm⟩
lemma Edge.next_return (h : Edge w A C b b' t u) (g : LivePair w A C) :
    ∃ v, ReturnTo w (tag A C b) t v := by
  obtain ⟨v,k⟩ := (tag_live g b).oftenA.next t
  exact ⟨v,k,h.left⟩
lemma Edge.first (h : Edge w A C b b' t u) (r : ReturnTo w (tag A C b) t v) :
    u ≤ v := le_of_not_gt fun lt => h.gap _ r.later lt _ r.hit
lemma Split.fork (p : Split w t u a c d) (h : Edge w A C b b' t u)
    (k : Edge w A C b s a c) (x : ReturnTo w (tag A C b) t v)
    (y : ReturnTo w (tag A C b) a f) : ForkAt w (tag A C b) t v a f d :=
  ⟨x,y,p.nn,p.bound.trans_le (h.first x),p.before.trans_le (k.first y),p.common,p.high,p.low⟩
lemma Edge.split (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t v a f d)
    (ne : ¬ (SameReturn w t u a c ∧ b' = s)) : Split w t u a c d := by
  have short : ¬ (u-t ≤ d ∨ c-a ≤ d) := fun le => ne (h.same_prefix g k le p.common)
  exact ⟨p.nn,by omega,by omega,p.common,p.high,p.low⟩
lemma Edge.split_self (h : Edge w A C b b t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t u a f d) :
    Split w t u a c d := by
  have bound := p.bound
  apply h.split g k p
  rintro ⟨⟨eq,cp⟩,_⟩
  have := cp d p.nn (by omega)
  have := p.high
  have := p.low
  omega
lemma Split.opposite (h : Split w t u a c d) (k : Split w a c t u r) : False := by
  rcases lt_trichotomy d r with lt|eq|gt
  · have := k.common d h.nn lt
    have := h.low
    have := h.high
    omega
  · subst r
    have := h.low
    have := k.high
    omega
  have := h.common r k.nn gt
  have := k.low
  have := k.high
  omega
lemma Split.move (h : Split w t u a c d) (x : SameReturn w t u i j)
    (y : SameReturn w a c v f) : Split w i j v f d := by
  have bound := h.bound
  have before := h.before
  have xl := x.1
  have yl := y.1
  refine ⟨h.nn,by omega,by omega,?_,?_,?_⟩
  · intro z lo hi
    exact (x.2 z lo (by omega)).symm.trans
      ((h.common z lo hi).trans (y.2 z lo (by omega)))
  · exact (x.2 d h.nn (by omega)).symm.trans h.high
  exact (y.2 d h.nn (by omega)).symm.trans h.low
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {b : Bool}
  {e : ℕ → ℤ} {L B M t u a c d i j : ℤ}
lemma step_of_slice (s : Slice w A C a c d) : Edge w A C false false a c := by
  refine ⟨s.span.1.fromA,s.next.hit,s.next.later,?_⟩
  intro x lo hi z hit
  cases z
  · exact (not_le_of_gt hi) (s.next.first _ lo hit)
  exact (not_le_of_gt (hi.trans s.internal)) (s.span.1.first _ lo hit)
lemma direct_same (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C i j) :
    SameReturn w a c i j := by
  have eq := u.unique g v
  have pos := g.left.pos
  refine ⟨eq,Tail.block ?_⟩
  rw [show a+(c-a) = c by omega,show i+(c-a) = j by omega]
  exact (g.chain u.span v.span eq.le).sub (by omega)
lemma initial_stream (h : Both w A C R S B M L) :
    ∃ e, Stream w A C R S B M L e ∧
      ∀ a c, L ≤ a → ReturnTo w A a c → ∃ j, e j = a ∧ e (j+1) = c := by
  obtain ⟨x,nx⟩ := h.best.oftenA.next (L-1)
  obtain ⟨e,s,eq⟩ := h.stream nx.hit (by have := nx.later; omega)
  refine ⟨e,s,?_⟩
  intro a c late u
  obtain ⟨i,bound⟩ := s.toTrace.beyond a
  have lo := nx.first a (by omega) u.start
  obtain ⟨j,_,ej⟩ := s.toTrace.cover u.start (by omega) bound
  have r := (s.step j).toNextEnd
  rw [ej] at r
  exact ⟨j,ej,r.unique u.toNextEnd⟩
def Cheapest (w : Line) (A : Marker) (L t u : ℤ) : Prop :=
  ∀ a c, L ≤ a → ReturnTo w A a c →
    SameReturn w t u a c ∨ ∃ d, ForkAt w A a c t u d
lemma cheapest_exists (h : Both w A C R S B M L) :
    ∃ t u, L ≤ t ∧ ReturnTo w A t u ∧ Cheapest w A L t u := by
  classical
  obtain ⟨e,s,all⟩ := initial_stream h
  obtain ⟨p,prices⟩ := s.priced
  have ex : ∃ n, ∃ i, p (spanLabel e i) = n := ⟨_,0,rfl⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨e i,e (i+1),s.late i,s.step i,?_⟩
  intro a c late u
  obtain ⟨j,rfl,rfl⟩ := all _ _ late u
  have le : p (spanLabel e i) ≤ p (spanLabel e j) :=
    eq.trans_le (Nat.find_min' ex ⟨j,rfl⟩)
  rcases le.eq_or_lt with same|lt
  · exact Or.inl ((s.literal.code i j).mp (prices.separates i j same))
  exact Or.inr ((prices.lower i j).mp lt)

structure LowSelf (w : Line) (A C : Marker) (L t u : ℤ) : Prop where
  late : L ≤ t
  step : Edge w A C false false t u
  least : Cheapest w A L t u
lemma low_or_change (h : Both w A C R S B M L) :
    (∃ t u, LowSelf w A C L t u) ∨
    ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
      Edge w A C false true a c → ∃ d, Split w t u a c d := by
  obtain ⟨i,j,late,r,least⟩ := cheapest_exists h
  rcases h.casesOf r late with ⟨k,s⟩|⟨k,v⟩
  · exact Or.inl ⟨i,j,late,step_of_slice s,least⟩
  right
  intro t u a c lt la self change_
  have toC := Edge.of_change v.out.toChange
  have ne : ¬ SameReturn w i j t u := by
    intro eq
    have eq' := eq.1
    have := toC.first r
    exact Bool.noConfusion (toC.same_prefix h.best.toEndPair self
      (Or.inl (by omega)) eq.2).2
  obtain ⟨d,fork⟩ := (least _ _ lt self.self).resolve_left ne
  have eq := direct_same h.best.toBestPair v.out
    (change_.direct h.ready (la.trans change_.lt.le))
  have refl : SameReturn w t u t u := ⟨rfl,fun _ _ _ => rfl⟩
  exact ⟨d,(self.split_self h.best.toEndPair toC fork).move refl eq⟩

theorem low_of_not_switches (h : Both w A C R S B M L) (ns : ¬ Switches w A C) :
    ∃ t u, LowSelf w A C L t u :=
  (low_or_change h).resolve_right fun r => ns ⟨L,r⟩
lemma LowSelf.compare (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false b a c) :
    (SameReturn w t u a c ∧ false = b) ∨ ∃ d, Split w a c t u d := by
  obtain ⟨j,r⟩ := k.next_return g
  rcases h.least a j late r with eq|⟨d,f⟩
  · exact Or.inl (h.step.same_prefix g.toEndPair k (Or.inl le_rfl) eq.2)
  right
  refine ⟨d,k.split g.toEndPair h.step f ?_⟩
  rintro ⟨⟨l,cp⟩,_⟩
  have := f.before
  have := cp d f.nn (by omega)
  have := f.low
  have := f.high
  omega
lemma LowSelf.switch_high (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false true a c) :
    ∃ d, Split w a c t u d :=
  (h.compare g late k).resolve_left fun bad => Bool.noConfusion bad.2
lemma LowSelf.again (p : LowSelf w A C L t u) (h : Both w A C R S B M L) (N : ℤ) :
    ∃ i j, N ≤ i ∧ Edge w A C false false i j ∧ SameReturn w t u i j := by
  have lim := h.bounds p.step.self p.late
  have := p.step.lt
  obtain ⟨x,late,cp⟩ := h.live u (by have := p.late; omega) (u-t+A.len)
    (by omega) (N+(u-t))
  change Tail w w u x (u-t+A.len) at cp
  have k := p.step.copy h.best.toEndPair cp
    (by change u-(u-t+A.len) ≤ t-A.len; omega) le_rfl
  rw [sub_self,sub_zero] at k
  have := h.best.left.pos
  refine ⟨x-(u-t),x,by omega,k,by omega,Tail.block ?_⟩
  rw [show t+(u-t) = u by omega,show x-(u-t)+(u-t) = x by omega]
  exact cp.sub (by omega)
lemma LowSelf.no_switches (p : LowSelf w A C L t u) (h : Both w A C R S B M L) :
    ¬ Switches w A C := by
  rintro ⟨N,law⟩
  obtain ⟨i,j,late,k,eq⟩ := p.again h N
  obtain ⟨a,c,base,sw⟩ := direct_exists h.best.toLivePair
    (show Ready w A C (max L N) from
      ⟨fun {_ _} hi => h.ready.ac (by omega),fun {_ _} hi => h.ready.ca (by omega)⟩)
  have turn := Edge.of_change sw.toChange
  obtain ⟨d,hi⟩ := law i j a c late (by omega) k turn
  obtain ⟨f,lo⟩ := p.switch_high h.best.toLivePair (by omega) turn
  exact hi.opposite (lo.move ⟨rfl,fun _ _ _ => rfl⟩ eq)

theorem switch_law (h : Both w A C R S B M L) (yes : Switches w A C)
    (lt : L ≤ t) (la : L ≤ a) (s : Edge w A C false false t u)
    (v : Edge w A C false true a c) : ∃ d, Split w t u a c d := by
  rcases low_or_change h with ⟨_,_,p⟩|law
  · exact (p.no_switches h yes).elim
  exact law t u a c lt la s v
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def BlockRun (w : Line) (A C : Marker) (a b : ℤ) (i : ℕ) : Prop :=
  ∃ x y, Tour w C A a y x ∧ Direct w A C b y ∧ Alternating.tally w A a y = i
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L t : ℤ} {a b i j k n : ℕ}
lemma run_exists (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R)
    (N : ℤ) : ∃ a b, N ≤ a ∧ BlockRun w A C a b i := by
  obtain ⟨x,late,hit⟩ := h.best.oftenC (max L N)
  obtain ⟨e,r,eq⟩ := h.flip.stream hit (by omega)
  obtain ⟨j,_,count⟩ := r.realize pos le 0
  obtain ⟨z,v⟩ := r.positive (i := j) (by omega)
  obtain ⟨b,_,d⟩ := v.endLeg h.ready.flip (r.late _)
  have := r.strict.monotone (Nat.zero_le j)
  exact ⟨e j,b,by omega,z,_,v,d,count⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b c d t u x y s r : ℤ} {i j k z m : ℕ} {p : ℕ → ℕ}
def Higher (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) : Prop :=
  ∃ a b x t u y, Tour w C A a b x ∧ Tour w C A t u y ∧
    Alternating.tally w A a b = i ∧ Alternating.tally w A t u = j ∧ ForkAt w C a b t u d

def HigherSpec (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) : Prop :=
  ∃ a b x t u y, TourSpec w C A a b x ∧ TourSpec w C A t u y ∧
    Alternating.tally w A a b = i ∧ Alternating.tally w A t u = j ∧ ForkAtSpec w C a b t u d

lemma Higher.iff_spec (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) :
    Higher w A C i j d ↔ HigherSpec w A C i j d := by
  unfold Higher HigherSpec
  simp only [← Tour.iff_spec, ← ForkAt.iff_spec]

lemma same_tour (g : BestPair w A C) (v : Tour w C A a b x) (f : Tour w C A t u y)
    (eq : Alternating.tally w A a b = Alternating.tally w A t u) :
    SameReturn w a b t u :=
  v.same f g.flip (le_antisymm ((tour_order g.flip v f).mp eq.le)
    ((tour_order g.flip f v).mp eq.ge))
lemma Higher.at_tours (h : Higher w A C i j d) (g : BestPair w A C)
    (v : Tour w C A a b x) (f : Tour w C A t u y)
    (hi : Alternating.tally w A a b = i) (hj : Alternating.tally w A t u = j) :
    ForkAt w C a b t u d := by
  obtain ⟨_,_,_,_,_,_,v',f',i',j',cmp⟩ := h
  exact forkMove cmp (v.step g.toEndPair.flip) (f.step g.toEndPair.flip)
    (same_tour g v' v (i'.trans hi.symm)) (same_tour g f' f (j'.trans hj.symm))
lemma Higher.opposite (h : Higher w A C i j d) (k : Higher w A C j i s)
    (g : BestPair w A C) : False := by
  obtain ⟨_,_,_,_,_,_,v,f,hi,hj,cmp⟩ := h
  exact forkOpposite cmp (k.at_tours g f v hj hi)

structure OrderRuns (w : Line) (A C : Marker) (m : ℕ) (p : ℕ → ℕ) : Prop where
  less : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m →
    (p j < p i ↔ ∃ d, Higher w A C i j d)
  inj : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m → p i = p j → i = j
lemma ranks (h : Both w A C R S B M L) :
    ∃ p, OrderRuns w A C (cap w A R) p := by
  classical
  obtain ⟨e,f,_⟩ := initial_stream h.flip
  obtain ⟨p,rt⟩ := f.priced
  have take (i : ℕ) (lower : 0 < i) (hit : i ≤ cap w A R) :
      ∃ n, counts w A e n = i := by
    obtain ⟨n,_,eq⟩ := f.realize lower hit 0
    exact ⟨n,eq⟩
  choose! index lab using take
  refine ⟨fun i => p (spanLabel e (index i)),?_,?_⟩
  · intro i j ip il jp jl
    have vi := lab i ip il
    have vj := lab j jp jl
    obtain ⟨x,u⟩ := f.positive (i := index i) (by omega)
    obtain ⟨y,v⟩ := f.positive (i := index j) (by omega)
    rw [rt.lower]
    constructor
    · rintro ⟨d,q⟩
      exact ⟨d,_,_,x,_,_,y,u,v,vi,vj,q⟩
    rintro ⟨d,q⟩
    exact ⟨d,q.at_tours h.best.toBestPair u v vi vj⟩
  intro i j ip il jp jl eq
  have := f.count_unique (rt.separates _ _ eq)
  exact (lab i ip il).symm.trans (this.trans (lab j jp jl))

structure Preferred (w : Line) (A C : Marker) (m z : ℕ) : Prop where
  pos : 0 < z
  le : z ≤ m
  beats : ∀ i, 0 < i → i ≤ m → i ≠ z → ∃ d, Higher w A C i z d

def PreferredSpec (w : Line) (A C : Marker) (m z : ℕ) : Prop :=
  (0 < z) ∧
  (z ≤ m) ∧
  (∀ i, 0 < i → i ≤ m → i ≠ z → ∃ d, HigherSpec w A C i z d)

lemma Preferred.iff_spec (w : Line) (A C : Marker) (m z : ℕ) :
    Preferred w A C m z ↔ PreferredSpec w A C m z := by
  unfold PreferredSpec
  simp only [← Higher.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

lemma OrderRuns.minimize (r : OrderRuns w A C m p) (P : ℕ → Prop)
    (nonempty : ∃ i, P i) (valid : ∀ i, P i → 0 < i ∧ i ≤ m) :
    ∃ z, P z ∧ ∀ i, P i → i ≠ z → ∃ d, Higher w A C i z d := by
  classical
  obtain ⟨i,h⟩ := nonempty
  have ex : ∃ n, ∃ j, P j ∧ p j = n := ⟨p i,i,h,rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_⟩
  intro a ha ne
  obtain ⟨ap,al⟩ := valid _ ha
  obtain ⟨zp,zl⟩ := valid _ hz
  have le := eq.trans_le (Nat.find_min' ex ⟨a,ha,rfl⟩)
  exact (r.less _ _ ap al zp zl).mp
    (lt_of_le_of_ne le fun e => ne (r.inj _ _ ap al zp zl e.symm))

theorem preferred_exists (h : Both w A C R S B M L) :
    ∃ z, Preferred w A C (cap w A R) z := by
  obtain ⟨_,r⟩ := ranks h
  have := h.flip.cap_two
  obtain ⟨z,⟨pos,le⟩,v⟩ := r.minimize (fun i => 0 < i ∧ i ≤ cap w A R)
    ⟨1,by omega,by omega⟩ (fun _ p => p)
  exact ⟨z,pos,le,fun i a b => v i ⟨a,b⟩⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d t u x y s r f : ℤ} {i j k z : ℕ}
lemma singleton_exit (v : Tour w C A a b x) (one : Alternating.tally w A a b = 1) :
    Direct w A C x b := by
  refine ⟨⟨v.back.1,?_⟩,v.back.2⟩
  intro i lo hi hit
  rw [tour_tally v] at one
  have at0 := initialSpot v.back
  have at1 := initialSpot (span_inside v.back lo.le hi hit)
  have := v.back.1.later
  have next : (b-i).toNat ∈ spots w A (x-1) b :=
    spot.mpr ⟨by omega,(spot.mp at1).2⟩
  change (spots w A (x-1) b).card = 1 at one
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
  rw [eq,Finset.mem_singleton] at at0 next
  omega
lemma split_inside (h : BestPair w A C) (v : Tour w C A a b x) (q : Tour w C A t u y)
    (hi : r ≤ b) (lo : f ≤ u) (cmp : Split w x r y f d) :
    ForkAt w C a b t u (x-a+d) := by
  have cp := direct_same h.flip v.out q.out
  have eq := cp.1
  have lt := v.out.later
  have high := cmp.bound
  have low := cmp.before
  have nn := cmp.nn
  refine ⟨v.step h.toEndPair.flip,q.step h.toEndPair.flip,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i i0 il
    by_cases early : i < x-a
    · exact cp.2 _ i0 early
    rw [show a+i = x+(i-(x-a)) by omega,show t+i = y+(i-(x-a)) by omega]
    exact cmp.common _ (by omega) (by omega)
  · rw [show a+(x-a+d) = x+d by omega,cmp.high]
  rw [show t+(x-a+d) = y+d by omega,cmp.low]
lemma first_self (h : Both w A C R S B M L) (q : Edge w A C false false t u)
    (late : L ≤ t) :
    ∃ a b x r, L ≤ a ∧ Tour w C A a b x ∧ Slice w A C x r b ∧
      SameReturn w t u x r := by
  obtain ⟨c,p⟩ := q.slice h.best.toLivePair h.ready late
  obtain ⟨a,j,lo,y,b,v,_,same⟩ :=
    run_exists h (depth_pos p.span) (h.flip.upper p.span) L
  rw [tour_tally v] at same
  have length := (depth_eq h.best.toBestPair.flip v.back p.span).mp same
  have cp := h.best.toBestPair.chain p.span v.back (by omega)
  have ut := q.lt
  have uc := p.internal
  have step := q.copy h.best.toEndPair cp
    (by change c-(c-t+A.len) ≤ t-A.len; omega) uc.le
  rw [show b-(c-t) = y by omega] at step
  have r : Slice w A C y (b-(c-u)) b := ⟨v.back,step.self.toNextEnd,by omega⟩
  exact ⟨a,b,y,_,lo,v,r,h.sameSelf p r (by omega)⟩
lemma switch_beats (h : Both w A C R S B M L) (yes : Switches w A C)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : ∃ d, Higher w A C i 1 d := by
  obtain ⟨a,_,lo,x,b,v,_,hi⟩ := run_exists h (i := i) (by omega) le L
  obtain ⟨t,_,lt,y,u,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨r,p⟩ := split_depth h.best.toLivePair.flip v.back
    (by rw [← tour_tally v,hi]; exact big)
  obtain ⟨d,cmp⟩ := switch_law h yes (lo.trans v.out.later.le) (lt.trans q.out.later.le)
    (step_of_slice p) (Edge.of_change (singleton_exit q one).toChange)
  exact ⟨_,a,b,x,t,u,y,v,q,hi,one,split_inside h.best.toBestPair v q p.internal.le le_rfl cmp⟩
lemma self_beats (h : Both w A C R S B M L) (no : ¬ Switches w A C) :
    ∃ i d, 2 ≤ i ∧ i ≤ cap w A R ∧ Higher w A C 1 i d := by
  obtain ⟨t,u,p⟩ := low_of_not_switches h no
  obtain ⟨a,b,x,r,_,v,s,eq⟩ := first_self h p.step p.late
  have big : 2 ≤ Alternating.tally w A a b := by
    rw [tour_tally v,depth_step s]
    have := depth_pos s.piece
    omega
  have le : Alternating.tally w A a b ≤ cap w A R := by
    rw [tour_tally v]
    exact h.flip.upper v.back
  obtain ⟨i,_,li,y,j,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨d,cp⟩ := p.switch_high h.best.toLivePair (li.trans q.out.later.le)
    (Edge.of_change (singleton_exit q one).toChange)
  have cmp : Split w y j x r d := cp.move ⟨rfl,fun _ _ _ => rfl⟩ eq
  exact ⟨_,_,big,le,i,j,y,a,b,x,q,v,one,rfl,
    split_inside h.best.toBestPair q v le_rfl s.internal.le cmp⟩

theorem Preferred.one_iff (p : Preferred w A C (cap w A R) z)
    (h : Both w A C R S B M L) : z = 1 ↔ Switches w A C := by
  constructor
  · rintro rfl
    by_contra no
    obtain ⟨i,_,big,le,cmp⟩ := self_beats h no
    obtain ⟨_,opp⟩ := p.beats i (by omega) le (by omega)
    exact cmp.opposite opp h.best.toBestPair
  intro yes
  by_contra ne
  have small := p.pos
  have lim := p.le
  obtain ⟨_,cmp⟩ := switch_beats h yes (by omega : 2 ≤ z) lim
  obtain ⟨_,opp⟩ := p.beats 1 (by omega) (by omega) (by omega)
  exact cmp.opposite opp h.best.toBestPair
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ} {e : ℕ → ℤ} {i j : ℕ}
lemma returnCopy (h : ReturnTo w A a b)
    (cp : Tail w w b t (b-a+A.len)) : ReturnTo w A (t-(b-a)) t := by
  have ba := h.later
  have start := h.start.copy cp (by omega) ba.le
  refine ⟨⟨by omega,h.hit.transfer cp (by omega),?_⟩,start⟩
  intro i late hit
  by_contra! lt
  have back := hit.copy cp.flip (by omega) lt.le
  have := h.first _ (by omega) back
  omega
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma prior (u : A.ends w a) (late : L ≤ a) : w (a-A.len-1) = 2 := by
  have := h.actual.bp
  exact Isolated.preceded h.actual h.best
    (fun t l d le => h.live t l d (by omega)) u late
lemma more (atA : A.ends w a) (atB : A.ends w b) (l : L ≤ a) (r : L ≤ b) :
    Tail w w a b (A.len+1) := by
  intro t lo hi
  rcases eq_or_lt_of_le lo with eq | lt
  · rw [show a+t = a-A.len-1 by omega,show b+t = b-A.len-1 by omega]
    exact (h.prior atA l).trans (h.prior atB r).symm
  exact atA.same atB t (by omega) hi
lemma atLeast (atA : A.ends w a) (atB : A.ends w b) (l : L ≤ a) (r : L ≤ b)
    (v : Restored w a b d) : A.len < d := by
  have := v.le (h.more atA atB l r)
    (by rw [show b-(A.len+1) = b-A.len-1 by omega]; exact h.prior atB r)
  omega
lemma matching (s : ReturnTo w A a b) (p : ReturnTo w A x y) (l : L ≤ a)
    (r : L ≤ x) (len : b-a = y-x) (v : Restored w b y d) :
    y-x+A.len < d := by
  have cp := ((h.same s p l r).mp len).2.tail
  rw [show a+(b-a) = b by omega,show x+(b-a) = y by omega] at cp
  have full := putTail cp (h.more s.start p.start l r) len le_rfl
  have := v.le full (by
    rw [show y-(b-a+(A.len+1)) = x-A.len-1 by omega]
    exact h.prior p.start r)
  omega
end Both

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma locateA (hit : A.ends w a) (late : e i ≤ a) : ∃ j, i ≤ j ∧ e j = a := by
  obtain ⟨n,le⟩ := h.beyond a
  obtain ⟨j,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le i)).trans late) le
  exact ⟨j,h.strict.le_iff_le.mp (by rwa [eq]),eq⟩
lemma atReturn (p : ReturnTo w A a b) (late : e i ≤ a) :
    ∃ j, i ≤ j ∧ e j = a ∧ e (j+1) = b := by
  obtain ⟨j,le,eq⟩ := h.locateA p.start late
  have v := (h.step j).toNextEnd
  rw [eq] at v
  exact ⟨j,le,eq,v.unique p.toNextEnd⟩
lemma supplied (p : ReturnTo w A a b) (late : L ≤ a) :
    Present (spanLabel e) (b-a).toNat := by
  intro N
  have size := h.bounds p late
  have := p.later
  have := h.best.oftenA.short h.actual.toHistory h.best.left
  have := h.actual.bp
  obtain ⟨t,l,cp⟩ := h.live b (by omega) (b-a+A.len) (by omega) (e N+(b-a))
  obtain ⟨j,le,eq,eq'⟩ := h.atReturn (i := N) (returnCopy p cp) (by omega)
  refine ⟨j,le,?_⟩
  unfold spanLabel
  rw [eq,eq']
  omega
lemma present (i : ℕ) : Present (spanLabel e) (spanLabel e i) :=
  h.supplied (h.step i) (h.late i)
lemma starts22 : ∃ i, w (e i) = 2 ∧ w (e i+1) = 2 := by
  obtain ⟨a,late,hit,u,v⟩ := h.actual.double_follower h.best.left h.best.oftenA (e 0)
  obtain ⟨i,_,eq⟩ := h.locateA hit late
  exact ⟨i,by rwa [eq],by rwa [eq]⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

structure HighMark (w : Line) (A C D : Marker) (e : ℕ → ℤ) (k : ℕ) : Prop where
  live : D.recurs w
  hard : HardEnd w D
  span : A.len+C.len ≤ D.len
  final_ : A.ends w D.stop
  clean : Clean w A D
  level : ∀ i, D.ends w (e (i+1)) ↔ k ≤ counts w C e i
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t y : ℤ} {i j k m : ℕ}
lemma HighMark.atA (v : HighMark w A C D e k) (hit : D.ends w t) : A.ends w t :=
  v.clean.occurs hit
lemma HighMark.fits (v : HighMark w A C D e k) (u : ReturnTo w A a b)
    (hit : D.ends w b) : D.len ≤ b-a := by
  have := v.clean.2.2 _ _ hit u.start u.later
  omega
lemma HighMark.room (v : HighMark w A C D e k) (u : Trace w A e)
    (hi : k ≤ counts w C e i) : D.len ≤ e (i+1)-e i :=
  v.fits (u.step i) ((v.level i).mpr hi)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchor_present (f : LiveSpan w C A a b) (hit : (piece C a b).ends w (e (i+1))) :
    depth w C a b ≤ counts w C e i := by
  have cp := f.1.transfer h.best.toEndPair.flip hit
  have low : e i < e (i+1)-(b-a) := by
    rcases lt_trichotomy (e i) (e (i+1)-(b-a)) with l|eq|gt
    · exact l
    · have := h.best.apart _ _ (h.step i).start cp.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := cp.first _ gt (h.step i).start
    have := (h.step i).later
    omega
  obtain ⟨j,z,l,eq,le,v⟩ := h.locate cp low
  have same := h.strict.injective eq
  have jj : j = i := by omega
  subst j
  unfold counts
  rw [tour_tally v,depth_le h.best.toBestPair f v.back]
  omega
lemma anchor_level (f : LiveSpan w C A a b) (i : ℕ) :
    (piece C a b).ends w (e (i+1)) ↔ depth w C a b ≤ counts w C e i := by
  refine ⟨h.anchor_present f,?_⟩
  intro le
  obtain ⟨z,v⟩ := h.positive ((depth_pos f).trans_le le)
  unfold counts at le
  rw [tour_tally v,depth_le h.best.toBestPair f v.back] at le
  exact h.best.toBestPair.flip.chain f v.back le

theorem high_mark (pos : 0 < k) (le : k ≤ cap w C S) :
    ∃ D, HighMark w A C D e k := by
  obtain ⟨i,_,eq⟩ := h.realize pos le 0
  obtain ⟨t,v⟩ := h.positive (i := i) (by omega)
  have f := v.back
  have clean := f.1.clean h.best.toEndPair.flip
  have size := f.1.room h.best.toEndPair.flip
  refine ⟨piece C t (e (i+1)),f.2,clean.hardEnd h.best.left,?_,f.1.hit,clean,?_⟩
  · change A.len+C.len ≤ e (i+1)-t+C.len
    omega
  intro j
  unfold counts at eq
  rw [tour_tally v] at eq
  rw [← eq]
  exact h.anchor_level f j
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d f g i j x y z t p : ℤ}
lemma stepped (u : SameReturn w a b c d) (eq : c = a+p)
    (lo : a ≤ i) (hi : i < b) : w i = w (i+p) := by
  have cp := u.2 (i-a) (by omega) (by omega)
  rwa [show a+(i-a) = i by omega,show c+(i-a) = i+p by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma ordered_tail (u : Tour w A C a b x) (v : Tour w A C c d y)
    (late : L ≤ a) (later : L ≤ c) (le : b-x ≥ d-y) :
    Tail w w b d (d-y+C.len+1) := by
  have cp := h.best.toBestPair.flip.chain v.back u.back le
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  have low := u.out.later
  have high := v.out.later
  intro k lo hi
  by_cases more : -(d-y+C.len) ≤ k
  · exact cp.flip _ more hi
  rw [show b+k = b-(d-y)-C.len-1 by omega,show d+k = y-C.len-1 by omega,
    h.flip.prior hit.fromA (by omega),h.flip.prior v.out.hit (by omega)]

theorem ordered (u : Tour w A C a b x) (v : Tour w A C c d y)
    (r : Tour w A C f g z) (exit_ : Direct w A C i t)
    (early : L ≤ a) (_left : b ≤ c) (middle : d ≤ f) (_right : g ≤ i)
    (ge : tally w C c d ≤ tally w C a b) (same : tally w C c d = tally w C f g)
    (gap : SameReturn w b c d f) (end_ : SameReturn w d f g i) : False := by
  have ub := u.back.1.later
  have ux := u.out.later
  have vc := v.out.later
  have vd := v.back.1.later
  have rz := r.out.later
  have rg := r.back.1.later
  have xy := u.out.unique h.best.toBestPair v.out
  have yz := v.out.unique h.best.toBestPair r.out
  have zt := r.out.unique h.best.toBestPair exit_
  have l := gap.1
  have m := end_.1
  have vr := same_tour h.best.toBestPair.flip v r same
  have len := vr.1
  have order := (tour_order h.best.toBestPair v u).mp ge
  have head := h.ordered_tail u v early (by omega) (by omega)
  let lag := z-f-C.len-1
  have lagEq : lag = z-f-C.len-1 := rfl
  have body (k : ℤ) (lo : b ≤ k) (hi : k < f) : w k = w (k+(f-c)) := by
    rcases lt_or_ge k c with lt|lc
    · exact stepped gap (by omega) lo lt
    rcases lt_or_ge k d with lt|ld
    · exact stepped vr (by omega) lc lt
    exact stepped end_ (by omega) ld hi
  have pc := h.best.right.pos
  have cube := buildCube (w := w) (a := b) (b := d) (c := f) (d := i)
    (p := f-c) (s := lag) (by omega) (by omega) (by omega) body
    (head.sub (by omega))
    ((direct_same h.best.toBestPair r.out exit_).2.sub (by omega))
  have bound := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := h.actual.bp
  have := h.base
  have room := exit_.toChange.toUntilEnd.room h.best.toEndPair
  have force := h.actual.force _ _ (by omega) (by omega) cube
  have before := h.flip.prior exit_.hit (by omega)
  rw [show i+lag = t-C.len-1 by omega,before] at force
  omega
end Both
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {i j q r n : ℕ}
lemma moveEnd (cp : Block w w a x s) (hit : C.ends w t)
    (lo : a ≤ t-C.len) (hi : t ≤ a+s) : C.ends w (x+(t-a)) := by
  intro k lk hk
  rw [hit _ lk hk,show t+k = a+(t-a+k) by omega,show x+(t-a)+k = x+(t-a+k) by omega]
  exact cp _ (by omega) (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basic : B ≤ e 0 := by
  have := h.actual.bp
  have := h.base
  have := h.initial
  omega
lemma numeric : spanLabel e i < spanLabel e j ↔
    e (i+1)-e i < e (j+1)-e j := by
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel
  omega
lemma lt_count (z : 0 < counts w C e i) (lt : spanLabel e i < spanLabel e j) :
    counts w C e i < counts w C e j := by
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact (lt.not_ge (h.self_short eq z).le).elim
  exact lt_of_not_ge (fun le => lt.not_ge ((h.label_le gt z).mpr le))
lemma larger_source (z : 0 < counts w C e j)
    (v : Restored w (e (i+1)) (e (j+1)) d)
    (full : e (j+1)-e j ≤ d) (clipped : d < e (j+1)-e j+A.len) :
    counts w C e j < counts w C e i := by
  apply h.lt_count z
  rcases lt_trichotomy (spanLabel e i) (spanLabel e j) with lt|eq|gt
  · obtain ⟨c,tour⟩ := h.positive z
    have size := (h.numeric.mp lt)
    have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) size v.copy
    have := (tour.len h.best.toEndPair).1
    omega
  · have len := ((h.literal.code _ _).mp eq).1
    have := h.matching (h.step i) (h.step j) (h.late i) (h.late j) len v
    omega
  exact gt
lemma later_split (v : Tour w A C (e i) (e (i+1)) c)
    (last : Direct w C A t (e (i+1))) (start : c ≤ t)
    (fo : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s)
    (far : t ≤ e i+s) : counts w C e i < counts w C e j := by
  have size := (v.len h.best.toEndPair).1
  have hit := moveEnd fo.common.flip last.fromA (by omega) far
  have room := fo.bound
  have := v.out.later
  have := h.late j
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have ne := h.literal.different fo
  apply h.lt_count (tour_pos v)
  unfold spanLabel at ne ⊢
  omega
lemma partial_target (v : F3Trace.Window w A e n l p s f B q 1)
    (z : 0 < counts w C e (n-q)) : counts w C e (n-q) < counts w C e n := by
  obtain ⟨c,u⟩ := h.positive z
  obtain ⟨t,le,o⟩ := u.endLeg h.ready (h.late _)
  have lim := o.toChange.toUntilEnd.room h.best.toEndPair.flip
  have cut : f < e n-p+s+A.len := (v.clip.resolve_left (by omega)).2
  rw [v.next,← v.back] at cut
  exact h.later_split u o le v.fork (by omega)
lemma partial_one (v : F3Trace.Window w A e (i+2) l p s f B 1 1)
    (z : 0 < counts w C e (i+1)) : counts w C e (i+1) < counts w C e i := by
  have cp := v.restoreOne h.actual h.basic rfl rfl
  have eq := v.back
  have end_ := v.next
  rw [show i+2-1 = i+1 by omega] at cp eq end_
  have cut : f < e (i+2)-p+s+A.len := (v.clip.resolve_left (by omega)).2
  have := v.pay.inside
  have : e (i+2) = e (i+1+1) := rfl
  apply h.larger_source z cp <;> omega
end Stream
end Alternating

namespace F3Trace
open CurlingWords
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {D price y : ℕ → ℕ}
  {B M l p s f : ℤ} {i k n t a q r : ℕ}

structure Bid (w : Line) (A : Marker) (e : ℕ → ℤ) (D y : ℕ → ℕ)
    (a t i : ℕ) (l p s f B : ℤ) (q r : ℕ) : Prop where
  agree : ∀ j ≤ t, D (a+j) = y j
  initial : ForkAt w A (e (a+t)) (e (a+t+1)) (e i) (e (i+1)) l
  win : Window w A e (a+t) l p s f B q r
  width : 2*q ≤ t+r
namespace Ranked
variable (h : Ranked w A e D price)
include h
lemma affordable (v : Window w A e (a+t) l p s f B q r)
    (walk : ∀ j ≤ t, D (a+j) = y j)
    (settled : ∀ j, k ≤ j → Often D (fun i => D (j+i)) (t+1))
    (large : 2*(k+t+1) ≤ a) (best : Cheapest D price y t) : 2*q ≤ t+r := by
  by_contra! bad
  have rle := v.small
  have fit := v.fits
  have le : k ≤ a-q := by omega
  have other := (settled _ le).next (i := t) (by omega)
  have same (i : ℕ) (lt : i < t) : D (a-q+i) = y i := by
    have cp := v.matched (i := a-q+i) (by omega) (by omega)
    have eq := (h.code _ _).mpr cp
    rw [show a-q+i+q = a+i by omega] at eq
    exact eq.trans (walk i lt.le)
  have cheap : price (y t) ≤ price (D (a-q+t)) := best _ (other.change same)
  have strict := (h.lower _ _).mpr ⟨s,v.fork⟩
  rw [show a+t-q = a-q+t by omega, walk t le_rfl] at strict
  exact strict.not_ge cheap

theorem bid (finite : FiniteLetters D) (off : Offers w A e B n)
    (live : Often D y (t+1)) (best : Cheapest D price y t)
    (cheap : price (D i) < price (y t)) (N : ℕ) :
    ∃ a l p s f q r, N ≤ a ∧ Bid w A e D y a t i l p s f B q r := by
  obtain ⟨k,settled⟩ := finite.settled (t+1)
  obtain ⟨a,large,copy⟩ := live (max (max N n) (2*(k+t+1)))
  have walk (j : ℕ) (le : j ≤ t) := copy j (by omega)
  obtain ⟨l,init⟩ := (h.lower i (a+t)).mp (by rwa [walk t le_rfl])
  obtain ⟨p,s,f,q,r,v⟩ := off (a+t) (by omega) _ _ init
  exact ⟨a,l,p,s,f,q,r,by omega,walk,init,v,h.affordable v walk settled (by omega) best⟩
end Ranked

namespace Bid
variable (u : Bid w A e D y a t i l p s f B q r)
include u
lemma positive : 0 < q := u.win.pos
lemma tag : r ≤ 1 := u.win.small
lemma copies (h : Coding w A e D) (lo : t+1+r ≤ k+3*q) (hi : k+q < t) :
    y k = y (k+q) := by
  rw [← u.agree k (by omega), ← u.agree (k+q) (by omega), ← Nat.add_assoc]
  exact (h.code _ _).mpr (u.win.matched (by omega) (by omega))
lemma test (h : Coding w A e D) (big : 2 ≤ q) : CurlingCycle.Test y t q r :=
  ⟨u.tag,big,u.width,fun _ lo hi => u.copies h lo hi⟩
lemma le : q ≤ t := by
  have := u.tag
  have := u.width
  omega
lemma comparator (h : Ranked w A e D price) : price (y (t-q)) < price (y t) := by
  have less := (h.lower _ _).mpr ⟨s,u.win.fork⟩
  have := u.le
  rw [show a+t-q = a+(t-q) by omega, u.agree (t-q) (by omega),
    u.agree t le_rfl] at less
  exact less
lemma sourceC (act : Actual w B M) (base : B ≤ e 0) (c : r = 0) (fit : 3*q ≤ t) :
    Restored w (e (a+(t-3*q)+1)) (e (a+t-q+1))
      (e (a+t-q+1)-e (a+t-q)-s) :=
  u.win.completeFrom act base c (by omega)
end Bid
end F3Trace

namespace Alternating
open F1Rows F3Trace CurlingWords
def Names (w : Line) (C : Marker) (e : ℕ → ℤ) (Q : ℕ → ℕ) : Prop :=
  ∀ i, 0 < counts w C e i → spanLabel e i = Q (counts w C e i)

structure Book (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) : Prop extends Stream w A C R S B M L e where
  rank : Ranked w A e (spanLabel e) price
  names : Names w C e Q
  prefers : ∀ i j, 0 < counts w C e i → counts w C e j = 0 →
    price (spanLabel e i) < price (spanLabel e j)
  pos : 0 < H
  valid : H ≤ cap w C S
  minimum : ∀ i, price (Q H) ≤ price (spanLabel e i)

def BookSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) : Prop :=
  (StreamSpec w A C R S B M L e) ∧
  (RankedSpec w A e (spanLabel e) price) ∧
  (Names w C e Q) ∧
  (∀ i j, 0 < counts w C e i → counts w C e j = 0 →
    price (spanLabel e i) < price (spanLabel e j)) ∧
  (0 < H) ∧
  (H ≤ cap w C S) ∧
  (∀ i, price (Q H) ≤ price (spanLabel e i))

lemma Book.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) :
    Book w A C R S B M L e price Q H ↔ BookSpec w A C R S B M L e price Q H := by
  unfold BookSpec
  simp only [← Stream.iff_spec, ← Ranked.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n H t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma nameable : ∃ Q, Names w C e Q := by
  classical
  have ex : ∀ n, ∃ u, ∀ i, 0 < n → counts w C e i = n → spanLabel e i = u := by
    intro n
    by_cases ok : 0 < n ∧ n ≤ cap w C S
    · obtain ⟨j,_,eq⟩ := h.realize ok.1 ok.2 0
      have hj : 0 < counts w C e j := by omega
      refine ⟨spanLabel e j,?_⟩
      intro i pos hit
      have hi : 0 < counts w C e i := by omega
      exact le_antisymm ((h.label_le hi hj).mpr (by omega))
        ((h.label_le hj hi).mpr (by omega))
    refine ⟨0,?_⟩
    intro i pos hit
    exact (ok ⟨pos,hit ▸ h.count_bound i⟩).elim
  choose Q hQ using ex
  exact ⟨Q,fun i hi => hQ _ i hi rfl⟩
lemma selfExists (N : ℕ) : ∃ i, N ≤ i ∧ counts w C e i = 0 := by
  obtain ⟨a,late,atA⟩ := h.best.oftenA (e N)
  obtain ⟨c,l,atC⟩ := h.best.oftenC a
  obtain ⟨f,v,eq⟩ := h.toBoth.flip.stream atC ((h.late N).trans (late.trans l))
  obtain ⟨j,_,two⟩ := v.realize (n := 2) (by omega) h.toBoth.flip.cap_two 0
  obtain ⟨x,tour⟩ := v.positive (i := j) (by omega)
  have dep : depth w A x (f (j+1)) = 2 := (tour_tally tour).symm.trans two
  obtain ⟨b,sl⟩ := split_depth h.best.toLivePair.flip tour.back (by omega)
  have r : ReturnTo w A x b := ⟨sl.next,sl.span.1.fromA⟩
  have := v.strict.monotone (Nat.zero_le j)
  have := tour.out.later
  obtain ⟨i,le,fi,gi⟩ := h.atReturn (i := N) r (by omega)
  exact ⟨i,le,by unfold counts; rw [fi,gi]; exact slice_tally sl⟩
lemma available : ∃ N, Offers w A e B N :=
  h.toTrace.offers h.actual h.best.left (h.base.trans h.initial)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma atCount (eq : counts w C e i = n) (pos : 0 < n) : spanLabel e i = Q n := by
  rw [h.names i (by omega),eq]
lemma counted (pos : 0 < n) (le : n ≤ cap w C S) :
    Present (spanLabel e) (Q n) := by
  intro N
  obtain ⟨i,hi,eq⟩ := h.realize pos le N
  exact ⟨i,hi,h.atCount eq pos⟩
lemma identifies (pos : 0 < n) (le : n ≤ cap w C S) (eq : spanLabel e i = Q n) :
    counts w C e i = n := by
  obtain ⟨j,_,f⟩ := h.realize pos le 0
  exact (h.count_unique (eq.trans (h.atCount f pos).symm)).trans f
lemma order (pi : 0 < i) (ij : i < j) (lim : j ≤ cap w C S) : Q i < Q j := by
  obtain ⟨a,_,x⟩ := h.realize pi (ij.le.trans lim) 0
  obtain ⟨b,_,y⟩ := h.realize (pi.trans ij) lim 0
  rw [← h.atCount x pi, ← h.atCount y (pi.trans ij)]
  exact lt_of_not_ge (fun le => by
    have := (h.label_le (i := b) (j := a) (by omega) (by omega)).mp le
    omega)
lemma head : Present (spanLabel e) (Q H) :=
  h.counted h.pos h.valid
lemma higher (ne : spanLabel e i ≠ Q H) : price (Q H) < price (spanLabel e i) := by
  obtain ⟨j,_,eq⟩ := h.head 0
  refine lt_of_le_of_ne (h.minimum i) ?_
  intro tie
  rw [← eq] at tie
  exact ne ((h.rank.separates i j tie.symm).trans eq)
lemma winner (eq : spanLabel e i = Q H) : counts w C e i = H :=
  h.identifies h.pos h.valid eq
lemma first22 (eq : spanLabel e i = Q H) : w (e i) = 2 ∧ w (e i+1) = 2 := by
  obtain ⟨j,x,y⟩ := h.starts22
  have := h.best.toLivePair.nontrivial
  have := (h.step i).span h.best.left
  have hp := (h.step j).span h.best.left
  by_cases tie : spanLabel e j = Q H
  · have cp := ((h.literal.code i j).mp (eq.trans tie.symm)).2
    exact ⟨by simpa only [add_zero,x] using cp 0 le_rfl (by omega),
      (cp 1 (by omega) (by omega)).trans y⟩
  obtain ⟨s,f⟩ := (h.rank.lower i j).mp (by rw [eq]; exact h.higher tie)
  have nonneg := f.nn
  have high := f.high
  have big : 1 < s := by
    by_contra! le
    rcases eq_or_lt_of_le le with one|zero
    · rw [one,y] at high
      omega
    rw [show s = 0 by omega, add_zero,x] at high
    omega
  exact ⟨by simpa only [add_zero,x] using (f.common 0 le_rfl (by omega)).symm,
    (f.common 1 (by omega) big).symm.trans y⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j k n H J t : ℕ}

structure Greatest (D price : Seq) (J : ℕ) : Prop where
  live : Present D J
  peak : ∀ i, price (D i) ≤ price J

def GreatestSpec (D price : Seq) (J : ℕ) : Prop :=
  (Present D J) ∧
  (∀ i, price (D i) ≤ price J)

lemma Greatest.iff_spec (D price : Seq) (J : ℕ) :
    Greatest D price J ↔ GreatestSpec D price J := by
  unfold GreatestSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma singleton (v : Present D J) : Often D (fun _ => J) 1 := by
  intro N
  obtain ⟨a,late,hit⟩ := v N
  exact ⟨a,late,fun i hi => by rw [show i = 0 by omega,Nat.add_zero]; exact hit⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma final_step (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1)) :
    ∃ c, Slice w A C (e i) (e (i+1)) c ∧ Direct w A C (e (i+1)) c := by
  obtain ⟨c,s⟩ := h.zero self
  obtain ⟨d,p⟩ := h.positive after_
  have eq := s.piece.1.toNextEnd.unique p.out.toChange.toUntilEnd.toNextEnd
  subst d
  exact ⟨c,s,p.out⟩
lemma final_eq (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1))
    (self' : counts w C e j = 0) (after' : 0 < counts w C e (j+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s,u⟩ := h.final_step self after_
  obtain ⟨d,p,v⟩ := h.final_step self' after'
  have len := u.unique h.best.toBestPair v
  have eq : depth w A (e i) c = depth w A (e j) d := by
    rw [depth_step s, depth_step p,depth_one u h.best.toEndPair.flip,
        depth_one v h.best.toEndPair.flip]
  have := (depth_eq h.best.toBestPair.flip s.span p.span).mp eq
  unfold spanLabel
  omega
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h

theorem greatest : ∃ J, Greatest (spanLabel e) price J := by
  classical
  obtain ⟨b,ub⟩ := h.finite
  let capP := (Finset.range b).sup price
  have bound (i : ℕ) : price (spanLabel e i) ≤ capP :=
    Finset.le_sup (f := price) (Finset.mem_range.mpr (ub i))
  have ex : ∃ n, ∃ i, price (spanLabel e i) + n = capP :=
    ⟨capP-price (spanLabel e 0),0,by have := bound 0; omega⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨_,h.present i,?_⟩
  intro j
  have := bound j
  have := Nat.find_min' ex (m := capP-price (spanLabel e j)) ⟨j,by omega⟩
  omega
lemma isSelf (g : Greatest (spanLabel e) price J) (eq : spanLabel e i = J) :
    counts w C e i = 0 := by
  by_contra! ne
  obtain ⟨j,_,zero⟩ := h.selfExists 0
  have lt := h.prefers i j (by omega) zero
  rw [eq] at lt
  exact lt.not_ge (g.peak j)
lemma bid (live : Often (spanLabel e) y (t+1))
    (cheap : Cheapest (spanLabel e) price y t) (ne : y t ≠ Q H) (N : ℕ) :
    ∃ a i l p s f q r, N ≤ a ∧ spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B q r := by
  obtain ⟨j,_,target⟩ := live.present (i := t) (by omega) 0
  obtain ⟨i,_,low⟩ := h.head 0
  have strict : price (spanLabel e i) < price (y t) := by
    rw [low,← target]
    exact h.higher (by rwa [target])
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,le,v⟩ := h.rank.bid h.finite off live cheap strict N
  exact ⟨a,i,l,p,s,f,q,r,le,low,v⟩
lemma rise (live : Often (spanLabel e) y 2)
    (cheap : Cheapest (spanLabel e) price y 1) (ne : y 1 ≠ Q H) :
    price (y 0) < price (y 1) := by
  obtain ⟨_,_,_,_,_,_,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.positive
  have := v.le
  have := v.comparator h.rank
  rwa [show 1-q = 0 by omega] at this
lemma first_pair (g : Greatest (spanLabel e) price J) : Pair (spanLabel e) J (Q H) := by
  obtain ⟨y,v,agree,cheap⟩ := (singleton g.live).extend h.finite price
  have x : y 0 = J := agree 0 (by omega)
  have win : y 1 = Q H := by
    by_contra ne
    have u := h.rise v cheap ne
    obtain ⟨i,_,eq⟩ := v.present (i := 1) (by omega) 0
    rw [x,← eq] at u
    exact u.not_ge (g.peak i)
  have p := v.pair (i := 0) (by omega)
  change Pair (spanLabel e) (y 0) (y 1) at p
  rwa [x,win] at p
lemma lastSelf (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0)
    (after_ : 0 < counts w C e (i+1)) : spanLabel e i = J := by
  obtain ⟨j,_,eq,u⟩ := h.first_pair g 0
  have hj := h.winner u
  exact (h.final_eq self after_ (h.isSelf g eq) (by rw [hj]; exact h.pos)).trans eq
end Book
end Alternating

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

def TurnSpec (D price : Seq) (X W Y : ℕ) : Prop :=
  (Four D X W W Y) ∧
  (∀ v, Four D X W W v → price Y ≤ price v)

lemma Turn.iff_spec (D price : Seq) (X W Y : ℕ) :
    Turn D price X W Y ↔ TurnSpec D price X W Y := by
  unfold TurnSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

structure Exit (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop where
  begin_ : spanLabel e a = X
  one : spanLabel e (a+1) = W
  two : spanLabel e (a+2) = W
  next : spanLabel e (a+3) = Y
  fork : ForkAt w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s
  restore : Restored w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s)

def ExitSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop :=
  (spanLabel e a = X) ∧
  (spanLabel e (a+1) = W) ∧
  (spanLabel e (a+2) = W) ∧
  (spanLabel e (a+3) = Y) ∧
  (ForkAtSpec w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s) ∧
  (RestoredSpec w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s))

lemma Exit.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) :
    Exit w A e X W Y a s ↔ ExitSpec w A e X W Y a s := by
  unfold ExitSpec
  simp only [← ForkAt.iff_spec, ← Restored.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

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
lemma copy_count (g : EndPair w A C) (p : ReturnTo w A a b)
    (last : Direct w C A t b) (cp : Block w w a x s)
    (low : t-C.len ≤ a+s) (hi : x+s < y) :
    tally w C a b ≤ tally w C x y + 1 := by
  let F (k : ℕ) : ℕ := if b-k = t then 0 else (y-(x+(b-k-a))).toNat
  have move (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      b-k ≤ t-C.len ∧ a ≤ b-k-C.len ∧ C.ends w (x+(b-k-a)) := by
    obtain ⟨lo,hit⟩ := spot.mp hk
    have start := g.apart _ _ p.start hit
    have stop := g.apart _ _ p.hit hit
    have := g.left.pos
    have := g.right.pos
    have lt : b-k < t := by
      by_contra! bad
      exact last.empty _ (by omega) (by omega) hit
    have := g.right.distance hit last.fromA lt
    exact ⟨by omega,by omega,moveEnd cp hit (by omega) (by omega)⟩
  have eval (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      (F k : ℤ) = y-(x+(b-k-a)) ∧ 0 < F k := by
    have := (move k hk ne).1
    unfold F
    rw [ite_eq_right ne]
    omega
  unfold tally
  refine le_trans (b := (insert 0 (spots w C x y)).card) ?_ (Finset.card_insert_le _ _)
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    change F k ∈ insert 0 (spots w C x y)
    rw [Finset.mem_insert]
    by_cases eq : b-k = t
    · exact Or.inl (ite_eq_left eq)
    right
    have := (spot.mp hk).1
    have tag := (eval k hk eq).1
    rw [spot,show y-↑(F k) = x+(b-k-a) by omega]
    exact ⟨by omega,(move k hk eq).2.2⟩
  intro k hk j hj same
  by_cases u : b-k = t
  · have fk : F k = 0 := ite_eq_left u
    by_cases v : b-j = t
    · omega
    have := (eval j hj v).2
    omega
  have ek := eval k hk u
  by_cases v : b-j = t
  · have fj : F j = 0 := ite_eq_left v
    omega
  have ej := eval j hj v
  omega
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
lemma count_move (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q H) Y i s) :
    H ≤ counts w C e (i+3) + 1 := by
  have eq := h.winner u.two
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by rw [eq]; exact h.pos)
  obtain ⟨t,_,last⟩ := v.endLeg h.ready (h.late (i+3))
  have lim := h.last_lag g u last
  rw [← eq]
  exact copy_count h.best.toEndPair (h.step (i+2)) last u.fork.common.flip
    lim.1.le u.fork.bound
lemma pivot (g : Greatest (spanLabel e) price J) (two : 2 ≤ H) :
    ∃ k, 0 < k ∧ k ≤ cap w C S ∧ (k+1 = H ∨ H < k) ∧
      Turn (spanLabel e) price J (Q H) (Q k) ∧
      ∀ N, ∃ i s, N ≤ i ∧ Exit w A e J (Q H) (Q k) i s := by
  obtain ⟨Y,v,o⟩ := h.first_exit g
  obtain ⟨i,s,_,u⟩ := o 0
  have move := h.count_move g u
  have pos : 0 < counts w C e (i+3) := by omega
  have hit := h.names (i+3) pos
  have eq := u.next.symm.trans hit
  have ne : counts w C e (i+3) ≠ H := by
    intro tie
    rw [tie] at eq
    exact h.notTriple v.word eq
  exact ⟨_,pos,h.count_bound _,by omega,eq ▸ v,eq ▸ o⟩
end Book
end Alternating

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
lemma inner (best : BestPair w A C) :
    ∃ t, ForkAt w C d t c d (a+β-c) ∧ d+(a+β-c) < b := by
  obtain ⟨t,nx⟩ := best.oftenC.next d
  have last := u.back
  have bf : b ≤ t := le_of_not_gt (fun lt => last.empty _ nx.later lt nx.hit)
  have cp := direct_copy best.flip u.back u.last
  have facts := u.sizes best
  have := u.hi
  have := u.fo.bound
  have := u.long.out.later
  have sd : d+(a+β-c) < b := by omega
  refine ⟨t,⟨⟨nx,u.back.fromA⟩,⟨u.self.next,u.long.out.hit⟩,by omega,
    by omega,by omega,?_,?_,?_⟩,sd⟩
  · intro i lo hi
    have f := u.fo.common (c+i-a) (by omega) (by omega)
    rw [show x+(c+i-a) = z+i by omega,show a+(c+i-a) = c+i by omega] at f
    exact (cp i lo (by omega)).trans f
  · rw [cp _ (by omega) (by omega),show z+(a+β-c) = x+β by omega]
    exact u.fo.high
  rw [show c+(a+β-c) = a+β by omega]
  exact u.fo.low
end Twin
end Alternating


end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
