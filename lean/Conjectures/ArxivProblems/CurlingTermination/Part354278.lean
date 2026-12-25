import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3542781
import Conjectures.ArxivProblems.CurlingTermination.Part354052
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354278, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H2R1H3
namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
def ChoiceAt (w : Line) (C : Marker) (e : ℕ → ℤ) (z y : ℕ) (j : ℤ) :=
  ∃ i n, weight e i = z ∧ weight e n = y ∧ ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atStart (fo : ChoiceAt w C e z y j) : S.span ≤ j := by
  obtain ⟨i,n,_,_,u⟩ := fo
  by_contra! bad
  have first := h.layout.firstText (h.step n).start (h.step i).start (h.late n) (h.late i)
    j u.nn bad
  rw [u.high,u.low] at first
  omega
lemma atPieces (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x Y) :
    (∀ u, 0 ≤ u → u < X.1 → u < Y.1 → x+u < j → X.2 u = Y.2 u) ∧
      (x ≤ j → j-x < X.1 → j-x < Y.1 → X.2 (j-x) = 2 ∧ Y.2 (j-x) = 3) := by
  obtain ⟨a,b,ea,eb,fork⟩ := fo
  obtain ⟨i,eq,nn,cp⟩ := l
  obtain ⟨n,tag,_,cq⟩ := r
  have d := h.moveFork fork (eb.trans tag.symm) (ea.trans eq.symm)
  constructor
  · intro u p s t b
    rw [←cp _ p s,←cq _ p t]
    exact (d.common _ (by omega) b).symm
  intro pos s t
  rw [←cp _ (by omega) s,←cq _ (by omega) t,show x+(j-x) = j by omega]
  exact ⟨d.low,d.high⟩
lemma atSame (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x X)
    (p : x ≤ j) : x+X.1 ≤ j := by
  by_contra! bad
  obtain ⟨a,b⟩ := (h.atPieces fo l r).2 p (by omega) (by omega)
  omega
lemma atBreak (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x Y)
    (p : x ≤ j) (br : BreakAt X Y k) : j = x+k := by
  obtain ⟨c,d⟩ := h.atPieces fo l r
  have := br.short
  have := br.long
  rcases lt_trichotomy j (x+k) with t|t|t
  · obtain ⟨a,b⟩ := d p (by omega) (by omega)
    have := br.pre (j-x) (by omega) (by omega)
    omega
  · exact t
  have := c k br.nn br.short br.long t
  have := br.low
  have := br.high
  omega
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace FiveSetup
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma word : token w A C S z 0 = X ∧ token w A C S z 1 = X ∧
    token w A C S z 2 = Y ∧ token w A C S z 3 = X := by
  have l := d.read.len
  unfold token
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega),
    d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega),l]
  simp
lemma head (l : countOf w A C S b = 2 ∨ countOf w A C S b = 4) : token w A C S b 0 = X := by
  unfold token
  rw [d.lettersAt (by omega) (by omega),ite_eq_right (by omega)]
lemma nextY (l : countOf w A C S b = 4) : token w A C S b 1 = Y := by
  unfold token
  rw [d.lettersAt (by omega) (by omega),ite_eq_left (by omega)]
lemma upperA (l : countOf w A C S a = 2) : incoming w A C S a = Y := by
  have := d.read.len
  rw [incoming_eq (z:=z) (by omega),show countOf w A C S z-countOf w A C S a-1 = 2 by omega]
  exact d.word.2.2.1
lemma xy : BreakAt X Y j := by
  have g := (d.lo.chain d.hi).2
  rwa [min_eq_right d.read.order.le] at g
end FiveSetup

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fivePieces : Piece w e z S.span X ∧ Piece w e z (S.span+X.1) X ∧
    (z:ℤ)-a = X.1+X.1+Y.1 := by
  have two := (h.fiveCounts mc d).1
  have := d.read.len
  obtain ⟨l,r,s,_⟩ := d.word
  have p := h.startSpot mc.rise.row.minimum
  have p' := p.step (by omega) l
  have p'' := (p'.step (by omega) r).step (by omega) s
  have := h.spotDiff p'' mc.small.1 (by omega)
  exact ⟨h.spotPiece p (by omega) l,h.spotPiece p' (by omega) r,by omega⟩
lemma fiveWidth (u : SplitAt w C e z a n i t s) :
    s = S.span+X.1+Y.1+j := by
  have p := h.fullK d.gate u mc.small.1
  rw [d.upperA (h.fiveCounts mc d).1] at p
  have eq := h.triangle d.read.start.suffix.symm d.read.tail.suffix.symm p
    (by change X.1-j+0 < X.1-k+X.1; have := d.hi.nn; have := d.lo.short; omega)
  change S.span+((z:ℤ)-s-(a:ℤ)) = X.1-j+0 at eq
  have := (h.fivePieces mc d).2.2
  omega
lemma fiveImage : b = a ∧ k = Y.1+j := by
  obtain ⟨two,_,num⟩ := h.fiveCounts mc d
  obtain ⟨n,key,eq⟩ := mc.key
  obtain ⟨i,t,s,u⟩ := h.keyHit key
  have fork : ChoiceAt w C e z b s := ⟨t,n,u.base,eq,u.fork⟩
  obtain ⟨l,r,_⟩ := h.fivePieces mc d
  have first := h.startSpot mc.target.1
  have next := first.step (by omega) (d.head num)
  have bound := h.atSame fork l (h.spotPiece first (by omega) (d.head num)) (h.atStart fork)
  have size := h.fiveWidth mc d u
  rcases num with sm|lg
  · have tag := (h.spotEnd d.gate next (by omega)).1
    have := h.atBreak fork r tag bound d.lo
    obtain ⟨c,_,p⟩ := mc.small.1 0
    have v := h.count_eq n c
    rw [eq,p] at v
    exact ⟨v.mp (by omega),by omega⟩
  have := h.atBreak fork r (h.spotPiece next (by omega) (d.nextY lg)) bound d.xy
  have := d.hi.long
  have := d.hi.nn
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma suffixStart (s : SuffixAt w f X Y p) : A.len ≤ p := by
  obtain ⟨i,n,_,_,g⟩ := s.proof
  have low (a : ℕ) := preceded h.layout.actual h.layout.best h.layout.live
    (h.trace.step (a+1)).start (h.lateA (a+1))
  have cp : Tail w w (f (i+1)) (f (n+1)) (A.len+1) := by
    intro u l r
    by_cases t : -A.len ≤ u
    · exact (h.trace.step i).hit.same (h.trace.step n).hit u t r
    rw [show f (i+1)+u = f (i+1)-A.len-1 by omega,
      show f (n+1)+u = f (n+1)-A.len-1 by omega,low,low]
  have := g.le cp (by rw [show f (n+1)-(A.len+1) = f (n+1)-A.len-1 by omega,low])
  omega
end ATape

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
omit d in
lemma fiveSizes : countOf w A C S z < countOf w A C S r ∧
    countOf w A C S r < countOf w A C S m := by
  obtain ⟨i,eq⟩ := mc.rise.row.sample
  obtain ⟨n,tag⟩ := mc.rise.row.maxSeen
  obtain ⟨u,_,hit⟩ := mc.present 0
  rw [←eq,←tag,←hit,h.count_lt,h.count_lt,eq,tag,hit]
  exact ⟨mc.lower,mc.upper⟩
lemma fiveStart : token w A C S m 0 = X ∧ token w A C S m 1 = X ∧
    token w A C S m 2 = Y ∧ token w A C S m 3 = X := by
  have r := h.rise_pay mc.rise.pay
  have := d.read.len
  obtain ⟨x₀,x₁,x₂,x₃⟩ := d.word
  exact ⟨(prefix_token r (by omega)).trans x₀,(prefix_token r (by omega)).trans x₁,
    (prefix_token r (by omega)).trans x₂,(prefix_token r (by omega)).trans x₃⟩
lemma fiveGap : countOf w A C S m = countOf w A C S r+3 := by
  obtain ⟨n,g,tag⟩ := mc.select
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  have d' := h.completeSplit win cmp (src : weight e (n-3*q) = r)
  have fo : ChoiceAt w C e m a _ := ⟨_,_,cmp,tag.trans (h.fiveImage mc d).1,win.fork⟩
  obtain ⟨two,_,_⟩ := h.fiveCounts mc d
  obtain ⟨lo,hi⟩ := h.fiveSizes mc
  have := d.read.len
  have bound := (h.key_agree d').1
  rw [tag,(h.fiveImage mc d).1] at bound
  by_contra bad
  have p := h.startSpot mc.rise.row.maximum
  have t := h.startSpot mc.small.1
  obtain ⟨left,right,_⟩ := h.fiveStart mc d
  have x := d.head (Or.inl two)
  have p' := p.step (by omega) left
  have t' := t.step (by omega) x
  have past := h.atSame fo (h.spotPiece p (by omega) left) (h.spotPiece t (by omega) x) (h.atStart fo)
  have eq := h.atBreak fo (h.spotPiece p' (by omega) right)
    (h.spotEnd d.gate t' (by omega)).1 past d.lo
  have width := h.suffixStart (h.fullK d.gate d' mc.present)
  have nn := d.lo.nn
  have clip : X.1-k < A.len := (d.read.tail.clip.resolve_left (by omega)).2
  have pos := h.layout.best.left.pos
  rcases show countOf w A C S m = 1+countOf w A C S r ∨
      countOf w A C S m = 2+countOf w A C S r by omega with m₁|m₂
  · have := h.spotDiff p' mc.present m₁
    omega
  have := h.spotDiff (p'.step (by omega) right) mc.present m₂
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atBeyond (fo : ChoiceAt w C e z y s) (l : Piece w e z x Y) (r : Piece w e y x Z)
    (p : x ≤ s) (a : BreakAt O Y j) (b : BreakAt O Z j) : x+j < s := by
  by_contra! bad
  obtain ⟨u,v⟩ := (h.atPieces fo l r).2 p (by have := a.long; omega) (by have := b.long; omega)
  rcases show s-x = j ∨ s-x < j by omega with e|e
  · rw [e,a.high] at u
    omega
  have := a.pre (s-x) (by omega) e
  have := b.pre (s-x) (by omega) e
  omega
end Stream

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveHigher : BreakAt O (token w A C S r 1) j := by
  obtain ⟨u,br,c⟩ := h.pay_in d.gate mc.rise.pay
  have eq := h.suffix_unique c d.co
  have := h.fiveGap mc d
  have := d.read.len
  rw [show u = j by omega,show countOf w A C S z-1 = 4 by omega] at br
  unfold token
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 1+(countOf w A C S m-countOf w A C S r) = 4 by omega]
  exact br
lemma fiveTwin : Piece w e y S.span X ∧ Piece w e y (S.span+X.1) Y ∧
    Piece w e r S.span X ∧ Piece w e r (S.span+X.1) (token w A C S r 1) := by
  have four := (h.fiveCounts mc d).2.1
  have := d.read.len
  have := (h.fiveSizes mc).1
  have := h.fiveGap mc d
  have x := d.head (Or.inr four)
  have left := h.startSpot mc.exit.1
  have right := h.startSpot mc.present
  have g : token w A C S r 0 = X := by
    unfold token
    rw [self_shift (z:=countOf w A C S m) (by omega),
      show 0+(countOf w A C S m-countOf w A C S r) = 3 by omega]
    exact (h.fiveStart mc d).2.2.2
  exact ⟨h.spotPiece left (by omega) x,
    h.spotPiece (left.step (by omega) x) (by omega) (d.nextY four),
    h.spotPiece right (by omega) g,
    h.spotPiece (right.step (by omega) g) (by omega) rfl⟩
lemma fiveWindow : ∃ n s p u q l, F3Trace.Window w C e n s p s u B q l ∧
    weight e n = r ∧ weight e (n-q) = y ∧ S.span+X.1+j < s := by
  obtain ⟨n,_,_,_,_,_,_,_,_,tag,i,eq,fo⟩ := mc.clip
  obtain ⟨a,_,l⟩ := mc.present 0
  have ne : e (a+1)-e a ≠ e (n+1)-e n := by
    rw [←h.val,←h.val,tag,l]
    have := mc.lower
    have := mc.exit.2
    omega
  obtain ⟨x₁,x₂,y₁,y₂⟩ := h.fiveTwin mc d
  have br := h.fiveHigher mc d
  have main : ChoiceAt w C e z y _ := ⟨_,_,eq,tag,fo⟩
  obtain ⟨p,q,_⟩ := h.fivePieces mc d
  have off := h.atBreak main q x₂ (h.atSame main p x₁ (h.atStart main)) d.xy
  obtain ⟨s,_,left|right⟩ := h.layout.fork (h.step _) (h.step _) (h.late _) (h.late _) ne
  · have ab : ChoiceAt w C e y r s := ⟨_,_,tag,l,left⟩
    have gt := h.atBeyond ab x₂ y₂ (h.atSame ab x₁ y₁ (h.atStart ab)) d.hi br
    obtain ⟨n',p',u',q',r',win,h₁,h₂⟩ := h.middleWindow mc l tag eq fo left (by omega)
    exact ⟨n',_,_,_,_,_,win,h₁,h₂,gt⟩
  have ab : ChoiceAt w C e r y s := ⟨_,_,l,tag,right⟩
  have gt := h.atBeyond ab y₂ x₂ (h.atSame ab y₁ x₁ (h.atStart ab)) br d.hi
  exact (h.keyedAside mc (by rw [tag]; exact mc.exit.2) eq fo
    (right.common _ fo.nn (by omega)) right).elim
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveNoFull (u : SplitAt w C e y (weight e i) n t g s) (gt : S.span+X.1+j < s) : False := by
  obtain ⟨two,four,_⟩ := h.fiveCounts mc d
  have less : weight e i < y := by rw [←u.source,←u.base]; exact u.lt
  have bound := mc.minimum _ ⟨mc.rise.row.present i,less.trans mc.exit.2⟩
  have ll : countOf w A C S a ≤ countOf w A C S (weight e i) := by
    obtain ⟨l,_,la⟩ := mc.small.1 0
    rw [←la,h.count_le,la]
    exact bound
  have sm : countOf w A C S (weight e i) < countOf w A C S y := by
    rw [←u.base,h.count_lt,u.base]
    exact less
  have p := h.fullK d.gate u (mc.rise.row.present i)
  have first := d.head (Or.inr four)
  have one := (h.startSpot mc.exit.1).step (by omega) first
  have nn := d.hi.nn
  have gap := d.lo.short
  have size := (h.fiveImage mc d).2
  rcases show countOf w A C S (weight e i) = 3 ∨ countOf w A C S (weight e i) = 2 by omega with eq|eq
  · rw [incoming_eq sm,show countOf w A C S y-countOf w A C S (weight e i)-1 = 0 by omega,
      show selfList w A C (countOf w A C S y) 0 = X from first] at p
    have ck := h.suffix_unique p d.read.start.suffix
    change S.span+((y:ℤ)-s-weight e i) = X.1-j+0 at ck
    have := h.spotDiff one (mc.rise.row.present i) (by omega)
    omega
  rw [incoming_eq sm,show countOf w A C S y-countOf w A C S (weight e i)-1 = 1 by omega,
    show selfList w A C (countOf w A C S y) 1 = Y from d.nextY four] at p
  have ck := h.triangle d.read.start.suffix.symm d.read.tail.suffix.symm p
    (by change X.1-j+0 < X.1-k+X.1; omega)
  change S.span+((y:ℤ)-s-weight e i) = X.1-j+0 at ck
  have := h.spotDiff (one.step (by omega) (d.nextY four)) (mc.rise.row.present i) (by omega)
  omega
lemma fivePartial : RiseAt w A C S y r ∧ ∃ u, BreakAt O (token w A C S r 3) u := by
  obtain ⟨n,s,p,u,q,l,win,targ,cmp,gt⟩ := h.fiveWindow mc d
  have := win.small
  rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
  · exact (h.fiveNoFull mc d (h.completeSplit win cmp rfl) gt).elim
  have p := h.rise_partial win
  obtain ⟨t,hi,_⟩ := h.upper_split d.gate win
  rw [targ,cmp] at p hi
  rw [(h.fiveCounts mc d).2.1] at hi
  exact ⟨p,t,hi⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
lemma step_slide (l : countOf w A C S m = countOf w A C S r+3) :
    token w A C S m (i+3) = token w A C S r i := by
  unfold token
  rw [self_shift (z:=countOf w A C S m) (by omega : countOf w A C S r ≤ countOf w A C S m),
    show countOf w A C S m-countOf w A C S r = 3 by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveChain : token w A C S m 4 = Y ∧ token w A C S m 5 = X ∧
    ∃ u, BreakAt O (token w A C S m 6) u := by
  have gap := h.fiveGap mc d
  have four := (h.fiveCounts mc d).2.1
  obtain ⟨v,u,hi⟩ := h.fivePartial mc d
  have tag : token w A C S y 2 = X := by
    unfold token
    rw [d.lettersAt (by omega) (by omega),ite_eq_right (by omega)]
  rw [show 4 = (1:ℕ)+3 by decide,show 5 = (2:ℕ)+3 by decide,show 6 = (3:ℕ)+3 by decide,
    step_slide gap,step_slide gap,step_slide gap]
  exact ⟨(prefix_token v (by omega)).trans (d.nextY four),(prefix_token v (by omega)).trans tag,u,hi⟩
lemma fiveSeven (b₁ : letters w f (c+1) = X) (b₂ : letters w f (c+2) = X)
    (b₄ : letters w f (c+4) = X) (b₅ : letters w f (c+5) = Y) (b₆ : letters w f (c+6) = X)
    (hi : BreakAt O (letters w f (c+7)) u) (win : F3Trace.Window w A f (c+7) u p s x B q t)
    (fit : 3*q ≤ 7+t) : False := by
  have := win.small
  have := win.pos
  have bill := h.charge win
  rcases show (q = 1 ∧ t = 0) ∨ (q = 1 ∧ t = 1) ∨ (q = 2 ∧ t = 0) ∨ (q = 2 ∧ t = 1) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show c+7-1 = c+6 by omega,show viewed (c+7) 1 0 = c+6 by unfold viewed; omega,
        show c+7+0-3*1 = c+4 by omega,b₆,b₄] at bill
    exact bill.suffix.ne rfl
  · rw [show c+7-1 = c+6 by omega,show viewed (c+7) 1 1 = c+6 by unfold viewed; omega,
        show c+7+1-3*1 = c+5 by omega,b₆,b₅] at bill
    have br : BreakAt (letters w f (c+7-1)) (letters w f (c+7)) s := BreakAt.ofFork win.fork
    rw [show c+7-1 = c+6 by omega,b₆] at br
    have eq := h.offset_same bill d.read.tail
    obtain ⟨ne,z⟩ := d.lo.chain hi
    have := br.unique z
    have := win.pay.shift
    omega
  · rw [show c+7-2 = c+5 by omega,show viewed (c+7) 2 0 = c+5 by unfold viewed; omega,
        show c+7+0-3*2 = c+1 by omega,b₅,b₁] at bill
    have eq := h.suffix_unique bill.suffix d.read.tail.suffix.symm
    change Y.1-s+0 = X.1-k+X.1 at eq
    have := win.fork.nn
    have := d.lo.short
    have := (h.fiveImage mc d).2
    have := d.hi.nn
    omega
  rw [show c+7-2 = c+5 by omega,show viewed (c+7) 2 1 = c+6 by unfold viewed; omega,
      show c+7+1-3*2 = c+2 by omega,b₅,b₆,b₂] at bill
  exact bill.suffix.ne rfl
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma middleBlocked (mc : MiddleCase w C e B M z m r a b y) : False := by
  obtain ⟨O,X,Y,j,k,d⟩ := h.fiveSetup mc
  obtain ⟨n,c,tag,p,offer⟩ := h.latePass mc.rise.row.maximum
  obtain ⟨l₁,l₂,_,l₄⟩ := h.fiveStart mc d
  obtain ⟨l₅,l₆,u,hi⟩ := h.fiveChain mc d
  have := h.fiveGap mc d
  have := (h.fiveSizes mc).1
  have := d.read.len
  have letter (i : ℕ) (l : i < 7) : letters w f (c+(i+1)) = token w A C S m i := by
    rw [show c+(i+1) = c+1+i by omega]
    exact p.self _ (by omega)
  have br : BreakAt O (letters w f (c+7)) u := by rw [letter 6 (by decide)]; exact hi
  have base : letters w f c = O := h.gate_label d.gate p.start
  have fo : ForkAt w A (f (c+7)) (f (c+7+1)) (f c) (f (c+1)) u := by
    have cmp := br
    rw [←base] at cmp
    exact cmp.toFork (h.trace.step _) (h.trace.step _)
  obtain ⟨p',s,t,q,i,win⟩ := offer _ (by omega) c u fo
  obtain ⟨v,_,_,_,_,up,prev,targ,_⟩ := mc.rise.pay.pay
  have main := h.moveFork up.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [prev]; exact mc.rise.pick) main
    (by rw [prev]; omega : countOf w A C S (weight e (v-1)) < 7) (by omega)
  have fit := h.internal p (by omega : c < c+7) (by omega) least win
  exact h.fiveSeven mc d ((letter 0 (by decide)).trans l₁) ((letter 1 (by decide)).trans l₂)
    ((letter 3 (by decide)).trans l₄) ((letter 4 (by decide)).trans l₅)
    ((letter 5 (by decide)).trans l₆) br win (by omega)
end ATape

theorem Stream.noMiddleCase (h : Stream w A C R S B M L e)
    (d : MiddleCase w C e B M z m r a b y) : False := by
  obtain ⟨f,g⟩ := h.tape
  exact g.middleBlocked d
end Isolated

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m r a₀ b y₀ : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.MiddleCaseSpec w ⟨c,l⟩ e B M z m r a₀ b y₀ → False := by
  intro w B M a k c l x y u v L e z m r a₀ b y₀ path data_
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.MiddleCase.iff_spec w C e B M z m r a₀ b y₀).mpr data_
  exact h.noMiddleCase d

end OMA.CurlingR3H1R1H2R1H3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354278 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1.H3 := by
  exact OMA.CurlingR3H1R1H2R1H3.conclude
