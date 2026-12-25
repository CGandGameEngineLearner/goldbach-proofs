import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3542671
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354267, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H2R1H1
namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i j k m n z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstMax (v : Upper w C e B M z m N) :
    ∃ i, weight e i ≠ z ∧ weight e (i + 1) = m := by
  obtain ⟨t,eq⟩ := v.maxSeen
  obtain ⟨a,lo,hit⟩ := v.present t 6
  obtain ⟨i,rfl⟩ : ∃ i, a = i + 6 := ⟨a - 6,by omega⟩
  have six := hit.trans eq
  by_cases five : weight e (i + 5) = z
  · have four := h.beforeZM v (i := i + 4) five six
    by_cases three : weight e (i + 3) = z
    · have two := h.beforeZM v (i := i + 2) three four
      by_cases one : weight e (i + 1) = z
      · exfalso
        apply h.cube_free (i + 1) 2 (by decide)
        intro r hr
        rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl|rfl
        · exact one.trans three.symm
        · exact two.trans four.symm
        · exact three.trans five.symm
        exact four.trans six.symm
      exact ⟨i + 1,one,two⟩
    exact ⟨i + 3,three,four⟩
  exact ⟨i + 5,five,six⟩
lemma lowFollow (v : Upper w C e B M z m N)
    (ne : weight e i ≠ weight e (i + 1)) (lt : weight e (i + 1) < z) :
    ∃ j, weight e j = weight e i ∧ weight e (j + 1) = weight e (i + 1) ∧
      weight e (j + 2) = z := by
  obtain ⟨x,seen,old,cheap⟩ := Often.extend (v.smallSeen i (by decide : 2 ≤ 4))
    h.finite (price w C e B)
  have zero : x 0 = weight e i := old 0 (by decide)
  have one : x 1 = weight e (i + 1) := old 1 (by decide)
  obtain ⟨a,late,g⟩ := h.chooseWord seen cheap N
  have last : x 2 = z := by
    by_contra bad
    obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v.toLastRow.pref g bad
    have fit := g.fit _ _ _ _ _ _ d
    have := d.pos
    have := d.small
    have qp : q = 1 := by omega
    subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have eq : x 0 = x 1 := (h.localFull g d).2.1
      exact ne (zero.symm.trans (eq.trans one))
    have cmp := (v.part (by omega) d).2
    rw [show a + 2 - 1 = a + 1 by omega,g.text 1 (by decide),one] at cmp
    exact lt.ne cmp
  exact ⟨a,(g.text 0 (by decide)).trans zero,(g.text 1 (by decide)).trans one,
    (g.text 2 le_rfl).trans last⟩
lemma sameRight (v : Upper w C e B M z m N)
    (l : weight e i = m) (r : weight e j = m)
    (lt : weight e (i + 1) < z) (rt : weight e (j + 1) < z) :
    weight e (i + 1) = weight e (j + 1) := by
  have := v.high
  obtain ⟨u,um,ux,uz⟩ := h.lowFollow v (i := i) (by omega) lt
  obtain ⟨t,tm,tx,tz⟩ := h.lowFollow v (i := j) (by omega) rt
  have first := (h.riseUnique (i := u) (j := t) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (v.smallSeen _ (by decide)) (v.smallSeen _ (by decide))).1
  exact ux.symm.trans (first.trans tx)
lemma rightHead (v : Upper w C e B M z m N)
    (low : c < z) (pair : CurlingWords.Pair (weight e) m c) :
    Heads (weight e) c z m := by
  refine ⟨v.high,?_,fun _ => h.forcedM v⟩
  intro i hit
  rcases lt_trichotomy (weight e (i + 1)) z with lt|eq|gt
  · obtain ⟨j,_,mj,cj⟩ := pair 0
    exact Or.inl ((h.sameRight v hit mj lt (by omega)).trans cj)
  · exact Or.inr eq
  have := v.high
  have := (h.turnM v (i := i) (by omega) (v.above _ gt)).1
  omega
lemma leftHead (v : Upper w C e B M z m N)
    (g : Heads (weight e) c z m) (key : Key w C e B z k c)
    (low : weight e i < z) (mx : weight e (i + 1) = m) : weight e i = k := by
  obtain ⟨_,b,lt,seen,hb⟩ := h.turnM v low.ne mx
  obtain ⟨j,_,mj,bj⟩ := seen 0
  rcases g.heads j mj with eq|eq
  · rw [bj] at eq
    rw [eq] at hb
    exact h.keyLeft hb key
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i j k m n r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma notBelowC (v : Upper w C e B M z m N) (g : Heads (weight e) c z m)
    (low : c < z) (lt : weight e i < c) (hit : weight e (i + 1) = c) : False := by
  obtain ⟨u,um⟩ := v.maxSeen
  have high := v.high
  obtain ⟨j,first,mid,last⟩ := h.lowFollow v (i := i) (by omega) (by omega)
  have l (r : ℕ) (hr : r < 2) : weight e (j + r) < weight e (j + 2) := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · rw [Nat.add_zero]
      omega
    omega
  obtain ⟨a,above,text⟩ := h.afterLarge (v.smallSeen j (by decide : 3 ≤ 4)) l
    (Or.inr ⟨u,by omega⟩)
  have one : weight e (a + 1) = weight e i := (text 0 (by decide)).trans first
  have two : weight e (a + 2) = c := ((text 1 (by decide)).trans mid).trans hit
  have path : Ascent (weight e) a 1 := by
    refine ⟨by decide,?_,?_,v.smallSeen _ (by decide)⟩
    · change weight e (a + 2) < weight e a
      omega
    intro r hr
    rw [show r = 0 by omega]
    exact lt_of_eq_of_lt one (lt_of_lt_of_eq lt two.symm)
  have more : weight e (a + 1 + 1) < weight e u := by
    change weight e (a + 2) < weight e u
    omega
  obtain ⟨b,_,big,copy⟩ := h.raiseAscent path more 0
  have bm := le_antisymm (v.top b) (um.ge.trans big)
  have bi : weight e (b + 1) = weight e i := (copy 0 (by decide)).trans one
  have := g.heads b bm
  omega
lemma noDoubleC (v : Upper w C e B M z m N) (g : Heads (weight e) c z m)
    (low : c < z) (first : weight e i = c) (last : weight e (i + 1) = c) : False := by
  obtain ⟨a,l,ha,hb⟩ := v.pair i 1
  have eq := ha.trans first
  have rise := h.ordered (a - 1) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega,show a - 1 + 1 = a by omega]
    exact eq.trans (hb.trans last).symm)
  rw [show a - 1 + 1 = a by omega,eq] at rise
  exact h.notBelowC v g low rise (by rw [show a - 1 + 1 = a by omega,eq])
lemma suffixM (v : Upper w C e B M z m N) (g : Heads (weight e) c z m)
    (d : Missing (weight e) m i n) (s : Missing (weight e) m j k)
    (le : k ≤ n) (r : ℕ) (l : r ≤ k) :
    weight e (i + (n - k + r)) = weight e (j + r) := by
  obtain ⟨u,hit⟩ := v.maxSeen
  have left := skipped_of_missing v.top d
  have right := skipped_of_missing v.top s
  rw [← hit] at left right
  exact h.chain left right (h.missingSeen g v.top v.steady d)
    (h.missingSeen g v.top v.steady s) le r l

theorem patternOfUpper (v : Upper w C e B M z m N) :
    ∃ c k, Pattern (weight e) c k z m := by
  obtain ⟨a,ne,mx⟩ := h.firstMax v
  obtain ⟨low,c,small,pair,key⟩ := h.turnM v ne mx
  have g := h.rightHead v small pair
  have rules : General (weight e) c z m := by
    refine ⟨small,v.high,g.heads,g.forced,?_,fun _ => h.noDoubleC v g small,?_⟩
    · intro i j n d s
      have eq := h.suffixM v g d s (by omega) 0 (by omega)
      rwa [show n + 1 - n + 0 = 1 by omega,Nat.add_zero j] at eq
    intro i j n d s
    have eq := h.suffixM v g d s le_rfl 1 (by omega)
    rwa [show n + 1 - (n + 1) + 1 = 1 by omega] at eq
  refine ⟨c,weight e a,rules,low,v.above,fun _ => h.leftHead v g key,?_,
    fun _ => h.allRegular v,pair,fun i => v.smallSeen i le_rfl,?_⟩
  · intro i im
    by_cases eq : weight e (i + 1) = z
    · exact Or.inr ⟨h.beforeZM v eq im,eq⟩
    exact Or.inl (h.leftHead v g key (h.turnM v eq im).1 im)
  intro i j d s
  exact h.suffixM v g d s le_rfl 0 (by decide)

theorem noUpper (v : Upper w C e B M z m N) : False := by
  obtain ⟨_,_,p⟩ := h.patternOfUpper v
  exact h.noPure p v.toLastRow
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r K N m z : ℕ}

structure FinalPair (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends BaseRow w C e B M z m where
  above : ∀ i, z < weight e i → weight e i = m
  clip : ∀ a b j, ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j →
    weight e a = m → weight e b = z ∧ e (b + 1) < e b + j + C.len

def FinalPairSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (∀ i, z < weight e i → weight e i = m) ∧
  (∀ a b j, ForkAtSpec w C (e a) (e (a + 1)) (e b) (e (b + 1)) j →
    weight e a = m → weight e b = z ∧ e (b + 1) < e b + j + C.len)

lemma FinalPair.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    FinalPair w C e B M z m ↔ FinalPairSpec w C e B M z m := by
  unfold FinalPairSpec
  simp only [← BaseRow.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
omit h in
lemma lowChoice (v : LastRow w C e B z m N) (top : ∀ i, weight e i ≤ z)
    (off : Offers w C e B K) (late : N + K ≤ a)
    (fork : ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j) :
    Distinguish w C e B (fun i => weight e i < z) (LowEdge w C e B z) a b := by
  have low := lt_of_le_of_ne (top a) (v.cheaper a b j fork).1
  obtain ⟨p,s,f,q,r,d⟩ := off a (by omega) b j fork
  obtain ⟨rfl,le⟩ := v.low _ _ _ _ _ _ _ (by omega) low d
  have := d.fits
  exact ⟨low,a - 3 * q,⟨j,p,s,f,q,d,by omega,le⟩,j,p,s,f,q,0,d,by omega,fork⟩

theorem noFullTop (v : LastRow w C e B z m N) (top : ∀ i, weight e i ≤ z) : False := by
  obtain ⟨K,off⟩ := h.offers
  apply h.impossible (pay := fun i => weight e i < z) (link := LowEdge w C e B z)
    (N := N + K)
  refine ⟨?_,fun _ _ _ _ d => ⟨(h.lowSource d).1,(h.lowSource d).2.1⟩,
    fun _ _ _ _ _ _ _ x y => h.lowUnique x y,?_⟩
  · intro a late small
    obtain ⟨i,j,fork⟩ := h.fromLeast v small.ne
    obtain ⟨_,t,edge,_⟩ := lowChoice v top off late fork
    exact ⟨t,edge⟩
  intro a b la lb _ _ ne
  have diff : e (a + 1) - e a ≠ e (b + 1) - e b := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,fork⟩ := h.layout.fork (h.step a) (h.step b) (h.late _) (h.late _) diff
  rcases fork with left|right
  · exact Or.inl (lowChoice v top off (by omega) left)
  exact Or.inr (lowChoice v top off (by omega) right)

theorem need (v : FinalPair w C e B M z m) (N : ℕ) :
    ∃ n j p s f q r, N ≤ n ∧ weight e n < z ∧
      F3Trace.Window w C e n j p s f B q r ∧ (r = 1 ∨ z < weight e (n - q)) := by
  by_contra bad
  have row : LastRow w C e B z m N := by
    refine ⟨v.sample,fun a b j u => ⟨v.least _ _ _ u,v.clip a b j u⟩,?_⟩
    intro n j p s f q r l lt d
    have no : ¬ (r = 1 ∨ z < weight e (n - q)) :=
      fun y => bad ⟨n,j,p,s,f,q,r,l,lt,d,y⟩
    have := d.small
    omega
  rcases v.toBaseRow.le.eq_or_lt with eq|lt
  · exact h.noFullTop row (by rw [eq]; exact v.top)
  exact h.noUpper ⟨row,v.above,lt,v.maxSeen,v.steady⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n q t u y z : ℕ}

/- The alternative in which both markers can repeat -/

def Reg (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ CurlingWords.Pair D t z
def Irr (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ ¬ CurlingWords.Pair D t z
lemma actualSplit {j p s f : ℤ} {r : ℕ} (d : F3Trace.Window w C e n j p s f B q r) :
    F3Trace.Window w C e n s p s f B q r := by
  have := d.pay.shift
  have := d.pay.early
  exact ⟨d.trace,d.hard,⟨d.pay.target,d.pay.endpoint.least,d.pay.copied,d.pay.fork,
    d.pay.start,le_rfl,by omega,d.pay.inside,d.pay.gap.sub (by omega) le_rfl,d.pay.endpoint⟩,
    d.late,d.pos,d.le,d.back,d.next,d.clip⟩
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}

/- Excluding a preferred return of maximal length -/

def WithSecond (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z n i : ℕ) :=
  ∃ j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    n + 1 = i + 3 * q ∧ weight e (second n q) = z
def SameSecond (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) :=
  ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 1 →
    weight e n = m → weight e (second n q) = z

def SameSecondSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) : Prop :=
  ∀ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 1 →
    weight e n = m → weight e (second n q) = z

lemma SameSecond.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) :
    SameSecond w C e B z m ↔ SameSecondSpec w C e B z m := by
  unfold SameSecond SameSecondSpec
  simp only [← F3Trace.Window.iff_spec]

lemma FinalPair.tag (d : FinalPair w C e B M z m)
    (win : F3Trace.Window w C e n j p s f B q r) (top : weight e n = m) :
    r = 1 ∧ weight e (n - q) = z := by
  obtain ⟨cmp,late⟩ := d.clip _ _ _ win.fork top
  rw [win.back,← win.next] at late
  rcases win.clip with ⟨_,bad⟩|⟨yes,_⟩
  · omega
  exact ⟨yes,cmp⟩
lemma FinalPair.keyLow (d : FinalPair w C e B M z m) (k : Key w C e B z a b) :
    Low (weight e) z b := by
  obtain ⟨i,g,rfl⟩ := k
  refine ⟨d.toBaseRow.present i,?_⟩
  rcases lt_or_gt_of_ne g.high with lt|gt
  · exact lt
  obtain ⟨l,j,fork⟩ := g.existsFork
  obtain ⟨p,s,f,q,r,win⟩ := g.offer _ _ fork
  have := (d.tag win (d.above _ gt)).1
  have := (g.only _ _ _ _ _ _ win).1
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sourceMax (d : FinalPair w C e B M z m) (g : WithSecond w C e B z n i) :
    i ≤ n ∧ weight e i = m := by
  obtain ⟨_,_,_,_,_,win,rel,eq⟩ := g
  have := win.pos
  exact ⟨by omega,d.above _ (lt_of_eq_of_lt eq.symm (h.secondLt win rel))⟩

theorem exhaustSecond (d : FinalPair w C e B M z m) (lt : z < m)
    (same : SameSecond w C e B z m) :
    ∃ N, ∀ n i, N ≤ n → WithSecond w C e B z n i → weight e n = m := by
  obtain ⟨K,off⟩ := h.offers
  let pay (n : ℕ) := weight e n = m ∨ ∃ i, WithSecond w C e B z n i
  have need (n : ℕ) (late : K ≤ n) (paid : pay n) : ∃ i, WithSecond w C e B z n i := by
    rcases paid with top|edge
    · obtain ⟨i,j,_,fork⟩ := h.againstPreferred d.toBaseRow.toPreferred (n := n) (by omega)
      obtain ⟨p,s,f,q,r,win⟩ := off n late i j fork
      obtain ⟨rfl,_⟩ := d.tag win top
      have := win.fits
      exact ⟨n + 1 - 3 * q,j,p,s,f,q,win,by omega,same _ _ _ _ _ _ win top⟩
    exact edge
  have back (n i : ℕ) (_ : K ≤ n) (_ : pay n) (g : WithSecond w C e B z n i) :
      i ≤ n ∧ pay i :=
    ⟨(h.sourceMax d g).1,Or.inl (h.sourceMax d g).2⟩
  have unique (a b i : ℕ) (_ : K ≤ a) (_ : K ≤ b) (_ : pay a) (_ : pay b)
      (u : WithSecond w C e B z a i) (v : WithSecond w C e B z b i) : a = b := by
    obtain ⟨_,_,_,_,_,x,l,eq⟩ := u
    obtain ⟨_,_,_,_,_,y,r,hit⟩ := v
    exact h.partUnique x y l r (eq.trans hit.symm)
  obtain ⟨N,all⟩ := CurlingFlow.saturation pay (WithSecond w C e B z) need back unique
  refine ⟨N,?_⟩
  intro n i late edge
  obtain ⟨_,_,_,g⟩ := all n late (Or.inr ⟨i,edge⟩)
  exact (h.sourceMax d g).2
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}

structure LastPair (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FinalPair w C e B M z m where
  lt : z < m
  block : ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 0 →
    weight e (n - q) = m → False
  coupled : ∀ n j p s f q i b, F3Trace.Window w C e n j p s f B q 1 →
    weight e i = z → ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    Key w C e B z (weight e (n - q)) b → b < z → weight e n < z →
    weight e (second n q) = z ∧ SameSecond w C e B z m

def LastPairSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (FinalPairSpec w C e B M z m) ∧
  (z < m) ∧
  (∀ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 0 →
    weight e (n - q) = m → False) ∧
  (∀ n j p s f q i b, F3Trace.WindowSpec w C e n j p s f B q 1 →
    weight e i = z → ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    KeySpec w C e B z (weight e (n - q)) b → b < z → weight e n < z →
    weight e (second n q) = z ∧ SameSecondSpec w C e B z m)

lemma LastPair.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    LastPair w C e B M z m ↔ LastPairSpec w C e B M z m := by
  unfold LastPairSpec
  simp only [← FinalPair.iff_spec, ← F3Trace.Window.iff_spec, ← ForkAt.iff_spec, ← Key.iff_spec,
    ← SameSecond.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lastReg (d : FinalPair w C e B M z m) (r : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ CurlingWords.Pair (weight e) z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular d.toBaseRow.toPreferred r.1.2 r.2
  refine ⟨b,d.keyLow key,?_,key⟩
  intro T
  obtain ⟨i,l,_,_,first,last⟩ := word T
  exact ⟨i + 2,by omega,first,last⟩
lemma lastKeys (d : FinalPair w C e B M z m)
    (all : ∀ a, Low (weight e) z a → Reg (weight e) z a) (l : Low (weight e) z b) :
    ∃ a, Key w C e B z a b := by
  classical
  have next (i : ℕ) (ok : Low (weight e) z i) :
      ∃ j, Low (weight e) z j ∧ Key w C e B z i j := by
    obtain ⟨j,lo,_,key⟩ := h.lastReg d (all i ok)
    exact ⟨j,⟨lo,key⟩⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u v eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j v).2
  obtain ⟨k,o,gap⟩ := perm.lap l
  have key := (hg _ (gap.stays (k - 1))).2
  rw [gap.prev] at key
  exact ⟨_,key⟩

theorem lastIrr (d : LastPair w C e B M z m) : ∃ t, Irr (weight e) z t := by
  by_contra bad
  have all (a : ℕ) (l : Low (weight e) z a) : Reg (weight e) z a :=
    ⟨l,Classical.byContradiction fun no => bad ⟨a,l,no⟩⟩
  have extra (N : ℕ) : SameSecond w C e B z m ∧
      ∃ n i, N ≤ n ∧ weight e n < z ∧ WithSecond w C e B z n i := by
    obtain ⟨n,j,p,s,f,q,r,late,lt,win,test⟩ := h.need d.toFinalPair N
    have one : r = 1 := by
      by_contra no
      have := win.small
      have top := d.above _ (test.resolve_left no)
      obtain rfl : r = 0 := by omega
      exact d.block _ _ _ _ _ _ win top
    subst r
    obtain ⟨_,key⟩ := h.lastKeys d.toFinalPair all ⟨d.toBaseRow.present n,lt⟩
    obtain ⟨i,tag,fo⟩ := h.keyedSplit key d.toBaseRow.toPreferred win.fork
    obtain ⟨b,lo,_,k⟩ := h.lastReg d.toFinalPair
      (all _ ⟨d.toBaseRow.present _,(h.higher win).trans lt⟩)
    obtain ⟨sec,same⟩ := d.coupled _ _ _ _ _ _ _ _ (actualSplit win) tag fo k lo.2 lt
    have := win.fits
    exact ⟨same,n,n + 1 - 3 * q,late,lt,j,p,s,f,q,win,by omega,sec⟩
  obtain ⟨N,covers⟩ := h.exhaustSecond d.toFinalPair d.lt (extra 0).1
  obtain ⟨n,i,late,lt,edge⟩ := (extra N).2
  exact (lt.trans d.lt).ne (covers n i late edge)
end Stream
end Isolated

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.LastPairSpec w ⟨c,l⟩ e B M z m → ∃ t, Isolated.Irr (Isolated.weight e) z t := by
  intro w B M a k c l x y u v L e z m path data_
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.LastPair.iff_spec w C e B M z m).mpr data_
  exact h.lastIrr d

end OMA.CurlingR3H1R1H2R1H1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354267 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1.H1 := by
  exact OMA.CurlingR3H1R1H2R1H1.conclude
