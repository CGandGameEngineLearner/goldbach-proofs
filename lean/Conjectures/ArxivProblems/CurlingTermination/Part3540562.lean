import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540561
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354056, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H1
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
lemma BaseRow.atTop (v : BaseRow w C e B M z z) : FinalPair w C e B M z z :=
  ⟨v,fun i gt => (gt.not_ge (v.top i)).elim,fun _ _ _ f eq => (v.least _ _ _ f eq).elim⟩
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

theorem topClipped (v : BaseRow w C e B M z z) (N : ℕ) :
    ∃ n j p s f q, N ≤ n ∧ weight e n < z ∧ F3Trace.Window w C e n j p s f B q 1 := by
  obtain ⟨n,j,p,s,f,q,r,l,lt,d,test⟩ := h.need v.atTop N
  have eq := test.resolve_right (not_lt.mpr (v.top _))
  subst r
  exact ⟨n,j,p,s,f,q,l,lt,d⟩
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
lemma Direct.shortest (f : Direct w A C a c) (g : BestPair w A C)
    (r : LiveSpan w A C b d) : c-a ≤ d-b := by
  by_contra! bad
  have copy := r.1.transfer g.toEndPair (g.chain r f.span bad.le)
  have := r.1.later
  exact f.empty _ (by omega) (by omega) copy.fromA
lemma Direct.unique (f : Direct w A C a c) (g : BestPair w A C)
    (r : Direct w A C b d) : c-a = d-b :=
  le_antisymm (f.shortest g r.span) (r.shortest g f.span)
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
def FullStep {α : Type*} (f : ℕ → α) (z u : ℕ) : Prop :=
  ∃ p, 0 < p ∧ p ≤ u+1 ∧ Agree f p (z-u-2)
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}

theorem ForkList.short (r : ForkList f z t w) : 2*t < z := by
  have := r.pos
  have := r.middle
  have := r.bigger
  have := early r.outer (by omega) r.same (by omega) r.diff
  omega
lemma ForkList.unique (r : ForkList f z t w) (h : ForkList f z u w) : t = u := by
  have := r.pos
  have := h.pos
  rcases lt_trichotomy t u with l|e|l
  · exact (r.diff (h.same _ (by omega))).elim
  · exact e
  exact (h.diff (r.same _ (by omega))).elim

theorem ForkList.regular_follower (r : ForkList f z t w) (h : ForkList f z w j) : False :=
  r.diff (h.outer _ (by have := r.pos; have := r.middle; have := r.bigger; omega))

theorem ForkList.no_smaller (r : ForkList f z t w) (s : FullStep f z u) : t ≤ u := by
  by_contra! small
  obtain ⟨p,pos,le,ag⟩ := s
  have := r.short
  have := r.middle
  have := r.bigger
  have sub : Agree (wrap f (z-t)) p (z-t-1) :=
    wrap_agree r.outer (by omega) (fun i hi => ag i (by omega)) (by omega)
  have loop : Loop (wrap f (z-t)) (z-t-1+1) := by
    rw [show z-t-1+1 = z-t by omega]
    exact wrap_loop _ _
  have per := (aligned r.outer (by omega) (by omega) pos (by omega) (loop.one_left sub)).1
  have := early per pos r.same (by omega) r.diff
  omega

theorem ForkList.two (r : ForkList f z t w) (s : FullStep f z t) :
    ∀ i, i < z-1 → f i = f (t-1) ∨ f i = f (t-1+(z-w)) := by
  have := r.pos
  have := r.short
  have := r.middle
  have := r.bigger
  have usePeriod (p : ℕ) (pos : 0 < p) (per : HasStep f (z-1) p) (le : p ≤ t+1) :
      ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near per pos r.same (by omega) (by omega) with all|done
    · have bad := all (t-1)
      rw [wrap_eq per pos _ (by omega),wrap_eq per pos _ (by omega)] at bad
      exact (r.diff bad).elim
    exact done
  obtain ⟨p,pos,le,ag⟩ := s
  obtain ⟨a,b,pair⟩ : ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near r.outer (by omega) ag (by omega) (by omega) with all|done
    · exact usePeriod p pos
        (aligned r.outer (by omega) (by omega) pos (by omega) all).1 le
    exact done
  intro i l
  have ne := r.diff
  rcases pair (t-1) (by omega) with e|e <;>
    rcases pair (t-1+(z-w)) (by omega) with g|g <;>
    rcases pair i l with k|k <;> grind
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
lemma past_source (d : SplitAt w C e z a n u v j) (hit : A.ends w x)
    (hi : x < e (v+1)) (span : LiveSpan w A C x (e (v+1)))
    (lt : countOf w A C S (weight e u) < depth w A x (e (v+1))) :
    x-A.len < e v+j := by
  by_contra! bad
  have g := h.layout.best.toBestPair
  rw [h.count_val] at lt
  have more := mt (depth_le g.flip span (h.visit u)).mpr (not_le.mpr lt)
  have back := hit.copy d.offset.copy.flip (by omega) hi.le
  have lim := h.layout.limited (h.step u) (h.step v) (h.less d.lt) d.offset
  have side := g.apart _ _ back (h.step u).start
  have := g.left.pos
  have := (h.layout.firstA (h.step u).start (h.late u)).first _ (by omega) back
  omega
lemma key_agree (d : SplitAt w C e z a n u v j) :
    countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
        selfList w A C (countOf w A C S z) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [← d.source,← d.base]
  have pos := h.count_pos n
  by_cases large : countOf w A C S (weight e u) + 2 < countOf w A C S (weight e v)
  · obtain ⟨r,t,base,s,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit v)
      (n:=countOf w A C S (weight e u)+1) (by omega) (by rw [← h.count_val]; omega)
    have late := h.past_source d s.next.hit s.piece.1.later s.piece (by omega)
    have := h.layout.best.left.distance s.span.1.fromA s.next.hit s.next.later
    have rcopy := h.read_return d.fork.common.flip d.fork.bound base
      s.span.1.later (by omega) s.span.1.fromA
    have rcopy := rcopy.2
    rw [depth_step s,eq] at rcopy
    rwa [show countOf w A C S (weight e v) - countOf w A C S (weight e u) - 2 =
      countOf w A C S (weight e v) - (countOf w A C S (weight e u)+1+1) by omega]
  exact ⟨by omega,fun i l => by omega⟩

theorem full_step (d : SplitAt w C e z a n u v j) (lt : weight e n < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨short,same⟩ := h.key_agree d
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [← d.base,h.count_lt,d.base]
    exact lt
  refine ⟨countOf w A C S z-countOf w A C S (weight e n),by omega,by omega,?_⟩
  intro i l
  exact (same i l).trans (self_shift less.le i)

theorem key_step (d : Key w C e B z a b) (lt : b < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨n,g,rfl⟩ := d
  obtain ⟨u,v,j,r⟩ := h.keyHit g
  exact h.full_step r lt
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

theorem clipped_fork (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (lt : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e (n-q)) (weight e n) :=
  h.share_fork (h.clipped u r) (h.higher u) lt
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
lemma clip_fork (p : ClipPay w C e B q z t y) (lt : y < z) :
    TripFork w A C S z t y := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_fork d r lt

theorem first_le (p : FirstPay w C e B z t y) : t ≤ z ∧ t < y ∧ y ≠ z :=
  h.clip_le p.clip

theorem first_fork (p : FirstPay w C e B z t y) (lt : y < z) :
    TripFork w A C S z t y :=
  h.clip_fork p.clip lt

theorem first_unique (p : FirstPay w C e B z t y) (r : FirstPay w C e B z u y)
    (lt : y < z) : t = u := by
  have eq := ForkList.unique (h.first_fork p lt) (h.first_fork r lt)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨i,_,_,_,_,_,rfl,_⟩ := r.pay
  exact (h.count_eq _ _).mp eq

theorem first_next (p : FirstPay w C e B z t y) (r : FirstPay w C e B z y v)
    (lt : v < z) : False :=
  ForkList.regular_follower (h.first_fork p ((h.first_le r).2.1.trans lt)) (h.first_fork r lt)

theorem clip_key (p : ClipPay w C e B q z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u := by
  have le := ForkList.no_smaller (h.clip_fork p lt) (h.key_step k lo)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p
  obtain ⟨m,g,_⟩ := k
  obtain ⟨i,j,s,d⟩ := h.keyHit g
  rw [← d.source] at le ⊢
  exact (h.count_le _ _).mp le

theorem first_key (p : FirstPay w C e B z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u :=
  h.clip_key p.clip lt k lo
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingRotation
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n q t u y z : ℕ}
def Reg (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ CurlingWords.Pair D t z
def Irr (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ ¬ CurlingWords.Pair D t z
def Joint (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ) :=
  ∃ t y b q, ClipPay w C e B q z t y ∧ Key w C e B z t b

structure TopCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z : ℕ) : Prop
    extends BaseRow w C e B M z z where
  deny : ¬ Joint w C e B z
lemma BaseRow.keyLow (v : BaseRow w C e B M z z) (d : Key w C e B z t b) :
    Low (weight e) z b := by
  obtain ⟨i,g,rfl⟩ := d
  exact ⟨v.present i,lt_of_le_of_ne (v.top i) g.high⟩
lemma BaseRow.clipLow (v : BaseRow w C e B M z z) (d : ClipPay w C e B q z t y) :
    Low (weight e) z y := by
  obtain ⟨i,_,_,_,_,g,_,rfl,_⟩ := d
  exact ⟨v.present i,lt_of_le_of_ne (v.top i) (v.least _ _ _ g.fork)⟩
lemma actualSplit {j p s f : ℤ} {r : ℕ} (d : F3Trace.Window w C e n j p s f B q r) :
    F3Trace.Window w C e n s p s f B q r := by
  have := d.pay.shift
  have := d.pay.early
  exact ⟨d.trace,d.hard,⟨d.pay.target,d.pay.endpoint.least,d.pay.copied,d.pay.fork,
    d.pay.start,le_rfl,by omega,d.pay.inside,d.pay.gap.sub (by omega) le_rfl,d.pay.endpoint⟩,
    d.late,d.pos,d.le,d.back,d.next,d.clip⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma regKey (v : BaseRow w C e B M z z) (r : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ CurlingWords.Pair (weight e) z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular v.toPreferred r.1.2 r.2
  refine ⟨b,v.keyLow key,?_,key⟩
  intro T
  obtain ⟨i,l,_,_,first,last⟩ := word T
  exact ⟨i + 2,by omega,first,last⟩

theorem allKey (v : BaseRow w C e B M z z)
    (all : ∀ a, Low (weight e) z a → Reg (weight e) z a) (l : Low (weight e) z b) :
    ∃ a, Key w C e B z a b := by
  classical
  have next (i : ℕ) (ok : Low (weight e) z i) :
      ∃ j, Low (weight e) z j ∧ Key w C e B z i j := by
    obtain ⟨j,lo,_,key⟩ := h.regKey v (all i ok)
    exact ⟨j,⟨lo,key⟩⟩
  choose! g hg using next
  have p : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u s eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j s).2
  obtain ⟨k,o,d⟩ := p.lap l
  have key := (hg _ (d.stays (k - 1))).2
  rw [d.prev] at key
  exact ⟨_,key⟩

theorem someIrr (v : TopCase w C e B M z) : ∃ t, Irr (weight e) z t := by
  by_contra bad
  have all (a : ℕ) (l : Low (weight e) z a) : Reg (weight e) z a :=
    ⟨l,Classical.byContradiction fun no => bad ⟨a,l,no⟩⟩
  obtain ⟨n,j,p,s,f,q,_,lt,d⟩ := h.topClipped v.toBaseRow 0
  obtain ⟨a,key⟩ := h.allKey v.toBaseRow all ⟨v.toBaseRow.present n,lt⟩
  obtain ⟨b,eq,fork⟩ := h.keyedSplit key v.toBaseRow.toPreferred d.fork
  obtain ⟨_,_,_,match_⟩ := h.regKey v.toBaseRow
    (all _ ⟨v.toBaseRow.present _,(h.higher d).trans lt⟩)
  exact v.deny ⟨_,_,_,q,⟨n,s,p,s,f,actualSplit d,rfl,rfl,b,eq,fork⟩,match_⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u y z : ℕ}
def LocalOnly (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (n : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r → q = 1

structure JumpTo (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  lt : t < y
  target : Reg (weight e) z y
lemma Chosen.twoLocal (g : Chosen w C e B x a 2) : LocalOnly w C e B (a + 2) := by
  intro _ _ _ _ _ _ d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma jumpTo (v : BaseRow w C e B M z z) (l : Irr (weight e) z t) :
    ∃ y, JumpTo w C e B z t y := by
  obtain ⟨y,g,start⟩ := h.firstFollower v.toPreferred l.1.1
  rcases start with rfl|pay
  · exact False.elim (l.2 g.seen)
  have low := v.clipLow pay.clip
  refine ⟨y,l,g,pay,(h.first_le pay).2.1,low,?_⟩
  obtain ⟨b,f,rfl|other⟩ := h.firstFollower v.toPreferred low.1
  · exact f.seen
  exact False.elim (h.first_next pay other (v.clipLow other.clip).2)
lemma regNoClip (v : TopCase w C e B M z) (l : Reg (weight e) z t)
    (pay : FirstPay w C e B z t y) : False := by
  obtain ⟨b,_,_,d⟩ := h.regKey v.toBaseRow l
  exact v.deny ⟨t,y,b,1,pay.clip,d⟩
lemma onlyClip (g : Chosen w C e B x a n) (loc : LocalOnly w C e B (a + n))
    (diff : x (n - 2) ≠ x (n - 1))
    (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 ∧ r = 1 := by
  have one := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (diff (h.localFull g d).2.1)
  exact ⟨rfl,rfl⟩
lemma localReg (v : TopCase w C e B M z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (diff : x (n - 2) ≠ x (n - 1))
    (l : Reg (weight e) z (x (n - 1)) ∨ x (n - 1) = z) : x n = z := by
  by_contra bad
  have pay := h.fromOne v.toBaseRow.toPreferred g bad
    (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  rcases l with reg|last
  · exact h.regNoClip v reg pay
  have := (h.payRise pay).1
  have := (v.toBaseRow.clipLow pay.clip).2
  omega
lemma localJump (tgt : JumpTo w C e B z t y) (g : Chosen w C e B x a n)
    (word : Often (weight e) x (n + 1)) (pos : 0 < n)
    (loc : LocalOnly w C e B (a + n)) (diff : x (n - 2) ≠ x (n - 1))
    (last : x (n - 1) = t) : x n = y :=
  h.repeatFollower tgt.choice tgt.pay g word pos last
    (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
lemma localDouble (v : BaseRow w C e B M z z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (fit : 3 ≤ n)
    (one : x (n - 2) = z) (two : x (n - 1) = z) :
    Key w C e B z (x (n - 3)) (x n) := by
  have high : weight e (a + n) ≠ z := by
    intro bad
    have ban := h.noThree (z := z) (a + (n - 2)) ((g.text _ (by omega)).trans one)
      (by rw [show a + (n - 2) + 1 = a + (n - 1) by omega,g.text _ (by omega),two])
    exact ban (by rw [show a + (n - 2) + 2 = a + n by omega,bad])
  refine ⟨a + n,⟨high,v.sample,g.offers,?_,h.preferredFork v.toPreferred high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  have eq := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show a + n - 1 = a + (n - 1) by omega,show a + n - 3 * 1 = a + (n - 3) by omega]
    exact ⟨rfl,(g.text _ (by omega)).trans two,g.text _ (by omega)⟩
  have := (h.localPart g d).2.2 (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c d i t u y z : ℕ}

structure Special (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z t y : ℕ) : Prop where
  base : TopCase w C e B M z
  jump : JumpTo w C e B z t y
  only : ∀ b, Low (weight e) z b → CurlingWords.Pair (weight e) z b →
    Reg (weight e) z b ∨ b = t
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
lemma jumpPair (v : BaseRow w C e B M z z) (j : JumpTo w C e B z t y)
    (p : CurlingWords.Pair (weight e) a t) (diff : a ≠ t) :
    Triple (weight e) a t y ∧ t < a := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have ne : x 0 ≠ x 1 := by omega
  have end_ : x 2 = y := h.localJump j g o (by decide) g.twoLocal ne r
  have low := j.target.1.2
  have lt := (h.afterPair v.toPreferred g ne (by omega)).2
  refine ⟨?_,by omega⟩
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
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
lemma riseEqual (v : BaseRow w C e B M z z)
    (p : Triple (weight e) z a b) (q : Triple (weight e) z c d)
    (l : a < b) (r : c < d) (lo : b < z) (hi : d < z) : a = c ∧ b = d := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  obtain ⟨j,_,j0,j1,j2⟩ := q 0
  have same := h.riseUnique (i := i) (j := j) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (v.short _ (by decide)) (v.short _ (by decide))
  rwa [i1,i2,j1,j2] at same

theorem special (v : TopCase w C e B M z) : ∃ t y, Special w C e B M z t y := by
  by_cases first : ∃ b, Irr (weight e) z b ∧ CurlingWords.Pair (weight e) z b
  · obtain ⟨t,l,p⟩ := first
    obtain ⟨y,j⟩ := h.jumpTo v.toBaseRow l
    have w1 := (h.jumpPair v.toBaseRow j p (ne_of_gt l.1.2)).1
    refine ⟨t,y,v,j,?_⟩
    intro a lo q
    by_cases reg : CurlingWords.Pair (weight e) a z
    · exact Or.inl ⟨lo,reg⟩
    obtain ⟨b,k⟩ := h.jumpTo v.toBaseRow (t := a) ⟨lo,reg⟩
    have w2 := (h.jumpPair v.toBaseRow k q (ne_of_gt lo.2)).1
    exact Or.inr (h.riseEqual v.toBaseRow w2 w1 k.lt j.lt k.target.1.2 j.target.1.2).1
  obtain ⟨t,l⟩ := h.someIrr v
  obtain ⟨y,j⟩ := h.jumpTo v.toBaseRow l
  exact ⟨t,y,v,j,fun a lo p => Or.inl ⟨lo,Classical.byContradiction
    (fun no => first ⟨a,⟨lo,no⟩,p⟩)⟩⟩
end Stream
end Isolated

namespace CurlingLaps
variable {α : Type} {ok : α → Prop} {g : α → α} {a : α}

structure Walk (ok : α → Prop) (g : α → α) (a : α) (k : ℕ) (s : ℕ → α) : Prop where
  pos : 0 < k
  start : s 0 = a
  stays : ∀ i, ok (s i)
  step : ∀ i, s (i + 1) = g (s i)
  turn : ∀ i, 0 < i → s (i + k) = s i
  unique : ∀ i p, 0 < i → s i = s (i + p) → k ∣ p

theorem oneTrail (ha : ok a) (next : ∀ u, ok u → ok (g u))
    (inj : ∀ u v, ok u → ok v → u ≠ a → v ≠ a → g u = g v → u = v)
    (rank : α → ℕ) (b : ℕ) (bound : ∀ u, ok u → rank u < b)
    (one : ∀ u v, ok u → ok v → rank u = rank v → u = v) :
    ∃ k s, Walk ok g a k s := by
  classical
  let f : ℕ → α := Nat.rec a (fun _ x => g x)
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have stays (i : ℕ) : ok (f i) := by
    induction i with
    | zero => exact ha
    | succ i ih => exact next _ ih
  have back (i p : ℕ) (pos : 0 < p) (eq : f i = f (i + p)) :
      ∃ j, 0 < j ∧ f (1 + j) = f 1 := by
    induction i with
    | zero =>
      rw [Nat.zero_add p] at eq
      exact ⟨p,pos,by rw [Nat.add_comm]; exact congrArg g eq.symm⟩
    | succ i ih =>
      rw [Nat.succ_add] at eq
      by_cases u : i = 0
      · subst i
        rw [Nat.zero_add p] at eq
        exact ⟨p,pos,by rw [Nat.add_comm]; exact eq.symm⟩
      rcases Classical.em (f i = a) with x|x
      · exact ⟨i,by omega,by rw [Nat.add_comm]; exact congrArg g x⟩
      rcases Classical.em (f (i + p) = a) with y|y
      · exact ⟨i + p,by omega,by rw [Nat.add_comm]; exact congrArg g y⟩
      exact ih (inj _ _ (stays i) (stays (i + p)) x y eq)
  have rep : ∃ j, 0 < j ∧ f (1 + j) = f 1 := by
    let F (i : Fin (b + 1)) : Fin b := ⟨rank (f i.val),bound _ (stays _)⟩
    have bad : ¬ Function.Injective F := by
      intro mono
      have := Fintype.card_le_of_injective F mono
      simp at this
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    have same := one _ _ (stays i.val) (stays j.val) (congrArg Fin.val eq)
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine back i.val (j.val - i.val) (by omega) ?_
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    refine back j.val (i.val - j.val) (by omega) ?_
    rw [show j.val + (i.val - j.val) = i.val by omega]
    exact same.symm
  have minP (P : ℕ → Prop) (s : ∃ n, P n) : ∃ n, P n ∧ ∀ i, P i → n ≤ i :=
    ⟨Nat.find s,Nat.find_spec s,fun i hi => Nat.find_min' s hi⟩
  obtain ⟨h,⟨pos,root⟩,mn⟩ := minP _ rep
  have advance (i j n : ℕ) (eq : f i = f j) : f (i + n) = f (j + n) := by
    induction n with
    | zero => exact eq
    | succ n ih => exact congrArg g ih
  have turn (i : ℕ) (l : 0 < i) : f (i + h) = f i := by
    have u := advance (1+h) 1 (i - 1) root
    rwa [show 1 + h + (i - 1) = i + h by omega,show 1 + (i - 1) = i by omega] at u
  have divides (p : ℕ) (hit : f (1 + p) = f 1) : h ∣ p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases zero : p = 0
      · rw [zero]
        exact dvd_zero _
      have le : h ≤ p := mn p ⟨by omega,hit⟩
      have earlier := turn (1 + (p - h)) (by omega)
      rw [show 1 + (p - h) + h = 1 + p by omega,hit] at earlier
      have div := ih (p - h) (by omega) earlier.symm
      have add : h ∣ p - h + h := dvd_add div (dvd_refl h)
      rwa [Nat.sub_add_cancel le] at add
  refine ⟨h,f,pos,rfl,stays,step,turn,?_⟩
  intro i p lo eq
  apply divides
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases u : i = 0
    · subst i
      exact eq.symm
    apply ih (by omega)
    have nxt := advance (i+1) (i+1+p) (h - 1) eq
    rw [show i + 1 + (h - 1) = i + h by omega,
      show i + 1 + p + (h - 1) = i + p + h by omega,turn i (by omega),
      turn (i + p) (by omega)] at nxt
    exact nxt
end CurlingLaps

namespace CurlingLaps
abbrev Place := ℕ × ℕ
def Active (r : ℕ → Prop) (t : ℕ) (u : Place) : Prop :=
  u = (t,0) ∨ (r u.1 ∧ u.2 ≤ 2)
def move (g : ℕ → ℕ) (t y : ℕ) (u : Place) : Place :=
  if u.1 = t then (y,0) else if u.2 = 2 then (g u.1,0) else (u.1,u.2 + 1)
def label (z : ℕ) (u : Place) := if u.2 = 0 then u.1 else z

structure Route (r : ℕ → Prop) (g : ℕ → ℕ) (t y z : ℕ) : Prop where
  lt : t < y
  target : r y
  skip : ¬ r t
  bound : ∀ a, r a → a < z
  out : ∀ a, r a → r (g a) ∨ g a = t
  inj : ∀ a b, r a → r b → g a = g b → a = b

structure Track (r : ℕ → Prop) (g : ℕ → ℕ) (t y z k : ℕ) (s : ℕ → Place) : Prop
    extends Route r g t y z where
  path : Walk (Active r t) (move g t y) (t,0) k s
variable {r : ℕ → Prop} {g : ℕ → ℕ} {t y z k a b i j : ℕ} {s : ℕ → Place}
lemma Route.diff (v : Route r g t y z) (h : r a) : a ≠ t := by
  intro eq
  exact v.skip (eq ▸ h)
lemma Route.next (v : Route r g t y z) (u : Place) (p : Active r t u) :
    Active r t (move g t y u) := by
  rcases p with rfl|⟨h,l⟩
  · rw [show move g t y (t,0) = (y,0) by simp [move]]
    exact Or.inr ⟨v.target,by simp⟩
  rw [move,ite_eq_right (v.diff h)]
  split
  · rcases v.out u.1 h with yes|no
    · exact Or.inr ⟨yes,by simp⟩
    exact Or.inl (by rw [no])
  exact Or.inr ⟨h,show u.2 + 1 ≤ 2 by omega⟩
lemma Route.cancel (v : Route r g t y z) (u w : Place)
    (p : Active r t u) (q : Active r t w) (hu : u ≠ (t,0)) (hw : w ≠ (t,0))
    (eq : move g t y u = move g t y w) : u = w := by
  obtain ⟨a,_⟩ := Or.resolve_left p hu
  obtain ⟨b,_⟩ := Or.resolve_left q hw
  rw [move,ite_eq_right (v.diff a),move,ite_eq_right (v.diff b)] at eq
  split at eq
  · split at eq
    · exact Prod.ext (v.inj _ _ a b (congrArg Prod.fst eq)) (by omega)
    simp at eq
  split at eq
  · simp at eq
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext eq.1 (Nat.add_right_cancel eq.2)

theorem Route.track (v : Route r g t y z) : ∃ k s, Track r g t y z k s := by
  have small (u : Place) (ok : Active r t u) : u.1 < z ∧ u.2 ≤ 2 := by
    rcases ok with rfl|⟨h,l⟩
    · exact ⟨v.lt.trans (v.bound _ v.target),by simp⟩
    exact ⟨v.bound _ h,l⟩
  have bound (u : Place) (ok : Active r t u) : 3 * u.1 + u.2 < 3 * z := by
    have := small u ok
    omega
  have one (u w : Place) (p : Active r t u) (q : Active r t w)
      (eq : 3 * u.1 + u.2 = 3 * w.1 + w.2) : u = w := by
    have := small u p
    have := small w q
    exact Prod.ext (by omega) (by omega)
  obtain ⟨k,s,path⟩ := oneTrail (ok:=Active r t) (g:=move g t y) (a:=(t,0)) (Or.inl rfl : Active r t (t,0)) v.next v.cancel
    (fun u => 3 * u.1 + u.2) (3 * z) bound one
  exact ⟨k,s,v,path⟩
namespace Track
variable (v : Track r g t y z k s)
include v
lemma first : s 1 = (y,0) := by
  rw [v.path.step 0,v.path.start]
  simp [move]
lemma second : s 2 = (y,1) := by
  rw [v.path.step 1,v.first]
  simp [move,v.toRoute.diff v.target]
lemma third : s 3 = (y,2) := by
  rw [v.path.step 2,v.second]
  simp [move,v.toRoute.diff v.target]
lemma size : 3 ≤ k := by
  have pos := v.path.pos
  have eq := v.path.turn 1 (by decide)
  rw [v.first] at eq
  by_contra! tiny
  rcases show k = 1 ∨ k = 2 by omega with rfl|rfl
  · have same := v.second.symm.trans eq
    simp at same
  have same := v.third.symm.trans eq
  simp at same
lemma status (i : ℕ) : s i = (t,0) ∨ ∃ a, r a ∧
    (s i = (a,0) ∨ s i = (a,1) ∨ s i = (a,2)) := by
  rcases v.path.stays i with yes|⟨h,l⟩
  · exact Or.inl yes
  refine Or.inr ⟨(s i).1,h,?_⟩
  rcases show (s i).2 = 0 ∨ (s i).2 = 1 ∨ (s i).2 = 2 by omega with e|e|e
  · exact Or.inl (Prod.ext rfl e)
  · exact Or.inr (Or.inl (Prod.ext rfl e))
  exact Or.inr (Or.inr (Prod.ext rfl e))
end Track
end CurlingLaps

namespace CurlingLaps
open CurlingCycle
variable {r : ℕ → Prop} {g : ℕ → ℕ} {t y z k a b i n : ℕ} {s : ℕ → Place}
def roll (z : ℕ) (s : ℕ → Place) (a i : ℕ) :=
  if i = 0 then a else label z (s i)
lemma roll_eq (pos : 0 < i) : roll z s a i = label z (s i) :=
  ite_eq_right pos.ne'
namespace Track
variable (v : Track r g t y z k s)
include v
lemma low : y < z := v.toRoute.bound _ v.target
lemma introWord (a : ℕ) : roll z s a 1 = y ∧ roll z s a 2 = z := by
  rw [roll_eq (i := 1) (by decide),roll_eq (i := 2) (by decide),v.first,v.second]
  exact ⟨rfl,rfl⟩
lemma repeats (a i : ℕ) (pos : 0 < i) : roll z s a (i + k) = roll z s a i := by
  rw [roll_eq (i := i + k) (by omega),roll_eq pos,v.path.turn i pos]
omit v in
lemma letter (i : ℕ) (pos : 0 < i) (ne : roll z s a i ≠ z) :
    s i = (roll z s a i,0) := by
  rw [roll_eq pos] at ne ⊢
  unfold label at ne ⊢
  split at ne
  · rename_i eq
    rw [ite_eq_left eq]
    exact Prod.ext rfl eq
  exact False.elim (ne rfl)
lemma earlier (h : s i = (b,1)) : 1 < i ∧ s (i - 1) = (b,0) := by
  have hi : 1 < i := by
    by_contra! tiny
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [v.path.start] at h
      simp at h
    rw [v.first] at h
    simp at h
  have q := v.path.step (i - 1)
  rw [show i - 1 + 1 = i by omega,h,move] at q
  split at q
  · simp at q
  split at q
  · simp at q
  simp only [Prod.mk.injEq] at q
  exact ⟨hi,Prod.ext q.1.symm (by omega)⟩
lemma readStep (a i : ℕ) (entry : i = 0 → a ≠ y) :
    let x := roll z s a
    (x i ≠ x (i + 1) ∧ (r (x (i + 1)) ∨ x (i + 1) = z) ∧ x (i + 2) = z) ∨
    (x i = z ∧ x (i + 1) = t ∧ x (i + 2) = y ∧ ∃ b, r b ∧ g b = t) ∨
    (1 < i ∧ x i = z ∧ x (i + 1) = z ∧ r (x (i - 1)) ∧ x (i + 2) = g (x (i - 1))) := by
  dsimp only
  by_cases start : i = 0
  · subst i
    rw [(v.introWord a).1,(v.introWord a).2]
    exact Or.inl ⟨entry rfl,Or.inl v.target,rfl⟩
  rw [roll_eq (Nat.pos_of_ne_zero start),roll_eq (i := i + 1) (by omega),
    roll_eq (i := i + 2) (by omega),v.path.step (i + 1),v.path.step i]
  rcases v.status i with st|⟨b,h,st|st|st⟩
  · left
    rw [st]
    simpa [move,label,v.toRoute.diff v.target] using
      (show t ≠ y ∧ (r y ∨ y = z) ∧ z = z from ⟨v.lt.ne,Or.inl v.target,rfl⟩)
  · left
    rw [st]
    simp [move,label,v.toRoute.diff h,(v.toRoute.bound _ h).ne]
  · obtain ⟨lt,back⟩ := v.earlier st
    right
    right
    rw [roll_eq (i := i - 1) (by omega),back,st]
    simp [move,label,v.toRoute.diff h,lt,h]
  rw [st]
  rcases v.toRoute.out _ h with good|hit
  · left
    simp [move,label,v.toRoute.diff h,v.toRoute.diff good,good,(v.toRoute.bound _ good).ne']
  right
  left
  refine ⟨rfl,?_,?_,b,h,hit⟩
  · simp [move,label,v.toRoute.diff h,hit]
  simp [move,label,v.toRoute.diff h,hit]
lemma lastPair (a : ℕ) :
    roll z s a (k - 1) = z ∧
      (roll z s a k = z ∨ (roll z s a k = t ∧ ∃ b, r b ∧ g b = t)) := by
  have sz := v.size
  have d := v.readStep a (k - 1) (by omega)
  dsimp only at d
  rw [show k - 1 + 1 = k by omega,show k - 1 + 2 = 1 + k by omega,
    v.repeats a 1 (by decide),(v.introWord a).1] at d
  rcases d with ⟨_,_,bad⟩|⟨l,m,_,hit⟩|⟨_,l,m,_⟩
  · exact False.elim (v.low.ne bad)
  · exact ⟨l,Or.inr ⟨m,hit⟩⟩
  exact ⟨l,Or.inl m⟩
lemma spelling (stop : n ≤ 3 * k) (change : a ≠ roll z s a k) :
    Spelling (roll z s a) z n k := by
  refine ⟨v.size,stop,by rw [(v.introWord a).1]; exact v.low.ne,change,?_,?_⟩
  · intro i p hi _ ne same
    apply v.path.unique i p hi
    rw [Track.letter i hi ne,Track.letter (a:=a) (z:=z) (s:=s) (i + p) (by omega) (same ▸ ne),same]
  intro i pos _ one two three
  have d := v.readStep a i (by omega)
  dsimp only at d
  rw [one,two,three] at d
  rcases d with ⟨bad,_⟩|⟨_,_,bad,_⟩|⟨_,_,_,h,hit⟩
  · exact bad rfl
  · exact v.low.ne' bad
  rcases v.toRoute.out _ h with regular|irregular
  · exact (v.toRoute.bound _ regular).ne' hit
  have := v.lt.trans v.low
  omega
end Track
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n q r t y z : ℕ}

structure Atlas (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z t y k : ℕ)
    (g : ℕ → ℕ) (s : ℕ → Place) : Prop where
  spec : Special w C e B M z t y
  route : Track (Reg (weight e) z) g t y z k s
  keys : ∀ b, Reg (weight e) z b →
    CurlingWords.Pair (weight e) z (g b) ∧ Key w C e B z b (g b)
lemma Atlas.row (v : Atlas w C e B M z t y k g s) : BaseRow w C e B M z z :=
  v.spec.base.toBaseRow
lemma Atlas.entry (v : Atlas w C e B M z t y k g s) (a : ℕ) : roll z s a k = roll z s t k := by
  have := v.route.size
  rw [roll_eq (i := k) (by omega),roll_eq (i := k) (by omega)]
lemma Atlas.test (v : Atlas w C e B M z t y k g s) (stop : n ≤ 3 * k)
    (change : b ≠ roll z s t k) (agree : ∀ i, i < n → x i = roll z s b i)
    (d : Test x n q r) :
    (n = 3 ∧ q = 2 ∧ r = 1 ∧ roll z s b 0 = roll z s b 2) ∨
      (q = k ∧ 3 * k ≤ n + r) := by
  have hit : Test (roll z s b) n q r := by
    refine ⟨d.tag,d.long,d.fits,?_⟩
    intro i l hi
    rw [← agree i (by omega),← agree (i + q) hi]
    exact d.copies _ l hi
  exact hit.window (v.route.spelling stop (by rwa [v.entry b]))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem atlas (v : TopCase w C e B M z) : ∃ t y k g s, Atlas w C e B M z t y k g s := by
  classical
  obtain ⟨t,y,p⟩ := h.special v
  have next (a : ℕ) (r : Reg (weight e) z a) :
      ∃ b, (Reg (weight e) z b ∨ b = t) ∧ CurlingWords.Pair (weight e) z b ∧
      Key w C e B z a b := by
    obtain ⟨b,l,pair,key⟩ := h.regKey v.toBaseRow r
    exact ⟨b,⟨p.only b l pair,pair,key⟩⟩
  choose! g hg using next
  have route : Route (Reg (weight e) z) g t y z := by
    refine ⟨p.jump.lt,p.jump.target,fun l => p.jump.irr.2 l.2,fun _ l => l.1.2,
      fun i r => (hg i r).1,?_⟩
    intro a b l r eq
    have key := (hg a l).2.2
    rw [eq] at key
    exact h.keyLeft key (hg b r).2.2
  obtain ⟨k,s,walk⟩ := route.track
  exact ⟨t,y,k,g,s,p,walk,fun a r => (hg a r).2⟩
lemma readRoll (v : Atlas w C e B M z t y k g s)
    (u : Chosen w C e B x a n) (seen : Often (weight e) x (n + 1))
    (loc : LocalOnly w C e B (a + n)) (lo : 2 ≤ n) (lead : n = 2 → b ≠ y)
    (agree : ∀ i, i < n → x i = roll z s b i) : x n = roll z s b n := by
  have d := v.route.readStep b (n - 2) (fun eq => lead (by omega))
  dsimp only at d
  rw [show n - 2 + 1 = n - 1 by omega,show n - 2 + 2 = n by omega,
    ← agree (n - 2) (by omega),← agree (n - 1) (by omega)] at d
  rcases d with ⟨diff,reg,eq⟩|⟨one,two,eq,_⟩|⟨fit,one,two,r,eq⟩
  · exact (h.localReg v.spec.base u loc diff reg).trans eq.symm
  · have diff : x (n - 2) ≠ x (n - 1) := by
      rw [one,two]
      exact (v.spec.jump.lt.trans v.route.low).ne'
    exact (h.localJump v.spec.jump u seen (by omega) loc diff two).trans eq.symm
  rw [show n - 2 - 1 = n - 3 by omega,← agree (n - 3) (by omega)] at r eq
  exact (h.keyRight (h.localDouble v.row u loc (by omega) one two) (v.keys _ r).2).trans eq.symm
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p u f : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n q r t y z : ℕ}
lemma Atlas.prior (v : Atlas w C e B M z t y k g s) (b : ℕ) :
    roll z s b (2 * k - 1) = z := by
  have := v.route.size
  rw [show 2 * k - 1 = k - 1 + k by omega,v.route.repeats _ _ (by omega)]
  exact (v.route.lastPair _).1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma topPart (v : BaseRow w C e B M z z)
    (d : F3Trace.Window w C e (a + n) j p u f B q 1) (long : 2 ≤ q)
    (g' : Chosen w C e B x a n) :
    x (n - q) ≠ z ∧ x (n - q + 1) ≠ z := by
  have := g'.fit _ _ _ _ _ _ d
  have left := (h.higher d).trans_le (v.top _)
  have right := (h.after d long).trans_le (v.top _)
  rw [show a + n - q = a + (n - q) by omega,g'.text _ (by omega)] at left
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,g'.text _ (by omega)] at right
  exact ⟨left.ne,right.ne⟩
lemma topWindow (v : Atlas w C e B M z t y k g s)
    (g' : Chosen w C e B x a n) (change : b ≠ roll z s t k)
    (agree : ∀ i, i < n → x i = roll z s b i) (stop : n ≤ 3 * k)
    (d : F3Trace.Window w C e (a + n) j p u f B q r) (long : 2 ≤ q) :
    n = 3 * k ∧ q = k ∧ (r = 1 → roll z s t k ≠ z) := by
  have := v.route.size
  rcases v.test stop change agree (h.chosenTest g' d long) with
    ⟨rfl,rfl,rfl,_⟩|⟨period,low⟩
  · exact False.elim ((h.topPart v.row d long g').2
      ((agree 2 (by decide)).trans (v.route.introWord b).2))
  subst q
  have bit := d.small
  have eq : n = 3 * k := by
    by_contra ne
    have one : r = 1 := by omega
    subst r
    have bad := (h.topPart v.row d long g').1
    rw [agree _ (by omega),show n - k = 2 * k - 1 by omega] at bad
    exact bad (v.prior b)
  refine ⟨eq,rfl,?_⟩
  intro one
  subst r
  have bad := (h.topPart v.row d long g').1
  rw [agree _ (by omega),show n - k = k + k by omega,v.route.repeats b k (by omega),
    v.entry b] at bad
  exact bad

theorem followTurns (v : Atlas w C e B M z t y k g s)
    (seed : Often (weight e) (roll z s b) i) (change : b ≠ roll z s t k)
    (lo : 2 ≤ i) (hi : i ≤ 3 * k) (lead : i = 2 → b ≠ y) :
    Often (weight e) (roll z s b) (3 * k) := by
  obtain ⟨x,word,start,least⟩ := seed.walk h.finite (price w C e B) hi
  apply word.change
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < i
    · exact start _ small
    have before (l : ℕ) (lt : l < n) : x l = roll z s b l := ih l lt (lt.trans hn)
    obtain ⟨a,_,g'⟩ := h.chooseWord (word.shortenWord (k := n + 1) hn) (least n (by omega) hn) 0
    have loc : LocalOnly w C e B (a + n) := by
      intro j p u f q r d
      have := d.pos
      by_contra ne
      exact hn.ne (h.topWindow v g' change before hn.le d (by omega)).1
    exact h.readRoll v g' (word.shortenWord hn) loc (by omega) (fun t => lead (by omega)) before
lemma orderedTurns (v : Atlas w C e B M z t y k g s)
    (o : Often (weight e) (roll z s b) (3 * k)) : b < roll z s t k := by
  obtain ⟨i,_,eq⟩ := o 0
  have pos := v.route.path.pos
  have lt := h.ordered i k pos (by
    intro l low hi
    rw [eq _ (by omega),show i + k + l = i + (l + k) by omega,eq _ (by omega),
      v.route.repeats b l low])
  have start : weight e i = b := eq 0 (by omega)
  rw [start,eq _ (by omega),v.entry b] at lt
  exact lt
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n t y z : ℕ}
lemma seedTwo (v : Atlas w C e B M z t y k g s)
    (p : CurlingWords.Pair (weight e) b y) : Often (weight e) (roll z s b) 2 := by
  apply (twoOften p).change
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rfl
  exact (v.route.introWord _).1.symm
lemma seedThree (v : Atlas w C e B M z t y k g s)
    (p : Triple (weight e) y y z) : Often (weight e) (roll z s y) 3 := by
  apply (threeOften p).change
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rfl
  · exact (v.route.introWord _).1.symm
  exact (v.route.introWord _).2.symm
lemma Atlas.seam (v : Atlas w C e B M z t y k g s) (last : roll z s t k = z) :
    roll z s t (3 * k - 2) ≠ z ∧ roll z s t (3 * k - 1) = z ∧
      roll z s t (3 * k) = z ∧ roll z s t (2 * k) = z := by
  have := v.route.size
  have d := v.route.readStep t (3 * k - 2) (by omega)
  dsimp only at d
  have two : roll z s t (2 * k) = z := by
    rw [show 2 * k = k + k by omega,v.route.repeats _ _ (by omega),last]
  have three : roll z s t (3 * k) = z := by
    rw [show 3 * k = 2 * k + k by omega,v.route.repeats _ _ (by omega),two]
  have before : roll z s t (3 * k - 1) = z := by
    rw [show 3 * k - 1 = 2 * k - 1 + k by omega,v.route.repeats _ _ (by omega),v.prior]
  refine ⟨?_,before,three,two⟩
  rw [show 3 * k - 2 + 1 = 3 * k - 1 by omega,show 3 * k - 2 + 2 = 3 * k by omega,
    before,three] at d
  rcases d with ⟨diff,_⟩|⟨_,_,bad,_⟩|⟨_,_,_,r,hit⟩
  · exact diff
  · exact False.elim (v.route.low.ne' bad)
  rcases v.route.toRoute.out _ r with reg|eq
  · exact False.elim (reg.1.2.ne' hit)
  have := v.spec.jump.irr.1.2
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma mustBreak (v : Atlas w C e B M z t y k g s) (last : roll z s t k = z)
    (u : Chosen w C e B x a (3 * k)) (agree : ∀ i, i < 3 * k → x i = roll z s t i) :
    weight e (a + 3 * k) ≠ z := by
  intro high
  have text (i : ℕ) (le : i ≤ 3 * k) : weight e (a + i) = roll z s t i := by
    rcases le.eq_or_lt with rfl|lt
    · exact high.trans (v.seam last).2.2.1.symm
    exact (u.text _ le).trans (agree _ lt)
  apply h.cube_free (a + 1) k v.route.path.pos
  intro i hi
  rw [show a + 1 + i = a + (1 + i) by omega,show a + (1 + i) + k = a + (1 + i + k) by omega,
    text _ (by omega),text _ (by omega),v.route.repeats _ _ (by omega)]

theorem seamMixed (v : Atlas w C e B M z t y k g s) : roll z s t k = t ∧
    CurlingWords.Pair (weight e) z t := by
  rcases (v.route.lastPair t).2 with last|⟨eq,b,reg,hit⟩
  · exfalso
    have sz := v.route.size
    have diff : t ≠ roll z s t k := by rw [last]; exact v.spec.jump.irr.1.2.ne
    have full := h.followTurns v (seedTwo v v.spec.jump.choice.seen)
      diff le_rfl (by omega) (fun _ => v.spec.jump.lt.ne)
    obtain ⟨x,o,agree,least⟩ := full.extend h.finite (price w C e B)
    obtain ⟨a,_,u⟩ := h.chooseWord o least 0
    have high := h.mustBreak v last u agree
    have key : Key w C e B z t (x (3 * k)) := by
      refine ⟨a + 3 * k,⟨high,v.row.sample,u.offers,?_,h.preferredFork v.row.toPreferred high⟩,
        u.text _ le_rfl⟩
      intro j p l f q r d
      obtain ⟨prev,top,_,cmp⟩ := v.seam last
      have long : 2 ≤ q := by
        have := d.pos
        by_contra ne
        have one : q = 1 := by omega
        subst q
        rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
        · have bad := (h.localFull u d).2.1
          rw [agree _ (by omega),agree _ (by omega),top] at bad
          exact prev bad
        have bad := (h.localPart u d).2.1
        rw [agree _ (by omega),top,← u.text _ le_rfl] at bad
        exact bad.not_ge (v.row.top _)
      obtain ⟨_,eq,no⟩ := h.topWindow v u diff agree le_rfl d long
      subst q
      have bit := d.small
      have noOne : r ≠ 1 := fun eq => no eq last
      rw [show a + 3 * k - k = a + (2 * k) by omega,show a + 3 * k - 3 * k = a + 0 by omega,
        u.text (2 * k) (by omega),agree _ (by omega),u.text 0 (by omega),agree 0 (by omega)]
      exact ⟨by omega,cmp,rfl⟩
    exact v.spec.base.deny ⟨t,y,_,1,v.spec.jump.pay.clip,key⟩
  exact ⟨eq,hit ▸ (v.keys b reg).1⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t y z : ℕ}
lemma BaseRow.triple (v : BaseRow w C e B M z m) (i : ℕ) :
    Triple (weight e) (weight e i) (weight e (i + 1)) (weight e (i + 2)) :=
  Often.triple (v.short i (by decide : 3 ≤ 4)) (i := 0) (by decide)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma fromAbove (v : BaseRow w C e B M z m) (p : Present (weight e) y) (low : y < m) :
    ∃ b, y ≤ b ∧ CurlingWords.Pair (weight e) b y := by
  obtain ⟨j,hit⟩ := v.maxSeen
  obtain ⟨i,_,hi⟩ := p 0
  obtain ⟨a,l,eq⟩ := h.afterLarge (n := 0) (v.short i (by decide)) (by intros; omega)
    (Or.inr ⟨j,show weight e i < weight e j by omega⟩)
  have right : weight e (a + 1) = y := (eq 0 le_rfl).trans hi
  exact ⟨_,hi.ge.trans l,by rw [← right]; exact v.pair _⟩
lemma beforeDouble (v : BaseRow w C e B M z m)
    (p : CurlingWords.Pair (weight e) y y) :
    ∃ b, b < y ∧ Triple (weight e) b y y := by
  obtain ⟨i,l,h1,h2⟩ := p 1
  have first : weight e (i - 1 + 1) = y := by rwa [show i - 1 + 1 = i by omega]
  have last : weight e (i - 1 + 2) = y := by rwa [show i - 1 + 2 = i + 1 by omega]
  have lt := h.ordered (i - 1) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega]
    exact first.trans last.symm)
  have tr := v.triple (i - 1)
  rw [first,last] at tr
  exact ⟨_,lt_of_lt_of_eq lt first,tr⟩
lemma needsTop (v : BaseRow w C e B M z m) (p : CurlingWords.Pair (weight e) y m)
    (lo : y < m) (ban : ¬ CurlingWords.Pair (weight e) m y)
    (len : 1 ≤ n) (short : n ≤ 3) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) (diff : weight e (i + (n - 1)) ≠ y) :
    ∃ a, weight e a = m ∧ ∀ r, r ≤ n → weight e (a + 1 + r) = weight e (i + r) := by
  obtain ⟨j,_,l,r⟩ := p 0
  have small : Skipped (weight e) m j 1 := by
    refine ⟨fun k hk => ?_,r.ge,?_⟩
    · rw [show k = 0 by omega,Nat.add_zero,l]
      exact lo
    intro a ha eq
    have yes := v.pair a
    rw [le_antisymm (v.top a) ha,show weight e (a + 1) = y from (eq 0 (by decide)).trans l] at yes
    exact ban yes
  by_contra bad
  have big : Skipped (weight e) m i n :=
    ⟨first,last.ge,fun a ha eq => bad ⟨a,le_antisymm (v.top a) ha,eq⟩⟩
  obtain ⟨u,hit⟩ := v.maxSeen
  rw [← hit] at big small
  have same := h.chain big small (v.short _ (by omega)) (v.short _ (by decide)) len 0 (by decide)
  exact diff (same.trans l)
lemma mixedBan (v : Atlas w C e B M z t y k g s)
    (p : CurlingWords.Pair (weight e) b y) (high : t < b) : b = y := by
  have := v.route.size
  have eq := (h.seamMixed v).1
  by_contra ne
  have o := h.followTurns v (seedTwo v p) (by omega) le_rfl (by omega) (fun _ => ne)
  have := h.orderedTurns v o
  omega
lemma mixedTop (v : Atlas w C e B M z t y k g s) :
    ¬ CurlingWords.Pair (weight e) z y :=
  fun p => v.route.low.ne' (h.mixedBan v p v.spec.jump.irr.1.2)
lemma mixedEnd (v : Atlas w C e B M z t y k g s) : ¬ Triple (weight e) y y z := by
  intro p
  have := v.route.size
  have := v.route.lt
  have eq := (h.seamMixed v).1
  have o := h.followTurns v (seedThree v p) (by omega) (by decide) (by omega) (by omega)
  have := h.orderedTurns v o
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b c i k m n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma onlyRise (v : Atlas w C e B M z t y k g s)
    (p : CurlingWords.Pair (weight e) a b) (lt : a < b) (low : b < z) : b = y := by
  by_contra ne
  obtain ⟨i,_,i0,i1,i2⟩ := h.increasingPair v.row.toPreferred p lt 0
  have small (r : ℕ) (hr : r < 2) : weight e (i + r) < z := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i0 (lt.trans low)
    exact lt_of_eq_of_lt i1 low
  obtain ⟨j,j0,copy⟩ := h.needsTop v.row v.spec.jump.target.2 v.route.low
    (h.mixedTop v) (by decide) (by decide) small i2 (by
      change weight e (i + 1) ≠ y
      omega)
  have j1 : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have j2 : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := v.row.triple j
  rw [j0,j1,j2] at tr
  have other := (h.jumpPair v.row v.spec.jump (h.seamMixed v).2 v.spec.jump.irr.1.2.ne').1
  exact ne (h.riseEqual v.row tr other lt v.route.lt low v.route.low).2
lemma allButOne (v : Atlas w C e B M z t y k g s) (l : Low (weight e) z a) :
    Reg (weight e) z a ∨ a = t := by
  by_cases yes : CurlingWords.Pair (weight e) a z
  · exact Or.inl ⟨l,yes⟩
  obtain ⟨b,j⟩ := h.jumpTo v.row (t := a) ⟨l,yes⟩
  have eq := h.onlyRise v j.choice.seen j.lt j.target.1.2
  subst b
  exact Or.inr (h.first_unique j.pay v.spec.jump.pay v.route.low)
lemma lowFirst (v : Atlas w C e B M z t y k g s) (l : Low (weight e) z a) : t ≤ a := by
  rcases h.allButOne v l with reg|eq
  · obtain ⟨b,low,_,key⟩ := h.regKey v.row reg
    exact h.first_key v.spec.jump.pay v.route.low key low.2
  exact eq.ge
lemma mixedStart (v : Atlas w C e B M z t y k g s) : Triple (weight e) t y y := by
  obtain ⟨b,lt,p⟩ := h.fromAbove v.row v.spec.jump.target.1.1 v.route.low
  have eq := h.mixedBan v p (v.route.lt.trans_le lt)
  subst b
  obtain ⟨a,small,tr⟩ := h.beforeDouble v.row p
  have pair := (threeOften tr).pair (i := 0) (by decide)
  change CurlingWords.Pair (weight e) a y at pair
  have le := h.lowFirst v (a := a) ⟨(threeOften tr).present (i := 0) (by decide),
    small.trans v.route.low⟩
  rcases le.eq_or_lt with same|gt
  · rwa [same]
  exact False.elim (small.ne (h.mixedBan v pair gt))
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
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma mixedRegular (v : Atlas w C e B M z t y k g s) :
    ∃ b, Triple (weight e) y y b ∧ b ≠ y ∧ Reg (weight e) z b := by
  obtain ⟨x,i,o,l,m,r,u⟩ := h.pickTriple (h.mixedStart v)
  have tr := o.triple (i := 1) (by decide)
  change Triple _ (x 1) (x 2) (x 3) at tr
  rw [m,r] at tr
  have ne : x 3 ≠ z := by
    intro eq
    rw [eq] at tr
    exact h.mixedEnd v tr
  have diff : x 3 ≠ y := by
    obtain ⟨a,_,one,two,three⟩ := tr 0
    exact fun eq => h.noThree _ one two (three.trans eq)
  have low : Low (weight e) z (x 3) := by
    have top := v.row.top (i + 3)
    rw [u.text _ le_rfl] at top
    exact ⟨o.present (by decide),lt_of_le_of_ne top ne⟩
  refine ⟨_,tr,diff,?_⟩
  rcases h.allButOne v low with reg|eq
  · exact reg
  have := v.route.lt
  have loc := h.threeLocal u (by omega)
  obtain ⟨_,_,_,_,q,_,d⟩ := h.windowAt v.row.toPreferred u ne
  have one := loc _ _ _ _ _ _ d
  subst q
  have lt := h.forkPrice d.fork
  rw [show i + 3 - 1 = i + 2 by omega,u.text _ (by decide),u.text _ le_rfl,r,eq] at lt
  exact False.elim (lt.not_ge (h.payRise v.spec.jump.pay).2.le)

theorem noMixed (v : Atlas w C e B M z t y k g s) : False := by
  obtain ⟨b,tr,diff,reg⟩ := h.mixedRegular v
  obtain ⟨x,i,_,l,m,r,u⟩ := h.pickTriple tr
  have loc := h.threeLocal u (by omega)
  have last := h.localReg v.spec.base u loc (by change x 1 ≠ x 2; omega)
    (Or.inl (show Reg (weight e) z (x 2) by rwa [r]))
  have i0 : weight e i = y := (u.text 0 (by decide)).trans l
  have i1 : weight e (i + 1) = y := (u.text 1 (by decide)).trans m
  have i2 : weight e (i + 2) = b := (u.text 2 (by decide)).trans r
  have i3 := (u.text 3 le_rfl).trans last
  have small (j : ℕ) (lt : j < 3) : weight e (i + j) < z := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i0 v.route.low
    · exact lt_of_eq_of_lt i1 v.route.low
    exact lt_of_eq_of_lt i2 reg.1.2
  obtain ⟨a,top,copy⟩ := h.needsTop (i := i) (n := 3) v.row v.spec.jump.target.2
    v.route.low (h.mixedTop v) (by decide) le_rfl small i3 (by
      change weight e (i + 2) ≠ y
      omega)
  have pair := v.row.pair a
  rw [top,show weight e (a + 1) = y from (copy 0 (by decide)).trans i0] at pair
  exact h.mixedTop v pair

theorem topJoint (v : BaseRow w C e B M z z) : Joint w C e B z := by
  by_contra bad
  obtain ⟨_,_,_,_,_,d⟩ := h.atlas (z := z) (M := M) ⟨v,bad⟩
  exact h.noMixed d
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb F3Trace
variable {w : Line} {A C : Marker} {a b c d B M L : ℤ} {e : ℕ → ℤ} {R S : Row}
lemma literal_code : literalStep w a b = literalStep w c d ↔ SameReturn w a b c d := by
  refine ⟨literal_eq,?_⟩
  rintro ⟨len,cp⟩
  unfold literalStep
  apply Prod.ext len
  funext i
  dsimp only
  rw [← len]
  split
  · exact cp i (by omega) (by omega)
  rfl
lemma from_first (g : BestPair w A C) (hit : A.ends w a) :
    ∃ f, f 0 = a ∧ Coding w A f (fun i => literalStep w (f i) (f (i+1))) := by
  choose r hr using fun t => g.oftenA.next t
  let f : ℕ → ℤ := Nat.rec a (fun _ t => r t)
  have next (i : ℕ) : NextEnd w A (f i) (f (i+1)) := hr _
  refine ⟨f,rfl,⟨?_⟩,g.left,fun _ _ => literal_code⟩
  intro i
  refine ⟨next i,?_⟩
  cases i with
  | zero => exact hit
  | succ i => exact (next i).hit
lemma spell (g : BestPair w A C) (v : LiveSpan w A C (e 0) b)
    (r : Trace w A e) (i : ℕ) (lt : i < depth w A (e 0) b-1) :
    selfList w A C (depth w A (e 0) b) i = literalStep w (e i) (e (i+1)) := by
  have aux (j : ℕ) (hj : j < depth w A (e 0) b) :
      LiveSpan w A C (e j) b ∧ depth w A (e j) b = depth w A (e 0) b-j := by
    induction j with
    | zero => exact ⟨v,rfl⟩
    | succ j ih =>
      obtain ⟨s,dep⟩ := ih (by omega)
      obtain ⟨x,q⟩ := split_depth g.toLivePair.flip s (by omega)
      have eq := q.next.unique (r.step j).toNextEnd
      subst x
      exact ⟨q.piece,by have := depth_step q; omega⟩
  obtain ⟨p,dep⟩ := aux i (by omega)
  have q : Slice w A C (e i) (e (i+1)) b :=
    ⟨p,(r.step i).toNextEnd,(aux (i+1) (by omega)).1.1.later⟩
  have eq := self_step g q
  unfold selfList at eq ⊢
  rwa [Nat.sub_zero,dep] at eq
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {a b c d r t x y j : ℤ}
  {B M L : ℤ} {e : ℕ → ℤ} {R S : Row} {i n : ℕ}
lemma join_block (p : Block w w a c (r-a)) (eq : r-a = t-c)
    (q : Block w w r t (x-r)) : Block w w a c (x-a) := by
  intro k l h
  by_cases lt : k < r-a
  · exact p k l lt
  have z := q (a+k-r) (by omega) (by omega)
  rwa [show r+(a+k-r) = a+k by omega,show t+(a+k-r) = c+k by omega] at z
lemma direct_literal (g : BestPair w A C) (p : Direct w A C a b) (q : Direct w A C c d) :
    literalStep w a b = literalStep w c d := by
  have eq := p.unique g q
  have cp := g.chain p.span q.span eq.le
  have := g.left.pos
  apply literal_code.mpr
  refine ⟨eq,?_⟩
  intro k lo hi
  have h := cp (a+k-b) (by omega) (by omega)
  rwa [show b+(a+k-b) = a+k by omega,show d+(a+k-b) = c+k by omega] at h

theorem read_back {a c : ℤ} (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (lt : depth w A a b < depth w A c d)
    (cp : ∀ i, i < depth w A a b-1 →
      selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i) :
    ∃ x y t, Direct w A C x b ∧ Slice w A C y t d ∧ a ≤ x ∧ x-a = y-c ∧
      Block w w a c (x-a) ∧ selfList w A C (depth w A c d) (depth w A a b-1) =
        literalStep w y t := by
  by_cases long : 2 ≤ depth w A a b
  · obtain ⟨r,p⟩ := split_depth g.toLivePair.flip u long
    obtain ⟨s,q⟩ := split_depth g.toLivePair.flip v (long.trans lt.le)
    have step := cp 0 (by omega)
    rw [self_step g p,self_step g q] at step
    obtain ⟨le,pre⟩ := literal_eq step
    have dep := depth_step p
    have dep' := depth_step q
    have nxt : ∀ i, i < depth w A r b-1 →
        selfList w A C (depth w A r b) i = selfList w A C (depth w A s d) i := by
      intro i hi
      rw [← self_next p,← self_next q]
      exact cp _ (by omega)
    obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ := read_back g p.piece q.piece (by omega) nxt
    have := p.next.later
    refine ⟨x,y,t,f,z,by omega,by omega,join_block pre le both,?_⟩
    rwa [show depth w A a b-1 = depth w A r b-1+1 by omega,self_next q]
  have := depth_pos u
  obtain ⟨t,p⟩ := split_depth g.toLivePair.flip v (by omega)
  refine ⟨a,c,t,⟨⟨u.1,?_⟩,u.2⟩,p,le_rfl,by omega,fun k l h => by omega,?_⟩
  · intro i lo hi hit
    obtain ⟨r,first⟩ := g.oftenA.next a
    have q : Slice w A C a r b := ⟨u,first,(first.first _ lo hit).trans_lt hi⟩
    have := depth_step q
    have := depth_pos q.piece
    omega
  rw [show depth w A a b-1 = 0 by omega,self_step g p]
termination_by depth w A a b
decreasing_by omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma back_edge (lt : weight e i < weight e n)
    (per : HasStep (selfList w A C (countOf w A C S (weight e n)))
      (countOf w A C S (weight e n)-1)
      (countOf w A C S (weight e n)-countOf w A C S (weight e i))) :
    ∃ x y t, LastOn w A C S e i x ∧ Direct w A C x (e (i+1)) ∧
      Slice w A C y t (e (n+1)) ∧ x-e i = y-e n ∧
      Block w w (e i) (e n) (x-e i) ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1) =
        literalStep w y t := by
  have small := (h.count_lt i n).mpr lt
  have pre : ∀ k, k < countOf w A C S (weight e i)-1 →
      selfList w A C (countOf w A C S (weight e i)) k =
        selfList w A C (countOf w A C S (weight e n)) k := by
    intro k l
    exact (self_shift small.le k).trans (per k (by omega)).symm
  rw [h.count_val,h.count_val] at small pre ⊢
  obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ :=
    read_back h.layout.best.toBestPair (h.visit i) (h.visit n) small pre
  have start := h.layout.firstText (h.step i).start (h.step n).start (h.late i) (h.late n)
  refine ⟨x,y,t,⟨lo,f.later,f.fromA,?_⟩,f,z,by omega,?_,finalEq⟩
  · intro a l hit
    exact le_of_not_gt fun r => f.empty _ l r hit
  exact join_block (r:=e i+S.span) (t:=e n+S.span)
    (by rwa [add_sub_cancel_left]) (by omega) both
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {B M L j l r : ℤ}
  {e : ℕ → ℤ} {R S : Row} {i n a b : ℕ} {X Y : ℤ × Line}
def StepDiff (X Y : ℤ × Line) (l r : ℤ) : Prop :=
  ∃ j, 0 ≤ j ∧ j < X.1 ∧ j < Y.1 ∧ X.2 j = l ∧ Y.2 j = r ∧
    ∀ u, 0 ≤ u → u < j → X.2 u = Y.2 u
lemma literal_diff {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = l) (high : w (c+j) = r) (pre : Block w w a c j) :
    StepDiff (literalStep w a b) (literalStep w c d) l r := by
  unfold literalStep StepDiff
  dsimp only
  refine ⟨j,nn,by omega,by omega,?_,?_,?_⟩
  · rwa [ite_eq_left (by omega)]
  · rwa [ite_eq_left (by omega)]
  intro u hu eu
  rw [ite_eq_left (by omega),ite_eq_left (by omega),pre _ hu eu]
def InitialList (w : Line) (A C : Marker) (S : Row) (a b : ℕ) : Prop :=
  HasStep (selfList w A C (countOf w A C S b))
    (countOf w A C S b-1) (countOf w A C S b-countOf w A C S a)
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b : ℕ}

/- Restricting the labels above the first rise -/

def letters (w : Line) (f : ℕ → ℤ) (i : ℕ) : ℤ × Line :=
  literalStep w (f i) (f (i+1))

structure ATape (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e f : ℕ → ℤ) : Prop extends Stream w A C R S B M L e where
  trace : Trace w A f
  first : f 0 = e 0+S.span
def InsideC (w : Line) (C : Marker) (f : ℕ → ℤ) (i : ℕ) (t : ℤ) : Prop :=
  f i < t ∧ t < f (i+1) ∧ C.ends w t

theorem Stream.tape (h : Stream w A C R S B M L e) :
    ∃ f, ATape w A C R S B M L e f := by
  obtain ⟨f,l,r⟩ := from_first h.layout.best.toBestPair (h.visit 0).1.fromA
  exact ⟨f,h,r.toTrace,l⟩
lemma index_of {X : Marker} (h : Trace w X f) (hit : X.ends w t) (lt : f 0 ≤ t) :
    ∃ i, f i = t := by
  obtain ⟨k,r⟩ := h.beyond t
  obtain ⟨i,_,p⟩ := h.cover hit lt r
  exact ⟨i,p⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma lateA (i : ℕ) : L ≤ f i := by
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  exact le_trans (by have := h.first; have := h.late 0; omega : L ≤ f 0)
    (h.trace.strict.monotone (Nat.zero_le i))
lemma codingA : Coding w A f (letters w f) :=
  ⟨h.trace,h.layout.best.left,fun _ _ => literal_code⟩
lemma availableA : ∃ N, Offers w A f B N :=
  h.trace.offers h.layout.actual h.layout.best.left (h.layout.start.trans (h.lateA 0))
lemma cross_pos (x : InsideC w C f i t) : f (i+1) = t+S.span := by
  have n := h.layout.firstA x.2.2 ((h.lateA i).trans x.1.le)
  exact ((h.trace.step i).toNextEnd.middle x.1.le x.2.1).unique n.toNextEnd
lemma cross_left (x : InsideC w C f i t) : Direct w A C (f i) t := by
  have d : UntilEnd w A C (f i) t := by
    refine ⟨⟨x.1,x.2.2,?_⟩,(h.trace.step i).start⟩
    intro u l atU
    by_contra! bad
    have := h.cross_pos x
    have := h.cross_pos (show InsideC w C f i u from ⟨l,bad.trans x.2.1,atU⟩)
    omega
  refine ⟨⟨d,?_⟩,(h.layout.liveAC d (h.lateA i)).2⟩
  intro y lo hi hit
  exact (hi.trans x.2.1).not_ge ((h.trace.step i).first _ lo hit)
lemma cross_same (x : InsideC w C f i t) (y : InsideC w C f k u) :
    letters w f i = letters w f k := by
  obtain ⟨le,cp⟩ := literal_eq
    (direct_literal h.layout.best.toBestPair (h.cross_left x) (h.cross_left y))
  have := h.cross_pos x
  have := h.cross_pos y
  have tail := h.layout.firstText x.2.2 y.2.2
    ((h.lateA i).trans x.1.le) ((h.lateA k).trans y.1.le)
  exact literal_code.mpr ⟨by omega,join_block cp le (by rwa [show f (i+1)-t = S.span by omega])⟩
lemma cross_copy (x : InsideC w C f i t) (eq : letters w f i = letters w f k) :
    ∃ u, InsideC w C f k u ∧ u-f k = t-f i := by
  obtain ⟨len,p⟩ := literal_eq eq
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have := x.2.1
  have atU := x.2.2.copy p.tail (by omega) (by omega)
  exact ⟨_,⟨by omega,by omega,atU⟩,by omega⟩
lemma cross_index (x : InsideC w C f i t) : ∃ k, e k = t := by
  have := h.first
  have := h.trace.strict.monotone (Nat.zero_le i)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := x.1
  exact index_of h.coding.toTrace x.2.2 (by omega)
lemma enter (hk : 0 < k) : ∃ i, InsideC w C f i (e k) := by
  have hi := h.inc.monotone (show 1 ≤ k by omega)
  have := h.first
  have lo := (h.visit 0).1.later
  obtain ⟨x,l,r,m,last⟩ := h.layout.lastA (h.step (k-1)) (h.late _)
  rw [show k-1+1 = k by omega] at r last
  have := h.inc.monotone (Nat.zero_le (k-1))
  obtain ⟨i,eq⟩ := index_of h.trace m (by omega)
  subst x
  refine ⟨i,r,?_,(h.step k).start⟩
  have := last _ (h.trace.step i).later (h.trace.step i).hit
  have := h.layout.best.apart _ _ (h.trace.step i).hit (h.step k).start
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g : ℕ}

structure Passage (w : Line) (A C : Marker) (e f : ℕ → ℤ) (k a g : ℕ) : Prop where
  pos : 0 < g
  start : InsideC w C f a (e k)
  stop : InsideC w C f (a+g) (e (k+1))
  self : ∀ i, i < g-1 → letters w f (a+1+i) = selfList w A C g i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma between (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1))) :
    a < b ∧ ∀ i, a < i → i ≤ b → LiveSpan w A C (f i) (e (k+1)) := by
  have v := h.visit k
  rw [← h.cross_pos x] at v
  have lt : a < b := by
    have := h.cross_pos x
    have := h.cross_pos y
    have := (h.step k).later
    exact Nat.lt_of_succ_lt_succ (h.trace.strict.lt_iff_lt.mp (by omega : f (a+1) < f (b+1)))
  exact ⟨lt,fun i lo hi => span_inside v (h.trace.strict.monotone lo)
    ((h.trace.strict.monotone hi).trans_lt y.1) (h.trace.step i).start⟩
lemma ends_left (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1)))
    (lo : a < i) (hi : i ≤ b) : depth w A (f i) (e (k+1)) = b+1-i := by
  have run := h.between x y
  suffices ∀ n : ℕ, b-i ≤ n → depth w A (f i) (e (k+1)) = b+1-i from this _ le_rfl
  intro n
  induction n generalizing i with
  | zero =>
    intro le
    rw [show i = b by omega,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
    omega
  | succ n ih =>
    intro le
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
      omega
    have s : Slice w A C (f i) (f (i+1)) (e (k+1)) :=
      ⟨run.2 _ lo hi,(h.trace.step i).toNextEnd,(run.2 _ (by omega : a < i+1) lt).1.later⟩
    rw [depth_step s,ih (by omega) (by omega) (by omega)]
    omega
lemma passage (x : InsideC w C f a (e k)) :
    Passage w A C e f k a (countOf w A C S (weight e k)) := by
  obtain ⟨b,y⟩ := h.enter (k:=k+1) (by omega)
  obtain ⟨lt,q⟩ := h.between x y
  have eq : countOf w A C S (weight e k) = depth w A (f (a+1)) (e (k+1)) := by
    rw [h.count_val,h.cross_pos x]
  refine ⟨h.count_pos _,x,?_,?_⟩
  · rwa [eq,h.ends_left x y (by omega) lt,show a+(b+1-(a+1)) = b by omega]
  intro i hi
  rw [eq] at hi ⊢
  have r : Trace w A (fun i => f (a+1+i)) := ⟨fun j => h.trace.step (a+1+j)⟩
  exact (spell h.layout.best.toBestPair (q (a+1) (by omega) lt) r i hi).symm
lemma within (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    e k < f i ∧ f (i+1) < e (k+1) := by
  have lo := h.trace.strict.monotone (show a+1 ≤ i by omega)
  have hi := h.trace.strict.monotone (show i+1 ≤ a+g by omega)
  exact ⟨x.start.2.1.trans_le lo,hi.trans_lt x.stop.1⟩
lemma middle (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    letters w f i ≠ letters w f a := by
  intro eq
  obtain ⟨z,hit,_⟩ := h.cross_copy x.start eq.symm
  obtain ⟨lo,hi⟩ := h.within x l r
  exact (hit.2.1.trans hi).not_ge ((h.step k).first _ (lo.trans hit.1) hit.2.2)
lemma passage_late (N : ℕ) : ∃ J, ∀ k, J ≤ k → ∃ a, N ≤ a ∧ InsideC w C f a (e k) := by
  obtain ⟨j,hi⟩ := h.coding.toTrace.beyond (f N)
  refine ⟨j+1,?_⟩
  intro k l
  obtain ⟨a,hit⟩ := h.enter (k:=k) (by omega)
  have lt := h.trace.strict.lt_iff_lt.mp
    ((hi.trans (h.inc.monotone (by omega : j ≤ k))).trans_lt hit.2.1)
  exact ⟨a,by omega,hit⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j s : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g x y : ℕ}
def digitLess (u v : ℤ × Line) := StepDiff u v 2 3
lemma digit_fork {p q r t : ℤ} (lo : ReturnTo w A p q) (hi : ReturnTo w A r t)
    (less : digitLess (literalStep w p q) (literalStep w r t)) :
    ∃ j, ForkAt w A r t p q j := by
  obtain ⟨j,nn,u,v,l,h,cp⟩ := less
  change j < q-p at u
  change j < t-r at v
  refine ⟨j,hi,lo,nn,by omega,by omega,?_,?_,?_⟩
  · intro z pz lz
    have e := (cp z pz lz).symm
    unfold literalStep at e
    dsimp only at e
    rwa [ite_eq_left (by omega),ite_eq_left (by omega)] at e
  · simpa only [literalStep,ite_eq_left (And.intro nn v)] using h
  simpa only [literalStep,ite_eq_left (And.intro nn u)] using l
lemma less_digits {p q r t : ℤ} (u : ForkAt w A p q r t j) :
    digitLess (literalStep w r t) (literalStep w p q) :=
  literal_diff u.nn u.before u.bound u.low u.high u.common.flip
lemma digit_ne {X Y : ℤ × Line} (h : digitLess X Y) : X ≠ Y := by
  obtain ⟨j,_,_,_,l,r,_⟩ := h
  intro eq
  subst Y
  omega
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma cannot_copy (x : InsideC w C f i s) (pre : Block w w (f i) (f k) j)
    (bound : f k+j < f (k+1)) (ne : letters w f i ≠ letters w f k) :
    f i+j < s := by
  by_contra! bad
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have cp := x.2.2.copy pre.tail (by omega) bad
  exact ne (h.cross_same x (show InsideC w C f k _ from ⟨by omega,by omega,cp⟩))
lemma stop_before (x : Passage w A C e f k a g)
    (l : a < i) (r : i ≤ a+g)
    (pre : Block w w (f i) (f n) j) (bound : f n+j < f (n+1))
    (fit : f i+j < f (i+1)) (ne : letters w f i ≠ letters w f n) :
    f i+j < e (k+1) := by
  rcases r.eq_or_lt with rfl|lt
  · exact h.cannot_copy x.stop pre bound ne
  exact fit.trans (h.within x l lt).2
lemma no_partial_switch {u t : ℤ} {q : ℕ} (d : F3Trace.Window w A f n j t s u B q 1)
    (x : InsideC w C f (n-q) (e k)) : False := by
  have le := (h.layout.firstA (h.step k).start (h.late k)).room h.layout.best.toEndPair.flip
  have pos := h.cross_pos x
  have short := h.cannot_copy x d.fork.common.flip d.fork.bound
    (digit_ne (show digitLess (letters w f (n-q)) (letters w f n) from less_digits d.fork))
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  omega
lemma write_same (size : ℕ)
    (eq : ∀ r, r < size → letters w f (a+r) = letters w f (b+r)) :
    SameReturn w (f a) (f (a+size)) (f b) (f (b+size)) := by
  induction size with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun i l h => by omega⟩
  | succ n ih =>
    obtain ⟨len,pre⟩ := ih (fun r l => eq r (by omega))
    obtain ⟨last,tail⟩ := (h.codingA.code _ _).mp (eq n (by omega))
    rw [show a+n.succ = a+n+1 by omega,show b+n.succ = b+n+1 by omega]
    exact ⟨by omega,join_block pre len tail⟩
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g v y z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma join_comparison (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (cp : ∀ u, u < i-a → letters w f (a+u) = letters w f (b+u))
    (endEq : a+n = b+i)
    (fo : ForkAt w A (f i) (f (i+1)) (f n) (f (n+1)) j) :
    ∃ m, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) (f i-e k+j) := by
  have es : letters w f a = letters w f b := cp 0 (by omega)
  obtain ⟨t,r,align⟩ := h.cross_copy x.start es
  obtain ⟨m,atM⟩ := h.cross_index r
  subst t
  have p := h.passage r
  have ub : n ≤ b+countOf w A C S (weight e m) := by
    by_contra! bad
    have := p.pos
    have eq := (cp (countOf w A C S (weight e m)) (by omega)).trans
      (h.cross_same p.stop x.start)
    exact h.middle x (by omega) (by omega) eq
  have ne := digit_ne (show digitLess (letters w f n) (letters w f i) from less_digits fo)
  have left := h.stop_before x lo hi fo.common fo.before fo.bound (Ne.symm ne)
  have right := h.stop_before p (by omega : b < n) ub fo.common.flip fo.bound fo.before ne
  have s := h.write_same _ cp
  rw [show a+(i-a) = i by omega,show b+(i-a) = n by omega] at s
  obtain ⟨eq,pre⟩ := s
  have := (h.trace.strict.monotone (show a+1 ≤ i by omega))
  have := x.start.2.1
  have := x.start.1
  have := fo.nn
  refine ⟨m,h.step _,h.step _,by omega,by omega,by omega,?_,?_,?_⟩
  · intro u l t
    by_cases short : u < f i-e k
    · have r := pre (e k-f a+u) (by omega) (by omega)
      rwa [show f a+(e k-f a+u) = e k+u by omega,show f b+(e k-f a+u) = e m+u by omega] at r
    have r := fo.common (e k-f i+u) (by omega) (by omega)
    rwa [show f i+(e k-f i+u) = e k+u by omega,show f n+(e k-f i+u) = e m+u by omega] at r
  · rw [show e k+(f i-e k+j) = f i+j by omega,fo.high]
  rw [show e m+(f i-e k+j) = f n+j by omega,fo.low]
lemma least_after (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (ban : ∀ m j, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) j →
      f i-e k ≤ j → False) :
    Least (letters w f) digitLess i (i-a) := by
  intro n limit _ same low
  obtain ⟨j,fo⟩ := digit_fork (h.trace.step n) (h.trace.step i) low
  have cp (u : ℕ) (l : u < i-a) :
      letters w f (a+u) = letters w f (n-(i-a)+u) := by
    have eq := same (i-1-(a+u)) (by omega)
    rwa [show i-1-(i-1-(a+u)) = a+u by omega,
      show n-1-(i-1-(a+u)) = n-(i-a)+u by omega] at eq
  obtain ⟨m,d⟩ := h.join_comparison x lo hi cp (by omega) fo
  exact ban _ _ d (by have := fo.nn; omega)
lemma least_preferred (p : Preferred w C e z) (tag : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g) :
    Least (letters w f) digitLess i (i-a) :=
  h.least_after x lo hi (fun _ _ d _ => p.least _ _ _ d tag)
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g q r z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma as_test (d : F3Trace.Window w A f n j p s u B q r) :
    Test (letters w f) digitLess n q (r+1) := by
  refine ⟨d.pos,by have := d.fits; omega,d.le,less_digits d.fork,?_⟩
  intro i lo hi
  have := d.fits
  have copy := d.matched (i:=i-q) (by omega) (by omega)
  rw [show i-q+q = i by omega] at copy
  exact ((h.codingA.code _ _).mpr copy).symm

theorem internal (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (least : Least (letters w f) digitLess n (n-a))
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r := by
  have tag := d.small
  have one := d.pos
  have le := (h.as_test d).internal least (by omega) lo
    (fun i l t => h.middle x l (by omega)) (by
      intro lt eq
      have rr : r = 1 := by omega
      subst r
      obtain ⟨t,hx,_⟩ := h.cross_copy x.start eq.symm
      obtain ⟨v,rfl⟩ := h.cross_index hx
      exact h.no_partial_switch d hx)
  omega

theorem min_internal (v : Preferred w C e z) (t : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r :=
  h.internal x lo hi (h.least_preferred v t x lo hi) d
end ATape
end Isolated

namespace Isolated
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i n a b : ℕ} {X Y Z : ℤ × Line}

structure SuffixAt (w : Line) (f : ℕ → ℤ) (X Y : ℤ × Line) (k : ℤ) : Prop where
  ne : X ≠ Y
  proof : ∃ i n, letters w f i = X ∧ letters w f n = Y ∧ Restored w (f (i+1)) (f (n+1)) k
lemma SuffixAt.symm (v : SuffixAt w f X Y k) : SuffixAt w f Y X k := by
  obtain ⟨i,n,q,r,d⟩ := v.proof
  exact ⟨Ne.symm v.ne,n,i,r,q,reverse d⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma letter_tail (eq : letters w f i = letters w f n) :
    Tail w w (f (i+1)) (f (n+1)) (f (i+1)-f i+A.len+1) ∧
      w (f (n+1)-(f (i+1)-f i+A.len+1)) = 2 := by
  obtain ⟨len,cp⟩ := (h.codingA.code _ _).mp eq
  have tail := cp.tail
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,
    show f n+(f (i+1)-f i) = f (n+1) by omega] at tail
  have lo t := preceded h.layout.actual h.layout.best h.layout.live
    (h.trace.step t).start (h.lateA t)
  refine ⟨joinLeft tail ((h.trace.step i).start.same (h.trace.step n).start)
    len le_rfl (lo i) (lo n),?_⟩
  rw [show f (n+1)-(f (i+1)-f i+A.len+1) = f n-A.len-1 by omega,lo]
lemma letter_ne (z : Restored w (f (i+1)) (f (n+1)) k)
    (lt : k < f (n+1)-f n+A.len+1) : letters w f i ≠ letters w f n := by
  intro eq
  have len := ((h.codingA.code _ _).mp eq).1
  have tail := h.letter_tail eq
  have := z.le tail.1 tail.2
  omega
lemma limit_left (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (le : f (i+1)-f i ≤ f (n+1)-f n) :
    k < f (i+1)-f i+A.len := by
  by_contra! bad
  have := (h.trace.step i).later
  have copied := (h.trace.step i).start.copy cp (by omega) (by omega)
  have eq : f (i+1)-f i = f (n+1)-f n := by
    by_contra ne
    have := (h.trace.step n).first _ (by omega) copied
    omega
  apply neq
  apply (h.codingA.code _ _).mpr
  refine ⟨eq,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact cp.sub (by have := h.layout.best.left.pos; omega)
lemma limit_letters (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k) :
    k < f (i+1)-f i+A.len ∧ k < f (n+1)-f n+A.len := by
  rcases le_total (f (i+1)-f i) (f (n+1)-f n) with l|l
  · have := h.limit_left neq cp l
    omega
  have := h.limit_left (Ne.symm neq) cp.flip l
  omega
lemma change_tail (eq : letters w f i = letters w f a) (s : letters w f n = letters w f b)
    (ne : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (low : w (f (n+1)-k) = 2) (pos : 0 < k) :
    Tail w w (f (a+1)) (f (b+1)) k ∧ w (f (b+1)-k) = 2 := by
  have := h.limit_letters ne cp
  have l := (h.letter_tail eq).1.sub (show k ≤ _ by omega)
  have r := (h.letter_tail s).1.sub (show k ≤ _ by omega)
  exact ⟨l.flip.trans (cp.trans r),by rw [sub_eq_add_neg,← r _ le_rfl (by omega),← sub_eq_add_neg,low]⟩
lemma suffix_copy (v : SuffixAt w f X Y k) (eq : letters w f a = X) (s : letters w f b = Y) :
    Restored w (f (a+1)) (f (b+1)) k := by
  obtain ⟨i,n,l,r,z⟩ := v.proof
  subst X Y
  have ne := v.ne
  have orig : letters w f i ≠ letters w f n := by rwa [l,r]
  obtain ⟨c,u⟩ := h.change_tail l r orig z.copy z.low z.pos
  refine ⟨z.pos,c,u,?_⟩
  intro d lt cp lo
  have := z.pos
  obtain ⟨p,q⟩ := h.change_tail l.symm r.symm ne cp lo (by omega)
  exact z.maximal d lt p q
lemma suffix_unique (v : SuffixAt w f X Y k) (r : SuffixAt w f X Y d) : k = d := by
  obtain ⟨i,n,l,m,z⟩ := v.proof
  exact z.unique (h.suffix_copy r l m)
end ATape
end Isolated

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ}
lemma putTail (v : Tail w w b y d) (s : Tail w w c z k)
    (eq : b-c = y-z) (le : b-c ≤ d) : Tail w w b y (b-c+k) := by
  intro i lo hi
  rcases le_or_gt c (b+i) with l | l
  · exact v _ (by omega) hi
  rw [show b+i = c+(b+i-c) by omega,show y+i = z+(b+i-c) by omega]
  exact s _ (by omega) (by omega)
end Alternating

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L a b d k t u : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n r : ℕ} {O X Y : ℤ × Line}
def Gate (w : Line) (C : Marker) (f : ℕ → ℤ) (O : ℤ × Line) : Prop :=
  ∃ i t, InsideC w C f i t ∧ letters w f i = O
lemma cut_suffix (p : Restored w a b k) (nn : 0 ≤ d) (le : d < k) :
    Restored w (a-d) (b-d) (k-d) := by
  refine ⟨by omega,p.copy.back nn,by rw [show b-d-(k-d) = b-k by omega,p.low],?_⟩
  intro j h cp low
  have z := Alternating.putTail p.copy cp (by omega) (by omega)
  apply p.maximal _ (by omega) z
  rwa [show b-(a-(a-d)+j) = b-d-j by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma gate_exists : ∃ O, Gate w C f O := by
  obtain ⟨i,p⟩ := h.enter (k:=1) (by decide)
  exact ⟨_,i,_,p,rfl⟩
lemma gate_label (p : Gate w C f O) (x : InsideC w C f i t) : letters w f i = O := by
  obtain ⟨_,_,y,rfl⟩ := p
  exact h.cross_same x y
lemma at_gate (p : Gate w C f O) (eq : letters w f i = O) : ∃ t, InsideC w C f i t := by
  obtain ⟨_,_,y,rfl⟩ := p
  obtain ⟨_,q,_⟩ := h.cross_copy y eq.symm
  exact ⟨_,q⟩
lemma no_self_gate (p : Gate w C f O) (hit : Slice w A C (f i) (f (i+1)) u) :
    letters w f i ≠ O := by
  intro eq
  obtain ⟨t,x⟩ := h.at_gate p eq
  exact (x.2.1.trans hit.internal).not_ge (hit.span.1.first t x.1 x.2.2)
lemma prior (lt : weight e i < weight e n) :
    ∃ b, Slice w A C (f b) (f (b+1)) (e (n+1)) ∧
      e (n+1)-f (b+1) = e (i+1)-(e i+S.span) ∧
      letters w f b = selfList w A C (countOf w A C S (weight e i)+1) 0 := by
  have small := (h.count_lt i n).mpr lt
  obtain ⟨x,y,base,q,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit n)
    (h.count_pos i) (by rwa [← h.count_val])
  have lo := h.inc.monotone (Nat.zero_le n)
  obtain ⟨b,hit⟩ := index_of h.trace q.span.1.fromA (by have := h.first; omega)
  subst x
  have atY := q.next.unique (h.trace.step b).toNextEnd
  subst y
  refine ⟨b,q,?_,?_⟩
  · exact (depth_eq h.layout.best.toBestPair.flip q.piece (h.visit i)).mp
      (eq.trans (h.count_val i))
  have d := self_step h.layout.best.toBestPair q
  rw [depth_step q,eq] at d
  exact d.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z : ℕ} {O X Y : ℤ × Line}
noncomputable def incoming (w : Line) (A C : Marker) (S : Row) (t : ℕ) :=
  selfList w A C (countOf w A C S t + 1) 0
lemma incoming_eq (lt : countOf w A C S t < countOf w A C S z) :
    incoming w A C S t =
      selfList w A C (countOf w A C S z) (countOf w A C S z-countOf w A C S t-1) := by
  unfold incoming selfList
  rw [Nat.sub_zero,show countOf w A C S z-(countOf w A C S z-countOf w A C S t-1)=
    countOf w A C S t+1 by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma remove_trip (gate : Gate w C f O) (lo : 0 < i) (lt : weight e i < weight e n)
    (d0 : 0 < d)
    (z : Restored w (e (i+1)) (e (n+1)) (e (i+1)-e i+d)) :
    SuffixAt w f O (incoming w A C S (weight e i)) (S.span+d) := by
  obtain ⟨a,x⟩ := h.enter lo
  obtain ⟨b,y,gap,lab⟩ := h.prior lt
  have pos := (h.layout.firstA (h.step i).start (h.late i)).later
  have size := (h.visit i).1.later
  have hit := h.cross_pos x
  have exactK := cut_suffix z (d:=e (i+1)-(e i+S.span)) (by omega) (by omega)
  rw [show e (i+1)-(e (i+1)-(e i+S.span)) = f (a+1) by omega,
    show e (n+1)-(e (i+1)-(e i+S.span)) = f (b+1) by omega,
    show e (i+1)-e i+d-(e (i+1)-(e i+S.span)) = S.span+d by omega] at exactK
  have diff := h.no_self_gate gate y
  exact ⟨fun eq => diff (lab.trans eq.symm),a,b,h.gate_label gate x,lab,exactK⟩
lemma partial_k (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (S.span+(u-(e n-p+s))) := by
  have := v.fits
  have := v.pos
  have atR : n+1 = (n+1-3*q)+3*q := by omega
  obtain ⟨r,eq⟩ := h.partFacts v atR
  rw [eq,h.val] at r
  have pos : 0 < second n q := by unfold second; split <;> omega
  have := (v.clip.resolve_left (by omega)).2
  have := v.pay.fork.before
  exact h.remove_trip gate pos (h.secondLt v atR) (by omega) r
lemma early_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1)
    (x : LastOn w A C S e (n-q) k) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-(e (n-q)+s-k)) := by
  have := v.next
  have := v.back
  obtain ⟨a,y⟩ := h.enter (k:=n-q+1) (by omega)
  have cross := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  have len : f (a+1)-f a = O.1 := congrArg Prod.fst (h.gate_label gate y)
  rw [show O.1-(e (n-q)+s-k) = S.span+(u-(e n-p+s)) by omega]
  exact h.partial_k gate v
end ATape
end Isolated


end OMA.CurlingR3H1R1H1
