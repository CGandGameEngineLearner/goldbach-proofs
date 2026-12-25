import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540842
import Conjectures.ArxivProblems.CurlingTermination.Part353904
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354084, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H2
namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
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

theorem UpperCase.notTwo (h : UpperCase w A C R S B M L e price Q H J) : H ≠ 2 := by
  intro two
  have hi := h.high
  obtain ⟨y,v,start,cheap⟩ := (singleton (h.counted (n := 1) (by omega) (by omega))).extend
    h.finite price
  have head : y 0 = Q 1 := start 0 (by omega)
  obtain ⟨u,gt,lt,_⟩ := h.fromD (t := 0) two v cheap head (by intros; omega)
  obtain ⟨b,s,z,pos,sm,_,live,last,pre⟩ := h.egressWord gt lt
  rw [show b = 1 by omega] at last
  obtain ⟨x,f,old,best⟩ := live.extend h.finite price
  have d := (old 18 (by omega)).trans last
  have path (i : ℕ) (bound : i < 18) :
      x i = six (Q u) (Q H) J (Q (cap w C S)) 0 i :=
    (old i (by omega)).trans (pre i bound)
  have unique : ∀ i, i < 18 → x i ≠ x 18 := by
    intro i bound
    have := h.shorterJ (i := 1) (by omega) (by omega)
    have := h.order (i := 1) (by omega) (by omega : 1 < H) h.valid
    have := h.order h.pos gt lt.le
    have := h.order (h.pos.trans gt) lt le_rfl
    rw [path i bound,d]
    unfold six
    split_ifs <;> omega
  obtain ⟨k,big,limit,hit⟩ := h.fromD (t := 18) two f best d unique
  apply limit.ne
  refine h.wordValley f (a := 12) (b := 19) (by omega) (by omega)
    (path 12 (by omega)) (path 13 (by omega)) ?_ big limit.le hit
  intro i lo ub
  rcases (show i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨H,h.pos,le_rfl,path 13 (by omega)⟩
  · exact Or.inr ⟨H,h.pos,le_rfl,path 14 (by omega)⟩
  · exact Or.inl (path 15 (by omega))
  · exact Or.inr ⟨H,h.pos,le_rfl,path 16 (by omega)⟩
  · exact Or.inr ⟨H,h.pos,le_rfl,path 17 (by omega)⟩
  exact Or.inr ⟨1,by omega,by omega,d⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

structure Triad (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β γ : ℤ) : Prop
    extends UpperCase w A C R S B M L e price Q 3 J where
  start : 0 < α
  ab : α < β
  bc : β < γ
  width : α ≤ (Q 2 : ℤ)-Q 1
  firstFork : ∀ u i, counts w C e u = 1 → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) α
  secondFork : ∀ u i, counts w C e u = 2 → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) β
  lastFork : ∀ u i, counts w C e u = cap w C S → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) γ
  firstRest : ∀ u i, counts w C e u = 1 → counts w C e i = 3 →
    Restored w (e (u+1)) (e (i+1)) ((Q 3 : ℤ)-β)
  secondRest : ∀ u i, counts w C e u = 2 → counts w C e i = 3 →
    Restored w (e (u+1)) (e (i+1)) ((Q 3 : ℤ)-α)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J : ℕ}
lemma Roof.triad (h : Roof w A C R S B M L e price Q 3 J i j c l)
    (o : Opening w A C c d t (e (i+1))) :
    Triad w A C R S B M L e price Q J (c-e i) (d-e i) l := by
  have := h.level
  have := depth_step o.first
  have := depth_step o.second
  have := h.high
  obtain ⟨a,_,one⟩ := h.realize (n := 1) (by omega) (by omega) 0
  obtain ⟨b,_,two⟩ := h.realize (n := 2) (by omega) (by omega) 0
  obtain ⟨x,p⟩ := h.positive (i := a) (by omega)
  obtain ⟨y,q⟩ := h.positive (i := b) (by omega)
  have first := h.startHigh h.tourW p o.second.piece (by omega) o.low o.high
  obtain ⟨z,next⟩ := h.best.oftenC.next t
  have left := o.first.next.later
  have second : ForkAt w C t z c d 0 :=
    ⟨⟨next,o.second.next.hit⟩,⟨o.first.next,h.tourW.out.hit⟩,le_rfl,
     by have := next.later; omega,by omega,by intro i lo hi; omega,
     by rw [add_zero,o.high],by rw [add_zero,o.low]⟩
  have dep : depth w C y (e (b+1)) = 2 := (tour_tally q).symm.trans two
  have mid := fifthFork h.best.toBestPair h.tourW q o o.first.piece (by omega)
    o.same second (by have := o.second.internal; omega)
  rw [add_zero] at mid
  have old := h.sameRest h.tourW.out o o.second o.same
  obtain ⟨len1,cp1⟩ := h.appendSteps h.tourW p o.second (by omega) old
  obtain ⟨len2,cp2⟩ := h.appendSteps h.tourW q o.first (by omega) o.exactK
  have prior := h.tourW.out.later
  have := h.fullEntry h.tourW o.first o.exactK
  have := h.early d left.le o.first.piece (by omega)
  have := h.labelSize (h.atCount one (by omega))
  have := h.labelSize (h.atCount two (by omega))
  have := h.labelSize h.chosen
  have := o.same.1
  rw [show e (i+1)-t+(d-c) = (Q 3 : ℤ)-(d-e i) by omega] at cp1
  rw [show e (i+1)-d+(d-c) = (Q 3 : ℤ)-(c-e i) by omega] at cp2
  exact ⟨h.toUpperCase,by omega,by omega,by omega,by omega,
    fun _ _ => h.uniformFork first (by omega) one h.chosen,
    fun _ _ => h.uniformFork mid (by omega) two h.chosen,
    fun _ _ => h.uniformFork h.split (by omega) h.maximal h.chosen,
    fun _ _ => h.uniformRest cp1 (by omega) (by omega) one h.chosen,
    fun _ _ => h.uniformRest cp2 (by omega) (by omega) two h.chosen⟩

theorem UpperCase.triad (h : UpperCase w A C R S B M L e price Q 3 J) :
    ∃ α β γ, Triad w A C R S B M L e price Q J α β γ := by
  obtain ⟨_,_,_,_,_,_,_,v,o⟩ := h.hasOpening le_rfl 0
  exact ⟨_,_,_,v.triad o⟩
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
def RangeAt (w : Line) (C : Marker) (S : Row) (e : ℕ → ℤ) (H Y : ℕ) : Prop :=
  ∀ i, spanLabel e i = Y → counts w C e i ≤ H ∨ counts w C e i = cap w C S
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a u t H J : ℕ}
lemma Interior.rangeAt (h : Interior w A C R S B M L e price Q H J)
    (live : Often (spanLabel e) y (t+1)) (gap : 2 ≤ t)
    (top : y 0 = Q (cap w C S)) (next : y 1 = Q H)
    (small : ∀ i, 0 < i → i < t → Below Q H J (y i)) :
    RangeAt w C S e H (y t) := by
  intro i eq
  rcases le_or_gt (counts w C e i) H with le|gt
  · exact Or.inl le
  exact Or.inr (h.wordValley live (a := 0) (b := t) gap (by omega)
    top next small gt (h.count_bound _) (eq.symm.trans (h.names _ (h.pos.trans gt))))
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma classify (scope : RangeAt w C S e 3 (spanLabel e u)) (pos : 0 < counts w C e u)
    (win : counts w C e i = 3)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s) :
    (counts w C e u = 1 ∧ s = α) ∨ (counts w C e u = 2 ∧ s = β) ∨
      (counts w C e u = cap w C S ∧ s = γ) := by
  have range := scope u rfl
  have ne := h.count_diff pos (i := u) (j := i) (by omega) (h.literal.different fo)
  rcases (show counts w C e u = 1 ∨ counts w C e u = 2 ∨
      counts w C e u = cap w C S by omega) with one|two|top
  · exact Or.inl ⟨one,forkUnique fo (h.firstFork _ _ one win)⟩
  · exact Or.inr (Or.inl ⟨two,forkUnique fo (h.secondFork _ _ two win)⟩)
  exact Or.inr (Or.inr ⟨top,forkUnique fo (h.lastFork _ _ top win)⟩)
lemma aboveLow (scope : RangeAt w C S e 3 (spanLabel e u)) (pos : 0 < counts w C e u)
    (small : counts w C e j = 1 ∨ counts w C e j = 2)
    (fo : ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s) :
    counts w C e u = 1 ∧ counts w C e j = 2 ∧ s = α := by
  obtain ⟨a,_,win⟩ := h.head 0
  have ne := h.count_diff pos (i := u) (j := j) (by omega) (h.literal.different fo)
  have ok := h.winner win
  have := h.high
  have := h.ab
  have := h.bc
  rcases small with one|two
  · have := h.classify scope pos ok (forkChain fo (h.firstFork _ _ one ok))
    omega
  have := h.classify scope pos ok (forkChain fo (h.secondFork _ _ two ok))
  omega
lemma noJSource (scope : RangeAt w C S e 3 (spanLabel e u))
    (self : spanLabel e a = J) (small : counts w C e j = 1 ∨ counts w C e j = 2)
    (fo : ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have zero := h.isSelf h.peak self
  have lt : counts w C e a < counts w C e j := by omega
  have := h.restShort lt cp.copy
  have pos := h.settledTop.positiveChoice (i := u) (j := j) (by omega) (by omega) fo
  obtain ⟨_,two,lag⟩ := h.aboveLow scope pos small fo
  obtain ⟨r,_,one⟩ := h.realize (n := 1) (by omega) (by have := h.high; omega) 0
  have mid : counts w C e a < counts w C e r := by omega
  have := h.restShort mid (h.replaceLater cp lt mid).copy
  have := h.labelSize (h.atCount one (by omega))
  have := h.labelSize (h.atCount two (by omega))
  have := h.width
  omega
end Triad
end Alternating

namespace CurlingSix
open CurlingWords CurlingCycle
def mirror (N W J X Z : ℕ) : Seq := fun i =>
  if i = 0 then N else if i < 3 then W else six J W X Z 0 (i-3)

structure Mirror (N W J X Z : ℕ) : Prop where
  small : J < X
  low : J < Z
  first : X < W
  other : Z < W
  diff : X ≠ Z
  high : W < N
variable {N W J X Z i t q r : ℕ}
lemma shift : mirror N W J X Z (i+3) = six J W X Z 0 i := by
  rw [mirror,ite_eq_right (show i+3 ≠ 0 by omega),ite_eq_right (show ¬ i+3 < 3 by omega),
    Nat.add_sub_cancel]
lemma move (lo : 4 ≤ i) : mirror N W J X Z i = mirror N W J X Z (i+6) := by
  obtain ⟨a,rfl⟩ : ∃ a, i = a+3 := ⟨i-3,by omega⟩
  rw [show a+3+6 = a+6+3 by omega,shift,shift]
  exact repeats (by omega)
namespace Mirror
variable (h : Mirror N W J X Z)
include h
lemma below (pos : 0 < i) : mirror N W J X Z i < N := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  unfold mirror six
  split_ifs <;> omega
lemma encode (k : ℕ) :
    (fun u => if u = J then 4 else if u = W then 2 else if u = X then 1 else 3)
      (mirror N W J X Z (k+3)) = six 4 2 1 3 0 k := by
  obtain ⟨a,b,c,d,f,_⟩ := h
  rw [shift]
  have jw := a.trans c
  unfold six
  simp only
  split_ifs <;> omega
lemma window (lo : 7 ≤ t) (hi : t ≤ 21) (u : Test (mirror N W J X Z) t q r) :
    q = 6 ∧ 21 ≤ t+r := by
  have := u.fits
  have := u.long
  have := u.tag
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq : N = mirror N W J X Z (0+q) := u.copies 0 (by omega) (by omega)
    exact (h.below (by omega : 0 < 0+q)).ne' eq
  have v : Test (six 4 2 1 3 0) (t-3) q r := by
    refine ⟨u.tag,u.long,by omega,?_⟩
    intro k left right
    rw [← h.encode k,← h.encode (k+q),show k+q+3 = k+3+q by omega,
      u.copies (k+3) (by omega) (by omega)]
  have pat : Pattern 4 2 1 3 := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have := pat.window (by omega) v
  omega
end Mirror
end CurlingSix

namespace Alternating
open F1Rows F3Trace CurlingWords
def Minor (Q : Seq) (X : ℕ) : Prop := X = Q 1 ∨ X = Q 2
def Opposite (Q : Seq) (X Z : ℕ) : Prop :=
  (X = Q 1 ∧ Z = Q 2) ∨ (X = Q 2 ∧ Z = Q 1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J : ℕ}
lemma Opposite.swap (v : Opposite Q X Z) : Opposite Q Z X :=
  v.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
lemma Opposite.minor (v : Opposite Q X Z) : Minor Q X :=
  v.imp And.left And.left
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma minorCount (v : Minor Q (spanLabel e i)) : counts w C e i = 1 ∨ counts w C e i = 2 := by
  have := h.high
  rcases v with one|two
  · exact Or.inl (h.identifies (by omega) (by omega) one)
  exact Or.inr (h.identifies (by omega) (by omega) two)
lemma minorShort (v : Minor Q X) : X < Q 3 := by
  rcases v with rfl|rfl <;> exact h.order (by omega) (by omega) h.valid
lemma repeatAfter (v : Routine w A e price y B (t+2))
    (scope : RangeAt w C S e 3 (y (t+2)))
    (win : y t = Q 3) (low : Minor Q (y (t+1))) : y (t+2) = Q 3 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := d.copies h.literal (k := t) (by omega) (by omega)
    exact (h.minorShort low).ne (eq.symm.trans win)
  have back : a+(t+2)-1 = a+(t+1) := by omega
  have small := h.minorCount (i := a+(t+2)-1) (by rwa [back,d.agree _ (by omega)])
  have rise := h.partial_target d.win (by omega)
  have gate : RangeAt w C S e 3 (spanLabel e (a+(t+2))) := by rwa [d.agree _ le_rfl]
  have := h.aboveLow gate (by omega) small d.win.fork
  omega
lemma lowTurn (v : Routine w A e price y B (t+3))
    (scope : RangeAt w C S e 3 (y (t+3)))
    (swap : Opposite Q (y t) Z) (one : y (t+1) = Q 3)
    (two : y (t+2) = Q 3) : y (t+3) = Z := by
  have nw : y (t+3) ≠ Q 3 := by
    intro eq
    obtain ⟨a,_,g⟩ := v.live 0
    apply h.literal.noCube h.actual h.basic (a+(t+1)) 1 (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ((g (t+1) (by omega)).trans one).trans ((g (t+2) (by omega)).trans two).symm
    exact ((g (t+2) (by omega)).trans two).trans ((g (t+3) (by omega)).trans eq).symm
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v nw
  have u := h.localExit d rfl one two
  have win := h.winner u.two
  have cp := u.restore
  rw [h.labelSize u.two] at cp
  have lag : (Z = Q 2 ∧ s = β) ∨ (Z = Q 1 ∧ s = α) := by
    have := h.high
    rcases swap with ⟨x,z⟩|⟨x,z⟩
    · have old := h.identifies (n := 1) (by omega) (by omega) (u.begin_.trans x)
      have := cp.unique (h.firstRest _ _ old win)
      exact Or.inl ⟨z,by omega⟩
    have old := h.identifies (n := 2) (by omega) (by omega) (u.begin_.trans x)
    have := cp.unique (h.secondRest _ _ old win)
    exact Or.inr ⟨z,by omega⟩
  have := h.start
  have := h.ab
  have := h.bc
  have pos := h.settledTop.positiveChoice (i := a+t+3) (j := a+t+2)
    (by omega) (by omega) u.fork
  have gate : RangeAt w C S e 3 (spanLabel e (a+t+3)) := by rwa [u.next]
  have data := h.classify gate pos win u.fork
  rw [← u.next]
  rcases lag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact h.atCount (by omega) (by omega)
end Triad
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J q r : ℕ}
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma pattern (v : Opposite Q X Z) : Mirror (Q (cap w C S)) (Q 3) J X Z := by
  have one := h.shorterJ (i := 1) (by omega) (by have := h.high; omega)
  have two := h.shorterJ (i := 2) (by omega) (by have := h.high; omega)
  have lt := h.order (i := 1) (j := 2) (by omega) (by omega) (by have := h.high; omega)
  refine ⟨?_,?_,h.minorShort v.minor,h.minorShort v.swap.minor,?_,h.order h.pos h.high le_rfl⟩
  all_goals rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
lemma mirrorScope (v : Opposite Q X Z) (lo : 7 ≤ t)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (live : Often (spanLabel e) y (t+1)) :
    RangeAt w C S e 3 (y t) := by
  refine h.rangeAt live (by omega) (pre 0 (by omega)) (pre 1 (by omega)) ?_
  intro i left right
  rw [pre _ right]
  have win : Below Q 3 J (Q 3) := Or.inr ⟨3,by omega,le_rfl,rfl⟩
  have low (R : ℕ) (z : Minor Q R) : Below Q 3 J R := by
    rcases z with rfl|rfl
    · exact Or.inr ⟨1,by omega,by omega,rfl⟩
    exact Or.inr ⟨2,by omega,by omega,rfl⟩
  rw [mirror,ite_eq_right left.ne']
  split
  · exact win
  unfold six
  split_ifs
  · exact Or.inl rfl
  · exact low Z v.swap.minor
  · exact low X v.minor
  exact win
lemma mirrorLocal (v : Opposite Q X Z) (lo : 7 ≤ t) (hi : t ≤ 21)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (scope : RangeAt w C S e 3 (y t))
    (d : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := d.positive
  have test := d.test h.literal (by omega)
  have obs : CurlingCycle.Test (mirror (Q (cap w C S)) (Q 3) J X Z) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k left right
    rw [← pre k (by omega),← pre (k+q) right]
    exact test.copies k left right
  obtain ⟨rfl,bound⟩ := (h.pattern v).window lo hi obs
  have := d.tag
  by_cases part : r = 1
  · subst r
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
    · have self : spanLabel e (a+3) = J := (d.agree 3 (by omega)).trans (pre 3 (by omega))
      have cmp : spanLabel e (a+15) = Z := (d.agree 15 (by omega)).trans (pre 15 (by omega))
      have sm := h.minorCount (i := a+15) (by rw [cmp]; exact v.swap.minor)
      have zero := h.isSelf h.peak self
      have gt := h.partial_many d.win (by omega) (by
        rw [show a+20-6+1 = a+15 by omega]
        omega)
      rw [show a+20+1-3*6 = a+3 by omega] at gt
      omega
    apply h.settledTop.noLater d.win (by omega)
    rw [show a+21-6+1 = a+16 by omega,d.agree _ (by omega),pre _ (by omega)]
    rfl
  have zero : r = 0 := by omega
  subst r
  have : t = 21 := by omega
  subst t
  have cmp : spanLabel e (a+15) = Z := (d.agree 15 (by omega)).trans (pre 15 (by omega))
  have self : spanLabel e (a+3) = J := (d.agree 3 (by omega)).trans (pre 3 (by omega))
  have sm := h.minorCount (i := a+15) (by rw [cmp]; exact v.swap.minor)
  have fo := d.win.fork
  have cp := d.sourceC h.actual h.basic rfl (by omega)
  rw [show a+21-6 = a+15 by omega] at fo cp
  exact h.noJSource (u := a+21) (by rwa [d.agree _ le_rfl]) self sm fo cp
end Triad
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSix
lemma mirrorLate {N W J X Z i : ℕ} (four : 4 ≤ i) :
    mirror N W J X Z i = if i % 6 = 0 then X else if i % 6 = 3 then Z else W := by
  unfold mirror six
  split_ifs <;> omega
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J q r : ℕ}
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma mirrorStep (v : Opposite Q X Z) (lo : 7 ≤ t)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (scope : RangeAt w C S e 3 (y t)) (u : Routine w A e price y B t) :
    y t = mirror (Q (cap w C S)) (Q 3) J X Z t := by
  have one (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i % 6 = 0) : y i = X := by
    rw [pre _ hi,mirrorLate le,ite_eq_left r]
  have two (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i % 6 = 3) : y i = Z := by
    rw [pre _ hi,mirrorLate le,ite_eq_right (show i % 6 ≠ 0 by omega),ite_eq_left r]
  have win (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i % 3 ≠ 0) : y i = Q 3 := by
    rw [pre _ hi,mirrorLate le,ite_eq_right (show i % 6 ≠ 0 by omega),
      ite_eq_right (show i % 6 ≠ 3 by omega)]
  have small (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i % 3 = 0) : Minor Q (y i) := by
    rcases (show i % 6 = 0 ∨ i % 6 = 3 by omega) with a|a
    · rw [one i le hi a]
      exact v.minor
    rw [two i le hi a]
    exact v.swap.minor
  rw [mirrorLate (by omega : 4 ≤ t)]
  obtain ⟨k,rfl⟩ : ∃ k, t = k+3 := ⟨t-3,by omega⟩
  split_ifs with x z
  · refine h.lowTurn (t := k) u scope ?_ (win _ (by omega) (by omega) (by omega))
      (win _ (by omega) (by omega) (by omega))
    rw [two k (by omega) (by omega) (by omega)]
    exact v.swap
  · refine h.lowTurn (t := k) u scope ?_ (win _ (by omega) (by omega) (by omega))
      (win _ (by omega) (by omega) (by omega))
    rw [one k (by omega) (by omega) (by omega)]
    exact v
  rcases (show (k+3) % 3 = 1 ∨ (k+3) % 3 = 2 by omega) with r|r
  · exact h.repeatAfter (t := k+1) u scope (win _ (by omega) (by omega) (by omega))
      (small _ (by omega) (by omega) (by omega))
  exact h.settledTop.nextW (t := k+1) u
    (h.minorShort (small _ (by omega) (by omega) (by omega))).ne
    (win _ (by omega) (by omega) (by omega))
lemma mirrorBan (v : Opposite Q X Z)
    (start : Often (spanLabel e) (mirror (Q (cap w C S)) (Q 3) J X Z) 7) : False := by
  obtain ⟨b,live,agree,cheap⟩ := start.walk h.finite price (k := 22) (by omega)
  have path : ∀ t, t < 22 → b t = mirror (Q (cap w C S)) (Q 3) J X Z t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hi
      by_cases small : t < 7
      · exact agree _ small
      have pre : ∀ k, k < t → b k = mirror (Q (cap w C S)) (Q 3) J X Z k :=
        fun k lt => ih k lt (by omega)
      have scope := h.mirrorScope v (by omega) pre (live.shortenWord (by omega))
      have local_ : Routine w A e price b B t :=
        ⟨live.shortenWord (by omega),cheap _ (by omega) hi,
          fun {_ _ _ _ _ _ _ _} d => h.mirrorLocal v (by omega) (by omega) pre scope d⟩
      exact h.mirrorStep v (by omega) pre scope local_
  obtain ⟨a,_,copy⟩ := live.change path 0
  apply h.literal.noCube h.actual h.basic (a+4) 6 (by omega)
  intro k hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  exact CurlingSix.move (by omega)
end Triad
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ : ℤ} {e : ℕ → ℤ} {price Q : Seq} {H J : ℕ}

theorem Triad.impossible (h : Triad w A C R S B M L e price Q J α β γ) : False := by
  have := h.room
  obtain ⟨b,s,z,pos,small,_,live,last,pre⟩ :=
    h.egressWord (k := 4) (by omega) (by omega)
  have ex : ∃ Z, Opposite Q (Q b) Z := by
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
    · exact ⟨Q 2,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨Q 1,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨Z,other⟩ := ex
  apply h.mirrorBan other
  apply (live.shift (i := 12) (k := 7) (by omega)).change
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pre 12 (by omega)
  · exact pre 13 (by omega)
  · exact pre 14 (by omega)
  · exact pre 15 (by omega)
  · exact pre 16 (by omega)
  · exact pre 17 (by omega)
  exact last

theorem UpperCase.impossible (h : UpperCase w A C R S B M L e price Q H J) : False := by
  rcases h.small with two|rfl
  · exact h.notTwo two
  obtain ⟨_,_,_,v⟩ := h.triad
  exact v.impossible
end Alternating

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (price Q : ℕ → ℕ) (h j : ℕ),
    Alternating.UpperCaseSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q h j → False := by
  intro w B M a k c l x y u v L e price Q r j high
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  exact ((Alternating.UpperCase.iff_spec w A C R S B M L e price Q r j).mpr high).impossible

end OMA.CurlingR3H2R1H2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354084 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H2 := by
  exact OMA.CurlingR3H2R1H2.conclude
