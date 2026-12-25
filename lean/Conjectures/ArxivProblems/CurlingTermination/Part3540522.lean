import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540521
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354052, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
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
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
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
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

/- Restricting the labels above the first rise -/

lemma dearJump (d : FirstRise w C e B M z v m) (pay : FirstPay w C e B z t y)
    (l : t < z) : price w C e B v < price w C e B y := by
  by_contra! le
  obtain ⟨n,j,_,_,_,win,cmp,rfl,i,base,fork⟩ := pay.pay
  have last := h.in_last d.pay fork base le
  have late : LateSplit w C e (weight e i) (weight e n) := ⟨i,n,j,rfl,rfl,fork,last⟩
  have := h.lateFloor late fork win
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n q r t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sixOptions (g : Chosen w C e B x i 6) (lt : z < v)
    (one : x 1 = z) (four : x 4 = v) (five : x 5 = z)
    (d : F3Trace.Window w C e (i + 6) j p s f B q r) :
    Slot e (i + 6) q r 1 z z ∨ Slot e (i + 6) q r 0 v (x 0) := by
  have := d.pos
  by_cases first : q = 1
  · subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 4 = x 5 := (h.localFull g d).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) five)
  have test := h.chosenPaid g d (by omega)
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · right
      refine ⟨rfl,?_,?_⟩
      · rw [show i + 6 - 2 = i + 4 by omega,g.text _ (by decide),four]
      change weight e (i + 6 - 3 * 2) = x 0
      rw [show i + 6 - 3 * 2 = i + 0 by omega,g.text _ (by decide)]
    have bad : x 5 < x 1 := test.partialSource rfl (by decide)
    omega
  have bad : x 1 = x 4 := test.copies 1 (by omega) (by decide)
  omega

theorem sixRise (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a z v) (lo : a < v) :
    ∃ x, Often (weight e) x 7 ∧ x 0 = a ∧ x 1 = z ∧ x 2 = v ∧ x 3 = z ∧
      x 4 = v ∧ x 5 = z ∧ Selection w C e B 0 v a (x 6) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 7) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = z := c 1 (by decide)
  have h2 : x 2 = v := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.localBase d.row.toPreferred g3 (h.threeLocal g3 (by omega))
    (show x 1 ≠ x 2 by omega) (show z < x 2 by omega)
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.nextUp d g4 (h.fourLocal g4 (by omega)) (by decide) (show z < x 2 by omega) h3
  obtain ⟨u,_,g5⟩ := h.chooseWord (o.shortenWord (k := 6) (by decide)) (least 5 (by decide) (by decide)) 0
  have loc : LocalOnly w C e B (u + 5) := by
    intro _ _ _ _ q r win
    have := win.pos
    by_contra ne
    obtain ⟨rfl,rfl⟩ := h.fiveLong g5 (by omega) (by omega) win (by omega)
    have bad : x 4 < x 0 := (h.chosenPaid g5 win (by decide)).partialSource rfl (by decide)
    omega
  have h5 := h.localBase d.row.toPreferred g5 loc
    (show x 3 ≠ x 4 by omega) (show z < x 4 by omega)
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 6 (by decide) (by decide)) 0
  have ne : x 6 ≠ z := by
    rw [← h5]
    exact h.wordDouble g (by decide) (show x 5 ≤ x 4 by omega)
  have diff : x 6 ≠ v := fun eq => h.stopSix o (by omega) (by omega) (by omega) (by omega)
  have hit := h.byOther d.row.toPreferred g ne d.pick (fun _ _ _ _ _ _ w' =>
    h.sixOptions g d.lt h1 h4 h5 w')
  have sel := hit.resolve_left diff
  rw [h0] at sel
  exact ⟨x,o,h0,h1,h2,h3,h4,h5,sel⟩

theorem beforeLast (d : FirstRise w C e B M z m m)
    (p : Triple (weight e) a z m) (lt : a < z) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,i,sel,_⟩ := h.sixRise d p (lt.trans d.lt)
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := sel.hit
  change weight e (i - 3 * q) = a at src
  have small : weight e i < m := by
    refine lt_of_le_of_ne (d.row.top _) ?_
    intro eq
    exact (h.forkPrice win.fork).ne (congrArg (price w C e B) (cmp.trans eq.symm))
  rcases h.payment_rise (h.rise_pay d.pay) d.row.sample win cmp small with gt|⟨eq,_⟩
  · omega
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma middleChoice (d : FirstRise w C e B M z m m) (l : Present (weight e) a)
    (lo : z < a) (hi : a < m) :
    ∃ y, Triple (weight e) m z y ∧ Selection w C e B 0 m a y := by
  obtain ⟨x,word,_,_,_,_,four,five,sel⟩ := h.sixRise d (h.highTriple d l lo) hi
  have tr := word.triple (i := 4) (by decide)
  change Triple _ (x 4) (x 5) (x 6) at tr
  rw [four,five] at tr
  exact ⟨_,tr,sel⟩

theorem middlePay (d : FirstRise w C e B M z m m) (l : Present (weight e) a)
    (lo : z < a) (hi : a < m) :
    ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 0 ∧
      weight e (n - q) = m ∧ weight e (n - 3 * q) = a := by
  obtain ⟨_,_,n,g,_⟩ := h.middleChoice d l lo hi
  obtain ⟨j,p,s,f,q,win,cmp,src⟩ := g.hit
  exact ⟨n,j,p,s,f,q,win,cmp,src⟩
end Stream
end Isolated

namespace CurlingSlopes

structure Slopes (x : ℕ → ℕ) (m n : ℕ) : Prop where
  size : ∀ i, i < n → x i < m
  diff : ∀ i, i + 1 < n → x i ≠ x (i + 1)
  same : ∀ i j, i + 1 < n → j + 1 < n → x i < x (i + 1) → x j < x (j + 1) →
    x i = x j ∧ x (i + 1) = x (j + 1)
  back : ∀ i, i + 2 < n → x (i + 1) < x (i + 2) → x i = x (i + 2)
variable {x : ℕ → ℕ} {a b i j m n : ℕ}
namespace Slopes
variable (d : Slopes x m n)
include d
lemma descent (le : a ≤ b) (fit : b < n)
    (no : ∀ i, a ≤ i → i < b → ¬ x i < x (i + 1)) :
    x b + (b - a) ≤ x a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    omega
  | succ b ih =>
    by_cases eq : a = b + 1
    · subst a
      omega
    have := ih (by omega) (by omega) (fun i l hi => no i l (by omega))
    have := no b (by omega) (by omega)
    have := d.diff b fit
    omega
lemma next (room : a + m < n) :
    ∃ i, a ≤ i ∧ i < a + m ∧ x i < x (i + 1) ∧
      ∀ j, a ≤ j → j < i → ¬ x j < x (j + 1) := by
  classical
  have ex : ∃ i, a ≤ i ∧ i < a + m ∧ x i < x (i + 1) := by
    by_contra bad
    have := d.descent (a := a) (by omega) room (fun i l r p => bad ⟨i,l,r,p⟩)
    have := d.size a (by omega)
    omega
  obtain ⟨a0,fit,up⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,a0,fit,up,fun j l r p => Nat.find_min ex r ⟨l,by omega,p⟩⟩
lemma apart (ord : i < j) (fit : j + 1 < n)
    (left : x i < x (i + 1)) (right : x j < x (j + 1))
    (no : ∀ a, i + 1 ≤ a → a < j → ¬ x a < x (a + 1)) :
    j = i + 2 ∧ x i = x j ∧ x (i + 1) = x (j + 1) := by
  obtain ⟨u,v⟩ := d.same i j (by omega) fit left right
  refine ⟨?_,u,v⟩
  have hi : i + 1 < j := by
    by_contra! late
    rw [show j = i + 1 by omega] at u
    omega
  have eq := d.back (j - 1) (by omega) (by
    rw [show j - 1 + 1 = j by omega,show j - 1 + 2 = j + 1 by omega]
    exact right)
  rw [show j - 1 + 2 = j + 1 by omega] at eq
  have := d.descent (a := i + 1) (b := j - 1) (by omega) (by omega)
    (fun a l r => no a l (by omega))
  omega

theorem cube (room : 3 * m + 3 ≤ n) :
    ∃ i, i + 6 ≤ n ∧ ∀ r, r < 4 → x (i + r) = x (i + r + 2) := by
  obtain ⟨i,_,fi,a,_⟩ := d.next (a := 0) (by omega)
  obtain ⟨j,lj,fj,b,ab⟩ := d.next (a := i + 1) (by omega)
  obtain ⟨k,lk,fk,c,bc⟩ := d.next (a := j + 1) (by omega)
  obtain ⟨u,v,w⟩ := d.apart lj (by omega) a b ab
  obtain ⟨g,h,l⟩ := d.apart lk (by omega) b c bc
  subst k
  subst j
  refine ⟨i,by omega,?_⟩
  intro r hr
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl|rfl
  · exact v
  · exact w
  · exact h
  exact l
end Slopes
end CurlingSlopes

namespace Isolated
open CurlingWords CurlingSlopes
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i j k m n t u v y z : ℕ}
def horizon (B M : ℤ) (m : ℕ) := (cutoff B M).toNat + 3 * m + 7
def StartRise (D : ℕ → ℕ) (m a b : ℕ) :=
  ∃ i n, NewEnd D i n ∧ D i = m ∧ D (i + 1) = a ∧ D (i + 2) = b ∧
    ∀ r, r ≤ n → D (i + 1 + r) < m

def StartRiseSpec (D : ℕ → ℕ) (m a b : ℕ) : Prop :=
  ∃ i n, NewEndSpec D i n ∧ D i = m ∧ D (i + 1) = a ∧ D (i + 2) = b ∧
    ∀ r, r ≤ n → D (i + 1 + r) < m

lemma StartRise.iff_spec (D : ℕ → ℕ) (m a b : ℕ) :
    StartRise D m a b ↔ StartRiseSpec D m a b := by
  unfold StartRise StartRiseSpec
  simp only [← NewEnd.iff_spec]

lemma startPair (row : BaseRow w C e B M z m) (word : Triple (weight e) m a b)
    (l : a < b) (r : b < m) : StartRise (weight e) m a b := by
  obtain ⟨i,_,i0,i1,i2⟩ := word 0
  refine ⟨i,1,⟨by decide,show weight e (i + 2) < weight e i by omega,?_,
    show weight e (i + 1) < weight e (i + 2) by omega,row.short _ (by decide)⟩,i0,i1,i2,?_⟩
  · intro j hj
    rw [show j = 0 by omega]
    exact ne_of_lt (show weight e (i + 1) < weight e (i + 2) by omega)
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact lt_of_eq_of_lt i1 (by omega)
  exact lt_of_eq_of_lt i2 r
lemma startThree (row : BaseRow w C e B M z m) (word : Four (weight e) m a b c)
    (low : a < m) (ne : a ≠ c) (l : b < c) (r : c < m) : StartRise (weight e) m a b := by
  obtain ⟨i,_,i0,i1,i2,i3⟩ := word 0
  refine ⟨i,2,⟨by decide,show weight e (i + 3) < weight e i by omega,?_,
    show weight e (i + 2) < weight e (i + 3) by omega,row.short _ (by decide)⟩,i0,i1,i2,?_⟩
  · intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact show weight e (i + 1) ≠ weight e (i + 3) by omega
    exact ne_of_lt (show weight e (i + 2) < weight e (i + 3) by omega)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
  · exact lt_of_eq_of_lt i1 low
  · exact lt_of_eq_of_lt i2 (by omega)
  exact lt_of_eq_of_lt i3 r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma startUnique (p : StartRise (weight e) m a b) (q : StartRise (weight e) m t y) :
    a = t ∧ b = y := by
  obtain ⟨i,n,d,top,left,right,lo⟩ := p
  obtain ⟨j,k,g,high,u,v,l⟩ := q
  have := d.pos
  have := g.pos
  have cp := h.sameNew d g (by rw [high]; exact lo) (by rw [top]; exact l)
  exact ⟨left.symm.trans ((cp 0 (by omega) (by omega)).trans u),
    right.symm.trans ((cp 1 (by omega) (by omega)).trans v)⟩
lemma farHead (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (end_ : x n = m) (low : ∀ r, r < n → x r < m)
    (fit : k + 2 < n) (long : (cutoff B M).toNat < n - k + 1) :
    Four (weight e) m (x k) (x (k + 1)) (x (k + 2)) := by
  have rest := word.shift (i := k) (k := n - k + 1) (by omega)
  obtain ⟨i,_,cp⟩ := rest 0
  have seen : Seen (weight e) i (n - k + 1) := rest.change (fun j l => (cp j l).symm)
  have hit : weight e (i + (n - k)) = m := by
    rw [cp _ (by omega)]
    change x (k + (n - k)) = m
    rw [show k + (n - k) = n by omega,end_]
  have below (j : ℕ) (l : j < n - k) : weight e (i + j) < weight e (i + (n - k)) := by
    rw [hit,cp _ (by omega)]
    exact low _ (by omega)
  obtain ⟨a,hi,copy⟩ := h.afterLarge seen below (Or.inl long)
  have top := le_antisymm (row.top _) (hit.ge.trans hi)
  intro T
  obtain ⟨u,late,g⟩ := row.short a (by decide : 4 ≤ 4) T
  exact ⟨u,late,(g 0 (by decide)).trans top,
    (g 1 (by decide)).trans ((copy 0 (by omega)).trans (cp _ (by omega))),
    (g 2 (by decide)).trans ((copy 1 (by omega)).trans (cp _ (by omega))),
    (g 3 (by decide)).trans ((copy 2 (by omega)).trans (cp _ (by omega)))⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingSlopes
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
lemma fourStart {D : ℕ → ℕ} (p : Four D m a b z) : Triple D m a b := by
  intro N
  obtain ⟨i,l,one,two,three,_⟩ := p N
  exact ⟨i,l,one,two,three⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma slopeBound (row : BaseRow w C e B M z m)
    (word : Often (weight e) x (n + 1)) (end_ : x n = m)
    (low : ∀ r, r < n → x r < m) : n < horizon B M m := by
  unfold horizon
  by_contra! big
  let len := 3 * m + 3
  have fit : len + 2 < n := by dsimp [len]; omega
  have head (i : ℕ) (l : i < len) := h.farHead row word end_ low (k := i)
    (by omega) (by dsimp [len] at l; omega)
  have diff (i : ℕ) (l : i + 1 < len) : x i ≠ x (i + 1) := by
    intro eq
    obtain ⟨a,_,top,fst,snd,_⟩ := head i (by omega) 0
    have lt := h.ordered a 1 (by decide) (by
      intro r lr hr
      rw [show r = 1 by omega]
      exact fst.trans (eq.trans snd.symm))
    have := low i (by omega)
    omega
  have arc (i : ℕ) (l : i + 1 < len) (r : x i < x (i + 1)) :=
    startPair row (fourStart (head i (by omega))) r (low _ (by omega))
  have slopes : Slopes x m len := by
    refine ⟨fun i l => low i (by omega),diff,fun i j l r p q =>
      h.startUnique (arc i l p) (arc j r q),?_⟩
    intro i l r
    by_contra ne
    have first := startThree row (head i (by omega)) (low i (by omega))
      ne r (low _ (by omega))
    exact diff i (by omega) (h.startUnique first (arc (i + 1) l r)).1
  obtain ⟨i,room,eq⟩ := slopes.cube le_rfl
  have bad := h.wordOrder word i 2 (by decide) (by omega)
    (fun r _ hr => (eq r hr).trans (congrArg x (by omega)))
  exact bad.ne (eq 0 (by decide))

theorem untilMax (row : BaseRow w C e B M z m)
    (p : CurlingWords.Pair (weight e) a b) (l : a < m) (r : b < m) :
    ∃ i n, 2 ≤ n ∧ weight e i = a ∧ weight e (i + 1) = b ∧
      (∀ j, j < n → weight e (i + j) < m) ∧ weight e (i + n) = m ∧
      Seen (weight e) i (n + 1) := by
  let k := horizon B M m
  obtain ⟨N,steady⟩ := h.finite.settled (k + 1)
  obtain ⟨i,late,fst,snd⟩ := p N
  obtain ⟨j,hi,hit⟩ := row.maximum i
  have ex : ∃ n, weight e (i + n) = m := ⟨j - i,by rwa [show i + (j - i) = j by omega]⟩
  obtain ⟨n,last,first⟩ := leastIndex _ ex
  have low (t : ℕ) (lt : t < n) := lt_of_le_of_ne (row.top (i + t)) (first t lt)
  have len : 2 ≤ n := by
    by_contra bad
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · exact l.ne (fst.symm.trans last)
    exact r.ne (snd.symm.trans last)
  have short : n < k := by
    by_contra! long
    let u := i + (n - k)
    have stop : weight e (u + k) = m := by rwa [show u + k = i + n by dsimp [u]; omega]
    have before (t : ℕ) (lt : t < k) : weight e (u + t) < m := by
      rw [show u + t = i + (n - k + t) by dsimp [u]; omega]
      exact low _ (by omega)
    exact (lt_irrefl k) (h.slopeBound row (steady u (by dsimp [u]; omega)) stop before)
  exact ⟨i,n,len,fst,snd,low,last,(steady i late).shortenWord (by omega)⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n q t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordAbove (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (low : ∀ j, j < n → x j < x n) (hi : x n < m) :
    ∃ a, x n ≤ weight e a ∧ ∀ j, j ≤ n → weight e (a + 1 + j) = x j := by
  obtain ⟨u,hit⟩ := row.maxSeen
  obtain ⟨i,_,cp⟩ := word 0
  have seen : Seen (weight e) i (n + 1) := word.change (fun j l => (cp j l).symm)
  have small (j : ℕ) (l : j < n) : weight e (i + j) < weight e (i + n) := by
    rw [cp _ (by omega),cp _ (by omega)]
    exact low j l
  obtain ⟨a,large,g⟩ := h.afterLarge seen small (Or.inr ⟨u,by rw [cp n (by omega),hit]; exact hi⟩)
  exact ⟨a,(cp n (by omega)).ge.trans large,fun j l => (g j l).trans (cp j (by omega))⟩
lemma overDouble (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (len : 2 ≤ n) (same : x 0 = x 1)
    (low : ∀ j, j < n → x j < x n) (hi : x n < m) : False := by
  obtain ⟨a,large,g⟩ := h.wordAbove row word low hi
  have bad := h.ordered a 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega]
    exact (g 0 (by omega)).trans (same.trans (g 1 (by omega)).symm))
  exact (low 0 (by omega)).not_ge (large.trans (bad.le.trans (g 0 (by omega)).le))
lemma crossesDouble (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (fit : i + 2 ≤ n) (same : x i = x (i + 1)) (low : ∀ j, i ≤ j → j < n → x j < x n) :
    x n = m := by
  obtain ⟨a,_,cp⟩ := word 0
  have le := (cp n (by omega)).ge.trans (row.top _)
  refine le_antisymm le (le_of_not_gt fun hi => ?_)
  have rest := word.shift (i := i) (k := n - i + 1) (by omega)
  apply h.overDouble row rest (by omega) same
  · intro j l
    rw [show i + (n - i) = n by omega]
    exact low _ (by omega) (by omega)
  rwa [show i + (n - i) = n by omega]
lemma keyNeLast (d : FirstRise w C e B M z m m) (key : Key w C e B z b m) : False := by
  obtain ⟨i,g,hit⟩ := key
  obtain ⟨a,j,fork⟩ := g.existsFork
  obtain ⟨p,s,f,q,r,win⟩ := g.offer a j fork
  obtain ⟨rfl,cmp,_⟩ := g.only _ _ _ _ _ _ win
  exact h.fullApart (by rw [cmp,hit]; exact d.pick.late) win

theorem regularLast (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ Four (weight e) a z z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular d.row.toPreferred reg.1.2 reg.2
  obtain ⟨i,_,_,i1,i2,i3⟩ := word 0
  refine ⟨b,⟨by rw [← i3]; exact d.row.present _,?_⟩,word,key⟩
  obtain ⟨j,g,hit⟩ := key
  rcases lt_or_gt_of_ne (show b ≠ z by rw [← hit]; exact g.high) with lt|gt
  · exact lt
  exfalso
  have top := h.crossesDouble d.row (d.row.short i (by decide : 3 + 1 ≤ 4))
    (i := 1) (by decide) (i1.trans i2.symm) (by
      intro r l u
      rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
      · exact lt_of_eq_of_lt i1 (lt_of_lt_of_eq gt i3.symm)
      exact lt_of_eq_of_lt i2 (lt_of_lt_of_eq gt i3.symm))
  exact h.keyNeLast d ⟨j,g,hit.trans (i3.symm.trans top)⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}

structure DoubleExit (D : ℕ → ℕ) (z m i n : ℕ) : Prop where
  len : 2 ≤ n
  small : ∀ j, j < n → D (i + j) ≤ z
  top : D (i + n) = m
  seen : Seen D i (n + 1)
  skip : Skipped D m i n
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem doubleExit (row : BaseRow w C e B M z m) (gt : z < m)
    (p : CurlingWords.Pair (weight e) z z) :
    ∃ i n, DoubleExit (weight e) z m i n := by
  obtain ⟨i,n,len,left,right,low,top,seen⟩ := h.untilMax row p gt gt
  refine ⟨i,n,len,?_,top,seen,low,top.ge,?_⟩
  · intro j l
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_contra! high
      have fit : 2 ≤ j := by
        by_contra bad
        rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
        · exact high.ne' left
        exact high.ne' right
      exact h.overDouble row (Often.shortenWord seen (k := j + 1) (by omega)) fit (left.trans right.symm)
        (fun r lr => (ih r lr (by omega)).trans_lt high) (low j l)
  intro a hi cp
  have bad := h.ordered a 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega]
    exact ((cp 0 (by omega)).trans left).trans ((cp 1 (by omega)).trans right).symm)
  have fst : weight e (a + 1) = z := (cp 0 (by omega)).trans left
  omega
lemma retainMiddle (row : BaseRow w C e B M z m)
    (d : DoubleExit (weight e) z m i n) (p : Four (weight e) t a z m)
    (lt : t < m) (lo : z < a) (hi : a < m) : Four (weight e) m t a z := by
  obtain ⟨j,_,j0,j1,j2,j3⟩ := p 0
  have seen := row.short j (by decide : 3 + 1 ≤ 4)
  have len := d.len
  have mid := d.small (n - 2) (by omega)
  obtain ⟨u,atM⟩ := row.maxSeen
  have skip := d.skip
  rw [← atM] at skip
  by_contra bad
  have other : Skipped (weight e) (weight e u) j 3 := by
    rw [atM]
    refine ⟨?_,j3.ge,?_⟩
    · intro r l
      rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
      · exact lt_of_eq_of_lt j0 lt
      · exact lt_of_eq_of_lt j1 hi
      exact lt_of_eq_of_lt j2 (lo.trans hi)
    intro b big cp
    apply bad
    intro N
    obtain ⟨c,late,txt⟩ := row.short b (by decide : 4 ≤ 4) N
    exact ⟨c,late,(txt 0 (by decide)).trans (le_antisymm (row.top b) big),
      (txt 1 (by decide)).trans ((cp 0 (by decide)).trans j0),
      (txt 2 (by decide)).trans ((cp 1 (by decide)).trans j1),
      (txt 3 (by decide)).trans ((cp 2 (by decide)).trans j2)⟩
  rcases le_total 3 n with l|r
  · have eq := h.chain skip other d.seen seen l 1 (by decide)
    rw [show n - 3 + 1 = n - 2 by omega,j1] at eq
    omega
  have eq := h.chain other skip seen d.seen r (n - 2) (by omega)
  rw [show 3 - n + (n - 2) = 1 by omega,j1] at eq
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t u y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma jumpLow (d : FirstRise w C e B M z m m) (irr : Irr (weight e) z t)
    (f : Follower (weight e) (price w C e B) t y) (p : FirstPay w C e B z t y)
    (lt : y < z) : JumpTo w C e B z t y := by
  have up := (h.first_le p).2.1
  have tr := threeOften (h.increasingPair d.row.toPreferred f.seen up)
  exact ⟨irr,f,p,up,⟨tr.present (i := 1) (by decide),lt⟩,tr.pair (i := 1) (by decide)⟩
lemma afterKey (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a)
    (word : Four (weight e) a z z b) (irr : Irr (weight e) z b) :
    ∃ u, JumpTo w C e B z b u := by
  obtain ⟨u,f,start⟩ := h.firstFollower d.row.toPreferred irr.1.1
  rcases start with rfl|p
  · exact False.elim (irr.2 f.seen)
  refine ⟨u,h.jumpLow d irr f p ?_⟩
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with lt|gt
  · exact lt
  obtain ⟨j,_,j0,j1,j2,j3⟩ := word 0
  obtain ⟨x,o,c,cheap⟩ := Often.extend (d.row.short j (by decide : 4 ≤ 4))
    h.finite (price w C e B)
  have h0 : x 0 = a := (c 0 (by decide)).trans j0
  have h1 : x 1 = z := (c 1 (by decide)).trans j1
  have h2 : x 2 = z := (c 2 (by decide)).trans j2
  have h3 : x 3 = b := (c 3 (by decide)).trans j3
  have := reg.1.2
  have lo := irr.1.2
  obtain ⟨_,_,g'⟩ := h.chooseWord o cheap 0
  have loc := h.fourLocal g' (by omega)
  have h4 := h.repeatFollower f p g' o (by decide) h3
    (fun _ _ _ _ _ _ win => h.onlyClip g' loc (show x 2 ≠ x 3 by omega) win)
  have eq := h.crossesDouble d.row o (i := 1) (by decide) (h1.trans h2.symm) (by
    intro r l hi
    rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
    · omega
    · omega
    omega)
  have top : u = m := h4.symm.trans eq
  exact False.elim (h.noEarlyPay p lo (by rw [top]; exact d.pick.late))
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma afterDouble (v : Preferred w C e z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (fit : 3 ≤ n)
    (one : x (n - 2) = z) (two : x (n - 1) = z) :
    Key w C e B z (x (n - 3)) (x n) := by
  have high : weight e (a + n) ≠ z := by
    intro bad
    have ban := h.noThree (z := z) (a + (n - 2)) ((g.text _ (by omega)).trans one)
      (by rw [show a + (n - 2) + 1 = a + (n - 1) by omega,g.text _ (by omega),two])
    exact ban (by rw [show a + (n - 2) + 2 = a + n by omega,bad])
  refine ⟨a + n,⟨high,v.sample,g.offers,?_,h.preferredFork v high⟩,g.text _ le_rfl⟩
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
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b : ℕ}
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
lemma min_first (v : Preferred w C e z) (t : weight e k = z)
    (x : Passage w A C e f k a g) (offer : Offers w A f B b) (l : b ≤ a+1)
    (i : ℕ) : ¬ digitLess (letters w f i) (letters w f (a+1)) := by
  intro low
  obtain ⟨j,d⟩ := digit_fork (h.trace.step i) (h.trace.step (a+1)) low
  obtain ⟨p,s,u,q,r,win⟩ := offer _ l i j d
  have := h.min_internal v t x (by omega : a < a+1) (by have := x.pos; omega) win
  have := win.pos
  have := win.small
  omega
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
lemma gate_short (p : Gate w C f O) (s : SuffixAt w f O X k) :
    k < C.len + S.span := by
  obtain ⟨i,n,rfl,rfl,z⟩ := s.proof
  obtain ⟨t,x⟩ := h.at_gate p rfl
  by_contra! large
  have := h.cross_pos x
  have := x.2.1
  have atC := x.2.2.copy z.copy (by omega) (by omega)
  have := h.limit_letters s.ne z.copy
  have := h.layout.best.apart _ _ (h.trace.step n).start atC
  have := h.layout.best.right.pos
  exact s.ne (h.cross_same x (show InsideC w C f n _ from ⟨by omega,by omega,atC⟩))
lemma gate_size (p : Gate w C f O) : C.len + S.span ≤ O.1 := by
  obtain ⟨i,t,x,rfl⟩ := p
  change C.len + S.span ≤ f (i+1)-f i
  have := h.cross_pos x
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  omega
lemma gate_limit (p : Gate w C f O) (s : SuffixAt w f O X k) : k < O.1 :=
  (h.gate_short p s).trans_le (h.gate_size p)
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

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}

structure BreakAt (X Y : ℤ × Line) (j : ℤ) : Prop where
  nn : 0 ≤ j
  short : j < X.1
  long : j < Y.1
  low : X.2 j = 2
  high : Y.2 j = 3
  pre : ∀ k, 0 ≤ k → k < j → X.2 k = Y.2 k
namespace BreakAt
lemma less (v : BreakAt X Y j) : digitLess X Y :=
  ⟨j,v.nn,v.short,v.long,v.low,v.high,v.pre⟩
lemma unique (v : BreakAt X Y j) (r : BreakAt X Y k) : j = k := by
  have aux {s d : ℤ} (a : BreakAt X Y s) (b : BreakAt X Y d) : d ≤ s := by
    by_contra! lt
    have := b.pre _ a.nn lt
    rw [a.low,a.high] at this
    omega
  exact le_antisymm (aux r v) (aux v r)
lemma chain (v : BreakAt X Y j) (r : BreakAt Y Z k) : j ≠ k ∧ BreakAt X Z (min j k) := by
  have ne : j ≠ k := by
    rintro rfl
    exact (by decide : (3:ℤ) ≠ 2) (v.high.symm.trans r.low)
  refine ⟨ne,le_min v.nn r.nn,lt_of_le_of_lt (min_le_left ..) v.short,
    lt_of_le_of_lt (min_le_right ..) r.long,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,v.low]
    rw [min_eq_right l.le,v.pre _ r.nn l,r.low]
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,←r.pre _ v.nn l,v.high]
    rw [min_eq_right l.le,r.high]
  intro i l r'
  exact (v.pre i l (lt_min_iff.mp r').1).trans (r.pre i l (lt_min_iff.mp r').2)
lemma ofFork {a b c d : ℤ} (v : ForkAt w A a b c d j) :
    BreakAt (literalStep w c d) (literalStep w a b) j := by
  have := v.nn
  have := v.bound
  have := v.before
  refine ⟨v.nn,by change j < d-c; omega,by change j < b-a; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [ite_eq_left (by omega),v.low]
  · rw [ite_eq_left (by omega),v.high]
  intro i l r
  rw [ite_eq_left (by omega),ite_eq_left (by omega),v.common _ l r]
lemma toFork {a b c d : ℤ} (v : BreakAt (literalStep w c d) (literalStep w a b) j)
    (x : ReturnTo w A c d) (y : ReturnTo w A a b) : ForkAt w A a b c d j := by
  obtain ⟨k,r⟩ := digit_fork x y v.less
  rwa [v.unique (ofFork r)]
end BreakAt
noncomputable def token (w : Line) (A C : Marker) (S : Row) (z i : ℕ) :=
  selfList w A C (countOf w A C S z) i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma end_gate (gate : Gate w C f O) (x : LastOn w A C S e i k) :
    O = literalStep w k (e (i+1)+S.span) := by
  obtain ⟨a,y⟩ := h.enter (k:=i+1) (by omega)
  have pos := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  rw [← h.gate_label gate y,letters,eq,pos]
lemma gate_edge (gate : Gate w C f O) (x : LastOn w A C S e i k)
    (pre : Block w w (e i) (e n) j)
    (past : e n+j < e (n+1)) (bound : e i+j < e (i+1))
    (edge : k ≤ e i+j) (lt : weight e i < weight e n) :
    ∃ r, e n+j < r ∧
      token w A C S (weight e n) (countOf w A C S (weight e i)-1) =
        literalStep w (e n+(k-e i)) r ∧ O = literalStep w k (e (i+1)+S.span) ∧
      Block w w k (e n+(k-e i)) (e i+j-k) := by
  obtain ⟨_,r,b,eq⟩ := h.read_edge x pre past bound edge lt
  refine ⟨r,b,eq,h.end_gate gate x,?_⟩
  intro m l t
  have := x.start
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have cp := pre (k-e i+m) (by omega) (by omega)
  rwa [show e i+(k-e i+m) = k+m by omega,show e n+(k-e i+m) = e n+(k-e i)+m by omega] at cp
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
lemma break_lit {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = 2) (high : w (c+j) = 3) (pre : Block w w a c j) :
    BreakAt (literalStep w a b) (literalStep w c d) j := by
  refine ⟨nn,by change j < b-a; omega,by change j < d-c; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [ite_eq_left (by omega),low]
  · rw [ite_eq_left (by omega),high]
  intro i l r
  rw [ite_eq_left (by omega),ite_eq_left (by omega),pre _ l r]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma upper_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    ∃ d, BreakAt O (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1)) d ∧
      SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-d) := by
  obtain ⟨k,x⟩ := h.last_on (n-q)
  refine ⟨_,?_,h.early_split gate v x⟩
  have := v.back
  have := v.next
  have := (v.clip.resolve_left (by omega)).2
  have hi := h.last_before x (j:=s) (by omega)
  obtain ⟨r,b,eq,g,cp⟩ := h.gate_edge gate x v.fork.common.flip
    v.fork.bound v.fork.before hi (h.higher v)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := v.fork.before
  rw [eq,g]
  refine break_lit (by omega) (by omega) (by omega) ?_ ?_ cp
  · rw [show k+(e (n-q)+s-k) = e (n-q)+s by omega,v.fork.low]
  rw [show e n+(k-e (n-q))+(e (n-q)+s-k) = e n+s by omega,v.fork.high]
lemma lower_split (gate : Gate w C f O) (v : Preferred w C e z)
    (tag : weight e i = t) (lt : t < z) (per : InitialList w A C S t z) :
    ∃ k, BreakAt (token w A C S z (countOf w A C S t-1)) O k := by
  subst t
  obtain ⟨n,j,p,fo⟩ := h.againstPreferred v lt.ne
  subst z
  obtain ⟨x,_,_,a,_,_,_,cp,_⟩ := h.back_edge lt per
  have l : x ≤ e i+j := by
    by_contra! bad
    have := cp j fo.nn (by omega)
    rw [fo.high,fo.low] at this
    omega
  obtain ⟨r,b,eq,g,s⟩ := h.gate_edge gate a fo.common fo.before fo.bound l lt
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := fo.bound
  rw [eq,g]
  refine ⟨e i+j-x,break_lit (by omega) (by omega) (by omega) ?_ ?_ s.flip⟩
  · rw [show e n+(x-e i)+(e i+j-x) = e n+j by omega,fo.low]
  rw [show x+(e i+j-x) = e i+j by omega,fo.high]
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {r : ℕ}
def viewed (n q r : ℕ) := n-q+min r (q-1)
def Amount (X Y : ℤ × Line) (s : ℤ) (r : ℕ) :=
  X.1-s+(if r = 0 then 0 else Y.1)

structure Charge (w : Line) (f : ℕ → ℤ) (l : ℤ) (X Y Z : ℤ × Line)
    (s : ℤ) (r : ℕ) : Prop where
  clip : (r = 0 ∧ l ≤ X.1-s) ∨ (r = 1 ∧ X.1-s < l)
  suffix : SuffixAt w f Z Y (Amount X Y s r)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma goodA : B ≤ f 0 := by
  have := h.good
  have := h.first
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  omega
lemma clip_rest (v : F3Trace.Window w A f n j p s u B q 1) :
    Restored w (f (n+1-3*q+1)) (f (viewed n q 1+1))
      (Amount (letters w f (n-q)) (letters w f (viewed n q 1)) s 1) := by
  have pos := v.pos
  have := v.fits
  have z := v.restore h.layout.actual h.goodA
  have last : min n (n-q+1+1) = viewed n q 1+1 := by unfold viewed; omega
  rw [show n+1+1-3*q = n+1-3*q+1 by omega,last] at z
  convert z using 1
  change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) =
    f (n+1-3*q+1) - (f n+s-3*p)
  have := v.back
  by_cases one : q = 1
  · rw [show viewed n q 1 = n-q by unfold viewed; omega,
      show n-q+1 = n by omega,show n+1-3*q+1 = n-q by omega]
    omega
  have := v.partialEnd rfl (by omega)
  rw [show viewed n q 1 = n-q+1 by unfold viewed; omega]
  rw [show n+2-3*q = n+1-3*q+1 by omega,show n-q+2 = n-q+1+1 by omega] at this
  omega
lemma charge (v : F3Trace.Window w A f n j p s u B q r) :
    Charge w f A.len (letters w f (n-q)) (letters w f (viewed n q r))
      (letters w f (n+r-3*q)) s r := by
  have := v.back
  have := v.next
  have := h.layout.best.left.pos
  have := v.fork.nn
  rcases v.clip with ⟨rfl,le⟩|⟨rfl,lt⟩
  · have r := v.completeFrom h.layout.actual h.goodA rfl (u:=n-3*q) (by have := v.fits; omega)
    rw [show viewed n q 0 = n-q by unfold viewed; omega]
    refine ⟨Or.inl ⟨rfl,?_⟩,h.letter_ne r (by omega),_,_,rfl,rfl,?_⟩
    · change A.len ≤ f (n-q+1)-f (n-q)-s
      omega
    change Restored _ _ _ (f (n-q+1)-f (n-q)-s+0)
    simpa only [add_zero] using r
  have r := h.clip_rest v
  have diff : letters w f (n+1-3*q) ≠ letters w f (viewed n q 1) := by
    apply h.letter_ne r
    change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) < _
    omega
  refine ⟨Or.inr ⟨rfl,?_⟩,diff,_,_,rfl,rfl,r⟩
  change f (n-q+1)-f (n-q)-s < A.len
  omega
end ATape
end Isolated

namespace CurlingDecisions
abbrev Tag := ℕ × ℕ × ℕ
def atRev (H : List ℕ) (i : ℕ) := H[i]?.getD 0
def ticket (H : List ℕ) (q r : ℕ) : Tag :=
  (r,atRev H (q-1-min r (q-1)),atRev H (3*q-1-r))
def matchesLag (H : List ℕ) (q k : ℕ) : Bool :=
  (List.range k).all fun i => atRev H i == atRev H (i+q)
def permitted (H : List ℕ) (T : List Tag) (q r : ℕ) : Bool :=
  decide (3*q ≤ H.length + r) && atRev H (q-1) == 0 &&
  matchesLag H q (2*q-1-r) && decide (ticket H q r ∈ T)
def canPay (H : List ℕ) (T : List Tag) : Bool :=
  (List.range ((H.length+1)/3)).any fun i => permitted H T (i+1) 0 || permitted H T (i+1) 1
def hasCube (H : List ℕ) : Bool :=
  (List.range (H.length/3)).any fun i => matchesLag H (i+1) (2*(i+1))
def cert (E F : List Tag) (V : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, H => hasCube H
  | k+1, H => hasCube H ||
    ((!canPay H F || decide (H ∈ V)) && cert E F V k (0::H) &&
      (!canPay H E || cert E F V k (2::H)))

structure Occurs (v : ℕ → ℕ) (H : List ℕ) : Prop where
  seek : ∀ i, i < H.length → atRev H i = v (H.length-1-i)

structure Receipt (v : ℕ → ℕ) (i q r : ℕ) : Prop where
  pos : 0 < q
  clip : r ≤ 1
  size : 3*q ≤ i+r
  cmp : v (i-q) = 0
  echo : ∀ a, i+1+r ≤ a+3*q → a+q < i → v a = v (a+q)
def code (v : ℕ → ℕ) (i q r : ℕ) : Tag :=
  (r,v (i-q+min r (q-1)),v (i+r-3*q))
def Legal (v : ℕ → ℕ) (i : ℕ) (T : List Tag) :=
  ∃ q r, Receipt v i q r ∧ code v i q r ∈ T
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l : ℕ} {E F : List Tag} {V : List (List ℕ)}
lemma Occurs.cons (a : Occurs v H) (e : v H.length = i) : Occurs v (i::H) := by
  constructor
  rintro (_|k) lt
  · exact e.symm
  simp only [List.length_cons] at lt ⊢
  rw [show H.length+1-1-(k+1) = H.length-1-k by omega]
  exact a.seek k (by omega)
lemma Occurs.cube (a : Occurs v H) (free : CurlingComb.NoCube v n) (le : H.length ≤ n) :
    hasCube H = false := by
  by_contra! b
  obtain ⟨k,hk,z⟩ := List.any_eq_true.mp (show hasCube H = true by cases u:hasCube H <;> simp_all)
  have := List.mem_range.mp hk
  apply free (H.length-3*(k+1)) (k+1) (by omega) (by omega)
  intro j lo hi
  have p := List.all_eq_true.mp z (H.length-1-j-(k+1)) (List.mem_range.mpr (by omega))
  have eq := eq_of_beq p
  rw [a.seek _ (by omega),a.seek _ (by omega),
    show H.length-1-(H.length-1-j-(k+1)) = j+(k+1) by omega,
    show H.length-1-(H.length-1-j-(k+1)+(k+1)) = j by omega] at eq
  exact eq.symm
lemma Occurs.payment (a : Occurs v H) (b : Legal v H.length F) : canPay H F = true := by
  obtain ⟨q,r,d,mem⟩ := b
  have := d.pos
  have := d.size
  have := d.clip
  have pay : permitted H F q r = true := by
    unfold permitted
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨d.size,?_⟩,?_⟩,?_⟩
    · rw [a.seek _ (by omega),show H.length-1-(q-1) = H.length-q by omega,d.cmp]
    · apply List.all_eq_true.mpr
      intro j lj
      have := List.mem_range.mp lj
      rw [beq_iff_eq,a.seek _ (by omega),a.seek _ (by omega)]
      have cp := d.echo (H.length-1-(j+q)) (by omega) (by omega)
      rw [show H.length-1-(j+q)+q = H.length-1-j by omega] at cp
      exact cp.symm
    unfold ticket
    rw [a.seek _ (by omega),a.seek _ (by omega),
      show H.length-1-(q-1-min r (q-1)) = H.length-q+min r (q-1) by omega,
      show H.length-1-(3*q-1-r) = H.length+r-3*q by omega]
    exact mem
  apply List.any_eq_true.mpr
  refine ⟨q-1,List.mem_range.mpr (by omega),?_⟩
  rw [show q-1+1 = q by omega,Bool.or_eq_true]
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
  · exact Or.inl pay
  exact Or.inr pay
end CurlingDecisions

namespace CurlingDecisions
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l k : ℕ} {E F : List Tag} {V : List (List ℕ)}
def EndsAs (v : ℕ → ℕ) (n : ℕ) (V : List (List ℕ)) :=
  ∃ H ∈ V, H.length = n ∧ Occurs v H

structure Route (v : ℕ → ℕ) (l n : ℕ) (E F : List Tag) : Prop where
  free : CurlingComb.NoCube v n
  lowHigh : ∀ i, l ≤ i → i < n → v i = 0 ∨ v i = 2 ∧ Legal v i E
  stop : Legal v n F
lemma Route.sound (r : Route v l n E F) (a : Occurs v H) (b : l ≤ H.length)
    (le : H.length ≤ n) (ok : cert E F V k H = true) : EndsAs v n V := by
  induction k generalizing H with
  | zero =>
    rw [cert,a.cube r.free le] at ok
    contradiction
  | succ k ih =>
    rw [cert,a.cube r.free le,Bool.false_or] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨stop,low⟩,high⟩ := ok
    rcases le.eq_or_lt with eq|lt
    · subst n
      rw [a.payment r.stop] at stop
      exact ⟨H,by simpa using stop,rfl,a⟩
    rcases r.lowHigh _ b lt with u|⟨u,w⟩
    · exact ih (a.cons u) (by simp; omega) (by simp; omega) low
    rw [a.payment w] at high
    exact ih (a.cons u) (by simp; omega) (by simp; omega) (by simpa using high)
lemma Route.first (r : Route v 1 n E F) (a : v 0 = 1) (pos : 0 < n)
    (ok : cert E F V k [1] = true) : EndsAs v n V := by
  apply r.sound (H:=[1]) _ le_rfl pos ok
  constructor
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  exact a.symm
abbrev CLO : Tag := (0,0,1)
abbrev CLJ : Tag := (0,0,2)
abbrev PLO : Tag := (1,0,1)
abbrev PLJ : Tag := (1,0,2)
abbrev PJO : Tag := (1,2,1)
abbrev PJL : Tag := (1,2,0)
abbrev smallA := [0,2,0,1]
abbrev longA := [2,0,2,0,1]
abbrev smallB := [0,0,2,0,0,1]
abbrev longB := [0,2,0,0,2,0,0,1]
set_option maxHeartbeats 1500000 in
lemma first_table :
    cert [PLO,PLJ,PJL] [PJO,PJL] [longA] 11 [1] = true ∧
    cert [PLO,PJL] [PJO,PJL,PLJ] [smallA] 11 [1] = true ∧
    cert [CLO,CLJ] [PJO,PJL] [longB] 13 [1] = true ∧
    cert [CLO] [PJO,PJL,CLJ] [smallB] 13 [1] = true := by
  decide +kernel
end CurlingDecisions

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def symbol (X O Y : ℤ × Line) (r : ℕ) :=
  if r = 0 then X else if r = 1 then O else Y
def settle (w : Line) (f : ℕ → ℤ) (l : ℤ) (X O Y : ℤ × Line) (s : ℤ) (b : Tag) :=
  Charge w f l X (symbol X O Y b.2.1) (symbol X O Y b.2.2) s b.1

structure Script (w : Line) (f : ℕ → ℤ) (X O Y : ℤ × Line) (a n : ℕ) (v : ℕ → ℕ) : Prop where
  start : v 0 = 1
  finish : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  read : ∀ i, i ≤ n → letters w f (a+i) = symbol X O Y (v i)

structure Supported (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (j k : ℤ)
    (v : ℕ → ℕ) (l n : ℕ) : Prop where
  pos : 0 < n
  first : v 0 = 1
  last : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  free : CurlingComb.NoCube v n
  high : ∀ i, l ≤ i → i < n → v i = 2 → j < k ∧
    ∃ q r, Receipt v i q r ∧ settle w f d X O Y j (code v i q r)
  stop : ∃ q r, Receipt v n q r ∧ settle w f d X O Y k (code v n q r)
lemma BreakAt.anti (v : BreakAt X Y j) (z : BreakAt Y X k) : False := by
  obtain ⟨_,b⟩ := v.chain z
  exact digit_ne b.less rfl
lemma Script.read0 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 0) :
    letters w f (a+i) = X := by rw [x.read _ l,eq]; rfl
lemma Script.read2 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 2) :
    letters w f (a+i) = Y := by rw [x.read _ l,eq]; rfl
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma script_free (x : Script w f X O Y a n v) : CurlingComb.NoCube v n := by
  intro u q pos le cp
  apply h.codingA.noCube h.layout.actual h.goodA (a+u) q pos
  intro i b
  rw [add_assoc,add_assoc a,x.read _ (by omega),x.read _ (by omega),cp _ (by omega) (by omega)]
lemma bill (ne : X ≠ Y) (x : Script w f X O Y a n v) (hi : i ≤ n)
    (z : F3Trace.Window w A f (a+i) d p s u B q r)
    (le : 3*q ≤ i+r) (eq : v (i-q) = 0) :
    Receipt v i q r ∧ settle w f A.len X O Y s (code v i q r) := by
  have := z.pos
  have := z.small
  have := h.charge z
  rw [show a+i-q = a+(i-q) by omega,x.read0 (by omega) eq,
    show viewed (a+i) q r = a+(i-q+min r (q-1)) by unfold viewed; omega,
    show a+i+r-3*q = a+(i+r-3*q) by omega,
    x.read _ (by omega),x.read _ (by omega)] at this
  refine ⟨⟨z.pos,z.small,le,eq,?_⟩,this⟩
  intro b fl fr
  have cp := (h.codingA.code _ _).mpr (z.matched (i:=a+b) (by omega) (by omega))
  rw [add_assoc a,x.read _ (by omega),x.read _ (by omega)] at cp
  have start : 0 < b := by omega
  rcases x.mid b start (by omega) with r0|r2 <;>
    rcases x.mid (b+q) (by omega) (by omega) with s0|s2 <;>
    first | omega | skip
  · rw [r0,s2] at cp
    change X = Y at cp
    exact False.elim (ne cp)
  · rw [r2,s0] at cp
    change Y = X at cp
    exact False.elim (ne cp.symm)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def Known (w : Line) (f : ℕ → ℤ) (X : ℤ × Line) := ∃ i, letters w f i = X
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma support (x : Script w f X O Y a n v) (z : Passage w A C e f c a n)
    (l0 : 0 < l) (le : l ≤ n)
    (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (offer : ∀ i, l ≤ i → i ≤ n → ∀ b d,
      ForkAt w A (f (a+i)) (f (a+i+1)) (f b) (f (b+1)) d →
      ∃ p s u q r, F3Trace.Window w A f (a+i) d p s u B q r ∧ 3*q ≤ i+r) :
    Supported w f A.len X O Y j k v l n := by
  obtain ⟨ne,cmp⟩ := lo.chain hi
  have diff := digit_ne cmp.less
  refine ⟨z.pos,x.start,x.finish,x.mid,h.script_free x,?_,?_⟩
  · intro i l1 i1 y
    have br : BreakAt (letters w f a) (letters w f (a+i)) j := by
      rw [h.gate_label gate z.start,x.read2 i1.le y]
      exact hi
    obtain ⟨p,s,u,q,r,d,le'⟩ := offer i l1 i1.le _ _ (br.toFork (h.trace.step _) (h.trace.step _))
    have act : BreakAt (letters w f (a+(i-q))) Y s := by
      rw [show a+(i-q) = a+i-q by have := d.small; omega,← x.read2 i1.le y]
      exact BreakAt.ofFork d.fork
    have := d.small
    have := d.pos
    have eq : v (i-q) = 0 := by
      refine (x.mid _ (by omega) (by omega)).resolve_right ?_
      intro two
      rw [x.read2 (by omega) two] at act
      exact digit_ne act.less rfl
    rw [x.read0 (by omega) eq] at act
    have := d.pay.shift
    have := act.unique cmp
    have eqs : s = j := by omega
    rw [eqs] at d
    exact ⟨by omega,q,r,h.bill diff x i1.le d le' eq⟩
  obtain ⟨b,t⟩ := hit
  have br : BreakAt (letters w f b) (letters w f (a+n)) k := by
    rw [t,h.gate_label gate z.stop]
    exact lo
  obtain ⟨p,s,u,q,r,d,le'⟩ := offer _ le le_rfl _ _ (br.toFork (h.trace.step _) (h.trace.step _))
  have := d.pos
  have := d.small
  have act : BreakAt (letters w f (a+(n-q))) O s := by
    rw [show a+(n-q) = a+n-q by omega,←h.gate_label gate z.stop]
    exact BreakAt.ofFork d.fork
  have eq : v (n-q) = 0 := by
    refine (x.mid _ (by omega) (by omega)).resolve_right ?_
    intro two
    rw [x.read2 (by omega) two] at act
    exact act.anti hi
  rw [x.read0 (by omega) eq] at act
  have := act.unique lo
  subst s
  exact ⟨q,r,h.bill diff x le_rfl d le' eq⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r l c : ℕ}
variable {E F : List Tag}
def covered (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (s : ℤ) (T : List Tag) :=
  ∀ b ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL], settle w f d X O Y s b → b ∈ T
namespace Supported
variable (a : Supported w f d X O Y j k v l n)
include a
lemma pay_tags (hi : i ≤ n) (z : Receipt v i q r)
    (p : settle w f d X O Y s (code v i q r)) :
    code v i q r ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL] := by
  have := z.size
  have := z.clip
  have := z.pos
  have sec := a.mid (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 0 ∨ v (i+r-3*q) = 1 ∨ v (i+r-3*q) = 2 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with eq|lt
    · exact Or.inr (Or.inl (by rw [eq,a.first]))
    have := a.mid _ lt (by omega)
    omega
  have ne : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
    fun eq => p.suffix.ne (congrArg (symbol X O Y) eq)
  have h0 : r = 0 → v (i-q+min r (q-1)) = 0 := by
    rintro rfl
    simpa using z.cmp
  simp only [CurlingDecisions.code,CLO,CLJ,PLO,PLJ,PJO,PJL,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  omega
lemma gives (hi : i ≤ n) (cov : covered w f d X O Y s F)
    (z : ∃ q r, Receipt v i q r ∧ settle w f d X O Y s (code v i q r)) :
    Legal v i F := by
  obtain ⟨q,r,t,p⟩ := z
  exact ⟨q,r,t,cov _ (a.pay_tags hi t p) p⟩
lemma route (e : covered w f d X O Y j E) (t : covered w f d X O Y k F) (l0 : 0 < l) :
    Route v l n E F := by
  refine ⟨a.free,?_,a.gives le_rfl t a.stop⟩
  intro i lo h
  rcases a.mid _ (by omega : 0 < i) h with m|m
  · exact Or.inl m
  exact Or.inr ⟨m,a.gives h.le e (a.high i lo h m).2⟩
lemma first_high (lo : l = 1) (existsHigh : ∃ i, i < n ∧ v i = 2) :
    j < k ∧ ∃ r, Charge w f d X X O j r := by
  classical
  let i := Nat.find existsHigh
  obtain ⟨hi,u⟩ := Nat.find_spec existsHigh
  have hit : v i = 2 := u
  have last : i < n := hi
  have := a.first
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro eq; rw [eq] at hit; omega)
  obtain ⟨lt,q,r,z,p⟩ := a.high i (by omega) last hit
  have zero (b : ℕ) (lb : 0 < b) (hb : b < i) : v b = 0 :=
    (a.mid _ lb (by omega)).resolve_right (fun y => Nat.find_min existsHigh hb ⟨by omega,y⟩)
  have := z.size
  have := z.pos
  have := z.clip
  have eq := zero (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 1 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with same|pos
    · rw [same,a.first]
    have diff : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
      fun e => p.suffix.ne (congrArg (symbol X O Y) e)
    exact (diff ((zero _ pos (by omega)).trans eq.symm)).elim
  unfold CurlingDecisions.code at p
  rw [eq,src] at p
  exact ⟨lt,r,p⟩
end Supported
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma lowBound {a b c : ℤ} (l : Restored w a b j) (r : Restored w b c k)
    (t : Restored w a c d) : min j k ≤ d := by
  apply t.le ((l.copy.sub (min_le_left ..)).trans (r.copy.sub (min_le_right ..)))
  rcases le_total j k with s|s
  · rw [min_eq_left s,sub_eq_add_neg,←r.copy _ (by omega) (by have := l.pos; omega),
      ← sub_eq_add_neg,l.low]
  rw [min_eq_right s,r.low]
lemma litSize (h : letters w f i = X) : f (i+1)-f i = X.1 := congrArg Prod.fst h
lemma litDigit (h : letters w f i = X) (lo : 0 ≤ k) (hi : k < X.1) :
    w (f i+k) = X.2 k := by
  subst X
  change k < f (i+1)-f i at hi
  simp only [letters,literalStep,ite_eq_left (And.intro lo hi)]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma triangle (l : SuffixAt w f X O j) (r : SuffixAt w f X Y k)
    (t : SuffixAt w f O Y d) (lt : j < k) : d = j := by
  obtain ⟨i,o,u,a,p⟩ := l.proof
  obtain ⟨_,y,_,b,_⟩ := r.proof
  have m := h.suffix_copy r u b
  have n := h.suffix_copy t a b
  have := lowBound (reverse p) m n
  have := lowBound m (reverse n) p
  omega
omit h in
lemma shield (b : BreakAt X O k) (lt : j ≤ k) (s : SuffixAt w f O X (O.1-j))
    (eq : O.1 = X.1) : False := by
  obtain ⟨m,i,l,r,t⟩ := s.proof
  have := litSize l
  have := litSize r
  have := b.long
  have cp := t.copy (k-O.1) (by omega) (by omega)
  rw [show f (m+1)+(k-O.1) = f m+k by omega,show f (i+1)+(k-O.1) = f i+k by omega,
    litDigit l b.nn b.long,litDigit r b.nn b.short,b.low,b.high] at cp
  omega
lemma no_partial_high (hit : Known w f X) (b : BreakAt X O k) (lt : j ≤ k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X Y O j 1) : False := by
  have eq := h.suffix_unique s p.suffix
  change O.1-j = X.1-j+Y.1 at eq
  obtain ⟨i,l⟩ := hit
  obtain ⟨m,n,u,r,t⟩ := s.proof
  have := litSize l
  have := litSize u
  have := litSize r
  have := (p.clip.resolve_left (by omega)).2
  have := b.short
  have := b.long
  have cp := t.copy (k-O.1) (by omega) (by omega)
  have d := (h.trace.step n).start.same (h.trace.step i).hit (k-X.1) (by omega) (by omega)
  rw [show f (m+1)+(k-O.1) = f m+k by omega,show f (n+1)+(k-O.1) = f n+(k-X.1) by omega,d,
    show f (i+1)+(k-X.1) = f i+k by omega,litDigit u b.nn b.long,litDigit l b.nn b.short,
    b.low,b.high] at cp
  omega
lemma short_first (hit : Known w f X) (b : BreakAt X O k) (lt : j ≤ k)
    (s : SuffixAt w f O X (O.1-j)) (p : Charge w f A.len X X O j r) : False := by
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := h.suffix_unique s p.suffix
    change O.1-j = X.1-j+0 at eq
    exact shield b lt s (by omega)
  exact h.no_partial_high hit b lt s p
lemma no_mixed (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j 0)
    (t : Charge w f A.len X X Y k 1) : False := by
  have gap : Amount X X j 0 < Amount X X k 1 := by
    change X.1-j+0 < X.1-k+X.1
    have := b.short
    omega
  have eq := h.triangle p.suffix.symm t.suffix.symm s gap
  change O.1-j = X.1-j+0 at eq
  have same : O.1 = X.1 := by omega
  have z := p.suffix
  change SuffixAt w f O X (X.1-j+0) at z
  rw [← eq] at z
  exact shield b lt.le z same
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def earlyBook (r : ℕ) (c : Bool) : List Tag :=
  if r = 0 then if c then [CLO,CLJ] else [CLO]
  else if c then [PLO,PLJ,PJL] else [PLO,PJL]
def lateBook (r : ℕ) (c : Bool) : List Tag :=
  if c then [PJO,PJL] else if r = 0 then [PJO,PJL,CLJ] else [PJO,PJL,PLJ]
def answers (r : ℕ) (c : Bool) : List ℕ :=
  if r = 0 then if c then longB else smallB else if c then longA else smallA
lemma bookAnswers {c : Bool} (p : Route v 1 n (earlyBook r c) (lateBook r c))
    (a : v 0 = 1) (pos : 0 < n) : EndsAs v n [answers r c] := by
  unfold earlyBook lateBook answers at *
  by_cases eq : r = 0
  · simp only [eq,if_true] at *
    cases c
    · exact p.first a pos first_table.2.2.2
    exact p.first a pos first_table.2.2.1
  simp only [ite_eq_right eq] at *
  cases c
  · exact p.first a pos first_table.2.1
  exact p.first a pos first_table.1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma offset_same (a : Charge w f d X Y Z j r) (b : Charge w f d X Y Z k r) : j = k := by
  have := h.suffix_unique a.suffix b.suffix
  unfold Amount at this
  omega
lemma early_book {c : Bool} (hit : Known w f X) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j r)
    (ok : Charge w f A.len X X Y j r → c = true) :
    covered w f A.len X O Y j (earlyBook r c) := by
  intro t mem paid
  have flag : t.1 = r := by
    rcases p.clip with m|m <;> rcases paid.clip with u|u <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> subst r
  · cases c <;> decide
  · rw [ok paid]; decide
  · cases c <;> decide
  · rw [ok paid]; decide
  · exact (h.no_partial_high hit b lt.le s paid).elim
  cases c <;> decide
lemma later_book {c : Bool} (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j r)
    (ok : c = true → Charge w f A.len X X Y j r) :
    covered w f A.len X O Y k (lateBook r c) := by
  intro t mem paid
  have e := lt.ne
  have no (a : Charge w f A.len X X O k r) := e (h.offset_same p a)
  have one (a : Charge w f A.len X X Y k r) : c = false := by
    cases c with
    | false => rfl
    | true => exact (e (h.offset_same (ok rfl) a)).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · have := paid.clip
    change (0 = 0 ∧ A.len ≤ X.1-k) ∨ ((0:ℕ) = 1 ∧ X.1-k < A.len) at this
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    exact (no paid).elim
  · have h0 := (show Charge w f A.len X X Y k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have eq := h.suffix_unique p.suffix paid.suffix
      change X.1-j+0 = X.1-k+X.1 at eq
      have := b.short
      omega
    exact (no paid).elim
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (h.no_mixed nn b lt s p paid).elim
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c <;> decide
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c <;> decide
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
noncomputable def digits (w : Line) (A C : Marker) (X : ℤ × Line) (g i : ℕ) : ℕ := by
  classical
  exact if i = 0 ∨ i = g then 1 else if selfList w A C g (i-1) = X then 0 else 2
def binary (w : Line) (A C : Marker) (X Y : ℤ × Line) (g : ℕ) :=
  ∀ i, i < g-1 → selfList w A C g i = X ∨ selfList w A C g i = Y
lemma binary.take (x : binary w A C X Y g) (lt : n ≤ g) : binary w A C X Y n := by
  intro i l
  rw [self_shift lt]
  exact x _ (by omega)
lemma digitAt (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ∨ digits w A C X g i = 2 := by
  unfold digits
  split_ifs <;> omega
lemma digitLow (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ↔ selfList w A C g (i-1) = X := by
  unfold digits
  rw [ite_eq_right (by omega)]
  split <;> simp_all
lemma digitHigh (x : binary w A C X Y g) (l : 0 < i) (t : i < g) (p : digits w A C X g i = 2) :
    selfList w A C g (i-1) = Y :=
  (x _ (by omega)).resolve_left fun eq => (by decide : (2:ℕ) ≠ 0) (p.symm.trans ((digitLow l t).mpr eq))
lemma digitSuffix (l : i < g-1) (t : g ≤ n) :
    digits w A C X g (g-1-i) = digits w A C X n (n-1-i) := by
  unfold digits
  rw [ite_eq_right (by omega),ite_eq_right (by omega : ¬(n-1-i = 0 ∨ n-1-i = n)),
    self_shift t,show g-1-i-1+(n-g) = n-1-i-1 by omega]
def tailWord (H : List ℕ) (g : ℕ) := H.take (g-1) ++ [1]
lemma digitTail (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g ≤ n) :
    Occurs (digits w A C X g) (tailWord H g) := by
  have size : (H.take (g-1)).length = g-1 := by rw [List.length_take]; omega
  constructor
  intro i low
  have eq : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,size,List.length_cons,List.length_nil]
    omega
  rw [eq] at low ⊢
  by_cases lt : i < g-1
  · have cur := z.seek i (by omega)
    rw [len] at cur
    rw [digitSuffix lt t,←cur]
    unfold atRev tailWord
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
  rw [show i = g-1 by omega,show g-1-(g-1) = 0 by omega]
  unfold atRev tailWord
  rw [List.getElem?_append_right (by omega),size,Nat.sub_self]
  simp [digits]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma makeScript (gate : Gate w C f O) (x : binary w A C X Y g)
    (p : Passage w A C e f c a g) : Script w f X O Y a g (digits w A C X g) := by
  have := p.pos
  refine ⟨by simp [digits],by simp [digits],fun _ l t => digitAt l t,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|l
  · rw [Nat.add_zero,h.gate_label gate p.start]
    simp [digits,symbol]
  rcases hi.eq_or_lt with rfl|t
  · rw [h.gate_label gate p.stop]
    simp [digits,symbol]
  rw [show a+i = a+1+(i-1) by omega,p.self _ (by omega)]
  rcases digitAt (w:=w) (A:=A) (C:=C) (X:=X) l t with zero|two
  · rw [(digitLow l t).mp zero,zero]
    rfl
  rw [digitHigh x l t two,two]
  rfl
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
def deadShorter (H : List ℕ) (T : List Tag) : Bool :=
  (List.range H.length).all fun b => !canPay (tailWord H b) T
def halfKey (H : List ℕ) : Bool :=
  let g := H.length
  (List.range g).all fun b =>
    decide (b < g/2) || !(List.range (g/2-1)).all
        (fun i => atRev H (g-2-i) == atRev H (b-2-i)) ||
      (b == g/2 && atRev H (g-1-b) == 2)
lemma bookEnds :
    deadShorter longA [PJO,PJL] = true ∧ deadShorter longB [PJO,PJL] = true ∧
    halfKey smallA = true ∧ halfKey smallB = true := by
  decide +kernel
lemma deadEnd {F : List Tag} (closed : deadShorter H F = true)
    (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g < n) (p : Legal (digits w A C X g) g F) : False := by
  have s : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,List.length_take,List.length_cons,List.length_nil]
    omega
  have d := List.all_eq_true.mp closed g (List.mem_range.mpr (by omega))
  have u := (digitTail z len l t.le).payment (F:=F) (by rwa [s])
  rw [u] at d
  contradiction
lemma from_table (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : i < g-1) (le : g ≤ n) :
    atRev H (g-2-i) = digits w A C X g (i+1) := by
  have cp := z.seek (g-2-i) (by omega)
  rw [len] at cp
  rw [cp,← digitSuffix (X:=X) (w:=w) (A:=A) (C:=C) (i:=g-2-i) (by omega) le,
    show g-1-(g-2-i) = i+1 by omega]
lemma key_half (forced : halfKey H = true) (z : Occurs (digits w A C X n) H)
    (len : H.length = n) (x : binary w A C X Y n) (pos : 0 < b) (lt : b < n) (sz : 2*t < n)
    (room : n-t-2 < b)
    (cp : ∀ i, i < n-t-2 → selfList w A C n i = selfList w A C b i) :
    CurlingComb.HasStep (selfList w A C n) (n-1) (n-b) ∧ selfList w A C n (b-1) = Y := by
  unfold halfKey at forced
  rw [len] at forced
  have agree : (List.range (n/2-1)).all
      (fun i => atRev H (n-2-i) == atRev H (b-2-i)) = true := by
    apply List.all_eq_true.mpr
    intro i hit
    have := List.mem_range.mp hit
    rw [beq_iff_eq,from_table z len (by omega) le_rfl,from_table z len (by omega) lt.le]
    unfold digits
    rw [ite_eq_right (by omega),ite_eq_right (by omega : ¬(i+1 = 0 ∨ i+1 = b)),Nat.add_sub_cancel,cp _ (by omega)]
  have d := List.all_eq_true.mp forced b (List.mem_range.mpr lt)
  simp only [agree,Bool.or_eq_true,Bool.and_eq_true,Bool.not_true,decide_eq_true_eq,beq_iff_eq,
    Bool.false_eq_true,or_false] at d
  obtain ⟨eq,high⟩ := d.resolve_left (by omega)
  rw [show n-1-b = n-2-(b-1) by omega,from_table z len (by omega) le_rfl,
    Nat.sub_add_cancel pos] at high
  refine ⟨?_,digitHigh x pos lt high⟩
  intro i u
  exact (cp i (by omega)).trans (self_shift lt.le i)
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def MaxHigh (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (Y : ℤ × Line)
    (t g : ℕ) : Prop :=
  ∀ i, t < countOf w A C S (weight e i) →
    token w A C S (weight e i) (t-1) = Y → countOf w A C S (weight e i) ≤ g
def CheapEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (y : ℕ) :=
  ∀ i n j x, weight e i = y → ForkAt w C (e i) (e (i+1)) (e n) (e (n+1)) j →
    LastOn w A C S e i x → e i+j < x
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma max_least (p : Passage w A C e f c a g) (pos : 0 < t) (lt : t < g)
    (z : selfList w A C g (t-1) = Y) (m : MaxHigh w A C S e Y t g) :
    Least (letters w f) digitLess (a+g) g := by
  intro i le _ same low
  let b := i-g
  have copy (k : ℕ) (l : k < g) : letters w f (a+k) = letters w f (b+k) := by
    have r := same (g-1-k) (by omega)
    rwa [show a+g-1-(g-1-k) = a+k by omega,show i-1-(g-1-k) = b+k by omega] at r
  have first : letters w f a = letters w f b := copy 0 p.pos
  obtain ⟨u,hit,_⟩ := h.cross_copy p.start first
  obtain ⟨r,rfl⟩ := h.cross_index hit
  have q := h.passage hit
  have l : g ≤ countOf w A C S (weight e r) := by
    by_contra! bad
    have s := copy _ bad
    rw [h.cross_same q.stop p.start] at s
    exact h.middle p (by have := q.pos; omega) (by omega) s
  have lab : token w A C S (weight e r) (t-1) = Y := by
    unfold token
    rw [← q.self _ (by omega),show b+1+(t-1) = b+t by omega,← copy _ lt,
      show a+t = a+1+(t-1) by omega,p.self _ (by omega),z]
  have more := m r (by omega) lab
  exact digit_ne low (by
    rw [show i = b+countOf w A C S (weight e r) by omega]
    exact h.cross_same q.stop p.stop)
lemma latePass (seen : CurlingWords.Present (weight e) y) :
    ∃ c a, weight e c = y ∧ Passage w A C e f c a (countOf w A C S y) ∧
      Offers w A f B a := by
  obtain ⟨N,offer⟩ := h.availableA
  obtain ⟨J,late⟩ := h.passage_late N
  obtain ⟨c,l,rfl⟩ := seen J
  obtain ⟨a,le,p⟩ := late c l
  exact ⟨c,a,rfl,h.passage p,fun i hi => offer i (le.trans hi)⟩
lemma read_preferred (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (pr : Preferred w C e z) (seen : CurlingWords.Present (weight e) z)
    (x : binary w A C X Y (countOf w A C S z)) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p (by decide) p.pos gate hit lo hi
  intro i l t b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have := h.min_internal pr tag p (by omega : a < a+i) (by omega) v
  exact ⟨p',s,u,q,r,v,by omega⟩
lemma last_pass (p : Passage w A C e f c a g) :
    LastOn w A C S e c (f (a+g)) := by
  have d := h.cross_left p.stop
  refine ⟨?_,d.later,d.fromA,?_⟩
  · rw [← h.cross_pos p.start]
    exact h.trace.strict.monotone (by have := p.pos; omega)
  intro z l r
  exact le_of_not_gt fun t => d.empty _ l t r
lemma read_max (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (seen : CurlingWords.Present (weight e) y) (x : binary w A C X Y (countOf w A C S y))
    (pos : 0 < t) (lt : t < countOf w A C S y)
    (z : token w A C S y (t-1) = Y) (m : MaxHigh w A C S e Y t (countOf w A C S y) ∨ CheapEnd w A C S e y) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S y)) (countOf w A C S y)
      (countOf w A C S y) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p p.pos le_rfl gate hit lo hi
  intro i l t' b d br
  have eq := le_antisymm t' l
  subst i
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have least : Least (letters w f) digitLess (a+countOf w A C S y) (countOf w A C S y) := by
    rcases m with yes|yes
    · exact h.max_least p pos lt z yes
    have ls := h.least_after p (by omega : a < a+countOf w A C S y) le_rfl (by
      intro i d fo late
      have := yes _ _ _ _ tag fo (h.last_pass p)
      omega)
    simpa using ls
  have := h.internal p (by omega : a < a+countOf w A C S y) le_rfl (by simpa using least) v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma knownA (i : ℕ) (m : ℕ) (l : m < countOf w A C S (weight e i)-1) :
    Known w f (token w A C S (weight e i) m) := by
  have := h.inc.monotone (Nat.zero_le i)
  have hit := (h.visit i).1.fromA
  obtain ⟨a,r⟩ := index_of h.trace hit (by have := h.first; omega)
  let g := fun b => f (a+b)
  have tr : Trace w A g := ⟨fun b => by
    dsimp [g]
    rw [show a+(b+1) = a+b+1 by omega]
    exact h.trace.step _⟩
  have u : LiveSpan w A C (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r]
    exact h.visit i
  have eq : countOf w A C S (weight e i) = depth w A (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r,h.count_val]
  unfold token
  rw [eq] at l ⊢
  refine ⟨a+m,?_⟩
  rw [spell h.layout.best.toBestPair u tr m l]
  change literalStep w (f (a+m)) (f (a+m+1)) = literalStep w (f (a+m)) (f (a+(m+1)))
  rw [add_assoc]
lemma max_high (top : ∀ i, token w A C S (weight e i) (t-1) = Y → weight e i ≤ z)
    (stop : token w A C S z (t-1) ≠ Y)
    (seed : t < countOf w A C S (weight e n))
    (atN : token w A C S (weight e n) (t-1) = Y) :
    ∃ i, weight e i < z ∧ t < countOf w A C S (weight e i) ∧ token w A C S (weight e i) (t-1) = Y ∧
      MaxHigh w A C S e Y t (countOf w A C S (weight e i)) := by
  classical
  have ex : ∃ b, ∃ i, z-weight e i = b ∧ t < countOf w A C S (weight e i) ∧
      token w A C S (weight e i) (t-1) = Y := ⟨_,n,rfl,seed,atN⟩
  obtain ⟨i,eq,clr,high⟩ := Nat.find_spec ex
  refine ⟨i,lt_of_le_of_ne (top _ high) (fun m => stop (by rwa [←m])),clr,high,?_⟩
  intro j lt hit
  have := Nat.find_min' ex ⟨j,rfl,lt,hit⟩
  have := top i high
  have := top j hit
  exact (h.count_le j i).mpr (by omega)
lemma key_death (pr : Preferred w C e z) (gate : Gate w C f O) (high : BreakAt O Y j)
    (x : binary w A C X Y (countOf w A C S z)) (d : Key w C e B z t b) (lt : b < z)
    (sz : 2*countOf w A C S t < countOf w A C S z)
    (occ : Occurs (digits w A C X (countOf w A C S z)) H)
    (len : H.length = countOf w A C S z) (er : halfKey H = true) : False := by
  obtain ⟨n,d,rfl⟩ := d
  obtain ⟨u,r,s,g⟩ := h.keyHit d
  obtain ⟨room,cp⟩ := h.key_agree g
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [←g.base,h.count_lt,g.base]
    exact lt
  obtain ⟨per,tag⟩ := key_half er occ len x (h.count_pos n) less sz room cp
  obtain ⟨u,contra⟩ := h.lower_split gate pr (i:=n) rfl lt per
  unfold token at contra
  rw [tag] at contra
  exact contra.anti high
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}

structure Classified (w : Line) (A C : Marker) (f : ℕ → ℤ) (X O Y : ℤ × Line)
    (j k : ℤ) (g r : ℕ) (c : Bool) : Prop where
  first : Charge w f A.len X X O j r
  available : Charge w f A.len X X Y j r ↔ c = true
  stop : covered w f A.len X O Y k (lateBook r c)
  len : (answers r c).length = g
  read : Occurs (digits w A C X g) (answers r c)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma classify (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g)
    (containsY : ∃ i, i < g ∧ digits w A C X g i = 2)
    (co : SuffixAt w f O X (O.1-j) ∨ SuffixAt w f O Y (O.1-j)) :
    j < k ∧ SuffixAt w f O Y (O.1-j) ∧ ∃ r c, Classified w A C f X O Y j k g r c := by
  classical
  obtain ⟨lt,r,p⟩ := sup.first_high rfl containsY
  have s := co.resolve_left fun eq => h.short_first hit lo lt.le eq p
  let c := decide (Charge w f A.len X X Y j r)
  have ok : Charge w f A.len X X Y j r ↔ c = true := by simp [c]
  have front := h.early_book hit lo lt s p ok.mp
  have back := h.later_book hi.nn lo lt s p ok.mpr
  obtain ⟨H,mem,len,z⟩ := bookAnswers (sup.route front back (by decide)) sup.first sup.pos
  rw [List.mem_singleton] at mem
  subst H
  exact ⟨lt,s,r,c,p,ok,back,len,z⟩
lemma smaller_dead {c : Bool} (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (seen : CurlingWords.Present (weight e) y) (x : binary w A C X Y g)
    (pos : 0 < t) (lt : t < countOf w A C S y) (small : countOf w A C S y < g)
    (z : token w A C S y (t-1) = Y) (m : MaxHigh w A C S e Y t (countOf w A C S y) ∨ CheapEnd w A C S e y)
    (cl : Classified w A C f X O Y j k g r c)
    (dead : deadShorter (answers r c) (lateBook r c) = true) : False := by
  have u := h.read_max gate hit lo hi seen (x.take small.le) pos lt z m
  exact deadEnd dead cl.read cl.len (by omega) small (u.gives le_rfl cl.stop u.stop)
lemma max_case (row : BaseRow w C e B M z m)
    (cut : (∀ i, z < weight e i → InitialList w A C S z (weight e i)) ∨ CheapEnd w A C S e (weight e n))
    (lower : weight e n < z) (gate : Gate w C f O)
    (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (x : binary w A C X Y (countOf w A C S z))
    (stop : token w A C S z (countOf w A C S t-1) = X)
    (pos : 0 < countOf w A C S t)
    (seed : countOf w A C S t < countOf w A C S (weight e n))
    (atN : token w A C S (weight e n) (countOf w A C S t-1) = Y)
    (d : Key w C e B z t b) (kb : b < z)
    (sz : 2*countOf w A C S t < countOf w A C S z)
    (co : SuffixAt w f O X (O.1-j) ∨ SuffixAt w f O Y (O.1-j)) : False := by
  have ne := digit_ne (lo.chain hi).2.less
  have alt : ∃ i, weight e i < z ∧ countOf w A C S t < countOf w A C S (weight e i) ∧
      token w A C S (weight e i) (countOf w A C S t-1) = Y ∧
      (MaxHigh w A C S e Y (countOf w A C S t) (countOf w A C S (weight e i)) ∨
        CheapEnd w A C S e (weight e i)) := by
    rcases cut with cut|yes
    case inr => exact ⟨n,lower,seed,atN,Or.inr yes⟩
    have top (i : ℕ) (u : token w A C S (weight e i) (countOf w A C S t-1) = Y) : weight e i ≤ z := by
      by_contra! bad
      have f := cut i bad
      obtain ⟨p,hp⟩ := row.sample
      have gl : countOf w A C S z < countOf w A C S (weight e i) := by rw [←hp,h.count_lt,hp]; exact bad
      apply ne
      rw [← stop,← u]
      unfold token
      exact (self_shift gl.le _).trans (f _ (by omega)).symm
    obtain ⟨i,a,b,c,d⟩ := h.max_high top (by rw [stop]; exact ne) seed atN
    exact ⟨i,a,b,c,Or.inl d⟩
  obtain ⟨i,less,lt,tag,best⟩ := alt
  have small : countOf w A C S (weight e i) < countOf w A C S z := by
    obtain ⟨a,eq⟩ := row.sample
    rw [←eq,h.count_lt,eq]
    exact less
  have full := h.read_preferred gate hit lo hi row.toPreferred row.minimum x
  have appears : ∃ m, m < countOf w A C S z ∧ digits w A C X (countOf w A C S z) m = 2 := by
    let a := countOf w A C S t-1+(countOf w A C S z-countOf w A C S (weight e i))
    refine ⟨a+1,by omega,(digitAt (by omega) (by omega)).resolve_left ?_⟩
    intro bad
    have r := (digitLow (by omega) (by omega)).mp bad
    unfold token at tag
    rw [self_shift small.le] at tag
    rw [Nat.add_sub_cancel] at r
    exact ne (r.symm.trans tag)
  obtain ⟨_,_,r,c,cl⟩ := h.classify hit lo hi full appears co
  cases c with
  | false =>
    apply h.key_death row.toPreferred gate hi x d kb sz cl.read cl.len
    by_cases v : r = 0
    · subst r
      exact bookEnds.2.2.2
    simpa only [answers,ite_eq_right v,Bool.false_eq_true,if_false] using bookEnds.2.2.1
  | true =>
    apply h.smaller_dead gate hit lo hi (row.present i) x pos lt small tag best cl
    by_cases v : r = 0
    · subst r
      exact bookEnds.2.1
    simpa only [answers,lateBook,ite_eq_right v,if_true] using bookEnds.1
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h

/- Excluding a preferred return of maximal length -/

lemma joint_dead (row : BaseRow w C e B M z m)
    (cut : (∀ i, z < weight e i → InitialList w A C S z (weight e i)) ∨ CheapEnd w A C S e (weight e n))
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (gate : Gate w C f O) (lt : weight e a < z)
    (od : SuffixAt w f O (incoming w A C S (weight e a)) (S.span+(u-(e n-p+s)))) :
    False := by
  have fork := h.clipped_fork win fo (by rwa [tag])
  rw [tag] at fork
  unfold TripFork at fork
  have two := ForkList.two fork (h.key_step key kb)
  have small := h.higher win
  obtain ⟨d,hi,ak⟩ := h.upper_split gate win
  obtain ⟨k,lo⟩ := h.lower_split gate row.toPreferred (i:=n-q) rfl
    (small.trans lowerY) fork.outer
  have known : Known w f (token w A C S z (countOf w A C S (weight e (n-q))-1)) := by
    have := fork.short
    have := fork.pos
    rw [← tag] at *
    exact h.knownA i _ (by omega)
  have x : binary w A C
      (token w A C S z (countOf w A C S (weight e (n-q))-1))
      (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1))
      (countOf w A C S z) := by
    intro m l
    unfold token
    rw [self_shift fork.bigger.le]
    exact two m l
  refine h.max_case row cut lowerY gate known lo hi x rfl fork.pos fork.middle rfl key kb fork.short ?_
  have lower : countOf w A C S (weight e a) < countOf w A C S z := by
    rw [←tag,h.count_lt,tag]
    exact lt
  have hit := x (countOf w A C S z-countOf w A C S (weight e a)-1)
    (by have := h.count_pos a; omega)
  rw [← incoming_eq lower] at hit
  rw [← h.suffix_unique ak (h.partial_k gate win)] at od
  rcases hit with eq|eq
  · exact Or.inl (by rwa [eq] at od)
  exact Or.inr (by rwa [eq] at od)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectedBound (pick : Selection w C e B 1 (weight e i) t (weight e n))
    (main : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) s)
    (act : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j) : j ≤ s := by
  by_contra! bad
  have cmp : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) s := by
    refine ⟨h.step _,h.step _,main.nn,by have := act.before; omega,main.before,?_,
      (act.common _ main.nn bad).symm.trans main.high,main.low⟩
    intro x l r
    exact (act.common _ l (r.trans bad)).symm.trans (main.common _ l r)
  obtain ⟨m,g,eq⟩ := pick
  have f := h.moveFork act (x:=m) (y:=b) eq.symm rfl
  obtain ⟨p,u,r,q,win,tag,_⟩ := g.unique _ _ f (h.forkPrice cmp).le
  have := win.pay.shift
  have := forkUnique (h.moveFork win.fork eq tag) main
  omega
lemma pickedOne (pr : Preferred w C e z) (ne : y ≠ z)
    (u : Follower (weight e) (price w C e B) t y) :
    Selection w C e B 1 t t y := by
  let a (i : ℕ) := if i = 0 then t else y
  have pair : Often (weight e) a 2 := by
    intro k
    obtain ⟨i,l,x,r⟩ := u.seen k
    refine ⟨_,l,?_⟩
    intro j z
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact x
    exact r
  have best : Cheapest (weight e) (price w C e B) a 1 := by
    intro c seen
    apply u.least c
    intro k
    obtain ⟨i,l,x,r⟩ := seen k
    exact ⟨i,l,x 0 (by decide),r⟩
  obtain ⟨_,_,g⟩ := h.chooseWord pair best 0
  apply h.bySlot pr g (show a 1 ≠ z from ne)
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have sq : q = 1 := by omega
  have sr : r = 1 := by omega
  subst q r
  exact g.oneSlot (by decide) rfl
lemma clipEnd (d : F3Trace.Window w C e n j p s u B q 1)
    (bound : ∀ b k, ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) k → k ≤ s) :
    CheapEnd w A C S e (weight e n) := by
  intro i b k x eq f last
  have le := bound b k (h.moveFork f eq rfl)
  have l := h.moveFork d.fork (x:=i) (y:=n-q) eq.symm rfl
  have sm := h.higher d
  rw [←eq] at sm
  obtain ⟨y,t,c,a⟩ := h.layout.split (h.step (n-q)) (h.step i)
    (h.late _) (h.late _) (h.less sm) l.common.flip
  have last' : y ≤ x := by
    by_contra! bad
    have := last.last _ bad a
    have := h.layout.best.right.pos
    omega
  omega

theorem clipFloor (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (best : (∃ a, Key w C e B z a (weight e n)) ∨
      Follower (weight e) (price w C e B) (weight e (n-q)) (weight e n)) :
    z ≤ weight e (second n q) := by
  have proper : CheapEnd w A C S e (weight e n) := by
    apply h.clipEnd win
    intro c k act
    rcases best with ⟨a,d⟩|follow
    · obtain ⟨i',tag',p'⟩ := h.keyedSplit d row.toPreferred act
      have := forkUnique (h.moveFork p' (x:=n) (y:=i) rfl (tag'.trans tag.symm)) fo
      have := win.pay.shift
      omega
    exact h.selectedBound (h.pickedOne row.toPreferred lowerY.ne follow) win.fork act
  obtain ⟨f,tape⟩ := h.tape
  obtain ⟨O,gate⟩ := tape.gate_exists
  exact le_of_not_gt fun bad => tape.joint_dead row (Or.inr proper) win tag fo key kb lowerY gate
    bad (tape.partial_k gate win)
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}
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

end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n q t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noLastPair
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (row : LastPair w C e B M z m) : False := by
  obtain ⟨t,irr⟩ := escape row
  obtain ⟨y,f,rfl|pay⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact irr.2 f.seen
  rcases lt_or_gt_of_ne (h.first_le pay).2.2 with lt|gt
  · exact blockJump _ _ d (h.jumpLow d irr f pay lt)
  obtain ⟨i,_,_,hit⟩ := f.seen 0
  have eq := hit.symm.trans (row.above _ (lt_of_lt_of_eq gt hit.symm))
  exact h.noEarlyPay pay irr.1.2 (by rw [eq]; exact d.pick.late)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}

structure EndRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FirstRise w C e B M z m m where
  block : ¬ Triple (weight e) z z m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma entryLow (d : EndRise w C e B M z m) (e' : DoubleExit (weight e) z m i n) :
    ∃ k, Reg (weight e) z k ∧ CurlingWords.Pair (weight e) k m := by
  have := e'.len
  have tr := d.row.triple (i + (n - 2))
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,
    show i + (n - 2) + 2 = i + n by omega,e'.top] at tr
  have hi := e'.small (n - 2) (by omega)
  have lo : weight e (i + (n - 1)) < z := by
    refine lt_of_le_of_ne (e'.small _ (by omega)) ?_
    intro hit
    rw [hit] at tr
    rcases hi.eq_or_lt with eq|lt
    · rw [eq] at tr
      exact d.block tr
    exact h.beforeLast d.toFirstRise tr lt
  have pair : CurlingWords.Pair (weight e) (weight e (i + (n - 1))) m :=
    (threeOften tr).pair (i := 1) (by decide)
  have seen := d.row.present (i + (n - 1))
  refine ⟨_,⟨⟨seen,lo⟩,?_⟩,pair⟩
  obtain ⟨b,f,rfl|p⟩ := h.firstFollower d.row.toPreferred seen
  · exact f.seen
  exact False.elim ((h.dearJump d.toFirstRise p lo).not_ge (f.least _ pair))
lemma alternateKey (d : FirstRise w C e B M z m m)
    (g : Chosen w C e B x a 6) (o : Often (weight e) x 7)
    (one : x 1 = m) (two : x 2 = z) (three : x 3 = m) (four : x 4 = z) (five : x 5 = m) :
    Key w C e B z (x 0) (x 6) := by
  have := d.lt
  have high : weight e (a + 6) ≠ z := by
    rw [g.text _ le_rfl]
    intro eq
    exact h.stopSix o (by omega) (by omega) (by omega) (by omega)
  refine ⟨a + 6,⟨high,d.row.sample,g.offers,?_,h.preferredFork d.row.toPreferred high⟩,
    g.text _ le_rfl⟩
  intro j p s f q r win
  have := win.pos
  have := win.small
  have := g.fit _ _ _ _ _ _ win
  rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl|rfl|rfl
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 4 = x 5 := (h.localFull g win).2.1
      omega
    have bad : x 5 < x 4 := (h.localPart g win).2.2 (by decide)
    omega
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [show a + 6 - 2 = a + 4 by omega,show a + 6 - 3 * 2 = a + 0 by omega]
      exact ⟨rfl,(g.text 4 (by decide)).trans four,g.text 0 (by decide)⟩
    have bad : x 5 < x 1 := (h.chosenPaid g win (by decide)).partialSource rfl (by decide)
    omega
  have bad : x 1 = x 4 := (h.chosenTest g win (by decide)).copies 1 (by omega) (by decide)
  omega

theorem keyAfterMax (d : FirstRise w C e B M z m m)
    (p : CurlingWords.Pair (weight e) k m) (lo : k < z) :
    ∃ b, CurlingWords.Pair (weight e) m b ∧ Key w C e B z k b := by
  obtain ⟨x,o,c,least⟩ := (twoOften p).walk h.finite (price w C e B) (k := 7) (by decide)
  have h0 : x 0 = k := c 0 (by decide)
  have h1 : x 1 = m := c 1 (by decide)
  have := d.lt
  obtain ⟨_,_,g2⟩ := h.chooseWord (o.shortenWord (k := 3) (by decide)) (least 2 le_rfl (by decide)) 0
  have h2 := h.localBase d.row.toPreferred g2 g2.twoLocal
    (show x 0 ≠ x 1 by omega) (show z < x 1 by omega)
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 (by decide) (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide) (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨u,_,g5⟩ := h.chooseWord (o.shortenWord (k := 6) (by decide)) (least 5 (by decide) (by decide)) 0
  have loc : LocalOnly w C e B (u + 5) := by
    intro _ _ _ _ q r win
    have := win.pos
    by_contra ne
    obtain ⟨rfl,rfl⟩ := h.fiveLong g5 (by omega) (by omega) win (by omega)
    have bad : x 4 < x 0 := (h.chosenPaid g5 win (by decide)).partialSource rfl (by decide)
    omega
  have h5 := h.nextUp d g5 loc (by decide) (show z < x 3 by omega) h4
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 6 (by decide) (by decide)) 0
  have key := h.alternateKey d g o h1 h2 h3 h4 h5
  rw [h0] at key
  refine ⟨x 6,?_,key⟩
  rw [← h5]
  exact o.pair (i := 5) (by decide)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n t u v y z : ℕ}

structure HighJump (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  high : z < y
  low : y < m

def HighJumpSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) : Prop :=
  (Irr (weight e) z t) ∧
  (FollowerSpec (weight e) (costOf w C e B) t y) ∧
  (FirstPaySpec w C e B z t y) ∧
  (z < y) ∧
  (y < m)

lemma HighJump.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) :
    HighJump w C e B z m t y ↔ HighJumpSpec w C e B z m t y := by
  unfold HighJumpSpec
  simp only [← Follower.iff_spec, ← costOf_eq, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstMiddle (d : FirstRise w C e B M z m m) (low : t < z)
    (p : FirstPay w C e B z t y) : y < m := by
  obtain ⟨i,_,_,_,_,_,_,hit,_⟩ := p.pay
  refine lt_of_le_of_ne (hit.ge.trans (d.row.top _)) ?_
  intro eq
  exact h.noEarlyPay p low (by rw [eq]; exact d.pick.late)
lemma highJump
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (irr : Irr (weight e) z t) :
    ∃ y, HighJump w C e B z m t y := by
  obtain ⟨y,f,rfl|p⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact False.elim (irr.2 f.seen)
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with lt|gt
  · exact False.elim (blockJump _ _ d (h.jumpLow d irr f p lt))
  exact ⟨y,irr,f,p,gt,h.firstMiddle d irr.1.2 p⟩
lemma riseAfterMax (d : FirstRise w C e B M z m m)
    (p : CurlingWords.Pair (weight e) m b) (lt : b < z) :
    ∃ c, StartRise (weight e) m b c ∧ b < c ∧ c < m := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have := d.lt
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have test : b < x 2 ∧ x 2 < m := by
    by_cases eq : x 2 = z
    · omega
    have pay := (h.afterPair d.row.toPreferred g (by omega) eq).1
    rw [r] at pay
    exact ⟨(h.first_le pay).2.1,h.firstMiddle d lt pay⟩
  exact ⟨x 2,startPair d.row tr test.1 test.2,test⟩
lemma maxExit (d : FirstRise w C e B M z m m) (p : Triple (weight e) m z b)
    (pay : Selection w C e B 0 m t b) : b ≠ z ∧ b < m := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  refine ⟨?_,lt_of_le_of_ne (i2.ge.trans (d.row.top _)) ?_⟩
  · intro eq
    have bad := h.ordered i 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact i1.trans (i2.trans eq).symm)
    have := d.lt
    omega
  intro eq
  have := h.selectPrice pay
  rw [eq] at this
  exact lt_irrefl _ this
lemma jumpHead (d : FirstRise w C e B M z m m) (jump : HighJump w C e B z m t y)
    (tr : Triple (weight e) m z t) : StartRise (weight e) m z t := by
  obtain ⟨x,i,o,h0,h1,h2,c⟩ := h.pickTriple tr
  have small := jump.irr.1.2
  have := d.lt
  have loc := h.threeLocal c (by omega)
  have h3 := h.repeatFollower jump.choice jump.pay c o (by decide) h2
    (fun _ _ _ _ _ _ win => h.onlyClip c loc (show x 1 ≠ x 2 by omega) win)
  have word : Four (weight e) m z t y := by
    intro N
    obtain ⟨j,l,g⟩ := o N
    exact ⟨j,l,(g 0 (by decide)).trans h0,(g 1 (by decide)).trans h1,
      (g 2 (by decide)).trans h2,(g 3 (by decide)).trans h3⟩
  exact startThree d.row word d.lt jump.high.ne (small.trans jump.high) jump.low
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma high_cost {n' j' p' s' u' q'} (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) (a : weight e n = m)
    (y : F3Trace.Window w C e n' j' p' s' u' B q' 1) (b : weight e n' = m) :
    u-(e n-p+s) = u'-(e n'-p'+s') := by
  have l := (row.clip _ _ _ x.fork a).1
  have r := (row.clip _ _ _ y.fork b).1
  have f := forkUnique (h.moveFork x.fork (a.trans b.symm) (l.trans r.symm)) y.fork
  have len := ((h.literal _ _).mpr (l.trans r.symm)).1
  rw [x.back,←x.next,y.back,←y.next] at len
  omega
lemma second_bound (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) : weight e (second n q) ≤ z := by
  by_contra! bad
  have := row.above _ bad
  have := h.secondLt x (u:=n+1-3*q) (by have := x.fits; omega)
  have := row.top (n+1-3*q)
  omega

theorem clipSecond (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z) :
    weight e (second n q) = z ∧
    ∀ n' j' p' s' u' q', F3Trace.Window w C e n' j' p' s' u' B q' 1 →
      weight e n' = m → weight e (second n' q') = z := by
  obtain ⟨f,hf⟩ := h.tape
  obtain ⟨O,gate⟩ := hf.gate_exists
  have cut (r : ℕ) (big : z < weight e r) : InitialList w A C S z (weight e r) := by
    rw [row.above _ big]
    exact (h.rise_pay up).per
  have ban {a : ℕ} := hf.joint_dead (a:=a) row.toBaseRow (Or.inl cut) win tag fo key kb lowerY gate
  have eq := le_antisymm (h.second_bound row win)
    (le_of_not_gt fun bad => ban bad (hf.partial_k gate win))
  refine ⟨eq,?_⟩
  intro n' j' p' s' u' q' y b'
  obtain ⟨a,i₀,p₀,s₀,u₀,x,l,r,_⟩ := up.pay
  have cost := h.high_cost row x r y b'
  have sx := hf.partial_k gate x
  have sw := hf.partial_k gate win
  rw [eq] at sw
  rw [show second a 1 = a-1 by rfl,l] at sx
  have gap := hf.suffix_unique sw sx
  refine le_antisymm (h.second_bound row y) (le_of_not_gt ?_)
  intro low
  apply ban low
  rw [gap,cost]
  exact hf.partial_k gate y
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma Stream.repoint (h : Stream w A C R S B M L e) (lt : weight e i < weight e n)
    (eq : weight e i = weight e a) (v : Restored w (e (i+1)) (e (n+1)) k) :
    Restored w (e (a+1)) (e (n+1)) k := by
  have other := lt_of_eq_of_lt eq.symm lt
  obtain ⟨cp,low⟩ := h.transport lt other eq v
  refine ⟨v.pos,cp,low,?_⟩
  intro d high tail
  have short : d < e (a+1)-e a+C.len := by
    by_contra! bad
    have := (h.step a).span h.layout.best.right
    have := h.layout.best.right.pos
    have := h.less other
    have g := (h.step a).start.copy tail (by omega) (by omega)
    have := (h.step n).first _ (by omega) g
    omega
  have changeA := h.layout.transferShort (h.step a) (h.step i) (h.late _) (h.late _)
    ((h.literal _ _).mpr eq.symm).1 short.le
  exact v.maximal d high (changeA.flip.trans tail)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fullK (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : CurlingWords.Present (weight e) z) :
    SuffixAt w f O (incoming w A C S z) (S.span+((m:ℤ)-j-(z:ℤ))) := by
  obtain ⟨c,lo,tag⟩ := seen 1
  have lt : weight e c < weight e b := lt_of_eq_of_lt (tag.trans d.source.symm) d.lt
  have rest := h.repoint d.lt (d.source.trans tag.symm) d.offset
  have top := h.above lt rest
  have := h.layout.best.left.pos
  obtain ⟨a,u⟩ := h.enter (show 0 < c from lo)
  obtain ⟨v,y,gap,lab⟩ := h.prior lt
  have size := (h.visit c).1.later
  have cross := h.cross_pos u
  have base := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have src := (h.val c).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) tag)
  have p := cut_suffix rest (d:=e (c+1)-(e c+S.span)) (by omega) (by omega)
  rw [show e (c+1)-(e (c+1)-(e c+S.span)) = f (a+1) by omega,
    show e (b+1)-(e (c+1)-(e c+S.span)) = f (v+1) by omega,
    show e (b+1)-e b-j-(e (c+1)-(e c+S.span)) = S.span+((m:ℤ)-j-(z:ℤ)) by omega] at p
  rw [tag] at lab
  have ne := h.no_self_gate gate y
  exact ⟨fun eq => ne (lab.trans eq.symm),a,v,h.gate_label gate u,lab,p⟩
lemma next_len (d : SplitAt w C e m z n i b j)
    (eq : countOf w A C S m = countOf w A C S z+1) :
    (incoming w A C S z).1 = (m:ℤ)-z := by
  obtain ⟨a,y,gap,lab⟩ := h.prior d.lt
  rw [d.source] at lab
  have start : f a = e b+S.span := by
    have := h.count_val b
    have r := depth_step y
    have dep := (depth_eq h.layout.best.toBestPair.flip y.piece (h.visit i)).mpr gap
    rw [← h.count_val i,d.source] at dep
    rw [d.base] at this
    have diff := (depth_eq h.layout.best.toBestPair.flip y.span (h.visit b)).mp
      (by omega)
    omega
  have := litSize lab
  have := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have := (h.val i).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.source)
  unfold incoming
  omega
lemma no_adjacent (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : CurlingWords.Present (weight e) z)
    (eq : countOf w A C S m = countOf w A C S z+1)
    (p : SuffixAt w f O (incoming w A C S z) k) (large : (incoming w A C S z).1 < k) : False := by
  have := h.suffix_unique p (h.fullK gate d seen)
  have := h.next_len d eq
  have split : S.span ≤ j := by
    by_contra! bad
    have first := h.layout.firstText (h.step n).start (h.step b).start (h.late n) (h.late b)
      j d.fork.nn bad
    rw [d.fork.high,d.fork.low] at first
    omega
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma Stream.no_more (h : Stream w A C R S B M L e) (r : RiseAt w A C S z (weight e b))
    (lt : weight e n < weight e b) (d : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j)
    (wide : countOf w A C S z+2 ≤ countOf w A C S (weight e b))
    (room : countOf w A C S (weight e b)-countOf w A C S z-1 < countOf w A C S (weight e n))
    (ag : ∀ i, i < countOf w A C S (weight e b)-countOf w A C S z-1 →
      token w A C S (weight e b) i = token w A C S (weight e n) i) : False := by
  let top := countOf w A C S (weight e b)
  let step := top-countOf w A C S (weight e n)
  let len := top-countOf w A C S z-1
  have sm := (h.count_lt _ _).mpr lt
  have := r.pos
  have other := h.count_pos n
  have cp : Agree (selfList w A C top) step len :=
    fun i l => (ag i l).trans (self_shift sm.le i)
  refine complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=step) (by unfold step top; omega) (by unfold step top; omega)
    cp (by unfold step len top; omega) (by unfold len top; omega) ?_ ?_
  · intro per
    rw [show top-1-step = countOf w A C S (weight e n)-1 by unfold step top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d per
  intro eq
  unfold len top at eq
  omega
lemma prefix_impossible (x : ReturnTo w A p s) (y : ReturnTo w A u j)
    (hard : HardEnd w A) (ne : literalStep w p s ≠ literalStep w u j)
    (pre : Block w w p u k) : p+k < s := by
  by_contra! bad
  have := x.span hard
  have := x.later
  have cp := x.hit.copy pre.tail (by omega) bad
  have end_ := y.first _ (by omega) cp
  have eq := y.prefix_free x hard (by omega) (fun i l r => pre.flip _ l (by omega))
  exact ne (literal_code.mpr ⟨eq.symm,fun i l r => pre _ l (by omega)⟩)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma first_low (gate : Gate w C f O) (pr : Preferred w C e z)
    (seen : Present (weight e) z) (big : 1 < countOf w A C S z) :
    ∃ k, BreakAt (token w A C S z 0) O k := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  have gl := h.gate_label gate p.start
  obtain ⟨i,t,_,lab⟩ := gate
  have diff : letters w f (a+1) ≠ letters w f i := by
    rw [lab,←gl]
    exact h.middle p (by omega) (by omega)
  have r := h.layout.actual.fork h.layout.best.left (h.trace.step (a+1)) (h.trace.step i)
    (h.layout.start.trans (h.lateA _)) (h.layout.start.trans (h.lateA _))
    (fun eq => diff ((h.codingA.code _ _).mpr eq))
  obtain ⟨k,l|l⟩ := r
  · exact (h.min_first pr tag p offer (by omega) i (less_digits l)).elim
  refine ⟨k,?_⟩
  unfold token
  rw [← p.self 0 (by omega),←lab]
  exact BreakAt.ofFork l
lemma pass_depth (p : Passage w A C e f c a g) (l : a < i) (hi : i ≤ a+g)
    (eq : a+g+1-i = countOf w A C S (weight e b)) :
    e (c+1)-f i = (weight e b:ℤ)-S.span := by
  have u := (h.between p.start p.stop).2 i l hi
  have depth_ := (h.ends_left p.start p.stop l hi).trans (eq.trans (h.count_val b))
  have := (depth_eq h.layout.best.toBestPair.flip u (h.visit b)).mp depth_
  have := h.val b
  omega
end ATape
end Isolated


end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
