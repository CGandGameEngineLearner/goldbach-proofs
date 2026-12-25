import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3539021
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353902, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j m n r t u v z : ℕ}

structure Interior (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends FirstRise w C e B M z v m where
  below : v < m

def InteriorSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z v m) ∧
  (v < m)

lemma Interior.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Interior w C e B M z v m ↔ InteriorSpec w C e B M z v m := by
  unfold InteriorSpec
  simp only [← FirstRise.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma NewEnd.copy (p : NewEnd D i n) (hi : D i ≤ D j)
    (same : ∀ r, r ≤ n → D (j + 1 + r) = D (i + 1 + r))
    (seen : Seen D j (n + 2)) : NewEnd D j n := by
  have := p.pos
  refine ⟨p.pos,?_,?_,?_,seen⟩
  · rw [same n le_rfl]
    exact p.high.trans_le hi
  · intro r l
    rw [same r l.le,same n le_rfl]
    exact p.diff r l
  have prior := same (n - 1) (by omega)
  rw [show j + 1 + (n - 1) = j + n by omega,show i + 1 + (n - 1) = i + n by omega] at prior
  rw [prior,same n le_rfl]
  exact p.rise
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma liftFresh (row : BaseRow w C e B M z m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    ∃ j, NewEnd (weight e) j n ∧ weight e j = m ∧
      ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + 1 + r) := by
  obtain ⟨u,hit⟩ := row.maxSeen
  have go (N : ℕ) := h.raiseNew p (u := u) (by rwa [hit]) N
  obtain ⟨j,_,le,same⟩ := go 0
  have eq := le_antisymm (row.top j) (hit.ge.trans le)
  refine ⟨j,p.copy ((row.top i).trans eq.ge) same ?_,eq,same⟩
  intro N
  obtain ⟨a,l,ha,d⟩ := go N
  refine ⟨a,l,?_⟩
  intro r hr
  cases r with
  | zero => exact (le_antisymm (row.top a) (hit.ge.trans ha)).trans eq.symm
  | succ r =>
    change weight e (a + (r + 1)) = weight e (j + (r + 1))
    rw [show a + (r + 1) = a + 1 + r by omega,show j + (r + 1) = j + 1 + r by omega,
      d _ (by omega),same _ (by omega)]
lemma prefixRise (d : Interior w C e B M z v m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    weight e (i + 1) = z ∧ weight e (i + 2) = v := by
  obtain ⟨j,q,top,copy⟩ := h.liftFresh d.row p low
  have := d.lt
  have := d.below
  have := p.pos
  obtain ⟨a,_,a0,a1,a2⟩ := h.highTriple d.toFirstRise d.row.maximum (by omega) 0
  have s : NewEnd (weight e) a 1 :=
    ⟨by decide,show weight e (a + 2) < weight e a by omega,
      fun r l => by rw [show r = 0 by omega]; exact ne_of_lt (show weight e (a + 1) < weight e (a + 2) by omega),
      show weight e (a + 1) < weight e (a + 2) by omega,d.row.short _ (by decide)⟩
  have left (r : ℕ) (l : r ≤ n) : weight e (j + 1 + r) < weight e a := by
    rw [copy r l,a0]
    exact low r l
  have right (r : ℕ) (l : r ≤ 1) : weight e (a + 1 + r) < weight e j := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a1 (by omega)
    exact lt_of_eq_of_lt a2 (by omega)
  have eq := h.sameNew q s left right
  exact ⟨(copy 0 (by omega)).symm.trans ((eq 0 (by omega) (by decide)).trans a1),
    (copy 1 (by omega)).symm.trans ((eq 1 (by omega) le_rfl).trans a2)⟩
lemma onlyValley (d : Interior w C e B M z v m)
    (p : Triple (weight e) a b c) (lo : b < c) (hi : c < a) : b = z ∧ c = v := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  have := d.row.top i
  have path : Ascent (weight e) i 1 := by
    refine ⟨by decide,show weight e (i + 2) < weight e i by omega,?_,d.row.short _ (by decide)⟩
    intro r l
    rw [show r = 0 by omega]
    change weight e (i + 1) < weight e (i + 2)
    omega
  have low (r : ℕ) (l : r ≤ 1) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  have := h.prefixRise d path.newEnd low
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma abovePair (row : Preferred w C e z)
    (p : CurlingWords.Pair (weight e) a b) (diff : a ≠ b) (high : z < b) :
    Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ := h.localBase row g g.twoLocal (show x 0 ≠ x 1 by omega)
    (show z < x 1 by omega)
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma aboveFour (d : FirstRise w C e B M z v m) (p : CurlingWords.Pair (weight e) a b)
    (diff : a ≠ b) (high : z < b) (lead : a ≠ z) : Four (weight e) a b z v := by
  obtain ⟨x,i,o,l,r,u,g⟩ := h.pickTriple (h.abovePair d.row.toPreferred p diff high)
  have loc := h.threeLocal g (by omega)
  have last := h.nextUp d g loc (by decide) (show z < x 1 by omega) u
  intro N
  obtain ⟨j,k,eq⟩ := o N
  exact ⟨j,k,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,
    (eq 2 (by decide)).trans u,(eq 3 (by decide)).trans last⟩

theorem descent (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (high : v < a) (lo : z < b) (lt : b < a) :
    b = v := by
  by_contra ne
  have := d.lt
  obtain ⟨i,_,i0,i1,i2,i3⟩ := h.aboveFour d.toFirstRise p lt.ne' lo (by omega) 0
  have := d.row.top i
  have path : NewEnd (weight e) i 2 := by
    refine ⟨by decide,show weight e (i + 3) < weight e i by omega,?_,
      show weight e (i + 2) < weight e (i + 3) by omega,d.row.short _ le_rfl⟩
    intro r l
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · change weight e (i + 1) ≠ weight e (i + 3)
      omega
    change weight e (i + 2) ≠ weight e (i + 3)
    omega
  have low (r : ℕ) (l : r ≤ 2) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    · exact lt_of_eq_of_lt i2 (by omega)
    exact lt_of_eq_of_lt i3 (by omega)
  have := (h.prefixRise d path low).1
  omega
lemma lowFollowing (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (high : z < a) (lo : b < z) :
    ∃ y, Triple (weight e) a b y ∧ a ≤ y ∧ FirstPay w C e B z b y := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have ne : x 2 ≠ z := by
    intro eq
    rw [eq] at tr
    exact lo.ne (h.onlyValley d tr lo high).1
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [r] at pay
  refine ⟨_,tr,?_,pay⟩
  by_contra! small
  exact lo.ne (h.onlyValley d tr (h.first_le pay).2.1 small).1
lemma topFromLow (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) m b) (lo : b < z) :
    Triple (weight e) m b m ∧ FirstPay w C e B z b m := by
  obtain ⟨y,tr,le,pay⟩ := h.lowFollowing d p (d.lt.trans d.below) lo
  obtain ⟨i,_,_,_,eq⟩ := tr 0
  have same := le_antisymm (eq.ge.trans (d.row.top _)) le
  rw [same] at tr pay
  exact ⟨tr,pay⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i j k m n r t u v y z : ℕ}
def gapDepth (B M : ℤ) := (cutoff B M).toNat + 8
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem flipUnique (p : FirstPay w C e B z a y) (q : FirstPay w C e B z b y)
    (l : a < z) (r : b < z) (hi : z < y) : a = b := by
  have eq := CurlingRotation.ForkList.unique (h.clip_flip p.clip l hi) (h.clip_flip q.clip r hi)
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := q.pay
  exact (h.count_eq _ _).mp eq

theorem uniqueLow (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) m a) (q : CurlingWords.Pair (weight e) m b)
    (l : a < z) (r : b < z) : a = b :=
  h.flipUnique (h.topFromLow d p l).2 (h.topFromLow d q r).2 l r (d.lt.trans d.below)
lemma headTwo (d : Interior w C e B M z v m)
    (p : Triple (weight e) m a b) (q : CurlingWords.Pair (weight e) m b)
    (l : a < m) (r : b < m) : (a = z ∨ a = v) ∧ a ≠ b := by
  have pair : CurlingWords.Pair (weight e) m a := (threeOften p).pair (i := 0) (by decide)
  have diff : a ≠ b := by
    obtain ⟨i,_,i0,i1,i2⟩ := p 0
    intro same
    have lt := h.ordered i 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact i1.trans (same.trans i2.symm))
    omega
  refine ⟨?_,diff⟩
  rcases lt_trichotomy a z with low|yes|high
  · rcases lt_or_gt_of_ne diff with up|down
    · exact Or.inl (h.onlyValley d p up r).1
    exact False.elim (diff (h.uniqueLow d pair q low (down.trans low)))
  · exact Or.inl yes
  exact Or.inr (h.descent d pair d.below high l)
lemma afterLong (d : Interior w C e B M z v m)
    (seen : Seen (weight e) i (n + 1)) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) (k : ℕ) (len : k + 2 ≤ n)
    (big : (cutoff B M).toNat < n - k + 1) :
    Triple (weight e) m (weight e (i + k)) (weight e (i + (k + 1))) := by
  have short : Seen (weight e) (i + k) (n - k + 1) := by
    apply (Often.shift seen (i := k) (k := n - k + 1) (by omega)).change
    intro r _
    exact congrArg (weight e) (Nat.add_assoc i k r).symm
  have end_ : weight e (i + k + (n - k)) = m := by
    rwa [show i + k + (n - k) = i + n by omega]
  have low (r : ℕ) (l : r < n - k) :
      weight e (i + k + r) < weight e (i + k + (n - k)) := by
    rw [end_,Nat.add_assoc]
    exact first _ (by omega)
  obtain ⟨j,hi,copy⟩ := h.afterLarge short low (Or.inl big)
  have mx := le_antisymm (d.row.top _) (end_.ge.trans hi)
  have left : weight e (j + 1) = weight e (i + k) := copy 0 (by omega)
  have right : weight e (j + 2) = weight e (i + (k + 1)) :=
    (copy 1 (by omega)).trans (congrArg (weight e) (Nat.add_assoc _ _ _))
  have tr := d.row.triple j
  rwa [mx,left,right] at tr

theorem gapBound (d : Interior w C e B M z v m)
    (seen : Seen (weight e) i (n + 1)) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) : n < gapDepth B M := by
  unfold gapDepth
  by_contra! big
  have tr (k : ℕ) (le : k ≤ 6) := h.afterLong d seen first last k (by omega) (by omega)
  have step (k : ℕ) (le : k ≤ 5) :=
    h.headTwo d (tr k (by omega))
      ((threeOften (tr (k + 1) (by omega))).pair (i := 0) (by decide))
      (first k (by omega)) (first (k + 1) (by omega))
  apply h.cube_free i 2 (by decide)
  intro k l
  have := step k (by omega)
  have d1 := step (k + 1) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega] at d1
  have := step (k + 2) (by omega)
  rw [Nat.add_assoc i k 2]
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
def reach (B M : ℤ) := 16 * gapDepth B M + 128

theorem Layout.longReady (h : Layout w A C R S B M L) :
    ∃ e z m, Stream w A C R S B M L e ∧ BaseRow w C e B M z m ∧
      Settled (weight e) (reach B M) := by
  obtain ⟨e,u⟩ := h.stream
  obtain ⟨e',g,steady⟩ := u.settle (reach B M)
  obtain ⟨z,pref⟩ := g.preferred
  obtain ⟨m,seen,top⟩ := g.topLabel
  exact ⟨e',z,m,g,⟨pref,seen,top,fun i => steady.short i (by unfold reach gapDepth; omega)⟩,steady⟩

structure Spaced (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Interior w C e B M z v m where
  fixed : Settled (weight e) (reach B M)
  near : ∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m

def SpacedSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (InteriorSpec w C e B M z v m) ∧
  (Settled (weight e) (reach B M)) ∧
  (∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m)

lemma Spaced.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Spaced w C e B M z v m ↔ SpacedSpec w C e B M z v m := by
  unfold SpacedSpec
  simp only [← Interior.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩

theorem Stream.spaced (h : Stream w A C R S B M L e) (d : Interior w C e B M z v m)
    (fixed : Settled (weight e) (reach B M)) : Spaced w C e B M z v m := by
  refine ⟨d,fixed,?_⟩
  intro i
  obtain ⟨a,l,hit⟩ := d.row.maximum i
  have ex : ∃ n, weight e (i + n) = m := ⟨a - i,by rwa [show i + (a - i) = a by omega]⟩
  obtain ⟨n,last,first⟩ := leastIndex _ ex
  refine ⟨n,?_,last⟩
  by_contra! big
  let k := gapDepth B M
  let j := i + (n - k)
  have nk : k ≤ n := big
  have end_ : weight e (j + k) = m := by
    rwa [show j + k = i + n by unfold j k; omega]
  have low (r : ℕ) (l : r < k) : weight e (j + r) < m := by
    apply lt_of_le_of_ne (d.row.top _)
    rw [show j + r = i + (n - k + r) by unfold j; omega]
    exact first _ (by omega)
  exact (lt_irrefl k) (h.gapBound d (fixed.short j (by unfold reach k; omega)) low end_)
namespace Spaced
variable (d : Spaced w C e B M z v m)
include d
lemma seen (i : ℕ) (len : n ≤ 16 * gapDepth B M + 128) : Seen (weight e) i n :=
  d.fixed.short i len
lemma firstAfter (p : ℕ → Prop) (hit : p m) (i : ℕ) :
    ∃ n, n < gapDepth B M ∧ p (weight e (i + n)) ∧ ∀ r, r < n → ¬ p (weight e (i + r)) := by
  obtain ⟨k,l,top⟩ := d.near i
  obtain ⟨n,yes,no⟩ := leastIndex (fun j => p (weight e (i + j))) ⟨k,by rwa [top]⟩
  have le : n ≤ k := le_of_not_gt fun lt => no k lt (by rwa [top])
  exact ⟨n,by omega,yes,no⟩
lemma before (p : ℕ → Prop) (hit : p m) (late : gapDepth B M ≤ i) :
    ∃ j n, j + 1 + n = i ∧ n < gapDepth B M ∧ p (weight e j) ∧
      ∀ r, r < n → ¬ p (weight e (j + 1 + r)) := by
  obtain ⟨k,l,top⟩ := d.near (i - gapDepth B M)
  let t := gapDepth B M - k - 1
  have yes : p (weight e (i - (t + 1))) := by
    rwa [show i - (t + 1) = i - gapDepth B M + k by unfold t; omega,top]
  obtain ⟨n,ok,no⟩ := leastIndex (fun r => p (weight e (i - (r + 1)))) ⟨t,yes⟩
  have le : n ≤ t := le_of_not_gt fun lt => no t lt yes
  have size : n < gapDepth B M := by unfold t at le; omega
  refine ⟨i - (n + 1),n,by omega,size,ok,?_⟩
  intro r lt
  rw [show i - (n + 1) + 1 + r = i - (n - 1 - r + 1) by omega]
  exact no _ (by omega)
end Spaced
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k m n r t u v y z : ℕ}

structure Crossing (D : ℕ → ℕ) (v m b i n : ℕ) : Prop where
  path : Ascent D i n
  high : D i = m
  last : D (i + 1 + n) = b
  low : ∀ r, r < n → D (i + 1 + r) ≤ v
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma noLowerHigh (d : Spaced w C e B M z v m)
    (l : v < weight e i) (pos : 0 < n) (fit : n < gapDepth B M) (end_ : weight e (i + n) < m)
    (small : ∀ r, r < n → weight e (i + r) < weight e (i + n)) : False := by
  obtain ⟨u,hit⟩ := d.row.maxSeen
  obtain ⟨j,hi,copy⟩ := h.afterLarge (d.seen i (by omega)) small (Or.inr ⟨u,by rwa [hit]⟩)
  have first : weight e (j + 1) = weight e i := copy 0 (by omega)
  have lt : weight e i < weight e j := (small 0 pos).trans_le hi
  have seen := d.row.pair j
  rw [first] at seen
  exact l.ne' (h.descent d.toInterior seen (l.trans lt) (d.lt.trans l) lt)
lemma crossing (d : Spaced w C e B M z v m)
    (p : Present (weight e) b) (l : v < b) (r : b < m) :
    ∃ i n, Crossing (weight e) v m b i n := by
  obtain ⟨a,late,eq⟩ := p (gapDepth B M)
  obtain ⟨i,k,len,room,top,rest⟩ := d.before (fun x => b < x) r late
  obtain ⟨n,last,no⟩ := leastIndex (fun n => weight e (i + 1 + n) = b) ⟨k,by rwa [len]⟩
  have le : n ≤ k := le_of_not_gt (fun lt => no k lt (by rwa [len]))
  have small (j : ℕ) (lt : j < n) : weight e (i + 1 + j) < b :=
    lt_of_le_of_ne (le_of_not_gt (rest j (by omega))) (no j lt)
  have pos : 0 < n := by
    by_contra! zero
    have first : weight e (i + 1) = b := by rwa [show n = 0 by omega,Nat.add_zero] at last
    have pair := d.row.pair i
    rw [first] at pair
    exact l.ne' (h.descent d.toInterior pair (l.trans top) (d.lt.trans l) top)
  have path : Ascent (weight e) i n :=
    ⟨pos,by rwa [last],by rw [last]; exact small,d.seen _ (by omega)⟩
  have low (j : ℕ) (lt : j < n) : weight e (i + 1 + j) ≤ v := by
    by_contra! high
    have toEnd : weight e (i + 1 + j + (n - j)) = b := by
      rwa [show i + 1 + j + (n - j) = i + 1 + n by omega]
    apply h.noLowerHigh d high (n := n - j) (by omega) (by omega) (by rwa [toEnd])
    intro u hu
    rw [toEnd,Nat.add_assoc (i + 1) j u]
    exact small _ (by omega)
  have high (j : ℕ) (lt : j ≤ n) : weight e (i + 1 + j) < m := by
    rcases lt.eq_or_lt with same|less
    · rwa [same,last]
    exact (small j less).trans r
  obtain ⟨u,v',mx,copy⟩ := h.liftFresh d.row path.newEnd high
  have same := (copy _ le_rfl).trans last
  have below (j : ℕ) (lt : j < n) : weight e (u + 1 + j) ≤ v :=
    le_of_eq_of_le (copy j lt.le) (low j lt)
  exact ⟨u,n,⟨pos,v'.high,fun j lt => lt_of_le_of_lt (below _ lt) (by rwa [same]),v'.seen⟩,
    mx,same,below⟩
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C E H : Marker} {R S : Row} {B M L N : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k n u t v z : ℕ}

structure Flag (D : ℕ → ℕ) (z v u : ℕ) : Prop where
  lt : z < v
  high : v < D u
  first : D (u + 1) = z
  last : D (u + 2) = v
  seen : Seen D u 3

structure SpanTo (D : ℕ → ℕ) (z v t i k : ℕ) : Prop where
  pos : 0 < k
  start : v < D i
  first : D (i + 1) = v
  low : ∀ r, r < k → D (i + 1 + r) ≤ v
  high : v < t
  last : D (i + 1 + k) = t
  left : D (i + 1 + k + 1) = z
  right : D (i + 1 + k + 2) = v
  seen : Seen D i (k + 2 + 2)
lemma Flag.ascent (p : Flag D z v u) : Ascent D u 1 := by
  refine ⟨by decide,lt_of_eq_of_lt p.last p.high,?_,p.seen⟩
  intro r l
  rw [show r = 0 by omega]
  change D (u + 1) < D (u + 2)
  rw [p.first,p.last]
  exact p.lt
lemma endingLate (h : LateWord w H) (live : E.recurs w) (le : H.len ≤ E.len)
    (final_ : H.ends w E.stop)
    (fits : ∀ t x, N ≤ t → E.ends w t → H.ends w x → x < t → x ≤ t - E.len) :
    OnlyAtEnd w H E N := by
  obtain ⟨K,hard⟩ := h.hard
  have last (t : ℤ) (p : E.ends w t) : H.ends w t := final_.transfer p le
  refine ⟨⟨live,h.pos.trans_le le,?_,max K N,?_⟩,last,fits⟩
  · have eq := final_ (-1) (by have := h.pos; omega) (by omega)
    rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
    exact eq.symm
  intro t l p d sq
  have hit := last t p
  have prior := hit.transfer sq.tail.flip (hard _ (by omega) hit d sq)
  have := sq.1
  have := fits t _ (by omega) p prior (by omega)
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanLive (p : Seen (weight e) i (n + 2)) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + (n + 2) = i + 1 + n + 1 by omega]
  omega
lemma flagBlock (p : Flag (weight e) z v u) (l : weight e (b + 1) = z)
    (r : weight e (b + 2) = v) :
    e (u + 3) - e (u + 1) = e (b + 3) - e (b + 1) ∧
      Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1)) := by
  have left := p.first.trans l.symm
  have right := p.last.trans r.symm
  have a1 := ((h.literal _ _).mpr left).1
  have a2 := ((h.literal _ _).mpr right).1
  change e (u + 2) - e (u + 1) = e (b + 2) - e (b + 1) at a1
  change e (u + 3) - e (u + 2) = e (b + 3) - e (b + 2) at a2
  refine ⟨by omega,?_⟩
  have pair := h.printedCopy (i := u + 1) (j := b + 1) (n := 2) (by
    intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact left
    exact right)
  change Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1) + C.len) at pair
  exact pair.sub (by have := h.layout.best.right.pos; omega)
lemma flagEnd (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v t i k)
    (le : weight e u ≤ t) :
    (crest A S e u 1).len ≤ (crest A S e i (k + 2)).len ∧
    (crest A S e u 1).ends w (crest A S e i (k + 2)).stop := by
  let b := i + 1 + k
  have hi : weight e u ≤ weight e b := le.trans d.last.ge
  have cp := (h.highIff u b).mpr hi
  have room := h.thresholdRoom (i := i + 1) (n := k) hi
  change e (u + 1) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 1)) - e (i + 1) + C.len at room
  rw [show i + 1 + (k + 1) = b + 1 by unfold b; omega] at room
  have left := h.crestSpan i (k + 2)
  change e (i + 1 + (k + 2) + 1) - e (i + 1) + C.len ≤ e (i + 1 + (k + 2) + 1) -
    (e i + S.span) + A.len at left
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega] at left
  obtain ⟨len,tail⟩ := h.flagBlock p (b := b) d.left d.right
  change e (u + 3) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 2) + 1) - (e i + S.span) +
    A.len ∧ Tail w w (e (u + 3)) (e (i + 1 + (k + 2) + 1)) (e (u + 3) - (e u + S.span) + A.len)
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega]
  refine ⟨by omega,?_⟩
  change Tail w w (e (u + 1)) (e (b + 1)) (e (u + 1) - (e u + S.span) + A.len) at cp
  intro j lo up
  by_cases right : e (u + 1) ≤ e (u + 3) + j
  · exact tail j (by omega) up
  have eq := cp (e (u + 3) - e (u + 1) + j) (by omega) (by omega)
  rwa [show e (u + 1) + (e (u + 3) - e (u + 1) + j) = e (u + 3) + j by omega,
    show e (b + 1) + (e (u + 3) - e (u + 1) + j) = e (b + 3) + j by omega] at eq
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {a b c i j k n r u v y z : ℕ}
def flagLimit (A : Marker) (S : Row) (e : ℕ → ℤ) (u i k : ℕ) :=
  e 1 + (crest A S e u 1).len + (crest A S e i (k + 2)).len
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma placedHigh (g : Placed w A S e i n a) (pos : 0 < a) :
    weight e i ≤ weight e (a - 1) := by
  rw [← h.highIff,show a - 1 + 1 = a by omega]
  exact g.start
lemma noEarlierFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (f : Placed w A S e u 1 b) (pb : 0 < b) (lt : b + 2 < a + (k + 2) + 1) :
    b + 2 < a := by
  have ha := d.start.trans_le (h.placedHigh g pa)
  have hb := p.high.trans_le (h.placedHigh f pb)
  have f0 : weight e b = z := (f.steps 0 (by decide)).trans p.first
  have f1 : weight e (b + 1) = v := (f.steps 1 le_rfl).trans p.last
  have g0 : weight e a = v := (g.steps 0 (by omega)).trans d.first
  have := p.lt
  by_contra! bad
  by_cases low : b < a
  · rcases show a - 1 = b ∨ a - 1 = b + 1 by omega with eq|eq
    · rw [eq] at ha
      omega
    rw [eq] at ha
    omega
  by_cases same : b = a
  · subst b
    omega
  have prior := g.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at prior
  have bound := d.low (b - 1 - a) (by omega)
  omega

theorem terminalFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (le : weight e u ≤ y) :
    OnlyAtEnd w (crest A S e u 1) (crest A S e i (k + 2)) (flagLimit A S e u i k) := by
  obtain ⟨room,last⟩ := h.flagEnd p d le
  have flag := h.crestLate p.ascent
  apply endingLate flag (h.spanLive d.seen) room last
  intro t x l cp f lt
  by_contra! bad
  unfold flagLimit at l
  have := flag.pos
  obtain ⟨a,pa,ea,left,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  change e (b + 2) = x at eb
  have early := h.noEarlierFlag p d g pa h' pb (h.inc.lt_iff_lt.mp (by omega))
  have before := h.inc early
  have : e (b+1+1) = e (b+2) := rfl
  have clean := (h.cleanThreshold i).2.2 _ _ g.start (h.step (b + 1)).hit before
  omega
lemma placedLow (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (q : SpanTo (weight e) z v c j n) (f : Placed w A S e j (n + 2) b)
    (end_ : a + (k + 2) + 1 = b + (n + 2) + 1) : a ≤ b := by
  by_contra! bad
  have hi := d.start.trans_le (h.placedHigh g pa)
  have eq := f.steps (a - 1 - b) (by omega)
  rw [show b + (a - 1 - b) = a - 1 by omega] at eq
  have := q.low (a - 1 - b) (by omega)
  omega

theorem sameSpan (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (q : SpanTo (weight e) z v c j n) (l : weight e u ≤ y) (r : weight e u ≤ c) :
    k = n ∧ y = c ∧ ∀ b, b < k → weight e (i + 1 + b) = weight e (j + 1 + b) := by
  obtain ⟨t,lt,rt,cp,f⟩ := OnlyAtEnd.join h.layout.best (h.terminalFlag p d l)
    (h.terminalFlag p q r) (h.crestRoom _ _)
  have := (h.crestLate p.ascent).pos
  unfold flagLimit at lt rt
  obtain ⟨a,pa,ea,_,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  have end_ := h.inc.injective (ea.trans eb.symm)
  have eq := le_antisymm (h.placedLow d g pa q h' end_) (h.placedLow q h' pb d g end_.symm)
  have size : k = n := by omega
  subst n
  subst b
  have same (r : ℕ) (hr : r ≤ k) :
      weight e (i + 1 + r) = weight e (j + 1 + r) :=
    (g.steps r (by omega)).symm.trans (h'.steps r (by omega))
  exact ⟨rfl,d.last.symm.trans ((same k le_rfl).trans q.last),fun b l => same b l.le⟩
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i k m n q r u v z : ℕ}

structure Across (x : ℕ → ℕ) (v n : ℕ) : Prop where
  size : 2 ≤ n
  start : v < x 0
  first : x 1 = v
  low : ∀ r, 0 < r → r < n → x r ≤ v
  high : v < x n
lemma Across.copy (d : Across x v n) (eq : ∀ i, i < n + 1 → y i = x i) : Across y v n := by
  have := d.size
  exact ⟨d.size,by rw [eq 0 (by omega)]; exact d.start,(eq 1 (by omega)).trans d.first,
    fun i l r => le_of_eq_of_le (eq _ (by omega)) (d.low _ l r),
    by rw [eq n (by omega)]; exact d.high⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma shortGap (d : Interior w C e B M z v m)
    (g : Chosen w C e B x a 3) (mid : x 1 = v) (high : v < x 2)
    (pay : F3Trace.Window w C e (a + 3) j p s f B 2 1) : False := by
  have := pay.fits
  have hi := h.after pay (by decide)
  rw [show a + 3 - 2 + 1 = a + 2 by omega,show a + 3 + 1 - 3 * 2 = a - 2 by omega] at hi
  have prev := h.trail pay (i := a - 1) (by omega) (by omega)
  have cmp := h.trail pay (i := a) (by omega) (by omega)
  rw [show a - 1 + 2 = a + 1 by omega,g.text 1 (by decide),mid] at prev
  have tr := d.row.triple (a - 2)
  rw [show a - 2 + 1 = a - 1 by omega,show a - 2 + 2 = a by omega,prev,cmp] at tr
  have up : v < weight e (a + 2) := by rw [g.text 2 (by decide)]; exact high
  exact d.lt.ne' (h.onlyValley d tr up hi).1
lemma afterGap (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 1))
    (gap : Across x v n) : x (n + 1) = z := by
  have sz := gap.size
  have end_ := gap.high
  have prior := gap.low (n - 1) (by omega) (by omega)
  have := d.lt
  refine h.localBase d.row.toPreferred g ?_ (by
    rw [show n + 1 - 2 = n - 1 by omega,show n + 1 - 1 = n by omega]
    omega) (by rw [show n + 1 - 1 = n by omega]; omega)
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases tiny : n = 2
  · subst n
    have two : q = 2 := by omega
    have one : r = 1 := by omega
    subst q
    subst r
    exact h.shortGap d g gap.first gap.high pay
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
lemma afterGapZ (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 2))
    (gap : Across x v n) (last : x (n + 1) = z) : x (n + 2) = v := by
  have sz := gap.size
  have end_ := gap.high
  have := d.lt
  refine h.nextUp d.toFirstRise g ?_ (by omega) (by rw [show n + 2 - 2 = n by omega]; omega)
    (by rwa [show n + 2 - 1 = n + 1 by omega])
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases full : n = q
  · subst q
    have cp := test.copies 1 (by omega) (by omega)
    rw [gap.first,show 1 + n = n + 1 by omega,last] at cp
    omega
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
def GapSeen (D : ℕ → ℕ) (v t k : ℕ) :=
  ∃ x, Often D x (k + 1 + 1) ∧ Across x v (k + 1) ∧ x (k + 1) = t
lemma GapSeen.first (d : GapSeen D v t k) :
    ∃ a, v < a ∧ CurlingWords.Pair D a v := by
  obtain ⟨x,o,p,_⟩ := d
  have := p.size
  have pair := o.pair (i := 0) (by omega)
  change CurlingWords.Pair _ (x 0) (x 1) at pair
  rw [p.first] at pair
  exact ⟨_,p.start,pair⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma flagOf (d : FirstRise w C e B M z v m)
    (p : Present (weight e) t) (gt : v < t) :
    ∃ u, Flag (weight e) z v u ∧ weight e u = t := by
  obtain ⟨u,_,hit,l,r⟩ := h.highTriple d p (d.lt.trans gt) 0
  exact ⟨u,⟨d.lt,by omega,l,r,d.row.short _ (by decide)⟩,hit⟩

theorem spanOf (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    ∃ i, SpanTo (weight e) z v t i k := by
  obtain ⟨x,o,u,hit⟩ := p
  have := u.size
  obtain ⟨y,word,copy,least⟩ := o.walk h.finite (price w C e B) (k := k + 2 + 2) (by omega)
  have gap := u.copy copy
  obtain ⟨_,_,g⟩ := h.chooseWord (word.shortenWord (k := k + 1 + 1 + 1) (by omega))
    (least _ le_rfl (by omega)) 0
  have left := h.afterGap d g gap
  obtain ⟨_,_,g'⟩ := h.chooseWord word (least (k + 1 + 2) (by omega) (by omega)) 0
  have right := h.afterGapZ d g' gap left
  obtain ⟨i,_,text⟩ := word 0
  have last := (copy (k + 1) (by omega)).trans hit
  have start : v < weight e i := lt_of_lt_of_eq gap.start (text 0 (by omega)).symm
  refine ⟨i,by omega,start,(text 1 (by omega)).trans gap.first,?_,
    lt_of_lt_of_eq gap.high last,?_,?_,?_,word.change (fun r hr => (text r hr).symm)⟩
  · intro r l
    rw [show i + 1 + r = i + (r + 1) by omega,text _ (by omega)]
    exact gap.low _ (by omega) (by omega)
  · rw [show i + 1 + k = i + (k + 1) by omega,text _ (by omega),last]
  · rw [show i + 1 + k + 1 = i + (k + 1 + 1) by omega,text _ (by omega),left]
  rw [show i + 1 + k + 2 = i + (k + 1 + 2) by omega,text _ (by omega),right]

theorem commonGap (d : Interior w C e B M z v m)
    (p : GapSeen (weight e) v t k) (q : GapSeen (weight e) v y n) :
    k = n ∧ t = y := by
  obtain ⟨i,g⟩ := h.spanOf d p
  obtain ⟨j,f⟩ := h.spanOf d q
  have live : Present (weight e) (min t y) := by
    rcases le_total t y with l|r
    · rw [min_eq_left l,← g.last]
      exact d.row.present _
    rw [min_eq_right r,← f.last]
    exact d.row.present _
  obtain ⟨u,flag,eq⟩ := h.flagOf d.toFirstRise live (lt_min g.high f.high)
  obtain ⟨one,two,_⟩ := h.sameSpan flag g f (by rw [eq]; exact min_le_left _ _)
    (by rw [eq]; exact min_le_right _ _)
  exact ⟨one,two⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
lemma Chosen.bigSlot (g : Chosen w C e B x i n) (long : 2 ≤ q) (fit : q ≤ n)
    (cmp : x (n - q) = a) (next : x (n - q + 1) = b) :
    Slot e (i + n) q 1 1 a b := by
  refine ⟨rfl,?_,?_⟩
  · rw [show i + n - q = i + (n - q) by omega,g.text _ (by omega),cmp]
  have eq : slotIndex (i + n) q 1 = i + (n - q + 1) := by
    simp only [slotIndex,second,ite_eq_right (show q ≠ 1 by omega),ite_eq_right (by decide : 1 ≠ 0)]
    omega
  rw [eq,g.text _ (by omega),next]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectHigher (sel : Selection w C e B 1 a b t) : a < t := by
  obtain ⟨i,d,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,pay,rfl,_⟩ := d.hit
  exact h.higher pay
lemma fourLocal (g : Chosen w C e B x i 4) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (i + 4) := by
  intro _ _ _ _ q _ d
  have := d.pos
  have := d.small
  have := g.fit _ _ _ _ _ _ d
  by_contra bad
  have two : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest g d (by decide)).copies 0 (by omega) (by decide))
lemma fiveLong (g : Chosen w C e B x i 5) (ne : x 0 ≠ x 2) (diff : x 1 ≠ x 4)
    (d : F3Trace.Window w C e (i + 5) j p s f B q r) (long : 2 ≤ q) : q = 2 ∧ r = 1 := by
  have test := h.chosenTest g d long
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · refine ⟨rfl,?_⟩
    by_contra bad
    exact ne (test.copies 0 (by omega) (by decide))
  exact False.elim (diff (test.copies 1 (by omega) (by decide)))

theorem fiveUp (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a v z) (gt : z < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = v ∧ x 2 = z ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = v := c 1 (by decide)
  have h2 : x 2 = z := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide)
    (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨i,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    rw [← h4]
    exact h.wordDouble g (by decide) (show x 4 ≤ x 3 by omega)
  have diff : x 5 ≠ v := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,Or.resolve_left (h.byOther d.row.toPreferred g ne d.pick ?_) diff⟩
  intro j p s f q r pay
  by_cases one : q = 1
  · subst q
    rcases pay.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g pay).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) h4)
  have := pay.pos
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) pay (by omega)
  exact Or.inr (g.bigSlot (by decide) (by decide) h3 h4)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma forcedGap (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a v) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) ∧ GapSeen (weight e) v (x 5) 4 := by
  obtain ⟨x,o,a0,a1,a2,a3,a4,sel⟩ := h.fiveUp d.toFirstRise
    (h.abovePair d.row.toPreferred p gt.ne' d.lt) (d.lt.trans gt)
  refine ⟨x,o,a3,a4,sel,x,o,⟨by decide,lt_of_lt_of_eq gt a0.symm,a1,?_,h.selectHigher sel⟩,rfl⟩
  intro r lo hi
  have := d.lt
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega with rfl|rfl|rfl|rfl
  all_goals omega

theorem gapFour (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    k = 4 ∧ Selection w C e B 1 v z t ∧ Triple (weight e) v z t := by
  obtain ⟨a,gt,pair⟩ := p.first
  obtain ⟨x,o,l,r,sel,q⟩ := h.forcedGap d pair gt
  obtain ⟨size,last⟩ := h.commonGap d p q
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [l,r] at tr
  rw [last]
  exact ⟨size,sel,tr⟩
lemma intoGap (d : Spaced w C e B M z v m) (first : weight e i = v)
    (low : ∀ r, r < k → weight e (i + r) ≤ v)
    (gt : v < weight e (i + k)) (lt : weight e (i + k) < m) :
    GapSeen (weight e) v (weight e (i + k)) k := by
  have pos : 0 < k := by
    by_contra! zero
    rw [show k = 0 by omega,Nat.add_zero,first] at gt
    omega
  obtain ⟨n,l,hit⟩ := d.near i
  have bound : k ≤ n := by
    by_contra! small
    have := low n small
    omega
  obtain ⟨u,top⟩ := d.row.maxSeen
  obtain ⟨j,high,copy⟩ := h.afterLarge (n := k) (d.seen i (by omega))
    (fun r hr => (low r hr).trans_lt gt) (Or.inr ⟨u,by rwa [top]⟩)
  refine ⟨fun r => weight e (j + r),d.seen j (by omega),⟨by omega,gt.trans_le high,(copy 0 (by omega)).trans first,
    ?_,?_⟩,?_⟩
  · intro r l r'
    rw [show j + r = j + 1 + (r - 1) by omega,copy _ (by omega)]
    exact low _ (by omega)
  · rwa [show j + (k + 1) = j + 1 + k by omega,copy k le_rfl]
  change weight e (j + (k + 1)) = weight e (i + k)
  rw [show j + (k + 1) = j + 1 + k by omega,copy k le_rfl]

theorem gapTop (d : Spaced w C e B M z v m) (p : GapSeen (weight e) v t k) : t = m := by
  obtain ⟨_,sel,tr⟩ := h.gapFour d.toInterior p
  obtain ⟨i,_,i0,i1,i2⟩ := tr 0
  have := d.row.top (i + 2)
  have := h.selectHigher sel
  by_contra ne
  have low (r : ℕ) (l : r < 2) : weight e (i + r) ≤ v := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact i0.le
    exact i1.le.trans d.lt.le
  have shorter := h.intoGap d i0 low (by omega) (by omega)
  have bad := (h.gapFour d.toInterior shorter).1
  omega

theorem noPenult (d : Spaced w C e B M z v m) (p : Present (weight e) t)
    (gt : v < t) (lt : t < m) : False := by
  obtain ⟨i,n,q⟩ := h.crossing d p gt lt
  have := q.path.pos
  have low (r : ℕ) (le : r ≤ n) : weight e (i + 1 + r) < m := by
    rcases le.eq_or_lt with eq|l
    · rwa [eq,q.last]
    exact (q.low r l).trans_lt d.below
  have first := (h.prefixRise d.toInterior q.path.newEnd low).2
  have rest (r : ℕ) (l : r < n - 1) : weight e (i + 2 + r) ≤ v := by
    rw [show i + 2 + r = i + 1 + (r + 1) by omega]
    exact q.low _ (by omega)
  have last : weight e (i + 2 + (n - 1)) = t := by
    rw [show i + 2 + (n - 1) = i + 1 + n by omega,q.last]
  have hit := h.gapTop d (h.intoGap d first rest (by omega) (by omega))
  omega
end Stream
end Isolated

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
lemma lateHigher (d : LateSplit w C e a b) : a < b := by
  obtain ⟨_,_,_,rfl,rfl,g,lt⟩ := d
  exact h.clippedHigher g lt
lemma latePrice (d : LateSplit w C e a b) : price w C e B a < price w C e B b := by
  obtain ⟨_,_,_,rfl,rfl,g,_⟩ := d
  exact h.forkPrice g
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
lemma extendLate (l : LateSplit w C e a b) (r' : LateSplit w C e b c) :
    LateSplit w C e a c := by
  obtain ⟨i,u,j,rfl,rfl,g,lt⟩ := l
  obtain ⟨v,n,k,eq,rfl,d,late⟩ := r'
  have cp := h.moveFork d (x := n) (y := u) rfl eq
  have := ((h.literal _ _).mpr eq).1
  have low := h.clippedHigher g lt
  obtain ⟨_,after,room,_⟩ := h.layout.split g.right g.left (h.late i) (h.late u)
    (h.less low) g.common.flip
  have before : j < k := by omega
  refine ⟨i,n,j,rfl,rfl,?_,lt⟩
  refine ⟨h.step n,h.step i,g.nn,by have := cp.bound; omega,g.before,?_,?_,g.low⟩
  · intro t l r
    exact (cp.common _ l (r.trans before)).trans (g.common _ l r)
  exact (cp.common _ g.nn before).trans g.high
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
lemma selectApart (sel : Selection w C e B 0 a b y) (l : LateSplit w C e a y) : False := by
  obtain ⟨i,g,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact h.fullApart l win
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i k m n t u v y z : ℕ}

/- Restricting the labels above the first rise -/

structure SoleHigh (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Spaced w C e B M z v m where
  above : ∀ i, v < weight e i → weight e i = m

def SoleHighSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (SpacedSpec w C e B M z v m) ∧
  (∀ i, v < weight e i → weight e i = m)

lemma SoleHigh.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    SoleHigh w C e B M z v m ↔ SoleHighSpec w C e B M z v m := by
  unfold SoleHighSpec
  simp only [← Spaced.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma SoleHigh.only (d : SoleHigh w C e B M z v m) (p : Present (weight e) a)
    (lt : v < a) : a = m := by
  obtain ⟨i,_,hit⟩ := p 0
  exact hit.symm.trans (d.above i (by omega))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem sole (d : Spaced w C e B M z v m) : SoleHigh w C e B M z v m := by
  refine ⟨d,?_⟩
  intro i l
  exact le_antisymm (d.row.top i) (le_of_not_gt (h.noPenult d (d.row.present i) l))
lemma dearJump (d : FirstRise w C e B M z v m) (pay : FirstPay w C e B z t y)
    (l : t < z) : price w C e B v < price w C e B y := by
  by_contra! le
  obtain ⟨n,j,_,_,_,win,cmp,rfl,i,base,fork⟩ := pay.pay
  have last := h.in_last d.pay fork base le
  have late : LateSplit w C e (weight e i) (weight e n) := ⟨i,n,j,rfl,rfl,fork,last⟩
  have := h.lateFloor late fork win
  omega
lemma lowToMiddle (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (lo : a < z)
    (hi : z < b) (small : b < v) : False := by
  obtain ⟨i,_,i0,i1,i2,i3⟩ := h.aboveFour d.toFirstRise p (lo.trans hi).ne hi lo.ne 0
  have low (r : ℕ) (l : r < 3) : weight e (i + r) < weight e (i + 3) := by
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i0 (by omega)
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  obtain ⟨u,top⟩ := d.row.maxSeen
  have := d.below
  obtain ⟨j,high,copy⟩ := h.afterLarge (d.row.short i (by decide)) low (Or.inr ⟨u,by omega⟩)
  have left : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have right : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := d.row.triple j
  rw [left,right] at tr
  exact lo.ne (h.onlyValley d tr (lo.trans hi) (by omega)).1
lemma lowExit (d : SoleHigh w C e B M z v m) (p : CurlingWords.Pair (weight e) a t)
    (high : z < a) (low : t < z) : Triple (weight e) a t m ∧ FirstPay w C e B z t m := by
  obtain ⟨b,tr,le,pay⟩ := h.lowFollowing d.toInterior p high low
  have lt : v < b := by
    rcases lt_trichotomy b v with l|eq|g
    · exact False.elim (h.lowToMiddle d.toInterior (a := t) (b := b)
        ((threeOften tr).pair (i := 1) (by decide))
        low (high.trans_le le) l)
    · have := h.dearJump d.toFirstRise pay low
      rw [eq] at this
      exact (lt_irrefl _ this).elim
    exact g
  have same := d.only (a := b) ((threeOften tr).present (i := 2) (by decide)) lt
  rw [same] at tr pay
  exact ⟨tr,pay⟩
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
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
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

/- Excluding a preferred return of maximal length -/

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

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma carry_fork (p : Passage w A C e f i a g) (d : Passage w A C e f n b m)
    (small : t < g-1) (le : t < m)
    (cp : ∀ k, k < t → selfList w A C g k = selfList w A C m k)
    (no : letters w f (a+1+t) ≠ letters w f (b+1+t))
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (nn : f (a+1+t) ≤ e i+j) :
    BreakAt (letters w f (a+1+t)) (letters w f (b+1+t)) (e i+j-f (a+1+t)) := by
  have eq := (h.write_same (a:=a+1) (b:=b+1) t (by
    intro k l
    rw [p.self _ (by omega),d.self _ (by omega),cp _ l])).1
  rw [h.cross_pos p.start,h.cross_pos d.start] at eq
  have pre : Block w w (f (a+1+t)) (f (b+1+t)) (e i+j-f (a+1+t)) := by
    intro k l r
    have := (h.within p (i:=a+1+t) (by omega) (by omega)).1
    have u := fo.common.flip (f (a+1+t)-e i+k) (by omega) (by omega)
    rwa [show e i+(f (a+1+t)-e i+k) = f (a+1+t)+k by omega,
      show e n+(f (a+1+t)-e i+k) = f (b+1+t)+k by omega] at u
  refine break_lit (by omega)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left no pre)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left (Ne.symm no) pre.flip)
    ?_ ?_ pre
  · rw [show f (a+1+t)+(e i+j-f (a+1+t)) = e i+j by omega,fo.low]
  rw [show f (b+1+t)+(e i+j-f (a+1+t)) = e n+j by omega,fo.high]
lemma dif_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (d : Passage w A C e f n b (countOf w A C S (weight e n)))
    (r : RiseAt w A C S z (weight e i)) (lt : weight e n < weight e i)
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (le : t < countOf w A C S (weight e n))
    (cp : ∀ k, k < t → token w A C S (weight e i) k = token w A C S (weight e n) k) :
    letters w f (a+1+t) ≠ letters w f (b+1+t) := by
  intro same
  by_cases end_ : t+1 = countOf w A C S (weight e n)
  · have := h.cross_same d.stop p.start
    rw [←end_,show b+(t+1) = b+1+t by omega] at this
    exact h.middle p (by omega) (by omega) (same.trans this)
  apply h.no_more r lt fo (by omega) (by omega)
  intro k l
  rcases show k < t ∨ k = t by omega with small|sameK
  · exact cp _ small
  subst k
  rw [p.self _ (by omega),d.self _ (by omega)] at same
  exact same
lemma boundK (cp : SuffixAt w f O X k) : k < X.1+A.len := by
  obtain ⟨i,n,l,r,d⟩ := cp.proof
  have u := (h.limit_letters (i:=i) (n:=n) (by rw [l,r]; exact cp.ne) d.copy).2
  rwa [litSize r] at u
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma into_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (tag : weight e b = z)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (cost : SuffixAt w f O (incoming w A C S z)
      (S.span+((weight e i:ℤ)-j-(z:ℤ)))) :
    f (a+1+t) < e i+j ∧
    incoming w A C S z = letters w f (a+1+t+1) ∧
    S.span+((weight e i:ℤ)-j-(z:ℤ)) = f (a+1+t+1+1)-(e i+j) := by
  have hp : 0 < countOf w A C S z := by rw [←tag]; exact h.count_pos _
  have diff := h.pass_depth p (i:=a+1+t+1+1) (b:=b) (by omega) (by omega) (by rw [tag]; omega)
  rw [tag] at diff
  have := h.val i
  have inc : incoming w A C S z = letters w f (a+1+t+1) := by
    rw [show a+1+t+1 = a+1+(t+1) by omega,p.self _ (by omega),incoming_eq (z:=weight e i) (by omega),
      show countOf w A C S (weight e i)-countOf w A C S z-1 = t+1 by omega]
  have up := h.boundK cost
  rw [inc] at up
  change S.span+((weight e i:ℤ)-j-(z:ℤ)) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at up
  have v := h.trace.step (a+1+t)
  have := h.layout.best.left.distance v.start v.hit v.later
  exact ⟨by omega,inc,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma binary_of_two (all : TwoSelf w A C S m)
    (l : a < countOf w A C S m-1) (r : b < countOf w A C S m-1)
    (x : token w A C S m a = X) (y : token w A C S m b = Y) (ne : X ≠ Y) :
    binary w A C X Y (countOf w A C S m) := by
  obtain ⟨l₁,l₂,t⟩ := all
  have p := t _ l
  have q := t _ r
  unfold token at x y
  rw [x] at p
  rw [y] at q
  intro i h
  have := t _ h
  grind

structure Turn (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z m t : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  pos : 1 < countOf w A C S z
  size : countOf w A C S m = t+countOf w A C S z+2
  small : BreakAt X O k
  big : BreakAt O Y j
  two : binary w A C X Y (countOf w A C S m)
  first : token w A C S z 0 = X
  next : token w A C S m (countOf w A C S z-1) = Y
  lower : token w A C S m t = X
  upper : incoming w A C S z = Y
  co : SuffixAt w f O Y (O.1-j)
  bill : Charge w f A.len X Y O k 1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turn_bill {O' V : ℤ × Line} (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (v : Z = X ∨ Z = Y) (co : SuffixAt w f O O' (O.1-j))
    (br : V = O ∨ V = X ∨ V = Y) (cmp : BreakAt Z V d)
    (bill : Charge w f A.len Z O' O d 1) :
    Z = X ∧ Charge w f A.len X O' O k 1 := by
  have l := lo.chain hi
  rcases v with rfl|rfl
  · refine ⟨rfl,?_⟩
    rcases br with rfl|rfl|rfl
    · rwa [←cmp.unique lo]
    · exact (digit_ne cmp.less rfl).elim
    have same := cmp.unique l.2
    by_cases le : j ≤ k
    · have eq : d = j := by omega
      rw [eq] at bill
      exact (h.no_partial_high hit lo le co bill).elim
    rwa [← show d = k by omega]
  rcases br with rfl|rfl|rfl
  · exact (cmp.anti hi).elim
  · exact (cmp.anti l.2).elim
  exact (digit_ne cmp.less rfl).elim
lemma lower_triple (seen : ∃ i, weight e i = m)
    (pos : 1 < countOf w A C S z) (sz : countOf w A C S m = t+countOf w A C S z+2)
    (start : token w A C S z 0 = X) (low : token w A C S m t = X)
    (two : binary w A C X Y (countOf w A C S m)) :
    incoming w A C S z = Y := by
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega]
  refine (two _ (by omega)).resolve_left ?_
  intro bad
  unfold token at start low
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 0+(countOf w A C S m-countOf w A C S z) = t+2 by omega] at start
  obtain ⟨i,tag⟩ := seen
  have free := h.free i
  rw [tag] at free
  apply free t 1 (by decide) (by omega)
  intro i l r
  rcases show i = t ∨ i = t+1 by omega with rfl|rfl
  · exact low.trans bad.symm
  exact bad.trans start.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pay_in (gate : Gate w C f O) (d : FirstPay w C e B z z m) :
    ∃ j, BreakAt O (token w A C S m (countOf w A C S z-1)) j ∧
      SuffixAt w f O (incoming w A C S z) (O.1-j) := by
  obtain ⟨a,_,_,_,_,p,rfl,rfl,_⟩ := d.pay
  exact h.upper_split gate p
end ATape
end Isolated


end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
