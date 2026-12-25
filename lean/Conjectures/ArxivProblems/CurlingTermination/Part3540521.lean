import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540520
import Conjectures.ArxivProblems.CurlingTermination.Part353902
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354052, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L d : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j n r u : ℕ}

structure NewEnd (D : ℕ → ℕ) (i n : ℕ) : Prop where
  pos : 0 < n
  high : D (i + 1 + n) < D i
  diff : ∀ r, r < n → D (i + 1 + r) ≠ D (i + 1 + n)
  rise : D (i + n) < D (i + 1 + n)
  seen : Seen D i (n + 2)

def NewEndSpec (D : ℕ → ℕ) (i n : ℕ) : Prop :=
  (0 < n) ∧
  (D (i + 1 + n) < D i) ∧
  (∀ r, r < n → D (i + 1 + r) ≠ D (i + 1 + n)) ∧
  (D (i + n) < D (i + 1 + n)) ∧
  (Seen D i (n + 2))

lemma NewEnd.iff_spec (D : ℕ → ℕ) (i n : ℕ) :
    NewEnd D i n ↔ NewEndSpec D i n := by
  unfold NewEndSpec
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freshLive (p : NewEnd (weight e) i n) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p.seen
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
lemma freshMiddle (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d)
    (mark : (threshold A S e u).ends w (e b))
    (high : weight e (i + 1 + n) < weight e u)
    (lt : b < a + n) (mid : e (a + n + 1) - d = e b) : False := by
  have live : (fragment (e (i + 1 + n)) (e (i + 1 + n + 1))).recurs w := by
    refine tail_recur (h.freshLive p) ((fragment _ _).here w) ?_
    have := h.inc.monotone (show i + 1 ≤ i + 1 + n by omega)
    have := (h.layout.rest (h.step i) (h.late i)).later
    have := h.layout.best.left.pos
    change e (i + 1 + n + 1) - e (i + 1 + n) ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
    omega
  have room := h.inc.monotone (show b + 1 ≤ a + n by omega)
  have span := (h.step b).span h.layout.best.right
  have last := (h.step (a + n)).later
  have hit := (h.step (a + n)).start.copy sq.tail.flip (by omega) last.le
  have := h.val u
  have := h.val (i + 1 + n)
  have len : e (i + 1 + n + 1) - e (i + 1 + n) < (threshold A S e u).len :=
    (h.layout.strict (h.step (i + 1 + n)) (h.step u) (h.late _) (h.late _) live (by omega)).1
  have := v.steps n le_rfl
  have := h.val (a + n)
  have := (h.cleanThreshold u).2.2 _ _ mark hit (by omega)
  omega

theorem freshHard (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) :
    (threshold A S e i).len + e (a + n + 1) - e a ≤ d := by
  have atEnd := (h.highIff (i + 1 + n) (a + n)).mpr (v.steps n le_rfl).ge
  have hard := (h.cleanThreshold (i + 1 + n)).hardEnd h.layout.best.right
  have mid := (atEnd.square hard sq).2
  have hit := (h.cleanThreshold (i + 1 + n)).occurs mid
  have pos := sq.1
  have := p.pos
  rcases lt_trichotomy (e (a + n + 1) - d) (e a) with lt|eq|gt
  · have := (h.cleanThreshold i).2.2 _ _ v.start hit lt
    omega
  · exact False.elim (h.freshMiddle p v sq v.start p.high (by omega) eq)
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + n + 1) hit
    ((h.inc.monotone (Nat.zero_le a)).trans gt.le) (by omega)
  have ab : a < b := h.inc.lt_iff_lt.mp (by omega)
  have bn : b ≤ a + n := by
    have := h.inc.lt_iff_lt.mp (show e b < e (a + n + 1) by omega)
    omega
  have le : weight e (i + 1 + n) ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact mid
  have same := v.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at same
  have diff := p.diff (b - 1 - a) (by omega)
  have high : weight e (i + 1 + n) < weight e (b - 1) := by omega
  have before : b < a + n := by
    by_contra! ge
    have := p.rise
    rw [show i + 1 + (b - 1 - a) = i + n by omega] at same
    omega
  have mk : (threshold A S e (b - 1)).ends w (e b) := by
    have start := (threshold A S e (b - 1)).here w
    change (threshold A S e (b - 1)).ends w (e (b - 1 + 1)) at start
    rwa [show b - 1 + 1 = b by omega] at start
  exact False.elim (h.freshMiddle p v sq mk high before be.symm)
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r u : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem freshLate (p : NewEnd (weight e) i n) : LateWord w (crest A S e i n) := by
  have room := h.crestRoom i n
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  refine ⟨h.freshLive p,by omega,(h.step (i + 1 + n)).hit.low h.layout.best.right,
    e 1 + (crest A S e i n).len,?_⟩
  intro t l cp d sq
  obtain ⟨a,_,rfl,len,v⟩ := h.place cp l
  have := h.freshHard p v sq
  omega
lemma freshAlign (v : Placed w A S e i n a)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e u)
    (hit : (threshold A S e u).ends w t)
    (lo : e a - (threshold A S e i).len < t)
    (up : t - (threshold A S e u).len < e (a + n + 1)) : t = e a := by
  rcases lt_trichotomy t (e (a + n + 1)) with lt|eq|gt
  · have le := h.inCrest v hit (fun r l => hi r l.le) lt
    refine le.antisymm (le_of_not_gt ?_)
    intro early
    exact lo.not_ge ((h.cleanThreshold i).2.2 _ _ v.start ((h.cleanThreshold u).occurs hit) early)
  · subst t
    have le := (h.highIff u (a + n)).mp hit
    have := v.steps n le_rfl
    have := hi n le_rfl
    omega
  exact False.elim (up.not_ge ((h.cleanThreshold u).2.2 _ _ hit (h.step (a + n)).hit gt))

theorem sameNew (p : NewEnd (weight e) i n) (q : NewEnd (weight e) j m)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e j)
    (hj : ∀ r, r ≤ m → weight e (j + 1 + r) < weight e i)
    (r : ℕ) (l : r ≤ n) (s : r ≤ m) :
    weight e (i + 1 + r) = weight e (j + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.freshLate q).pos
  let T := max (e 1 + (crest A S e i n).len) (e 1 + (crest A S e j m).len)
  obtain ⟨x,y,lx,ly,f,g,lo,up⟩ := meet h.layout.best (h.freshLate p)
    (h.freshLate q) (by omega) T
  obtain ⟨a,_,ea,left,v⟩ := h.place f ((le_max_left _ _).trans lx)
  obtain ⟨b,_,eb,right,d⟩ := h.place g ((le_max_right _ _).trans ly)
  have same : e a = e b := by
    rcases le_total (e a) (e b) with le|le
    · have := (h.thresholdLive i).pos
      exact (h.freshAlign v hi d.start (by omega) (by omega)).symm
    have := (h.thresholdLive j).pos
    exact h.freshAlign d hj v.start (by omega) (by omega)
  rw [← v.steps r l,← d.steps r s,h.inc.injective same]
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g t u k m B M L : ℤ}
variable {e : ℕ → ℤ} {i j x y : ℕ}
lemma reverse (z : Restored w b d k) : Restored w d b k := by
  refine ⟨z.pos,z.copy.flip,z.left,?_⟩
  intro h gt cp low
  apply z.maximal h gt cp.flip
  have := z.pos
  rw [sub_eq_add_neg,cp _ le_rfl (by omega),← sub_eq_add_neg,low]
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma below (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    k < g - (f + S.span) + A.len := by
  rcases le_total (d - c) (g - f) with le|le
  · have := (h.slot p q l r lt z).2
    omega
  by_contra! bad
  exact h.noLonger p v l s more ((h.terminal v q s r le).trans (z.copy.flip.sub bad))
lemma limited (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (lt : b - a < d - c) (z : Restored w b d k) : k < b - a + C.len := by
  by_contra! bad
  have := p.span h.best.right
  have := h.best.right.pos
  have cp := p.start.copy z.copy (by omega) (by omega)
  have := q.first _ (by omega) cp
  omega
lemma transferShort (p : ReturnTo w C a b) (v : ReturnTo w C f g)
    (l : L ≤ a) (s : L ≤ f) (eq : b - a = g - f)
    (fit : k ≤ b - a + C.len) : Tail w w b g k := by
  have tail := ((h.same p v l s).mpr eq).2.tail
  rw [show a + (b - a) = b by omega,show f + (b - a) = g by omega] at tail
  intro i lo hi
  by_cases last : -(b - a) ≤ i
  · exact tail i last hi
  have cp := p.start.same v.start (b - a + i) (by omega) (by omega)
  rwa [show a + (b - a + i) = b + i by omega,show f + (b - a + i) = g + i by omega] at cp
lemma transferLong (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    Tail w w d g k := by
  rcases le_total (d - c) (g - f) with le|le
  · exact (h.terminal q v r s le).sub (h.slot p q l r lt z).2.le
  exact (h.terminal v q s r le).flip.sub (h.below p q v l r s lt more z).le
end Layout

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma less (lt : weight e i < weight e j) : e (i + 1) - e i < e (j + 1) - e j := by
  rw [← h.val,← h.val]
  exact Int.ofNat_lt.mpr lt
lemma below (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    k < e (x + 1) - (e x + S.span) + A.len :=
  h.layout.below (h.step i) (h.step j) (h.step x) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less more) z
lemma above (lt : weight e i < weight e j)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    e (i + 1) - (e i + S.span) + A.len < k :=
  (h.layout.slot (h.step i) (h.step j) (h.late _) (h.late _) (h.less lt) z).1
lemma separated (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (other : weight e x < weight e y) (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k < m :=
  (h.below lt more z).trans (h.above other v)
lemma transport (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    Tail w w (e (x + 1)) (e (y + 1)) k ∧ w (e (y + 1) - k) = 2 := by
  have p := h.step i
  have q := h.step j
  have lim := h.layout.limited p q (h.less lt) z
  have same := ((h.literal i x).mpr eq).1
  have short := h.layout.transferShort p (h.step x) (h.late _) (h.late _) same lim.le
  have long := h.layout.transferLong p q (h.step y) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less (lt_of_eq_of_lt eq other)) z
  refine ⟨short.flip.trans (z.copy.trans long),?_⟩
  have := z.pos
  rw [sub_eq_add_neg,← long _ le_rfl (by omega),← sub_eq_add_neg,z.low]

theorem unique (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k = m := by
  obtain ⟨s,l⟩ := h.transport lt other eq z
  obtain ⟨t,r⟩ := h.transport other lt eq.symm v
  exact le_antisymm (v.le s l) (z.le t r)
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d B M L : ℤ}
variable {e : ℕ → ℤ} {i j n p : ℕ}
lemma trim_cube (v : Actual w B M) (late : 4 * B ≤ a) (fit : c - b ≤ b - a)
    (pos : b < c) (eq : d - c = c - b) (low : w d = 2)
    (x : Tail w w b c (c - b)) (y : Tail w w c d (d - c)) : False := by
  have cube : CuAt w d (c - b) := by
    refine ⟨by omega,?_⟩
    intro i lo hi
    by_cases early : i < b
    · have e := x (i - b) (by omega) (by omega)
      rwa [show b + (i - b) = i by omega,show c + (i - b) = i + (c - b) by omega] at e
    have e := y (i - c) (by omega) (by omega)
    rwa [show c + (i - c) = i by omega,show d + (i - c) = i + (c - b) by omega] at e
  have := v.bp
  have := v.force _ _ (by omega) (by omega) cube
  omega

structure EndsLike (w : Line) (a b c d : ℤ) : Prop where
  le : b - a ≤ d - c
  same : Tail w w b d (b - a)
lemma EndsLike.append {x y : ℤ} (s : EndsLike w a b c d)
    (t : EndsLike w b x d y) (eq : x - b = y - d) : EndsLike w a x c y := by
  have := s.le
  refine ⟨by omega,?_⟩
  intro k l r
  by_cases inside : -(x - b) ≤ k
  · exact t.same k inside r
  have lit := s.same (x - b + k) (by omega) (by omega)
  rwa [show b + (x - b + k) = x + k by omega,
    show d + (x - b + k) = y + k by omega] at lit
lemma EndsLike.impossible (v : Actual w B M) (late : 4 * B ≤ a)
    (pos : b < c) (low : w d = 2)
    (x : EndsLike w b c a b) (y : EndsLike w b c c d)
    (z : EndsLike w c d b c) : False :=
  trim_cube v late x.le pos (le_antisymm z.le y.le) low x.same.flip z.same.flip
namespace Stream
open Layout
variable (h : Stream w A C R S B M L e)
include h
lemma gap (i : ℕ) : cut S (e (i + 1)) - cut S (e i) = (weight e i : ℤ) := by
  rw [h.val]
  unfold cut
  omega
lemma one (i j : ℕ) (le : weight e i ≤ weight e j) :
    EndsLike w (cut S (e i)) (cut S (e (i + 1))) (cut S (e j)) (cut S (e (j + 1))) := by
  have intLe : (weight e i : ℤ) ≤ (weight e j : ℤ) := Int.ofNat_le.mpr le
  constructor
  · rwa [h.gap,h.gap]
  rw [h.gap,h.val]
  rw [h.val,h.val] at intLe
  exact h.layout.nested (h.step i) (h.step j) (h.late i) (h.late j) intLe
lemma stack (i j n : ℕ) (first : weight e i ≤ weight e j)
    (copy : ∀ r, 0 < r → r < n → weight e (i + r) = weight e (j + r)) :
    EndsLike w (cut S (e i)) (cut S (e (i + n))) (cut S (e j)) (cut S (e (j + n))) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun _ l r => by omega⟩
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      exact h.one i j first
    have prev := ih (fun r l u => copy r l (Nat.lt_succ_of_lt u))
    have eq := copy n (Nat.pos_of_ne_zero zero) (Nat.lt_succ_self n)
    have last := h.one (i + n) (j + n) eq.le
    rw [Nat.add_succ,Nat.add_succ]
    exact prev.append last (by rw [h.gap,h.gap,eq])
lemma cut_late (i : ℕ) : 4 * B ≤ cut S (e i) := by
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := h.layout.start.trans (h.late i)
  unfold cut
  omega
lemma cut_inc {i j : ℕ} (lt : i < j) : cut S (e i) < cut S (e j) := by
  have := h.inc lt
  unfold cut
  omega

theorem ordered (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, 0 < r → r < 2 * p → weight e (i + r) = weight e (i + p + r)) :
    weight e i < weight e (i + p) := by
  by_contra! bad
  have mid : weight e (i + p) = weight e (i + p + p) := eq p hp (by omega)
  have later (r : ℕ) (_lo : 0 < r) (lt : r < p) :
      weight e (i + p + r) = weight e (i + p + p + r) := by
    rw [Nat.add_assoc i p r,Nat.add_assoc (i + p) p r]
    exact eq _ (by omega) (by omega)
  exact EndsLike.impossible h.layout.actual (h.cut_late i)
    (h.cut_inc (show i + p < i + p + p by omega))
    (h.layout.two (h.step (i + p + p + p)).start (h.late _))
    (h.stack (i + p) i p bad (fun r l u => (eq r l (by omega)).symm))
    (h.stack (i + p) (i + p + p) p mid.le later)
    (h.stack (i + p + p) (i + p) p mid.ge (fun r l u => (later r l u).symm))

theorem cube_free (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, r < 2 * p → weight e (i + r) = weight e (i + r + p)) : False := by
  have lt := h.ordered i p hp (by
    intro r _ hi
    rw [show i + p + r = i + r + p by omega]
    exact eq r hi)
  exact lt.ne (eq 0 (by omega))
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j s p f : ℤ}
variable {e : ℕ → ℤ} {i n q r u t x y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma offers : ∃ N, Offers w C e B N :=
  h.coding.toTrace.offers h.layout.actual h.layout.best.right (h.layout.start.trans (h.late 0))
lemma firstCopy (lt : weight e i < weight e t) :
    Tail w w (e (i + 1)) (e (t + 1)) (e (i + 1) - (e i + S.span) + A.len + 1) ∧
    w (e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1)) = 2 := by
  have gap := h.less lt
  have v := h.layout
  have u := h.step i
  have a := v.firstA u.start (h.late i)
  have cp := v.terminal u (h.step t) (h.late i) (h.late t) gap.le
  have b := (v.rest u (h.late i)).transfer v.best.toEndPair cp
  have lo := preceded v.actual v.best v.live a.hit ((h.late i).trans a.later.le)
  have := h.late t
  have := a.later
  have hi := preceded v.actual v.best v.live b.fromA (by omega)
  have := v.best.left.pos
  refine ⟨joinLeft cp (a.hit.same b.fromA) (by omega) (by omega) lo hi,?_⟩
  rwa [show e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1) =
    e (t + 1) - (e (i + 1) - (e i + S.span)) - A.len - 1 by omega]
lemma rise (pos : 0 < q) (path : Trail (weight e) u q) :
    weight e u < weight e (u + q) := by
  apply h.ordered u q pos
  intro r l m
  rw [show u + q + r = u + r + q by omega]
  exact path _ (by omega) (by omega)
lemma copyPrefix (a : weight e i = weight e x) (b : weight e t = weight e y)
    (li : e i + s < e (i + 1)) (lt : e t + s < e (t + 1))
    (cp : Block w w (e i) (e t) s) : Block w w (e x) (e y) s := by
  have left := (h.coding.code _ _).mp a
  have right := (h.coding.code _ _).mp b
  intro k lo hi
  rw [← left.2 k lo (by omega),← right.2 k lo (by omega)]
  exact cp k lo hi

theorem safe (pos : 0 < q) (path : Trail (weight e) u q)
    (common : Block w w (e (u + 2 * q)) (e (u + 3 * q)) s) :
    e (u + 1) - (e u + S.span) + A.len < e (u + q + 1) - e (u + q) - s := by
  have up := h.rise pos path
  have strict := h.less up
  obtain ⟨cp,low⟩ := h.firstCopy up
  have eq : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have first := (h.coding.code _ _).mp eq
  let k := e (u + 1) - (e u + S.span) + A.len + 1
  let lag := e (u + q + 1) - e (u + q) - k
  have hk : k = e (u + 1) - (e u + S.span) + A.len + 1 := rfl
  have hl : lag = e (u + q + 1) - e (u + q) - k := rfl
  change w (e (u + q + 1) - k) = 2 at low
  change Tail w w (e (u + 1)) (e (u + q + 1)) k at cp
  have room := (h.layout.firstA (h.step u).start (h.late u)).room h.layout.best.toEndPair.flip
  have inside := (h.layout.rest (h.step u) (h.late u)).later
  have pa := h.layout.best.left.pos
  have nn : 0 ≤ lag := by omega
  have fit := fitsOfLow h.layout.actual cp (by omega) low
  by_contra! bad
  have lt : lag < s := by omega
  have high := h.coding.force h.layout.actual h.good (s := lag) (by omega) pos path
    (by rwa [show e (u + q + 1) - e (u + q) - lag = k by omega])
    (fun i lo hi => common i lo (hi.trans lt)) (by omega)
  rw [← common lag nn lt,← first.2 lag nn (by omega),
    show e (u + q) + lag = e (u + q + 1) - k by omega,low] at high
  omega
omit h in
lemma copiedTrail (path : Trail (weight e) u q)
    (same : Copy (weight e) u t (3 * q)) : Trail (weight e) t q := by
  intro k l r
  have first := same (k - t) (by omega) (by omega)
  have second := same (k - t + q) (by omega) (by omega)
  rw [show t + (k - t) = k by omega] at first
  rw [show t + (k - t + q) = k + q by omega,← Nat.add_assoc] at second
  exact first.symm.trans ((path _ (by omega) (by omega)).trans second)

theorem complete (v : F3Trace.Window w C e n j p s f B q 0) (start : n = u + 3 * q) :
    CurlingAudit.Delay.Complete (weight e) u q := by
  subst n
  have pos := v.pos
  have path := v.trail h.coding rfl (u := u) rfl
  have inc := h.rise pos path
  have mid : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have pay := v.completeFrom h.layout.actual h.good rfl (u := u) rfl
  have fork := v.fork
  rw [show u + 3 * q - q = u + 2 * q by omega] at pay fork
  refine ⟨⟨pos,?_⟩,inc,?_⟩
  · intro a l r
    rw [show u + q + a = u + a + q by omega]
    exact path _ (by omega) (by omega)
  intro t same
  by_contra! bad
  have top := h.below (lt_of_lt_of_eq inc mid) bad pay
  have at2 := same (2 * q) (by omega) (by omega)
  have at3 := same (3 * q) (by omega) le_rfl
  have pref := h.copyPrefix at2 at3 fork.before fork.bound fork.common.flip
  have other := h.safe pos (copiedTrail path same) pref
  have at1 := same q pos (by omega)
  have ident := ((h.coding.code _ _).mp (mid.symm.trans at1)).1
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g j k B M L : ℤ}
variable {e : ℕ → ℤ} {u v x y t i n : ℕ}
def Earlier (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAt w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

def EarlierSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAtSpec w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

lemma Earlier.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) :
    Earlier w C e x y ↔ EarlierSpec w C e x y := by
  unfold Earlier EarlierSpec
  simp only [← ForkAt.iff_spec]

noncomputable def predecessors (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (2 * B).toNat).filter fun x => Earlier w C e x y
noncomputable def price (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :=
  (predecessors w C e B y).card

noncomputable def costOf (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (y : ℕ) : ℕ := by
  classical
  exact ((Finset.range (2 * B).toNat).filter fun x => EarlierSpec w C e x y).card

lemma costOf_eq (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) :
    price w C e B = costOf w C e B := by
  classical
  funext y
  unfold price costOf predecessors
  apply congrArg Finset.card
  exact Finset.filter_congr (fun x _ => Earlier.iff_spec w C e x y)

lemma relay (h : ForkAt w C a b c d j) (q : ForkAt w C c d f g k) :
    ∃ s, ForkAt w C a b f g s := by
  rcases lt_trichotomy j k with lt|eq|gt
  · have := q.before
    refine ⟨j,h.left,q.right,h.nn,h.bound,by omega,?_,h.high,?_⟩
    · intro i lo hi
      exact (h.common i lo hi).trans (q.common i lo (hi.trans lt))
    exact (q.common _ h.nn lt).symm.trans h.low
  · subst k
    have := h.low
    have := q.high
    omega
  have := h.bound
  refine ⟨k,h.left,q.right,q.nn,by omega,q.before,?_,?_,q.low⟩
  · intro i lo hi
    exact (h.common i lo (hi.trans gt)).trans (q.common i lo hi)
  exact (h.common _ q.nn gt).trans q.high
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finite : CurlingWords.FiniteLetters (weight e) := by
  refine ⟨(2 * B).toNat,?_⟩
  intro i
  have := h.small i
  omega
lemma moveFork (fork : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j)
    (l : weight e u = weight e x) (r : weight e v = weight e y) :
    ForkAt w C (e x) (e (x + 1)) (e y) (e (y + 1)) j := by
  obtain ⟨left,cp⟩ := (h.literal _ _).mpr l
  obtain ⟨right,diff⟩ := (h.literal _ _).mpr r
  have := fork.bound
  have := fork.before
  refine ⟨h.step x,h.step y,fork.nn,by omega,by omega,
    h.copyPrefix l r fork.bound fork.before fork.common,?_,?_⟩
  · exact (cp _ fork.nn (by omega)).symm.trans fork.high
  exact (diff _ fork.nn (by omega)).symm.trans fork.low
lemma earlierTrans (p : Earlier w C e x y) (q : Earlier w C e y t) :
    Earlier w C e x t := by
  obtain ⟨i,m,j,lo,hi,fork⟩ := p
  obtain ⟨l,n,k,eq,top,g⟩ := q
  have left := h.moveFork g (x := n) (y := m) rfl (eq.trans hi.symm)
  obtain ⟨s,v⟩ := relay left fork
  exact ⟨i,n,s,lo,top,v⟩
lemma earlierNe (p : Earlier w C e x y) : x ≠ y := by
  obtain ⟨i,m,_,lo,hi,fork⟩ := p
  intro eq
  exact h.coding.different fork (hi.trans (eq.symm.trans lo.symm))
lemma pred (x y : ℕ) : x ∈ predecessors w C e B y ↔ Earlier w C e x y := by
  classical
  unfold predecessors
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨i,_,_,lo,_⟩ := p
  have := h.small i
  omega
lemma cost (p : Earlier w C e x y) : price w C e B x < price w C e B y := by
  unfold price
  apply Finset.card_lt_card
  constructor
  · intro b hb
    exact (h.pred _ _).mpr (h.earlierTrans ((h.pred _ _).mp hb) p)
  intro rev
  have bad := (h.pred x x).mp (rev ((h.pred x y).mpr p))
  exact h.earlierNe bad rfl
lemma forkPrice (f : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j) :
    price w C e B (weight e v) < price w C e B (weight e u) :=
  h.cost ⟨v,u,j,rfl,rfl,f⟩
lemma priceFork (lt : price w C e B (weight e v) < price w C e B (weight e u)) :
    ∃ j, ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j := by
  have ne : e (u + 1) - e u ≠ e (v + 1) - e v := by
    intro eq
    rw [(h.literal u v).mp ((h.layout.same (h.step u) (h.step v)
      (h.late _) (h.late _)).mpr eq)] at lt
    exact lt_irrefl _ lt
  obtain ⟨j,_,f⟩ := h.layout.fork (h.step u) (h.step v) (h.late _) (h.late _) ne
  rcases f with yes|bad
  · exact ⟨j,yes⟩
  exact False.elim (lt_asymm lt (h.forkPrice bad))
lemma priceEq (eq : price w C e B (weight e v) = price w C e B (weight e u)) :
    weight e v = weight e u := by
  by_contra diff
  have ne : e (v + 1) - e v ≠ e (u + 1) - e u := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,f⟩ := h.layout.fork (h.step v) (h.step u) (h.late _) (h.late _) ne
  rcases f with left|right
  · exact (h.forkPrice left).ne eq.symm
  exact (h.forkPrice right).ne eq
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t : ℕ}

structure Chosen (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (x : ℕ → ℕ) (a n : ℕ) : Prop where
  text : ∀ i, i ≤ n → weight e (a + i) = x i
  offers : ∀ b j, ForkAt w C (e (a + n)) (e (a + n + 1)) (e b) (e (b + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e (a + n) j p s f B q r
  fit : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → 2 * q ≤ n + r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma chooseWord (actual : Often (weight e) x (n + 1))
    (least : Cheapest (weight e) (price w C e B) x n) (N : ℕ) :
    ∃ a, N ≤ a ∧ Chosen w C e B x a n := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨J,ok⟩ := h.finite.settled (n + 1)
  obtain ⟨a,late,text⟩ := actual (N + K + 3 * J + n + 2)
  refine ⟨a,by omega,fun i l => text i (by omega),off _ (by omega),?_⟩
  intro j p s f q r v
  by_contra! short
  have bit := v.small
  have len := v.fits
  have pos := v.pos
  have after : J ≤ a - q := by omega
  have other := (ok (a - q) after).next (i := n) (by omega)
  have prefixEq (i : ℕ) (l : i < n) : weight e (a - q + i) = x i := by
    have copy := h.trail v (i := a - q + i) (by omega) (by omega)
    rw [show a - q + i + q = a + i by omega] at copy
    exact copy.trans (text i (by omega))
  have low := least _ (other.change prefixEq)
  change price w C e B (x n) ≤ price w C e B (weight e (a - q + n)) at low
  rw [← text n (by omega),show a - q + n = a + n - q by omega] at low
  exact (h.forkPrice v.fork).not_ge low
lemma chosenFork (u : Chosen w C e B x a n)
    (lt : price w C e B (weight e b) < price w C e B (x n)) :
    ∃ j p s f q r, ForkAt w C (e (a + n)) (e (a + n + 1)) (e b) (e (b + 1)) j ∧
      F3Trace.Window w C e (a + n) j p s f B q r := by
  rw [← u.text n le_rfl] at lt
  obtain ⟨j,g⟩ := h.priceFork lt
  obtain ⟨p,s,f,q,r,v⟩ := u.offers _ _ g
  exact ⟨j,p,s,f,q,r,g,v⟩
lemma chosenTest (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Test x n q r := by
  refine ⟨v.small,big,u.fit _ _ _ _ _ _ v,?_⟩
  intro i lo hi
  rw [← u.text i (by omega),← u.text (i + q) hi.le,← Nat.add_assoc]
  exact h.trail v (by omega) (by omega)
lemma completeLess (v : F3Trace.Window w C e n j p s f B q 0) :
    weight e (n - 3 * q) < weight e (n - q) := by
  have fit := v.fits
  have pos := v.pos
  have g := h.complete v (u := n - 3 * q) (by omega)
  have eq := g.eqn q pos (by omega)
  rw [show n - q = n - 3 * q + q + q by omega,← eq]
  exact g.lower

theorem chosenPaid (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Paid x n q r := by
  refine ⟨h.chosenTest u v big,?_,?_⟩
  · intro full fit
    subst r
    have cmp := h.completeLess v
    rw [show a + n - 3 * q = a + (n - 3 * q) by omega,
      show a + n - q = a + (n - q) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
    exact cmp
  intro partial_ fit
  subst r
  have cmp := h.after v big
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,
    show a + n + 1 - 3 * q = a + (n + 1 - 3 * q) by omega,
    u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localFull (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 0) :
    2 ≤ n ∧ x (n - 2) = x (n - 1) ∧
      (3 ≤ n → x (n - 3) < x (n - 1)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.trail v (i := a + (n - 2)) (by omega) (by omega)
  rw [show a + (n - 2) + 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.completeLess v
  rw [show a + n - 3 * 1 = a + (n - 3) by omega,
    show a + n - 1 = a + (n - 1) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localPart (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 1) :
    1 ≤ n ∧ x (n - 1) < x n ∧ (2 ≤ n → x (n - 1) < x (n - 2)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.higher v
  rw [show a + n - 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.oneAfter v
  rw [show a + n - 1 = a + (n - 1) by omega,
    show a + n - 2 = a + (n - 2) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u v y z : ℕ}

structure KeyAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop where
  high : weight e n ≠ z
  sample : ∃ i, weight e i = z
  offer : ∀ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e n j p s f B q r
  only : ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a
  existsFork : ∃ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def KeyAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop :=
  (weight e n ≠ z) ∧
  (∃ i, weight e i = z) ∧
  (∀ t j, ForkAtSpec w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.WindowSpec w C e n j p s f B q r) ∧
  (∀ j p s f q r, F3Trace.WindowSpec w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a) ∧
  (∃ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma KeyAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) :
    KeyAt w C e B z a n ↔ KeyAtSpec w C e B z a n := by
  unfold KeyAtSpec
  simp only [← ForkAt.iff_spec, ← F3Trace.Window.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

def Key (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAt w C e B z a n ∧ weight e n = b

def KeySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAtSpec w C e B z a n ∧ weight e n = b

lemma Key.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) :
    Key w C e B z a b ↔ KeySpec w C e B z a b := by
  unfold Key KeySpec
  simp only [← KeyAt.iff_spec]

structure SplitAt (w : Line) (C : Marker) (e : ℕ → ℤ) (z a n u v : ℕ) (s : ℤ) : Prop where
  fork : ForkAt w C (e n) (e (n + 1)) (e v) (e (v + 1)) s
  source : weight e u = a
  base : weight e v = z
  lt : weight e u < weight e v
  offset : Restored w (e (u + 1)) (e (v + 1)) (e (v + 1) - e v - s)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma keySplit (g : KeyAt w C e B z a n)
    (d : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j) :
    ∃ i l s, j ≤ s ∧ SplitAt w C e z a n i l s := by
  obtain ⟨p,s,f,q,r,v⟩ := g.offer _ _ d
  obtain ⟨rfl,cmp,src⟩ := g.only _ _ _ _ _ _ v
  have := v.fits
  exact ⟨n - 3 * q,n - q,s,v.pay.shift,v.fork,src,cmp,h.completeLess v,
    v.completeFrom h.layout.actual h.good rfl (by omega)⟩
lemma keyHit (g : KeyAt w C e B z a n) : ∃ i l s, SplitAt w C e z a n i l s := by
  obtain ⟨_,_,d⟩ := g.existsFork
  obtain ⟨i,l,s,_,cp⟩ := h.keySplit g d
  exact ⟨i,l,s,cp⟩
lemma keyApart (g : KeyAt w C e B z a n) (g' : KeyAt w C e B z a i)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) : False := by
  obtain ⟨b,c,s,le,r⟩ := h.keySplit g d
  obtain ⟨b',c',s',r'⟩ := h.keyHit g'
  have src := r.source.trans r'.source.symm
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have len := h.unique r.lt r'.lt src r.offset r'.offset
  have shift : s' = s := by omega
  subst s'
  have fork := h.moveFork r'.fork (x := i) (y := c) rfl base.symm
  rcases le.eq_or_lt with eq|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (r.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma keyRight (left : Key w C e B z a b) (right : Key w C e B z a y) : b = y := by
  obtain ⟨n,g,rfl⟩ := left
  obtain ⟨i,g',rfl⟩ := right
  by_contra ne
  have d : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,cp⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) d
  exact cp.elim (h.keyApart g g') (h.keyApart g' g)
lemma keyLeft (left : Key w C e B z a y) (right : Key w C e B z b y) : a = b := by
  obtain ⟨n,g,eq⟩ := left
  obtain ⟨i,g',eq'⟩ := right
  obtain ⟨x,t,s,r⟩ := h.keyHit g
  obtain ⟨x',t',s',r'⟩ := h.keyHit g'
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork r.fork (x := i) (y := t') (eq.trans eq'.symm) base
  have same := forkUnique fork r'.fork
  rw [← r.source,← r'.source]
  rcases lt_trichotomy (weight e x) (weight e x') with lt|yes|gt
  · have := h.separated r.lt lt r'.lt r.offset r'.offset
    omega
  · exact yes
  have := h.separated r'.lt gt r.lt r'.offset r.offset
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u v y z : ℕ}

structure Preferred (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  least : ∀ i t j, ForkAt w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z

def PreferredSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∀ i t j, ForkAtSpec w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z)

lemma Preferred.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) :
    Preferred w C e z ↔ PreferredSpec w C e z := by
  unfold PreferredSpec
  simp only [← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma preferredFork (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j := by
  obtain ⟨t,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (t + 1) - e t := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step t) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨t,j,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma windowAt (v : Preferred w C e z) (g : Chosen w C e B x a n) (ne : x n ≠ z) :
    ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r := by
  obtain ⟨t,j,fork⟩ := h.preferredFork v (n := a + n) (by rwa [g.text _ le_rfl])
  exact ⟨j,g.offers _ _ fork⟩
lemma double (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (low : x 0 < z) (next : x 1 = z) : x 2 = z := by
  by_contra ne
  obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v g ne
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have one : q = 1 := by omega
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq : x 0 = x 1 := (h.localFull g d).2.1
    omega
  have lt : x 1 < x 0 := (h.localPart g d).2.2 le_rfl
  omega
lemma third (g : Chosen w C e B x a 3) (low : x 0 < z)
    (first : x 1 = z) (last : x 2 = z)
    (d : F3Trace.Window w C e (a + 3) j p s f B q r) : q = 1 ∧ r = 0 := by
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  by_cases one : q = 1
  · subst q
    refine ⟨rfl,?_⟩
    by_contra ne
    have bit : r = 1 := by omega
    subst r
    have lt : x 2 < x 1 := (h.localPart g d).2.2 (by decide)
    omega
  have two : q = 2 := by omega
  subst q
  have test := h.chosenTest g d (by decide)
  have eq : x 0 = x 2 := test.copies 0 (by omega) (by decide)
  omega
lemma thirdKey (v : Preferred w C e z) (g : Chosen w C e B x a 3)
    (low : x 0 < z) (first : x 1 = z) (last : x 2 = z) :
    Key w C e B z (x 0) (x 3) := by
  have high : weight e (a + 3) ≠ z := by
    intro bad
    have ban := h.ordered (a + 1) 1 (by decide) (by
      intro i l r
      rw [show i = 1 by omega]
      exact (g.text 2 (by decide)).trans (last.trans bad.symm))
    rw [g.text 1 (by decide),first] at ban
    have eq : weight e (a + 1 + 1) = z := (g.text 2 (by decide)).trans last
    omega
  refine ⟨a + 3,⟨high,v.sample,g.offers,?_,h.preferredFork v high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := h.third g low first last d
  rw [show a + 3 - 1 = a + 2 by omega,show a + 3 - 3 * 1 = a + 0 by omega]
  exact ⟨rfl,(g.text 2 (by decide)).trans last,g.text 0 (by decide)⟩

theorem regular (v : Preferred w C e z) (low : b < z)
    (seen : CurlingWords.Pair (weight e) b z) :
    ∃ y, Four (weight e) b z z y ∧ Key w C e B z b y := by
  let base (i : ℕ) := if i = 0 then b else z
  have occur : Often (weight e) base 2 := by
    intro N
    obtain ⟨a,l,x,y⟩ := seen N
    refine ⟨a,l,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact x
    exact y
  obtain ⟨w',walk,agree,cheap⟩ := occur.walk h.finite (price w C e B) (k := 4) (by decide)
  have zero : w' 0 = b := agree _ (by decide)
  have one : w' 1 = z := agree _ (by decide)
  obtain ⟨_,_,g⟩ := h.chooseWord (walk.shortenWord (k := 3) (by decide))
    (cheap 2 le_rfl (by decide)) 0
  have first : w' 0 < z := by omega
  have two := h.double v g first one
  obtain ⟨_,_,g'⟩ := h.chooseWord walk (cheap 3 (by decide) (by decide)) 0
  have key := h.thirdKey v g' first one two
  rw [zero] at key
  refine ⟨w' 3,?_,key⟩
  intro N
  obtain ⟨a,l,d⟩ := walk N
  exact ⟨a,l,(d 0 (by decide)).trans zero,(d 1 (by decide)).trans one,
    (d 2 (by decide)).trans two,d 3 (by decide)⟩
end Stream
end Isolated

namespace Isolated
open F1.EventWidth F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r d k N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanBound (a k : ℕ) : (k : ℤ) ≤ e (a + k) - e a ∧
    e (a + k) - e a ≤ (k : ℤ) * (2 * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have low := (h.step (a + k)).later
    have up := h.small (a + k)
    rw [h.val] at up
    rw [Nat.cast_succ,add_mul,one_mul]
    change (k:ℤ)+1 ≤ e (a+k+1)-e a ∧ e (a+k+1)-e a ≤ (k:ℤ)*(2*B)+2*B
    omega
end Stream
end Isolated

section
variable {w : Line} {A : Marker} {B M : ℤ}

theorem Actual.hard_length (v : Actual w B M) (u : A.recurs w)
    (h : EventuallyHard w A) : A.len ≤ cutoff B M :=
  OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3.marker_length (w := w) (B := B) (M := M)
    (t := A.stop) (n := A.len) (actual_spec.mp v) u h
end

namespace Isolated
open F1Rows CurlingAudit.Delay CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {i j n r u c z m k : ℕ}
def Settled (D : ℕ → ℕ) (k : ℕ) := ∀ i, Seen D i k
lemma Settled.short (h : Settled D k) (i : ℕ) (l : n ≤ k) : Seen D i n :=
  Often.shortenWord (h i) l
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem skippedBound (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) : n + 1 ≤ (cutoff B M).toNat := by
  have v := h.skippedLate d seen
  have bound := h.layout.actual.hard_length v.live v.hard
  change e (i + (n + 1)) - e i + C.len ≤ cutoff B M at bound
  have := h.layout.best.right.pos
  have := (h.spanBound i (n + 1)).1
  omega
lemma afterLarge (seen : Seen (weight e) i (n + 1))
    (low : ∀ r, r < n → weight e (i + r) < weight e (i + n))
    (test : (cutoff B M).toNat < n + 1 ∨ ∃ j, weight e (i + n) < weight e j) :
    ∃ a, weight e (i + n) ≤ weight e a ∧
      ∀ r, r ≤ n → weight e (a + 1 + r) = weight e (i + r) := by
  by_contra bad
  have d : Skipped (weight e) (weight e (i + n)) i n :=
    ⟨low,le_rfl,fun a l eq => bad ⟨a,l,eq⟩⟩
  rcases test with big|⟨j,lt⟩
  · exact big.not_ge (h.skippedBound d seen)
  exact lt.not_ge (h.skippedTop d seen j)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z : ℕ}

structure FirstPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  pay : ∃ n j p s f, F3Trace.Window w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def FirstPaySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∃ n j p s f, F3Trace.WindowSpec w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma FirstPay.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :
    FirstPay w C e B z t y ↔ FirstPaySpec w C e B z t y := by
  unfold FirstPaySpec
  simp only [← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

structure Follower (D cost : ℕ → ℕ) (t y : ℕ) : Prop where
  seen : CurlingWords.Pair D t y
  least : ∀ b, CurlingWords.Pair D t b → cost y ≤ cost b

def FollowerSpec (D cost : ℕ → ℕ) (t y : ℕ) : Prop :=
  (CurlingWords.Pair D t y) ∧
  (∀ b, CurlingWords.Pair D t b → cost y ≤ cost b)

lemma Follower.iff_spec (D cost : ℕ → ℕ) (t y : ℕ) :
    Follower D cost t y ↔ FollowerSpec D cost t y := by
  unfold FollowerSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma againstPreferred (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ i j, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j := by
  obtain ⟨i,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨i,j,hit,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma fromOne (v : Preferred w C e z) (g : Chosen w C e B x a n)
    (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → q = 1 ∧ r = 1) :
    FirstPay w C e B z (x (n - 1)) (x n) := by
  obtain ⟨i,j,eq,fork⟩ := h.againstPreferred v (n := a + n) (by rwa [g.text _ le_rfl])
  obtain ⟨p,s,f,q,r,d⟩ := g.offers _ _ fork
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  have := (h.localPart g d).1
  exact ⟨v.sample,a + n,j,p,s,f,d,by
    rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega)],g.text _ le_rfl,
    i,eq,fork⟩
lemma payRise (u : FirstPay w C e B z t y) : t < y ∧ price w C e B t < price w C e B y := by
  obtain ⟨n,_,_,_,_,d,rfl,rfl,_⟩ := u.pay
  exact ⟨h.higher d,h.forkPrice d.fork⟩

theorem firstFollower (v : Preferred w C e z) (seen : Present (weight e) t) :
    ∃ y, Follower (weight e) (price w C e B) t y ∧ (y = z ∨ FirstPay w C e B z t y) := by
  have one : Often (weight e) (fun _ => t) 1 := by
    intro T
    obtain ⟨a,l,eq⟩ := seen T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega]; exact eq⟩
  obtain ⟨x,word,cp,cheap⟩ := one.extend h.finite (price w C e B)
  have eq : x 0 = t := cp 0 (by decide)
  refine ⟨x 1,⟨by rw [← eq]; exact word.pair (i := 0) (by decide),?_⟩,?_⟩
  · intro b hb
    apply cheap
    intro T
    obtain ⟨a,l,old,last⟩ := hb T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega,eq]; exact old,last⟩
  by_cases yes : x 1 = z
  · exact Or.inl yes
  obtain ⟨a,_,g⟩ := h.chooseWord word cheap 0
  right
  rw [← eq]
  refine h.fromOne v g yes ?_
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
lemma afterPair (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (diff : x 0 ≠ x 1) (ne : x 2 ≠ z) :
    FirstPay w C e B z (x 1) (x 2) ∧ x 1 < x 0 := by
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (a + 2) j p s f B q r) : q = 1 ∧ r = 1 := by
    have := g.fit _ _ _ _ _ _ d
    have := d.pos
    have := d.small
    have one : q = 1 := by omega
    subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim (diff (h.localFull g d).2.1)
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,d⟩ := h.windowAt v g ne
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  exact ⟨h.fromOne v g ne only,(h.localPart g d).2.2 le_rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n k m z : ℕ}

structure BaseRow (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends Preferred w C e z where
  maxSeen : ∃ i, weight e i = m
  top : ∀ i, weight e i ≤ m
  steady : Settled (weight e) ((cutoff B M).toNat + 4)

def BaseRowSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (PreferredSpec w C e z) ∧
  (∃ i, weight e i = m) ∧
  (∀ i, weight e i ≤ m) ∧
  (Settled (weight e) ((cutoff B M).toNat + 4))

lemma BaseRow.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    BaseRow w C e B M z m ↔ BaseRowSpec w C e B M z m := by
  unfold BaseRowSpec
  simp only [← Preferred.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace BaseRow
variable (v : BaseRow w C e B M z m)
include v
lemma short (i : ℕ) (l : n ≤ 4) : Seen (weight e) i n := v.steady.short i (by omega)
lemma present (i : ℕ) : Present (weight e) (weight e i) :=
  Often.present (v.short i (by decide : 1 ≤ 4)) (i := 0) (by decide)
lemma maximum : Present (weight e) m := by
  obtain ⟨i,rfl⟩ := v.maxSeen
  exact v.present i
lemma minimum : Present (weight e) z := by
  obtain ⟨i,rfl⟩ := v.sample
  exact v.present i
end BaseRow
end Isolated

namespace Isolated
open F3Trace F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {i n q u n' q' : ℕ}
def second (n q : ℕ) := if q = 1 then n - 1 else n - q + 1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma secondLt (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) : weight e (second n q) < weight e u := by
  have pos := v.pos
  by_cases one : q = 1
  · subst q
    rw [second,ite_eq_left rfl,show u = n - 2 by omega]
    exact h.oneAfter v
  rw [second,ite_eq_right one,show u = n + 1 - 3 * q by omega]
  exact h.after v (by omega)
lemma partFacts (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) :
    Restored w (e (second n q + 1)) (e (u + 1)) (e (u + 1) - (e n + s - 3 * p)) ∧
    e (u + 1) - (e n + s - 3 * p) = (weight e (second n q) : ℤ) + (f - (e n - p + s)) := by
  have pos := v.pos
  have rest := v.restore h.layout.actual h.good
  have last : min n (n - q + 1 + 1) = second n q + 1 := by
    unfold second
    split
    · omega
    omega
  rw [show n + 1 + 1 - 3 * q = u + 1 by omega,last] at rest
  refine ⟨reverse rest,?_⟩
  rw [h.val]
  by_cases one : q = 1
  · subst q
    have back := v.back
    have next := v.next
    rw [show n - 1 + 1 = n by omega] at next
    rw [second,ite_eq_left rfl,show n - 1 + 1 = n by omega,show u + 1 = n - 1 by omega]
    omega
  have end_ := v.partialEnd rfl (by omega)
  rw [show n + 2 - 3 * q = u + 1 by omega,
    show n - q + 2 = n - q + 1 + 1 by omega] at end_
  have := v.next
  rw [second,ite_eq_right one]
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z k : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipSame (d : F3Trace.Window w C e n j p s f B q 1)
    (d' : F3Trace.Window w C e i j' p' s' f' B k 1)
    (same : weight e (n - q) = weight e (i - k))
    (next : weight e (second n q) = weight e (second i k)) : s = s' := by
  have := d.fits
  have := d'.fits
  have l : n + 1 = n + 1 - 3 * q + 3 * q := by omega
  have r : i + 1 = i + 1 - 3 * k + 3 * k := by omega
  obtain ⟨f1,e1⟩ := h.partFacts d l
  obtain ⟨f2,e2⟩ := h.partFacts d' r
  have eq := h.unique (h.secondLt d l) (h.secondLt d' r) next f1 f2
  have gap := ((h.literal _ _).mpr same).1
  rw [d.back,← d.next,d'.back,← d'.next] at gap
  omega
lemma forkClash (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (d' : F3Trace.Window w C e n j p s f B 1 1)
    (r : F3Trace.Window w C e i j' p' s' f' B 1 1)
    (same : weight e (n - 1) = weight e (i - 1)) : False := by
  have eq := h.clipSame d' r same (by simpa [second] using same)
  have fork := h.moveFork r.fork (x := i) (y := n - 1) rfl same.symm
  rw [← eq] at fork
  rcases d'.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (d'.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega

theorem repeatFollower (u : Follower (weight e) (price w C e B) t y)
    (pay : FirstPay w C e B z t y) (g : Chosen w C e B x a n)
    (word : Often (weight e) x (n + 1)) (pos : 0 < n) (last : x (n - 1) = t)
    (only : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → q = 1 ∧ r = 1) :
    x n = y := by
  have pair : CurlingWords.Pair (weight e) t (x n) := by
    have cp := word.pair (i := n - 1) (by omega)
    rwa [last,show n - 1 + 1 = n by omega] at cp
  have le := u.least _ pair
  obtain ⟨i,j',p',s',f',r,cmp,iy,_⟩ := pay.pay
  rw [← iy] at le ⊢
  rcases le.eq_or_lt with eq|lt
  · rw [← g.text _ le_rfl] at eq ⊢
    exact (h.priceEq eq).symm
  obtain ⟨_,_,_,_,_,_,fork,d⟩ := h.chosenFork g lt
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  exact False.elim (h.forkClash fork d r (by
    rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega),last,cmp]))
lemma keyedSplit (left : Key w C e B z a (weight e n))
    (v : Preferred w C e z)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    ∃ b, weight e b = z ∧ ForkAt w C (e n) (e (n + 1)) (e b) (e (b + 1)) j := by
  obtain ⟨t,g,eq⟩ := left
  have fork := h.moveFork d (x := t) (y := i) eq.symm rfl
  obtain ⟨u,b,s,le,r⟩ := h.keySplit g fork
  have high := h.moveFork r.fork (x := n) (y := b) eq rfl
  rcases le.eq_or_lt with hit|lt
  · subst j
    exact ⟨b,r.base,high⟩
  exfalso
  refine v.least b i j ?_ r.base
  refine ⟨h.step _,h.step _,d.nn,by have := high.before; omega,d.before,?_,?_,d.low⟩
  · intro x lo hi
    exact (high.common x lo (hi.trans lt)).symm.trans (d.common x lo hi)
  exact (high.common _ d.nn lt).symm.trans d.high
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b c k m n q r u t z N K Y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma noThree (i : ℕ) (l : weight e i = z) (r : weight e (i + 1) = z) :
    weight e (i + 2) ≠ z := by
  intro bad
  have ban := h.ordered i 1 (by decide) (by
    intro t lo hi
    rw [show t = 1 by omega,r]
    exact bad.symm)
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i n q r t u m N z : ℕ}

structure Ordinary (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (x : ℕ → ℕ) (n : ℕ) : Prop where
  two : 2 ≤ n
  prior : x (n - 1) = z → x (n - 2) ≤ z
  predict : (x (n - 2) ≠ x (n - 1) ∧ x n = z) ∨
    (3 ≤ n ∧ x (n - 2) = z ∧ x (n - 1) = z ∧ Key w C e B z (x (n - 3)) (x n))
end Isolated

namespace CurlingLaps
variable {lo : ℕ → Prop} {g back o : ℕ → ℕ} {a b z k n : ℕ}

structure Perm (lo : ℕ → Prop) (g : ℕ → ℕ) (z : ℕ) : Prop where
  small : ∀ a, lo a → a < z
  next : ∀ a, lo a → lo (g a)
  inj : ∀ a b, lo a → lo b → g a = g b → a = b

structure Ring (lo : ℕ → Prop) (g : ℕ → ℕ) (b k : ℕ) (o : ℕ → ℕ) : Prop where
  pos : 0 < k
  start : o 0 = b
  stays : ∀ i, lo (o i)
  step : ∀ i, o (i + 1) = g (o i)
  turn : ∀ i, o (i + k) = o i
  unique : ∀ i p, o i = o (i + p) → k ∣ p

theorem Perm.lap (v : Perm lo g z) (hb : lo b) :
    ∃ k o, Ring lo g b k o := by
  classical
  let f : ℕ → ℕ := Nat.rec b (fun _ x => g x)
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have stays (i : ℕ) : lo (f i) := by
    induction i with
    | zero => exact hb
    | succ i ih => exact v.next _ ih
  have cancel (i p : ℕ) (same : f i = f (i + p)) : f p = b := by
    induction i with
    | zero =>
      rw [Nat.zero_add] at same
      exact same.symm
    | succ i ih =>
      rw [Nat.succ_add] at same
      exact ih (v.inj _ _ (stays i) (stays (i + p)) same)
  have rep : ∃ p, 0 < p ∧ f p = b := by
    let F (i : Fin (z + 1)) : Fin z := ⟨f i.val,v.small _ (stays _)⟩
    have bad : ¬ Function.Injective F := by
      intro one
      have := Fintype.card_le_of_injective F one
      simp at this
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    have same : f i.val = f j.val := congrArg Fin.val eq
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine ⟨j.val - i.val,by omega,cancel i.val _ ?_⟩
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    refine ⟨i.val - j.val,by omega,cancel j.val _ ?_⟩
    rw [show j.val + (i.val - j.val) = i.val by omega]
    exact same.symm
  have minP (P : ℕ → Prop) (s : ∃ n, P n) : ∃ n, P n ∧ ∀ i, P i → n ≤ i :=
    ⟨Nat.find s,Nat.find_spec s,fun i hi => Nat.find_min' s hi⟩
  obtain ⟨h,⟨pos,root⟩,mn⟩ := minP _ rep
  have turn (i : ℕ) : f (i + h) = f i := by
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact root
    | succ i ih =>
      rw [Nat.succ_add]
      exact congrArg g ih
  have divides (p : ℕ) (hit : f p = b) : h ∣ p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases zero : p = 0
      · rw [zero]
        exact dvd_zero _
      have le : h ≤ p := mn p ⟨by omega,hit⟩
      have earlier := turn (p - h)
      rw [Nat.sub_add_cancel le,hit] at earlier
      have div := ih (p - h) (by omega) earlier.symm
      have add : h ∣ p - h + h := dvd_add div (dvd_refl h)
      rwa [Nat.sub_add_cancel le] at add
  exact ⟨h,f,pos,rfl,stays,step,turn,fun i p eq => divides p (cancel i p eq)⟩
lemma Ring.prev (v : Ring lo g b k o) : g (o (k - 1)) = b := by
  have pos := v.pos
  have hit := v.turn 0
  rw [Nat.zero_add,v.start] at hit
  rw [← v.step,show k - 1 + 1 = k by omega,hit]
def spelling (o : ℕ → ℕ) (z a i : ℕ) :=
  if i = 0 then a else if i % 3 = 2 then o (i / 3) else z
lemma spelling_pos (o : ℕ → ℕ) (z a : ℕ) (pos : 0 < n) :
    spelling o z a n = if n % 3 = 2 then o (n / 3) else z :=
  ite_eq_right pos.ne'
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o : ℕ → ℕ} {a c i k n q r m N z : ℕ}
def Low (D : ℕ → ℕ) (z i : ℕ) := Present D i ∧ i < z
def entryWord (o : ℕ → ℕ) (z m i : ℕ) :=
  if i = 0 then m else if i % 3 = 1 then o (i / 3) else z

structure Orbit (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (g o : ℕ → ℕ) (z c k : ℕ) : Prop extends Ring (Low (weight e) z) g c k o where
  keys : ∀ i, Key w C e B z (o i) (o (i + 1))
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
end Orbit
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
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

theorem clip_key (p : ClipPay w C e B q z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u := by
  have le := ForkList.no_smaller (h.clip_fork p lt) (h.key_step k lo)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p
  obtain ⟨m,g,_⟩ := k
  obtain ⟨i,j,s,d⟩ := h.keyHit g
  rw [← d.source] at le ⊢
  exact (h.count_le _ _).mp le
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingRotation
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n q t u y z : ℕ}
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

def JumpToSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop :=
  (Irr (weight e) z t) ∧
  (FollowerSpec (weight e) (costOf w C e B) t y) ∧
  (FirstPaySpec w C e B z t y) ∧
  (t < y) ∧
  (Reg (weight e) z y)

lemma JumpTo.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :
    JumpTo w C e B z t y ↔ JumpToSpec w C e B z t y := by
  unfold JumpToSpec
  simp only [← Follower.iff_spec, ← costOf_eq, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

lemma Chosen.twoLocal (g : Chosen w C e B x a 2) : LocalOnly w C e B (a + 2) := by
  intro _ _ _ _ _ _ d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma onlyClip (g : Chosen w C e B x a n) (loc : LocalOnly w C e B (a + n))
    (diff : x (n - 2) ≠ x (n - 1))
    (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 ∧ r = 1 := by
  have one := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (diff (h.localFull g d).2.1)
  exact ⟨rfl,rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c d i t u y z : ℕ}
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
end Stream
end Isolated

namespace CurlingLaps
abbrev Place := ℕ × ℕ
end CurlingLaps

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
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b c i k m n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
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
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {a b i k n q q' r t u x y z : ℕ}
def slotIndex (n q r : ℕ) := if r = 0 then n - 3 * q else second n q
def Slot (e : ℕ → ℤ) (n q r k t a : ℕ) :=
  r = k ∧ weight e (n - q) = t ∧ weight e (slotIndex n q r) = a
def Via (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :=
  ∃ p s f q, F3Trace.Window w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

def ViaSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) : Prop :=
  ∃ p s f q, F3Trace.WindowSpec w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

lemma Via.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :
    Via w C e B k t a n j ↔ ViaSpec w C e B k t a n j := by
  unfold Via ViaSpec
  simp only [← F3Trace.Window.iff_spec]

structure SelectAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop where
  hit : ∃ j, Via w C e B k t a n j
  unique : ∀ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    price w C e B t ≤ price w C e B (weight e i) → Via w C e B k t a n j

def SelectAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop :=
  (∃ j, ViaSpec w C e B k t a n j) ∧
  (∀ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    costOf w C e B t ≤ costOf w C e B (weight e i) → ViaSpec w C e B k t a n j)

lemma SelectAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) :
    SelectAt w C e B k t a n ↔ SelectAtSpec w C e B k t a n := by
  unfold SelectAtSpec
  simp only [← Via.iff_spec, ← ForkAt.iff_spec, ← costOf_eq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

def Selection (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :=
  ∃ n, SelectAt w C e B k t a n ∧ weight e n = y

def SelectionSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) : Prop :=
  ∃ n, SelectAtSpec w C e B k t a n ∧ weight e n = y

lemma Selection.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :
    Selection w C e B k t a y ↔ SelectionSpec w C e B k t a y := by
  unfold Selection SelectionSpec
  simp only [← SelectAt.iff_spec]

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectOffset (d : F3Trace.Window w C e n j p s f B q k)
    (d' : F3Trace.Window w C e i j' p' s' f' B q' k)
    (cmp : weight e (n - q) = weight e (i - q'))
    (aux : weight e (slotIndex n q k) = weight e (slotIndex i q' k)) : s = s' := by
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := d.fits
    have := d'.fits
    have src : weight e (n - 3 * q) = weight e (i - 3 * q') := aux
    have eq := h.unique (h.completeLess d) (h.completeLess d') src
      (d.completeFrom h.layout.actual h.good rfl (by omega))
      (d'.completeFrom h.layout.actual h.good rfl (by omega))
    have gap := ((h.literal _ _).mpr cmp).1
    omega
  exact h.clipSame d d' cmp aux
lemma sameOffer (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (l : Via w C e B k t a n j) (r' : Via w C e B k t a i j') : False := by
  obtain ⟨_,s,_,q,g,c1,b1⟩ := l
  obtain ⟨_,s',_,q',g',c2,b2⟩ := r'
  have cmp := c1.trans c2.symm
  have eq := h.selectOffset g g' cmp (b1.trans b2.symm)
  have fork := h.moveFork g'.fork (x := i) (y := n - q) rfl cmp.symm
  rw [← eq] at fork
  rcases g.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (g.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma viaPrice (d : Via w C e B k t a n j) :
    price w C e B t < price w C e B (weight e n) := by
  obtain ⟨_,_,_,_,g,rfl,_⟩ := d
  exact h.forkPrice g.fork
lemma selectPrice (p : Selection w C e B k t a y) :
    price w C e B t < price w C e B y := by
  obtain ⟨_,d,rfl⟩ := p
  exact h.viaPrice (Classical.choose_spec d.hit)
lemma cheapestVia (p : Selection w C e B k t a y) (d : Via w C e B k t a n j) :
    price w C e B y ≤ price w C e B (weight e n) := by
  obtain ⟨i,g,rfl⟩ := p
  by_contra! lt
  obtain ⟨l,fork⟩ := h.priceFork lt
  exact h.sameOffer fork (g.unique _ _ fork (h.viaPrice d).le) d
lemma selected (p : Selection w C e B k t a y) (r' : Selection w C e B k t a x) :
    y = x := by
  obtain ⟨i,g,rfl⟩ := p
  obtain ⟨n,d,rfl⟩ := r'
  obtain ⟨_,v⟩ := g.hit
  obtain ⟨_,u'⟩ := d.hit
  exact h.priceEq (le_antisymm (h.cheapestVia ⟨i,g,rfl⟩ u') (h.cheapestVia ⟨n,d,rfl⟩ v))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i k n q r t u v y z : ℕ}
lemma via_of_slot (d : F3Trace.Window w C e n j p s f B q r)
    (g : Slot e n q r k t a) : Via w C e B k t a n j := by
  obtain ⟨rfl,cmp,src⟩ := g
  exact ⟨p,s,f,q,d,cmp,src⟩
lemma Chosen.oneSlot (g : Chosen w C e B x i n) (pos : 0 < n) (last : x (n - 1) = t) :
    Slot e (i + n) 1 1 1 t t := by
  have cmp : weight e (i + n - 1) = t := by
    rw [show i + n - 1 = i + (n - 1) by omega,g.text _ (by omega),last]
  exact ⟨rfl,cmp,by simpa [slotIndex,second] using cmp⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma bySlot (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k t a) : Selection w C e B k t a (x n) := by
  obtain ⟨j,_,_,_,_,_,d⟩ := h.windowAt row g ne
  refine ⟨i + n,⟨⟨j,via_of_slot d (only _ _ _ _ _ _ d)⟩,?_⟩,g.text _ le_rfl⟩
  intro l j fork _
  obtain ⟨_,_,_,_,_,u'⟩ := g.offers l j fork
  exact via_of_slot u' (only _ _ _ _ _ _ u')
lemma byOther (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (base : Selection w C e B k z a y)
    (options : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k z a ∨ Slot e (i + n) q r c y b) :
    x n = y ∨ Selection w C e B c y b (x n) := by
  obtain ⟨l,d,eq⟩ := base
  subst y
  have le : price w C e B (weight e l) ≤ price w C e B (weight e (i + n)) := by
    obtain ⟨_,_,_,_,_,_,pay⟩ := h.windowAt row g ne
    rcases options _ _ _ _ _ _ pay with left|right
    · exact h.cheapestVia ⟨l,d,rfl⟩ (via_of_slot pay left)
    exact (h.viaPrice (via_of_slot pay right)).le
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl ((g.text _ le_rfl).symm.trans (h.priceEq eq).symm)
  have aux (u : ℕ) (j : ℤ)
      (fork : ForkAt w C (e (i + n)) (e (i + n + 1)) (e u) (e (u + 1)) j)
      (high : price w C e B (weight e l) ≤ price w C e B (weight e u)) :
      Via w C e B c (weight e l) b (i + n) j := by
    obtain ⟨p,s,f,q,r,pay⟩ := g.offers _ _ fork
    rcases options _ _ _ _ _ _ pay with left|right
    · obtain ⟨j',via⟩ := d.hit
      have paid := via_of_slot pay left
      obtain ⟨_,_,_,q',d1,cmp1,src1⟩ := paid
      obtain ⟨_,_,_,q'',d2,cmp2,src2⟩ := via
      have offset := h.selectOffset d1 d2 (cmp1.trans cmp2.symm) (src1.trans src2.symm)
      have ref := h.moveFork d2.fork (x := l) (y := i + n - q') rfl (cmp2.trans cmp1.symm)
      rw [← offset] at ref
      have late := d1.pay.shift
      have lt' : price w C e B (weight e u) < price w C e B (weight e l) := by
        apply h.forkPrice (j := j)
        refine ⟨h.step _,h.step _,fork.nn,by have := ref.bound; omega,fork.before,?_,?_,fork.low⟩
        · intro a lo hi
          exact (ref.common _ lo (hi.trans_le late)).trans
            ((d1.fork.common _ lo (hi.trans_le late)).symm.trans (fork.common _ lo hi))
        rcases late.eq_or_lt with hit|strict
        · rw [hit]
          exact ref.high
        exact (ref.common _ fork.nn strict).trans
          ((d1.fork.common _ fork.nn strict).symm.trans fork.high)
      exact False.elim (lt'.not_ge high)
    exact via_of_slot pay right
  obtain ⟨j',fork⟩ := h.priceFork lt
  exact Or.inr ⟨i + n,⟨⟨j',aux l j' fork le_rfl⟩,aux⟩,g.text _ le_rfl⟩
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

theorem free_list (g : BestPair w A C) (v : LiveSpan w A C a b)
    (act : Actual w B M) (start : B ≤ a) :
    NoCube (selfList w A C (depth w A a b)) (depth w A a b-1) := by
  obtain ⟨f,rfl,r⟩ := from_first g v.1.fromA
  intro i q pos le cp
  apply r.noCube act start i q pos
  intro j hi
  exact (spell g v r.toTrace (i+j) (by omega)).symm.trans
    ((cp _ (by omega) (by omega)).trans (spell g v r.toTrace (i+j+q) (by omega)))
lemma Stream.free (h : Stream w A C R S B M L e) (i : ℕ) :
    NoCube (selfList w A C (countOf w A C S (weight e i))) (countOf w A C S (weight e i)-1) := by
  rw [h.count_val]
  exact free_list h.layout.best.toBestPair (h.visit i) h.layout.actual
    ((h.good.trans (h.inc.monotone (Nat.zero_le i))).trans
      (h.layout.firstA (h.step i).start (h.late i)).later.le)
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
lemma StepDiff.opposite (x : StepDiff X Y 2 3) (y : StepDiff X Y 3 2) : False := by
  obtain ⟨j,nn,_,_,a,b,p⟩ := x
  obtain ⟨k,mm,_,_,c,d,q⟩ := y
  rcases lt_trichotomy j k with u|u|u
  · have := q j nn u
    omega
  · subst k
    omega
  have := p k mm u
  omega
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
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_end (lt : weight e i < weight e n) (per : InitialList w A C S (weight e i) (weight e n))
    (nn : 0 ≤ j) (stop : e i+j < e (i+1)) (common : Block w w (e i) (e n) j)
    (lo : w (e i+j) = l) (hi : w (e n+j) = r) (ne : l ≠ r) :
    ∃ x, Direct w A C x (e (i+1)) ∧ x ≤ e i+j ∧
      StepDiff (literalStep w x (e (i+1)))
        (selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1)) l r := by
  obtain ⟨x,y,t,u,d,q,eq,cp,step⟩ := h.back_edge lt per
  have before : x ≤ e i+j := by
    by_contra! bad
    have := cp j nn (by omega)
    exact ne (lo.symm.trans (this.trans hi))
  have past : e n+j < t := by
    by_contra! bad
    have len := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := u.start
    have := q.next.later
    have back := q.next.hit.copy common.tail.flip (by omega) bad
    have := u.last _ (by omega) back
    omega
  refine ⟨x,d,before,?_⟩
  rw [step]
  refine literal_diff (j:=e i+j-x) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rwa [show x+(e i+j-x) = e i+j by omega]
  · rwa [show y+(e i+j-x) = e n+j by omega]
  intro k kl kr
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := u.start
  have lit := common (x-e i+k) (by omega) (by omega)
  rwa [show e i+(x-e i+k) = x+k by omega,show e n+(x-e i+k) = y+k by omega] at lit
lemma terminal_initial (lt : weight e i < weight e n) (fork : ForkAt w C
    (e n) (e (n+1)) (e i) (e (i+1)) j) (late : e (i+1)-C.len ≤ e i+j) :
    InitialList w A C S (weight e i) (weight e n) := by
  obtain ⟨x,t⟩ := h.last_on i
  have cp := (h.read_edge t fork.common.flip fork.bound fork.before (h.last_before t late) lt).1
  have := (h.count_lt _ _).mpr lt
  intro k l
  exact (cp k (by omega)).symm.trans (self_shift this.le k)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb CurlingRotation
variable {w : Line} {A C : Marker} {B M L j p s f : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n q u v a z m y : ℕ}
def TwoSelf (w : Line) (A C : Marker) (S : Row) (m : ℕ) : Prop :=
  ∃ X Y, ∀ i, i < countOf w A C S m-1 →
    selfList w A C (countOf w A C S m) i = X ∨ selfList w A C (countOf w A C S m) i = Y

structure RiseAt (w : Line) (A C : Marker) (S : Row) (z m : ℕ) : Prop where
  pos : 0 < countOf w A C S z
  lt : countOf w A C S z < countOf w A C S m
  per : InitialList w A C S z m
  sign : ∃ x b, Direct w A C x b ∧
    StepDiff (literalStep w x b)
      (selfList w A C (countOf w A C S m) (countOf w A C S z-1)) 2 3
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma rise_at (lt : weight e i < weight e n)
    (g : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (late : e (i+1)-C.len ≤ e i+j) :
    RiseAt w A C S (weight e i) (weight e n) := by
  have per := h.terminal_initial lt g late
  obtain ⟨x,d,_,l⟩ := h.split_end lt per g.nn g.before g.common.flip g.low g.high (by decide)
  exact ⟨h.count_pos i,(h.count_lt _ _).mpr lt,per,x,_,d,l⟩
lemma rise_partial (d : F3Trace.Window w C e n j p s f B q 1) :
    RiseAt w A C S (weight e (n-q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact h.rise_at (h.higher d) d.fork (by omega)
lemma rise_pay (d : FirstPay w C e B z z m) : RiseAt w A C S z m := by
  obtain ⟨_,_,_,_,_,v,rfl,rfl,_⟩ := d.pay
  exact h.rise_partial v
lemma rise_different (r : RiseAt w A C S z (weight e v)) (lt : weight e n < weight e v)
    (fork : ForkAt w C (e n) (e (n+1)) (e v) (e (v+1)) j)
    (per : InitialList w A C S (weight e n) (weight e v)) :
    selfList w A C (countOf w A C S (weight e v)) (countOf w A C S (weight e n)-1) ≠
      selfList w A C (countOf w A C S (weight e v)) (countOf w A C S z-1) := by
  intro same
  obtain ⟨x,b,d,up⟩ := r.sign
  obtain ⟨t,l,_,down⟩ := h.split_end lt per fork.nn fork.bound fork.common fork.high
    fork.low (by decide)
  rw [same,direct_literal h.layout.best.toBestPair l d] at down
  exact up.opposite down

theorem full_rise (r : RiseAt w A C S z m) (d : SplitAt w C e m a n u v j)
    (lt : weight e n < m) :
    countOf w A C S z < countOf w A C S a ∨
    (countOf w A C S z = countOf w A C S a ∧ countOf w A C S z+2 ≤ countOf w A C S m ∧
      TwoSelf w A C S m) := by
  rw [← d.base] at r lt ⊢
  have sm := (h.count_lt _ _).mpr lt
  have inc := r.lt
  have nz := r.pos
  have pos := h.count_pos n
  have eq := d.base
  obtain ⟨short,ag⟩ := h.key_agree d
  rw [← eq] at short ag
  by_cases more : countOf w A C S z < countOf w A C S a
  · exact Or.inl more
  let top := countOf w A C S (weight e v)
  let stride := top-countOf w A C S (weight e n)
  let k := top-countOf w A C S a-2
  let c := selfList w A C top
  have cp : Agree c stride k := fun i l => (ag i l).trans (self_shift sm.le i)
  have reject : HasStep c (top-1) stride → c (top-1-stride) ≠ c (top-1-(top-countOf w A C S z)) := by
    intro per
    rw [show top-1-stride = countOf w A C S (weight e n)-1 by unfold stride top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d.fork per
  by_contra bad
  apply complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=stride) (by unfold stride top; omega) (by unfold stride top; omega)
    cp (by unfold stride k top; omega) (by unfold k top; omega) reject
  intro edge X Y
  by_contra! no
  apply bad
  unfold k top at edge
  exact Or.inr ⟨by omega,by omega,X,Y,fun i h' => or_iff_not_imp_left.mpr (no i h')⟩

theorem payment_rise (r : RiseAt w A C S z m) (sample : ∃ i, weight e i = z)
    (d : F3Trace.Window w C e n j p s f B q 0)
    (atM : weight e (n-q) = m) (lt : weight e n < m) :
    z < weight e (n-3*q) ∨ (z = weight e (n-3*q) ∧
      countOf w A C S z+2 ≤ countOf w A C S m ∧ TwoSelf w A C S m) := by
  obtain ⟨i,rfl⟩ := sample
  have t : SplitAt w C e m (weight e (n-3*q)) n (n-3*q) (n-q) s :=
    ⟨d.fork,rfl,atM,h.completeLess d,
      d.completeFrom h.layout.actual h.good rfl (by have := d.fits; omega)⟩
  have res := h.full_rise r t lt
  rwa [h.count_lt,h.count_eq] at res
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {B M L j k : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n a b z m y v : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_price (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (q : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) k) (l : j < k) :
    price w C e B (weight e b) < price w C e B (weight e a) := by
  apply h.forkPrice (j:=j)
  exact ⟨p.left,q.left,p.nn,p.bound,by have := q.bound; omega,
    fun t lt hi => (p.common _ lt hi).trans (q.common _ lt (hi.trans l)).symm,
    p.high,(q.common _ p.nn l).trans p.low⟩
lemma in_last (d : FirstPay w C e B z z v)
    (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (tag : weight e i = z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    e (i+1) < e i + j + C.len := by
  obtain ⟨n,_,_,s,_,win,cmp,rfl,_⟩ := d.pay
  have base := cmp.trans tag.symm
  have f := h.moveFork win.fork (x:=n) (y:=i) rfl base
  have order := le_of_not_gt fun lt => le.not_gt (h.split_price p f lt)
  have := ((h.literal _ _).mpr base).1
  have := win.next
  have := win.back
  have := (win.clip.resolve_left (by omega)).2
  omega
lemma price_above (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (ne : weight e a ≠ z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    z < weight e a ∧ RiseAt w A C S z (weight e a) := by
  obtain ⟨i,j,tag,f⟩ := h.againstPreferred g ne
  have last := h.in_last d f tag le
  have lt := h.clippedHigher f last
  rw [← tag]
  exact ⟨lt,h.rise_at lt f (by omega)⟩

theorem cheaper_high (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (low : weight e a < z) :
    price w C e B v < price w C e B (weight e a) := by
  by_contra! bad
  exact low.not_ge (h.price_above g d low.ne bad).1.le

theorem make_final (g : BaseRow w C e B M z m) (d : FirstPay w C e B z z m)
    (top : ∀ i, z < weight e i → weight e i = m) : FinalPair w C e B M z m := by
  refine ⟨g,top,?_⟩
  intro a b j f mx
  have lt := h.forkPrice f
  rw [mx] at lt
  have tag : weight e b = z := by
    by_contra ne
    have := top _ (h.price_above g.toPreferred d ne lt.le).1
    rw [this] at lt
    exact lt_irrefl _ lt
  exact ⟨tag,h.in_last d f tag (by rw [mx])⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n p t v y z : ℕ}

structure FirstRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop where
  row : BaseRow w C e B M z m
  pay : FirstPay w C e B z z v
  pick : Selection w C e B 1 z z v
  lt : z < v
  le : v ≤ m

def FirstRiseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (FirstPaySpec w C e B z z v) ∧
  (SelectionSpec w C e B 1 z z v) ∧
  (z < v) ∧
  (v ≤ m)

lemma FirstRise.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    FirstRise w C e B M z v m ↔ FirstRiseSpec w C e B M z v m := by
  unfold FirstRiseSpec
  simp only [← BaseRow.iff_spec, ← FirstPay.iff_spec, ← Selection.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordOrder (o : Often (weight e) x n) (i p : ℕ) (pos : 0 < p) (fit : i + 3 * p ≤ n)
    (eq : ∀ r, 0 < r → r < 2 * p → x (i + r) = x (i + p + r)) : x i < x (i + p) := by
  obtain ⟨a,_,g⟩ := o 0
  have lt := h.ordered (a + i) p pos (by
    intro r l hi
    rw [Nat.add_assoc a i r,Nat.add_assoc a i p,Nat.add_assoc a (i + p) r,
      g _ (by omega),g _ (by omega)]
    exact eq _ l hi)
  rwa [Nat.add_assoc a i p,g i (by omega),g _ (by omega)] at lt
lemma wordDouble (g : Chosen w C e B x i n) (len : 2 ≤ n)
    (high : x (n - 1) ≤ x (n - 2)) : x n ≠ x (n - 1) := by
  intro eq
  have lt := h.ordered (i + (n - 2)) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega,show i + (n - 2) + 1 = i + (n - 1) by omega,
      show i + (n - 1) + 1 = i + n by omega,g.text _ (by omega),g.text _ le_rfl,eq])
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,g.text _ (by omega),
    g.text _ (by omega)] at lt
  omega
lemma highBase (row : Preferred w C e z) (l : Present (weight e) a) (gt : z < a) :
    CurlingWords.Pair (weight e) a z := by
  obtain ⟨b,d,rfl|other⟩ := h.firstFollower row l
  · exact d.seen
  exact False.elim (gt.not_ge (h.first_le other).1)
lemma localBase (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (diff : x (n - 2) ≠ x (n - 1))
    (gt : z < x (n - 1)) : x n = z := by
  by_contra ne
  have pay := h.fromOne row g ne (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  exact gt.not_ge (h.first_le pay).1
lemma localUp (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) :
    FirstPay w C e B z z (x n) ∧ Selection w C e B 1 z z (x n) := by
  have ne : x n ≠ z := by rw [← last]; exact h.wordDouble g len (by omega)
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (i + n) j p s f B q r) : q = 1 ∧ r = 1 :=
    h.onlyClip g loc (by omega) d
  have pay := h.fromOne row g ne only
  rw [last] at pay
  refine ⟨pay,h.bySlot row g ne ?_⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := only j p s f q r d
  exact g.oneSlot (by omega) last

theorem firstRise (row : BaseRow w C e B M z m) (lt : z < m) :
    ∃ v, FirstRise w C e B M z v m := by
  obtain ⟨x,i,_,l,r,g⟩ := h.pickPair (h.highBase row.toPreferred row.maximum lt)
  obtain ⟨pay,sel⟩ := h.localUp row.toPreferred g g.twoLocal le_rfl
    (show z < x 0 by omega) r
  exact ⟨x 2,row,pay,sel,(h.first_le pay).2.1,le_of_eq_of_le (g.text _ le_rfl).symm (row.top _)⟩
lemma nextUp (d : FirstRise w C e B M z v m) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) : x n = v :=
  h.selected (h.localUp d.row.toPreferred g loc len gt last).2 d.pick

theorem highTriple (d : FirstRise w C e B M z v m) (l : Present (weight e) a)
    (gt : z < a) : Triple (weight e) a z v := by
  obtain ⟨x,i,o,left,right,g⟩ := h.pickPair (h.highBase d.row.toPreferred l gt)
  have end_ := h.nextUp d g g.twoLocal le_rfl (show z < x 0 by omega) right
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [left,right,end_] at tr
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
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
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
end Stream
end Isolated


end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
