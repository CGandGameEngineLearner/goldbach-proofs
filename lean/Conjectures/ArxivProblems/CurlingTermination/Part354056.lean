import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540562
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354056, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H1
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

theorem Stream.noMaximum (h : Stream w A C R S B M L e) (row : BaseRow w C e B M z z) :
    False := by
  obtain ⟨f,a⟩ := h.tape
  obtain ⟨_,_,_,q,clip,key⟩ := h.topJoint row
  have kb := (row.keyLow key).2
  have lower := (row.clipLow clip).2
  obtain ⟨n,_,_,_,_,win,rfl,rfl,i,tag,fo⟩ := clip
  obtain ⟨O,gate⟩ := a.gate_exists
  have lt := h.secondLt win (u:=n+1-3*q) (by have := win.fits; omega)
  exact a.joint_dead row (Or.inl fun i l => (l.not_ge (row.top i)).elim) win tag fo key kb lower
    gate (lt.trans_le (row.top _)) (a.partial_k gate win)
end Isolated

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.BaseRowSpec w ⟨c,l⟩ e B M z z → False := by
  intro w B M a k c l x y u v L e z path data_
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.BaseRow.iff_spec w C e B M z z).mpr data_
  exact h.noMaximum d

end OMA.CurlingR3H1R1H1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354056 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1.H1 := by
  exact OMA.CurlingR3H1R1H1.conclude
