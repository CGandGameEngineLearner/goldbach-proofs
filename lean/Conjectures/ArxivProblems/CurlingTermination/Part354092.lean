import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540922
import Conjectures.ArxivProblems.CurlingTermination.Part353904
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354092, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H4
namespace F1.WindowDigits

/- Encoding a bounded return history by decimal digits -/

def digit (w i : ℕ) : ℕ := w / 10^i % 10
def read (w j : ℕ) : ℕ := digit w (j-1)
def echo (w q m : ℕ) : Bool := w % 10^m == (w / 10^q) % 10^m
def append (w x : ℕ) : ℕ := w*10 + x
def packed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => append (packed d t) (d t)
lemma shift (w q i : ℕ) : digit (w / 10^q) i = digit w (q+i) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,pow_add]
lemma strip (w i : ℕ) : digit w (i+1) = digit (w/10) i := by
  simpa only [pow_one,Nat.add_comm 1 i] using (shift w 1 i).symm
lemma split_low (w n : ℕ) : w % 10^(n+1) = w % 10 + 10*((w/10) % 10^n) := by
  have eq := Nat.mod_add_div w (10^(n+1))
  have sub := Nat.mod_add_div (w/10) (10^n)
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_assoc] at eq
  rw [pow_succ']
  omega
lemma same_low (u v n : ℕ) :
    u % 10^n = v % 10^n ↔ ∀ i < n, digit u i = digit v i := by
  induction n generalizing u v with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [split_low,split_low]
    constructor
    · intro e i lo
      cases i with
      | zero =>
        simp only [digit,pow_zero,Nat.div_one]
        omega
      | succ i =>
        rw [strip,strip]
        exact (ih (u/10) (v/10)).mp (by omega) i (by omega)
    · intro h
      have low := h 0 (by omega)
      simp only [digit,pow_zero,Nat.div_one] at low
      have high := (ih (u/10) (v/10)).mpr (fun i hi => by
        rw [← strip,← strip]
        exact h _ (by omega))
      rw [low,high]

theorem echo_iff {w q m : ℕ} :
    echo w q m = true ↔ ∀ j, 0 < j → j ≤ m → read w j = read w (j+q) := by
  rw [echo,beq_iff_eq,same_low]
  constructor
  · intro h j pos le
    have eq := h (j-1) (by omega)
    rw [shift,show q+(j-1) = j+q-1 by omega] at eq
    exact eq
  intro h i lt
  have eq := h (i+1) (by omega) (by omega)
  rw [shift]
  rwa [read,read,show i+1+q-1 = q+i by omega] at eq
lemma read_append {w j x : ℕ} (small : x < 10) (pos : 0 < j) :
    read (append w x) (j+1) = read w j := by
  rw [read,read,show j+1-1 = j-1+1 by omega,strip,append,
    show (w*10+x)/10 = w by omega]
lemma read_packed {d : ℕ → ℕ} {t j : ℕ} (small : ∀ i < t, d i < 10)
    (pos : 0 < j) (le : j ≤ t) : read (packed d t) j = d (t-j) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    have end_ := small t (by omega)
    cases j with
    | zero => omega
    | succ j =>
      rw [packed,show t+1-(j+1) = t-j by omega]
      by_cases zero : j = 0
      · subst j
        simp only [read,digit,append,Nat.sub_zero,Nat.sub_self,pow_zero,Nat.div_one]
        omega
      rw [read_append end_ (by omega)]
      exact ih (fun i l => small _ (by omega)) (by omega) (by omega)
end F1.WindowDigits

namespace F1.LowWalk
open WindowDigits
def heavier (u v : ℕ) : Bool :=
  decide (u = v ∨ u = 0 ∧ 1 ≤ v ∧ v ≤ 3 ∨ u = 4 ∧ v = 0)
def blocked (w t : ℕ) : Bool :=
  (List.range (t/3+1)).any fun q =>
    decide (0 < q) && heavier (read w (3*q)) (read w (2*q)) && echo w q (2*q-1)
def usual (w y : ℕ) : ℕ :=
  if 2 ≤ read w 1 then read w 1 - 1 else
    if read w 1 = 0 ∧ read w 2 = 0 then y else 0
def source (w y d q r : ℕ) : Bool :=
  let x := read w q
  let u := read w (3*q-r)
  if r = 0 then
    decide ((x = 0 → u = 1 → y = 1 → d = 1) ∧
            (x = 0 → u = 3 → y = 2 → d ≠ 2))
  else
    let c := read w (q-1)
    decide ((c = 0 → u = 4) ∧ (x = 3 → c = 2 → u ≠ 0))
def test (w t y d q r : ℕ) : Bool :=
  decide (2*q ≤ t+r ∧ read w q ≠ 1) &&
  echo w q (min (t-q) (2*q-1-r)) &&
  decide (r = 1 → (read w q = 2 → d = 1) ∧ (read w q = 0 → d = 4)) &&
  (decide (t+r < 3*q) || source w y d q r)
def exception (w t y d : ℕ) : Bool :=
  (List.range ((t+1)/2+1)).any fun q =>
    decide (2 ≤ q) && (test w t y d q 0 || test w t y d q 1)
def allow (w t y d : ℕ) : Bool :=
  decide (2 ≤ y → read w 1 = 0 → read w 2 = 1 → d ≠ 4) &&
  (decide (d = usual w y) || (decide (read w 1 ≤ 1) && exception w t y d))
def closes (y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,w,t => blocked w t
  | fuel+1,w,t => blocked w t || (List.range 5).all fun d =>
      (!allow w t y d) || (decide (d < 4) && closes y fuel (append w d) (t+1))
def Small (d : ℕ → ℕ) (t : ℕ) : Prop := ∀ i, 0 < i → i < t → d i < 4

structure Play (d : ℕ → ℕ) (y start n : ℕ) : Prop where
  range : ∀ i < n, d i ≤ 4
  live : ∀ t, start ≤ t → t ≤ n → Small d t → blocked (packed d t) t = false
  step : ∀ t, start ≤ t → t < n → Small d t → allow (packed d t) t y (d t) = true

theorem Play.impossible {d : ℕ → ℕ} {y start n t fuel : ℕ}
    (v : Play d y start n) (lo : start ≤ t) (fit : t+fuel ≤ n)
    (small : Small d t) (pass : closes y fuel (packed d t) t = true) : False := by
  induction fuel generalizing t with
  | zero =>
    rw [closes,v.live _ lo (by omega) small] at pass
    contradiction
  | succ fuel ih =>
    rw [closes,v.live _ lo (by omega) small,Bool.false_or,List.all_eq_true] at pass
    have bound := v.range t (by omega)
    have next := pass (d t) (List.mem_range.mpr (by omega))
    rw [v.step _ lo (by omega) small,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq] at next
    refine ih (t := t+1) (by omega) (by omega) ?_ next.2
    intro i pos lt
    rcases lt_or_eq_of_le (show i ≤ t by omega) with l|rfl
    · exact small i pos l
    exact next.1
end F1.LowWalk

namespace F1.LowWalk
open WindowDigits

structure Trial (d : ℕ → ℕ) (y t q r : ℕ) : Prop where
  big : 2 ≤ q
  tag : r ≤ 1
  width : 2*q ≤ t+r
  copies : ∀ k, t+1+r ≤ k+3*q → k+q < t → d k = d (k+q)
  below : d (t-q) ≠ 1
  partial_t : r = 1 → d (t-q) = 2 → d t = 1
  partial_w : r = 1 → d (t-q) = 0 → d t = 4
  jump : r = 1 → 3*q ≤ t+1 → d (t-q+1) = 0 → d (t+1-3*q) = 4
  shrink : r = 1 → 3*q ≤ t+1 → d (t-q) = 3 → d (t-q+1) = 2 → d (t+1-3*q) ≠ 0
  mandatory : r = 0 → 3*q ≤ t → d (t-q) = 0 → d (t-3*q) = 1 → y = 1 → d t = 1
  half : r = 0 → 3*q ≤ t → d (t-q) = 0 → d (t-3*q) = 3 → y = 2 → d t ≠ 2
variable {d : ℕ → ℕ} {y t q r : ℕ}

theorem Trial.tested (v : Trial d y t q r) (fit : ∀ i < t, d i < 10) :
    test (packed d t) t y (d t) q r = true := by
  have := v.tag
  have := v.width
  have := v.big
  have digit_at (j : ℕ) (lo : 0 < j) (hi : j ≤ t) :
      read (packed d t) j = d (t-j) := read_packed fit lo hi
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc]
  refine ⟨v.width,by rw [digit_at q (by omega) (by omega)]; exact v.below,
    echo_iff.mpr ?_,?_,?_⟩
  · intro j pos le
    rw [digit_at j pos (by omega),digit_at (j+q) (by omega) (by omega)]
    have cp := v.copies (t-(j+q)) (by omega) (by omega)
    rw [show t-(j+q)+q = t-j by omega] at cp
    exact cp.symm
  · intro eq
    rw [digit_at q (by omega) (by omega)]
    exact ⟨v.partial_t eq,v.partial_w eq⟩
  rcases lt_or_ge (t+r) (3*q) with lt|le
  · exact Or.inl lt
  right
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · simp only [source,Nat.sub_zero,ite_true,decide_eq_true_eq]
    rw [digit_at q (by omega) (by omega),digit_at (3*q) (by omega) (by omega)]
    exact ⟨v.mandatory rfl le,v.half rfl le⟩
  simp only [source,ite_eq_right (by decide : (1:ℕ) ≠ 0),decide_eq_true_eq]
  rw [digit_at q (by omega) (by omega),digit_at (3*q-1) (by omega) (by omega),
    digit_at (q-1) (by omega) (by omega),show t-(q-1) = t-q+1 by omega,
    show t-(3*q-1) = t+1-3*q by omega]
  exact ⟨v.jump rfl le,v.shrink rfl le⟩

theorem Trial.accepted (v : Trial d y t q r) (fit : ∀ i < t, d i < 10) :
    exception (packed d t) t y (d t) = true := by
  have := v.tag
  have := v.width
  rw [exception,List.any_eq_true]
  refine ⟨q,List.mem_range.mpr (by omega),?_⟩
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨v.big,?_⟩
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact Or.inl (v.tested fit)
  exact Or.inr (v.tested fit)
end F1.LowWalk

namespace F1.LowWalk
open WindowDigits
def ordinary (d : ℕ → ℕ) (y t : ℕ) : ℕ :=
  if 2 ≤ d (t-1) then d (t-1) - 1 else
    if d (t-1) = 0 ∧ d (t-2) = 0 then y else 0

structure Legal (d : ℕ → ℕ) (y start n : ℕ) : Prop where
  begin_ : 3 ≤ start
  range : ∀ i < n, d i ≤ 4
  safe : ∀ a q, 0 < q → a+3*q ≤ n → Small d (a+3*q) →
    (d a = d (a+q) ∨ d a = 0 ∧ 1 ≤ d (a+q) ∧ d (a+q) ≤ 3 ∨
      d a = 4 ∧ d (a+q) = 0) →
    (∀ i, 0 < i → i < 2*q → d (a+i) = d (a+i+q)) → False
  gate : ∀ t, start ≤ t → t < n → Small d t →
    2 ≤ y → d (t-1) = 0 → d (t-2) = 1 → d t ≠ 4
  rule : ∀ t, start ≤ t → t < n → Small d t →
    d t ≠ ordinary d y t → d (t-1) ≤ 1 ∧ ∃ q r, Trial d y t q r
namespace Legal
variable {d : ℕ → ℕ} {y start n t : ℕ}
variable (h : Legal d y start n)
include h
lemma ready (fit : t ≤ n) : ∀ i < t, d i < 10 := by
  intro i hi
  have := h.range i (by omega)
  omega
lemma lives (fit : t ≤ n) (small : Small d t) : blocked (packed d t) t = false := by
  by_contra bad
  have yes : blocked (packed d t) t = true := by
    cases eq : blocked (packed d t) t with
    | false => exact (bad eq).elim
    | true => rfl
  rw [blocked,List.any_eq_true] at yes
  obtain ⟨q,le,v⟩ := yes
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at v
  rw [List.mem_range] at le
  obtain ⟨pos,heavy,raw⟩ := v
  have digits := h.ready fit
  rw [heavier,decide_eq_true_eq,read_packed digits (by omega : 0 < 3*q) (by omega),
    read_packed digits (by omega : 0 < 2*q) (by omega)] at heavy
  apply h.safe (t-3*q) q pos (by omega) (by rwa [Nat.sub_add_cancel (by omega : 3*q ≤ t)])
  · rwa [show t-3*q+q = t-2*q by omega]
  intro i lo hi
  have eq := echo_iff.mp raw (2*q-i) (by omega) (by omega)
  rw [read_packed digits (by omega) (by omega),read_packed digits (by omega) (by omega),
    show t-(2*q-i) = t-3*q+i+q by omega,show t-(2*q-i+q) = t-3*q+i by omega] at eq
  exact eq.symm

theorem play : Play d y start n := by
  refine ⟨h.range,fun _ _ fit sm => h.lives fit sm,?_⟩
  intro t lo fit sm
  have := h.begin_
  have valid := h.ready fit.le
  have last := read_packed valid (by decide : 0 < 1) (by omega)
  have prev := read_packed valid (by decide : 0 < 2) (by omega)
  simp only [allow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,usual,last,prev]
  refine ⟨h.gate t lo fit sm,?_⟩
  by_cases eq : d t = ordinary d y t
  · exact Or.inl eq
  obtain ⟨low,q,r,v⟩ := h.rule t lo fit sm eq
  exact Or.inr ⟨low,v.accepted valid⟩
end Legal
end F1.LowWalk

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

structure Graded (w : Line) (A C : Marker) (e : ℕ → ℤ) (price : Seq) (J i u : ℕ) : Prop where
  bound : u ≤ 4
  small : u = 0 ↔ counts w C e i = 1
  high : u = 4 ↔ 1 < counts w C e i
  chain : counts w C e i = 0 → Rise w A C e price J i (u-1)
lemma Graded.self {u : ℕ} (v : Graded w A C e price J i u) :
    counts w C e i = 0 ↔ 1 ≤ u ∧ u ≤ 3 := by
  have := v.bound
  have := v.small
  have := v.high
  omega

structure Scale (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) : Prop
    extends Book w A C R S B M L e price Q 1 where
  summit : Greatest (spanLabel e) price J
  grade : ∀ i, Graded w A C e price J i (D (spanLabel e i))

theorem Book.scale (h : Book w A C R S B M L e price Q 1)
    (g : Greatest (spanLabel e) price J) :
    ∃ D, Scale w A C R S B M L e price Q J D := by
  have make (X : ℕ) : ∃ u, ∀ i, spanLabel e i = X → Graded w A C e price J i u := by
    by_cases seen : ∃ i, spanLabel e i = X
    · obtain ⟨j,rfl⟩ := seen
      rcases Nat.eq_zero_or_pos (counts w C e j) with zero|pos
      · obtain ⟨n,v⟩ := h.block g zero
        have := h.rise_bound g v
        refine ⟨n+1,?_⟩
        intro i eq
        have self := (h.count_unique eq).trans zero
        obtain ⟨m,u⟩ := h.block g self
        have tie := h.rise_eq u v eq
        subst m
        exact ⟨by omega,by omega,by omega,fun _ => u⟩
      by_cases one : counts w C e j = 1
      · refine ⟨0,?_⟩
        intro i eq
        have := h.count_unique eq
        exact ⟨by omega,by omega,by omega,fun bad => by omega⟩
      refine ⟨4,?_⟩
      intro i eq
      have := h.count_unique eq
      exact ⟨by omega,by omega,by omega,fun bad => by omega⟩
    exact ⟨0,fun i eq => (seen ⟨i,eq⟩).elim⟩
  choose D v using make
  exact ⟨D,h,g,fun i => v _ i rfl⟩
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma winner_digit : D (Q 1) = 0 := by
  obtain ⟨i,_,eq⟩ := h.head 0
  rw [← eq]
  exact (h.grade i).small.mpr (h.winner eq)
lemma top_digit : D (Q (cap w C S)) = 4 := by
  obtain ⟨i,_,eq⟩ := h.counted (by have := h.cap_two; omega : 0 < cap w C S) le_rfl 0
  rw [← eq]
  exact (h.grade i).high.mpr (by rw [h.peak_count eq]; exact h.cap_two)
lemma at_zero (z : D (spanLabel e i) = 0) : spanLabel e i = Q 1 :=
  h.atCount ((h.grade i).small.mp z) (by omega)
lemma at_one : D (spanLabel e i) = 1 ↔ spanLabel e i = J := by
  constructor
  · intro one
    have c := ((h.grade i).chain ((h.grade i).self.mpr (by omega))).last
    rwa [one,show 1-1 = 0 by omega,Nat.add_zero] at c
  intro eq
  have self := h.isSelf h.summit eq
  have := (h.grade i).self.mp self
  by_contra ne
  have v := (h.grade i).chain self
  have up := v.inc 0 (by omega)
  rw [Nat.add_zero,eq] at up
  exact up.not_ge (h.summit.peak _)
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma tail_digit (left : counts w C e i = 0) (right : counts w C e j = 0)
    (le : D (spanLabel e j) ≤ D (spanLabel e i)) :
    spanLabel e (i+(D (spanLabel e i)-D (spanLabel e j))) = spanLabel e j := by
  have := (h.grade j).self.mp right
  obtain ⟨a,v⟩ := ((h.grade i).chain left).suffix
  obtain ⟨b,u⟩ := ((h.grade j).chain right).suffix
  have eq := h.copy_suffix v u (k := D (spanLabel e j)-1) (by omega) le_rfl
  rwa [Nat.sub_self,Nat.add_zero,show D (spanLabel e i)-1-(D (spanLabel e j)-1) =
    D (spanLabel e i)-D (spanLabel e j) by omega] at eq
lemma same_digit (eq : D (spanLabel e i) = D (spanLabel e j))
    (small : D (spanLabel e j) < 4) : spanLabel e i = spanLabel e j := by
  by_cases win : D (spanLabel e j) = 0
  · exact (h.at_zero (eq.trans win)).trans (h.at_zero win).symm
  have same := h.tail_digit (i := i) (j := j) ((h.grade i).self.mpr (by omega))
    ((h.grade j).self.mpr (by omega)) eq.ge
  rwa [eq,Nat.sub_self,Nat.add_zero] at same
lemma earlier (left : counts w C e i = 0) (right : counts w C e j = 0)
    (le : D (spanLabel e j) ≤ D (spanLabel e i)) :
    price (spanLabel e i) ≤ price (spanLabel e j) := by
  have := (h.grade j).self.mp right
  rcases le.eq_or_lt with eq|lt
  · exact (congrArg price (h.same_digit eq.symm (by omega))).le
  have inc := ((h.grade i).chain left).lt
    (k := D (spanLabel e i)-D (spanLabel e j)) (by omega) (by omega)
  rw [h.tail_digit left right le] at inc
  exact inc.le
lemma rises (left : counts w C e i = 0)
    (up : price (spanLabel e i) < price (spanLabel e j)) :
    1 ≤ D (spanLabel e j) ∧ D (spanLabel e j) < D (spanLabel e i) := by
  have right : counts w C e j = 0 := by
    by_contra! bad
    exact up.not_ge (h.prefers j i (by omega) left).le
  exact ⟨((h.grade j).self.mp right).1,lt_of_not_ge fun le =>
    up.not_ge (h.earlier right left le)⟩
lemma down (gt : 2 ≤ D (spanLabel e i)) (le : D (spanLabel e i) ≤ 3) :
    D (spanLabel e (i+1)) = D (spanLabel e i)-1 := by
  have left := (h.grade i).self.mpr (by omega)
  have u := (h.grade i).chain left
  have hi := h.rises left (u.inc 0 (by omega))
  simp only [Nat.add_zero] at hi
  by_contra ne
  have step := u.inc 1 (by omega)
  have eq := (h.at_one (i := i+1)).mp (by omega)
  rw [eq] at step
  exact step.not_ge (h.summit.peak _)
lemma last_digit : D J = 1 := by
  obtain ⟨i,_,eq⟩ := h.summit.live 0
  rw [← eq]
  exact h.at_one.mpr eq
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

structure Response (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) (Y : ℕ) (α : ℤ) : Prop
    extends Scale w A C R S B M L e price Q J D where
  turn : Turn (spanLabel e) price J (Q 1) Y
  key : KeyAt w A e price Y α
  digit : 1 ≤ D Y ∧ D Y ≤ 3
  restored : ∀ i j, spanLabel e i = J → spanLabel e j = Q 1 →
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-α)

theorem Scale.response (h : Scale w A C R S B M L e price Q J D)
    (low : Shadow w C L) :
    ∃ Y α, Response w A C R S B M L e price Q J D Y α := by
  obtain ⟨Y,tr,late⟩ := h.first_exit h.summit
  obtain ⟨a,s,_,u⟩ := late 0
  have z := (h.inner_exit low h.summit u).2.2.2
  have self := h.isSelf h.summit u.begin_
  have one := h.winner u.two
  have short := h.self_short self (j := a+2) (by omega)
  rw [u.begin_,u.two] at short
  refine ⟨Y,s,h,tr,h.key_of_turn tr short ?_,?_,?_⟩
  · intro i s' v
    exact forkUnique v.fork (h.relocate u.fork
      (u.next.trans v.next.symm) (u.two.trans v.two.symm))
  · rw [← u.next]
    exact (h.grade _).self.mp z
  intro i j left right
  have := h.winner right
  have := h.labelSize right
  have := h.labelSize u.two
  have : e (a+2+1) = e (a+3) := rfl
  rw [show e (j+1)-e j-s = e (a+3)-e (a+2)-s by omega]
  exact h.switchK (i := a) (j := a+2) (r := i) (t := j) u.restore (by omega)
    (u.begin_.trans left.symm) (by omega)
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem force_last (left : D (spanLabel e i) = 1) (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e k) (e (k+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (last : D Y = 1) : D (spanLabel e k) = 1 := by
  have one := h.at_one.mp left
  have eq := cp.unique (h.restored i j one (h.at_zero win))
  rw [show s = α by omega] at fo
  obtain ⟨b,_,_,_,_,hit⟩ := h.turn.word 0
  have jy : Y = J := by
    rw [← hit]
    exact h.at_one.mp (by rwa [hit])
  by_contra ne
  have lt : price (spanLabel e k) < price Y := by
    rw [jy,← one]
    by_contra! bad
    have eq := h.rank.separates i k (le_antisymm bad (by rw [one]; exact h.summit.peak _))
    exact ne (by rw [← eq,left])
  have lower := h.key i k (one.trans jy.symm) lt
  have := lower.low
  have := fo.high
  omega
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma before_pair (low : Shadow w A L)
    (one : spanLabel e (i+1) = Q 1) (two : spanLabel e (i+2) = Q 1) :
    spanLabel e i = J := by
  have first := h.winner one
  refine h.lastSelf h.summit ?_ (by omega)
  rcases lt_trichotomy (counts w C e i) 1 with lt|eq|gt
  · omega
  · exfalso
    have start := h.atCount eq (by omega)
    apply h.literal.noCube h.actual h.basic i 1 (by omega)
    intro k le
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact start.trans one.symm
    exact one.trans two.symm
  have := h.afterDouble (i := i) (by omega) (one.trans two.symm)
  have := low (h.late (i+3)) (h.step (i+3)).start
  omega

theorem pair_response (v : Routine w A e price z B (t+3))
    (start : z t = J) (one : z (t+1) = Q 1) (two : z (t+2) = Q 1) :
    z (t+3) = Y := by
  by_contra ne
  have live : Four (spanLabel e) J (Q 1) (Q 1) (z (t+3)) := by
    intro N
    obtain ⟨a,late,cp⟩ := v.live N
    refine ⟨a+t,by omega,(cp t (by omega)).trans start,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (cp _ (by omega)).trans one
    · rw [Nat.add_assoc]
      exact (cp _ (by omega)).trans two
    rw [Nat.add_assoc]
    exact cp _ (by omega)
  have seen : Present (spanLabel e) Y := by
    intro N
    obtain ⟨a,late,_,_,_,eq⟩ := h.turn.word N
    exact ⟨a+3,by omega,eq⟩
  obtain ⟨a,i,l,p,s,f,r,hit,b⟩ := h.bidAt v seen (h.turn.least _ live) ne
  have head := (b.agree t (by omega)).trans start
  have win := (b.agree (t+2) (by omega)).trans two
  have zero : r = 0 := by
    by_contra! bad
    have := b.tag
    have : r = 1 := by omega
    subst r
    have first := h.winner ((b.agree (t+1) (by omega)).trans one)
    have sec := h.winner win
    rw [← Nat.add_assoc] at sec
    have u := b.win
    rw [show a+(t+3) = a+(t+1)+2 by omega] at u
    have less := h.partial_one (i := a+(t+1)) u (by
      rw [show a+(t+1)+1 = a+t+2 by omega]; omega)
    rw [show a+(t+1)+1 = a+t+2 by omega,first,sec] at less
    omega
  have cp := b.sourceC h.actual h.basic zero (by omega)
  have fo := b.win.fork
  rw [show a+(t+3)-1 = a+(t+2) by omega] at cp fo
  rw [show t+3-3*1 = t by omega] at cp
  have lag := cp.unique (h.restored _ _ head win)
  have self := (h.grade i).self.mpr (by rw [hit]; exact h.digit)
  have lower := h.key i (a+(t+2)) hit (by
    rw [← hit]
    exact h.prefers _ _ (by rw [h.winner win]; omega) self)
  have := forkUnique fo (forkChain b.initial lower)
  have := b.win.pay.shift
  have high := lower.high
  rw [show α = l by omega,b.initial.low] at high
  omega
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem not_middle (left : D (spanLabel e i) = 3) (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e k) (e (k+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (middle : D Y = 2) : D (spanLabel e k) ≠ 2 := by
  intro target
  have self := (h.grade i).self.mpr (by omega)
  have next := h.down (i := i) (by omega) (by omega)
  have up := ((h.grade i).chain self).inc 0 (by omega)
  obtain ⟨a,_,_,_,_,hit⟩ := h.turn.word 0
  have chosen : spanLabel e (i+1) = Y := by
    rw [← hit]
    apply h.same_digit <;> rw [hit] <;> omega
  have picked : spanLabel e k = Y :=
    (h.same_digit (j := i+1) (by omega) (by omega)).trans chosen
  have first := h.key (i+1) i chosen (by rw [← chosen]; exact up)
  have early := (h.rank.lower j k).mpr ⟨s,fo⟩
  have second := h.key k j picked (by rwa [← picked])
  have same := forkUnique fo second
  have pos := (h.grade j).small.mp win
  have recpt := h.selfReceipt h.summit self
    (fun eq => by have := h.at_one.mpr eq; omega) first (j := j) (by omega)
  have len := recpt.unique cp
  obtain ⟨_,_,_,limit⟩ := h.exactBoundary (i := i) (j := j) (by omega)
  have := (limit _ recpt.copy).1
  have front := h.relocate second (picked.trans chosen.symm) rfl
  exact half_impossible h.best.left (h.step i) (h.step j) (by omega)
    (by omega) (first.common.flip.trans front.common) recpt.copy
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma before_middle (left : D (spanLabel e i) = 3) (mid : D (spanLabel e j) = 2)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (step : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) δ) : s ≤ δ := by
  have up := (h.rank.lower i b).mpr ⟨s,fo⟩
  have more := h.rises ((h.grade i).self.mpr (by omega)) up
  have le := h.earlier (i := j) (j := b)
    ((h.grade j).self.mpr (by omega)) ((h.grade b).self.mpr (by omega)) (by omega)
  rcases le.eq_or_lt with eq|lt
  · exact (forkUnique fo (h.relocate step (h.rank.separates _ _ eq) rfl)).le
  obtain ⟨l,p⟩ := (h.rank.lower _ _).mp lt
  exact (forkUnique fo (forkChain p step)).le.trans (min_le_right _ _)
lemma larger_remainder (left : D (spanLabel e i) = 3)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (last : ForkAt w A (e (i+2)) (e (i+3)) (e (i+1)) (e (i+2)) δ) :
    e (i+2)-e (i+1)-δ < e (i+1)-e i-s := by
  obtain ⟨m,off⟩ := h.available
  obtain ⟨n,room⟩ := h.toTrace.beyond A.len
  obtain ⟨j,late,eq⟩ := h.present i (max m n)
  have head : D (spanLabel e j) = 3 := by rwa [eq]
  have self := (h.grade j).self.mpr (by omega)
  have mid : D (spanLabel e (j+1)) = 2 := by
    rw [h.down (i := j) (by omega) (by omega),head]
  have next := h.down (i := i) (by omega) (by omega)
  have next' := h.down (i := i+1) (by omega) (by omega)
  have mid' := h.down (i := j+1) (by omega) (by omega)
  have eq₁ := h.same_digit (i := i+1) (j := j+1) (by omega) (by omega)
  rw [show i+1+1 = i+2 by omega] at next'
  rw [show j+1+1 = j+2 by omega] at mid'
  have eq₂ := h.same_digit (i := i+2) (j := j+2) (by omega) (by omega)
  have first := ((h.grade j).chain self).inc 0 (by omega)
  obtain ⟨k,step⟩ := (h.rank.lower j (j+1)).mp first
  have early := h.before_middle head mid (h.relocate fo rfl eq.symm) step
  have v := h.slope h.summit off (by omega) self step (h.relocate last eq₂ eq₁)
  have good := h.basic.trans (h.strict.monotone (Nat.zero_le j))
  have short := v.shorter h.actual h.best.left good
  have small := v.tail_short h.actual h.best.left good
    (room.trans (h.strict.monotone (by omega))) (sub_pos.mpr short)
    (by omega)
  have := ((h.literal.code _ _).mp eq).1
  have := ((h.literal.code _ _).mp eq₁).1
  have := step.bound
  have ei : e (i+1+1) = e (i+2) := rfl
  have ej : e (j+1+1) = e (j+2) := rfl
  omega
lemma no_clipped_s (left : D (spanLabel e i) = 3)
    (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (cp : Restored w (e (j+1)) (e (i+2)) (e (i+2)-(e i+s))) : False := by
  have self := (h.grade i).self.mpr (by omega)
  have mid := h.down (i := i) (by omega) (by omega)
  have chain := (h.grade i).chain self
  obtain ⟨δ,k⟩ := (h.rank.lower (i+1) (i+2)).mp (chain.inc 1 (by omega))
  have diff := h.larger_remainder left fo k
  have one := (h.grade j).small.mp win
  have recpt := h.selfReceipt h.summit (chain.self 1 (by omega))
    (fun eq => by have := h.at_one.mpr eq; omega) k (j := j) (by omega)
  have := recpt.unique cp.swapEnds
  have ei : e (i+1+1) = e (i+2) := rfl
  omega
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem trial (u : Bid w A e (spanLabel e) z a t i l p s f B q r)
    (big : 2 ≤ q) : F1.LowWalk.Trial (D ∘ z) (D Y) t q r := by
  have := u.le
  have cmp : spanLabel e (a+t-q) = z (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,u.agree _ (by omega)]
  have nxt : spanLabel e (a+t-q+1) = z (t-q+1) := by
    rw [show a+t-q+1 = a+(t-q+1) by omega,u.agree _ (by omega)]
  have out := u.agree t le_rfl
  have lt := (h.rank.lower _ _).mpr ⟨s,u.win.fork⟩
  have back (le : 3*q ≤ t+1) : spanLabel e (a+t+1-3*q) = z (t+1-3*q) := by
    rw [show a+t+1-3*q = a+(t+1-3*q) by omega,u.agree _ (by omega)]
  refine ⟨big,u.tag,u.width,fun _ lo hi => congrArg D (u.copies h.literal lo hi),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro same
    have one := h.at_one (i := a+t-q) |>.mp (by rwa [cmp])
    rw [one] at lt
    exact lt.not_ge (h.summit.peak _)
  · intro _ left
    have two : D (spanLabel e (a+t-q)) = 2 := by rw [cmp]; exact left
    have up := h.rises ((h.grade (a+t-q)).self.mpr (by omega)) lt
    change D (z t) = 1
    rw [← out]
    omega
  · intro one left
    subst r
    have cnt := (h.grade (a+t-q)).small.mp (by rw [cmp]; exact left)
    have gt := h.partial_target u.win (by omega)
    change D (z t) = 4
    rw [← out]
    exact (h.grade _).high.mpr (by omega)
  · intro one fit left
    subst r
    have cnt := (h.grade (a+t-q+1)).small.mp (by rw [nxt]; exact left)
    have gt := h.partial_many u.win big (by omega)
    change D (z (t+1-3*q)) = 4
    rw [← back fit]
    exact (h.grade _).high.mpr (by omega)
  · intro one fit left _ src
    subst r
    have cp := u.win.restoreP h.actual h.basic rfl big
    rw [← u.win.back,show a+t+2-3*q = a+t+1-3*q+1 by omega] at cp
    exact h.no_clipped_s (i := a+t-q) (j := a+t+1-3*q)
      (by rw [cmp]; exact left) (by rw [back fit]; exact src) u.win.fork cp
  · intro zero fit win src last
    subst r
    have cp := u.sourceC h.actual h.basic rfl fit
    change D (z t) = 1
    rw [← out]
    exact h.force_last (i := a+(t-3*q)) (j := a+t-q)
      (by rw [u.agree _ (by omega)]; exact src) (by rw [cmp]; exact win) u.win.fork cp last
  intro zero fit win src mid
  subst r
  have cp := u.sourceC h.actual h.basic rfl fit
  change D (z t) ≠ 2
  rw [← out]
  exact h.not_middle (i := a+(t-3*q)) (j := a+t-q)
    (by rw [u.agree _ (by omega)]; exact src) (by rw [cmp]; exact win) u.win.fork cp mid
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma must_finish (live : Often (spanLabel e) z (t+1)) (hi : 3 ≤ t)
    (small : Small (D ∘ z) t) (next : D (z t) ≠ ordinary (D ∘ z) (D Y) t) :
    D (z (t-1)) ≤ 1 := by
  by_contra! gt
  apply next
  obtain ⟨a,_,cp⟩ := live 0
  have code : D (z (t-1)) < 4 := small _ (by omega) (by omega)
  have at_ := cp (t-1) (by omega)
  have down := h.down (i := a+(t-1)) (by rw [at_]; omega) (by rw [at_]; omega)
  rw [at_,show a+(t-1)+1 = a+t by omega,cp t (by omega)] at down
  simp only [ordinary,Function.comp_apply,ite_eq_left (show 2 ≤ D (z (t-1)) by omega)]
  exact down
lemma per_step (low : Shadow w A L) (v : Routine w A e price z B (t+3))
    (small : Small (D ∘ z) (t+3)) :
    D (z (t+3)) = ordinary (D ∘ z) (D Y) (t+3) := by
  by_contra ne
  have le := h.must_finish v.live (by omega) small ne
  rw [show t+3-1 = t+2 by omega] at le
  apply ne
  simp only [ordinary,Function.comp_apply,show t+3-1 = t+2 by omega,
    show t+3-2 = t+1 by omega,ite_eq_right (by omega : ¬ 2 ≤ D (z (t+2)))]
  obtain ⟨a,_,cp⟩ := v.live 0
  have last := cp (t+2) (by omega)
  have prev := cp (t+1) (by omega)
  by_cases one : D (z (t+2)) = 1
  · have end_ := h.at_one (i := a+(t+2)) |>.mp (by rw [last,one])
    have eq : z (t+2) = J := last.symm.trans end_
    have eqw : z (t+3) = Q 1 := h.nextGreatest h.summit (t := t+2) v eq
    rw [ite_eq_right (by omega),eqw,h.winner_digit]
  have two : D (z (t+2)) = 0 := by omega
  have win := h.at_zero (i := a+(t+2)) (by rw [last,two])
  by_cases zero : D (z (t+1)) = 0
  · have before := h.at_zero (i := a+(t+1)) (by rw [prev,zero])
    have start : z t = J := by
      rw [← cp t (by omega)]
      apply h.before_pair low
      · rwa [Nat.add_assoc]
      rwa [Nat.add_assoc]
    rw [ite_eq_left ⟨two,zero⟩,h.pair_response v start (prev.symm.trans before) (last.symm.trans win)]
  have bound : D (z (t+1)) < 4 := small _ (by omega) (by omega)
  have self := (h.grade (a+(t+1))).self.mpr (by rw [prev]; omega)
  have short := h.self_short self (j := a+(t+2)) (by rw [h.winner win]; omega)
  rw [prev,win] at short
  have eqw : z (t+3) = Q 1 := h.nextShort (t := t+1) v short (last.symm.trans win)
  rw [ite_eq_right (by omega),eqw,h.winner_digit]

theorem check_rule (low : Shadow w A L) (hi : 3 ≤ t)
    (live : Often (spanLabel e) z (t+1)) (least : Cheapest (spanLabel e) price z t)
    (small : Small (D ∘ z) t) (ne : D (z t) ≠ ordinary (D ∘ z) (D Y) t) :
    D (z (t-1)) ≤ 1 ∧ ∃ q r, F1.LowWalk.Trial (D ∘ z) (D Y) t q r := by
  refine ⟨h.must_finish live hi small ne,?_⟩
  by_contra bad
  have v : Routine w A e price z B t := by
    refine ⟨live,least,?_⟩
    intro a i l p s f q r b
    have := b.positive
    by_contra! gt
    exact bad ⟨q,r,h.trial b (by omega)⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = u+3 := ⟨t-3,by omega⟩
  exact ne (h.per_step low v small)
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h

theorem protected_path (low : Shadow w A L)
    (live : Often (spanLabel e) z n) (pos : 0 < q) (le : a+3*q ≤ n)
    (small : Small (D ∘ z) (a+3*q))
    (heavy : D (z a) = D (z (a+q)) ∨
      D (z a) = 0 ∧ 1 ≤ D (z (a+q)) ∧ D (z (a+q)) ≤ 3 ∨
      D (z a) = 4 ∧ D (z (a+q)) = 0)
    (match_ : ∀ i, 0 < i → i < 2*q → D (z (a+i)) = D (z (a+i+q))) : False := by
  obtain ⟨b,_,cp⟩ := live 0
  have walk (i : ℕ) (lo : 0 < i) (hi : i < 2*q) :
      spanLabel e (b+a+i) = spanLabel e (b+a+i+q) := by
    apply h.same_digit
    · rw [show b+a+i+q = b+(a+i+q) by omega,show b+a+i = b+(a+i) by omega,
        cp _ (by omega),cp _ (by omega)]
      exact match_ i lo hi
    rw [show b+a+i+q = b+(a+i+q) by omega,cp _ (by omega)]
    exact small _ (by omega) (by omega)
  have middle : spanLabel e (b+a+q) = z (a+q) := by
    rw [Nat.add_assoc]
    exact cp _ (by omega)
  rw [← cp a (by omega),← middle] at heavy
  rcases heavy with same|more
  · apply h.literal.noCube h.actual h.basic (b+a) q pos
    intro i hi
    rcases Nat.eq_zero_or_pos i with zero|gt
    · subst i
      rw [Nat.add_zero]
      apply h.same_digit same
      rw [middle]
      exact small _ (by omega) (by omega)
    exact walk i gt hi
  apply h.orderBan (a := b+a) (fun i => low (h.late i) (h.step i).start) pos
  · rcases more with ⟨one,z⟩|⟨gt,one⟩
    · rw [(h.grade _).small.mp one,(h.grade _).self.mpr z]
      omega
    rw [(h.grade _).small.mp one]
    exact (h.grade _).high.mp gt
  intro i lo hi
  have same := walk (i-(b+a)) (by omega) (by omega)
  rwa [show b+a+(i-(b+a)) = i by omega] at same
end Scale
end Alternating

namespace F1.LowWalk

/- Finite certificates for a longer run -/

theorem short_path {y : ℕ} (pos : 1 ≤ y) (le : y ≤ 3) :
    closes y 12 1010 4 = true := by
  rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl|rfl|rfl <;> decide +kernel
theorem path₁ : closes 1 43 401 3 = true := by decide +kernel
theorem path₂ : closes 2 43 401 3 = true := by decide +kernel
theorem path₃ : closes 3 43 401 3 = true := by decide +kernel
theorem path₄ : closes 2 43 402 3 = true := by decide +kernel
theorem path₅ : closes 3 43 402 3 = true := by decide +kernel
theorem path₆ : closes 2 43 403 3 = true := by decide +kernel
theorem path₇ : closes 3 43 403 3 = true := by decide +kernel

theorem long_path {x y : ℕ} (xp : 1 ≤ x) (xl : x ≤ 3)
    (yp : 1 ≤ y) (yl : y ≤ 3) (one : y = 1 → x = 1) :
    closes y 43 (400+x) 3 = true := by
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl|rfl|rfl
  · rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl|rfl|rfl
    · exact path₁
    · exact path₂
    exact path₃
  · rcases (show y = 2 ∨ y = 3 by omega) with rfl|rfl
    · exact path₄
    exact path₅
  rcases (show y = 2 ∨ y = 3 by omega) with rfl|rfl
  · exact path₆
  exact path₇
end F1.LowWalk

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

structure Rail (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) (Y : ℕ) (α : ℤ) : Prop
    extends Response w A C R S B M L e price Q J D Y α where
  dim : Shadow w A L
  adj : Three w C A (cap w C S) (cap w A R) 1
  banked : ∃ y, Bank w A C R S B M L e price Q y
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma guard (live : Often (spanLabel e) z n)
    (head : cap w C S = 2 ∨ z 0 = Q (cap w C S) ∧ z 1 = Q 1)
    (lo : 3 ≤ t) (fit : t < n) (small : Small (D ∘ z) t)
    (win : D (z (t-1)) = 0) (self : D (z (t-2)) = 1) :
    D (z t) ≠ 4 := by
  intro high
  obtain ⟨a,_,cp⟩ := live 0
  have prev := cp (t-2) (by omega)
  have end_ := cp t fit
  have gt := (h.grade (a+t)).high.mp (by rw [end_,high])
  have top : counts w C e (a+t) = cap w C S := by
    rcases head with two|⟨maxi,one⟩
    · have := h.count_bound (a+t)
      omega
    apply h.extended (d := t) h.adj (by omega) gt (by omega)
    intro N
    obtain ⟨b,late,u⟩ := live N
    refine ⟨b,late,h.peak_count ((u 0 (by omega)).trans maxi),
      by rw [h.winner ((u 1 (by omega)).trans one)]; omega,
      h.count_unique ((u t fit).trans end_.symm),?_⟩
    intro j pos hi
    have sm : D (z j) < 4 := small j pos hi
    by_contra! bad
    have eq := (h.grade _).high.mpr bad
    rw [u j (by omega)] at eq
    omega
  obtain ⟨_,bank⟩ := h.banked
  have empty := (h.grade (a+(t-2))).self.mpr (by rw [prev]; omega)
  have one := h.at_zero (i := a+(t-1)) (by rw [cp _ (by omega),win])
  exact bank.no_gate h.adj h.toBoth.flip.cap_two live (t := t-2) (by omega)
    prev.symm empty (by rw [show t-2+1 = t-1 by omega,← cp (t-1) (by omega)]; exact one)
    (by rw [show t-2+2 = t by omega,← end_]; exact h.atCount top (by omega))

theorem legal (live : Often (spanLabel e) z n) (bound : 3 ≤ k)
    (head : 2 ≤ D Y → cap w C S = 2 ∨ z 0 = Q (cap w C S) ∧ z 1 = Q 1)
    (least : ∀ t, k ≤ t → t < n → Cheapest (spanLabel e) price z t) :
    Legal (D ∘ z) (D Y) k n := by
  refine ⟨bound,?_,?_,?_,?_⟩
  · intro i lt
    obtain ⟨j,_,eq⟩ := live.present lt 0
    change D (z i) ≤ 4
    rw [← eq]
    exact (h.grade j).bound
  · intro a q pos le small heavy cp
    exact h.protected_path h.dim live pos le small heavy cp
  · intro t lo hi small large win last
    exact h.guard live (head large) (by omega) hi small win last
  intro t lo hi small ne
  exact h.check_rule h.dim (by omega) (live.shortenWord (by omega)) (least t lo hi) small ne
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
open F1.WindowDigits
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h

theorem no_short (large : 2 ≤ D Y → cap w C S = 2)
    (hit : Four (spanLabel e) J (Q 1) J (Q 1)) : False := by
  let u : Seq := fun i => if i % 2 = 0 then J else Q 1
  have start : Often (spanLabel e) u 4 := by
    intro N
    obtain ⟨a,late,first,second,third,fourth⟩ := hit N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · exact third
    exact fourth
  obtain ⟨z,live,old,least⟩ := start.walk h.finite price (k := 16) (by omega)
  have legal := h.legal live (by omega : 3 ≤ 4) (fun gt => Or.inl (large gt)) least
  have first : D (z 0) = 1 := (congrArg D (old 0 (by omega))).trans h.last_digit
  have second : D (z 1) = 0 := (congrArg D (old 1 (by omega))).trans h.winner_digit
  have third : D (z 2) = 1 := (congrArg D (old 2 (by omega))).trans h.last_digit
  have fourth : D (z 3) = 0 := (congrArg D (old 3 (by omega))).trans h.winner_digit
  apply legal.play.impossible (t := 4) (fuel := 12) le_rfl le_rfl
  · intro i pos hi
    change D (z i) < 4
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> omega
  have eq : packed (D ∘ z) 4 = 1010 := by
    simp only [packed,Function.comp_apply,first,second,third,fourth]
    rfl
  rw [eq]
  exact short_path h.digit.1 h.digit.2

theorem no_long (hit : Triple (spanLabel e) (Q (cap w C S)) (Q 1) X)
    (self : 1 ≤ D X ∧ D X ≤ 3) (first : D Y = 1 → D X = 1) : False := by
  let u : Seq := fun i => if i = 0 then Q (cap w C S) else if i = 1 then Q 1 else X
  have start : Often (spanLabel e) u 3 := by
    intro N
    obtain ⟨a,late,one,two,three⟩ := hit N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact one
    · exact two
    exact three
  obtain ⟨z,live,old,least⟩ := start.walk h.finite price (k := 46) (by omega)
  have top : z 0 = Q (cap w C S) := old 0 (by omega)
  have one : z 1 = Q 1 := old 1 (by omega)
  have two : z 2 = X := old 2 (by omega)
  have legal := h.legal live le_rfl (fun _ => Or.inr ⟨top,one⟩) least
  apply legal.play.impossible (t := 3) (fuel := 43) le_rfl le_rfl
  · intro i pos hi
    change D (z i) < 4
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · rw [one,h.winner_digit]
      omega
    rw [two]
    omega
  have eq : packed (D ∘ z) 3 = 400+D X := by
    simp only [packed,Function.comp_apply,top,one,two,h.top_digit,h.winner_digit]
    rfl
  rw [eq]
  exact long_path self.1 self.2 h.digit.1 h.digit.2 first
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma high_seed (gt : 2 < cap w C S) :
    ∃ X, Triple (spanLabel e) (Q (cap w C S)) (Q 1) X ∧ 1 ≤ D X ∧ D X ≤ 3 := by
  obtain ⟨_,bank⟩ := h.banked
  obtain ⟨δ,d⟩ := bank.duet
  obtain ⟨x,a,i,l,P,s,f,v,_,_,_,_,_,top,one,u⟩ :=
    d.payTwo (k := 2) (by omega) gt
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have last := bank.escape (t := 4) h.adj h.toBoth.flip.cap_two v top one
    (u.agree 6 le_rfl) up
  have self := (h.grade _).self.mp last
  rw [u.agree 6 le_rfl] at self
  refine ⟨x 6,?_,self⟩
  intro N
  obtain ⟨b,late,cp⟩ := v N
  exact ⟨b+4,by omega,(cp 4 (by omega)).trans top,(cp 5 (by omega)).trans one,
    cp 6 (by omega)⟩

theorem high (gt : 2 < cap w C S) : 2 < cap w A R ∧ D Y = 1 := by
  obtain ⟨X,hit,self⟩ := h.high_seed gt
  have ne : D X ≠ 1 := fun eq => h.no_long hit self (fun _ => eq)
  have one : D Y = 1 := by
    by_contra bad
    exact h.no_long hit self (fun u => (bad u).elim)
  obtain ⟨a,_,_,_,eq⟩ := hit 0
  have empty := (h.grade (a+2)).self.mpr (by rw [eq]; exact self)
  obtain ⟨b,copy⟩ := ((h.grade _).chain empty).suffix
  have bound := h.run_bound copy.run
  rw [eq] at bound
  exact ⟨by omega,one⟩

theorem two_gate (hit : Four (spanLabel e) J (Q 1) J (Q 1)) : False := by
  refine h.no_short ?_ hit
  intro mid
  have := h.cap_two
  by_contra ne
  have := (h.high (by omega)).2
  omega
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma doubled_two (high : 2 < cap w A R) (N : ℕ) (P : ℤ) :
    ∃ i k t, N ≤ i ∧ P ≤ t ∧ spanLabel e i = J ∧ spanLabel e (i+1) = Q 1 ∧
      spanLabel e (i+2) = J ∧ counts w C e (i+3) = k ∧ 0 < k ∧
      Past2 w A C 2 k t := by
  obtain ⟨a,c,_,sl,dep⟩ := proper_depth h.best.toLivePair.flip h.ac.line
    (n := 2) (by omega) high
  obtain ⟨_,_,d⟩ := h.toBoth.flip.direct
  obtain ⟨x,y,late,lt,_,u,v,r,_⟩ := sl.doubled h.best h.actual h.ca h.right d
    (max P (e N+(R.c-c)+1))
  have := u.later
  have := h.late N
  have := r.later
  obtain ⟨i,le,atI⟩ := h.locateA (i := N) u.fromA (by omega)
  have left := h.ready.ac (by omega) u
  have left_dep := ((depth_eq h.best.toBestPair.flip left sl.piece).mpr (by omega)).trans dep
  rw [← atI] at left left_dep
  have first : RunAt w A C e i 1 := ⟨x,left,left_dep⟩
  have turn := h.last_direct left first
  have direct : Direct w C A x (y-(R.c-c)) :=
    ⟨r,(h.ready.ca (by omega) r.toUntilEnd).2⟩
  have head : Head w C A x := ⟨_,u.fromA,u.toNextEnd⟩
  obtain ⟨j,_,eq,p⟩ := h.atHead (N := N) r.toUntilEnd (by omega) head
  have id := h.strict.injective (same_source p.out turn)
  subst j
  have one : counts w C e (i+1) = 1 := by
    unfold counts
    rw [eq,tour_tally p]
    exact depth_one direct h.best.toEndPair
  have tail := h.ready.ac (by omega) v
  have dep' := ((depth_eq h.best.toBestPair.flip tail sl.piece).mpr (by omega)).trans dep
  have pair : Tour w C A x y (y-(R.c-c)) := ⟨direct,tail⟩
  have count : tally w A x y = 2 := (tour_tally pair).trans dep'
  rw [← eq] at tail dep'
  have end_ : RunAt w A C e (i+2) 1 := ⟨y,tail,dep'⟩
  have exit_ : Direct w A C (e (i+3)) y := h.last_direct (i:=i+2) (n:=1) tail end_
  have prev : BlockRun w A C x (e (i+3)) 2 := ⟨_,y,pair,exit_,count⟩
  have large := prev.lt
  obtain ⟨t,k,next⟩ := prev.next h.toBoth (by omega)
  have : P ≤ t := by have := next.lt; omega
  have big := next.pos
  have exact_ := h.run_count next
  refine ⟨i,k,t,le,this,h.lastSelf h.summit (h.run_step.mp first).1 (by omega),
    h.atCount one (by omega),h.lastSelf h.summit (h.run_step.mp end_).1 ?_,
    exact_,big,_,⟨_,trivial,prev⟩,next⟩
  exact h.run_zero.mp (h.run_step.mp end_).2

theorem reverse_neighbor (high : 2 < cap w A R) :
    ∃ k, 2 ≤ k ∧ Twins w A C 2 k := by
  obtain ⟨P,fixed⟩ := stable_choices (fun k => Past2 w A C 2 k) (cap w C S)
  by_contra bad
  apply h.two_gate
  intro N
  obtain ⟨i,k,t,lo,late,x,y,z,eq,pos,both⟩ := h.doubled_two high N P
  have le := h.count_bound (i+3)
  have v := twins_of_freq h.toBoth (fixed k (by omega) t late both)
  have one : k = 1 := by
    by_contra! ne
    exact bad ⟨k,by omega,v⟩
  exact ⟨i,lo,x,y,z,h.atCount (eq.trans one) (by omega)⟩
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
variable {c d u v x : ℤ} {P T : Seq} {g : ℕ → ℤ}
lemma Stream.bridge_tours (h : Stream w A C R S B M L e)
    (p : Tour w C A c d (e i)) (q : Direct w C A d x)
    (size : tally w A c d = k+1) :
    RunAt w A C e i k ∧ counts w C e (i+k) = 1 ∧ e (i+k+1) = x := by
  have run : RunAt w A C e i k := ⟨d,p.back,(tour_tally p).symm.trans size⟩
  have out := h.last_direct p.back run
  have r : Tour w A C (e (i+k)) x d := ⟨out,q.span⟩
  have eq := (h.step (i+k)).toNextEnd.unique (r.step h.best.toEndPair).toNextEnd
  refine ⟨run,?_,eq⟩
  unfold counts
  rw [eq,tour_tally r]
  exact depth_one q h.best.toEndPair
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma all_last (one : D Y = 1) :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = J → spanLabel e (i+1) = Q 1 →
      spanLabel e (i+2) = Q 1 → spanLabel e (i+3) = J := by
  obtain ⟨a,_,_,_,_,yes⟩ := h.turn.word 0
  have last : Y = J := by
    rw [← yes]
    exact h.at_one.mp (by rwa [yes])
  obtain ⟨N,steady⟩ := h.finite.settled 4
  refine ⟨N,?_⟩
  intro i hi head win next
  have hit : Four (spanLabel e) J (Q 1) (Q 1) (spanLabel e (i+3)) := by
    intro m
    obtain ⟨b,late,cp⟩ := steady i hi m
    exact ⟨b,late,(cp 0 (by omega)).trans head,(cp 1 (by omega)).trans win,
      (cp 2 (by omega)).trans next,cp 3 (by omega)⟩
  have least := h.turn.least _ hit
  rw [last] at least
  have tie := le_antisymm (h.summit.peak (i+3)) least
  rw [← head] at tie
  exact (h.rank.separates _ _ tie).trans head

theorem reverse_limit (sw : Switches w A C) (one : D Y = 1)
    (r : Bank w C A S R B M L g P T z) : cap w A R ≤ 2 := by
  by_contra! big
  obtain ⟨t,size⟩ : ∃ t, cap w A R = t+2 := ⟨cap w A R-2,by omega⟩
  obtain ⟨N,all⟩ := h.all_last one
  obtain ⟨b,bound⟩ := r.toTrace.beyond (e N)
  obtain ⟨a,late,cp⟩ := r.text3 b
  have first : counts w A g a = cap w A R := r.peak_count ((cp 0 (by omega)).trans r.top)
  have mid := r.winner ((cp 1 (by omega)).trans r.once)
  have top := (cp 2 (by omega)).trans r.again
  have end_ := r.peak_count top
  obtain ⟨x,u⟩ := r.positive (i := a) (by omega)
  obtain ⟨y,v⟩ := r.positive (i := a+1) (by omega)
  obtain ⟨l,p⟩ := r.positive (i := a+2) (by omega)
  have lo := bound.trans (r.strict.monotone late)
  obtain ⟨i,le,atI⟩ := h.locateA u.out.hit (lo.trans u.out.later.le)
  subst x
  obtain ⟨run,win,atY⟩ := h.bridge_tours u v.out (k := t+1) (first.trans size)
  subst y
  obtain ⟨_,next,atL⟩ := h.bridge_tours v p.out (k := 0) mid
  subst l
  have tail := h.run_tail run (k := t) (by omega)
  rw [show t+1-t = 1 by omega] at tail
  have self := (h.run_step.mp tail).1
  have last := h.lastSelf h.summit self (by
    rw [show i+t+1 = i+(t+1) by omega,win]
    omega)
  have head : spanLabel e (i+t+3) = J := all (i+t) (by omega) last
    (h.atCount (by rwa [show i+t+1 = i+(t+1) by omega]) (by omega))
    (h.atCount (by rwa [show i+t+2 = i+(t+1)+1 by omega]) (by omega))
  have finish : RunAt w A C e (i+t+3) (t+1) :=
    ⟨_,p.back,(tour_tally p).symm.trans (end_.trans size)⟩
  have forced := r.no_cut h.toStream sw top p finish (n := 0) tail (by
    intro k hk
    simp only [show k = 0 by omega,Nat.add_zero]
    exact last.trans head.symm)
  omega
end Response
end Alternating

namespace CurlingSmall
open F1.WindowDigits

/- Finite certificates when both run bounds are two -/

def anyOne (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p (n+1) || anyOne p n
lemma anyOne_iff {p : ℕ → Bool} {n : ℕ} :
    anyOne p n = true ↔ ∃ q, 0 < q ∧ q ≤ n ∧ p q = true := by
  induction n with
  | zero => simp [anyOne]
  | succ n ih =>
    rw [anyOne,Bool.or_eq_true,ih]
    constructor
    · rintro (hit|⟨q,pos,le,hit⟩)
      · exact ⟨_,by omega,le_rfl,hit⟩
      exact ⟨q,pos,by omega,hit⟩
    rintro ⟨q,pos,le,hit⟩
    rcases eq_or_lt_of_le le with rfl|lt
    · exact Or.inl hit
    exact Or.inr ⟨q,pos,by omega,hit⟩
def excess (w q : ℕ) : Bool :=
  echo w q (2*q-1) && decide (read w (2*q) ≤ read w (3*q))
def full (t w q : ℕ) : Bool :=
  echo w q (min t (3*q-1)-q) && decide (0 < read w q) &&
    decide (t < 3*q ∨ read w (3*q) < read w q)
def cut (t w q : ℕ) : Bool :=
  let d := read w (if q = 1 then 1 else q-1)
  echo w q (min t (3*q-2)-q) && decide (read w q = 1) &&
    decide (d < 2) && decide (d = 0 ∨ t+1 < 3*q ∨ d < read w (3*q-1))
def legal (t w x : ℕ) : Bool :=
  (if x = 0 then decide (0 < read w 1) && anyOne (full t w) (t/2)
   else if x = 1 then true else anyOne (cut t w) ((t+1)/2)) &&
    !(anyOne (excess (append w x)) ((t+1)/3))
def tree (goal : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, w => goal.contains w
  | k+1, t, w =>
    (!legal t w 0 || tree goal k (t+1) (append w 0)) &&
    (!legal t w 1 || tree goal k (t+1) (append w 1)) &&
    (!legal t w 2 || tree goal k (t+1) (append w 2))
def batch (t k : ℕ) (s g : List ℕ) : Bool := s.all (tree g k t)

structure Passes (y : ℕ → ℕ) : Prop where
  first : y 0 = 2
  small : ∀ i, i < 65 → y i ≤ 2
  step : ∀ i, 0 < i → i < 65 → legal i (packed y i) (y i) = true
variable {s g : List ℕ} {t k : ℕ} {y : ℕ → ℕ}
lemma advance (p : Passes y) (lo : 0 < t) (hi : t+k ≤ 65)
    (v : tree g k t (packed y t) = true) : packed y (t+k) ∈ g := by
  induction k generalizing t with
  | zero => simpa [tree] using v
  | succ k ih =>
    rw [tree,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [show t+k.succ = t+1+k by omega]
    apply ih (by omega) (by omega)
    have e := p.step t lo (by omega)
    have := p.small t (by omega)
    have eq : packed y (t+1) = append (packed y t) (y t) := by rfl
    rw [eq]
    rcases (show y t = 0 ∨ y t = 1 ∨ y t = 2 by omega) with h|h|h
    · rw [h] at e ⊢
      simpa only [e,Bool.not_true,Bool.false_or] using v.1.1
    · rw [h] at e ⊢
      simpa only [e,Bool.not_true,Bool.false_or] using v.1.2
    rw [h] at e ⊢
    simpa only [e,Bool.not_true,Bool.false_or] using v.2
lemma advanceAll (p : Passes y) (lo : 0 < t) (hi : t+k ≤ 65)
    (v : batch t k s g = true) (prior : packed y t ∈ s) : packed y (t+k) ∈ g :=
  advance p lo hi ((List.all_eq_true.mp v) _ prior)
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
def front63 : List ℕ :=
  [212120110110212120110110201101102121201101102121201101102120110,
   212120110110212120110110212011011021212011011021212011011020110,
   212120110110212120110110212120110102121201101102121201101102121,
   212120110110212120110110212120110212120110110212120110110212120,
   212120110110212120110110212120212120110110212120110110212120110]
def front65 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212011011,
   21212011011021212011011021201101102121201101102121201101102011011,
   21212011011021212011011021212011010212120110110212120110110212120,
   21212011011021212011011021212011021212011011021212011011021212021,
   21212011011021212011011021212021212011011021212011011021212011021]
lemma sweep63 : batch 63 2 front63 front65 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
def front1 : List ℕ :=
  [2]
def front16 : List ℕ :=
  [2121201101102121]
def front29 : List ℕ :=
  [21212011011021212011011020110,
   21212011011021212011011021011,
   21212011011021212011011021201,
   21212011011021212011011021210,
   21212011011021212011011021212]
def front32 : List ℕ :=
  [21212011011021212011011020110110,
   21212011011021212011011021011011,
   21212011011021212011011021201101,
   21212011011021212011011021210110,
   21212011011021212011011021212010,
   21212011011021212011011021212011,
   21212011011021212011011021212012,
   21212011011021212011011021212021]
def front34 : List ℕ :=
  [2121201101102121201101102011011021,
   2121201101102121201101102120110110,
   2121201101102121201101102121011011,
   2121201101102121201101102121201011,
   2121201101102121201101102121201101,
   2121201101102121201101102121201102,
   2121201101102121201101102121201212,
   2121201101102121201101102121202121]
def front36 : List ℕ :=
  [212120110110212120110110201101102121,
   212120110110212120110110212011011021,
   212120110110212120110110212120101101,
   212120110110212120110110212120110102,
   212120110110212120110110212120110121,
   212120110110212120110110212120110212,
   212120110110212120110110212120121210,
   212120110110212120110110212120212120]
def front38 : List ℕ :=
  [21212011011021212011011020110110212120,
   21212011011021212011011021201101102121,
   21212011011021212011011021212010110110,
   21212011011021212011011021212011010212,
   21212011011021212011011021212011012121,
   21212011011021212011011021212011021212,
   21212011011021212011011021212012121011,
   21212011011021212011011021212021212011]
lemma sweep1 : batch 1 15 front1 front16 = true := by decide +kernel
lemma sweep16 : batch 16 13 front16 front29 = true := by decide +kernel
lemma sweep29 : batch 29 3 front29 front32 = true := by decide +kernel
lemma sweep32 : batch 32 2 front32 front34 = true := by decide +kernel
lemma sweep34 : batch 34 2 front34 front36 = true := by decide +kernel
lemma sweep36 : batch 36 2 front36 front38 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
def front40 : List ℕ :=
  [2121201101102121201101102011011021212011,
   2121201101102121201101102120110110212120,
   2121201101102121201101102121201101021212,
   2121201101102121201101102121201101212101,
   2121201101102121201101102121201102121201,
   2121201101102121201101102121201212101101,
   2121201101102121201101102121202121201101]
def front42 : List ℕ :=
  [212120110110212120110110201101102121201101,
   212120110110212120110110212011011021212011,
   212120110110212120110110212120110102121201,
   212120110110212120110110212120110121210110,
   212120110110212120110110212120110212120110,
   212120110110212120110110212120212120110110]
def front44 : List ℕ :=
  [21212011011021212011011020110110212120110110,
   21212011011021212011011021201101102121201101,
   21212011011021212011011021212011010212120110,
   21212011011021212011011021212011012121011011,
   21212011011021212011011021212011021212011011,
   21212011011021212011011021212021212011011021]
def front47 : List ℕ :=
  [21212011011021212011011020110110212120110110212,
   21212011011021212011011021201101102121201101102,
   21212011011021212011011021212011010212120110110,
   21212011011021212011011021212011021212011011021,
   21212011011021212011011021212021212011011021212]
def front50 : List ℕ :=
  [21212011011021212011011020110110212120110110212120,
   21212011011021212011011021201101102121201101102121,
   21212011011021212011011021212011010212120110110212,
   21212011011021212011011021212011021212011011021212,
   21212011011021212011011021212021212011011021212011]
lemma sweep38 : batch 38 2 front38 front40 = true := by decide +kernel
lemma sweep40 : batch 40 2 front40 front42 = true := by decide +kernel
lemma sweep42 : batch 42 2 front42 front44 = true := by decide +kernel
lemma sweep44 : batch 44 3 front44 front47 = true := by decide +kernel
lemma sweep47 : batch 47 3 front47 front50 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
def front53 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110,
   21212011011021212011011021201101102121201101102121201,
   21212011011021212011011021212011010212120110110212120,
   21212011011021212011011021212011021212011011021212011,
   21212011011021212011011021212021212011011021212011011]
def front56 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110,
   21212011011021212011011021201101102121201101102121201101,
   21212011011021212011011021212011010212120110110212120110,
   21212011011021212011011021212011021212011011021212011011,
   21212011011021212011011021212021212011011021212011011021]
def front59 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212,
   21212011011021212011011021201101102121201101102121201101102,
   21212011011021212011011021212011010212120110110212120110110,
   21212011011021212011011021212011021212011011021212011011021,
   21212011011021212011011021212021212011011021212011011021212]
def front62 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212011,
   21212011011021212011011021201101102121201101102121201101102011,
   21212011011021212011011021212011010212120110110212120110110212,
   21212011011021212011011021212011021212011011021212011011021212,
   21212011011021212011011021212021212011011021212011011021212011]
lemma sweep50 : batch 50 3 front50 front53 = true := by decide +kernel
lemma sweep53 : batch 53 3 front53 front56 = true := by decide +kernel
lemma sweep56 : batch 56 3 front56 front59 = true := by decide +kernel
lemma sweep59 : batch 59 3 front59 front62 = true := by decide +kernel
lemma sweep62 : batch 62 1 front62 front63 = true := by decide +kernel

theorem Passes.five {y : ℕ → ℕ} (p : Passes y) : packed y 65 ∈ front65 := by
  have h1 : packed y 1 ∈ front1 := by
    have eq : packed y 1 = y 0 := by simp [packed,append]
    rw [eq,p.first]
    decide
  have h16 : packed y 16 ∈ front16 :=
    advanceAll p (by decide) (by decide) sweep1 h1
  have h29 : packed y 29 ∈ front29 :=
    advanceAll p (by decide) (by decide) sweep16 h16
  have h32 : packed y 32 ∈ front32 :=
    advanceAll p (by decide) (by decide) sweep29 h29
  have h34 : packed y 34 ∈ front34 :=
    advanceAll p (by decide) (by decide) sweep32 h32
  have h36 : packed y 36 ∈ front36 :=
    advanceAll p (by decide) (by decide) sweep34 h34
  have h38 : packed y 38 ∈ front38 :=
    advanceAll p (by decide) (by decide) sweep36 h36
  have h40 : packed y 40 ∈ front40 :=
    advanceAll p (by decide) (by decide) sweep38 h38
  have h42 : packed y 42 ∈ front42 :=
    advanceAll p (by decide) (by decide) sweep40 h40
  have h44 : packed y 44 ∈ front44 :=
    advanceAll p (by decide) (by decide) sweep42 h42
  have h47 : packed y 47 ∈ front47 :=
    advanceAll p (by decide) (by decide) sweep44 h44
  have h50 : packed y 50 ∈ front50 :=
    advanceAll p (by decide) (by decide) sweep47 h47
  have h53 : packed y 53 ∈ front53 :=
    advanceAll p (by decide) (by decide) sweep50 h50
  have h56 : packed y 56 ∈ front56 :=
    advanceAll p (by decide) (by decide) sweep53 h53
  have h59 : packed y 59 ∈ front59 :=
    advanceAll p (by decide) (by decide) sweep56 h56
  have h62 : packed y 62 ∈ front62 :=
    advanceAll p (by decide) (by decide) sweep59 h59
  have h63 : packed y 63 ∈ front63 :=
    advanceAll p (by decide) (by decide) sweep62 h62
  have h65 : packed y 65 ∈ front65 :=
    advanceAll p (by decide) (by decide) sweep63 h63
  exact h65
end CurlingSmall

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {x z : ℕ → Bool} {b : ℕ → ℤ} {n d : ℕ}
lemma bitsAt (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (cnt : counts w C e i = n) :
    x a = false ∧ (∀ j, 0 < j → j ≤ n → x (a+j) = true) ∧
      b (a+n+1) = e (i+1) := by
  have head := same h.best.toEndPair (v.hit a) (b' := false)
    (by rw [atA]; exact (h.step i).start)
  refine ⟨head,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · obtain ⟨c,t⟩ := h.zero cnt
    have edge := v.edge a
    rw [atA,head] at edge
    exact ⟨by intros; omega,(edge.unique (step_of_slice t) h.best.toEndPair).1⟩
  obtain ⟨c,t⟩ := h.positive (i := i) (by omega)
  obtain ⟨u,_,last⟩ := t.endLeg h.ready (h.late _)
  have run : BlockRun w C A (b a) u n := by
    rw [atA]
    exact ⟨c,e (i+1),t,last,cnt⟩
  obtain ⟨ch,fin⟩ := v.reverse.show_bits run
  have mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true :=
    fun j lo hi => inv_false.mp (ch.middle _ (by omega) (by omega))
  have edge := v.reverse.edge (a+n)
  rw [fin,ch.middle _ (by omega) le_rfl] at edge
  exact ⟨mid,(edge.unique (Edge.of_change last.toChange) h.best.toEndPair.flip).1⟩
def spelling : ℕ → Seq → List Bool
  | 0, _ => [false]
  | n+1, y => false :: (List.replicate (y 0) true ++ spelling n (fun i => y (i+1)))
def reads (x : ℕ → Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | a, b::s => x a = b ∧ reads x (a+1) s
lemma readsNext {s : List Bool} (mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true)
    (tail : reads x (a+n+1) s) : reads x (a+1) (List.replicate n true ++ s) := by
  induction n generalizing a with
  | zero => simpa using tail
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,reads]
    refine ⟨mid 1 (by omega) (by omega),ih (a := a+1) ?_ ?_⟩
    · intro j lo hi
      rw [show a+1+j = a+(j+1) by omega]
      exact mid _ (by omega) (by omega)
    rwa [show a+1+n+1 = a+(n+1)+1 by omega]
lemma spellAt (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (tie : ∀ j, j < n → counts w C e (i+j) = y j) :
    reads x a (spelling n y) := by
  induction n generalizing a i y with
  | zero =>
    exact ⟨(bitsAt h v atA rfl).1, trivial⟩
  | succ n ih =>
    obtain ⟨head,mid,fin⟩ := bitsAt h v atA (tie 0 (by omega))
    rw [spelling,reads]
    refine ⟨head,readsNext mid (ih (y := fun j => y (j+1)) fin ?_)⟩
    intro j le
    rw [show i+1+j = i+(j+1) by omega]
    exact tie _ (by omega)
def bitAt : List Bool → ℕ → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::s, k+1 => bitAt s k
lemma readAt {s : List Bool} (p : reads x a s) (lt : k < s.length) :
    x (a+k) = bitAt s k := by
  induction s generalizing a k with
  | nil => simp at lt
  | cons b s ih =>
    rw [reads] at p
    cases k with
    | zero => exact p.1
    | succ k =>
      rw [show a+k.succ = a+1+k by omega]
      exact ih p.2 (by simpa using lt)
lemma spelling_present (h : Stream w A C R S B M L e)
    (live : Often (counts w C e) y n)
    (fit : d+k < (spelling n y).length)
    (cp : ∀ j : Fin (k+1), bitAt (spelling n y) (d+j.val) = z j.val) :
    F1Rows.Projection.Present w A C z k := by
  intro N
  obtain ⟨u,lo⟩ := h.toTrace.beyond N
  obtain ⟨i,hi,tie⟩ := live u
  have late : N ≤ e i := lo.trans (h.strict.monotone hi)
  obtain ⟨b,x,eq,_,tap⟩ := build h.best.toLivePair (b := false) (h.step i).start
  have v : Layout w A C R S B M L b x := ⟨h.toBoth,tap,eq.symm ▸ h.late i⟩
  have t := spellAt h v eq tie
  refine ⟨fromIndex b d,?_,tap.cut z ?_⟩
  · unfold fromIndex
    rw [Nat.add_zero]
    exact (late.trans eq.ge).trans (tap.strict.monotone (Nat.zero_le d))
  intro j le
  have b0 := readAt (k := d+j) t (by omega)
  rw [Nat.zero_add] at b0
  exact b0.trans (cp ⟨j,by omega⟩)
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {u v m n : ℕ}
def mask (u n i : ℕ) : Bool := read u (n+1-i) == 1
def sharp (u n : ℕ) : Prop :=
  mask u n 0 ≠ mask u n n ∧ ∀ j : Fin n,
    ∃ k : Fin (min (j.val+1) (n-j.val)),
      mask u n (j.val-k.val) ≠ mask u n (n-k.val)
def failCross (u n v m : ℕ) : Prop :=
  ∀ j : Fin (m+1), ∃ k : Fin (min n j.val + 1),
    mask u n (n-k.val) ≠ mask v m (j.val-k.val)
def blockPair (u n v m : ℕ) : Prop :=
  sharp u n ∧ sharp v m ∧ failCross u n v m ∧ failCross v m u n
instance (u n v m : ℕ) : Decidable (blockPair u n v m) := by
  unfold blockPair sharp failCross
  infer_instance
lemma sharp.rigid (p : sharp u n) : Rigid (mask u n) n := by
  refine ⟨p.1,?_,?_⟩
  · intro j lt tie
    obtain ⟨k,ne⟩ := p.2 ⟨j,lt⟩
    have := k.isLt
    change k.val < min (j+1) (n-j) at this
    exact ne (tie k.val (by omega))
  intro j lt _ tie
  obtain ⟨k,ne⟩ := p.2 ⟨j,lt⟩
  have := k.isLt
  change k.val < min (j+1) (n-j) at this
  exact ne (tie k.val (by omega)).symm
lemma failCross.ban (p : failCross u n v m) :
    ¬ Cross (mask u n) n (mask v m) m := by
  rintro ⟨j,le,tie⟩
  obtain ⟨k,ne⟩ := p ⟨j,by omega⟩
  have := k.isLt
  change k.val < min n j+1 at this
  exact ne (tie k.val (by omega) (by omega))
lemma blockPair.ban (p : blockPair u n v m)
    (h : Stream w A C R S B M L e)
    (l : F1Rows.Projection.Present w A C (mask u n) n)
    (r : F1Rows.Projection.Present w A C (mask v m) m) : False := by
  rcases l.must_meet r h.actual h.best.toBestPair p.1.rigid p.2.1.rigid with x|x
  · exact p.2.2.1.ban x
  exact p.2.2.2.ban x
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {u v b n m d : ℕ}
def segment (b i j : ℕ) := read b (65-(i+j))
def found (b i a d u n : ℕ) : Prop :=
  i+a ≤ 65 ∧ d+n < (spelling a (segment b i)).length ∧
    ∀ j : Fin (n+1), bitAt (spelling a (segment b i)) (d+j.val) = mask u n j.val
instance (b i a d u n : ℕ) : Decidable (found b i a d u n) := by
  unfold found
  infer_instance
lemma found.live (g : found b i a d u n) (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y) (eq : packed y 65 = b) :
    F1Rows.Projection.Present w A C (mask u n) n := by
  refine spelling_present h ?_ g.2.1 g.2.2
  apply (v.shift g.1).change
  intro k lt
  have := g.1
  unfold segment
  rw [← eq,read_packed (fun j hi => by have := p.small j hi; omega)
    (by omega) (by omega),show 65-(65-(i+k)) = i+k by omega]
lemma shortPair : blockPair 1001101 8 101001101 10 := by decide +kernel
lemma longPair : blockPair 1010010100110101101011001101 29
    101001010011010110101100101001101 34 := by decide +kernel
lemma reversePair : blockPair 110101101011001010010100110010 29
    11010110101100101001010011010110010 34 := by decide +kernel
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
lemma end1 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011020110110212120110110212120110110212011011) : False := by
  have one : found 21212011011021212011011020110110212120110110212120110110212011011
      12 15 1 110101101011001010010100110010 29 := by decide +kernel
  have two : found 21212011011021212011011020110110212120110110212120110110212011011
      44 17 1 11010110101100101001010011010110010 34 := by decide +kernel
  exact reversePair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end2 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021201101102121201101102121201101102011011) : False := by
  have one : found 21212011011021212011011021201101102121201101102121201101102011011
      46 15 1 110101101011001010010100110010 29 := by decide +kernel
  have two : found 21212011011021212011011021201101102121201101102121201101102011011
      12 17 1 11010110101100101001010011010110010 34 := by decide +kernel
  exact reversePair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end3 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212011010212120110110212120110110212120) : False := by
  have one : found 21212011011021212011011021212011010212120110110212120110110212120
      32 5 0 1001101 8 := by decide +kernel
  have two : found 21212011011021212011011021212011010212120110110212120110110212120
      8 6 0 101001101 10 := by decide +kernel
  exact shortPair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end4 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212011021212011011021212011011021212021) : False := by
  have one : found 21212011011021212011011021212011021212011011021212011011021212021
      50 15 0 1010010100110101101011001101 29 := by decide +kernel
  have two : found 21212011011021212011011021212011021212011011021212011011021212021
      17 18 0 101001010011010110101100101001101 34 := by decide +kernel
  exact longPair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end5 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212021212011011021212011011021212011021) : False := by
  have one : found 21212011011021212011011021212021212011011021212011011021212011021
      17 15 0 1010010100110101101011001101 29 := by decide +kernel
  have two : found 21212011011021212011011021212021212011011021212011011021212011021
      47 18 0 101001010011010110101100101001101 34 := by decide +kernel
  exact longPair.ban h (one.live h v p eq) (two.live h v p eq)
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

structure Setting (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) : Prop
    extends Book w A C R S B M L e price Q 1 where
  twoA : cap w A R = 2
  twoC : cap w C S = 2
  leftLow : Shadow w A L
  rightLow : Shadow w C L
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma low (i : ℕ) : w (e i) = 2 := h.leftLow (h.late i) (h.step i).start
lemma bound (i : ℕ) : counts w C e i ≤ 2 := (h.count_bound i).trans h.twoC.le
lemma alphabet : FiniteLetters (counts w C e) := ⟨3,fun i => by have := h.bound i; omega⟩
lemma afterZero (z : counts w C e i = 0) : 0 < counts w C e (i+1) := by
  obtain ⟨n,p⟩ := h.run (i+1)
  have := h.run_bound (h.run_step.mpr ⟨z,p⟩)
  have := h.twoA
  rw [show n = 0 by omega] at p
  exact h.run_zero.mp p
lemma uniqueLabel (eq : counts w C e i = counts w C e j) :
    spanLabel e i = spanLabel e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · have z' := eq.symm.trans z
    exact h.final_eq z (h.afterZero z) z' (h.afterZero z')
  rw [h.names i pos,h.names j (by omega),eq]
lemma codec : Coding w A e (counts w C e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  exact ⟨h.uniqueLabel,h.count_unique⟩
lemma above (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e j := by
  by_contra! bad
  have z : counts w C e j = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  have lt := (h.rank.lower j i).mpr ⟨_,fo⟩
  rw [h.lastSelf g z (h.afterZero z)] at lt
  exact lt.not_ge (g.peak i)
lemma smaller (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    counts w C e i < counts w C e j := by
  have pos : 0 < s := by
    have hi := fo.high
    have nn := fo.nn
    by_contra! le
    rw [show s = 0 by omega,add_zero,h.low] at hi
    omega
  rcases lt_trichotomy (counts w C e i) (counts w C e j) with lt|eq|gt
  · exact lt
  · exact (h.literal.extended cp (by omega) (h.uniqueLabel eq)).elim
  have too := cp.le (h.higherTail gt).flip (by rw [sub_sub_cancel,h.low])
  omega
lemma inward (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (one : counts w C e j = 1) : counts w C e t = 0 := by
  have lt := h.smaller fo cp
  have z : counts w C e i = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  obtain ⟨_,_,seed⟩ := h.first_exit g
  obtain ⟨a,u,_,r⟩ := seed 0
  obtain ⟨⟨c,v,_,_,inC⟩,pos,_,_⟩ := h.inner_exit h.rightLow g r
  have za := h.isSelf g r.begin_
  have same := h.uniqueLabel (za.trans z.symm)
  have small := h.winner r.two
  have rest := h.switchK (i := a) (j := a+2) (t := j) r.restore
    (by omega) same (by omega)
  have eq := rest.unique cp
  have len := h.labelSize r.two
  have len' := h.labelSize (h.atCount one (by omega))
  have : e (a+2+1) = e (a+3) := rfl
  have tie : s = u := by omega
  subst s
  by_contra! ne
  obtain ⟨d,p⟩ := h.positive (i := t) (by omega)
  have hit := direct_copy h.best.toBestPair v p.out u pos.le (by omega)
  have := r.fork.low
  have := fo.high
  omega
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {c : Seq}
def echoAt (y : Seq) (t q r : ℕ) : Prop :=
  ∀ k, t+1+r ≤ k+3*q → k+q < t → y k = y (k+q)
def FullStep (y : Seq) (t : ℕ) : Prop :=
  ∃ q, 0 < q ∧ 2*q ≤ t ∧ echoAt y t q 0 ∧ 0 < y (t-q) ∧
    (3*q ≤ t → y (t-3*q) < y (t-q))
def CutStep (y : Seq) (t : ℕ) : Prop :=
  ∃ q, 0 < q ∧ 2*q ≤ t+1 ∧ echoAt y t q 1 ∧ y (t-q) = 1 ∧
    let d := y (t-(if q = 1 then 1 else q-1))
    d < 2 ∧ (0 < d → 3*q ≤ t+1 → d < y (t+1-3*q))
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma cheaper (rank : Ranked w A e (counts w C e) c)
    (live : Often (counts w C e) y (t+1))
    (least : Cheapest (counts w C e) c y t) (ne : y t ≠ 1) :
    ∃ a i l p s f q r, 3*t ≤ a ∧ Bid w A e (counts w C e) y a t i l p s f B q r := by
  obtain ⟨j,_,hit⟩ := live.present (i := t) (by omega) 0
  obtain ⟨i,_,win⟩ := h.head 0
  have gt := h.higher (i := j) (fun eq => ne (hit.symm.trans (h.winner eq)))
  rw [← win] at gt
  have step := (rank.lower i j).mpr ((h.rank.lower i j).mp gt)
  rw [hit] at step
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,late,b⟩ := rank.bid h.alphabet off live least step (3*t)
  exact ⟨a,i,l,p,s,f,q,r,late,b⟩
lemma finishFull (v : Bid w A e (counts w C e) y a t i l p s f B q 0)
    (late : 3*t ≤ a) : y t = 0 ∧ FullStep y t := by
  have pos := v.positive
  have le := v.width
  have fo := v.win.fork
  have cp := v.win.completeFrom (u := a+t-3*q) h.actual h.basic rfl (by omega)
  have gt := h.above fo
  have cmp : counts w C e (a+t-q) = y (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega)]
  refine ⟨?_,q,pos,le,fun k lo hi => v.copies h.codec lo hi,by omega,?_⟩
  · rw [← v.agree t le_rfl]
    by_cases one : counts w C e (a+t-q) = 1
    · exact h.inward fo cp one
    have := h.bound (a+t-q)
    have := h.bound (a+t)
    have := h.codec.different fo
    by_contra! bad
    have : counts w C e (a+t) = 1 := by omega
    have less := (h.rank.lower _ _).mpr ⟨s,fo⟩
    rw [h.atCount this (by omega)] at less
    exact less.not_ge (h.minimum _)
  intro fit
  have src := h.smaller fo cp
  rw [show a+t-3*q = a+(t-3*q) by omega,v.agree _ (by omega),cmp] at src
  exact src
lemma finishCut (v : Bid w A e (counts w C e) y a t i l p s f B q 1)
    (late : 3*t ≤ a) : y t = 2 ∧ CutStep y t := by
  have pos := v.positive
  have le := v.width
  have gt := h.above v.win.fork
  have up := h.partial_target v.win gt
  have := h.bound (a+t)
  have cmp : counts w C e (a+t-q) = y (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega)]
  have top := v.agree t le_rfl
  refine ⟨by omega,q,pos,le,fun k lo hi => v.copies h.codec lo hi,by omega,?_⟩
  by_cases one : q = 1
  · subst q
    simp only [ite_true]
    refine ⟨by omega,?_⟩
    intro positive enough
    have win := v.win
    rw [show a+t = a+(t-2)+2 by omega] at win
    have x := h.partial_one win (by rw [show a+(t-2)+1 = a+t-1 by omega]; exact gt)
    rw [show a+(t-2)+1 = a+t-1 by omega,cmp,v.agree (t-2) (by omega)] at x
    rwa [show t+1-3*1 = t-2 by omega]
  simp only [ite_eq_right one]
  have link : counts w C e (a+t-q+1) = y (t-(q-1)) := by
    rw [show a+t-q+1 = a+(t-(q-1)) by omega,v.agree _ (by omega)]
  by_cases zero : y (t-(q-1)) = 0
  · exact ⟨by omega,fun _ _ => by omega⟩
  have x := h.partial_many v.win (by omega) (by omega)
  have := h.bound (a+t+1-3*q)
  rw [link] at x
  refine ⟨by omega,?_⟩
  intro _ fit
  rw [show a+t+1-3*q = a+(t+1-3*q) by omega,v.agree _ (by omega)] at x
  exact x
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

structure Path (y : Seq) : Prop where
  begin_ : y 0 = 2
  small : ∀ i, i < 65 → y i ≤ 2
  apart : ∀ t, 0 < t → t < 65 → y t = 0 → 0 < y (t-1)
  step : ∀ t, 0 < t → t < 65 → y t ≠ 1 →
    (y t = 0 ∧ FullStep y t) ∨ (y t = 2 ∧ CutStep y t)
  order : ∀ t q, t ≤ 65 → 0 < q → 3*q ≤ t →
    (∀ i, t-3*q < i → i+q < t → y i = y (i+q)) → y (t-3*q) < y (t-2*q)
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma terminal (pos : 0 < q) (ge : counts w C e (a+q) ≤ counts w C e a)
    (path : Trail (counts w C e) a q) : False := by
  rcases ge.eq_or_lt with eq|gt
  · apply h.codec.noCube h.actual h.basic a q pos
    intro k hi
    rcases Nat.eq_zero_or_pos k with rfl|lo
    · exact eq.symm
    exact path (a+k) (by omega) (by omega)
  exact h.orderBan h.low pos gt (fun i lo hi => h.uniqueLabel (path i lo hi))
lemma orderAt (live : Often (counts w C e) y 65)
    (bound : t ≤ 65) (pos : 0 < q) (fit : 3*q ≤ t)
    (copy : ∀ i, t-3*q < i → i+q < t → y i = y (i+q)) :
    y (t-3*q) < y (t-2*q) := by
  by_contra! bad
  obtain ⟨a,_,walk⟩ := live 0
  refine h.terminal (a := a+(t-3*q)) pos ?_ ?_
  · rw [show a+(t-3*q)+q = a+(t-2*q) by omega,walk _ (by omega),walk _ (by omega)]
    exact bad
  intro i lo hi
  rw [show i = a+(i-a) by omega,Nat.add_assoc,walk _ (by omega),walk _ (by omega)]
  exact copy _ (by omega) (by omega)

theorem path : ∃ y, Often (counts w C e) y 65 ∧ Path y := by
  obtain ⟨c,rk⟩ := h.codec.prices h.alphabet h.actual (h.base.trans h.initial)
  obtain ⟨y,live,old,least⟩ := (singleton (h.realize (n := 2) (by omega)
    h.twoC.ge)).walk h.alphabet c (k := 65) (by omega)
  obtain ⟨a,_,g⟩ := live 0
  refine ⟨y,live,old 0 (by omega),fun i hi => by rw [← g i hi]; exact h.bound _,?_,?_,
    fun _ _ high pos fit copy => h.orderAt live high pos fit copy⟩
  · intro t lo hi z
    by_contra! le
    have u : counts w C e (a+(t-1)) = 0 := by rw [g _ (by omega)]; omega
    have p := h.afterZero u
    rw [show a+(t-1)+1 = a+t by omega,g _ hi,z] at p
    omega
  intro t lo hi ne
  obtain ⟨u,i,l,p,s,f,q,r,late,v⟩ :=
    h.cheaper rk (live.shortenWord (by omega)) (least t lo hi) ne
  rcases v.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (h.finishFull v late)
  exact Or.inr (h.finishCut v late)
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
namespace Path
variable (h : Path y)
include h
lemma digit (stop : t ≤ 65) (lo : 0 < j) (hi : j ≤ t) :
    read (packed y t) j = y (t-j) :=
  read_packed (fun i le => by have := h.small i (by omega); omega) lo hi
lemma echoes (stop : t ≤ 65) (cp : echoAt y t q r) :
    echo (packed y t) q (min t (3*q-(1+r))-q) = true := by
  rw [echo_iff]
  intro j lo hi
  rw [h.digit stop lo (by omega),h.digit stop (by omega) (by omega)]
  rw [show t-j = t-(j+q)+q by omega]
  exact (cp _ (by omega) (by omega)).symm
lemma noExcess (stop : t ≤ 65) :
    (!anyOne (excess (packed y t)) (t/3)) = true := by
  cases hit : anyOne (excess (packed y t)) (t/3)
  · rfl
  exfalso
  obtain ⟨q,pos,le,ok⟩ := anyOne_iff.mp hit
  simp only [excess,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cp,gt⟩ := ok
  rw [h.digit stop (by omega) (by omega),h.digit stop (by omega) (by omega)] at gt
  refine gt.not_gt (h.order t q stop pos (by omega) ?_)
  intro i lo hi
  have obs := echo_iff.mp cp (t-(i+q)) (by omega) (by omega)
  rw [h.digit stop (by omega) (by omega),h.digit stop (by omega) (by omega),
    show t-(t-(i+q)) = i+q by omega,show t-(t-(i+q)+q) = i by omega] at obs
  exact obs.symm
lemma fullOk (stop : t ≤ 65) (v : FullStep y t) :
    anyOne (full t (packed y t)) (t/2) = true := by
  obtain ⟨q,pos,fit,cp,wins,src⟩ := v
  refine anyOne_iff.mpr ⟨q,pos,by omega,?_⟩
  simp only [full,Bool.and_eq_true,decide_eq_true_eq]
  rw [h.digit stop pos (by omega)]
  refine ⟨⟨h.echoes stop cp,wins⟩,?_⟩
  rcases lt_or_ge t (3*q) with lt|ge
  · exact Or.inl lt
  exact Or.inr (by rw [h.digit stop (by omega) ge]; exact src ge)
lemma cutOk (stop : t ≤ 65) (v : CutStep y t) :
    anyOne (cut t (packed y t)) ((t+1)/2) = true := by
  obtain ⟨q,pos,fit,cp,wins,lo,src⟩ := v
  refine anyOne_iff.mpr ⟨q,pos,by omega,?_⟩
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq]
  have lower : 0 < (if q = 1 then 1 else q-1) := by split <;> omega
  have upper : (if q = 1 then 1 else q-1) ≤ t := by split <;> omega
  rw [h.digit stop pos (by omega),h.digit stop lower upper]
  refine ⟨⟨⟨h.echoes stop cp,wins⟩,lo⟩,?_⟩
  rcases Nat.eq_zero_or_pos (y (t-(if q = 1 then 1 else q-1))) with eq|gt
  · exact Or.inl eq
  right
  rcases lt_or_ge (t+1) (3*q) with lt|ge
  · exact Or.inl lt
  right
  rw [h.digit stop (by omega) (by omega),show t-(3*q-1) = t+1-3*q by omega]
  exact src gt ge

theorem passes : Passes y := by
  refine ⟨h.begin_,h.small,?_⟩
  intro i lo hi
  rw [legal,Bool.and_eq_true]
  refine ⟨?_,h.noExcess (t := i+1) hi⟩
  by_cases one : y i = 1
  · simp [one]
  rcases h.step i lo hi one with ⟨zero,v⟩|⟨top,v⟩
  · rw [ite_eq_left zero,Bool.and_eq_true,decide_eq_true_eq,h.digit hi.le (by omega) lo]
    exact ⟨h.apart i lo hi zero,h.fullOk hi.le v⟩
  rw [ite_eq_right (by omega),ite_eq_right one]
  exact h.cutOk hi.le v
end Path
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

/- The five final histories are inconsistent with the two projections -/

theorem impossible (h : Setting w A C R S B M L e price Q) : False := by
  obtain ⟨y,live,path⟩ := h.path
  have p := path.passes
  have atEnd := p.five
  simp only [front65,List.mem_cons,List.not_mem_nil,or_false] at atEnd
  rcases atEnd with a|a|a|a|a
  · exact end1 h.toStream live p a
  · exact end2 h.toStream live p a
  · exact end3 h.toStream live p a
  · exact end4 h.toStream live p a
  exact end5 h.toStream live p a
end SmallCaps

theorem Both.smallCaps (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (t : cap w A R = 2) (u : cap w C S = 2) : False := by
  obtain ⟨x,z⟩ := both_low h sw other
  obtain ⟨e,p,Q,b⟩ := h.both_sides sw other
  exact SmallCaps.impossible (e := e) (price := p) (Q := Q)
    (w := w) (A := A) (C := C) (R := R) (S := S) (B := B) (M := M) (L := L)
    ⟨b,t,u,x,z⟩
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma to_rail (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A m (cap w A R)) (large : 2 ≤ m) :
    ∃ e price Q J D Y α, Rail w A C R S B M L e price Q J D Y α := by
  obtain ⟨left,right⟩ := both_low h sw other
  obtain ⟨e,price,Q,y,b,adj,_⟩ := h.at_high sw other v large h.flip.cap_two
  obtain ⟨J,g⟩ := b.greatest
  obtain ⟨D,u⟩ := b.toBook.scale g
  obtain ⟨Y,α,z⟩ := u.response right
  exact ⟨e,price,Q,J,D,Y,α,z,left,adj,y,b⟩

theorem first_cap (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A m (cap w A R)) (large : 2 ≤ m) : cap w C S = 2 := by
  have := h.cap_two
  by_contra ne
  obtain ⟨_,_,_,_,_,_,_,r⟩ := h.to_rail sw other v large
  obtain ⟨big,one⟩ := r.high (by omega)
  obtain ⟨k,hi,p⟩ := r.reverse_neighbor big
  obtain ⟨_,_,_,_,b,_,_⟩ := h.flip.at_high other sw p le_rfl hi
  exact big.not_ge (r.reverse_limit sw one b)
lemma full_pair (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A (cap w C S) (cap w A R)) : False := by
  have two := h.first_cap sw other v h.cap_two
  obtain ⟨_,_,_,_,_,_,_,r⟩ := h.to_rail sw other v h.cap_two
  have low := h.flip.cap_two
  rcases low.eq_or_lt with eq|gt
  · exact h.smallCaps sw other eq.symm two
  obtain ⟨k,hi,p⟩ := r.reverse_neighbor gt
  have le := (p.sizes h).2.2.2
  rw [show k = cap w C S by omega] at p
  exact gt.ne (h.flip.first_cap other sw p le_rfl).symm

theorem noSwitchPair (sw : Switches w A C) (other : Switches w C A) : False := by
  rcases adjacent h with v|v
  · exact h.flip.full_pair other sw v
  exact h.full_pair sw other v
end Both
end Alternating

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ →
    F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩ → False := by
  intro w B M a k c l x y u v L path first second
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Alternating.Both.iff_spec w A C R S B M L).mpr path
  exact h.noSwitchPair ((F1Rows.Projection.Switches.iff_spec w A C).mpr first)
    ((F1Rows.Projection.Switches.iff_spec w C A).mpr second)

end OMA.CurlingR3H2R1H4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354092 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H4 := by
  exact OMA.CurlingR3H2R1H4.conclude
