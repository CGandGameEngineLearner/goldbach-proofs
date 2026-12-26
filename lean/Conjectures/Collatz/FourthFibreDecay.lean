import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Conjectures.Collatz.ReturnQuotient
import Conjectures.Collatz.ReturnShift
import Conjectures.Collatz.GapRank
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.Collatz.ReturnUnits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset


-- The definitions, inverse recursion, product and last-gap estimates
-- adapt @wcwishson's verified FourthCutLift, in goldbach-proofs PR 14705:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/Collatz/FourthCutLift

open Finset
open scoped Classical

namespace FourthLift
def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def K (n x : ℕ) := ((range n).filter (fun i => R i x % 2 = 1)).card
abbrev ok (h z b : ℕ) := 0 < b ∧ 2^b*z % 3 = 1 ∧ (h = 0 ∨ 2^b*z % 9 ≠ 1)
def D (z b : ℕ) := (2^b*z-1)/3

lemma next (n x : ℕ) : R (n+1) x = T (R n x) := rfl

lemma visits (n x : ℕ) : K (n+1) x = K n x + if R n x % 2 = 1 then 1 else 0 := by
  unfold K
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma small (n x : ℕ) : x ≤ 2^n * R n x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [pow_succ,mul_assoc,next]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    unfold T
    split <;> omega

lemma indiv (n x : ℕ) (hx : 0 < K n x) : R n x % 3 ≠ 0 := by
  induction n with
  | zero => simp [K] at hx
  | succ n ih =>
    rw [visits] at hx
    rw [next]
    unfold T
    split
    · have e : 0 < K n x := by split at hx <;> omega
      have := ih e
      omega
    · omega

def fiber (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :=
  (Icc 1 (2^n*z)).filter (fun x => P x ∧ K n x = k ∧ R n x = z)

lemma mem {P : ℕ → Prop} [DecidablePred P] {x k n z : ℕ} :
    x ∈ fiber P k n z ↔ 0 < x ∧ P x ∧ K n x = k ∧ R n x = z := by
  rw [fiber,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,hp,hk,rfl⟩
    exact ⟨⟨hx,small n x⟩,hp,hk,rfl⟩

def size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) := (fiber P k n z).card

lemma split_size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) (n+1) z =
      (if ok k z 1 then size P k n (D z 1) else 0) + size P (k+1) n (2*z) := by
  let L := if ok k z 1 then fiber P k n (D z 1) else ∅
  let E := fiber P (k+1) n (2*z)
  have elm (x : ℕ) : x ∈ L ↔ ok k z 1 ∧ 0 < x ∧ P x ∧ K n x = k ∧ R n x = D z 1 := by
    unfold L
    split
    · rename_i h
      rw [mem,and_iff_right h]
    · rename_i h
      simp only [h, false_and, notMem_empty,iff_self]
  have disj : Disjoint L E := by
    refine disjoint_left.mpr (fun {x} hl he => ?_)
    have := (elm x).mp hl
    have := mem.mp he
    omega
  have decomp : fiber P (k+1) (n+1) z = L ∪ E := by
    ext x
    rw [mem_union,elm,mem,visits,next]
    change _ ↔ _ ∨ x ∈ fiber P (k+1) n (2*z)
    rw [mem]
    simp only [T,D,ok,pow_one]
    have := indiv n x
    split_ifs <;> grind
  unfold size
  rw [decomp,card_union_of_disjoint disj]
  unfold L E
  split <;> simp

lemma tails (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) n z =
      ∑ b ∈ Icc 1 n, if ok k z b then size P k (n-b) (D z b) else 0 := by
  induction n generalizing z with
  | zero => simp [size,fiber,K]
  | succ n ih =>
    rw [split_size,ih,show Icc 1 (n+1) = insert 1 ((Icc 1 n).image (fun b => b+1)) by
      ext b
      simp only [mem_Icc,mem_insert,mem_image]
      constructor
      · rintro ⟨h,h'⟩
        by_cases e : b = 1
        · exact .inl e
        · exact .inr ⟨b-1,by omega,by omega⟩
      · rintro (rfl|⟨a,ha,rfl⟩) <;> omega,
      sum_insert (by simp), Nat.add_sub_cancel, sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have : 0 < b := (mem_Icc.mp hb).1
    simp [ok,D,pow_succ,mul_assoc,this]


/-- The step and last-gap decomposition above are adapted from GapLast. -/
def q (a : ℕ) := 2 * 3 ^ (a - 1)

def S (i u : ℕ) := fun w : ℕ => w % 3^i = u

end FourthLift

namespace FourthLift
def I (n : ℕ) := Ico (2^n) (2^(n+1) : ℕ)
def tag (n x : ℕ) := (K n x, R n (x % 2^n))
def subjects (n y : ℕ) := (I (2*n)).filter fun x => R (2*n) x = y
def row (n y i : ℕ) := (subjects n y).filter fun x => K n x = i
def wt (i : ℕ) := if i = 0 then 1 else q i
def top (n k : ℕ) := (n + 3*k).choose k
def low (n k : ℕ) := (n - 3*k).choose k
def entries (n y i u : ℕ) := ((row n y i).filter fun x => R n (x % 2^n) = u).card
end FourthLift

namespace FourthLift
open Finset

lemma shift (n x a : ℕ) :
    K n (x + 2^n * a) = K n x ∧
    R n (x + 2^n * a) = R n x + 3^(K n x) * a := by
  have h := Conjectures.Collatz.ReturnShift n x a
  exact ⟨congrArg card h.1, h.2⟩

lemma block (n h x : ℕ) :
    R (n+h) x = R h (R n x) ∧ K (n+h) x = K n x + K h (R n x) := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [← Nat.add_assoc, visits, next, ih.1, ih.2, visits, next, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

lemma divide_shift (n x : ℕ) :
    K n x = K n (x % 2^n) ∧
    R n x = R n (x % 2^n) + 3^(K n (x % 2^n)) * (x/2^n) := by
  have hs := shift n (x % 2^n) (x/2^n)
  rw [Nat.mod_add_div] at hs
  exact hs


theorem quotient (n x : ℕ) : R n x / 3^(K n x) = x / 2^n :=
  Conjectures.Collatz.ReturnQuotient n x

theorem label (n x : ℕ) : R n (x % 2^n) = R n x % 3^(K n x) := by
  obtain ⟨a,b⟩ := divide_shift n x
  have e := Nat.mod_add_div (R n x) (3^(K n x))
  rw [quotient] at e
  rw [← a] at b
  exact Nat.add_right_cancel (b.symm.trans e.symm)

theorem pos {n x : ℕ} (hx : 0 < x) : 0 < R n x :=
  Nat.pos_of_mul_pos_left (lt_of_lt_of_le hx (small n x))

end FourthLift

namespace FourthLift
open Finset
open scoped Classical

namespace LocalBoxes
/- The discrete summation, rank and binomial lemmas below are adapted from
Goldbach Proofs, GapCount in Conjectures.Collatz.GapBoxes:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/GapBoxes.lean
We use the common margin 3, and apply the estimates to the actual fibers
from FourthLift.tails. For a unit initial point all gap widths are 3. -/

private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,nsmul_eq_mul,Nat.cast_id]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

/-- Prefix discrepancy of size a translates to horizontal error a for every
nondecreasing convolution kernel. No independence of successive gaps is needed. -/
private lemma sandwich {P : ℕ → Prop} [DecidablePred P] {w a : ℕ}
    (bound : ∀ m, m-a ≤ w*((Icc 1 m).filter P).card ∧ w*((Icc 1 m).filter P).card ≤ m+a)
    {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range (n-a), f i ≤ w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ∧
      w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ≤ ∑ i ∈ range (n+a), f i := by
  rw [full hf, full hf, expand hf P, mul_sum]
  simp_rw [← mul_assoc]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.sub_le n a)))
    refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
    exact (show n-a-i = n-i-a by omega) ▸ (bound (n-i)).1
  · apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n a)))
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have := mem_range.mp hi
    exact (bound (n-i)).2.trans (by omega)

private def width (h : ℕ) := if h = 0 then 2 else 3
private def margin (_h : ℕ) := 3

private lemma rank_bound (h z : ℕ) (hz : z % 3 ≠ 0) (m : ℕ) :
    m-margin h ≤ width h * ((Icc 1 m).filter (ok h z)).card ∧
    width h * ((Icc 1 m).filter (ok h z)).card ≤ m+margin h := by
  let S (u : ℕ) := (Icc 1 u).filter (ok h z)
  let r := (S m).card
  have mono {u v : ℕ} (huv : u ≤ v) : S u ⊆ S v := by
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl huv)
  have rank (j : ℕ) (hj : 0 < j) : ∃ b, ok h z b ∧ (S b).card = j ∧
      width h*j ≤ b+margin h ∧ b+width h ≤ width h*j+margin h+1 := by
    obtain ⟨ex,bd⟩ := Conjectures.Collatz.GapRank h z j hz hj
    obtain ⟨b,⟨ab,rb⟩,_⟩ := ex
    refine ⟨b,ab,rb,?_⟩
    obtain ⟨lo,hi⟩ := bd b ab rb
    unfold width margin
    by_cases e : h = 0
    · simp only [e, ite_true]; have := lo e; omega
    · simp only [ite_eq_right e]; have := hi (by omega); omega
  change m-margin h ≤ width h*r ∧ width h*r ≤ m+margin h
  constructor
  · obtain ⟨b,_,rb,_,hi⟩ := rank (r+1) (by omega)
    have lt : m < b := by
      by_contra! small
      have : (S b).card ≤ r := card_le_card (mono small)
      omega
    rw [Nat.mul_succ] at hi
    omega
  · by_cases z0 : r = 0
    · simp [z0]
    obtain ⟨b,ab,rb,lo,_⟩ := rank r (by omega)
    have le : b ≤ m := by
      by_contra! lt
      have same : S m = S b := eq_of_subset_of_card_le (mono lt.le) rb.le
      have : b ∈ S m := same.symm ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨ab.1,le_rfl⟩,ab⟩
      exact lt.not_ge (mem_Icc.mp (mem_filter.mp this).1).2
    omega

private lemma low_sum (h a n : ℕ) (ha : h = 0 → a = 0) :
    ∑ i ∈ range n, (i-a).choose h = (n-a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases a' : a ≤ n
    · rw [show n+1-a = n-a+1 by omega, Nat.choose_succ_succ,add_comm]
    · have h0 : 0 < h := by by_contra! bad; have := ha (by omega); omega
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ a),
        Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a),Nat.choose_eq_zero_of_lt h0,add_zero]

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _


private lemma bounds (h k n y : ℕ) (hy : y % 3 ≠ 0) (F : ℕ → ℕ)
    (hi : ∀ b ∈ (Icc 1 n).filter (ok h y), low (n-b) k ≤ F b ∧ F b ≤ top (n-b) k) :
    low n (k+1) ≤ width h * (∑ b ∈ (Icc 1 n).filter (ok h y), F b) ∧
    width h * (∑ b ∈ (Icc 1 n).filter (ok h y), F b) ≤ top n (k+1) := by
  constructor
  · have L := (sandwich (rank_bound h y hy) (f := fun t => (t-3*k).choose k)
        (fun _ _ e => Nat.choose_le_choose _ (Nat.sub_le_sub_right e _)) n).1
    rw [low_sum _ _ _ (by intro e; subst k; rfl),
      show n-margin h-3*k = n-3*(k+1) by unfold margin; omega] at L
    exact L.trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (hi b hb).1))
  · have U := (sandwich (rank_bound h y hy) (f := fun t => (t+3*k).choose k)
        (fun _ _ e => Nat.choose_le_choose _ (by omega)) n).2
    have e := U.trans (high_sum k (3*k) _)
    rw [show n+margin h+3*k = n+3*(k+1) by unfold margin; omega] at e
    exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (hi b hb).2)) e

private lemma evenOnly (n x z : ℕ) : K n x = 0 ∧ R n x = z ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => rw [show K 0 x = 0 from rfl, show R 0 x = x from rfl, pow_zero, one_mul, and_iff_right rfl]
  | succ n ih =>
    rw [visits, next, pow_succ, mul_assoc, ← ih (2*z), T]
    by_cases he : R n x % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega : R n x % 2 ≠ 1), add_zero]
      exact and_congr_right fun _ => by omega
    · rw [ite_eq_right he, ite_eq_left (by omega : R n x % 2 = 1)]
      constructor
      · intro h; have := h.1; omega
      · intro h; have := h.2; omega

private lemma allEven (P : ℕ → Prop) [DecidablePred P] (n z : ℕ)
    (hz : 0 < z) (hp : P (2^n*z)) : size P 0 n z = 1 := by
  have e : fiber P 0 n z = {2^n*z} := by
    ext x
    rw [mem, evenOnly, mem_singleton]
    exact ⟨fun hx => hx.2.2, fun hx => hx.symm ▸
      (show 0 < 2^n*z ∧ P (2^n*z) ∧ 2^n*z = 2^n*z from ⟨by positivity,hp,rfl⟩)⟩
  rw [size, e, card_singleton]

private lemma positiveD {h z b : ℕ} (hz : 0 < z) (a : ok h z b) : 0 < D z b := by
  have e : 2 ≤ 2^b*z := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) a.1).trans
    (Nat.le_mul_of_pos_right _ hz)
  have := a.2.1
  unfold D
  omega

private lemma unitD {h z b : ℕ} (ph : 0 < h) (a : ok h z b) : D z b % 3 ≠ 0 := by
  have u := a.2.1
  have v := a.2.2.resolve_left ph.ne'
  unfold D
  omega

private lemma wt_step (k : ℕ) : wt (k+1) = width k * wt k := by
  cases k with
  | zero => rfl
  | succ k => simp [wt,q,width,pow_succ]; ring

private lemma fullBox (n k y : ℕ) (hz : 0 < y) (hy : 0 < k → y % 3 ≠ 0) :
    low n k ≤ wt k * size (fun _ => True) k n y ∧
    wt k * size (fun _ => True) k n y ≤ top n k := by
  induction k generalizing n y with
  | zero =>
    rw [allEven _ n y hz trivial]
    simp [low,top,wt]
  | succ k ih =>
    rw [wt_step, mul_assoc, tails, ← sum_filter, mul_sum _ _ (wt k)]
    refine bounds k k n y (hy (Nat.succ_pos _)) _ ?_
    intro b hb
    have ha := (mem_filter.mp hb).2
    exact ih (n-b) (D y b) (positiveD hz ha) (fun h => unitD h ha)

private lemma noEven (n z : ℕ) (hz : z % 3 = 0) :
    size (fun x => x % 3 ≠ 0) 0 n z = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro x hx
  rw [mem,evenOnly] at hx
  exact hx.2.1 (by rw [hx.2.2, Nat.mul_mod, hz, mul_zero]; rfl)

private lemma restrictedStep (k n y : ℕ) :
    size (fun x => x % 3 ≠ 0) (k+1) n y =
      ∑ b ∈ (Icc 1 n).filter (ok 1 y), size (fun x => x % 3 ≠ 0) k (n-b) (D y b) := by
  rw [tails, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases a : ok 1 y b
  · have h : ok k y b := ⟨a.1,a.2.1,Or.inr (a.2.2.resolve_left (by decide))⟩
    rw [ite_eq_left a, ite_eq_left h]
  · rw [ite_eq_right a]
    split
    next h =>
      have hm := h.2.1
      have hn : 2^b*y % 9 = 1 := by
        by_contra e
        exact a ⟨h.1,hm,Or.inr e⟩
      have ek := h.2.2.resolve_right (not_not.mpr hn)
      rw [ek]
      exact noEven _ _ (by unfold D; omega)
    next => rfl

private lemma unitsBox (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ 3^k * size (fun x => x % 3 ≠ 0) k n y ∧
    3^k * size (fun x => x % 3 ≠ 0) k n y ≤ top n k := by
  induction k generalizing n y with
  | zero =>
    have hp : (2^n*y) % 3 ≠ 0 := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ',mul_assoc]; omega
    rw [allEven _ n y (by omega) hp]
    simp [low,top]
  | succ k ih =>
    rw [pow_succ' 3 k, mul_assoc, restrictedStep, mul_sum _ _ (3^k)]
    refine bounds 1 k n y hy _ ?_
    intro b hb
    exact ih (n-b) (D y b) (unitD (by decide : 0 < 1) (mem_filter.mp hb).2)

end LocalBoxes

theorem ordinary (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ wt k * size (fun _ => True) k n y ∧
    wt k * size (fun _ => True) k n y ≤ top n k :=
  LocalBoxes.fullBox n k y (by omega) (fun _ => hy)

theorem restricted (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ 3^k * size (fun x => x % 3 ≠ 0) k n y ∧
    3^k * size (fun x => x % 3 ≠ 0) k n y ≤ top n k :=
  LocalBoxes.unitsBox n k y hy

end FourthLift



open Finset
open scoped Classical

namespace FourthLift

private lemma all_even (x n : ℕ) (hk : K n x = 0) : 2^n * R n x = x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [visits] at hk
    have he : R n x % 2 = 0 := by split at hk <;> omega
    have step : 2 * R (n+1) x = R n x := by
      rw [next, T, ite_eq_left he]
      omega
    rw [pow_succ, mul_assoc, step, ih (by omega)]

private lemma one_odd (x n : ℕ) (hk : K n x = 1) :
    ∃ e < n, 2^n * R n x = 3*x + 2^e := by
  induction n with
  | zero => simp [K] at hk
  | succ n ih =>
    rw [visits] at hk
    rw [pow_succ, mul_assoc]
    by_cases he : R n x % 2 = 1
    · rw [ite_eq_left he] at hk
      have step : 2 * R (n+1) x = 3 * R n x + 1 := by
        rw [next, T, ite_eq_right (by omega)]
        omega
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      rw [step, mul_add, mul_left_comm, all_even x n (by omega), mul_one]
    · rw [ite_eq_right he] at hk
      have step : 2 * R (n+1) x = R n x := by
        rw [next, T, ite_eq_left (by omega)]
        omega
      obtain ⟨e, h, eq⟩ := ih (by omega)
      exact ⟨e, Nat.lt_succ_of_lt h, by rw [step, eq]⟩

/-- With one odd input, its position is fixed modulo the order of two.
The quotient of that position by the order therefore distinguishes the starts. -/
theorem last_bound (i u n z : ℕ) (hi : 0 < i) :
    q (i+1) * size (S i u) 1 n z ≤ n + q (i+1) := by
  let e (x : ℕ) := Nat.log 2 (2^n * z - 3*x)
  have data {x : ℕ} (hx : x ∈ fiber (S i u) 1 n z) :
      e x < n ∧ 2^n * z = 3*x + 2^(e x) := by
    obtain ⟨_, _, hk, hz⟩ := mem.mp hx
    obtain ⟨j, hj, eq⟩ := one_odd x n hk
    rw [hz] at eq
    have ex : e x = j := by
      unfold e
      rw [eq, Nat.add_sub_cancel_left, Nat.log_pow (by decide)]
    rw [ex]
    exact ⟨hj, eq⟩
  have bound : size (S i u) 1 n z ≤ n / q (i+1) + 1 := by
    apply le_trans _ (card_range _).le
    refine card_le_card_of_injOn (fun x => e x / q (i+1)) ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (data hx).1.le))
    · intro x hx y hy hdiv
      have hxy : x ≡ y [MOD 3^i] := (mem.mp hx).2.1.trans (mem.mp hy).2.1.symm
      have hpow : 2^(e x) ≡ 2^(e y) [MOD 3^(i+1)] := by
        rw [pow_succ']
        apply (hxy.mul_left' 3).add_left_cancel
        rw [← (data hx).2, ← (data hy).2]
      have unit : 2^(e y) % 3 ≠ 0 := by
        intro h
        have h' : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h)
        exact (by decide : ¬ (3 : ℕ) ∣ 2) h'
      obtain ⟨a, _, ha⟩ := Conjectures.Collatz.ReturnUnits (i+1) (2^(e y))
        (Nat.lt_succ_of_lt hi) unit
      have he : e x = e y := (Nat.modEq_iff_eq_of_div_eq hdiv).mp
        (((ha (e x)).mp hpow).trans ((ha (e y)).mp Nat.ModEq.rfl).symm)
      have h := (data hx).2
      rw [he, (data hy).2] at h
      omega
  apply le_trans (Nat.mul_le_mul_left _ bound)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le n _) _

end FourthLift



open Finset
open scoped Classical

namespace FourthLift

/- The summation by parts and binomial summation lemmas are adapted from
   Conjectures.Collatz.GapBoxes. Only the upper estimate is needed here. -/
private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,nsmul_eq_mul,Nat.cast_id]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

private lemma prefix_bound {k : ℕ} (hk : 0 < k) (z m : ℕ) :
    3 * ((Icc 1 m).filter (ok k z)).card ≤ m+3 := by
  let A := (Icc 1 m).filter (ok k z)
  change 3 * A.card ≤ m+3
  by_cases hA : A.Nonempty
  · let b := A.max' hA
    have hb : b ∈ A := max'_mem A hA
    obtain ⟨hb',ha⟩ := mem_filter.mp hb
    have le := (mem_Icc.mp hb').2
    have hz : z % 3 ≠ 0 := by
      intro h
      have he := ha.2.1
      rw [Nat.mul_mod, h, mul_zero] at he
      contradiction
    have eq : (Icc 1 b).filter (ok k z) = A := by
      refine Subset.antisymm (filter_subset_filter _ (Icc_subset_Icc le_rfl le)) ?_
      intro j hj
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩, (mem_filter.mp hj).2⟩
    have rank := (Conjectures.Collatz.GapRank k z A.card hz (card_pos.mpr hA)).2
      b ha (congrArg card eq)
    exact (rank.2 hk).1.trans (Nat.add_le_add_right le _)
  · rw [not_nonempty_iff_eq_empty.mp hA]
    simp

private lemma convolve {k : ℕ} (hk : 0 < k) (z n : ℕ)
    {f : ℕ → ℕ} (hf : Monotone f) :
    3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) ≤ ∑ t ∈ range (n+3), f t := by
  rw [full hf, expand hf, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n 3)))
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have := mem_range.mp hj
  exact (prefix_bound hk z (n-j)).trans (by omega)

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _

/-- Iterate the last-gap decomposition, including the boundary contribution
from the one-visit estimate at each stage. -/
theorem suffix_bound (i u n k z : ℕ) (hk : 0 < k)
    (hbase : ∀ a b : ℕ, q (i+1) * size (S i u) 1 a b ≤ a + q (i+1)) :
    3^(k-1) * q (i+1) * size (S i u) k n z ≤
      Nat.choose (n+3*k) k + q (i+1) * Nat.choose (n+3*k) (k-1) := by
  induction k, hk using Nat.le_induction generalizing n z with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_one_right,
      Nat.choose_zero_right]
    exact (hbase n z).trans (by omega)
  | succ k hk ih =>
    let f (t : ℕ) := (t+3*k).choose k + q (i+1) * (t+3*k).choose (k-1)
    have hf : Monotone f := by
      intro x y hxy
      have h := Nat.add_le_add_right hxy (3*k)
      exact Nat.add_le_add (Nat.choose_le_choose _ h)
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h))
    calc
      _ = 3 * (∑ b ∈ (Icc 1 n).filter (ok k z),
          3^(k-1) * q (i+1) * size (S i u) k (n-b) (D z b)) := by
        rw [tails, ← sum_filter, ← mul_sum,
          show k+1-1 = k-1+1 by omega, pow_succ']
        simp only [mul_assoc]
      _ ≤ 3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun b _ => ih (n-b) (D z b))
      _ ≤ ∑ t ∈ range (n+3), f t := convolve hk z n hf
      _ ≤ _ := by
        unfold f
        rw [sum_add_distrib, ← mul_sum]
        have h := Nat.add_le_add (high_sum k (3*k) (n+3))
          (Nat.mul_le_mul_left (q (i+1)) (high_sum (k-1) (3*k) (n+3)))
        rw [show n+3+3*k = n+3*(k+1) by omega,show k-1+1 = k+1-1 by omega] at h
        exact h

end FourthLift

namespace FourthLift
open Finset
open scoped Classical

private theorem byMiddle {n i j y : ℕ}
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y)
    (P : ℕ → Prop) [DecidablePred P] :
    ((row n y i).filter fun x => P (R n x)).card =
      ∑ z ∈ fiber P j n y, size (fun _ => True) i n z := by
  let A := (row n y i).filter fun x => P (R n x)
  let Z := fiber P j n y
  have inA (x : ℕ) : x ∈ A ↔ x ∈ fiber (fun _ => True) i n (R n x) ∧ R n x ∈ Z := by
    have hd := block n n x
    rw [← two_mul] at hd
    unfold A row Z
    rw [mem_filter,mem_filter,hf,mem,mem,mem,hd.1,hd.2]
    constructor
    · rintro ⟨⟨⟨hx,_,hk,hy⟩,hi⟩,hp⟩
      exact ⟨⟨hx,trivial,hi,rfl⟩,pos hx,hp,by omega,hy⟩
    · rintro ⟨⟨hx,_,hi,_⟩,_,hp,hj,hy⟩
      exact ⟨⟨⟨hx,trivial,by omega,hy⟩,hi⟩,hp⟩
  have maps (x : ℕ) (hx : x ∈ A) : R n x ∈ Z := ((inA x).mp hx).2
  have atZ (z : ℕ) (hz : z ∈ Z) :
      A.filter (fun x => R n x = z) = fiber (fun _ => True) i n z := by
    ext x
    rw [mem_filter, inA]
    constructor
    · rintro ⟨⟨hx,_⟩,rfl⟩
      exact hx
    · intro hx
      have e := (mem.mp hx).2.2.2
      rw [e]
      exact ⟨⟨hx,hz⟩,rfl⟩
  have eq : (∑ z ∈ Z, (A.filter (fun x => R n x = z)).card) = A.card := by
    simpa using sum_fiberwise_of_maps_to (g := R n) maps (fun _ => (1:ℕ))
  exact eq.symm.trans (sum_congr rfl fun z hz => congrArg card (atZ z hz))

private theorem wtSplit {i : ℕ} (hi : 0 < i) (j : ℕ) :
    wt (i+j) = wt i * 3^j := by
  rw [wt,wt,ite_eq_right (by omega : i+j ≠ 0),ite_eq_right hi.ne',q,q,
    show i+j-1 = i-1+j by omega,pow_add, mul_assoc]

theorem rows (n i j y : ℕ) (hy : y % 3 ≠ 0)
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y) :
    low n i * low n j ≤ wt (i+j) * (row n y i).card ∧
      wt (i+j) * (row n y i).card ≤ top n i * top n j := by
  by_cases hi : i = 0
  · subst i
    have e : (row n y 0).card = size (fun _ => True) j n y := by
      have h := byMiddle hf (fun _ => True)
      rw [filter_true] at h
      rw [h]
      calc
        _ = ∑ _z ∈ fiber (fun _ => True) j n y, (1:ℕ) :=
          sum_congr rfl fun z hz => LocalBoxes.allEven _ n z (mem.mp hz).1 trivial
        _ = _ := by simp [size]
    rw [e, zero_add]
    simpa [low,top] using ordinary n j y hy
  have hip := Nat.pos_of_ne_zero hi
  let Z := fiber (fun z => z % 3 ≠ 0) j n y
  have eq : (row n y i).card = ∑ z ∈ Z, size (fun _ => True) i n z := by
    have e := byMiddle hf (fun z => z % 3 ≠ 0)
    have all : (row n y i).filter (fun x => R n x % 3 ≠ 0) = row n y i := by
      refine filter_true_of_mem fun x hx => indiv n x ?_
      rw [(mem_filter.mp hx).2]
      exact hip
    rw [all] at e
    exact e
  have lo : low n i * Z.card ≤ wt i * (row n y i).card := by
    rw [eq,mul_sum]
    have c : low n i * Z.card = ∑ _z ∈ Z, low n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z hz => (ordinary n i z (mem.mp hz).2.1).1
  have up : wt i * (row n y i).card ≤ top n i * Z.card := by
    rw [eq,mul_sum]
    have c : top n i * Z.card = ∑ _z ∈ Z, top n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z hz => (ordinary n i z (mem.mp hz).2.1).2
  obtain ⟨hlo,hup⟩ := restricted n j y hy
  rw [wtSplit hip j]
  constructor
  · calc
      _ ≤ low n i * (3^j * Z.card) := Nat.mul_le_mul_left _ hlo
      _ = 3^j * (low n i * Z.card) := by ring
      _ ≤ 3^j * (wt i * (row n y i).card) := Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  · calc
      _ = 3^j * (wt i * (row n y i).card) := by ring
      _ ≤ 3^j * (top n i * Z.card) := Nat.mul_le_mul_left _ up
      _ = top n i * (3^j * Z.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hup

theorem lift (n i j y u : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y) :
    wt (i+j) * wt i * entries n y i u ≤ top n i *
      (top n j + q (i+1) * (n + 3*j).choose (j-1)) := by
  let Z := fiber (S i u) j n y
  have eq : entries n y i u = ∑ z ∈ Z, size (fun _ => True) i n z := by
    have e : (row n y i).filter (fun x => R n (x % 2^n) = u) =
        (row n y i).filter (fun x => S i u (R n x)) := by
      ext x
      rw [mem_filter,mem_filter]
      refine and_congr_right fun hx => ?_
      rw [label,(mem_filter.mp hx).2]
      rfl
    rw [entries,e]
    exact byMiddle hf (S i u)
  have ub (z : ℕ) : wt i * size (fun _ => True) i n z ≤ top n i := by
    by_cases hz : z % 3 ≠ 0
    · exact (ordinary n i z hz).2
    have em : fiber (fun _ => True) i n z = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨_,_,he,hz'⟩ := mem.mp hx
      exact hz (hz' ▸ indiv n x (he.symm ▸ hi))
    simp [size,em]
  have up : wt i * entries n y i u ≤ top n i * Z.card := by
    rw [eq, mul_sum]
    have c : top n i * Z.card = ∑ _z ∈ Z, top n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z _ => ub z
  have price : wt (i+j) = 3^(j-1) * q (i+1) := by
    rw [wt,ite_eq_right (by omega : i+j ≠ 0),q,q,
      show i+j-1 = i+(j-1) by omega,Nat.add_sub_cancel,pow_add]
    ring
  have hs := suffix_bound i u n j y hj (fun a b => last_bound i u a b hi)
  calc
    _ = wt (i+j) * (wt i * entries n y i u) := mul_assoc _ _ _
    _ ≤ wt (i+j) * (top n i * Z.card) := Nat.mul_le_mul_left _ up
    _ = top n i * (3^(j-1) * q (i+1) * Z.card) := by rw [price]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

end FourthLift

namespace FourthLift
noncomputable def bin (k i : ℕ) := (k.choose i : ℝ)/2^k
noncomputable def gamma : ℝ := (2+Real.sqrt 3)/6
end FourthLift


namespace FourthLift

private theorem span (a b k : ℕ) (hb : 0 < b) (h : 2*k*b ≤ b + 2*k*a) :
    b^k ≤ 2*a^k := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h' : 2*(k:ℝ)*b ≤ b + 2*(k:ℝ)*a := by exact_mod_cast h
  have hl : (1:ℝ)/2 ≤ 1 + (k:ℝ) * ((a:ℝ)/b - 1) := by
    field_simp
    linarith only [h']
  have he : (1:ℝ)/2 ≤ ((a:ℝ)/b)^k :=
    hl.trans (one_add_mul_sub_le_pow (by
      have : 0 ≤ (a:ℝ)/b := by positivity
      linarith) k)
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at he
  exact_mod_cast he

private theorem lowBound {n i a : ℕ} (ha : a + 4*i ≤ n) :
    a^i ≤ i.factorial * low n i := by
  rw [low, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (show a ≤ n-3*i+1-i by omega) i).trans
    (Nat.pow_sub_le_descFactorial _ _)

private theorem topBound {n i b : ℕ} (hb : n + 3*i ≤ b) :
    i.factorial * top n i ≤ b^i := by
  rw [top, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hb _)

private theorem compareNat {n k i j : ℕ} (hij : i+j = k) (hkn : 4*k ≤ n)
    (hspan : (n+3*k)^k ≤ 2*(n-4*k)^k) :
    k.choose i * top (2*n) k ≤ 2^k*2*(low n i * low n j) ∧
    top n i * top n j * 2^k ≤ 2*k.choose i*low (2*n) k := by
  let a := n-4*k
  let b := n+3*k
  have fac : k.choose i * i.factorial * j.factorial = k.factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega)
    rwa [show k-i = j by omega] at he
  have hi : a^i ≤ i.factorial * low n i := lowBound (by unfold a; omega)
  have hj : a^j ≤ j.factorial * low n j := lowBound (by unfold a; omega)
  have hk : (2*a)^k ≤ k.factorial * low (2*n) k := lowBound (by unfold a; omega)
  have ui : i.factorial * top n i ≤ b^i := topBound (by unfold b; omega)
  have uj : j.factorial * top n j ≤ b^j := topBound (by unfold b; omega)
  have uk : k.factorial * top (2*n) k ≤ (2*b)^k := topBound (by unfold b; omega)
  have pos := Nat.mul_pos i.factorial_pos j.factorial_pos
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = k.factorial * top (2*n) k := by rw [← fac]; ring
      _ ≤ (2*b)^k := uk
      _ ≤ 2^k*(2*a^k) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hspan
      _ = 2^k*2*(a^i*a^j) := by rw [← pow_add, hij]; ring
      _ ≤ 2^k*2*((i.factorial*low n i)*(j.factorial*low n j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hj)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 2^k*((i.factorial*top n i)*(j.factorial*top n j)) := by ring
      _ ≤ 2^k*(b^i*b^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ui uj)
      _ = 2^k*b^k := by rw [← pow_add,hij]
      _ ≤ 2^k*(2*a^k) := Nat.mul_le_mul_left _ hspan
      _ = 2*(2*a)^k := by rw [mul_pow]; ring
      _ ≤ 2*(k.factorial*low (2*n) k) := Nat.mul_le_mul_left _ hk
      _ = _ := by rw [← fac]; ring

theorem compareBin {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n) :
    0 < low (2*n) k ∧ ∀ i j : ℕ, i+j = k →
    (bin k i / 2 * top (2*n) k ≤ (low n i:ℝ) * low n j) ∧
    ((top n i:ℝ) * top n j ≤ 2 * bin k i * low (2*n) k) := by
  have hkn : 4*k ≤ n := by nlinarith only [hk,hn]
  have hs : (n+3*k)^k ≤ 2*(n-4*k)^k := by
    apply span _ _ _ (by positivity)
    have he : n-4*k+4*k = n := Nat.sub_add_cancel hkn
    nlinarith only [hn, congrArg (k * ·) he, Nat.zero_le k]
  refine ⟨Nat.choose_pos (by omega : k ≤ 2*n-3*k),?_⟩
  intro i j hij
  obtain ⟨h1,h2⟩ := compareNat hij hkn hs
  constructor
  · rw [bin, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ ((2:ℝ)^k*2)]
    exact_mod_cast h1
  · rw [bin, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h2

theorem smaller {n k j : ℕ} (_hk : 0 < k) (_hn : 100*k^2 ≤ n) (hj : 0 < j) (hle : j ≤ k) :
    ((n+3*j).choose (j-1):ℝ) * n ≤ (top n j:ℝ) * k := by
  have he := Nat.choose_succ_right_eq (n+3*j) (j-1)
  rw [Nat.sub_add_cancel hj] at he
  have h : (n+3*j).choose (j-1)*n ≤ top n j * k := calc
    _ ≤ (n+3*j).choose (j-1)*(n+3*j-(j-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = top n j*j := he.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hle
  exact_mod_cast h

end FourthLift


namespace FourthLift
open Finset

private theorem binEval (k : ℕ) (t : ℝ) :
    (∑ i ∈ range (k+1), bin k i * t^i) = ((t+1)/2)^k := by
  rw [div_pow, add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, bin]
  ring

theorem collisionEstimate (n k : ℕ) (hk : 0 < k) (c : ℕ → ℝ)
    (hc : ∀ i ≤ k, (bin k i / 2)^2 / 3^i ≤ c i ∧
      c i ≤ (bin k i)^2 * (6/(3:ℝ)^i + 12 * ((k:ℝ)/n)) +
        (if i = k then 4*(bin k k)^2 else 0)) :
    gamma^k / (4*((k:ℝ)+1)) ≤ ∑ i ∈ range (k+1), c i ∧
    (∑ i ∈ range (k+1), c i) ≤ 32*(gamma^k + (k:ℝ)/n) := by
  let t := Real.sqrt 3 / 3
  let w := fun i => bin k i * t^i
  have ht : t^2 = 1/3 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hw (i : ℕ) : (w i)^2 = (bin k i)^2 / 3^i := by
    unfold w
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, ht, div_pow, one_pow, mul_one_div]
  have hg : (∑ i ∈ range (k+1), w i)^2 = gamma^k := by
    unfold w
    rw [binEval, ← pow_mul, mul_comm k 2, pow_mul]
    have e : ((t+1)/2)^2 = gamma := by
      unfold gamma t
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [e]
  constructor
  · have hsum : (∑ i ∈ range (k+1), (w i)^2) ≤ 4 * ∑ i ∈ range (k+1), c i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [hw]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).1 (by norm_num : (0:ℝ) ≤ 4))
      exact le_of_eq (by ring)
    have hcs := sum_mul_sq_le_sq_mul_sq (range (k+1)) w (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hg] at hcs
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*((k:ℝ)+1))).mpr
    exact hcs.trans ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring))
  · have hup : (∑ i ∈ range (k+1), (w i)^2) ≤ gamma^k := by
      rw [← hg]
      apply sum_sq_le_sq_sum_of_nonneg
      intro i _
      unfold w bin t
      positivity
    have hlast : (bin k k)^2 ≤ gamma^k := by
      have hzero := single_le_sum (s := range (k+1)) (f := fun i => (w i)^2)
        (fun _ _ => sq_nonneg _) (show 0 ∈ range (k+1) by simp)
      simpa [w, bin] using hzero.trans hup
    have hb : (∑ i ∈ range (k+1), (bin k i)^2) ≤ 1 := by
      have e : (∑ i ∈ range (k+1), bin k i) = 1 := by
        simpa using binEval k 1
      have H := sum_sq_le_sq_sum_of_nonneg (s := range (k+1)) (f := bin k)
        (fun i _ => by unfold bin; positivity)
      rwa [e, one_pow] at H
    have hn : 0 ≤ (k:ℝ)/n := div_nonneg (Nat.cast_le.mpr hk.le) (Nat.cast_nonneg n)
    calc
      _ ≤ ∑ i ∈ range (k+1), (6*(w i)^2 + 12*((k:ℝ)/n)*(bin k i)^2 +
            (if i = k then 4*(bin k k)^2 else 0)) := by
        refine sum_le_sum fun i hi => ?_
        apply (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).2.trans_eq
        rw [hw]
        ring
      _ = 6*(∑ i ∈ range (k+1), (w i)^2) +
          12*((k:ℝ)/n)*(∑ i ∈ range (k+1), (bin k i)^2) + 4*(bin k k)^2 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        simp
      _ ≤ _ := by
        linarith only [hup, hlast, sq_nonneg (bin k k), hn, mul_le_mul_of_nonneg_left hb hn]

end FourthLift


namespace FourthLift

theorem maxEntry {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n)
    (i j : ℕ) (hij : i+j=k) (hi : 0 < i) (hj : 0 < j) (e s : ℕ)
    (hs : low (2*n) k ≤ wt k * s)
    (he : wt k * wt i * e ≤ top n i * (top n j + q (i+1) * (n + 3*j).choose (j-1))) :
    (e:ℝ) ≤ bin k i * (s:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n)) := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have hb : 0 ≤ bin k i := by unfold bin; positivity
  have hw (b : ℕ) (h : 0 < b) : (0:ℝ) < wt b := by
    rw [wt, ite_eq_right h.ne', q]
    positivity
  have hwq : (wt i:ℝ)*3 = 2*(3:ℝ)^i := by
    rw [wt, ite_eq_right hi.ne', q]
    push_cast
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hi]
  have hq : (q (i+1):ℝ) = 2*(3:ℝ)^i := by simp [q]
  have ratio : (wt i:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n)) =
      2*(1 + (q (i+1):ℝ)*((k:ℝ)/n)) := by
    have ht : (wt i:ℝ) * (3/(3:ℝ)^i) = 2 := by
      rw [← mul_div_assoc, hwq, mul_div_cancel_right₀ _ (by positivity)]
    rw [mul_add, ht, hq, ← hwq]
    ring
  have sm : ((n+3*j).choose (j-1):ℝ) ≤ (top n j:ℝ) * ((k:ℝ)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    exact smaller hk hn hj (by omega)
  have bound : (top n i:ℝ) * top n j ≤ 2 * bin k i * ((wt k:ℝ) * s) :=
    ((compareBin hk hn).2 i j hij).2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos (hw k hk) (hw i hi))
  calc
    _ ≤ (top n i:ℝ) * ((top n j:ℝ) + (q (i+1):ℝ) * ((n+3*j).choose (j-1):ℝ)) := by
      exact_mod_cast he
    _ ≤ (top n i:ℝ) * ((top n j:ℝ) + (q (i+1):ℝ)*((top n j:ℝ)*((k:ℝ)/n))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) (q (i+1)))]
    _ = (top n i:ℝ) * top n j * (1 + (q (i+1):ℝ)*((k:ℝ)/n)) := by ring
    _ ≤ 2 * bin k i * ((wt k:ℝ) * s) * (1 + (q (i+1):ℝ)*((k:ℝ)/n)) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = bin k i * (s:ℝ) * wt k * ((wt i:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n))) := by
      rw [ratio]
      ring
    _ = _ := by ring

end FourthLift


namespace FourthLift
open Finset

noncomputable def energy (n y i : ℕ) : ℝ :=
  ∑ u ∈ range (3^i), (entries n y i u:ℝ)^2

private theorem labelRange (n y i : ℕ) :
    ∀ x ∈ row n y i, R n (x % 2^n) ∈ range (3^i) := by
  intro x hx
  rw [mem_range, label, (mem_filter.mp hx).2]
  exact Nat.mod_lt _ (by positivity)

theorem rowSq (n y i : ℕ) :
    ((row n y i).card:ℝ)^2 / 3^i ≤ energy n y i ∧
    ∀ M : ℝ, (∀ u, (entries n y i u:ℝ) ≤ M) → energy n y i ≤ (row n y i).card * M := by
  have L : (∑ u ∈ range (3^i), (entries n y i u:ℝ)) = (row n y i).card := by
    simpa [entries] using (sum_fiberwise_of_maps_to (g := fun x => R n (x % 2^n))
      (labelRange n y i) (fun _ => (1:ℝ)))
  unfold energy
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)^i)).mpr
    have H := sum_mul_sq_le_sq_mul_sq (range (3^i)) (fun u => (entries n y i u:ℝ))
      (fun _ => 1)
    simpa only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, L] using H
  · intro M hM
    rw [← L, sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hM u) (Nat.cast_nonneg _)

theorem splitEnergy (n k y : ℕ) (hk : ∀ x ∈ subjects n y, K (2*n) x = k) :
    ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ) =
      ∑ i ∈ range (k+1), energy n y i := by
  have H : ∀ x ∈ subjects n y, K n x ∈ range (k+1) := by
    intro x hx
    rw [mem_range, ← hk x hx, two_mul, (block n n x).2]
    omega
  rw [natCast_card_filter, sum_product, ← sum_fiberwise_of_maps_to (g := K n) H]
  refine sum_congr rfl fun i _ => ?_
  rw [← row, ← sum_fiberwise_of_maps_to (g := fun x => R n (x % 2^n)) (labelRange n y i), energy]
  refine sum_congr rfl fun u _ => ?_
  rw [pow_two, entries, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hxu⟩ := mem_filter.mp hx
  have hxi := (mem_filter.mp hx).2
  rw [sum_boole]
  congr 2
  ext z
  simp only [row, mem_filter, tag, Prod.mk.injEq, hxi, hxu]
  exact ⟨fun h => ⟨⟨h.1,h.2.1.symm⟩,h.2.2.symm⟩, fun h => ⟨h.1.1,h.1.2.symm,h.2.symm⟩⟩

end FourthLift


namespace FourthLift
open Finset

private theorem divOne {x d : ℕ} (hd : 0 < d) :
    x/d = 1 ↔ d ≤ x ∧ x < 2*d := by
  constructor
  · intro e
    exact ⟨by simpa using (Nat.le_div_iff_mul_le hd).mp (by omega : 1 ≤ x/d),
      (Nat.div_lt_iff_lt_mul hd).mp (by omega : x/d < 2)⟩
  · rintro ⟨h1,h2⟩
    have h : 1 ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using h1)
    have h' := (Nat.div_lt_iff_lt_mul hd).mpr h2
    omega

theorem bandEq (n k y : ℕ) (hl : 3^k < y) (hu : y < 2*3^k) :
    subjects n y = fiber (fun _ => True) k (2*n) y := by
  ext x
  rw [subjects,mem_filter,I,mem_Ico,mem,pow_succ',← divOne (by positivity),
    ← quotient]
  constructor
  · rintro ⟨he,hx⟩
    have xp : 0 < x := lt_of_lt_of_le (by positivity : 0 < 2^(2*n))
      ((divOne (by positivity : 0 < 2^(2*n))).mp (by rw [← quotient]; exact he)).1
    rw [hx] at he
    obtain ⟨l,u⟩ := (divOne (by positivity)).mp he
    refine ⟨xp,trivial,?_,hx⟩
    rcases lt_trichotomy (K (2*n) x) k with h|h|h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hh
      omega
    · exact h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hh
      omega
  · rintro ⟨_,_,e,h⟩
    rw [h,e]
    exact ⟨(divOne (by positivity)).mpr ⟨hl.le,hu⟩,rfl⟩

theorem fractions {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n)
    (i j : ℕ) (hij : i+j=k) (s r : ℕ)
    (hs : low (2*n) k ≤ wt k * s ∧ wt k * s ≤ top (2*n) k)
    (hr : low n i * low n j ≤ wt k * r ∧ wt k * r ≤ top n i * top n j) :
    bin k i / 2 * s ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*bin k i * s := by
  obtain ⟨a,b⟩ := (compareBin hk hn).2 i j hij
  have h1 : (low (2*n) k:ℝ) ≤ wt k * (s:ℝ) := by exact_mod_cast hs.1
  have h2 : (wt k:ℝ)*s ≤ top (2*n) k := by exact_mod_cast hs.2
  have h3 : (low n i:ℝ) * low n j ≤ wt k * (r:ℝ) := by exact_mod_cast hr.1
  have h4 : (wt k:ℝ)*r ≤ (top n i:ℝ) * top n j := by exact_mod_cast hr.2
  have h0 : 0 ≤ bin k i := by unfold bin; positivity
  have hpos : (0:ℝ) < wt k := by rw [wt,ite_eq_right hk.ne',q]; positivity
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (a.trans h3)
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_left_comm (wt k:ℝ) (2*bin k i)]
    exact h4.trans (b.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))

end FourthLift

namespace FourthLift
open Finset

theorem normRow {n k y i : ℕ} (hi : i ≤ k)
    (s : ℝ) (hs : 0 < s)
    (h1 : bin k i / 2 * s ≤ ((row n y i).card:ℝ))
    (h2 : ((row n y i).card:ℝ) ≤ 2*bin k i * s)
    (h3 : 0 < i → i < k → ∀ u, (entries n y i u:ℝ) ≤
        bin k i * s * (3/(3:ℝ)^i + 6*((k:ℝ)/n))) :
    (bin k i/2)^2/3^i ≤ energy n y i/s^2 ∧
    energy n y i/s^2 ≤ (bin k i)^2 * (6/(3:ℝ)^i + 12 * ((k:ℝ)/n)) +
      (if i=k then 4*(bin k k)^2 else 0) := by
  have hb : 0 ≤ bin k i := by unfold bin; positivity
  obtain ⟨hlo,hup⟩ := rowSq n y i
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ hlo
    rw [div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
  have simple (u : ℕ) : (entries n y i u:ℝ) ≤ (row n y i).card := by
    exact_mod_cast (card_filter_le (row n y i) (fun x => R n (x % 2^n) = u))
  have sq : energy n y i/s^2 ≤ 4*(bin k i)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine (hup _ simple).trans ?_
    rw [← sq]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by ring_nf; exact le_rfl)
  by_cases he : i = k
  · rw [ite_eq_left he]
    subst i
    exact sq.trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right he, add_zero]
  by_cases iz : i = 0
  · refine sq.trans ?_
    rw [iz,pow_zero,div_one]
    have hk0 : 0 ≤ (k:ℝ)/n := by positivity
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hup _ (h3 (by omega) (by omega))).trans ?_
  refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤
    bin k i * s * (3/(3:ℝ)^i + 6*((k:ℝ)/n)))).trans (le_of_eq ?_)
  ring

end FourthLift

open FourthLift Finset
theorem Conjectures.Collatz.FourthFibreDecay : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let g : ℝ := (2 + Real.sqrt 3) / 6; ∀ n k y : ℕ, 0 < k → 100 * k ^ 2 ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 0 < S.card ∧ g ^ k / (4 * ((k : ℝ) + 1)) ≤ (E : ℝ) / (S.card : ℝ) ^ 2 ∧ (E : ℝ) / (S.card : ℝ) ^ 2 ≤ 32 * (g ^ k + (k : ℝ) / (n : ℝ)))) := by
  classical
  dsimp only
  intro n k y hk hn hl hu hy
  have hf := bandEq n k y hl hu
  let s := (subjects n y).card
  have hs : low (2*n) k ≤ wt k * s ∧ wt k * s ≤ top (2*n) k := by
    unfold s
    rw [hf]
    exact ordinary _ _ _ hy
  have hpos : 0 < s := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (compareBin hk hn).1 hs.1)
  let c := fun i => energy n y i / (s:ℝ)^2
  have hc (i : ℕ) (hi : i ≤ k) :
      (bin k i / 2)^2 / 3^i ≤ c i ∧ c i ≤ (bin k i)^2 * (6/(3:ℝ)^i + 12 * ((k:ℝ)/n)) +
        (if i = k then 4*(bin k k)^2 else 0) := by
    let j := k-i
    have e : i+j = k := Nat.add_sub_of_le hi
    have hf' : subjects n y = fiber (fun _ => True) (i+j) (2*n) y := by rw [e]; exact hf
    have hrow := rows n i j y hy hf'
    rw [e] at hrow
    obtain ⟨a,b⟩ := fractions hk hn i j e s _ hs hrow
    refine normRow hi s (by positivity) a b ?_
    intro hi' hlt u
    have hj : 0 < j := by omega
    have h := lift n i j y u hi' hj hf'
    rw [e] at h
    exact maxEntry hk hn i j e hi' hj _ _ hs.1 h
  have hK (x : ℕ) (hx : x ∈ subjects n y) : K (2*n) x = k := by
    rw [hf] at hx
    exact (mem.mp hx).2.2.1
  have he : (∑ i ∈ range (k+1), c i) =
      ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ) /
      (s:ℝ)^2 := by
    rw [splitEnergy n k y hK, div_eq_mul_inv, sum_mul]
    simp only [c,div_eq_mul_inv]
  have v := collisionEstimate n k hk c hc
  rw [he] at v
  exact ⟨hpos,v⟩
