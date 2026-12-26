import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.Collatz.GapRank
import Mathlib.Data.Nat.Choose.Sum

namespace Branch26
open Finset
def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def X (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def O (n x : ℕ) := (range n).filter fun i => X i x % 2 = 1
def W (n x : ℕ) := (O n x).card
def F (s l z : ℕ) := ((Finset.Icc 1 (2^l*z)).filter fun x => X l x = z ∧ W l x = s).card
def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i a => if X i x % 2 = 1 then 3*a+2^i else a) n
def suffix (n x t : ℕ) := (O n x).filter fun i => t ≤ i
def window (M b n : ℕ) := (range n).filter fun i => 2^i ≤ M ∧ M < 8^b * 2^i

theorem xs (n x : ℕ) : X (n+1) x = T (X n x) := rfl
theorem rs (n x : ℕ) : R (n+1) x =
    if X n x % 2 = 1 then 3*R n x+2^n else R n x := rfl
theorem os (n x : ℕ) : O (n+1) x =
    if X n x % 2 = 1 then insert n (O n x) else O n x := by
  rw [O, range_add_one, filter_insert, O]
theorem ws (n x : ℕ) : W (n+1) x =
    if X n x % 2 = 1 then W n x+1 else W n x := by
  rw [W, os, W]
  split
  · rw [card_insert_of_notMem (by simp [O])]
  · rfl
theorem rz (x : ℕ) : R 0 x = 0 := rfl
theorem xz (x : ℕ) : X 0 x = x := rfl
theorem oz (x : ℕ) : O 0 x = ∅ := by simp [O]
theorem wz (x : ℕ) : W 0 x = 0 := by simp [W,O]
end Branch26

namespace Branch26
open Finset

theorem termLe {n x i : ℕ} (hi : i ∈ O n x) : 2^i ≤ R n x := by
  induction n with
  | zero => simp [O] at hi
  | succ n ih =>
    rw [os] at hi
    rw [rs]
    split
    next h =>
      rw [ite_eq_left h] at hi
      rcases mem_insert.mp hi with e|e
      · subst i; omega
      · exact (ih e).trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (by decide)))
    next h =>
      rw [ite_eq_right h] at hi
      exact ih hi

theorem affine (n x : ℕ) : 2^n * X n x = 3^(W n x)*x + R n x := by
  induction n with
  | zero => simp [xz, wz, rz]
  | succ n ih =>
    rw [pow_succ,mul_assoc,xs,ws,rs]
    split
    next h =>
      have eq : 2 * T (X n x) = 3*X n x + 1 := by unfold T; split <;> omega
      rw [eq,pow_succ]
      calc
        _ = 3*(2^n*X n x)+2^n := by ring
        _ = _ := by rw [ih]; ring
    next h =>
      have eq : 2 * T (X n x) = X n x := by unfold T; split <;> omega
      rwa [eq]

end Branch26

namespace Branch26
open Finset

private theorem remLt (n x : ℕ) : R n x < 3^(W n x)*2^n := by
  induction n with
  | zero => simp [rz, wz]
  | succ n ih =>
    have h := Nat.le_mul_of_pos_left (2^n) (show 0 < 3^(W n x) by positivity)
    rw [rs, ws]
    split
    · rw [show 3^(W n x+1)*2^(n+1) = 6*(3^(W n x)*2^n) by ring]
      omega
    · rw [show 3^(W n x)*2^(n+1) = 2*(3^(W n x)*2^n) by ring]
      omega

theorem weight {n x k : ℕ} (hx : x ∈ Ico (2^n) (2^(n+1)))
    (lo : 3^k < X n x) (hi : X n x < 2*3^k) : W n x = k := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hx
  have hp : 0 < 2^n := by positivity
  have lower : 3^(W n x) ≤ X n x := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [affine, Nat.mul_comm (2^n)]
    exact (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
  have upper : X n x < 3^(W n x+1) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hu (show 0 < 3^(W n x) by positivity)
    have hr := remLt n x
    have hb : 2^n * X n x < 2^n * 3^(W n x+1) := by
      rw [affine, show 2^n * 3^(W n x+1) = 3^(W n x)*2^(n+1) + 3^(W n x)*2^n by ring]
      omega
    exact Nat.lt_of_mul_lt_mul_left hb
  apply Nat.le_antisymm
  · by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ W n x by omega)
    rw [pow_succ] at he
    omega
  · by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0 < 3) (show W n x+1 ≤ k by omega)
    omega

end Branch26


namespace Branch26
open Finset

theorem dec {n x t : ℕ} (ht : t ∈ O n x) :
    0 < (suffix n x t).card ∧ W t x + (suffix n x t).card = W n x ∧ t < n := by
  have htn := mem_range.mp (mem_filter.mp ht).1
  have low : O t x = (O n x).filter (fun i => ¬ t ≤ i) := by
    ext i
    simp only [O, mem_filter, mem_range]
    omega
  refine ⟨card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, le_rfl⟩⟩, ?_, htn⟩
  rw [W, W, low, suffix, Nat.add_comm]
  exact card_filter_add_card_filter_not _

private theorem undo {x y t n : ℕ} (ht : t ≤ n)
    (par : ∀ i : ℕ, t ≤ i → i < n → (X i x % 2 = 1 ↔ X i y % 2 = 1))
    (hz : X n x = X n y) : X t x = X t y := by
  induction n with
  | zero => rwa [Nat.eq_zero_of_le_zero ht]
  | succ n ih =>
    by_cases e : t = n+1
    · rwa [e]
    have htn : t ≤ n := by omega
    refine ih htn (fun i hi hj => par i hi (by omega)) ?_
    have hh := par n htn (by omega)
    rw [xs, xs, T, T] at hz
    split at hz <;> split at hz <;> omega

theorem freeze {n x y t u : ℕ} (ht : t ∈ O n x) (hu : u ∈ O n y)
    (he : suffix n x t = suffix n y u) (hz : X n x = X n y) :
    t = u ∧ X t x = X u y := by
  have h1 : t ∈ suffix n x t := mem_filter.mpr ⟨ht, le_rfl⟩
  have h2 : u ∈ suffix n y u := mem_filter.mpr ⟨hu, le_rfl⟩
  rw [he] at h1
  rw [← he] at h2
  have eq := le_antisymm (mem_filter.mp h2).2 (mem_filter.mp h1).2
  subst u
  refine ⟨rfl, undo (mem_range.mp (mem_filter.mp ht).1).le ?_ hz⟩
  intro i hti hin
  have hh : i ∈ suffix n x t ↔ i ∈ suffix n y t := by rw [he]
  simpa only [suffix, O, mem_filter, mem_range, hin, hti, true_and, and_true] using hh

theorem oddUnit {n x : ℕ} (ho : 0 < W n x) : X n x % 3 ≠ 0 := by
  induction n with
  | zero => rw [wz] at ho; omega
  | succ t ih =>
    rw [ws] at ho
    rw [xs, T]
    split
    · next he =>
      have hne : X t x % 2 ≠ 1 := by omega
      rw [ite_eq_right hne] at ho
      have := ih ho
      omega
    · omega

end Branch26


namespace Branch26
open Finset

def Fits (n j a m z : ℕ) (x : ℕ) := 0 < x ∧ a ≤ x ∧ x < a+2^m ∧ X n x = z ∧ W n x = j

end Branch26

namespace Branch26
open Finset

private theorem topRem {n x t : ℕ} (hm : ∀ i ∈ O n x, i ≤ t) :
    R n x < 3^(W n x) * 2^(t+1) := by
  induction n with
  | zero => simp [rz, wz]
  | succ n ih =>
    by_cases hn : n ≤ t
    · exact (remLt (n+1) x).trans_le (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have he : X n x % 2 ≠ 1 := by
      intro e
      exact hn (hm n (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),e⟩))
    rw [os, ite_eq_right he] at hm
    rw [rs, ws, ite_eq_right he, ite_eq_right he]
    exact ih hm

theorem tops {n j k m a z : ℕ} (hj : j ≤ k) (hk : 0 < k) (S : Finset ℕ)
    (hs : ∀ x ∈ S, a ≤ x ∧ x < a+2^m ∧ X n x = z ∧ W n x = j ∧
      ∃ i ∈ O n x, m+2*k ≤ i) :
    ∃ U : Finset ℕ, U.card ≤ 2*k+1 ∧ ∀ x ∈ S, ∃ t ∈ U, t ∈ O n x ∧ suffix n x t = {t} := by
  let U := (range n).filter fun t => ∃ x ∈ S, t ∈ O n x ∧ ∀ i ∈ O n x, i ≤ t
  refine ⟨U,?_,?_⟩
  · by_cases hu : U.Nonempty
    · let v := U.min' hu
      have hv : v ∈ U := min'_mem _ _
      obtain ⟨x,hx,_,hmax⟩ := (mem_filter.mp hv).2
      obtain ⟨_,hxhi,xe,xw,i,hi,hbig⟩ := hs x hx
      have hbound : m+2*k ≤ v := hbig.trans (hmax i hi)
      have h3 : 3^j < 2^(2*k) := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans_lt
          (Nat.pow_lt_pow_left (by decide : 3 < 2^2) hk.ne')
      have hcoeff : 2*3^j + 1 ≤ 2^(2*k+1) := by rw [pow_succ]; omega
      have hdelta : 3^j * 2^m ≤ 2^v := by
        refine (Nat.mul_le_mul_right _ h3.le).trans ?_
        rw [← pow_add, Nat.add_comm]
        exact Nat.pow_le_pow_right (by decide) hbound
      have hxR := topRem hmax
      rw [xw] at hxR
      have hb : R n x + 3^j * 2^m < 2^(2*k+1+v) := by
        calc
          _ < 3^j * 2^(v+1) + 2^v := by omega
          _ = (2*3^j+1)*2^v := by ring
          _ ≤ 2^(2*k+1) * 2^v := Nat.mul_le_mul_right _ hcoeff
          _ = _ := (pow_add _ _ _).symm
      have sub : U ⊆ Ico v (2*k+1+v) := by
        intro t ht
        obtain ⟨y,hy,hty,_⟩ := (mem_filter.mp ht).2
        obtain ⟨hylo,_,ye,yw,_⟩ := hs y hy
        have ax := affine n x
        have ay := affine n y
        rw [xe,xw] at ax
        rw [ye,yw] at ay
        have c := Nat.mul_lt_mul_of_pos_left (show x < y+2^m by omega)
          (show 0 < 3^j by positivity)
        rw [Nat.mul_add] at c
        have comp : R n y < R n x + 3^j * 2^m := by omega
        have bound := (termLe hty).trans_lt (comp.trans hb)
        refine mem_Ico.mpr ⟨min'_le U t ht, ?_⟩
        by_contra! he
        exact bound.not_ge (Nat.pow_le_pow_right (by decide) he)
      simpa only [Nat.card_Ico, Nat.add_sub_cancel] using card_le_card sub
    · simp [not_nonempty_iff_eq_empty.mp hu]
  · intro x hx
    obtain ⟨_,_,_,_,i,hi,_⟩ := hs x hx
    let t := (O n x).max' ⟨i,hi⟩
    have ht : t ∈ O n x := max'_mem _ _
    have hm (j : ℕ) (hj : j ∈ O n x) : j ≤ t := le_max' _ _ hj
    refine ⟨t,mem_filter.mpr ⟨(mem_filter.mp ht).1,x,hx,ht,hm⟩,ht,?_⟩
    ext j
    rw [suffix, mem_filter, mem_singleton]
    exact ⟨fun h => Nat.le_antisymm (hm j h.1) h.2, by rintro rfl; exact ⟨ht,le_rfl⟩⟩

end Branch26



namespace Branch26
open Finset

/- Upper-bound adaptations of the last-odd-step recursion (Backward.tails) and
the summation-by-parts argument (GapCount.sandwich, rank_bound, high_sum) in
Goldbach Proofs. Here F puts the endpoint constraint before the odd count.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/GapLast.lean
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/GapBoxes.lean
The rank estimate is invoked directly from
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/GapRank.lean
-/

private abbrev legalGap (k z b : ℕ) :=
  0 < b ∧ 2^b*z % 3 = 1 ∧ (k = 0 ∨ 2^b*z % 9 ≠ 1)

private def backGap (z b : ℕ) := (2^b*z-1)/3
private def widthGap (k : ℕ) := if k = 0 then 2 else 3
private def gapPrice (k : ℕ) := if k = 0 then 1 else 2*3^(k-1)

private theorem endUnit {n x : ℕ} (ho : 0 < W n x) : X n x % 3 ≠ 0 := by
  induction n with
  | zero => rw [wz] at ho; omega
  | succ n ih =>
    rw [ws] at ho
    rw [xs, T]
    split
    · next he =>
      rw [ite_eq_right (show X n x % 2 ≠ 1 by omega)] at ho
      have := ih ho
      omega
    · omega

private def endSet (k n z : ℕ) :=
  (Icc 1 (2^n*z)).filter fun x => X n x = z ∧ W n x = k

private theorem endMem {k n z x : ℕ} :
    x ∈ endSet k n z ↔ 0 < x ∧ X n x = z ∧ W n x = k := by
  rw [endSet, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hx, rfl, hk⟩
    have h : x ≤ 2^n * X n x := by
      rw [affine]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
    exact ⟨⟨hx, h⟩, rfl, hk⟩

private theorem emptyOdds (n z : ℕ) : F 0 n z ≤ 1 := by
  have he (x : ℕ) (hx : W n x = 0) : x = 2^n * X n x := by
    induction n with
    | zero => simp [xz]
    | succ n ih =>
      rw [ws] at hx
      split at hx
      · omega
      · next h =>
        have hs : 2*X (n+1) x = X n x := by
          rw [xs, T, ite_eq_left (show X n x % 2 = 0 by omega)]
          omega
        rw [pow_succ, Nat.mul_assoc, hs]
        exact ih hx
  change (endSet 0 n z).card ≤ 1
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_, h1, h2⟩ := endMem.mp hx
  obtain ⟨_, h3, h4⟩ := endMem.mp hy
  exact (he x h2).trans ((congrArg (fun a => 2^n * a) (h1.trans h3.symm)).trans (he y h4).symm)

private theorem splitEnd (k n z : ℕ) :
    F (k+1) (n+1) z ≤
      (if legalGap k z 1 then F k n (backGap z 1) else 0) + F (k+1) n (2*z) := by
  let L := if legalGap k z 1 then endSet k n (backGap z 1) else ∅
  have sub : endSet (k+1) (n+1) z ⊆ L ∪ endSet (k+1) n (2*z) := by
    intro x hx
    obtain ⟨hx, hxz, hxk⟩ := endMem.mp hx
    rw [xs, T] at hxz
    rw [ws] at hxk
    rw [mem_union]
    by_cases e : X n x % 2 = 1
    · rw [ite_eq_left e] at hxk
      rw [ite_eq_right (show X n x % 2 ≠ 0 by omega)] at hxz
      have hm : legalGap k z 1 := by
        simp only [legalGap, pow_one]
        have := @endUnit n x
        omega
      left
      rw [show L = endSet k n (backGap z 1) from ite_eq_left hm, endMem]
      simp only [backGap, pow_one]
      exact ⟨hx, by omega, by omega⟩
    · rw [ite_eq_right e] at hxk
      rw [ite_eq_left (show X n x % 2 = 0 by omega)] at hxz
      exact Or.inr (endMem.mpr ⟨hx, by omega, hxk⟩)
  have lim := (card_le_card sub).trans (card_union_le _ _)
  change (endSet (k+1) (n+1) z).card ≤
    (if legalGap k z 1 then (endSet k n (backGap z 1)).card else 0) +
      (endSet (k+1) n (2*z)).card
  unfold L at lim
  split
  · next ht => rw [ite_eq_left ht] at lim; exact lim
  · next ht => rw [ite_eq_right ht, card_empty] at lim; exact lim

private theorem tailsUpper (k n z : ℕ) :
    F (k+1) n z ≤ ∑ b ∈ Icc 1 n, if legalGap k z b then F k (n-b) (backGap z b) else 0 := by
  induction n generalizing z with
  | zero => simp [F, wz]
  | succ n ih =>
    rw [show Icc 1 (n+1) = insert 1 ((Icc 1 n).image (fun b => b+1)) by
      ext b
      simp only [mem_Icc, mem_insert, mem_image]
      constructor
      · rintro ⟨h,h'⟩
        by_cases e : b = 1
        · exact .inl e
        · exact .inr ⟨b-1,by omega,by omega⟩
      · rintro (rfl|⟨a,ha,rfl⟩) <;> omega,
      sum_insert (by simp), Nat.add_sub_cancel, sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    have tail : (∑ b ∈ Icc 1 n, if legalGap k z (b+1) then F k (n+1-(b+1)) (backGap z (b+1)) else 0) =
        ∑ b ∈ Icc 1 n, if legalGap k (2*z) b then F k (n-b) (backGap (2*z) b) else 0 := by
      refine sum_congr rfl fun b hb => ?_
      have : 0 < b := (mem_Icc.mp hb).1
      simp [legalGap, backGap, pow_succ, mul_assoc, this]
    rw [tail]
    have hs := splitEnd k n z
    have hi := ih (2*z)
    omega

private def incGap (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private theorem expandGap {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ i ∈ range n, ((Icc 1 (n-i)).filter P).card * incGap f i := by
  have pieces (m : ℕ) : ∑ i ∈ range (m+1), incGap f i = f m := by
    induction m with
    | zero => simp [incGap]
    | succ m ih => rw [sum_range_succ, ih, incGap, Nat.add_sub_of_le (hf (Nat.le_succ _))]
  have h (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ i ∈ range n, if b ≤ n-i then incGap f i else 0 := by
    obtain ⟨hb1, hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter, show (range n).filter (fun i => b ≤ n-i) = range (n-b+1) by
      ext i; simp; omega, pieces]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-i) =
      (Icc 1 (n-i)).filter P by
        ext b
        simp only [mem_filter, mem_Icc]
        grind, sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem rankUpper (k z : ℕ) (hz : z % 3 ≠ 0) (m : ℕ) :
    widthGap k * ((Icc 1 m).filter (legalGap k z)).card ≤ m + 3 := by
  let S (u : ℕ) := (Icc 1 u).filter (legalGap k z)
  let r := (S m).card
  change widthGap k * r ≤ m + 3
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨ex, bd⟩ := Conjectures.Collatz.GapRank k z r hz (Nat.pos_of_ne_zero hr)
  obtain ⟨b, ⟨ab, rb⟩, _⟩ := ex
  have le : b ≤ m := by
    by_contra! lt
    have sub : S m ⊆ S b := filter_subset_filter _ (Icc_subset_Icc le_rfl lt.le)
    have same : S m = S b := eq_of_subset_of_card_le sub rb.le
    have hmem : b ∈ S m := same.symm ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨ab.1,le_rfl⟩,ab⟩
    exact lt.not_ge (mem_Icc.mp (mem_filter.mp hmem).1).2
  obtain ⟨h, h'⟩ := bd b ab rb
  unfold widthGap
  split <;> omega

private theorem sandwichUpper {f : ℕ → ℕ} (hf : Monotone f) (k n z : ℕ) (hz : z % 3 ≠ 0) :
    widthGap k * (∑ b ∈ (Icc 1 n).filter (legalGap k z), f (n-b)) ≤ ∑ i ∈ range (n+3), f i := by
  have full (m : ℕ) : ∑ i ∈ range m, f i = ∑ i ∈ range m, (m-i)*incGap f i := by
    have e := expandGap hf (fun _ => True) m
    simp only [filter_true, Nat.card_Icc, Nat.add_sub_cancel] at e
    rw [← e]
    refine sum_bij' (fun i _ => m-i) (fun i _ => m-i) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega
  rw [full, expandGap hf, mul_sum]
  simp_rw [← mul_assoc]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n 3)))
  refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
  have := mem_range.mp hi
  exact (rankUpper k z hz (n-i)).trans (by omega)

private theorem chooseGap (k a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose k ≤ (n+a).choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    change _ ≤ (n+a).choose k + (n+a).choose (k+1)
    omega

private theorem boxAux (j l z : ℕ) (hz : j = 0 ∨ z % 3 ≠ 0) :
    gapPrice j * F j l z ≤ Nat.choose (l+3*j) j := by
  induction j generalizing l z with
  | zero => simpa [gapPrice] using emptyOdds l z
  | succ k ih =>
    have hu := hz.resolve_left (by omega)
    have price : gapPrice (k+1) = widthGap k * gapPrice k := by
      cases k with
      | zero => rfl
      | succ k => simp [gapPrice,widthGap,pow_succ]; ring
    have back (b : ℕ) (hb : b ∈ (Icc 1 l).filter (legalGap k z)) :
        gapPrice k * F k (l-b) (backGap z b) ≤ (l-b+3*k).choose k := by
      apply ih
      obtain ⟨_, hh, hm⟩ := (mem_filter.mp hb).2
      unfold backGap
      omega
    have step := tailsUpper k l z
    rw [← sum_filter] at step
    have upper := sandwichUpper (f := fun i => (i+3*k).choose k)
      (fun _ _ h => Nat.choose_le_choose _ (by omega)) k l z hu
    rw [price, mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)).trans ?_
    rw [mul_sum _ _ (gapPrice k)]
    refine (Nat.mul_le_mul_left _ (sum_le_sum back)).trans (upper.trans ?_)
    rw [show l+3*(k+1) = l+3+3*k by omega]
    exact chooseGap k (3*k) (l+3)

theorem box (j l z : ℕ) (hz : z % 3 ≠ 0) :
    (if j = 0 then 1 else 2*3^(j-1)) * F j l z ≤ Nat.choose (l+3*j) j :=
  boxAux j l z (Or.inr hz)

end Branch26


namespace Branch26
open Finset

private theorem trimEven {n u x : ℕ} (hu : u ≤ n) (ht : ∀ i ∈ O n x, i < u) :
    X u x = 2^(n-u) * X n x ∧ W u x = W n x := by
  induction n with
  | zero =>
    have h : u = 0 := by omega
    simp [h]
  | succ n ih =>
    by_cases e : u = n+1
    · simp [e]
    have hn : u ≤ n := by omega
    have he : X n x % 2 ≠ 1 := by
      intro odd
      have h := ht n (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),odd⟩)
      omega
    have hstep : 2 * X (n+1) x = X n x := by rw [xs,T]; split <;> omega
    rw [os, ite_eq_right he] at ht
    rw [ws, ite_eq_right he, show n+1-u = n-u+1 by omega, pow_succ, mul_assoc, hstep]
    exact ih hn ht

private theorem doubleInput (t x : ℕ) :
    X (t+1) (2*x) = X t x ∧ W (t+1) (2*x) = W t x := by
  induction t with
  | zero =>
    rw [xs, ws, xz, xz, wz, wz, T]
    simp
  | succ t ih =>
    rw [xs (t+1), xs t x, ws (t+1), ws t x, ih.1, ih.2]
    exact ⟨rfl,rfl⟩

private theorem padEven (u h x : ℕ) :
    X (u+h) (2^h*x) = X u x ∧ W (u+h) (2^h*x) = W u x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc]
    obtain ⟨a,b⟩ := doubleInput (u+h) (2^h*x)
    rw [a,b]
    exact ih

private theorem unitShift (a z : ℕ) (hz : z % 3 ≠ 0) : (2^a*z) % 3 ≠ 0 := by
  induction a with
  | zero => simpa using hz
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    omega

def factor (j : ℕ) := if j = 0 then 1 else 2*3^(j-1)
theorem near {n j l z : ℕ} (hz : 0 < j → z % 3 ≠ 0) (S : Finset ℕ)
    (hs : ∀ x ∈ S, 0 < x ∧ X n x = z ∧ W n x = j ∧ ∀ i ∈ O n x, i < l) :
    factor j * S.card ≤ Nat.choose (l+3*j) j := by
  by_cases e : j = 0
  · subst j
    have point (x : ℕ) (hx : x ∈ S) : x = 2^n*z := by
      obtain ⟨_,xe,xw,_⟩ := hs x hx
      have hO : O n x = ∅ := card_eq_zero.mp xw
      have ht := (trimEven (x := x) (Nat.zero_le n) (by simp [hO])).1
      simpa only [xz, Nat.sub_zero, xe] using ht
    have bound : S.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      (point x hx).trans (point y hy).symm
    simpa [factor] using bound
  let u := min n l
  have un : u ≤ n := min_le_left _ _
  have ul : u ≤ l := min_le_right _ _
  refine le_trans (Nat.mul_le_mul_left _ ?_) (box j l (2^(n-u)*z)
    (unitShift _ z (hz (Nat.pos_of_ne_zero e))))
  have inj : Function.Injective (fun x : ℕ => 2^(l-u)*x) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity) he
  rw [← card_image_of_injective S inj, F]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨xp,xe,xw,xr⟩ := hs x hx
  obtain ⟨xt,wt⟩ := trimEven (x := x) un (fun i hi => lt_min (mem_range.mp (mem_filter.mp hi).1) (xr i hi))
  obtain ⟨xs',ws'⟩ := padEven u (l-u) x
  rw [Nat.add_sub_of_le ul, xt, xe] at xs'
  rw [Nat.add_sub_of_le ul, wt, xw] at ws'
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,xs',ws'⟩
  · exact Nat.mul_pos (by positivity) xp
  · rw [← xs', affine]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)

end Branch26


namespace Branch26
open Finset

def price (m k j : ℕ) :=
  ∑ r ∈ range (j+1), (3*(2*k+1))^r * Nat.choose (m+5*k) (j-r)

theorem priceSucc (m k j : ℕ) :
    price m k (j+1) = Nat.choose (m+5*k) (j+1) + 3*(2*k+1)*price m k j := by
  rw [price,sum_range_succ',price,mul_sum,add_comm]
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_add_right]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [pow_succ',mul_assoc]

theorem facSucc (j : ℕ) : factor (j+1) ≤ 3 * factor j := by
  cases j with
  | zero => decide
  | succ j =>
    simp only [factor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [pow_succ]
    omega

theorem high {m k a j n z : ℕ} (hj : j+1 ≤ k) (S : Finset ℕ)
    (hs : ∀ x ∈ S, Fits n (j+1) a m z x ∧ ∃ i ∈ O n x, m+2*k ≤ i)
    (ih : ∀ n z : ℕ, (0 < j → z % 3 ≠ 0) → ∀ U : Finset ℕ,
      (∀ x ∈ U, Fits n j a m z x) → factor j * U.card ≤ price m k j) :
    factor (j+1) * S.card ≤ 3*(2*k+1)*price m k j := by
  classical
  obtain ⟨U,hU,h⟩ := tops hj (by omega) S (n := n) (m := m) (z := z) (a := a) (by
    intro x hx
    obtain ⟨⟨_,h1,h2,h3,h4⟩,h5⟩ := hs x hx
    exact ⟨h1,h2,h3,h4,h5⟩)
  choose! t ht ho hlast using h
  have sum : factor j * S.card ≤ (2*k+1)*price m k j := by
    have e : (∑ p ∈ U, (S.filter fun x => t x = p).card) = S.card := by
      simpa using (sum_fiberwise_of_maps_to (g := t) ht (fun _ => (1 : ℕ)))
    rw [← e, mul_sum]
    calc
      _ ≤ ∑ _p ∈ U, price m k j := by
        apply sum_le_sum
        intro p _
        let D := S.filter fun x => t x = p
        by_cases hne : D.Nonempty
        · obtain ⟨x,hx⟩ := hne
          obtain ⟨hxs,hxp⟩ := mem_filter.mp hx
          have aux (y : ℕ) (hy : y ∈ S) (et : t y = p) :
              p ∈ O n y ∧ suffix n y p = {p} ∧ W p y = j := by
            have ha := ho y hy
            have hb := hlast y hy
            rw [et] at ha hb
            have d := (dec ha).2.1
            rw [hb,card_singleton,(hs y hy).1.2.2.2.2] at d
            exact ⟨ha,hb,by omega⟩
          obtain ⟨hp,hq,hw⟩ := aux x hxs hxp
          refine ih p (X p x) (fun hj' => oddUnit (hw.symm ▸ hj')) D ?_
          intro y hy
          obtain ⟨hys,hyp⟩ := mem_filter.mp hy
          obtain ⟨hy1,hy2,hy3⟩ := aux y hys hyp
          obtain ⟨⟨py,ay,ya,ey,_⟩,_⟩ := hs y hys
          have eq := (freeze hy1 hp (hy2.trans hq.symm)
            (ey.trans (hs x hxs).1.2.2.2.1.symm)).2
          exact ⟨py,ay,ya,eq,hy3⟩
        · change factor j * D.card ≤ _
          rw [not_nonempty_iff_eq_empty.mp hne,card_empty,mul_zero]
          exact Nat.zero_le _
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hU
  refine (Nat.mul_le_mul_right _ (facSucc j)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left _ sum

theorem suffixCount (m k a j : ℕ) (hj : j ≤ k) :
    ∀ n z : ℕ, (0 < j → z % 3 ≠ 0) → ∀ S : Finset ℕ,
      (∀ x ∈ S, Fits n j a m z x) → factor j * S.card ≤ price m k j := by
  induction j with
  | zero =>
    intro n z hz S hs
    have h := near (n := n) (l := m+2*k) hz S (by
      intro x hx
      obtain ⟨xp,_,_,he,hw⟩ := hs x hx
      have e : O n x = ∅ := card_eq_zero.mp hw
      exact ⟨xp,he,hw,by simp [e]⟩)
    simpa [price] using h
  | succ j ih =>
    intro n z hz S hs
    classical
    let late (x : ℕ) := ∃ i ∈ O n x, m+2*k ≤ i
    have hd := high (m := m) (a := a) (n := n) (z := z) hj (S.filter late) (by
      intro x hx
      exact ⟨hs _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩) (ih (by omega))
    have ha := near (n := n) (l := m+2*k) hz (S.filter fun x => ¬ late x) (by
      intro x hx
      obtain ⟨hxs,hx'⟩ := mem_filter.mp hx
      obtain ⟨xp,_,_,he,hw⟩ := hs x hxs
      exact ⟨xp,he,hw,fun i hi => lt_of_not_ge fun h => hx' ⟨i,hi,h⟩⟩)
    have c : (S.filter late).card + (S.filter fun x => ¬ late x).card = S.card :=
      card_filter_add_card_filter_not late
    rw [priceSucc,← c,mul_add,add_comm]
    exact Nat.add_le_add (ha.trans (Nat.choose_le_choose _ (by omega))) hd

end Branch26

open Branch26 Finset
theorem Conjectures.Collatz.InverseSuffixCount : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k n m a y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → q k * ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y)).card ≤ (Finset.range (k + 1)).sum (fun r => (3 * (2 * k + 1)) ^ r * Nat.choose (m + 5 * k) (k - r)))) := by
  classical
  dsimp only
  intro k n m a y hk hylo hyhi hz
  let S := (Ico (2^n) (2^(n+1))).filter (fun x => a ≤ x ∧ x < a+2^m ∧ X n x = y)
  have hs (x : ℕ) (hx : x ∈ S) : Fits n k a m y x := by
    obtain ⟨hi,ha,hb,he⟩ := mem_filter.mp hx
    have hw := weight hi (he.symm ▸ hylo : 3^k < X n x) (he.symm ▸ hyhi)
    exact ⟨lt_of_lt_of_le (by positivity) (mem_Ico.mp hi).1,ha,hb,he,hw⟩
  have h := suffixCount m k a k le_rfl n y (fun _ => hz) S hs
  rw [factor,ite_eq_right hk.ne'] at h
  exact h
