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

def cost (A : ℕ → ℕ) (j : ℕ) := ∑ r ∈ range (j+1), 16^r * A (j-r)
def branches (A : ℕ → ℕ) (j : ℕ) := ∑ r ∈ range j, 8^(r+1) * cost A (j-(r+1))

theorem costSucc (A : ℕ → ℕ) (j : ℕ) : cost A (j+1) = A (j+1) + 16 * cost A j := by
  rw [cost, sum_range_succ', cost, mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pow_succ', mul_assoc]

theorem branchSucc (A : ℕ → ℕ) (j : ℕ) :
    branches A (j+1) = 8 * cost A j + 8 * branches A j := by
  rw [branches, sum_range_succ', branches, mul_sum]
  simp only [Nat.add_sub_add_right, zero_add, pow_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pow_succ' _ (i+1),mul_assoc]

theorem weak (A : ℕ → ℕ) (j : ℕ) : A j + branches A j ≤ cost A j := by
  induction j with
  | zero => simp [branches,cost]
  | succ j ih => rw [costSucc,branchSucc]; omega

theorem result (A : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    branches A k ≤ ∑ r ∈ Icc 1 k, 32^r * A (k-r) := by
  have split : range (k+1) = insert 0 (Icc 1 k) := by ext x; simp; omega
  have h := weak A k
  rw [cost, split, sum_insert (by simp)] at h
  simp only [pow_zero, one_mul, Nat.sub_zero] at h
  refine (Nat.le_of_add_le_add_left h).trans (sum_le_sum fun r _ => ?_)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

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

theorem winCard (M b n : ℕ) : (window M b n).card ≤ 3*b := by
  by_cases hn : (window M b n).Nonempty
  · let t := (window M b n).min' hn
    have ht : t ∈ window M b n := min'_mem _ _
    have hmax : M < 2^(3*b+t) := by
      rw [pow_add, pow_mul, show (2:ℕ)^3 = 8 by decide]
      exact (mem_filter.mp ht).2.2
    have sub : window M b n ⊆ Ico t (3*b+t) := by
      intro i hi
      refine mem_Ico.mpr ⟨min'_le _ i hi, ?_⟩
      by_contra! e
      have le : 2^(3*b+t) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) e
      exact (not_lt_of_ge (le.trans (mem_filter.mp hi).2.1)) hmax
    simpa only [Nat.card_Ico, Nat.add_sub_cancel] using card_le_card sub
  · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem heavyAux (n x M q : ℕ) (hm : M < 2*q*R n x) :
    ∃ t ∈ O n x, M < q*8^(suffix n x t).card*2^t := by
  induction n generalizing q with
  | zero => simp [rz] at hm
  | succ n ih =>
    rw [rs] at hm
    by_cases ho : X n x % 2 = 1
    · rw [ite_eq_left ho] at hm
      by_cases hsmall : M < 4*q*2^n
      · have hmem : n ∈ O (n+1) x := by rw [os, ite_eq_left ho]; exact mem_insert_self _ _
        have hpos : 1 ≤ (suffix (n+1) x n).card :=
          card_pos.mpr ⟨n, mem_filter.mpr ⟨hmem, le_rfl⟩⟩
        refine ⟨n,hmem,hsmall.trans_le ?_⟩
        apply Nat.mul_le_mul_right
        rw [Nat.mul_comm 4 q]
        exact Nat.mul_le_mul_left q (le_trans (by decide : 4 ≤ (8:ℕ)^1)
          (Nat.pow_le_pow_right (by decide) hpos))
      · have hlt : M < 2*(8*q)*R n x := by
          rw [show 2*q*(3*R n x+2^n) = 6*(q*R n x)+2*(q*2^n) by ring] at hm
          rw [show 4*q*2^n = 4*(q*2^n) by ring] at hsmall
          rw [show 2*(8*q)*R n x = 16*(q*R n x) by ring]
          omega
        obtain ⟨t,ht,hb⟩ := ih (8*q) hlt
        have htn := mem_range.mp (mem_filter.mp ht).1
        have hcard : (suffix (n+1) x t).card = (suffix n x t).card + 1 := by
          rw [suffix, os, ite_eq_left ho, filter_insert, ite_eq_left htn.le,
            card_insert_of_notMem, suffix]
          intro h
          exact (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1)
        refine ⟨t, by rw [os, ite_eq_left ho]; exact mem_insert_of_mem ht, ?_⟩
        rw [hcard, pow_succ]
        convert hb using 1
        ring
    · rw [ite_eq_right ho] at hm
      obtain ⟨t,ht,hb⟩ := ih q hm
      refine ⟨t, by rw [os, ite_eq_right ho]; exact ht, ?_⟩
      rw [suffix, os, ite_eq_right ho]
      exact hb

theorem heavy {n x M : ℕ} (h1 : R n x ≤ M) (h2 : M < 2*R n x) :
    ∃ t ∈ O n x, suffix n x t ⊆ window M (suffix n x t).card n := by
  obtain ⟨t,ht,hb⟩ := heavyAux n x M 1 (by simpa only [mul_one] using h2)
  rw [one_mul] at hb
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨ho,hle⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp ho).1, (termLe ho).trans h1,
    hb.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle))⟩

end Branch26

namespace Branch26
open Finset

def Fits (n j a m z : ℕ) (x : ℕ) := 0 < x ∧ a ≤ x ∧ x < a+2^m ∧ X n x = z ∧ W n x = j

theorem dense {n j a m z : ℕ} {S : Finset ℕ}
    (hs : ∀ x ∈ S, Fits n j a m z x ∧ 3^j*2^m ≤ R n x) :
    ∃ M : ℕ, ∀ x ∈ S, ∃ t ∈ O n x, suffix n x t ⊆ window M (suffix n x t).card n := by
  refine ⟨S.sup (R n),fun x hx => heavy (le_sup (f := R n) hx) ?_⟩
  obtain ⟨⟨_,hax,hxa,he,hw⟩,hR⟩ := hs x hx
  have ht : 0 < R n x := lt_of_lt_of_le (by positivity) hR
  have sub : S.sup (R n) ≤ 2*R n x - 1 := by
    apply Finset.sup_le
    intro y hy
    obtain ⟨⟨_,hay,_,hf,hv⟩,_⟩ := hs y hy
    have e := affine n x
    have f := affine n y
    rw [he,hw] at e
    rw [hf,hv] at f
    have lt := Nat.mul_lt_mul_of_pos_left (show x < y+2^m by omega) (by positivity : 0 < 3^j)
    rw [Nat.mul_add] at lt
    omega
  omega

theorem cover {α β : Type} [DecidableEq β] (S : Finset α) (D : Finset β) (f : α → β)
    (g : β → ℕ) (hf : ∀ x ∈ S, f x ∈ D)
    (hc : ∀ y ∈ D, (S.filter fun x => f x = y).card ≤ g y) :
    S.card ≤ ∑ y ∈ D, g y := by
  have e : (∑ y ∈ D, (S.filter fun x => f x = y).card) = S.card := by
    simpa using (sum_fiberwise_of_maps_to (g := f) hf (fun _ => (1 : ℕ)))
  exact e.ge.trans (sum_le_sum hc)

theorem far {m k l a : ℕ} {A : ℕ → ℕ} {j n z : ℕ}
    (hl : n ≤ l ∨ m + Nat.log 2 (3^k) ≤ l)
    (ih : ∀ i < j, ∀ n' z' : ℕ, (n' ≤ l ∨ m + Nat.log 2 (3^k) ≤ l) →
      (0 < i → z' % 3 ≠ 0) → ∀ B : Finset ℕ, (∀ x ∈ B, Fits n' i a m z' x) → B.card ≤ cost A i)
    (S : Finset ℕ) (hs : ∀ x ∈ S, Fits n j a m z x ∧ 3^j*2^m ≤ R n x) :
    S.card ≤ branches A j := by
  classical
  obtain ⟨M,hm⟩ := dense hs
  choose! t ht hwin using hm
  let code := fun x => suffix n x (t x)
  let idx := fun x => (code x).card - 1
  have hdec (x : ℕ) (hx : x ∈ S) :
      0 < (code x).card ∧ W (t x) x + (code x).card = j ∧ t x < n := by
    have e := dec (ht x hx)
    rw [(hs x hx).1.2.2.2.2] at e
    exact e
  unfold branches
  refine cover S (range j) idx _ ?_ ?_
  · intro x hx
    have := hdec x hx
    apply mem_range.mpr
    unfold idx
    omega
  intro b hb
  let U := S.filter fun x => idx x = b
  let Q := (window M (b+1) n).powerset
  have sub (x : ℕ) (hx : x ∈ U) : code x ∈ Q := by
    obtain ⟨hxs,hb'⟩ := mem_filter.mp hx
    have := hdec x hxs
    unfold idx at hb'
    apply mem_powerset.mpr
    rw [show b+1 = (code x).card by omega]
    exact hwin x hxs
  calc
    _ ≤ ∑ _p ∈ Q, cost A (j-(b+1)) := by
      refine cover U Q code (fun _ => cost A (j-(b+1))) sub ?_
      intro p hp
      let V := U.filter fun x => code x = p
      by_cases hne : V.Nonempty
      · obtain ⟨x,hx⟩ := hne
        obtain ⟨hxu,hxp⟩ := mem_filter.mp hx
        obtain ⟨hxs,hxb⟩ := mem_filter.mp hxu
        have hxt := hdec x hxs
        have hw : W (t x) x = j-(b+1) := by unfold idx at hxb; omega
        have hb' := mem_range.mp hb
        refine ih (j-(b+1)) (by omega) (t x) (X (t x) x) ?_ ?_ V ?_
        · exact hl.imp_left (fun h => hxt.2.2.le.trans h)
        · intro h
          exact oddUnit (hw.symm ▸ h)
        · intro y hy
          obtain ⟨hyu,hyp⟩ := mem_filter.mp hy
          obtain ⟨hys,hyb⟩ := mem_filter.mp hyu
          obtain ⟨⟨py,ay,ya,ey,_⟩,_⟩ := hs y hys
          have ex := (hs x hxs).1.2.2.2.1
          obtain ⟨e,f⟩ := freeze (ht y hys) (ht x hxs) (hyp.trans hxp.symm) (ey.trans ex.symm)
          refine ⟨py,ay,ya,by rw [e] at f; exact f,?_⟩
          have hy' := hdec y hys
          rw [← e]
          unfold idx at hyb
          omega
      · change V.card ≤ _
        rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
        exact Nat.zero_le _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      unfold Q
      rw [card_powerset]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (winCard M (b+1) n)).trans
        (by rw [pow_mul]; exact le_rfl)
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

theorem small {n m k j l z : ℕ} {A : ℕ → ℕ} (hj : j < k) (hz : 0 < j → z % 3 ≠ 0)
    (hl : n ≤ l ∨ m + Nat.log 2 (3^k) ≤ l)
    (hA : ∀ s z : ℕ, s < k → z % 3 ≠ 0 → F s l z ≤ A s) (S : Finset ℕ)
    (hs : ∀ x ∈ S, 0 < x ∧ X n x = z ∧ W n x = j ∧ R n x < 3^j * 2^m) :
    S.card ≤ A j := by
  by_cases e : j = 0
  · subst j
    have point (x : ℕ) (hx : x ∈ S) : x = 2^n*z := by
      obtain ⟨_,xe,xw,_⟩ := hs x hx
      have hO : O n x = ∅ := card_eq_zero.mp xw
      have ht := (trimEven (x := x) (Nat.zero_le n) (by simp [hO])).1
      simpa only [xz, Nat.sub_zero, xe] using ht
    have bound : S.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      (point x hx).trans (point y hy).symm
    refine bound.trans (le_trans ?_ (hA 0 1 hj (by decide)))
    have hp := padEven 0 l 1
    rw [Nat.zero_add, xz, wz] at hp
    exact card_pos.mpr ⟨2^l*1,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.mul_pos (by positivity) Nat.zero_lt_one,le_rfl⟩,hp⟩⟩
  have hz' := hz (Nat.pos_of_ne_zero e)
  let u := min n l
  have un : u ≤ n := min_le_left _ _
  have ul : u ≤ l := min_le_right _ _
  have short {x i : ℕ} (hr : R n x < 3^j * 2^m) (hi : i ∈ O n x) : i < u := by
    have hn := mem_range.mp (mem_filter.mp hi).1
    refine lt_min hn ?_
    rcases hl with h | h
    · exact hn.trans_le h
    have ha : 3^(j+1) ≤ 3^k := Nat.pow_le_pow_right (by decide) hj
    have hb := Nat.lt_pow_succ_log_self (b := 2) (by decide) (3^k)
    rw [pow_succ] at ha hb
    have hc : 3^j ≤ 2^Nat.log 2 (3^k) := by omega
    have hpow : 2^i < 2^l := calc
      _ ≤ R n x := termLe hi
      _ < 3^j * 2^m := hr
      _ ≤ 2^Nat.log 2 (3^k) * 2^m := Nat.mul_le_mul_right _ hc
      _ ≤ 2^l := by rw [← pow_add, Nat.add_comm]; exact Nat.pow_le_pow_right (by decide) h
    by_contra! hle
    exact hpow.not_ge (Nat.pow_le_pow_right (by decide) hle)
  refine le_trans ?_ (hA j (2^(n-u)*z) hj (unitShift _ z hz'))
  have inj : Function.Injective (fun x : ℕ => 2^(l-u)*x) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity) he
  rw [← card_image_of_injective S inj, F]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨xp,xe,xw,xr⟩ := hs x hx
  obtain ⟨xt,wt⟩ := trimEven (x := x) un (fun _ hi => short xr hi)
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

theorem full {m k l a : ℕ} {A : ℕ → ℕ}
    (hA : ∀ s z : ℕ, s < k → z % 3 ≠ 0 → F s l z ≤ A s) :
    ∀ i < k, ∀ n z : ℕ, (n ≤ l ∨ m + Nat.log 2 (3^k) ≤ l) →
      (0 < i → z % 3 ≠ 0) → ∀ B : Finset ℕ, (∀ x ∈ B, Fits n i a m z x) → B.card ≤ cost A i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind j ih =>
    intro hj n z hl hz S hs
    let q := fun x => 3^j*2^m ≤ R n x
    have hd := far (a := a) (j := j) (z := z) (A := A) hl
      (fun i hi => ih i hi (hi.trans hj)) (S.filter q) (by
        intro x hx
        exact ⟨hs _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have ha := small hj hz hl hA (S.filter fun x => ¬ q x) (by
      intro x hx
      obtain ⟨hx, hq⟩ := mem_filter.mp hx
      obtain ⟨hp,_,_,he,hw⟩ := hs x hx
      exact ⟨hp,he,hw,lt_of_not_ge hq⟩)
    have h : (S.filter q).card + (S.filter fun x => ¬ q x).card = S.card :=
      card_filter_add_card_filter_not q
    have w := weak A j
    omega

end Branch26

open Branch26 Finset
theorem Conjectures.Collatz.InverseDistantBranches : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let F : ℕ → ℕ → ℕ → ℕ := fun s l z => ((Finset.Icc 1 (2 ^ l * z)).filter (fun x => Tn l x = z ∧ ((Finset.range l).filter (fun j => Tn j x % 2 = 1)).card = s)).card; ∀ n m k y a : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 (3 ^ k)); ∀ A : ℕ → ℕ, (∀ s z : ℕ, s < k → z % 3 ≠ 0 → F s l z ≤ A s) → let U := ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y ∧ 3 ^ k * (x + 2 ^ m) ≤ 2 ^ n * y)).card; U ≤ ∑ r ∈ Finset.Icc 1 k, 32 ^ r * A (k - r))) := by
  classical
  dsimp only
  intro n m k y a hk hylo hyhi _ A hA
  let l := min n (m + Nat.log 2 (3^k))
  change ∀ s z : ℕ, s < k → z % 3 ≠ 0 → F s l z ≤ A s at hA
  have hl : n ≤ l ∨ m + Nat.log 2 (3^k) ≤ l := by unfold l; omega
  let S := (Ico (2^n) (2^(n+1))).filter
    (fun x => a ≤ x ∧ x < a + 2^m ∧ X n x = y ∧ 3^k*(x+2^m) ≤ 2^n*y)
  have hs (x : ℕ) (hx : x ∈ S) : Fits n k a m y x ∧ 3^k*2^m ≤ R n x := by
    obtain ⟨hi,ha,hb,he,hd⟩ := mem_filter.mp hx
    have hw := weight hi (he.symm ▸ hylo : 3^k < X n x) (he.symm ▸ hyhi)
    refine ⟨⟨lt_of_lt_of_le (by positivity) (mem_Ico.mp hi).1,ha,hb,he,hw⟩,?_⟩
    have e := affine n x
    rw [he,hw] at e
    rw [e, Nat.mul_add] at hd
    exact Nat.le_of_add_le_add_left hd
  exact (far hl (full hA) S hs).trans (result A k hk)
