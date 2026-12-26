import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Rot26
open Finset Function

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def U (n : ℕ) (s : Finset ℕ) (i : ℕ) := (range n).filter (fun j => (i+j) % n ∈ s)
def F (n : ℕ) (s : Finset ℕ) (i : ℕ) := (U n s i).sum
  (fun t => 2^t * 3^((U n s i).filter (fun j => t < j)).card)
def D (n : ℕ) (s : Finset ℕ) := 2^n - 3^s.card
def R (n : ℕ) (s : Finset ℕ) := (range n).image (F n s)
def step (d x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+d)/2

end Rot26


namespace Rot26
open Finset

theorem cardU {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n) (i : ℕ) :
    (U n s i).card = s.card := by
  let f (j : ℕ) := (i+j) % n
  have inj : Set.InjOn f (range n) := by
    intro a ha b hb e
    have h : Nat.ModEq n (i+a) (i+b) := e
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) h).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have im : (range n).image f = range n := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn inj).ge
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hn)
  refine card_bij (fun j _ => f j) (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · exact fun _ ha _ hb e => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 e
  · intro y hy
    have hm := hs hy
    rw [← im] at hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    exact ⟨x, mem_filter.mpr ⟨hx, hy⟩, rfl⟩

theorem posF {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n) (hw : 0 < s.card)
    (i : ℕ) : 0 < F n s i := by
  apply sum_pos
  · intro x _
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · rw [← card_pos, cardU hn hs]
    exact hw

theorem perF (n : ℕ) (s : Finset ℕ) (i : ℕ) : F n s (i+n) = F n s i := by
  have h : U n s (i+n) = U n s i := by
    ext j
    simp only [U, mem_filter, Nat.add_right_comm i n j, Nat.add_mod_right]
  rw [F, F, h]

end Rot26

namespace Rot26
open Finset Function

theorem oddD {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (h : 3^s.card < 2^n) :
    D n s % 2 = 1 := by
  have t : 3^s.card % 2 = 1 := by rw [Nat.pow_mod];simp
  have e : 2^n % 2 = 0 := by rw [Nat.pow_mod];simp [zero_pow hn.ne']
  unfold D
  omega

theorem stepMul {d : ℕ} (hd : d % 2 = 1) (x : ℕ) : step d (d*x) = d*T x := by
  have parity : (d*x) % 2 = x % 2 := by rw [Nat.mul_mod d,hd,one_mul,Nat.mod_mod]
  simp only [step,T,parity]
  split
  · next h =>
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
  · next h =>
    have h' : 2 ∣ 3*x+1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k,hk⟩ := h'
    rw [show 3 * (d * x) + d = d*(3*x+1) by rw [mul_add, mul_one, mul_left_comm 3],hk,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]

theorem orbitPeriod {a : ℕ → ℕ} {n : ℕ} {f : ℕ → ℕ} (hn : 0 < n)
    (iter : ∀ i, f^[i] (a 0) = a i) (h : a n = a 0) :
    let p := ((range n).image a).card
    0 < p ∧ p ∣ n ∧ (∀ i : ℕ, a i = a 0 ↔ p ∣ i) ∧
      (range n).image a = (range p).image a ∧ Set.InjOn a (range p) := by
  let m := minimalPeriod f (a 0)
  have hp : IsPeriodicPt f n (a 0) := (iter n).trans h
  have hm : 0 < m := hp.minimalPeriod_pos hn
  have mn : m ≤ n := hp.minimalPeriod_le hn
  have inj : Set.InjOn a (range m) := by
    intro i hi j hj e
    rw [← iter i,← iter j] at e
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp e
  have eq : (range n).image a = (range m).image a := by
    refine Subset.antisymm ?_ (image_mono a (range_mono mn))
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨i % m,mem_range.mpr (Nat.mod_lt _ hm),?_⟩
    rw [← iter (i % m), ← iter i]
    exact iterate_mod_minimalPeriod_eq
  have c : ((range n).image a).card = m := by rw [eq,card_image_of_injOn inj,card_range]
  dsimp only
  rw [c]
  refine ⟨hm,hp.minimalPeriod_dvd,fun i => ?_,eq,inj⟩
  rw [← iter i]
  exact isPeriodicPt_iff_minimalPeriod_dvd

end Rot26

namespace Rot26
open Finset Function

private def blockVal (A : Finset ℕ) :=
  ∑ t ∈ A, 2^t * 3^(A.filter (fun j => t < j)).card

private theorem blockSucc (A : Finset ℕ) :
    2 * blockVal A = blockVal (A.image Nat.succ) := by
  unfold blockVal
  rw [sum_image Nat.succ_injective.injOn, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [filter_image, card_image_of_injective _ Nat.succ_injective, pow_succ', mul_assoc]
  simp only [Nat.succ_lt_succ_iff]

private theorem blockHead {A : Finset ℕ} (ha : 0 ∉ A) :
    blockVal (insert 0 A) = 3^A.card + blockVal A := by
  have he : A.filter (fun j => 0 < j) = A :=
    filter_true_of_mem fun j hj => Nat.pos_of_ne_zero (fun e => ha (e ▸ hj))
  unfold blockVal
  rw [sum_insert ha, filter_insert, ite_eq_right (lt_irrefl _), he, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [filter_insert, ite_eq_right (Nat.not_lt_zero _)]

private theorem blockTail {A : Finset ℕ} {n : ℕ} (ha : ∀ t ∈ A, t < n) :
    blockVal (insert n A) = 2^n + 3 * blockVal A := by
  have hn : n ∉ A := fun h => (ha n h).false
  have he : A.filter (fun j => n < j) = ∅ :=
    filter_false_of_mem fun j hj => (ha j hj).not_gt
  unfold blockVal
  rw [sum_insert hn, filter_insert, ite_eq_right (lt_irrefl _), he, card_empty,
    pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [filter_insert, ite_eq_left (ha t ht), card_insert_of_notMem
    (fun h => hn (mem_filter.mp h).1), pow_succ', mul_left_comm]

private theorem rotateBlock {n : ℕ} (hn : 0 < n) (s : Finset ℕ) (i : ℕ) :
    (U n s (i+1)).image Nat.succ =
      if i % n ∈ s then insert n ((U n s i).erase 0) else (U n s i).erase 0 := by
  ext t
  cases t with
  | zero => split <;> simp [hn.ne]
  | succ t =>
    have e : i+1+t = i+t.succ := by omega
    have hmem : t.succ ∈ (U n s (i+1)).image Nat.succ ↔
        t < n ∧ (i+t.succ) % n ∈ s := by simp [U,e]
    rw [hmem]
    by_cases ht : t.succ = n
    · have ht' : t < n := by omega
      split <;> simp_all [U]
    · have hlt : t < n ↔ t.succ < n := by omega
      split <;> simp [U, ht, hlt]

theorem shift {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) (i : ℕ) :
    2*F n s (i+1) = if i % n ∈ s then 3*F n s i + D n s else F n s i := by
  change 2 * blockVal (U n s (i+1)) = _
  rw [blockSucc, rotateBlock hn]
  let A := (U n s i).erase 0
  have ha : 0 ∉ A := notMem_erase _ _
  by_cases hi : i % n ∈ s
  · have hz : 0 ∈ U n s i := mem_filter.mpr ⟨mem_range.mpr hn, by simpa using hi⟩
    have hu : U n s i = insert 0 A := (insert_erase hz).symm
    have ht (t : ℕ) (hA : t ∈ A) : t < n :=
      mem_range.mp (mem_filter.mp (mem_erase.mp hA).2).1
    have hc := cardU hn hs i
    rw [hu, card_insert_of_notMem ha] at hc
    have he : 3^s.card = 3 * 3^A.card := by rw [← hc, pow_succ']
    rw [ite_eq_left hi, ite_eq_left hi]
    change blockVal (insert n A) = 3 * blockVal (U n s i) + D n s
    rw [blockTail ht, hu, blockHead ha, Nat.mul_add, ← he, D]
    omega
  · have hz : 0 ∉ U n s i := by simp [U, hi]
    rw [ite_eq_right hi, ite_eq_right hi, erase_eq_of_notMem hz]
    rfl

end Rot26


namespace Rot26
open Finset Function

theorem follows {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) (i : ℕ) :
    step (D n s) (F n s i) = F n s (i+1) := by
  have e := shift hn hs h i
  have d := oddD hn h
  unfold step
  split at e <;> split <;> omega

theorem realizes {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) (i : ℕ) :
    (step (D n s))^[i] (F n s 0) = F n s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih,follows hn hs h]

theorem returns {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) :
    let p := (R n s).card
    0 < p ∧ p ∣ n ∧ (∀ i : ℕ, F n s i = F n s 0 ↔ p ∣ i) ∧
      R n s = (range p).image (F n s) ∧ Set.InjOn (F n s) (range p) :=
  orbitPeriod hn (realizes hn hs h) (by simpa only [zero_add] using perF n s 0)

theorem rotate {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) (i : ℕ) : F n s (i+(R n s).card) = F n s i := by
  have ret := ((returns hn hs h).2.2.1 _).mpr (dvd_refl (R n s).card)
  rw [← realizes hn hs h, iterate_add_apply, realizes hn hs h, ret, realizes hn hs h]
end Rot26

open Rot26 Finset Function
theorem Conjectures.Collatz.IntegerRotation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; 0 < p ∧ p ∣ n ∧ (∀ h : ℕ, (F n s h = F n s 0 ↔ p ∣ h)) ∧ ((d ∣ F n s 0) ↔ (∃ x : ℕ, 0 < x ∧ T^[p] x = x ∧ (∀ j : ℕ, 0 < j → j < p → T^[j] x ≠ x) ∧ (∀ i : ℕ, d * T^[i] x = F n s i))))) := by
  classical
  dsimp only
  intro n s hn hs hw h
  let d := D n s
  let p := (R n s).card
  obtain ⟨hp,hpn,first,_⟩ := returns hn hs h
  refine ⟨hp,hpn,first,?_⟩
  change (d ∣ F n s 0 ↔ ∃ x, 0 < x ∧ T^[p] x = x ∧
    (∀ j, 0 < j → j < p → T^[j] x ≠ x) ∧ ∀ i, d * T^[i] x = F n s i)
  constructor
  · rintro ⟨x,hx⟩
    have hd : 0 < d := Nat.sub_pos_of_lt h
    have all (i : ℕ) : d*T^[i] x = F n s i := by
      induction i with
      | zero => exact hx.symm
      | succ i ih => rw [iterate_succ_apply', ← stepMul (show d % 2 = 1 from oddD hn h), ih, follows hn hs h]
    have px : 0 < x := Nat.pos_of_ne_zero fun z =>
      (posF hn hs hw 0).ne' (by rw [hx,z,mul_zero])
    refine ⟨x,px,Nat.eq_of_mul_eq_mul_left hd ?_,?_,all⟩
    · rw [all, ← hx]
      exact (first p).mpr (dvd_refl p)
    intro i hi lt e
    have he : F n s i = F n s 0 := by rw [← all, e,hx]
    exact lt.not_ge (Nat.le_of_dvd hi ((first i).mp he))
  rintro ⟨x,_,_,_,hx⟩
  exact ⟨x,(hx 0).symm⟩
