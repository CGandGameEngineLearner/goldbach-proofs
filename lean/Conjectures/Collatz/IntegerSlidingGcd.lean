import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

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

namespace Rot26
open Finset

def delta (a b : ℕ) := (a-b)+(b-a)
def W (n : ℕ) (s : Finset ℕ) (i l : ℕ) := ((range l).filter (fun j => (i+j) % n ∈ s)).card

theorem deltaDvd (m a b : ℕ) : m ∣ delta a b ↔ a ≡ b [MOD m] := by
  rcases le_total a b with h|h
  · rw [delta,Nat.sub_eq_zero_of_le h,zero_add,Nat.modEq_iff_dvd' h]
  rw [delta,Nat.sub_eq_zero_of_le h,add_zero,← Nat.modEq_iff_dvd' h]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
end Rot26

namespace Rot26

theorem gap {a b x y d : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d)
    (e : a*y ≡ b*x [MOD d]) :
    Nat.gcd d (delta x y) =
      Nat.gcd d x * Nat.gcd (d / Nat.gcd d x) (delta a b) := by
  have same (m : ℕ) (hm : m ∣ d) : m ∣ delta x y ↔ m ∣ x * delta a b := by
    have he : x * delta a b = delta (a*x) (b*x) := by
      rw [delta,delta,mul_comm x,add_mul,Nat.sub_mul,Nat.sub_mul]
    rw [he,deltaDvd,deltaDvd]
    have eq := e.of_dvd hm
    constructor
    · exact fun h => (h.mul_left a).trans eq
    have hc : Nat.Coprime m a := ha.symm.of_dvd_left hm
    exact fun h => Nat.ModEq.cancel_left_of_coprime hc (h.trans eq.symm)
  have key : Nat.gcd d (delta x y) = Nat.gcd d (x * delta a b) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((same _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((same _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [key]
  have p := Nat.gcd_pos_of_pos_left x hd
  have cop := Nat.coprime_div_gcd_div_gcd p
  calc
    _ = Nat.gcd (Nat.gcd d x * (d / Nat.gcd d x))
        (Nat.gcd d x * ((x / Nat.gcd d x) * delta a b)) := by
      rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by rw [Nat.gcd_mul_left,cop.symm.gcd_mul_left_cancel_right]

end Rot26

namespace Rot26

theorem pairMul (d c x y : ℕ) (hd : 0 < d) :
    Nat.gcd d (delta c x) * Nat.gcd d (delta c y) ≤ d * Nat.gcd d (delta x y) := by
  let a := Nat.gcd d (delta c x)
  let b := Nat.gcd d (delta c y)
  have ha : a ∣ d := Nat.gcd_dvd_left _ _
  have hb : b ∣ d := Nat.gcd_dvd_left _ _
  have hx : Nat.gcd a b ∣ delta c x :=
    (Nat.gcd_dvd_left a b).trans (Nat.gcd_dvd_right d _)
  have hy : Nat.gcd a b ∣ delta c y :=
    (Nat.gcd_dvd_right a b).trans (Nat.gcd_dvd_right d _)
  have hxy : Nat.gcd a b ∣ delta x y := by
    rw [deltaDvd] at hx hy ⊢
    exact hx.symm.trans hy
  have hg : Nat.gcd a b ∣ Nat.gcd d (delta x y) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans ha) hxy
  change a * b ≤ _
  rw [← Nat.gcd_mul_lcm, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hd (Nat.lcm_dvd ha hb))
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) hg)

end Rot26


namespace Rot26
open Finset

private theorem windowStep (d a x b c : ℕ) (hd : 0 < d) (ha : a ≤ d+b)
    (hx : x ≤ d) (h : a*x ≤ d*c) : a+x ≤ d+(b+c) := by
  rcases le_total a d with hl | hl
  · have he := Nat.mul_le_mul_right (d-a) hx
    rw [Nat.mul_comm x, Nat.sub_mul, Nat.mul_sub] at he
    have hu := Nat.mul_le_mul_left d hl
    have hu' : d*(a+x) ≤ d*(d+c) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    have := Nat.le_of_mul_le_mul_left hu' hd
    omega
  · have := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x hl).trans h) hd
    omega

private theorem windowPairs (B : ℕ → ℕ → ℕ) (h : ℕ) :
    (∑ l ∈ (range (h+1)).erase 0, ∑ i ∈ range (h+1-l), B i l) =
    (∑ l ∈ (range h).erase 0, ∑ i ∈ range (h-l), B i l) +
    (∑ i ∈ range h, B i (h-i)) := by
  have old : (∑ l ∈ (range h).erase 0, ∑ i ∈ range (h-l), B i l) =
      ∑ l ∈ (range (h+1)).erase 0, ∑ i ∈ range (h-l), B i l := by
    apply sum_subset
    · intro x hx
      simp only [mem_erase, mem_range] at hx ⊢
      omega
    · intro x hx hn
      simp only [mem_erase, mem_range] at hx hn
      have e : h-x = 0 := by omega
      simp [e]
  have last : (∑ i ∈ range h, B i (h-i)) =
      ∑ l ∈ (range (h+1)).erase 0, B (h-l) l := by
    refine sum_bij (fun i _ => h-i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_erase, mem_range] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [mem_range] at hi hj
      omega
    · intro l hl
      simp only [mem_erase, mem_range] at hl
      exact ⟨h-l, mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Nat.sub_sub_self (mem_range.mp hi).le]
  rw [old, last, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have le : l ≤ h := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hl).2)
  rw [Nat.sub_add_comm le, sum_range_succ]

theorem window (d : ℕ) (hd : 0 < d) (z : ℕ → ℕ) (hz : ∀ i, z i ≤ d)
    (B : ℕ → ℕ → ℕ) (pair : ∀ i l : ℕ, 0 < l → z i * z (i+l) ≤ d * B i l)
    (h : ℕ) : (∑ i ∈ range h, z i) ≤
      d + ∑ l ∈ (range h).erase 0, ∑ i ∈ range (h-l), B i l := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, windowPairs]
    apply windowStep _ _ _ _ _ hd ih (hz h)
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have lt := mem_range.mp hi
    have e := pair i (h-i) (Nat.sub_pos_of_lt lt)
    rwa [Nat.add_sub_of_le lt.le] at e

end Rot26


namespace Rot26
open Finset

private theorem sumPeriod (p : ℕ) (f : ℕ → ℕ) (per : ∀ i, f (i+p) = f i) (j : ℕ) :
    (∑ i ∈ range p, f (i+j)) = ∑ i ∈ range p, f i := by
  have e := sum_range_add f j p
  rw [Nat.add_comm j p, sum_range_add] at e
  have h : (∑ i ∈ range j, f (p+i)) = ∑ i ∈ range j, f i :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm, per]
  rw [h, Nat.add_comm (∑ i ∈ range p, f i)] at e
  refine Eq.trans ?_ (Nat.add_left_cancel e.symm)
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

private theorem sumShifted (p : ℕ) (f : ℕ → ℕ) (per : ∀ i, f (i+p) = f i) (m : ℕ) :
    (∑ i ∈ range p, ∑ j ∈ range m, f (i+j)) = m * ∑ i ∈ range p, f i := by
  rw [sum_comm, sum_congr rfl (fun j _ => sumPeriod p f per j), sum_const, card_range]
  simp

theorem average (d p g : ℕ) (hd : 0 < d) (z : ℕ → ℕ) (hz : ∀ i, z i ≤ d)
    (B : ℕ → ℕ → ℕ) (perZ : ∀ i, z (i+p) = z i) (perB : ∀ i l, B (i+p) l = B i l)
    (pair : ∀ i l : ℕ, 0 < l → z i * z (i+l) ≤ d * (g * B i l)) (h : ℕ) :
    h*(∑ i ∈ range p, z i) ≤ d*p + g*∑ l ∈ (range h).erase 0,
      (h-l)*∑ i ∈ range p, B i l := by
  calc
    _ = ∑ i ∈ range p, ∑ j ∈ range h, z (i+j) := (sumShifted p z perZ h).symm
    _ ≤ ∑ i ∈ range p, (d + ∑ l ∈ (range h).erase 0,
        ∑ j ∈ range (h-l), g * B (i+j) l) := by
      refine sum_le_sum fun i _ => window d hd (fun j => z (i+j)) (fun j => hz _)
        (fun j l => g * B (i+j) l) ?_ h
      intro j l hl
      exact (Nat.add_assoc i j l) ▸ pair (i+j) l hl
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
        Nat.mul_comm p d, sum_comm, mul_sum]
      refine congrArg (d*p + ·) (sum_congr rfl fun l _ => ?_)
      have e := sumShifted p (fun i => B i l) (fun i => perB i l) (h-l)
      simp only [← mul_sum, e]

end Rot26


namespace Rot26
open Finset

private theorem gcdBound (q l w : ℕ) (hl : 0 < l) (hw : w ≤ l) :
    Nat.gcd q (delta (2^l) (3^w)) ≤ 3^l - 2^l := by
  have hodd (m : ℕ) : 3^m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have heven : 2^l % 2 = 0 := by
    cases l with
    | zero => omega
    | succ l => rw [pow_succ]; omega
  have hpos : 0 < delta (2^l) (3^w) := by
    unfold delta
    have := hodd w
    omega
  refine (Nat.gcd_le_right _ hpos).trans ?_
  have hs (m : ℕ) : 2*2^m ≤ 3^m + 1 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have h := Nat.pow_pos (n := m) (by decide : 0 < 3)
      omega
  have h1 := hs l
  have h2 := Nat.pow_pos (n := w) (by decide : 0 < 3)
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  unfold delta
  omega

private theorem plainGeom (h : ℕ) :
    2*(∑ l ∈ range h, (3^l - 2^l : ℕ)) + 2*2^h = 3^h + 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, pow_succ, pow_succ]
    have hb := Nat.pow_le_pow_left (by decide : 2 ≤ 3) h
    omega

private theorem weightedGeom (h : ℕ) :
    4*(∑ l ∈ range h, (h-l)*(3^l - 2^l : ℕ)) + 2^(h+3) = 3^(h+1)+2*h+5 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step : (∑ l ∈ range (h+1), (h+1-l)*(3^l - 2^l : ℕ)) =
        (∑ l ∈ range h, (h-l)*(3^l - 2^l : ℕ)) + ∑ l ∈ range (h+1), (3^l - 2^l : ℕ) := by
      rw [sum_range_succ, sum_range_succ, ← Nat.add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun l hl => ?_
        have h' := mem_range.mp hl
        rw [show h+1-l = h-l+1 by omega, Nat.add_mul, Nat.one_mul]
      · rw [show h+1-h = 1 by omega, Nat.one_mul]
    have hg := plainGeom (h+1)
    rw [step, pow_add 2 _ 3, pow_succ 3 (h+1)]
    rw [show h+3 = h+1+2 by omega, pow_add 2 _ 2] at ih
    omega

theorem geom (h p q : ℕ) (W : ℕ → ℕ → ℕ) (hw : ∀ i l, W i l ≤ l) :
    4*((range h).erase 0).sum (fun l => (h-l)*(range p).sum
      (fun i => Nat.gcd q (delta (2^l) (3^(W i l))))) + 2^(h+3)*p ≤
    (3^(h+1)+2*h+5)*p := by
  have total : (∑ l ∈ (range h).erase 0, (h-l) *
      ∑ i ∈ range p, Nat.gcd q (delta (2^l) (3^(W i l)))) ≤
      (∑ l ∈ range h, (h-l)*(3^l - 2^l : ℕ)) * p := by
    rw [sum_mul]
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range h))
      (f := fun l => (h-l)*(3^l - 2^l : ℕ)*p) (fun _ _ _ => Nat.zero_le _)).trans' ?_
    refine sum_le_sum fun l hl => ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hp := Nat.pos_of_ne_zero (mem_erase.mp hl).1
    calc
      _ ≤ ∑ _i ∈ range p, (3^l - 2^l : ℕ) :=
        sum_le_sum fun i _ => gcdBound q l _ hp (hw i l)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]
  rw [← weightedGeom h, Nat.add_mul, Nat.mul_assoc]
  omega

end Rot26


namespace Rot26
open Finset

theorem arc {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) (i l : ℕ) :
    2^l * F n s (i+l) ≡ 3^W n s i l * F n s i [MOD D n s] := by
  induction l with
  | zero => simp [W]; exact Nat.ModEq.refl _
  | succ l ih =>
    rw [Nat.add_succ i l, pow_succ, Nat.mul_assoc, shift hn hs h]
    unfold W at ih ⊢
    rw [range_add_one, filter_insert]
    by_cases hm : (i+l) % n ∈ s
    · rw [ite_eq_left hm, ite_eq_left hm, card_insert_of_notMem
        (fun he => (mem_range.mp (mem_filter.mp he).1).false), pow_succ', Nat.mul_assoc 3]
      have he : 3*F n s (i+l) + D n s ≡ 3*F n s (i+l) [MOD D n s] :=
        Nat.add_mod_right _ _
      refine (he.mul_left (2^l)).trans ?_
      rw [Nat.mul_left_comm (2^l) 3]
      exact ih.mul_left 3
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact ih

theorem cop2 {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (h : 3^s.card < 2^n) :
    Nat.Coprime 2 (D n s) := by
  rw [Nat.Coprime, Nat.gcd_rec, oddD hn h, Nat.gcd_one_left]

theorem cop3 {n : ℕ} {s : Finset ℕ} (hw : 0 < s.card) (h : 3^s.card < 2^n) :
    Nat.Coprime 3 (D n s) := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro hd
  have he : 3 ∣ 2^n := by
    have e := Nat.dvd_add hd (dvd_pow_self 3 hw.ne')
    rw [D, Nat.sub_add_cancel h.le] at e
    exact e
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he)

theorem sameG {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (i : ℕ) :
    Nat.gcd (D n s) (F n s i) = Nat.gcd (D n s) (F n s 0) := by
  have he := (arc hn hs h 0 i).gcd_eq
  rw [Nat.zero_add, ((cop2 hn h).pow_left i).gcd_mul_left_cancel,
    ((cop3 hw h).pow_left _).gcd_mul_left_cancel] at he
  rw [Nat.gcd_comm, he, Nat.gcd_comm]

end Rot26


open Rot26 Finset
theorem Conjectures.Collatz.IntegerSlidingGcd : (by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); let g := Nat.gcd d (F n s 0); let W : ℕ → ℕ → ℕ := fun i l => ((Finset.range l).filter (fun j => (i+j) % n ∈ s)).card; let G : ℕ → ℕ → ℕ := fun i l => Nat.gcd q ((2^l - 3^(W i l)) + (3^(W i l) - 2^l)); ∀ c h : ℕ, 0 < h → let Z := (R n s).sum (fun v => Nat.gcd d ((c-v)+(v-c))); let B := ((Finset.range h).erase 0).sum (fun l => (h-l) * (Finset.range p).sum (fun i => G i l)); h*Z ≤ d*p+g*B ∧ 4*h*Z+g*2^(h+3)*p ≤ (4*d+g*(3^(h+1)+2*h+5))*p)) := by
  classical
  dsimp only
  intro n s hn hs hw h c m _
  let d := D n s
  let p := (R n s).card
  let g := Nat.gcd d (F n s 0)
  let q := d / g
  let z (i : ℕ) := Nat.gcd d (delta c (F n s i))
  let G (i l : ℕ) := Nat.gcd q (delta (2^l) (3^(W n s i l)))
  let B := ∑ l ∈ (range m).erase 0, (m-l)*∑ i ∈ range p, G i l
  let Z := ∑ v ∈ R n s, Nat.gcd d (delta c v)
  have hd : 0 < d := Nat.sub_pos_of_lt h
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have chord (i l : ℕ) :
      Nat.gcd d (delta (F n s i) (F n s (i+l))) = g * G i l := by
    have e := gap hd ((cop2 hn h).pow_left l) (arc hn hs h i l)
    rw [sameG hn hs hw h i] at e
    exact e
  have per (i : ℕ) : F n s (i+p) = F n s i := rotate hn hs h i
  have perG (i l : ℕ) : G (i+p) l = G i l := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [← chord, ← chord, show i+p+l = i+l+p by omega, per, per]
  have pair (i l : ℕ) (_ : 0 < l) : z i * z (i+l) ≤ d * (g * G i l) := by
    rw [← chord]
    exact pairMul d c _ _ hd
  have rel : Z = ∑ i ∈ range p, z i := by
    obtain ⟨e,inj⟩ := (returns hn hs h).2.2.2
    unfold Z
    rw [e,sum_image inj]
  have avg : m * Z ≤ d*p + g*B := by
    rw [rel]
    exact average d p g hd z (fun i => Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) G
      (fun i => by unfold z; rw [per]) perG pair m
  have ge : 4*B + 2^(m+3)*p ≤ (3^(m+1)+2*m+5)*p :=
    geom m p q (W n s) fun i l => (card_filter_le _ _).trans_eq (card_range l)
  change m*Z ≤ d*p+g*B ∧ 4*m*Z+g*2^(m+3)*p ≤ (4*d+g*(3^(m+1)+2*m+5))*p
  refine ⟨avg,?_⟩
  calc
    _ = 4*(m*Z) + g*(2^(m+3)*p) := by ring
    _ ≤ 4*(d*p + g*B) + g*(2^(m+3)*p) := Nat.add_le_add_right (Nat.mul_le_mul_left _ avg) _
    _ = 4*d*p + g*(4*B + 2^(m+3)*p) := by ring
    _ ≤ 4*d*p + g*((3^(m+1)+2*m+5)*p) := Nat.add_le_add_left (Nat.mul_le_mul_left g ge) _
    _ = _ := by ring
