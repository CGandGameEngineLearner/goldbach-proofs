import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic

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



namespace Rot26
open Finset

theorem cyclicCost (p : ℕ) (hp : 0 < p) (w : ℕ → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (c : ℕ) (perW : ∀ i, w (i+p) = w i) (perP : ∀ i, P (i+p) ↔ P i)
    (lower : ∀ i l : ℕ, P i → 0 < l → l ≤ p → P (i+l) →
      c ≤ ∑ j ∈ range l, w (i+j)) :
    c * ((range p).filter P).card ≤ ∑ i ∈ range p, w i := by
  let cost (i l : ℕ) := ∑ j ∈ range l, w (i+j)
  let candidates (i : ℕ) : Set ℕ :=
    {v | v = c ∨ ∃ l < p, P (i+l) ∧ v = cost i l}
  let f (i : ℕ) := sInf (candidates i)
  have chosen (i : ℕ) : f i = c ∨ ∃ l < p, P (i+l) ∧ f i = cost i l :=
    Nat.sInf_mem (s := candidates i) ⟨c, Or.inl rfl⟩
  have cap (i : ℕ) : f i ≤ c := Nat.sInf_le (s := candidates i) (Or.inl rfl)
  have stop (i l : ℕ) (hl : l < p) (h : P (i+l)) : f i ≤ cost i l :=
    Nat.sInf_le (s := candidates i) (Or.inr ⟨l, hl, h, rfl⟩)
  have endCost : f p ≤ f 0 := by
    rcases chosen 0 with e | ⟨l, hl, hit, e⟩
    · rw [e]
      exact cap p
    · rw [zero_add] at hit
      have h : P (p+l) := by rw [Nat.add_comm, perP]; exact hit
      rw [e]
      refine le_trans (stop p l hl h) (le_of_eq ?_)
      exact sum_congr rfl fun j _ => by rw [Nat.add_comm p j, perW, zero_add]
  have nextCost (i l : ℕ) : cost i (l+1) = w i + cost (i+1) l := by
    unfold cost
    rw [sum_range_succ', Nat.add_comm _ (w (i+0)), Nat.add_zero]
    exact congrArg (w i + ·) (sum_congr rfl fun j _ => by rw [Nat.add_right_comm i 1 j, Nat.add_assoc])
  have stepCost (i : ℕ) : f i + (if P i then c else 0) ≤ w i + f (i+1) := by
    by_cases hi : P i
    · have zero : f i ≤ 0 := by simpa [cost] using stop i 0 hp hi
      rw [ite_eq_left hi]
      rcases chosen (i+1) with e | ⟨l, hl, hit, e⟩
      · omega
      · rw [show i+1+l = i+(l+1) by omega] at hit
        have low : c ≤ cost i (l+1) := lower i _ hi (by omega) hl hit
        rw [nextCost] at low
        omega
    · rw [ite_eq_right hi, Nat.add_zero]
      rcases chosen (i+1) with e | ⟨l, hl, hit, e⟩
      · have := cap i
        omega
      · rw [show i+1+l = i+(l+1) by omega] at hit
        have ne : l+1 ≠ p := by
          intro eq
          rw [eq, perP] at hit
          exact hi hit
        rw [e, ← nextCost]
        exact stop i _ (by omega) hit
  have bound := sum_le_sum (s := range p) (fun i _ => stepCost i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter P (fun _ => c), sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_comm _ c] at bound
  have checked : (∑ i ∈ range p, f i) + c * ((range p).filter P).card ≤
      (∑ i ∈ range p, w i) + ∑ i ∈ range p, f (i+1) := bound
  have shift := (sum_range_succ f p).symm.trans (sum_range_succ' f p)
  omega

end Rot26

namespace Rot26
open Finset

variable {n : ℕ} {s : Finset ℕ}

theorem Wle (n : ℕ) (s : Finset ℕ) (i l : ℕ) : W n s i l ≤ l :=
  (card_filter_le _ _).trans_eq (card_range l)

theorem wtSum (n : ℕ) (s : Finset ℕ) (a b i l : ℕ) :
    (∑ j ∈ range l, (a + if (i+j) % n ∈ s then b else 0)) = a*l + b*W n s i l := by
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range]
  simp only [smul_eq_mul,W]
  rw [mul_comm l,mul_comm b]

theorem firstW (p : ℕ) (le : p ≤ n) : W n s 0 p = ((range p) ∩ s).card := by
  unfold W
  congr 1
  ext i
  rw [mem_filter,mem_inter, zero_add]
  exact and_congr_right fun hi => by rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le le)]

theorem parity (hn : 0 < n) (hs : s ⊆ range n) (h : 3^s.card < 2^n) (i : ℕ) :
    i % n ∈ s ↔ F n s i % 2 = 1 := by
  have e := shift hn hs h i
  have d := oddD hn h
  split at e <;> simp_all only [true_iff, false_iff] <;> omega

theorem phase (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (i l a : ℕ)
    (ha : a ∣ D n s / Nat.gcd (D n s) (F n s 0)) :
    let g := Nat.gcd (D n s) (F n s 0)
    F n s i % (g*a) = F n s (i+l) % (g*a) ↔ 2^l % a = 3^W n s i l % a := by
  let d := D n s
  let g := Nat.gcd (D n s) (F n s 0)
  have hd : 0 < d := Nat.sub_pos_of_lt h
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have e := gap hd ((cop2 hn h).pow_left l) (arc hn hs h i l)
  rw [sameG hn hs hw h i] at e
  have dv : g*a ∣ d := (Nat.mul_dvd_mul_left g ha).trans
    (dvd_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)))
  change F n s i ≡ F n s (i+l) [MOD g*a] ↔ 2^l ≡ 3^W n s i l [MOD a]
  rw [← deltaDvd,← deltaDvd]
  constructor
  · intro m
    have dv' := Nat.dvd_gcd dv m
    rw [e] at dv'
    exact dvd_trans (Nat.dvd_of_mul_dvd_mul_left gp dv') (Nat.gcd_dvd_right _ _)
  intro m
  have dv' := Nat.mul_dvd_mul_left g (Nat.dvd_gcd ha m)
  rw [← e] at dv'
  exact dvd_trans dv' (Nat.gcd_dvd_right _ _)

theorem costBound (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (a A B C v : ℕ)
    (ha : a ∣ D n s / Nat.gcd (D n s) (F n s 0))
    (cost : ∀ l w : ℕ, 1 ≤ l → l ≤ (R n s).card → w ≤ l →
      2^l % a = 3^w % a → C ≤ A*l + B*w) :
    let p := (R n s).card
    let k := ((range p) ∩ s).card
    let g := Nat.gcd (D n s) (F n s 0)
    C * ((range p).filter fun i => F n s i % (g*a) = v).card ≤ A*p+B*k := by
  let p := (R n s).card
  let g := Nat.gcd (D n s) (F n s 0)
  let w (i : ℕ) := A + if i % n ∈ s then B else 0
  let P (i : ℕ) := F n s i % (g*a) = v
  have hp : 0 < p := (returns hn hs h).1
  have le : p ≤ n := Nat.le_of_dvd hn (returns hn hs h).2.1
  have pw (i : ℕ) : w (i+p) = w i := by
    simp only [w,parity hn hs h, show F n s (i+p) = F n s i from rotate hn hs h i]
  have eq : (∑ i ∈ range p, w i) = A*p + B*((range p) ∩ s).card := by
    simpa only [w,zero_add,firstW p le] using wtSum n s A B 0 p
  have pp (i : ℕ) : P (i+p) ↔ P i := by unfold P p;rw [rotate hn hs h]
  refine (cyclicCost p hp w P C pw pp ?_).trans_eq eq
  intro i l h1 hl hpl h2
  unfold w
  rw [wtSum]
  exact cost l _ hl hpl (Wle _ _ _ _)
    ((phase hn hs hw h i l a ha).mp (Eq.trans h1 (Eq.symm h2)))
end Rot26

namespace Rot26
open Finset

def pairs (p : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range p, ∑ j ∈ range p, if f i = f j then 1 else 0

theorem pairsEq (p : ℕ) (f : ℕ → ℕ) :
    pairs p f = ∑ v ∈ (range p).image f, (((range p).filter (fun i => f i = v)).card)^2 := by
  have hm : ∀ i ∈ range p, f i ∈ (range p).image f := fun i hi => mem_image_of_mem f hi
  unfold pairs
  rw [← sum_fiberwise_of_maps_to (g := f) hm]
  refine sum_congr rfl fun v _ => ?_
  rw [pow_two, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2, sum_boole]
  simp [eq_comm]

theorem sumFib (p : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ (range p).image f, ((range p).filter (fun i => f i = v)).card) = p := by
  have hm : ∀ i ∈ range p, f i ∈ (range p).image f := fun i hi => mem_image_of_mem f hi
  simpa using (sum_fiberwise_of_maps_to (g := f) hm (fun _ => (1 : ℕ)))

end Rot26



namespace Rot26
open Finset

def energy (d : ℕ) (S : Finset ℕ) := ∑ x ∈ S, ∑ y ∈ S, Nat.gcd d (delta x y)

private theorem gcdDelta (g q x y : ℕ) (hg : 0 < g) (hq : 0 < q) (hx : g ∣ x) (hy : g ∣ y) :
    Nat.gcd (g*q) (delta x y) =
      g * ∑ a ∈ Nat.divisors q, if x % (g*a) = y % (g*a) then Nat.totient a else 0 := by
  have hd : g ∣ delta x y := (deltaDvd g x y).mpr
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
  have hp : 0 < Nat.gcd q (delta x y / g) := Nat.gcd_pos_of_pos_left _ hq
  have hdiv (a : ℕ) : a ∣ delta x y / g ↔ g*a ∣ delta x y := by
    rw [← Nat.mul_dvd_mul_iff_left hg, Nat.mul_div_cancel' hd]
  have hs : (Nat.gcd q (delta x y / g)).divisors =
      q.divisors.filter (fun a => x % (g*a) = y % (g*a)) := by
    ext a
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      hdiv, deltaDvd]
    rw [and_iff_left hp.ne', and_iff_left hq.ne']
    rfl
  calc
    _ = g * Nat.gcd q (delta x y / g) := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hd]
    _ = g * ((Nat.gcd q (delta x y / g)).divisors.sum Nat.totient) :=
      congrArg (fun n => g * n) (Nat.sum_totient _).symm
    _ = _ := by rw [hs, sum_filter]

theorem decomp (g q p : ℕ) (hg : 0 < g) (hq : 0 < q) (f : ℕ → ℕ)
    (inj : Set.InjOn f (range p)) (div : ∀ i, g ∣ f i) :
    energy (g*q) ((range p).image f) =
      g * ∑ a ∈ Nat.divisors q, Nat.totient a * pairs p (fun i => f i % (g*a)) := by
  have one (i j : ℕ) := gcdDelta g q (f i) (f j) hg hq (div i) (div j)
  have swap (i : ℕ) :
      (∑ j ∈ range p, ∑ a ∈ Nat.divisors q,
        if f i % (g*a) = f j % (g*a) then Nat.totient a else 0) =
      ∑ a ∈ Nat.divisors q, ∑ j ∈ range p,
        if f i % (g*a) = f j % (g*a) then Nat.totient a else 0 := sum_comm
  unfold energy
  simp_rw [sum_image inj, one, ← mul_sum, swap]
  rw [sum_comm]
  simp only [pairs, mul_sum, mul_ite, mul_one, mul_zero]

end Rot26



namespace Rot26
open Finset

def Nhit (n : ℕ) (s : Finset ℕ) (a : ℕ) :=
  (range (R n s).card).sum fun l =>
    ((range (R n s).card).filter (fun i => 2^l % a = 3^(W n s i l) % a)).card

private theorem sumPhase (p : ℕ) (f : ℕ → ℕ) (per : ∀ i, f (i+p) = f i) (j : ℕ) :
    (∑ i ∈ range p, f (j+i)) = ∑ i ∈ range p, f i := by
  have e := sum_range_add f j p
  rw [Nat.add_comm j p, sum_range_add] at e
  have h : (∑ i ∈ range j, f (p+i)) = ∑ i ∈ range j, f i :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm, per]
  rw [h, Nat.add_comm (∑ i ∈ range p, f i)] at e
  exact Nat.add_left_cancel e.symm

theorem hitPairs {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (a : ℕ)
    (ha : a ∣ D n s / Nat.gcd (D n s) (F n s 0)) :
    Nhit n s a = pairs (R n s).card (fun i => F n s i % (Nat.gcd (D n s) (F n s 0)*a)) := by
  let p := (R n s).card
  let f (i : ℕ) := F n s i % (Nat.gcd (D n s) (F n s 0)*a)
  have per (i : ℕ) : f (i+p) = f i := by unfold f p; rw [rotate hn hs h]
  calc
    _ = ∑ l ∈ range p, ∑ i ∈ range p, if f i = f (i+l) then 1 else 0 := by
      refine sum_congr rfl fun l _ => ?_
      rw [sum_boole]
      congr 1
      ext i
      rw [mem_filter, mem_filter]
      exact and_congr_right fun _ => (phase hn hs hw h i l a ha).symm
    _ = pairs p f := by
      rw [sum_comm, pairs]
      refine sum_congr rfl fun i _ => ?_
      exact sumPhase p (fun j => if f i = f j then 1 else 0) (fun j => by rw [per]) i

end Rot26

namespace Rot26
open Finset

theorem maxPrime (q : ℕ) (N : ℕ → ℕ) (hq : 1 < q) :
    ∃ a, Nat.Prime a ∧ a ∣ q ∧ ∀ b, Nat.Prime b → b ∣ q → N b ≤ N a := by
  obtain ⟨a,ha,h⟩ := Nat.exists_prime_and_dvd hq.ne'
  let P := (Nat.divisors q).filter Nat.Prime
  have eq (b : ℕ) : b ∈ P ↔ Nat.Prime b ∧ b ∣ q := by
    rw [mem_filter, Nat.mem_divisors,and_iff_left (by omega : q ≠ 0), and_comm]
  obtain ⟨i,hi,hh⟩ := exists_max_image P N ⟨a,(eq a).mpr ⟨ha,h⟩⟩
  exact ⟨i,((eq i).mp hi).1,((eq i).mp hi).2,fun b hb dv => hh b ((eq b).mpr ⟨hb,dv⟩)⟩

theorem numerical (q g p a M : ℕ) (N : ℕ → ℕ) (hq : 1 < q) (hg : 0 < g)
    (ha : Nat.Prime a) (da : a ∣ q) (h1 : N 1 = p^2)
    (best : ∀ b, Nat.Prime b → b ∣ q → N b ≤ N a)
    (anti : ∀ b c : ℕ, b ∣ c → N c ≤ N b)
    (zero : M = 0 → ∀ b, 1 < b → b ∣ q → N b = N q)
    (cov : M + ((Nat.divisors q).filter Nat.Prime).card * N q ≤
      ∑ i ∈ (Nat.divisors q).filter Nat.Prime, N i) :
    let r := ((Nat.divisors q).filter Nat.Prime).card
    let Y := g * ∑ i ∈ Nat.divisors q, Nat.totient i * N i
    let A := g * (p^2 + (q-1)*N a)
    r * Y + g * Nat.totient q * M ≤ r * A ∧ (Y = A ↔ M = 0) := by
  let P := (Nat.divisors q).filter Nat.Prime
  let S := ((Nat.divisors q).erase 1).erase q
  let f := Nat.totient
  let T := ∑ i ∈ S, f i
  let U := ∑ i ∈ S, f i * N i
  have h0 : q ≠ 0 := by omega
  have splitSum (u : ℕ → ℕ) :
      (∑ i ∈ Nat.divisors q, u i) = (∑ i ∈ S, u i) + u q + u 1 := by
    unfold S
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hq.ne',Nat.mem_divisors.mpr ⟨dvd_refl _,h0⟩⟩),
      sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd _,h0⟩)]
  have hf : q - 1 = T + f q := by
    have e := splitSum f
    unfold f at e
    rw [Nat.sum_totient,Nat.totient_one] at e
    unfold T f
    omega
  have hs (i : ℕ) (hi : i ∈ S) : 1 < i ∧ i ∣ q := by
    obtain ⟨_,he⟩ := mem_erase.mp hi
    obtain ⟨ne,hd⟩ := mem_erase.mp he
    have := Nat.pos_of_mem_divisors hd
    exact ⟨by omega,(Nat.mem_divisors.mp hd).1⟩
  have u : U ≤ T*N a := by
    unfold U T
    rw [sum_mul]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    obtain ⟨lt,dv⟩ := hs i hi
    obtain ⟨b,hb,bd⟩ := Nat.exists_prime_and_dvd lt.ne'
    exact (anti b i bd).trans (best b hb (dvd_trans bd dv))
  have y : M + P.card*N q ≤ P.card*N a := by
    refine cov.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => best i (mem_filter.mp hi).2
      (Nat.mem_divisors.mp (mem_filter.mp hi).1).1
  dsimp only
  rw [splitSum (fun i => Nat.totient i * N i), h1, Nat.totient_one, one_mul, hf]
  change P.card * (g*(U + f q*N q + p^2)) + g*f q*M ≤ P.card*(g*(p^2+(T+f q)*N a)) ∧
    (g*(U+f q*N q+p^2) = g*(p^2+(T+f q)*N a) ↔ M = 0)
  have ub : P.card * (g*(U + f q*N q + p^2)) + g*f q*M ≤ P.card*(g*(p^2+(T+f q)*N a)) := by
    linarith only [Nat.mul_le_mul_left (P.card*g) u, Nat.mul_le_mul_left (g*f q) y]
  refine ⟨ub,?_,?_⟩
  · intro e
    rw [e] at ub
    have nz : 0 < g * f q := Nat.mul_pos hg (Nat.totient_pos.mpr (by omega))
    by_contra! h
    have := Nat.mul_pos nz (Nat.pos_of_ne_zero h)
    omega
  intro z
  have ue : U = T*N a := by
    unfold U T
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [zero z i (hs i hi).1 (hs i hi).2,zero z a ha.one_lt da]
  rw [ue,zero z a ha.one_lt da]
  ring
end Rot26


namespace Rot26

private theorem fourDvd {h x : ℕ} (hx : 2^h ≡ 3^x [MOD 13]) : 4 ∣ h := by
  have cube : 8^h ≡ 1 [MOD 13] := by
    have e := hx.pow 3
    rw [pow_right_comm 2 h 3, pow_right_comm 3 x 3] at e
    have f := (show 3^3 ≡ 1 [MOD 13] by decide).pow x
    rw [one_pow] at f
    exact e.trans f
  have period := (show 8^4 ≡ 1 [MOD 13] by decide).pow (h / 4)
  rw [one_pow] at period
  have reduction : 8^h ≡ 8^(h % 4) [MOD 13] := by
    calc
      _ = 8^(h % 4 + 4*(h / 4)) := congrArg (fun k : ℕ => 8^k) (Nat.mod_add_div h 4).symm
      _ ≡ 8^(h % 4) [MOD 13] := by
        rw [pow_add,pow_mul]
        simpa only [mul_one] using period.mul_left (8^(h % 4))
  have check : ∀ j : Fin 4, 8^j.val ≡ 1 [MOD 13] → j.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (check ⟨h % 4, Nat.mod_lt h (by decide)⟩
    (reduction.symm.trans cube))

theorem separation {a : ℕ} (hp : Nat.Prime a) (h2 : Nat.Coprime 2 a) (h3 : Nat.Coprime 3 a)
    (h x y : ℕ) (hlt : x < y) (hx : 2^h % a = 3^x % a) (hy : 2^h % a = 3^y % a) :
    x+3 ≤ y ∧ (y = x+3 → (a = 13 ∧ 4 ∣ h)) := by
  have eq : 3^x * 1 ≡ 3^x * 3^(y-x) [MOD a] := by
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact hx.symm.trans hy
  have unit : 1 ≡ 3^(y-x) [MOD a] := eq.cancel_left_of_coprime (h3.pow_left x).symm
  have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow (y-x) 3 (by decide))).mp unit
  have ne : ¬ a ∣ 2 := fun hd => hp.ne_one (h2.symm.eq_one_of_dvd hd)
  constructor
  · by_contra! bad
    rcases (show y-x = 1 ∨ y-x = 2 by omega) with e | e
    · rw [e] at div
      exact ne div
    · rw [e] at div
      exact ne (hp.dvd_of_dvd_pow (show a ∣ 2^3 from div))
  · intro e
    rw [e, Nat.add_sub_cancel_left] at div
    have h13 : a ∣ 13 := (hp.dvd_mul.mp (show a ∣ 2*13 from div)).resolve_left ne
    have ha := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13
    refine ⟨ha, ?_⟩
    rw [ha] at hx
    exact fourDvd (x := x) hx

end Rot26



namespace Rot26
open Finset

def mid (d g : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ S, (S.filter (fun y => g < Nat.gcd d (delta x y) ∧ Nat.gcd d (delta x y) < d)).card

private theorem coverOne (g q x y : ℕ) (hg : 0 < g) (hq : 1 < q) (hx : g ∣ x) (hy : g ∣ y) :
    let P := (Nat.divisors q).filter Nat.Prime
    let H := Nat.gcd (g*q) (delta x y)
    (if g < H ∧ H < g*q then 1 else 0) +
      P.card * (if x % (g*q) = y % (g*q) then 1 else 0) ≤
      ∑ a ∈ P, if x % (g*a) = y % (g*a) then 1 else 0 := by
  intro P H
  by_cases full : x % (g*q) = y % (g*q)
  · have hd := (deltaDvd _ x y).mpr full
    have he : H = g*q := Nat.gcd_eq_left hd
    have hall (a : ℕ) (ha : a ∈ P) : x % (g*a) = y % (g*a) := by
      have hdv := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
      exact (deltaDvd _ x y).mp ((Nat.mul_dvd_mul_left g hdv).trans hd)
    rw [ite_eq_left full, mul_one, he, ite_eq_right (fun h => (lt_irrefl _) h.2), zero_add]
    rw [sum_boole, filter_true_of_mem hall, Nat.cast_id]
  rw [ite_eq_right full, mul_zero, add_zero]
  split
  · next h =>
    have hdiv : g ∣ delta x y := (deltaDvd _ x y).mpr
      ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
    have hgH : g ∣ H := Nat.dvd_gcd (dvd_mul_right _ _) hdiv
    obtain ⟨k, hk⟩ := hgH
    have hne : k ≠ 1 := by
      intro e
      rw [e, mul_one] at hk
      exact h.1.ne hk.symm
    obtain ⟨a, ha, hak⟩ := Nat.exists_prime_and_dvd hne
    have hmul : g*a ∣ H := hk.symm ▸ Nat.mul_dvd_mul_left g hak
    have haq := Nat.dvd_of_mul_dvd_mul_left hg (hmul.trans (Nat.gcd_dvd_left _ _))
    have haP : a ∈ P := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨haq, by omega⟩, ha⟩
    have hit : x % (g*a) = y % (g*a) :=
      (deltaDvd _ x y).mp (hmul.trans (Nat.gcd_dvd_right _ _))
    rw [sum_boole]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨haP, hit⟩⟩
  · exact Nat.zero_le _

theorem cover (g q p : ℕ) (hg : 0 < g) (hq : 1 < q) (f : ℕ → ℕ)
    (inj : Set.InjOn f (range p)) (div : ∀ i, g ∣ f i) :
    let P := (Nat.divisors q).filter Nat.Prime
    let N (a : ℕ) := pairs p (fun i => f i % (g*a))
    mid (g*q) g ((range p).image f) + P.card * N q ≤ ∑ a ∈ P, N a := by
  intro P N
  have hmid : mid (g*q) g ((range p).image f) =
      ∑ i ∈ range p, ∑ j ∈ range p,
        if g < Nat.gcd (g*q) (delta (f i) (f j)) ∧
            Nat.gcd (g*q) (delta (f i) (f j)) < g*q then 1 else 0 := by
    rw [mid, sum_image inj]
    refine sum_congr rfl fun i _ => ?_
    rw [filter_image, card_image_of_injOn, sum_boole, Nat.cast_id]
    exact fun _ hu _ hv => inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
  rw [hmid]
  unfold N pairs
  rw [mul_sum, ← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun j _ => coverOne g q _ _ hg hq (div i) (div j)

theorem coverZero (g q p : ℕ) (hg : 0 < g) (hq : 1 < q) (f : ℕ → ℕ)
    (inj : Set.InjOn f (range p)) (zero : mid (g*q) g ((range p).image f) = 0)
    (a : ℕ) (ha : 1 < a) (dv : a ∣ q) :
    pairs p (fun i => f i % (g*a)) = pairs p (fun i => f i % (g*q)) := by
  have hd : 0 < g*q := Nat.mul_pos hg (by omega)
  have sub := Nat.mul_dvd_mul_left g dv
  unfold pairs
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have iffHit : f i % (g*a) = f j % (g*a) ↔ f i % (g*q) = f j % (g*q) := by
    constructor
    · intro hit
      let H := Nat.gcd (g*q) (delta (f i) (f j))
      have hlo : g*a ∣ H := Nat.dvd_gcd sub ((deltaDvd _ _ _).mpr hit)
      have hhi : H ≤ g*q := Nat.gcd_le_left _ hd
      by_cases eq : H = g*q
      · exact (deltaDvd _ _ _).mp (eq ▸ (show H ∣ delta (f i) (f j) from Nat.gcd_dvd_right _ _))
      have hlt : g < H := by
        have hg' : g < g*a := by simpa using Nat.mul_lt_mul_of_pos_left ha hg
        exact hg'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) hlo)
      have pos : 0 < mid (g*q) g ((range p).image f) := by
        rw [mid, sum_image inj]
        refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, ?_⟩
        exact card_pos.mpr ⟨f j, mem_filter.mpr ⟨mem_image_of_mem f hj, hlt, lt_of_le_of_ne hhi eq⟩⟩
      exact (pos.ne' zero).elim
    · exact fun hit => (deltaDvd _ _ _).mp (sub.trans ((deltaDvd _ _ _).mpr hit))
  simp only [iffHit]

end Rot26


open Rot26 Finset
theorem Conjectures.Collatz.IntegerPrimeWitness : (by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); 1 < q → let g := Nat.gcd d (F n s 0); let W : ℕ → ℕ → ℕ := fun i h => ((Finset.range h).filter (fun j => (i+j) % n ∈ s)).card; let N : ℕ → ℕ := fun a => (Finset.range p).sum (fun h => ((Finset.range p).filter (fun i => 2^h % a = 3^(W i h) % a)).card); let r := ((Nat.divisors q).filter (fun b => Nat.Prime b)).card; let H : ℕ → ℕ → ℕ := fun u v => Nat.gcd d ((u-v)+(v-u)); let M := (R n s).sum (fun u => ((R n s).filter (fun v => g < H u v ∧ H u v < d)).card); ∃ a : ℕ, Nat.Prime a ∧ a ∣ q ∧ (∀ b : ℕ, Nat.Prime b → b ∣ q → N b ≤ N a) ∧ (let A := g * (p^2 + (q-1)*N a); r * E d (R n s) + g * Nat.totient q * M ≤ r * A ∧ ((E d (R n s) = A) ↔ (M = 0))) ∧ (∀ h x y : ℕ, x < y → 2^h % a = 3^x % a → 2^h % a = 3^y % a → x+3 ≤ y ∧ (y = x+3 → (a = 13 ∧ 4 ∣ h))))) := by
  classical
  dsimp only
  intro n s hn hs hw h hq
  let d := D n s
  let g := Nat.gcd d (F n s 0)
  let q := d/g
  let p := (R n s).card
  let r := ((Nat.divisors q).filter Nat.Prime).card
  let N (a : ℕ) := pairs p (fun i => F n s i % (g*a))
  have hd : 0 < d := Nat.sub_pos_of_lt h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  change 1 < q at hq
  have fact : g*q = D n s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have div (i : ℕ) : g ∣ F n s i := by
    unfold g d
    rw [← sameG hn hs hw h i]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨a,pa,da,best⟩ := maxPrime q N hq
  have ad : a ∣ D n s := da.trans ⟨g,((mul_comm q g).trans fact).symm⟩
  have he (b : ℕ) (db : b ∣ q) : Nhit n s b = N b := hitPairs hn hs hw h b db
  have one : N 1 = p^2 := by
    have z (i : ℕ) : F n s i % g = 0 := Nat.mod_eq_zero_of_dvd (div i)
    simp [N,pairs,z,pow_two]
  have anti (b c : ℕ) (dv : b ∣ c) : N c ≤ N b := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · next e =>
      have eq : F n s i ≡ F n s j [MOD g*c] := e
      exact le_of_eq (ite_eq_left (show F n s i % (g*b) = F n s j % (g*b)
        from eq.of_dvd (Nat.mul_dvd_mul_left _ dv))).symm
    exact Nat.zero_le _
  obtain ⟨_,_,_,im,inj⟩ := returns hn hs h
  have eqE : energy d (R n s) = g * ∑ b ∈ Nat.divisors q, Nat.totient b * N b := by
    have e := decomp g q p hg (by omega) (F n s) inj div
    rw [fact, ← im] at e
    exact e
  let M := mid (g*q) g ((range p).image (F n s))
  have num := numerical q g p a M N hq hg pa da one best anti
    (fun z => coverZero g q p hg hq (F n s) inj z) (cover g q p hg hq (F n s) inj div)
  have me : M = mid d g (R n s) := by unfold M p; rw [fact,← im]
  change ∃ a : ℕ, Nat.Prime a ∧ a ∣ q ∧
    (∀ b, Nat.Prime b → b ∣ q → Nhit n s b ≤ Nhit n s a) ∧
    (let A := g * (p^2 + (q-1)*Nhit n s a)
     r * energy d (R n s) + g * Nat.totient q * mid d g (R n s) ≤ r * A ∧
       (energy d (R n s) = A ↔ mid d g (R n s) = 0)) ∧ _
  refine ⟨a,pa,da,fun b hb db => ?_,?_,separation pa ((cop2 hn h).of_dvd_right ad)
    ((cop3 hw h).of_dvd_right ad)⟩
  · rw [he b db,he a da]
    exact best b hb db
  dsimp only
  rw [he a da, eqE, ← me]
  exact num
