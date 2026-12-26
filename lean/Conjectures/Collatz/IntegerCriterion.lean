import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient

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

private theorem oddRepeat (p : ℕ) (f : ℕ → ℕ) (per : ∀ i, f (i+p) = f i) (k : ℕ) :
    (∑ i ∈ range (p*k), f i) = k * ∑ i ∈ range p, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (p*k) p, sum_range_add, Nat.succ_mul]
    have eq : (∑ i ∈ range (p*k), f (p+i)) = ∑ i ∈ range (p*k), f i :=
      sum_congr rfl fun i _ => by rw [Nat.add_comm, per]
    rw [eq, ih, Nat.add_comm]

theorem lowOdds {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) :
    3 * ((range (R n s).card) ∩ s).card ≤ 2 * (R n s).card := by
  have all : 3 * s.card < 2 * n := by
    by_contra! bad
    have he : 2^(n*2) ≤ 3^(s.card*2) := by
      calc
        _ = 2^(2*n) := by rw [Nat.mul_comm n 2]
        _ ≤ 2^(3*s.card) := Nat.pow_le_pow_right (by decide) bad
        _ ≤ 3^(2*s.card) := by
          rw [pow_mul, pow_mul]
          exact Nat.pow_le_pow_left (by decide) _
        _ = _ := by rw [Nat.mul_comm 2 s.card]
    rw [pow_mul, pow_mul] at he
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge he
  let p := (R n s).card
  let f (i : ℕ) := if i % n ∈ s then 1 else 0
  have per (i : ℕ) : f (i+p) = f i := by
    simp only [f, parity hn hs h, show F n s (i+p) = F n s i from rotate hn hs h i]
  have count (m : ℕ) (hm : m ≤ n) : (∑ i ∈ range m, f i) = ((range m) ∩ s).card := by
    simpa only [f, Nat.zero_add, firstW m hm, Nat.zero_mul, Nat.one_mul]
      using wtSum n s 0 1 0 m
  have hd : p ∣ n := (returns hn hs h).2.1
  obtain ⟨k, hk⟩ := hd
  have kp : 0 < k := by
    by_contra! he
    have eq : k = 0 := by omega
    rw [eq, Nat.mul_zero] at hk
    omega
  have eq := oddRepeat p f per k
  rw [← hk, count n le_rfl, inter_eq_right.mpr hs, count p (Nat.le_of_dvd hn ⟨k,hk⟩)] at eq
  rw [eq, hk, Nat.mul_left_comm 3 k, Nat.mul_comm p k, Nat.mul_left_comm 2 k] at all
  exact Nat.le_of_mul_le_mul_left all.le kp

end Rot26

namespace Rot26
open Finset

private theorem smallGap {q l w : ℕ} (hq : 5 < q) (hl : 1 ≤ l) (hw : w ≤ l)
    (he : 2^l % q = 3^w % q) : 3 ≤ l := by
  by_contra! bad
  have hd := (deltaDvd q (2^l) (3^w)).mpr he
  have both : 0 < delta (2^l) (3^w) ∧ delta (2^l) (3^w) ≤ 5 := by
    interval_cases l <;> interval_cases w <;> decide
  exact hq.not_ge ((Nat.le_of_dvd both.1 hd).trans both.2)

private theorem fiveGap {l w : ℕ} (hl : 1 ≤ l) (hw : w ≤ l)
    (he : 2^l % 5 = 3^w % 5) : 4 ≤ l + w := by
  by_contra! bad
  have : l ≤ 3 := by omega
  interval_cases l <;> interval_cases w <;> norm_num at he <;> omega

theorem charge {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (nd : ¬ D n s ∣ F n s 0) (v : ℕ) :
    let p := (R n s).card
    12 * ((range p).filter fun i => F n s i % D n s = v).card ≤ 5 * p := by
  let d := D n s
  let g := Nat.gcd d (F n s 0)
  let q := d/g
  let p := (R n s).card
  let k := ((range p) ∩ s).card
  have hd : 0 < d := Nat.sub_pos_of_lt h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg
  have fact : g*q = D n s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ge : 5 ≤ q := by
    have dv : q ∣ D n s := ⟨g,(mul_comm q g).trans fact |>.symm⟩
    have cop := (cop2 hn h).of_dvd_right dv
    have cop' := (cop3 hw h).of_dvd_right dv
    have n1 : q ≠ 1 := by
      intro e
      rw [e,mul_one] at fact
      apply nd
      have d' : g ∣ F n s 0 := Nat.gcd_dvd_right _ _
      exact fact ▸ d'
    by_contra! b
    interval_cases q <;> contradiction
  have bound (b c : ℕ) (key : ∀ l w : ℕ, 1 ≤ l → l ≤ p → w ≤ l →
      2^l % q = 3^w % q → c ≤ 1*l + b*w) :
      c * ((range p).filter fun i => F n s i % D n s = v).card ≤ p + b*k := by
    have a := costBound hn hs hw h q 1 b c v (dvd_refl _) key
    dsimp only at a
    rw [fact,one_mul] at a
    exact a
  change 12 * ((range p).filter fun i => F n s i % D n s = v).card ≤ 5 * p
  rcases ge.eq_or_lt with e|e
  · have upper : 3*k ≤ 2*p := lowOdds hn hs h
    have a := bound 1 4 fun l w hl _ hw he => by
      rw [← e] at he
      simpa using fiveGap hl hw he
    omega
  have a := bound 0 3 fun l w hl _ hw he => by simpa using smallGap e hl hw he
  omega

end Rot26


namespace Rot26
open Finset

private theorem capStep (L s b : ℕ) (hl : 0 < L) (hb : b ≤ L) :
    s / L * L^2 + (s % L)^2 + b^2 ≤ (s+b) / L * L^2 + ((s+b) % L)^2 := by
  let q := s / L
  let a := s % L
  have ha : a < L := Nat.mod_lt _ hl
  have es : a + L*q = s := Nat.mod_add_div _ _
  have norm (r k : ℕ) (hr : r < L) (he : s+b = r + L*k) :
      (s+b) / L * L^2 + ((s+b) % L)^2 = k * L^2 + r^2 := by
    rw [he, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hr, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  change q * L^2 + a^2 + b^2 ≤ _
  by_cases h : a+b < L
  · rw [norm (a+b) q h (by omega)]
    calc
      _ ≤ q * L^2 + a^2 + b^2 + 2*a*b := Nat.le_add_right _ _
      _ = _ := by ring
  · let r := a+b-L
    have hr : r < L := by omega
    rw [norm r (q+1) hr (by rw [Nat.mul_add, Nat.mul_one]; omega)]
    let u := L-a
    let v := L-b
    have ea : a = r+v := by omega
    have eb : b = r+u := by omega
    have el : L = r+u+v := by omega
    calc
      _ ≤ q * L^2 + a^2 + b^2 + 2*u*v := Nat.le_add_right _ _
      _ = _ := by rw [ea, eb, el]; ring

theorem capSq {ι : Type} (S : Finset ι) (f : ι → ℕ) (L : ℕ)
    (hl : 0 < L) (h : ∀ i ∈ S, f i ≤ L) :
    (∑ i ∈ S, (f i)^2) ≤ ((∑ i ∈ S, f i) / L)*L^2 + ((∑ i ∈ S, f i) % L)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hb := h x (mem_insert_self x S)
    have hS := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [sum_insert hx, sum_insert hx, Nat.add_comm (f x) _, Nat.add_comm ((f x)^2) _]
    refine le_trans ?_ (capStep L _ (f x) hl hb)
    omega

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

private theorem gcdSmall {d x y : ℕ} (hd : 0 < d) (h2 : Nat.Coprime 2 d)
    (h3 : Nat.Coprime 3 d) (hne : x % d ≠ y % d) :
    5 * Nat.gcd d (delta x y) ≤ d := by
  have notTwo : ¬ 2 ∣ d := by
    intro ht
    have e := h2.gcd_eq_one
    rw [Nat.gcd_eq_left ht] at e
    omega
  have notThree : ¬ 3 ∣ d := by
    intro ht
    have e := h3.gcd_eq_one
    rw [Nat.gcd_eq_left ht] at e
    omega
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left d (delta x y)
  have kd : k ∣ d := ⟨_, hk.trans (Nat.mul_comm _ _)⟩
  have k0 : k ≠ 0 := by
    intro e
    rw [e,mul_zero] at hk
    exact hd.ne' hk
  have k1 : k ≠ 1 := by
    intro e
    rw [e,mul_one] at hk
    apply hne
    apply (deltaDvd d x y).mp
    rw [hk]
    exact Nat.gcd_dvd_right _ _
  have k2 : k ≠ 2 := fun e => notTwo (e ▸ kd)
  have k3 : k ≠ 3 := fun e => notThree (e ▸ kd)
  have k4 : k ≠ 4 := by
    intro e
    rw [e] at kd
    omega
  have kl : 5 ≤ k := by omega
  exact (Nat.mul_le_mul_right _ kl).trans_eq ((Nat.mul_comm _ _).trans hk.symm)

theorem halfOf (d p : ℕ) (hd : 0 < d) (h2 : Nat.Coprime 2 d) (h3 : Nat.Coprime 3 d)
    (f : ℕ → ℕ) (inj : Set.InjOn f (range p)) (h : 8*pairs p (fun i => f i % d) ≤ 3*p^2) :
    2 * energy d ((range p).image f) ≤ d * p^2 := by
  have term (i j : ℕ) :
      5 * Nat.gcd d (delta (f i) (f j)) ≤ d + 4*d*(if f i % d = f j % d then 1 else 0) := by
    by_cases e : f i % d = f j % d
    · rw [ite_eq_left e, mul_one, Nat.gcd_eq_left ((deltaDvd d (f i) (f j)).mpr e)]
      omega
    · rw [ite_eq_right e, mul_zero, add_zero]
      exact gcdSmall hd h2 h3 e
  have hs : 5 * energy d ((range p).image f) ≤ d * p^2 + 4*d*pairs p (fun i => f i % d) := by
    calc
      _ = ∑ i ∈ range p, ∑ j ∈ range p, 5 * Nat.gcd d (delta (f i) (f j)) := by
        unfold energy
        simp_rw [sum_image inj, mul_sum]
      _ ≤ ∑ i ∈ range p, ∑ j ∈ range p, (d + 4*d*(if f i % d = f j % d then 1 else 0)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => term i j
      _ = _ := by
        simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
        rw [pairs]
        ring
  have ht := Nat.mul_le_mul_left d h
  rw [mul_left_comm d 8, mul_left_comm d 3] at ht
  rw [mul_assoc 4] at hs
  omega

end Rot26


namespace Rot26
open Finset

theorem pairsCap (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ)
    (h : ∀ v, 12 * ((range p).filter (fun i => f i = v)).card ≤ 5 * p) :
    8 * pairs p f ≤ 3 * p^2 := by
  let w (v : ℕ) := 12 * ((range p).filter (fun i => f i = v)).card
  have hl : 0 < 5*p := by omega
  have hr : 2*p < 5*p := by omega
  have total : (∑ v ∈ (range p).image f, w v) = 2*p + 5*p*2 := by
    unfold w
    rw [← mul_sum, sumFib]
    omega
  have sq : (∑ v ∈ (range p).image f, (w v)^2) = 18 * (8 * pairs p f) := by
    unfold w
    simp only [mul_pow, ← mul_sum, ← pairsEq]
    ring
  have bound := capSq ((range p).image f) w (5*p) hl (fun v _ => h v)
  rw [sq, total, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at bound
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 18)
  exact bound.trans_eq (by ring)

end Rot26

namespace Rot26
open Finset

theorem fullEnergy {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) (dv : D n s ∣ F n s 0) :
    energy (D n s) (R n s) = D n s * (R n s).card^2 := by
  have div (x : ℕ) (hx : x ∈ R n s) : D n s ∣ x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hg := sameG hn hs hw h i
    rw [Nat.gcd_eq_left dv] at hg
    exact hg ▸ Nat.gcd_dvd_right _ _
  have eq (x : ℕ) (hx : x ∈ R n s) (y : ℕ) (hy : y ∈ R n s) :
      Nat.gcd (D n s) (delta x y) = D n s := by
    exact Nat.gcd_eq_left ((deltaDvd _ _ _).mpr
      ((Nat.modEq_zero_iff_dvd.mpr (div x hx)).trans (Nat.modEq_zero_iff_dvd.mpr (div y hy)).symm))
  unfold energy
  calc
    _ = ∑ _x ∈ R n s, ∑ _y ∈ R n s, D n s :=
      sum_congr rfl fun x hx => sum_congr rfl (eq x hx)
    _ = _ := by rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,pow_two];ac_rfl

theorem half {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (hw : 0 < s.card) (h : 3^s.card < 2^n) :
    (2 * energy (D n s) (R n s) ≤ D n s * (R n s).card^2 ↔ ¬ D n s ∣ F n s 0) := by
  obtain ⟨hp,_,_,im,inj⟩ := returns hn hs h
  have hd : 0 < D n s := Nat.sub_pos_of_lt h
  constructor
  · intro a dv
    rw [fullEnergy hn hs hw h dv] at a
    have pos := Nat.mul_pos hd (Nat.pow_pos (n := 2) hp)
    omega
  intro nd
  have b := pairsCap _ hp (fun i => F n s i % D n s) (charge hn hs hw h nd)
  have e := halfOf _ _ hd (cop2 hn h) (cop3 hw h) (F n s) inj b
  rw [← im] at e
  exact e
end Rot26


namespace Rot26
open Finset Function

private def icWord (x n : ℕ) := (range n).filter fun j => T^[j] x % 2 = 1

private def icSum (A : Finset ℕ) :=
  ∑ t ∈ A, 2^t * 3^(A.filter (fun j => t < j)).card

private theorem appendOdd {A : Finset ℕ} {n : ℕ} (ha : A ⊆ range n) :
    icSum (insert n A) = 2^n + 3 * icSum A := by
  have hn : n ∉ A := fun h => (mem_range.mp (ha h)).false
  have he : A.filter (fun j => n < j) = ∅ :=
    filter_false_of_mem fun j hj => (mem_range.mp (ha hj)).not_gt
  unfold icSum
  rw [sum_insert hn, filter_insert, ite_eq_right (lt_irrefl _), he, card_empty,
    pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [filter_insert, ite_eq_left (mem_range.mp (ha ht)), card_insert_of_notMem
    (fun h => hn (mem_filter.mp h).1), pow_succ', mul_left_comm]

private theorem wordValue (x n : ℕ) :
    2^n * T^[n] x = 3^(icWord x n).card * x + icSum (icWord x n) := by
  induction n with
  | zero => simp [icWord, icSum]
  | succ i ih =>
    have hs : icWord x i ⊆ range i := filter_subset _ _
    have hn : i ∉ icWord x i := fun h => (mem_range.mp (hs h)).false
    have ew : icWord x (i+1) =
        if T^[i] x % 2 = 1 then insert i (icWord x i) else icWord x i := by
      rw [icWord, range_add_one, filter_insert]
      rfl
    rw [ew, pow_succ, Nat.mul_assoc, iterate_succ_apply']
    by_cases ho : T^[i] x % 2 = 1
    · have ht : 2*T (T^[i] x) = 3*T^[i] x+1 := by unfold T at ho ⊢; split <;> omega
      rw [ite_eq_left ho, ht, card_insert_of_notMem hn, appendOdd hs, pow_succ' 3,
        Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^i) 3, ih,
        Nat.mul_add, Nat.mul_assoc 3]
      omega
    · have ht : 2*T (T^[i] x) = T^[i] x := by unfold T at ho ⊢; split <;> omega
      rw [ite_eq_right ho, ht, ih]

theorem encode {x n : ℕ} (hx : 0 < x) (hn : 0 < n) (he : T^[n] x = x) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ 0 < s.card ∧ 3^s.card < 2^n ∧
      D n s * x = F n s 0 := by
  let s := icWord x n
  have hs : s ⊆ range n := filter_subset _ _
  have e : 2^n * x = 3^s.card * x + icSum s := by
    simpa only [he] using wordValue x n
  have ne : s.Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz] at e
    simp only [card_empty, pow_zero, one_mul, icSum, sum_empty, Nat.add_zero] at e
    have lt := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hn.ne' (by decide : 1 < 2)) hx
    rw [Nat.one_mul] at lt
    exact lt.ne' e
  have pos : 0 < icSum s :=
    sum_pos (fun _ _ => Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) ne
  have lt : 3^s.card < 2^n :=
    Nat.lt_of_mul_lt_mul_right (show 3^s.card*x < 2^n*x by omega)
  have eu : U n s 0 = s := by
    ext i
    rw [U, mem_filter, Nat.zero_add]
    constructor
    · rintro ⟨hi,hm⟩
      rwa [Nat.mod_eq_of_lt (mem_range.mp hi)] at hm
    · intro hi
      exact ⟨hs hi, by rwa [Nat.mod_eq_of_lt (mem_range.mp (hs hi))]⟩
  refine ⟨s, hs, card_pos.mpr ne, lt, ?_⟩
  rw [D, Nat.sub_mul, e, Nat.add_sub_cancel_left, F, eu]
  rfl

end Rot26

namespace Rot26
open Function Finset

theorem replay {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) {x : ℕ} (eq : D n s * x = F n s 0) (i : ℕ) :
    D n s * T^[i] x = F n s i := by
  induction i with
  | zero => exact eq
  | succ i ih => rw [iterate_succ_apply', ← stepMul (oddD hn h), ih, follows hn hs h]

theorem shortPeriod {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : s ⊆ range n)
    (h : 3^s.card < 2^n) {x : ℕ} (eq : D n s * x = F n s 0) :
    T^[(R n s).card] x = x := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D n s from Nat.sub_pos_of_lt h)
  rw [replay hn hs h eq,eq]
  exact ((returns hn hs h).2.2.1 _).mpr (dvd_refl _)

theorem capNumerator {n B : ℕ} (h : n ≤ B) (s : Finset ℕ) : F n s 0 ≤ B*(2^B*3^B) := by
  let A := U n s 0
  have card : A.card ≤ B := ((card_filter_le _ _).trans_eq (card_range n)).trans h
  calc
    _ ≤ ∑ _i ∈ A, 2^B * 3^B := by
      refine sum_le_sum fun i hi => Nat.mul_le_mul ?_ ?_
      · exact Nat.pow_le_pow_right (by decide) ((mem_range.mp (mem_filter.mp hi).1).le.trans h)
      exact Nat.pow_le_pow_right (by decide) ((card_filter_le _ _).trans card)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ card

end Rot26

open Rot26 Finset Function
theorem Conjectures.Collatz.IntegerCriterion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ((∃ B : ℕ, ∀ x a : ℕ, 0 < x → 0 < a → T^[a] x = x → x ≤ B) ↔ (∃ C : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; 2 * E d (R n s) ≤ d * (p ^ 2 + C))))) := by
  classical
  dsimp only
  constructor
  · rintro ⟨B,hb⟩
    refine ⟨(B+1)^2, fun n s hn hs hw h => ?_⟩
    let d := D n s
    let p := (R n s).card
    have hd : 0 < d := Nat.sub_pos_of_lt h
    change 2*energy d (R n s) ≤ d*(p^2 + (B+1)^2)
    by_cases dv : d ∣ F n s 0
    · obtain ⟨x,hx⟩ := dv
      have hp : 0 < p := (returns hn hs h).1
      have ret : IsPeriodicPt T p x := shortPeriod hn hs h hx.symm
      have sub : R n s ⊆ (range (B+1)).image (fun i => d*i) := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        have eq := replay hn hs h hx.symm i
        have pos : 0 < T^[i] x := Nat.pos_of_ne_zero (fun z => (posF hn hs hw i).ne'
          (by rw [← eq,z,mul_zero]))
        exact mem_image.mpr ⟨T^[i] x,mem_range.mpr (Nat.lt_succ_of_le
          (hb _ p pos hp (ret.apply_iterate i))),eq⟩
      have cap : p ≤ B+1 := (card_le_card sub).trans (card_image_le.trans_eq (card_range _))
      rw [fullEnergy hn hs hw h ⟨x,hx⟩]
      change 2*(d*p^2) ≤ _
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left d (by have := Nat.pow_le_pow_left cap 2; omega)
    exact ((half hn hs hw h).mpr dv).trans (Nat.mul_le_mul_left d (Nat.le_add_right _ _))
  rintro ⟨C,hC⟩
  refine ⟨C*(2^C*3^C),fun x a hx ha he => ?_⟩
  let n := minimalPeriod T x
  have hn : 0 < n := IsPeriodicPt.minimalPeriod_pos ha (show IsPeriodicPt T a x from he)
  obtain ⟨s,hs,hw,h,eq⟩ := encode hx hn iterate_minimalPeriod
  have le := hC n s hn hs hw h
  change 2 * energy (D n s) (R n s) ≤ D n s * ((R n s).card^2+C) at le
  rw [fullEnergy hn hs hw h ⟨x,eq.symm⟩,mul_left_comm] at le
  have hd : 0 < D n s := Nat.sub_pos_of_lt h
  have ub := Nat.le_of_mul_le_mul_left le hd
  have per := shortPeriod hn hs h eq
  have np : n ≤ (R n s).card := IsPeriodicPt.minimalPeriod_le (returns hn hs h).1
    (show IsPeriodicPt T _ x from per)
  have bound : n ≤ C := by
    have hm := Nat.le_self_pow (by decide : 2 ≠ 0) (R n s).card
    omega
  exact (Nat.le_mul_of_pos_left _ hd).trans (eq.le.trans (capNumerator bound s))
