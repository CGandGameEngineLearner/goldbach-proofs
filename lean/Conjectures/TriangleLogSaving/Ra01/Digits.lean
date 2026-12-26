import Conjectures.TriangleLogSaving.Ra01.Packed

/-! Reading base-2^64 digits when the sum of the coefficients is bounded. -/
namespace RAOne.Table
open Finset

variable {α : Type}
def digit (v t : ℕ) := v / base ^ t % base

lemma base_pos : 0 < base := by decide

lemma digit_sum (s : Finset α) (w p : α → ℕ) (hw : (∑ i ∈ s, w i) < base) (t : ℕ) :
    digit (∑ i ∈ s, w i * base ^ p i) t = ∑ i ∈ s, if p i = t then w i else 0 := by
  let a := ∑ i ∈ s, if p i < t then w i * base ^ p i else 0
  let u := ∑ i ∈ s, if p i = t then w i else 0
  let c := ∑ i ∈ s, if t < p i then w i * base ^ (p i - (t+1)) else 0
  have hb := base_pos
  have hu : u < base := by
    refine lt_of_le_of_lt (sum_le_sum ?_) hw
    intro i _
    split <;> simp
  have ha : a < base ^ t := by
    cases t with
    | zero => simp [a]
    | succ n =>
      refine lt_of_le_of_lt (b := (∑ i ∈ s, w i) * base^n) ?_ ?_
      · rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
        · exact Nat.zero_le _
      · rw [pow_succ', mul_comm (∑ i ∈ s, w i), mul_comm base]
        exact Nat.mul_lt_mul_of_pos_left hw (pow_pos hb n)
  have he : (∑ i ∈ s, w i * base ^ p i) = a + base ^ t * (u + base * c) := by
    unfold a u c
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (p i) t with h | h | h
    · simp [h,h.ne,h.not_gt]
    · simp [h, mul_comm]
    · simp only [h.not_gt,h.ne', h, ↓reduceIte, zero_add]
      have eq : base ^ p i = base ^ (t+1) * base ^ (p i - (t+1)) := by
        rw [← pow_add, Nat.add_sub_of_le h]
      rw [eq, pow_succ]
      ring
  rw [digit, he, Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.div_eq_of_lt ha,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

def triple (a b : ℕ) (r : ℕ) := if r = 0 then 1 else if r = 1 then a else b
def slot (k x y r : ℕ) := 3 * ((k+1)*x+y) + r

lemma slot_eq {k x y v z a b : ℕ} (hy : y ≤ k) (hz : z ≤ k) (ha : a < 3) (hb : b < 3) :
    slot k x y a = slot k v z b ↔ x = v ∧ y = z ∧ a = b := by
  unfold slot
  constructor
  · intro h
    have ex : x = v := by
      by_contra he
      rcases lt_or_gt_of_ne he with hh|hh
      · have := Nat.mul_le_mul_left (k+1) hh
        rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
        omega
      · have := Nat.mul_le_mul_left (k+1) hh
        rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
        omega
    subst v
    omega
  · rintro ⟨rfl,rfl,rfl⟩; rfl

lemma digit_triple (s : Finset α) (x y c d : α → ℕ) (k : ℕ)
    (hy : ∀ i ∈ s, y i ≤ k) (hc : (∑ i ∈ s, (1+c i+d i)) < base)
    {N : ℕ} (he : N = ∑ i ∈ s, (1+base*c i+base^2*d i) * word ((k+1)*x i + y i))
    (v z : ℕ) (hz : z ≤ k) {b : ℕ} (hb : b < 3) :
    digit N (slot k v z b) =
      ∑ i ∈ s, if x i = v ∧ y i = z then triple (c i) (d i) b else 0 := by
  let w (p : α × ℕ) := triple (c p.1) (d p.1) p.2
  let f (p : α × ℕ) := slot k (x p.1) (y p.1) p.2
  have hw : (∑ p ∈ s ×ˢ range 3, w p) < base := by
    rw [sum_product]
    simpa [sum_range_succ, w, triple] using hc
  have hu : N = ∑ p ∈ s ×ˢ range 3, w p * base ^ f p := by
    rw [he, sum_product]
    refine sum_congr rfl fun i _ => ?_
    simp [w,f,sum_range_succ,slot,triple,word,pow_add]
    ring
  rw [hu, digit_sum _ w f hw, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem b (mem_range.mpr hb)]
  · simp only [w, f, slot_eq (hy i hi) hz hb hb, and_true]
  · intro a ha hne
    simp only [f, slot_eq (hy i hi) hz (mem_range.mp ha) hb, hne, and_false, ↓reduceIte]

end RAOne.Table
