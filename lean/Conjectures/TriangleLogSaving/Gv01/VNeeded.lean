import Conjectures.TriangleLogSaving.Gv01.VScreen

namespace GV01
open Finset

private theorem bit_shift_has {v t d i : ℕ} {ls : List ℕ}
    (hi : i ∈ ls) (ht : i ≤ t) (hb : v.testBit (d+(t-i)) = true) :
    (anyShift v t ls).testBit d = true := by
  induction ls with
  | nil => simp at hi
  | cons j ls ih =>
    rw [anyShift]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [ite_eq_left ht, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm (t-i),
        hb, Bool.true_or]
    · split
      · rw [Nat.testBit_or, ih h, Bool.or_true]
      · exact ih h

private theorem demands_ok {X Y base d : ℕ} {ls : List ℕ}
    (hb : base.testBit d = true)
    (hh : ∀ t ∈ ls, (supportAt X Y t).testBit d = true) :
    (demands X Y base ls).testBit d = true := by
  induction ls with
  | nil => exact hb
  | cons t ts ih =>
    rw [demands, Nat.testBit_and, hh t (by simp),
      ih (fun u hu => hh u (List.mem_cons_of_mem _ hu)), Bool.true_and]

private theorem head_spec :
    (px.all fun t => decide (t < 62)) = true ∧
    (py.all fun t => decide (t < 62)) = true ∧
    ((List.range 62).all fun i => decide (
      (i ∈ px ↔ (347893405697 : ℕ).testBit i = true) ∧
      (i ∈ py ↔ (587754944350650881 : ℕ).testBit i = true))) = true := by
  decide +kernel

private theorem bit_support {x y : ℕ → ℕ} {d t X Y : ℕ}
    (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1)
    (hpx : ∀ i < 62, i ∈ px ↔ x i = 1)
    (hpy : ∀ i < 62, i ∈ py ↔ y i = 1)
    (hx' : ∀ i < 1999986, X.testBit i = true ↔ x i = 1)
    (hy' : ∀ i < 1999986, Y.testBit i = true ↔ y i = 1)
    (hd' : d+61 < 1999986) (ht : t < 62)
    (hs : (∑ j ∈ range (t+1), (x j * y (d+(t-j)) + y j * x (d+(t-j)))) ≠ 0) :
    (supportAt X Y t).testBit d = true := by
  obtain ⟨j,hj,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hi := mem_range.mp hj
  rw [supportAt, Nat.testBit_or, Bool.or_eq_true]
  by_cases h : x j * y (d+(t-j)) = 0
  · rw [h, zero_add] at he
    have h1 : y j ≠ 0 := fun h0 => he (by rw [h0, zero_mul])
    have h2 : x (d+(t-j)) ≠ 0 := fun h0 => he (by rw [h0, mul_zero])
    exact .inl (bit_shift_has ((hpy j (by omega)).mpr (by have := hy j; omega)) (by omega)
      ((hx' _ (by omega)).mpr (by have := hx (d+(t-j)); omega)))
  · have h1 : x j ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have h2 : y (d+(t-j)) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    exact .inr (bit_shift_has ((hpx j (by omega)).mpr (by have := hx j; omega)) (by omega)
      ((hy' _ (by omega)).mpr (by have := hy (d+(t-j)); omega)))

private theorem keep_block {z d lo len : ℕ} (hd : lo ≤ d) (hl : d-lo < len)
    (h : z.testBit d = true) :
    (((z >>> lo) % (2^len)) <<< lo).testBit d = true := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.add_sub_of_le hd, decide_eq_true hd, decide_eq_true hl, h]
  rfl

theorem central_needed {x y a b : ℕ → ℕ} {d X Y : ℕ}
    (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1) (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (hX : ∀ i < 62, (347893405697 : ℕ).testBit i = true ↔ x i = 1)
    (hY : ∀ i < 62, (587754944350650881 : ℕ).testBit i = true ↔ y i = 1)
    (hp : ∀ i < d, a i = x i ∧ b i = y i)
    (hdiff : a d ≠ x d ∨ b d ≠ y d)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j))
    (hd : 62 ≤ d) (hd' : d+61 < 1999986)
    (hx' : ∀ i < 1999986, X.testBit i = true ↔ x i = 1)
    (hy' : ∀ i < 1999986, Y.testBit i = true ↔ y i = 1) :
    (central X Y).testBit d = true := by
  have hmem (i : ℕ) (hi : i < 62) := of_decide_eq_true
    (List.all_eq_true.mp head_spec.2.2 i (List.mem_range.mpr hi))
  have hpx (i : ℕ) (hi : i < 62) := (hmem i hi).1.trans (hX i hi)
  have hpy (i : ℕ) (hi : i < 62) := (hmem i hi).2.trans (hY i hi)
  have hx0 := (hX 0 (by decide)).mp (by decide)
  have hy0 := (hY 0 (by decide)).mp (by decide)
  have h0 := local_conv (t := 0) hp (by omega) (hc (d+0) (by omega))
  rw [show 0+1 = (1:ℕ) by rfl, sum_range_one, sum_range_one] at h0
  simp only [hx0, hy0, Nat.sub_self, Nat.add_zero, one_mul] at h0
  have hcases : (x d = 1 ∧ y d = 0 ∧ b d = 1) ∨
      (x d = 0 ∧ y d = 1 ∧ a d = 1) := by
    have := hx d
    have := hy d
    have := ha d
    have := hb d
    omega
  have hs (t : ℕ) (ht : t < 62) (hn : x t * b d + y t * a d ≠ 0) :
      (supportAt X Y t).testBit d = true := by
    apply bit_support hx hy hpx hpy hx' hy' hd' ht
    rw [local_conv hp (by omega) (hc (d+t) (by omega)), sum_range_succ,
      Nat.sub_self, Nat.add_zero]
    omega
  have hxt := hx' d (by omega)
  have hyt := hy' d (by omega)
  unfold central
  apply keep_block hd (by omega)
  rw [screen, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_xor, Bool.and_eq_true, Bool.or_eq_true]
  rcases hcases with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · have hx1 := hxt.mpr h1
    have hy0' : Y.testBit d = false := by
      by_cases h : Y.testBit d = true
      · have := hyt.mp h
        omega
      · exact Bool.eq_false_iff.mpr h
    refine ⟨by rw [hx1,hy0']; rfl, .inl (demands_ok hx1 ?_)⟩
    intro t ht
    have hlt := of_decide_eq_true (List.all_eq_true.mp head_spec.1 t ht)
    apply hs t hlt
    rw [(hpx t hlt).mp ht, h3, one_mul]
    omega
  · have hy1 := hyt.mpr h2
    have hx0' : X.testBit d = false := by
      by_cases h : X.testBit d = true
      · have := hxt.mp h
        omega
      · exact Bool.eq_false_iff.mpr h
    refine ⟨by rw [hx0',hy1]; rfl, .inr (demands_ok hy1 ?_)⟩
    intro t ht
    have hlt := of_decide_eq_true (List.all_eq_true.mp head_spec.2.1 t ht)
    apply hs t hlt
    rw [(hpy t hlt).mp ht, h3, one_mul]
    omega

end GV01
