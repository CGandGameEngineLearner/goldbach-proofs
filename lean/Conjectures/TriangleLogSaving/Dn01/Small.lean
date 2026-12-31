import Mathlib

lemma count161 (n : ℕ) (v w : ℕ → ℕ) (hn : 0 < n)
    (hv : (∑ x ∈ Finset.range n, v x) = 49)
    (hw : (∑ x ∈ Finset.range n, w x) = 49)
    (h0 : v 0 = 7) (h1 : ∀ x ∈ Finset.range n, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range n, w x ≤ 2)
    (hc : (∑ x ∈ Finset.range n, v x * v ((x+0) % n)) =
        ∑ x ∈ Finset.range n, w x * w ((x+0) % n)) :
    ((Finset.range n).filter fun x => w x = 1).card = 7 ∧
    ((Finset.range n).filter fun x => v x = 0).card + 43 = n := by
  have zv : ∑ x ∈ Finset.range n, (v x + if v x = 0 then 1 else 0) =
      ∑ x ∈ Finset.range n, (1 + if x = 0 then 6 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    by_cases h : x = 0
    · simp [h,h0]
    · have hh := h1 x hx h
      split_ifs <;> omega
  have vv : ∑ x ∈ Finset.range n, v x * v ((x+0) % n) =
      ∑ x ∈ Finset.range n, (v x + if x = 0 then 42 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    by_cases h : x = 0
    · simp [h,h0]
    · have hh := h1 x hx h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with hz|hz <;> simp [h,hz]
  have ww : ∑ x ∈ Finset.range n, (w x * w ((x+0) % n) + if w x = 1 then 1 else 0) =
      ∑ x ∈ Finset.range n, 2 * w x := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    have hh := h2 x hx
    rcases (show w x = 0 ∨ w x = 1 ∨ w x = 2 by omega) with hz|hz|hz <;> simp [hz]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hv, Finset.sum_boole] at zv
  rw [Finset.sum_add_distrib,hv] at vv
  rw [Finset.sum_add_distrib, ← hc, vv, ← Finset.mul_sum, hw, Finset.sum_boole] at ww
  simp [hn] at zv ww
  omega

lemma small161 : (open scoped Classical in
let good := fun n : ℕ =>
  let I := Finset.range n
  let C := fun (u : ℕ → ℕ) (h : ℕ) => ∑ x ∈ I, u x * u ((x+h) % n)
  0 < n ∧ ∃ v w : ℕ → ℕ, (∑ x ∈ I, v x) = 49 ∧ (∑ x ∈ I, w x) = 49 ∧
    v 0 = 7 ∧ (∀ x ∈ I, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ I, w x ≤ 2) ∧
    ∀ h ∈ I, C v h = C w h
∀ n : ℕ, good n → 43 ≤ n) := by
  intro good n hg
  rcases hg with ⟨hn,v,w,hv,hw,h0,h1,h2,hc⟩
  have h := (count161 n v w hn hv hw h0 h1 h2 (hc 0 (Finset.mem_range.mpr hn))).2
  omega

set_option maxHeartbeats 5000000 in
lemma ex161 : (open scoped Classical in
let good := fun n : ℕ =>
  let I := Finset.range n
  let C := fun (u : ℕ → ℕ) (h : ℕ) => ∑ x ∈ I, u x * u ((x+h) % n)
  0 < n ∧ ∃ v w : ℕ → ℕ, (∑ x ∈ I, v x) = 49 ∧ (∑ x ∈ I, w x) = 49 ∧
    v 0 = 7 ∧ (∀ x ∈ I, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ I, w x ≤ 2) ∧
    ∀ h ∈ I, C v h = C w h
good 48) := by
  intro good
  -- Base-8 digits of ordered difference and sum counts for {0,1,3,15,20,38,42} modulo 48.
  let v : ℕ → ℕ := fun i => 3185819413419156864279135932612196037857871 / 8^i % 8
  let w : ℕ → ℕ := fun i => 88666527710014533491753421398924457223249 / 8^i % 8
  refine ⟨by decide,v,w,?_⟩
  decide +kernel
