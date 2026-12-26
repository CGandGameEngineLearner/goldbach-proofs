import Mathlib

namespace CollatzFar
open Finset
lemma spacing {r i j : ℕ} (he : i % r = j % r) (hlt : i < j) : i+r ≤ j := by
  have hi := Nat.mod_add_div i r
  have hj := Nat.mod_add_div j r
  have hd : i/r < j/r := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have h := Nat.mul_le_mul_left r hd
  rw [Nat.mul_succ] at h
  omega

lemma scalar {r n : ℕ} (hr : 0 < r) (u : ℕ → ℝ) (hu : ∀ i ∈ range n, 0 ≤ u i) :
    (∑ i ∈ range n, u i)^2 ≤ (r:ℝ) * (∑ i ∈ range n, (u i)^2) +
      2 * r * (∑ i ∈ range n, ∑ j ∈ range n, if i+r ≤ j then u i * u j else 0) := by
  let f (c : ℕ) := (range n).filter fun i => i % r = c
  let w (c : ℕ) := ∑ i ∈ f c, u i
  let e (i j : ℕ) := if i+r ≤ j then u i * u j else 0
  have hmap : ∀ i ∈ range n, i % r ∈ range r := fun i _ => mem_range.mpr (Nat.mod_lt _ hr)
  have hsum : (∑ c ∈ range r, w c) = ∑ i ∈ range n, u i :=
    sum_fiberwise_of_maps_to hmap u
  have hcs := sum_mul_sq_le_sq_mul_sq (range r) (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hsum] at hcs
  have ee (i j : ℕ) (hi : i ∈ range n) (hj : j ∈ range n) : 0 ≤ e i j := by
    unfold e
    split
    · exact mul_nonneg (hu i hi) (hu j hj)
    · exact le_rfl
  have hw (c : ℕ) : (w c)^2 ≤ ∑ i ∈ f c,
      ((u i)^2 + (∑ j ∈ range n, e i j) + ∑ j ∈ range n, e j i) := by
    rw [show (w c)^2 = ∑ i ∈ f c, ∑ j ∈ f c, u i * u j by
      unfold w; rw [sq,sum_mul]; simp_rw [mul_sum]]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi0,hi1⟩ := mem_filter.mp hi
    calc
      _ = ∑ j ∈ f c, ((if i=j then (u i)^2 else 0) + e i j + e j i) := by
        apply sum_congr rfl
        intro j hj
        have he := hi1.trans (mem_filter.mp hj).2.symm
        unfold e
        rcases lt_trichotomy i j with h|h|h
        · simp [spacing he h,h.ne,show ¬ j+r ≤ i by omega]
        · subst j
          simp [show ¬ i+r ≤ i by omega,sq]
        · simp [spacing he.symm h,h.ne',show ¬ i+r ≤ j by omega,mul_comm]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_ite_eq_of_mem _ i _ hi]
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => ee i j hi0 hj
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => ee j i hj hi0
  refine hcs.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hw c) (Nat.cast_nonneg r)).trans_eq ?_)
  unfold f
  rw [sum_fiberwise_of_maps_to hmap, sum_add_distrib, sum_add_distrib, sum_comm (f:=fun i j => e j i)]
  unfold e
  ring
end CollatzFar
open Finset

theorem Conjectures.Collatz.EscapeFarConstant : (by
  classical
  exact (∀ (r : ℕ) (C : ℝ), 0 < r → (2 * (r : ℝ) ≤ C ↔ (∀ (n m : ℕ) (v : ℕ → ℕ → ℝ), (∀ i ∈ Finset.range n, ∀ z ∈ Finset.range m, 0 ≤ v i z) → let E : ℝ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + r ≤ j then (∑ z ∈ Finset.range m, v i z * v j z) else 0; (∑ z ∈ Finset.range m, (∑ i ∈ Finset.range n, v i z) ^ 2) ≤ (r : ℝ) * (∑ i ∈ Finset.range n, ∑ z ∈ Finset.range m, (v i z) ^ 2) + C * E)))) := by
  intro r C hr
  constructor
  · intro hc n m v hv
    dsimp only
    refine le_trans (sum_le_sum fun z hz => CollatzFar.scalar hr (fun i => v i z) (fun i hi => hv i hi z hz)) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (f:=fun z i => v i z ^ 2)]
    apply add_le_add le_rfl
    have h : (∑ z ∈ range m, ∑ i ∈ range n, ∑ j ∈ range n, if i+r ≤ j then v i z*v j z else 0)
        = ∑ i ∈ range n, ∑ j ∈ range n, if i+r ≤ j then (∑ z ∈ range m, v i z*v j z) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hh : i+r ≤ j <;> simp [hh]
    rw [h]
    apply mul_le_mul_of_nonneg_right hc
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    split
    · exact sum_nonneg fun z hz => mul_nonneg (hv i hi z hz) (hv j hj z hz)
    · exact le_rfl
  · intro h
    let u (i : ℕ) : ℝ := if i = r then 1 else if i = 0 then 1 else 2
    have e : (∑ i ∈ range (r+1), ∑ j ∈ range (r+1), if i+r ≤ j then u i*u j else 0) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),sum_eq_single_of_mem r (mem_range.mpr (by omega))]
      · simp [u,hr.ne]
      · intro j hj hne
        rw [mem_range] at hj
        simp [show ¬ r ≤ j by omega]
      · intro i hi hne
        exact sum_eq_zero fun j hj => by rw [mem_range] at hj; simp [show ¬ i+r ≤ j by omega]
    have sums (k : ℕ) : (∑ i ∈ range (r+1), u i ^ k) = (r:ℝ)*2^k + 2 - 2^k := by
      rw [sum_range_succ]
      have h' : (∑ i ∈ range r, u i ^ k) = ∑ i ∈ range r, ((2:ℝ)^k + if i=0 then (1-2^k) else 0) := by
        refine sum_congr rfl fun i hi => ?_
        have hn := (mem_range.mp hi).ne
        by_cases h0 : i=0 <;> simp [u,hn,h0] <;> ring
      rw [h',sum_add_distrib]
      simp [mem_range.mpr hr,u]
      ring
    have htest := h (r+1) 1 (fun i _ => u i) (by
      intro i _ _ _
      dsimp [u]
      split_ifs <;> norm_num)
    simp only [sum_range_one,e,sums 2] at htest
    have h1 := sums 1
    simp only [pow_one] at h1
    rw [h1] at htest
    linarith
