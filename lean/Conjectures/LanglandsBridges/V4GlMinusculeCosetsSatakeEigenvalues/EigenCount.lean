import Mathlib
namespace GC
open Finset

theorem expIdentity {n r : ℕ} (S : Finset (Fin n)) (hs : S.card = r) (hr : r ≤ n) :
    2 * (↑(∑ i ∈ S, ((Finset.univ : Finset (Fin n)).filter
      (fun j => i < j ∧ j ∉ S)).card) : ℤ) +
      (∑ i ∈ S, (2 * (i.val : ℤ) + 1 - (n : ℤ))) = ↑(r * (n-r)) := by
  let p := fun i : Fin n => (S.filter (fun j => i < j)).card
  let q := fun i : Fin n => (S.filter (fun j => j < i)).card
  let c := fun i : Fin n => (Finset.univ.filter (fun j => i < j ∧ j ∉ S)).card
  have eq : (∑ i ∈ S, (p i : ℤ)) = ∑ i ∈ S, (q i : ℤ) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, (if i < j then (1 : ℤ) else 0) := by simp [p]
      _ = ∑ i ∈ S, ∑ j ∈ S, (if j < i then (1 : ℤ) else 0) := Finset.sum_comm
      _ = _ := by simp [q]
  have aux (i : Fin n) (hi : i ∈ S) :
      2 * (c i : ℤ) + (2 * (i.val : ℤ) + 1 - (n : ℤ)) =
       ((n-r : ℕ) : ℤ) + (q i : ℤ) - (p i : ℤ) := by
    have h1 : p i + c i = n - 1 - i.val := by
      have h := card_filter_add_card_filter_not (s := Ioi i) (fun j => j ∈ S)
      have he : (Ioi i).filter (fun j => j ∈ S) = S.filter (fun j => i < j) := by
        ext j
        simp [and_comm]
      have he' : (Ioi i).filter (fun j => j ∉ S) =
          Finset.univ.filter (fun j => i < j ∧ j ∉ S) := by ext j; simp
      rw [he,he',Fin.card_Ioi] at h
      exact h
    have h2 : p i + q i = r-1 := by
      have h := card_filter_add_card_filter_not (s := S.erase i) (fun j => i < j)
      have he : (S.erase i).filter (fun j => i < j) = S.filter (fun j => i < j) := by
        ext j
        simp only [mem_filter,mem_erase]
        grind
      have he' : (S.erase i).filter (fun j => ¬ i < j) = S.filter (fun j => j < i) := by
        ext j
        simp only [mem_filter,mem_erase]
        grind
      rw [he,he',card_erase_of_mem hi,hs] at h
      exact h
    have hp : 0 < r := hs ▸ card_pos.mpr ⟨i,hi⟩
    omega
  change 2 * (↑(∑ i ∈ S, c i) : ℤ) + _ = _
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl aux,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, eq, add_sub_cancel_right, Finset.sum_const,
    hs, nsmul_eq_mul, Nat.cast_mul]

theorem weightCount {n r : ℕ} (S : Finset (Fin n)) (hs : S.card = r) (hr : r ≤ n)
    (s : ℂ) (hne : s ≠ 0) (q : ℕ) (hq : s^2 = q) (z : Fin n → ℂˣ) :
    (↑(q ^ (∑ i ∈ S, (Finset.univ.filter (fun j => i < j ∧ j ∉ S)).card) : ℕ) : ℂ) *
      (∏ i ∈ S, s ^ (2 * (i.val : ℤ) + 1 - (n : ℤ)) * (z i : ℂ)) =
      s ^ (r * (n-r)) * ∏ i ∈ S, (z i : ℂ) := by
  have hpow (L : Finset (Fin n)) :
      (∏ i ∈ L, s ^ (2 * (i.val : ℤ) + 1 - (n : ℤ))) =
      s ^ (∑ i ∈ L, (2 * (i.val : ℤ) + 1 - (n : ℤ))) := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert i L h ih =>
      rw [prod_insert h,sum_insert h,ih,zpow_add₀ hne]
  rw [prod_mul_distrib,hpow,← mul_assoc,Nat.cast_pow,← hq,← pow_mul]
  congr 1
  rw [← zpow_natCast,← zpow_add₀ hne, Nat.cast_mul, Nat.cast_ofNat,expIdentity S hs hr,zpow_natCast]

end GC
