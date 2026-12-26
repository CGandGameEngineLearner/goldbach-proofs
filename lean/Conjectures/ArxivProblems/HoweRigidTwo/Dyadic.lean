import Conjectures.ArxivProblems.HoweRigidTwo.SymbolTails

/-! Natural-number estimates for weighted counts on dyadic intervals. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols

private theorem slice {S : Finset ℕ} {f : ℕ → ℕ} {L C P : ℕ} (hp : 0 < L)
    (hpos : ∀ x ∈ S, L ≤ x) (hf : ∀ x ∈ S, x*f x ≤ C)
    (hc : S.card * P ≤ 8*L) :
    (∑ x ∈ S, f x)*P ≤ 8*C := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (∑ x ∈ S, L*f x)*P := by rw [← mul_sum,mul_assoc]
    _ ≤ (∑ _x ∈ S, C)*P := by
      refine Nat.mul_le_mul_right P (sum_le_sum ?_)
      intro x hx
      exact (Nat.mul_le_mul_right _ (hpos x hx)).trans (hf x hx)
    _ = S.card*P*C := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ 8*L*C := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem dyadic (S : Finset ℕ) (f : ℕ → ℕ) {C P b : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x) (hmax : ∀ x ∈ S, x ≤ 2^b)
    (hf : ∀ x ∈ S, x*f x ≤ C)
    (hc : ∀ l, l ≤ b → (S.filter (· ≤ 2^l)).card * P ≤ 4*2^l) :
    (∑ x ∈ S, f x)*P ≤ 8*(b+1)*C := by
  induction b generalizing S with
  | zero =>
    have ht := hc 0 le_rfl
    rw [filter_true_of_mem hmax] at ht
    simpa using slice (P := P) (by decide : 0 < 1) hpos hf (by norm_num at ht ⊢; omega)
  | succ b ih =>
    have hlow := ih (S.filter (· ≤ 2^b))
      (fun x h => hpos x (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
      (fun x h => hf x (mem_filter.mp h).1)
      (fun l hl => (Nat.mul_le_mul_right _ (card_le_card
        (filter_subset_filter _ (filter_subset _ _)))).trans (hc l (by omega)))
    have ht := hc (b+1) le_rfl
    rw [filter_true_of_mem hmax,pow_succ] at ht
    have hhigh := slice (S := S.filter (fun x => ¬x ≤ 2^b)) (P := P)
      (by positivity : 0 < 2^b)
      (fun x h => (lt_of_not_ge (mem_filter.mp h).2).le)
      (fun x h => hf x (mem_filter.mp h).1)
      ((Nat.mul_le_mul_right _ (card_le_card (filter_subset _ S))).trans (by omega))
    rw [← sum_filter_add_sum_filter_not S (· ≤ 2^b),add_mul]
    exact (add_le_add hlow hhigh).trans_eq (by ring)

theorem plain (S : Finset ℕ) (f : ℕ → ℕ) {C b : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x) (hmax : ∀ x ∈ S, x ≤ 2^b)
    (hf : ∀ x ∈ S, x*f x ≤ C) :
    ∑ x ∈ S, f x ≤ 8*(b+1)*C := by
  rw [← mul_one (∑ x ∈ S, f x)]
  apply dyadic S f hpos hmax hf
  intro l _
  have hs : S.filter (· ≤ 2^l) ⊆ Icc 1 (2^l) := by
    intro x hx
    exact mem_Icc.mpr ⟨hpos x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have := card_le_card hs
  rw [Nat.card_Icc] at this
  omega

end RigidTwo.Symbols
