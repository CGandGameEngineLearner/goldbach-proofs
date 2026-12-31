import Conjectures.TriangleLogSaving.Db03.Net

open Finset
open scoped Classical
namespace Dble

theorem price {p : ℕ} [NeZero p] (C : Finset ℕ) (l r : ℕ → ℕ)
    (unitFee : ∀ a b c d : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      (c = 0 ∨ c = 1) → (d = 0 ∨ d = 1) →
      fee p (((a-b : ℤ) : ZMod p) + ((c-d : ℤ) : ZMod p)) ≤
        (if a = d then 0 else 1) + (if c = b then 0 else 1))
    (U : Set V) (hs : (0,true) ∈ U) (ht : (0,false) ∉ U) :
    ∃ c : ℕ → ZMod p, c 0 = 1 ∧ total p C l r c ≤ cap C l r U := by
  let h : V → ℤ := fun x => if x ∈ U then 1 else 0
  have he (x) : h x = 0 ∨ h x = 1 := by unfold h; split <;> simp
  have heq (x y : V) : h x = h y ↔ (x ∈ U ↔ y ∈ U) := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [h,hx,hy]
  refine ⟨fun x => ((h (x,true) - h (x,false) : ℤ) : ZMod p), by simp [h,hs,ht], ?_⟩
  rw [total, cap_eq]
  refine sum_le_sum fun x _ => ?_
  have ha := unitFee _ _ _ _ (he (l x,true)) (he (l x,false)) (he (r x,true)) (he (r x,false))
  simpa only [heq] using ha

theorem minim {p : ℕ} [NeZero p] (C : Finset ℕ) (l r : ℕ → ℕ) :
    ∃ c : ℕ → ZMod p, c 0 = 1 ∧ ∀ b : ℕ → ZMod p, b 0 = 1 →
      total p C l r c ≤ total p C l r b := by
  let S := {n | ∃ c : ℕ → ZMod p, c 0 = 1 ∧ total p C l r c = n}
  have hn : S.Nonempty := ⟨_, fun _ => 1, rfl, rfl⟩
  obtain ⟨c,hc,eq⟩ := Nat.sInf_mem hn
  refine ⟨c,hc,fun b hb => ?_⟩
  rw [eq]
  exact Nat.sInf_le (s := S) ⟨b,hb,rfl⟩

end Dble
