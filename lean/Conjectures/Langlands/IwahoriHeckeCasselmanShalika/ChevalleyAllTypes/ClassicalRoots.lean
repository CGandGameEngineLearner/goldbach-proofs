import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace LanglandsGroups.ChevalleyAllTypes.ClassicalRoots
open Finset

/-- Ordered pairs represent differences. In D the ordering records whether
the two coefficients have the same sign, and the Boolean records the sign
at the smaller index. B and C add signed axes, at scale 1 and 2. -/
def A (n : ℕ) := (range (n+1)).offDiag
def D (n : ℕ) := (range n).offDiag ×ˢ ({true,false} : Finset Bool)
def BC (n : ℕ) := (D n).disjSum (range n ×ˢ ({true,false} : Finset Bool))

def sign (b : Bool) : ℤ := if b then 1 else -1

def coordA (x : ℕ × ℕ) (k : ℕ) : ℤ :=
  if k = x.1 then 1 else if k = x.2 then -1 else 0

def coordD (x : (ℕ × ℕ) × Bool) (k : ℕ) : ℤ :=
  if k = min x.1.1 x.1.2 then sign x.2
  else if k = max x.1.1 x.1.2 then (if x.1.1 < x.1.2 then sign x.2 else -sign x.2)
  else 0

def coordBC (scale : ℤ) (x : ((ℕ × ℕ) × Bool) ⊕ (ℕ × Bool)) (k : ℕ) : ℤ :=
  x.elim (fun t => coordD t k) (fun y => if k = y.1 then scale * sign y.2 else 0)

theorem counts (n : ℕ) : (A n).card = n*(n+1) ∧ (D n).card = 2*n*(n-1) ∧
    (BC n).card = 2*n^2 := by
  have aux : n*n - n = n*(n-1) := by rw [Nat.mul_sub,mul_one]
  have h : (n+1)*(n+1) - (n+1) = n*(n+1) := by rw [add_mul,one_mul,Nat.add_sub_cancel]
  have hd : (D n).card = 2*n*(n-1) := by
    simp [D,aux]
    ring
  refine ⟨by simpa [A] using h,hd,?_⟩
  rw [BC,card_disjSum,hd]
  simp
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel]; ring

theorem coordD_inj (n : ℕ) : Set.InjOn coordD (D n : Set ((ℕ × ℕ) × Bool)) := by
  rintro ⟨⟨i,j⟩,s⟩ h ⟨⟨a,b⟩,t⟩ k e
  have h₁ : i ≠ j := (mem_offDiag.mp (mem_product.mp h).1).2.2
  have h₂ : a ≠ b := (mem_offDiag.mp (mem_product.mp k).1).2.2
  have ei := congrFun e i
  have ej := congrFun e j
  cases s <;> cases t <;> simp [coordD,sign] at ei ej ⊢ <;> grind

end LanglandsGroups.ChevalleyAllTypes.ClassicalRoots
