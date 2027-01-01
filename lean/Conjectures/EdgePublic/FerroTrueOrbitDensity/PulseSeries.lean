import Mathlib

noncomputable section
namespace FTOD.Pulse
open Finset Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Op (V : Type) [AddCommGroup V] [Module ℝ V] := Module.End ℝ V

def unitSeq : ℕ → Op V := fun n => if n = 0 then 1 else 0

def rise (U : ℕ → Op V) (k : ℕ) (P : Op V) (n : ℕ) : Op V :=
  ∑ j ∈ range (n / k + 1), ((j.factorial : ℝ)⁻¹) • (U (n - k*j) * P^j)

def lead (P : Op V) := rise unitSeq 2 P

def stream (P Q : Op V) := rise (rise (lead P) 2 Q) 2 P

def insertSeq (P Q B : Op V) := rise (rise (rise (lead P) 5 B) 2 Q) 2 P

def front (H T : Op V) : Op V := (1/4 : ℝ) • (H + T)
def middle (H T : Op V) : Op V := (1/2 : ℝ) • (H - T)

def plain (H T : Op V) := stream (front H T) (middle H T)

def spiked (H T B : Op V) := insertSeq (front H T) (middle H T) B

theorem lead_even (P : Op V) (n : ℕ) :
    lead P (2*n) = ((n.factorial:ℝ)⁻¹) • P^n := by
  unfold lead rise
  rw [Nat.mul_div_cancel_left n (by decide : 0 < 2),
    sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [unitSeq]
  · intro i hi hne
    have : 2*n - 2*i ≠ 0 := by rw [mem_range] at hi; omega
    simp [unitSeq,this]

theorem lead_odd (P : Op V) (n : ℕ) : lead P (2*n+1) = 0 := by
  unfold lead rise
  apply sum_eq_zero
  intro i hi
  have : 2*n+1 - 2*i ≠ 0 := by rw [mem_range] at hi; omega
  simp [unitSeq,this]

theorem lead_at (P : Op V) (n : ℕ) :
    lead P n = if n = 2*(n/2) then (((n/2).factorial:ℝ)⁻¹) • P^(n/2) else 0 := by
  split
  · rename_i hn
    exact (congrArg (lead P) hn).trans (lead_even P _)
  · rename_i hn
    exact (congrArg (lead P) (show n = 2*(n/2)+1 by omega)).trans (lead_odd P _)

theorem rise_even (U : ℕ → Op V) (P : Op V) (n : ℕ) (h : ∀ i, Odd i → U i = 0)
    (hn : Odd n) : rise U 2 P n = 0 := by
  unfold rise
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  obtain ⟨k,hk⟩ := hn
  have he : Odd (n - 2*j) := ⟨k-j,by omega⟩
  simp [h _ he]

theorem plain_odd (H T : Op V) (n : ℕ) (hn : Odd n) : plain H T n = 0 := by
  apply rise_even _ _ _ _ hn
  intro i hi
  apply rise_even _ _ _ _ hi
  rintro _ ⟨j,rfl⟩
  exact lead_odd _ _

end FTOD.Pulse
