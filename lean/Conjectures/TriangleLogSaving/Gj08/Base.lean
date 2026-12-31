import Mathlib
import Conjectures.TriangleLogSaving.Gv01.GCovers
open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

def n : ℕ := 32000000
def m : ℕ := 524288
def I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def A := I.filter Nat.Prime
def B := I.filter fun x => (n-x).Prime
def U := I.filter fun x => 61 < (n-x).minFac
def E := A.filter fun x => x ∈ U ∧ x ∉ B ∧
  (∀ a ∈ A, a % m = x % m → a = x) ∧
  (∃ y ∈ B, x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
def groupAt (x : ℕ) := insert x (B.filter fun y =>
    x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
def V := E.biUnion groupAt
def R (S : Finset ℕ) (d : ℕ) := (S.filter fun x => x+d ∈ S).card
def legal (S : Finset ℕ) := S ⊆ I ∧ S \ V = B \ V ∧
  ∀ x ∈ E, (S ∩ groupAt x).card + 1 = (groupAt x).card

lemma memI {x : ℕ} : x ∈ I ↔ 8000000 ≤ x ∧ x < 16000000 := by
  unfold I; rw [Finset.mem_filter,Finset.mem_Icc]; unfold n
  omega

def bitsOf (mask : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x : ℕ, mask.testBit x = true ↔ x ∈ S

end JG8
end
