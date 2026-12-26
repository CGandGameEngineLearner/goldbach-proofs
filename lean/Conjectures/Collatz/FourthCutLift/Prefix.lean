import Conjectures.Collatz.FourthCutLift.Base
import Conjectures.Collatz.ReturnShift
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.GapUniform

open Finset
open scoped Classical

namespace FourthLift

def I (n : ℕ) := Ico (2^n) (2^(n+1) : ℕ)
def front (n i u : ℕ) := (range (2^n)).filter (fun x => K n x = i ∧ R n x = u)

lemma shift (n x a : ℕ) :
    K n (x + 2^n * a) = K n x ∧
    R n (x + 2^n * a) = R n x + 3^(K n x) * a := by
  have h := Conjectures.Collatz.ReturnShift n x a
  exact ⟨congrArg card h.1, h.2⟩

lemma band (n x : ℕ) (hx : x ∈ I n) (hp : 0 < K n x) :
    3 ^ K n x < R n x ∧ R n x < 2 * 3 ^ K n x ∧ R n x % 3 ≠ 0 := by
  rcases Conjectures.Collatz.ReturnBand n x hx with h|h
  · have ht : K n x = 0 := h.1
    omega
  · exact h.2

lemma prefix_shift {n i u x : ℕ} (hx : x ∈ front n i u) :
    (x + 2^n ∈ I n) ∧ K n (x + 2^n) = i ∧ R n (x + 2^n) = u + 3^i := by
  obtain ⟨hx, he, hr⟩ := mem_filter.mp hx
  have h := shift n x 1
  rw [mul_one, mul_one, he, hr] at h
  refine ⟨?_, h⟩
  rw [I, mem_Ico, pow_succ]
  have := mem_range.mp hx
  omega

lemma prefix_band {n i u x : ℕ} (hi : 0 < i) (hx : x ∈ front n i u) :
    3^i < u+3^i ∧ u+3^i < 2*3^i ∧ (u+3^i) % 3 ≠ 0 := by
  obtain ⟨hx, hk, hr⟩ := prefix_shift hx
  have h := band n _ hx (hk.symm ▸ hi)
  rw [hr, hk] at h
  exact h

lemma prefix_bound (n i u : ℕ) (hi : 0 < i) :
    q i * (front n i u).card ≤ Nat.choose (n+3*i) i := by
  rcases (front n i u).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  have ⟨hl,hu,hm⟩ := prefix_band hi hx
  have hb : q i * ((I n).filter (fun x => R n x = u+3^i)).card ≤
      Nat.choose (n+2*i-1) i :=
    (Conjectures.Collatz.GapUniform n i (u+3^i) hi hl hu hm).2
  have hc : (front n i u).card ≤ ((I n).filter (fun x => R n x = u+3^i)).card := by
    refine card_le_card_of_injOn (fun z => z + 2^n) ?_ ?_
    · intro z hz
      have hm := prefix_shift (show z ∈ front n i u from hz)
      exact mem_filter.mpr ⟨hm.1, hm.2.2⟩
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  exact (Nat.mul_le_mul_left _ hc).trans (hb.trans (Nat.choose_le_choose i (by omega)))

end FourthLift
