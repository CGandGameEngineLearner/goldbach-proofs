import Mathlib.Tactic.Primality.Lucas
import Mathlib.Data.Nat.Prime.Basic

namespace LC02.Prove

open Mathlib.Tactic.Primality

def smallMask : ℕ := 3622934801701902697686555901643181168549895964810913375391936802953324275884

def small (p : ℕ) : Bool := smallMask.testBit p

set_option maxHeartbeats 1200000 in
private theorem tiny : ∀ i : Fin 256, small i = true → Nat.Prime (i : ℕ) := by
  decide +kernel

def readFactors : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | f+1, u =>
    bif u == 0 then [] else
    bif u % 256 == 0 then
      let q := (u / 256) % 68719476736
      let e := (u / 17592186044416) % 64
      let len := (u / 1125899906842624) % 4096
      let t := u / 4611686018427387904
      (q, e, t % (2^len)) :: readFactors f (t / (2^len))
    else
      (u % 256, (u / 256) % 64, 0) :: readFactors f (u / 16384)

def certify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, p, t =>
    if p < 256 then small p else
      let parts := readFactors 12 (t / 256)
      lucasCheck p (t % 256) (parts.map fun f => (f.1, f.2.1)) &&
        parts.all (fun f => certify n f.1 f.2.2)

theorem certify_sound {n p t : ℕ} (hc : certify n p t = true) : Nat.Prime p := by
  induction n generalizing p t with
  | zero => contradiction
  | succ n ih =>
    rw [certify] at hc
    split at hc
    · rename_i h
      exact tiny ⟨p,h⟩ hc
    · rw [Bool.and_eq_true] at hc
      obtain ⟨h1,h2⟩ := hc
      refine prime_of_lucasCheck ?_ h1
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact ih (List.all_eq_true.mp h2 g hg)

end LC02.Prove
