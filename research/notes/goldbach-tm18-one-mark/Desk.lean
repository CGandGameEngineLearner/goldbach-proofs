import Mathlib.Data.Nat.Prime.Defs

/-!
The relative-tape definitions of L-goldbach-tm-goldbach18-behavior-challenge,
lifted verbatim from local let bindings to named definitions.
-/

namespace Mark18

abbrev Config := fun k : ℕ => Fin k × (ℤ → Bool)
abbrev Move := fun k : ℕ => Bool × Bool × Fin k
abbrev Row := fun k : ℕ => Option (Move k) × Option (Move k)
abbrev Machine := fun k : ℕ => Fin k → Row k

def step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)

def pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

def Target : Prop :=
  ∃ (M : Machine 18) (entry stop : Fin 18),
    entry ≠ stop ∧
    reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
    pairRules M entry ∧
    (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
    ∀ n : ℕ, step M (output stop n) = none

end Mark18
