import Conjectures.TriangleLogSaving.Pa02.Defs

namespace PA2.W
open PairErasure Finset

def digit (p i : ℕ) : ℤ := ((p >>> (42*i)) % 4398046511104 : ℕ)
def term (p a i : ℕ) : ℤ := if a.testBit i then -digit p i else digit p i
def dot (p a : ℕ) := ((List.range 171).map (term p a)).sum

def cert (i j k a b u v w : ℕ) : Prop :=
  i ∈ I ∧ j ∈ I ∧ k ∈ I ∧ a ∈ range 42 ∧
  OU02.winner a = D.filter (fun x => b.testBit x) ∧
  (∀ x ∈ List.range 171, 0 < digit u x ∧ 0 < digit v x ∧ 0 < digit w x) ∧
  digit u 0 ≠ digit v 0 ∧ digit u 0 ≠ digit w 0 ∧ digit v 0 ≠ digit w 0 ∧
  (dot u b)^2 = (dot v b)^2 ∧ (dot u b)^2 ≠ (dot w b)^2 ∧
  ∀ t ∈ List.range 181,
    let X := dot u (code t)
    let Y := dot v (code t)
    let Z := dot w (code t)
    X^2 = Y^2 ∧ X^2 = Z^2 ∧ ((X ≠ Y ∨ X ≠ Z) ↔ t = i ∨ t = j ∨ t = k)

instance (i j k a b u v w : ℕ) : Decidable (cert i j k a b u v w) := by
  unfold cert
  infer_instance
end PA2.W
