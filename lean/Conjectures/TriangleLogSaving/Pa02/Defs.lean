import Conjectures.TriangleLogSaving.Ov02.Logic
import Conjectures.TriangleLogSaving.Ov01.Bound
import Conjectures.TriangleLogSaving.Ou02.Weights
import Conjectures.TriangleLogSaving.Ou01.Support

namespace PA2
open PairErasure Finset OV2
open scoped Classical

def triad (x y z : ℕ → ℝ) :=
  Pos x ∧ Pos y ∧ Pos z ∧ ¬ eqD x y ∧ ¬ eqD x z ∧ ¬ eqD y z ∧ same M x y ∧ same M x z
noncomputable def flex (x y z : ℕ → ℝ) := diff M x y ∪ diff M x z
abbrev Item := Finset (Finset ℕ) × Finset ℕ
noncomputable def bad := (M.powerset ×ˢ OU02.fixes).filter fun p =>
  ∃ x y z, triad x y z ∧ flex x y z = p.1 ∧ (obs p.2 x)^2 = (obs p.2 y)^2 ∧
    (obs p.2 x)^2 ≠ (obs p.2 z)^2

def item (i j k a : ℕ) : Item := ({row i, row j, row k}, OU02.winner a)
def target : Finset Item := {item 91 137 161 6, item 112 145 161 6, item 135 160 128 0}

def factor (i j : ℕ) : ℤ := z 171 i * z 171 j
def delta (x i j k : ℕ) : ℤ :=
  -2 * z 171 k * (OU02.coef x i * z 171 j - OU02.coef x j * z 171 i) * factor i j
def bias (x i j k : ℕ) : ℤ :=
  (2 * z 171 k * (OU02.coef x i * z 171 j + OU02.coef x j * z 171 i)
    - 4 * OU02.coef x k * factor i j) * factor i j
def passes (i j k : ℕ) (C : Finset ℕ) : Prop :=
  (∑ x ∈ row k \ C, max |delta x i j k| (bias x i j k)) < 330254320 * (factor i j)^2
instance (i j k : ℕ) (C : Finset ℕ) : Decidable (passes i j k C) := by unfold passes; infer_instance

end PA2
