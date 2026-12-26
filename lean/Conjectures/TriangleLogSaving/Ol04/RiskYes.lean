import Conjectures.TriangleLogSaving.Ol04.RiskBase
namespace OL.RiskData
open Finset

def choices3 (i x : ℕ) : ℕ × ℕ × ℕ :=
  if i = 21 ∧ x = 151 then (8,13,43) else
  if i = 22 ∧ x = 105 then (4,19,135) else
  if i = 22 ∧ x = 151 then (8,23,42) else
  if i = 44 ∧ x = 0 then (0,13,45) else
  if i = 44 ∧ x = 17 then (0,13,45) else
  if i = 44 ∧ x = 28 then (0,13,45) else
  if i = 44 ∧ x = 49 then (0,13,45) else
  if i = 44 ∧ x = 95 then (0,13,45) else
  if i = 44 ∧ x = 105 then (0,13,45) else
  if i = 44 ∧ x = 134 then (0,13,45) else
  if i = 96 ∧ x = 0 then (7,12,97) else
  if i = 96 ∧ x = 49 then (7,12,97) else
  if i = 96 ∧ x = 95 then (7,12,97) else
  if i = 96 ∧ x = 105 then (7,12,97) else
  if i = 96 ∧ x = 130 then (7,12,97) else
  if i = 96 ∧ x = 134 then (7,12,97) else
  if i = 96 ∧ x = 151 then (7,12,97) else
  if i = 102 ∧ x = 0 then (8,18,103) else
  if i = 102 ∧ x = 17 then (8,18,103) else
  if i = 102 ∧ x = 28 then (8,18,103) else
  if i = 102 ∧ x = 49 then (8,18,103) else
  if i = 102 ∧ x = 95 then (8,18,103) else
  if i = 102 ∧ x = 105 then (8,18,103) else
  if i = 102 ∧ x = 130 then (8,18,103) else
  if i = 102 ∧ x = 134 then (8,18,103) else
  if i = 122 ∧ x = 28 then (1,14,172) else
  if i = 122 ∧ x = 49 then (1,14,172) else
  if i = 122 ∧ x = 105 then (1,14,172) else
  if i = 122 ∧ x = 120 then (1,14,172) else
  if i = 122 ∧ x = 130 then (1,14,172) else
  if i = 122 ∧ x = 134 then (1,14,172) else
  if i = 122 ∧ x = 151 then (1,14,172) else
  (0,0,0)

def rep (M : ℕ) (i : ℕ) := if i = 175 then M else R i
def table (V : Finset ℕ) (i : ℕ) := if i = 175 then V else r i

def verified (i x : ℕ) : Prop :=
  let (a,b,c) := choices3 i x
  a ∈ I \ L ∧ b ∈ I \ L ∧ c ∈ I \ L ∧
    occ (rep (RR i x)) 175 a b c = 33055

instance (i x : ℕ) : Decidable (verified i x) := by
  unfold verified
  generalize choices3 i x = p
  rcases p with ⟨a,b,c⟩
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem verified_all : ∀ i ∈ L, ∀ x ∈ allowed i, (i ≠ 21 ∨ x ≠ 134) → verified i x := by
  decide +kernel

def masses (v : ℕ) : ℕ := (5316911983139663528508716397147259137 >>> (8 * v)) % 256

theorem valid_mass : checkMass 33055 masses = true := by decide +kernel

end OL.RiskData
