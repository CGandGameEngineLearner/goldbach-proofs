import Conjectures.EdgePublic.FerroFixedLengthConcentration.Base
noncomputable section
namespace FTOD.FLC
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t : ℝ}

def SafeTilt (δ : ℝ) (P : FixedClock.Path l D → ℝ) : Prop :=
  (∀ p, 0 ≤ P p) ∧
  ∀ (p : FixedClock.Path l D) (i : T D) (a b : Perm (X l)) (S : Finset (E l)) (e : E l),
    |P (update p i (a*tau l e*b,insert e S)) - P (update p i (a*b,S))| ≤
      δ * P (update p i (a*b,S))

def chance (s : ℝ) (u : Spins l D) (z : Slot l D) : ℝ :=
  if u z.1 z.2.1 = u z.1 (tip z.2) then s/(1+s)
  else if u z.1 z.2.1 ≠ u (z.1+1) z.2.1 ∧
    u z.1 (tip z.2) ≠ u (z.1+1) (tip z.2) then 1 else 0

lemma chance_unit (hs : 0 ≤ s) (u : Spins l D) (z : Slot l D) :
    chance s u z ∈ Set.Icc (0:ℝ) 1 := by
  unfold chance
  split
  · exact ⟨by positivity,(div_le_one (by positivity : 0 < 1+s)).mpr (by linarith)⟩
  split <;> simp

lemma chance_local (s : ℝ) (u v : Spins l D) (z : Slot l D)
    (hx : ∀ i, u i z.2.1 = v i z.2.1) (hy : ∀ i, u i (tip z.2) = v i (tip z.2)) :
    chance s u z = chance s v z := by simp only [chance,hx,hy]

end FTOD.FLC
