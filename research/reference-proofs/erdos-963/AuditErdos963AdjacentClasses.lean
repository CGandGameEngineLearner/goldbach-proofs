import Erdos963AdjacentClasses

/-! Verify the exported set-valued statement and exercise the arithmetic and occupancy APIs. -/

open Erdos963AdjacentHexagon Erdos963SeventeenOccupancy

example {x a b t r : ℤ} (ha : 0<a) (hab : a<b)
    (hcop : IsCoprime (16 : ℤ) r) (hx : 16 ∣ x-r)
    (h₀ : 16 ∣ t-3*r) (h₁ : 16 ∣ (t-a)-3*r) (h₂ : 16 ∣ (t-a-b)-3*r)
    (h₃ : 16 ∣ (t+a)-3*r) (h₄ : 16 ∣ (t+a+b)-3*r)
    (g : Fin 6 → ℤ) (hi : Function.Injective g) (hg : ∀ i, 0 < g i)
    (hX : ∀ i, 16 ∣ (x+g i)-r) :
    ∃ i, ∃ D : Finset ℤ, D ⊆ {x,x+g i,t-a,t-a-b,t,t+a,t+a+b} ∧
      D.card=6 ∧ AddDissociated (D : Set ℤ) :=
  adjacent_six_finset ha hab hcop hx h₀ h₁ h₂ h₃ h₄ g hi hg hX

example : ∃ o, sixAP 1 3 16 o :=
  adjacent_progressions (r:=1) (by decide) ⟨0,1,by norm_num⟩ (by decide) (by decide) (by decide)

example : rotated 0 3 7 7 :=
  seventeen_profiles (by decide) (by norm_num [profile,constraints,tripleCap])

#print axioms Erdos963AdjacentHexagon.residue_balance
#print axioms Erdos963AdjacentHexagon.common_gap
#print axioms Erdos963AdjacentHexagon.exists_missing_gap
#print axioms Erdos963AdjacentHexagon.adjacent_six
#print axioms Erdos963AdjacentHexagon.SixFree.finset
#print axioms Erdos963AdjacentHexagon.adjacent_six_finset
#print axioms Erdos963AdjacentHexagon.progression_residue
#print axioms Erdos963AdjacentHexagon.adjacent_progressions
#print axioms Erdos963SeventeenOccupancy.seventeen_profiles
#print axioms Erdos963SeventeenOccupancy.adjacent_splits
