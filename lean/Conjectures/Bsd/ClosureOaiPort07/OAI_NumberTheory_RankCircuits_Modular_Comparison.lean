import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Layout
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Filter.AtTopBot.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Modular/Comparison.lean
   Original module: OAI.NumberTheory.RankCircuits.Modular.Comparison -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type}

 
def Small (k : ℕ) (x : ℚ) : Prop :=
  |x| ≤ 2 ^ k ∧ ∃ a : ℤ, x * 2 ^ k = a

 
def Pure (k : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
    ∀ x, t x = ∏ᶠ s, f s x

 
def Mixture (k r : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℚ),
    Fintype.card I ≤ 2 ^ r ∧ (∀ i, Pure k L (z i)) ∧
      ∀ x, t x = ∑ i, z i x

 
def Error (b : ℕ) (e : ℚ) : Prop :=
  ∃ z : ℤ, |e - 2 ^ b * z| ≤ (2 ^ b)⁻¹

 
def applyK (f : X × Y → ℚ) (u : Y → ℚ) (x : X) : ℚ :=
  ∑ᶠ y, f (x,y) * u y

 
def Approx (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∃ f : X × Y → ℚ, Mixture k r (L.prod M) f ∧
    ∀ x, Error b (t x - applyK f u x)

 
def Comparison (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Approx (c * n) (k * n) (n / c) (L.pow n) (tpow t n) (M.pow n) (tpow u n)

end OAI.NumberTheory.RankCircuits.Modular
