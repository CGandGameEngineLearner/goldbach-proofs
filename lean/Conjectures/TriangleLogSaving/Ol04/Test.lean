import Conjectures.TriangleLogSaving.Ol04.Rows
namespace OL
def allowed (i : ℕ) : List ℕ :=
  if i = 21 then [134,151] else
  if i = 22 then [105,151] else
  if i = 44 then [0,17,28,49,95,105,134] else
  if i = 96 then [0,49,95,105,130,134,151] else
  if i = 102 then [0,17,28,49,95,105,130,134] else
  if i = 122 then [28,49,105,120,130,134,151] else []
def shape (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ L, f i ∈ allowed i) ∧
  (f 22 = 151 → f 21 = 151) ∧
  (f 22 = 105 → f 44 = 134 ∨ f 96 = 134 ∨ f 102 = 134 ∨ f 122 = 134)
end OL
