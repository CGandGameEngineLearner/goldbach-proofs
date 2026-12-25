import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

noncomputable section
namespace Arithmetic
open modularFormCard

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem coeffIdentity (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end Arithmetic
