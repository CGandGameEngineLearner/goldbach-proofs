import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Witness

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

open FieldSysCommon
def box {H : Type} [Field H] [NumberField H] (β : H) (s : List A) (x : H) :=
    ∃ u ∈ s, val β u = x

def ResidueSpec : Prop :=
    ∃ test : A × ℕ × List A → Prop, REPred test ∧
      ∀ {H : Type} [Field H] [NumberField H] (β : H) {l : A}, valid β l →
        ∀ n : ℕ, (∃ s, test (l,n,s)) ∧
        ∀ s, test (l,n,s) →
          (∀ x, box β s x → IsIntegral ℤ x) ∧
          (∀ x : H, IsIntegral ℤ x → ∃ y, box β s y ∧ Close (modulus n:H) y x)
end Witness
end
end PRank
