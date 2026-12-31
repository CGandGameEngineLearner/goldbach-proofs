import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Reduction
import Conjectures.ArxivProblems.PaleyCliqueGap.Cube125

namespace SquareFields

theorem cubic_final {E : Type} [Field E] [Fintype E] (ho : Fintype.card E = 125^2) :
    Gap E 125 := by
  classical
  by_contra hbad
  obtain ⟨R,ε,S⟩ := closure_marks (p := 5) (e := 3) (d := 63)
    (by decide) (by decide) (by decide) ho (by decide) (by decide) hbad
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : CharP E 5 := characteristic (t := 3*2) (by decide) (by
    rw [Nat.card_eq_fintype_card,ho]; decide)
  let : CharP (AlgebraicClosure E) 5 :=
    charP_of_injective_ringHom (algebraMap E (AlgebraicClosure E)).injective 5
  have hn := S.nodes
  exact PaleyClass.q125 (by omega) S.injective S.fix S.signs S.pair S.cap

end SquareFields
