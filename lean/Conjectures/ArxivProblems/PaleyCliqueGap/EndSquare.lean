import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Reduction
import Conjectures.ArxivProblems.PaleyCliqueGap.SquarePower

namespace SquareFields

theorem square_final {E : Type} [Field E] [Fintype E] (p : ℕ) (hp : p.Prime)
    (hl : 11 ≤ p) (ho : Fintype.card E = (p^2)^2) : Gap E (p^2) := by
  classical
  by_contra hbad
  let d := (p^2+1)/2
  have hodd : Odd (p^2) := (hp.odd_of_ne_two (by omega)).pow
  have hm := Nat.odd_iff.mp hodd
  have hd : 2*d = p^2+1 := by unfold d; omega
  obtain ⟨R,ε,S⟩ := closure_marks hp (by omega) (by decide) ho (by nlinarith) hd hbad
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := 2*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  let : CharP (AlgebraicClosure E) p :=
    charP_of_injective_ringHom (algebraMap E (AlgebraicClosure E)).injective p
  have hn := S.nodes
  exact PaleySquare.square_impossible hl hd (by omega) S.injective S.signs S.pair S.cap

end SquareFields
