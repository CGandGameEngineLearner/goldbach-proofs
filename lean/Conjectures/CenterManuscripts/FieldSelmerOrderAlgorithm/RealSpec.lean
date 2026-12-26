import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

def Neg (σ : GalH K H) := ∃ xs : List H, (∀ x ∈ xs, σ x = x) ∧
    (xs.map fun x => x^2).sum = -1
def Pos (σ : GalH K H) := ∃ w : H, σ w = w ∧
    2 * (minpoly ℚ w).natDegree = Module.finrank ℚ H ∧ σ ≠ 1 ∧
    ∃ a b : ℚ, Polynomial.eval a (minpoly ℚ w) < 0 ∧
      0 < Polynomial.eval b (minpoly ℚ w)
def Test (E : WeierstrassCurve K) (c : Cand E H (4*m)) :=
    ∀ σ, σ*σ ≠ 1 ∨ Neg σ ∨
      ∃ t : Tors E H (4*m), Action E σ t.val - t.val = (c σ).val

def RealSpec : Prop :=
    ∀ {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
      [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
      {E : WeierstrassCurve K} [E.IsElliptic], SplitData E (4*m) M H →
    (∀ σ : GalH K H, σ*σ = 1 → (¬ Neg σ ↔ Pos σ)) ∧
    ∀ c : Cand E H (4*m), coc E c → (∀ σ, m • (c σ).val = 0) →
      (Test E c ↔ ∀ v : InfinitePlace K, localSolution E (rise E c) v.Completion)

end RealSel
end
