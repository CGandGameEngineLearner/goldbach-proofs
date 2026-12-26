import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodSpec

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

def Tagged (E : WeierstrassCurve K) (β : H) (c : Cand E H q) (D : ℕ)
    (i : H →ₐ[K] J) (l : List (J × Pts E J)) : Prop :=
  IsIntegral ℤ (((l.map Prod.fst).sum - 1)/(D:J)) ∧
  ∀ p ∈ l, IsIntegral ℤ p.1 ∧
    ∀ (γ : GalH K J) (ρ : GalH K H), γ (i β) = i (ρ β) →
      Action E γ p.2 - p.2 = embed E i (c ρ).val ∨
      IsIntegral ℤ (p.1 * γ p.1 / (D:J))

def Tags (E : WeierstrassCurve K) (β : H) (c : Cand E H q) (D : ℕ) : Prop :=
  ∃ J : IntermediateField K (L K), ∃ (_ : NumberField J) (_ : Normal K J) (_ : Normal ℚ J),
  ∃ i : H →ₐ[K] J, ∃ l : List (J × Pts E J), Tagged E β c D i l

def TagsSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {m D : ℕ} {β : H} {c : Cand E H (4*m)},
  2 ≤ m → SplitData E (4*m) M H → Good.GoodData E (4*m) β D → D ≠ 0 →
  coc E c → (∀ σ, m • (c σ).val = 0) →
  (Tags E β c D ↔ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K))
end Places

end
end SelOrder
