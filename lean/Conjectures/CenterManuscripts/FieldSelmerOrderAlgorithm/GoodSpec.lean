import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

structure GoodData (E : WeierstrassCurve K) (q : ℕ) (β : H) (D : ℕ) : Prop where
  integral : IsIntegral ℤ β
  span : Algebra.adjoin ℚ ({β} : Set H) = ⊤
  curve : ∀ x ∈ [(E.baseChange H).b₂,(E.baseChange H).b₄,(E.baseChange H).b₆,
      (E.baseChange H).b₈,(E.baseChange H).Δ⁻¹], IsIntegral ℤ ((D:H) * x)
  pts : ∀ t : Tors E H q, t.val ≠ 0 → IsIntegral ℤ ((D:H) * t.val.xRep 0)
  inv : ∀ σ : GalH K H, IsIntegral ℤ ((D:H) * (σ β - β)⁻¹)

def GoodSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {m D : ℕ} {β : H} {c : Cand E H (4*m)},
  2 ≤ m → SplitData E (4*m) M H → GoodData E (4*m) β D →
  coc E c → (∀ σ, m • (c σ).val = 0) → ∀ v : IntegralOrbit.Place K,
  (D : 𝓞 K) ∉ v.asIdeal → localSolution E (rise E c) (v.adicCompletion K)

end
end SelOrder.Good

