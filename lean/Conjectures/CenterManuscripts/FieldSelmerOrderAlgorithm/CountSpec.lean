import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace SelOrder.Count
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open FieldSysCommon Computable PRank.Build

def Eligible {K : Type} [Field K] [NumberField K]
    {H : IntermediateField K (L K)} [NumberField H] [Normal K H]
    (E : WeierstrassCurve K) (m : ℕ) (c : Cand E H (4*m)) :=
  coc E c ∧ (∀ σ, m • (c σ).val = 0) ∧
    (∀ v : InfinitePlace K, localSolution E (rise E c) v.Completion) ∧
    ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K)

def CountSpec : Prop :=
  ∀ {X : Type} [Primcodable X] (s : X → Input) (m : X → ℕ)
    (gs : X → List A) (ps : X → List PtCode) (ok : X → Code.Word → Bool),
  Computable s → Computable m → Computable gs → Computable ps → Computable₂ ok →
  ∃ count : X → ℕ, Computable count ∧ ∀ x : X,
    ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
      {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
      {β : H},
    2 ≤ m x → SplitData E (4*m x) M H → Code.Setup β E (4*m x) (s x) (gs x) (ps x) →
    (∀ w ∈ Code.arrays (ps x) (gs x).length, ∀ c : Cand E H (4*m x),
      Code.read β (s x) (gs x) w c → (ok x w = true ↔ Eligible E (m x) c)) →
    count x = Nat.card (Sel E (m x))

end
end SelOrder.Count
