import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Link

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical


open FieldSysCommon
def UpperSpec : Prop :=
  ∃ upper : Input × ℕ × ℕ → Prop, REPred upper ∧
    ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
    ∀ b c d e f : A, let E := elliptic a b c d e f
    ∀ [E.IsElliptic], ∀ m : ℕ, 2 ≤ m → ∀ N : ℕ,
      (upper ((l,b,c,d,e,f),m,N) → m^rk E < N) ∧
      (Nat.card (Sel E m) < N → upper ((l,b,c,d,e,f),m,N))
end
end PRank
