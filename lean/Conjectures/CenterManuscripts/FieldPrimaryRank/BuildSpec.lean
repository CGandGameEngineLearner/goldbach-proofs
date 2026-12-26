import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightSplit
import Conjectures.CenterManuscripts.FieldPrimaryRank.Reduction

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

abbrev PtCode := Option (A × A)
abbrev Cert := A × A × List A × List PtCode

abbrev Cert.h (c : Cert) := c.1
abbrev Cert.a0 (c : Cert) := c.2.1
abbrev Cert.conj (c : Cert) := c.2.2.1
abbrev Cert.points (c : Cert) := c.2.2.2

def coords {F : Type} [Field F] {W : Affine F} : W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x,y)

def decodePt {F : Type} (v : A → F) (P : PtCode) : Option (F × F) :=
  P.map (fun p => (v p.1,v p.2))

variable {K : Type} [Field K] [NumberField K]

def readH {H : IntermediateField K (L K)} [NumberField H] (β : H) (u : A) : L K :=
  H.val (val β u)

def Verified (a : K) (E : WeierstrassCurve K) (m : ℕ) (c : Cert) :=
  ∃ M H : IntermediateField K (L K), ∃ (_ : NumberField M) (_ : NumberField H) (β : H),
    Nonempty (SplitData E m M H) ∧ Normal K H ∧ Normal ℚ H ∧ IsIntegral ℤ β ∧ valid β c.h ∧
    val β c.a0 = algebraMap K H a ∧
    (↑(c.conj.map (readH β)) : Multiset (L K)) = (pol c.h).aroots (L K) ∧
    ∃ ts : List (B E), ts.Nodup ∧ (∀ Q, Q ∈ ts ↔ m • Q = 0) ∧
      c.points.map (decodePt (readH β)) = ts.map coords

def BuildSpec : Prop :=
  ∃ Check : (Input × ℕ) × Cert → Prop, REPred Check ∧
    ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
      ∀ b c d e f : A, let E := elliptic a b c d e f
      ∀ [E.IsElliptic], ∀ m : ℕ, 2 ≤ m →
        (∃ t, Check (((l,b,c,d,e,f),m),t)) ∧
        ∀ t, Check (((l,b,c,d,e,f),m),t) → Verified a E m t

end
end PRank
