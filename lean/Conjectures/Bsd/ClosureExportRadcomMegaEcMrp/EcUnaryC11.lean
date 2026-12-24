import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.EcBase

/-!
Faithful plain-term signature export for RADCOM EC/Unary and EC/C11 subtrees
(EC/Unary/*.lean 23 files, 1,984 lines; EC/C11/*.lean 33 files, 5,638 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

/-- Additive group addition placeholder on curve points for signature compatibility. -/
structure CurveGroup (E : Curve) (F : Type) [Field F] [Algebra ℚ F] where
  [addComm : AddCommGroup (E.Point F)]

/-- Multiplication-by-n surjectivity and fiber cardinality on curves (EC/Unary/Cover.lean). -/
class UnaryCover : Prop where
  surjective (E : Curve) (F : Type) [Field F] [Algebra ℚ F] [IsAlgClosed F] (_ : E.Smooth F)
      (G : CurveGroup E F) {n : ℤ} (hn : n ≠ 0) :
      letI := G.addComm
      Function.Surjective (fun P : E.Point F => n • P)
  card (E : Curve) (F : Type) [Field F] [Algebra ℚ F] [IsAlgClosed F] (_ : E.Smooth F)
      (G : CurveGroup E F) {n : ℤ} (hn : (n : F) ≠ 0) (a : E.Point F) :
      letI := G.addComm
      (Nat.card {x : E.Point F // n • x = a} : ℤ) = n ^ 2
  finite (E : Curve) (F : Type) [Field F] [Algebra ℚ F] [IsAlgClosed F] (_ : E.Smooth F)
      (G : CurveGroup E F) {n : ℤ} (hn : n ≠ 0) (a : E.Point F) :
      letI := G.addComm
      Finite {x : E.Point F // n • x = a}
  infinite (E : Curve) (F : Type) [Field F] [Algebra ℚ F] [IsAlgClosed F] (_ : E.Smooth F) :
      Infinite (E.Point F)

/-- Stable evaluating sets for unary line sections (EC/Unary/Cover.lean). -/
class UnaryStable : Prop where
  stable {E : Curve} {F : Type} [Field F] [Algebra ℚ F] [IsAlgClosed F] (_ : E.Smooth F)
      (G : CurveGroup E F) {L : AG.Line (E.powX F (fun _ : Unit => Color.E))}
      {d : ℤ} {a : E.Point F} (h : L.HasDiv d (fun _ => a))
      (hd : 0 < d) :
      letI := G.addComm
      ∀ (K : AddSubgroup (E.Point F)) (ι : Type),
        (Nat.card ι : ℤ) * Nat.card K = d →
        ∃ x : ι → E.Point F,
          Function.Injective (fun i : ι × K => x i.1 + i.2.val)

namespace C11EC

open scoped Matrix

/-- Two-dimensional integer bilinear vector (EC/C11/Configuration.lean). -/
abbrev BVec := Fin 2 → ℤ

/-- Two-by-two integer bilinear matrix. -/
abbrev BMat := Matrix (Fin 2) (Fin 2) ℤ

/-- Bilinear quadratic evaluation. -/
def qval {ι : Type} [Fintype ι] (B : Matrix ι ι ℤ) (u : ι → ℤ) : ℤ :=
  dotProduct u (Matrix.mulVec B u)

/-- Finite stack of path probes in one direction (EC/C11/Incidence.lean). -/
structure Stack {I : Type} [Fintype I] (w : I → ℤ) where
  k : ℕ
  d : Fin k → ℤ
  sampleCard : Fin k → ℕ

/-- Degree of a path probe at symmetric matrix label `T`. -/
def Stack.deg {I : Type} [Fintype I] {w : I → ℤ} (s : Stack w)
    (T : Matrix I I ℤ) (i : Fin s.k) : ℤ :=
  s.d i + qval T w

/-- Validity of a probe stack at matrix label `T`. -/
structure Stack.ValidAt {I : Type} [Fintype I] {w : I → ℤ} (s : Stack w)
    (T : Matrix I I ℤ) : Prop where
  pos (i : Fin s.k) : 0 < s.deg T i
  lt (i : Fin s.k) : s.deg T i < (s.sampleCard i : ℤ)

/-- Simultaneous incidence data across labels (EC/C11/Incidence.lean). -/
structure Incidence {I : Type} [Fintype I] (A : Matrix I (Fin 2) ℤ) (p q : Bool → BVec) where
  pos (i : Bool) : Stack (Matrix.mulVec A (p i))
  neg (j : Bool) : Stack (Matrix.mulVec A (q j))

/-- C11 scene stage pairing linear map `A` and symmetric matrix `D` (EC/C11/Stage.lean). -/
structure Stage (I : Type) where
  A : Matrix I (Fin 2) ℤ
  D : BMat
  symm : D.IsSymm

/-- Symmetric label matrix over a C11 stage (EC/C11/Stage.lean). -/
structure Label {I : Type} (s : Stage I) where
  T : Matrix I I ℤ
  symm : T.IsSymm

/-- Effective bilinear matrix B = D + A^T * T * A of a label. -/
def Label.B {I : Type} [Fintype I] {s : Stage I} (t : Label s) : BMat :=
  s.D + s.Aᵀ * t.T * s.A

/-- Bundle realization witnessing incidence validity at `(B, T)`. -/
structure Realization {I : Type} [Fintype I] {A : Matrix I (Fin 2) ℤ}
    {p q : Bool → BVec} (c : Incidence A p q) (B : BMat) (T : Matrix I I ℤ) : Prop where
  valid_pos (i : Bool) : (c.pos i).ValidAt T
  valid_neg (j : Bool) : (c.neg j).ValidAt T
  det_neg : B.det < 0

/-- C11 elliptic configuration stage milestone (EC/C11/{Stage,Incidence,Configuration,Cover}.lean). -/
class StageAPI : Prop where
  realizes {I : Type} [Fintype I] (s : Stage I) (t : Label s)
      {p q : Bool → BVec} (c : Incidence s.A p q) :
      t.B.det < 0 →
      (∀ i, (c.pos i).ValidAt t.T) →
      (∀ j, (c.neg j).ValidAt t.T) →
      Realization c t.B t.T
  label_symm {I : Type} [Fintype I] (s : Stage I) (t : Label s) :
      t.B.IsSymm
  label_qval {I : Type} [Fintype I] (s : Stage I) (t : Label s) (u : BVec) :
      qval t.B u = qval s.D u + qval t.T (Matrix.mulVec s.A u)

end C11EC

end Conjectures.Bsd.MegaEcMrp
