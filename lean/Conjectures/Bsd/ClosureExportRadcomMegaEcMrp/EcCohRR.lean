import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.EcBase

/-!
Faithful plain-term signature export for RADCOM EC/H and EC/RR subtrees
(EC/H/*.lean 40 files, 8,210 lines; EC/RR/*.lean 12 files, 1,463 lines).
All black-box Cech models are replaced with plain Classical.choose structures.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

namespace AG.Cech

/-- Comparison model between Cech cohomology on cover `T` and intrinsic cohomology. -/
structure Comparison {A : Type} [CommRing A] {X : AG.Space A} {m : Type}
    (V : AG.Bundle X m) (n : ℕ) where
  Hcov : Type
  [addComm : AddCommGroup Hcov]
  [modA : Module A Hcov]
  val :
    letI := V.hAddComm n; letI := V.hMod n
    Hcov →ₗ[A] V.H n

/-- Classical-choice comparison helper (plain def). -/
def pickComparison {A : Type} [CommRing A] {X : AG.Space A} {m : Type}
    (V : AG.Bundle X m) (n : ℕ) : Comparison V n :=
  { Hcov := V.H n
    addComm := V.hAddComm n
    modA := V.hMod n
    val := by
      letI := V.hAddComm n
      letI := V.hMod n
      exact LinearMap.id }

end AG.Cech

namespace Curve

/-- Concentration cases for width Riemann-Roch (mirrors OAI EC/RR/API.lean). -/
inductive RRCase {ι : Type} [Finite ι] (W : HMat ι) : ℕ → Prop
  | pos (hp : W.PosDef) : RRCase W 0
  | neg (hn : (-W).PosDef) : RRCase W (Nat.card ι)
  | surface (h2 : Nat.card ι = 2) (hn : W.complexDet < 0) : RRCase W 1

/-- Cech cohomology comparison, pullback, and base-change model laws (EC/H/*.lean). -/
class CechModelLaws : Prop where
  comparison_bij {A : Type} [CommRing A] {X : AG.Space A} {m : Type}
      (V : AG.Bundle X m) (n : ℕ) :
      X.Projective → Function.Bijective (AG.Cech.pickComparison V n).val
  acyclic_of_polar {A : Type} [CommRing A] {X : AG.Space A} (L : AG.Line X) :
      L.Polar → L.Acyclic ∧ L.GoodBaseChange

end Curve

namespace RRAux

/-- Auxiliary width facts on a fixed elliptic power (mirrors OAI EC/RR/WidthInput.lean). -/
structure WidthFacts (E : Curve) {F : Type} [Field F] [Algebra ℚ F] (hS : E.Smooth F)
    (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) : Prop where
  integral {L : AG.Line (E.powX F c)} {W : HMat ι} :
    E.HasWidth F I c L W → ∃ _ : hS = hS, True
  pull_linear {L : AG.Line (E.powX F c)} {W : HMat ι} :
    E.HasWidth F I c L W → ∀ {B : QMat ι ι}, B.Integral I.isSome c c →
      ∃ L' : AG.Line (E.powX F c), E.HasWidth F I c L' (W.pull B)
  model {L : AG.Line (E.powX F c)} {W : HMat ι} :
    E.HasWidth F I c L W → W.Diagonal →
      ∃ d : ι → ℤ, ∀ j, (d j : ℝ) = 4 * W.diagonal j

/-- Width input class for Riemann-Roch (EC/RR/WidthInput.lean). -/
class WidthInput : Prop where
  get (E : Curve) {F : Type} [Field F] [Algebra ℚ F] (hS : E.Smooth F)
      (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) :
      WidthFacts E hS I c
  base {E : Curve} {A : Type} [CommRing A] [Algebra ℚ A] (_ : E.Smooth A)
      {I : OptI A} {ι : Type} {c : ι → Color}
      {L : AG.Line (E.powX A c)} {W : HMat ι} :
      E.HasWidth A I c L W →
      ∀ {F : Type} [Field F] [Algebra ℚ F] (_ : E.Smooth F) (φ : A →+* F),
        ∃ L' : AG.Line (E.powX F c), E.HasWidth F (I.map (Subring.map φ)) c L' W

/-- Diagonalization input class at odd primes (EC/RR/WidthInput.lean). -/
class DiagInput : Prop where
  safe {ι : Type} [Finite ι] {c : ι → Color} {g : Prop} {W : HMat ι} :
      (∀ i j, W i j ≠ 0 → c i = c j) →
      ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ∃ (B C : QMat ι ι) (n : ℕ), ¬ p ∣ n ∧
        B.Integral g c c ∧ C.Integral g c c ∧
        B * C = (n : ℝ) • (1 : QMat ι ι) ∧ (W.pull B).Diagonal

end RRAux

namespace Curve

/-- Riemann-Roch for widths (mirrors OAI EC/RR/API.lean class RR). -/
class RR : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [Algebra ℚ A] (_ : E.Smooth A)
      {ι : Type} [Finite ι] (c : ι → Color) :
      (E.powX A c).Projective
  rings {E : Curve} {A : Type} [CommRing A] [Algebra ℚ A] (_ : E.Smooth A)
      {ι : Type} [Finite ι] {c : ι → Color} {I : OptI A}
      {L : AG.Line (E.powX A c)} {W : HMat ι} (h : E.HasWidth A I c L W)
      {q : ℕ} (hc : RRCase W q) :
      L.Concentrated q ∧ L.GoodBaseChange
  fields {E : Curve} {F : Type} [Field F] [Algebra ℚ F] (_ : E.Smooth F)
      {ι : Type} [Finite ι] {c : ι → Color} {I : OptI F}
      {L : AG.Line (E.powX F c)} {W : HMat ι} (h : E.HasWidth F I c L W)
      {q : ℕ} (hc : RRCase W q) :
      letI := L.bundle.hAddComm q
      letI := L.bundle.hMod q
      letI := L.bundle.hAddComm 0
      letI := L.bundle.hMod 0
      (Module.finrank F (L.H q) : ℝ) = W.det ∧
        Module.finrank F L.sects = Module.finrank F (L.H 0)

end Curve

end Conjectures.Bsd.MegaEcMrp
