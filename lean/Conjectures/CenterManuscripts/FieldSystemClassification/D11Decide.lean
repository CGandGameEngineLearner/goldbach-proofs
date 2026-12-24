import Conjectures.CenterManuscripts.FieldSystemClassification.D00High
import Conjectures.CenterManuscripts.FieldSystemClassification.F07RankFromPlane
import Conjectures.CenterManuscripts.FieldPointedEllipticModel
import Conjectures.CenterManuscripts.FieldGenusTests
import Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
import Conjectures.CenterManuscripts.FieldSystemClassification.D12Witness
import Conjectures.CenterManuscripts.FieldSystemClassification.D13Smooth
import Conjectures.CenterManuscripts.FieldFactorInfinity
import Conjectures.CenterManuscripts.FieldGeometricFactorTest
import Conjectures.CenterManuscripts.FieldFactorLoci
import Conjectures.CenterManuscripts.FieldSplitFactorFinite

/-
SPDX-License-Identifier: Apache-2.0
Number field plane curves. Uses the effective Mordell theorem from
lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
By Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
The entry includes the full license, notices and attribution.
-/

namespace FieldCurve

noncomputable section
open Classical Conjectures.CenterManuscripts

theorem rank_pos_iff {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] :
    0 < Module.finrank ℤ E.toAffine.Point ↔ Infinite E.toAffine.Point := by
  have : Module.Finite ℤ E.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine))
  rw [Nat.pos_iff_ne_zero,Ne,Module.finrank_eq_zero_iff_isTorsion,← not_finite_iff_infinite]
  apply not_congr
  refine ⟨Module.finite_of_fg_torsion _,?_⟩
  intro h
  exact isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev Input := A × P
abbrev Tuple := A × A × A × A × A
def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map fun t => Polynomial.C t.1 * Polynomial.X ^ t.2).sum
variable {K : Type} [Field K] [NumberField K] (a : K)
def valid (l : A) := minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤
def val (v : A) : K := Polynomial.aeval a (pol v)
def Z (p : P) := {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}
def H (p : P) : MvPolynomial (Fin 2) K :=
  (p.map fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).sum
def Abs (p : P) := Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p))
def Sm (p : P) := ∀ u ∈ Z a p, ∃ i : Fin 2,
  MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0
def Hi (p : P) := High (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p))
def Par (p : P) :=
  let L := AlgebraicClosure K
  let f := MvPolynomial.map (algebraMap K L) (H a p)
  ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y)
def DecidablePlane : Prop :=
  ∃ g : Input → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A),
    valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty)

theorem finite_high (p : P) (hp : Abs a p) (h : Hi a p) : (Z a p).Finite := by
  have key := high_finite (G := H a p) hp h
  refine key.subset ?_
  intro u hu
  change MvPolynomial.aeval ![u.1,u.2] (H a p) = 0
  simpa [H,map_list_sum,List.map_map,Function.comp_def] using
    (show (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 from hu)
end
end FieldCurve
