import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureExportHwCoreMega

/-!
Faithful v2 repairs for the three refuted Upper Mega targets:
1. L-bsd-closure-er-ballet-runway (ErUpperMegaA.Targets.BalletRunway):
   restores the missing step hypothesis and tick operator in Play.Run.approach
   (source: RankCircuits/Torque/Ballet/Run.lean:69-77 and Finale.lean:94-121).
2. L-bsd-closure-hw-folded-aperture-cover (ErUpperMegaA.Targets.HeckeWeilFoldedCellCover,
   and identically HwCoreMega.WinPhys.FoldCoverProp):
   removes the spurious subadditivity constraint from IsHP on Y and restores
   seg z = max (z 1) 0 plus full DirectionV2 hypotheses on D
   (source: HeckeWeil/Window/Direction.lean:28-42 and Folding.lean:64-103).
3. L-bsd-closure-er-zeta-explicit-psi-theory (ErUpperMegaB.Zeta.ExplicitPsiTheory):
   restores the missing factor ((n + 2) * (n + 1)) in Moment.val
   (source: RankCircuits/Analytic/Zeta/Moments.lean:21-23).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, and zero instances are declared in this module.
-/

noncomputable section

namespace Conjectures.Bsd.BridgeUpperMega.V2

open Filter MeasureTheory Real NumberField
open scoped Topology

/-! ## Repair 1: BalletRunwayV2 (restored tick and step hypothesis) -/

abbrev TickOp {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {V : ErUpperMegaA.HX.SpaceObj G κ} (d : ErUpperMegaA.Ballet.Recipe) : Type :=
  d.RunIdx → (ErUpperMegaA.HX.prodObj V V).Flag → ℝ → ℝ →
    (ErUpperMegaA.HX.prodObj V V).Flag → (ErUpperMegaA.HX.prodObj V V).Flag

def openingV2 {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V)
    (rampAmt : d.RunIdx → ℝ) (S : ℕ → V.Flag) (r : d.RunIdx) :
    (ErUpperMegaA.HX.prodObj V V).Flag :=
  ErUpperMegaA.HX.prodFlag
    (V.moveAut (p.M (r.val + 1))
      (V.addFlag p.y.base (V.scaleFlag (ErUpperMegaA.NSA.std (rampAmt r)) p.P)))
    (V.moveAut (p.M 0) (S r.val))

def endingV2 {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V)
    (S : ℕ → V.Flag) (r : d.RunIdx) :
    (ErUpperMegaA.HX.prodObj V V).Flag :=
  ErUpperMegaA.HX.prodFlag (p.goal r) (V.moveAut (p.M 0) (S (r.val + 1)))

structure RunV2 {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V) (K : ℝ)
    (tick : TickOp (V := V) d) (rampAmt : d.RunIdx → ℝ)
    (S : ℕ → V.Flag) : Prop where
  zero : ErUpperMegaA.Ballet.Span V (S 0) p.y.base 0
  approx : ∀ k : ℕ, k ≤ d.N →
    ErUpperMegaA.Ballet.Span V (S k)
      (p.Y (ErUpperMegaA.NSA.std (ErUpperMegaA.Ballet.φ d k)))
      (20 * ErUpperMegaA.Ballet.room d q K)
  approach : ∀ (r : d.RunIdx) (W : (ErUpperMegaA.HX.prodObj V V).Flag),
    p.Gate (r.val + 1) W.1 → p.Gate (r.val + 1) W.2 →
    ∀ (reach : ℝ → (ErUpperMegaA.HX.prodObj V V).Flag → Prop),
    (∃ X : (ErUpperMegaA.HX.prodObj V V).Flag,
      reach 0 X ∧ ErUpperMegaA.Ballet.Span (ErUpperMegaA.HX.prodObj V V) X (openingV2 p rampAmt S r) 0) →
    (∀ t u : ℝ, t ≤ u → ∀ X : (ErUpperMegaA.HX.prodObj V V).Flag,
      reach t X → reach u X) →
    (∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ q.C →
      ∀ X : (ErUpperMegaA.HX.prodObj V V).Flag,
        reach t X → reach (t + h) (tick r W t h X)) →
    ∀ e : ℝ, 0 < e →
    ∃ X : (ErUpperMegaA.HX.prodObj V V).Flag,
      reach q.C X ∧ ErUpperMegaA.Ballet.Span (ErUpperMegaA.HX.prodObj V V) X (endingV2 p S r) e

structure RunMachineV2 {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V) (K : ℝ)
    (tick : TickOp (V := V) d) (rampAmt : d.RunIdx → ℝ) : Prop where
  exists_chain :
    ∃ S : ℕ → V.Flag,
      ErUpperMegaA.Ballet.Span V (S 0) p.y.base 0 ∧
      (∀ k : ℕ, k ≤ d.N →
        ErUpperMegaA.Ballet.Span V (S k)
          (p.Y (ErUpperMegaA.NSA.std (ErUpperMegaA.Ballet.φ d k)))
          (20 * ErUpperMegaA.Ballet.room d q K)) ∧
      (∀ (r : d.RunIdx) (W : (ErUpperMegaA.HX.prodObj V V).Flag),
        p.Gate (r.val + 1) W.1 → p.Gate (r.val + 1) W.2 →
        ∀ e : ℝ, 0 < e →
        ∃ (k : ℕ) (X₀ : (ErUpperMegaA.HX.prodObj V V).Flag) (tSeq hSeq : ℕ → ℝ),
          ErUpperMegaA.Ballet.Span (ErUpperMegaA.HX.prodObj V V) X₀ (openingV2 p rampAmt S r) 0 ∧
          tSeq 0 = 0 ∧
          (∀ i : ℕ, i < k →
            0 ≤ tSeq i ∧ 0 < hSeq i ∧ tSeq i + hSeq i ≤ q.C ∧
            tSeq (i + 1) = tSeq i + hSeq i) ∧
          tSeq k ≤ q.C ∧
          ErUpperMegaA.Ballet.Span (ErUpperMegaA.HX.prodObj V V)
            (Nat.rec (motive := fun _ => (ErUpperMegaA.HX.prodObj V V).Flag) X₀
              (fun i X => tick r W (tSeq i) (hSeq i) X) k)
            (endingV2 p S r) e)

def BalletRunwayV2 : Prop :=
  ∀ {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V) {z : G.R} {K : ℝ}
    (tick : TickOp (V := V) d) (rampAmt : d.RunIdx → ℝ),
    ErUpperMegaA.Ballet.Fit p z K →
    RunMachineV2 p K tick rampAmt →
    ∃ S : ℕ → V.Flag, RunV2 p K tick rampAmt S

def BalletPerformanceOfRunV2 : Prop :=
  (∀ {G : ErUpperMegaA.NSA.Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : ErUpperMegaA.Ballet.Recipe} {q : ErUpperMegaA.Ballet.Strip}
    {ε : ErUpperMegaA.NSA.HReal} {V : ErUpperMegaA.HX.SpaceObj G κ}
    (p : ErUpperMegaA.Ballet.Play d q ε V) {z : G.R} {K : ℝ},
    ErUpperMegaA.Ballet.Fit p z K →
    ∃ (tick : TickOp (V := V) d) (rampAmt : d.RunIdx → ℝ),
      RunMachineV2 p K tick rampAmt) →
  BalletRunwayV2 →
  ErUpperMegaA.Ballet.Theorem

/-! ## Repair 2: HeckeWeilFoldedCellCoverV2 (no subadditivity on Y, exact segV2) -/

abbrev PlaneV2 := ErUpperMegaA.HeckeWeil.Win.Phys.Plane

def segV2 (z : PlaneV2) : ℝ := max (z 1) 0

def IsHPV2 (f : PlaneV2 → ℝ) : Prop :=
  Continuous f ∧ ∀ (t : ℝ) (x : PlaneV2), 0 ≤ t → f (t • x) = t * f x

structure DirectionV2 (D : PlaneV2 → ℝ) : Prop where
  hp : IsHPV2 D
  convex : ConvexOn ℝ Set.univ D
  thick : ∃ c : ℝ, 0 < c ∧ ∀ z : PlaneV2, c * (|z 0| + |z 1|) ≤ D z
  le_seg : ∀ z : PlaneV2, segV2 z ≤ D z
  remainder_convex : ConvexOn ℝ Set.univ (fun z => D z - segV2 z)

structure FoldV2 where
  D : PlaneV2 → ℝ
  Y : PlaneV2 → ℝ
  directionD : DirectionV2 D
  regularY : IsHPV2 Y
  nonnegY : ∀ z : PlaneV2, 0 ≤ Y z
  upperY : ∀ z : PlaneV2, Y z ≤ segV2 z
  K : ℝ
  K_nonneg : 0 ≤ K
  defect : ∀ x y : PlaneV2, |Y (x + y) - Y x - Y y| ≤ K * (D x + D y - D (x + y))
  n : ℕ
  chart : Fin n → ErUpperMegaA.HeckeWeil.Win.Phys.Cell
  disjoint : Pairwise fun i j => Disjoint (chart i).interval (chart j).interval
  d : Fin n → (PlaneV2 →L[ℝ] ℝ)
  different : Function.Injective d
  le : ∀ i z, d i z ≤ D z
  hits : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ ErUpperMegaA.HeckeWeil.Win.cell →
    D ((chart i).lift r y) = d i ((chart i).lift r y)
  lifts : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ ErUpperMegaA.HeckeWeil.Win.cell →
    Y ((chart i).lift r y) = r * y
  mass : Fin n → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  mass_le : ∀ i y, y ∈ ErUpperMegaA.HeckeWeil.Win.cell → mass i ≤ (chart i).jac y

def HeckeWeilFoldedCellCoverV2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ F : FoldV2,
      0 < F.n ∧
      (∀ i : Fin F.n, 0 < (F.chart i).b) ∧
      1 - ε ≤ ∑ i : Fin F.n, F.mass i ∧
      (∀ z : PlaneV2, F.D z ≤ segV2 z + ε * (|z 0| + |z 1|))

def HwCoreFoldCoverV2 : Prop := HeckeWeilFoldedCellCoverV2

/-! ## Repair 3: ExplicitPsiTheoryV2 (restored ((n + 2) * (n + 1)) factor in Moment.val) -/

structure MomentV2 (n : ℕ) (f : ℝ → ℂ) (v : ℂ) : Prop where
  cont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ n * f x) (Set.Icc 0 1)
  val : (((n : ℂ) + 2) * ((n : ℂ) + 1)) * (∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * f x) = v

class ExplicitPsiTheoryV2 : Prop where
  wave_moment : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ),
    MomentV2 n (ErUpperMegaB.Zeta.waves K) (-ErUpperMegaB.Zeta.formGrad K ((n : ℂ) + 2))
  ramps_moment : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ),
    0 < n →
      MomentV2 n (fun x => (ErUpperMegaB.Zeta.ramps K x : ℂ))
        (ErUpperMegaB.Zeta.pitch K ((n : ℂ) + 2))
  explicit : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {x : ℝ},
    x ∈ Set.Ioc (0 : ℝ) 1 →
      ErUpperMegaB.Zeta.waves K x =
        (((1 - x) * Real.log x +
          ErUpperMegaB.Zeta.offsetTerm K * (1 - x) +
          ErUpperMegaB.Zeta.d K / 2 * ErUpperMegaB.Zeta.arch (ErUpperMegaB.Zeta.k K) x +
          ErUpperMegaB.Zeta.ramps K x : ℝ) : ℂ)
  psi_limit : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    Tendsto (fun t => Real.exp (-t) * ErUpperMegaB.Zeta.psi K t) atTop (nhds 1)
  pnt_basic : ErUpperMegaB.PNT.Basic
  psi_effective : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ErUpperMegaB.Zeta.RH K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |ErUpperMegaB.Zeta.psi K t - Real.exp t| ≤ C * Real.exp (t / 2) * (1 + t) ^ 2
  pnt_effective_of_rh :
    letI : IsGalois ℚ ℚ := IsGalois.self ℚ
    ErUpperMegaB.Zeta.RH ℚ → ErUpperMegaB.PNT.Effective

end Conjectures.Bsd.BridgeUpperMega.V2
