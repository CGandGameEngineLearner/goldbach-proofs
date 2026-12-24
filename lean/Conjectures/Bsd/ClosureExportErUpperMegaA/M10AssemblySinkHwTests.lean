import Conjectures.Bsd.ClosureExportErUpperMegaA.M03HwWindowPnt
import Conjectures.Bsd.ClosureExportErUpperMegaA.M06SqInterfaces
import Conjectures.Bsd.ClosureExportErUpperMegaA.M07SqEngineVfTunnel
import Conjectures.Bsd.ClosureExportErUpperMegaA.M08Ballet
import Conjectures.Bsd.ClosureExportErUpperMegaA.M09DeskAndFlux

/-!
Assembly.Sink, Cab, Compass, Lit, Coupons, Choreography, AirBudget, and the
parallel conditional big-block Target propositions slicing Assembly.Sink & HW.Tests
into 30-100-file-scale community milestones.
Adapted from OAI/NumberTheory/RankCircuits/Assembly/{Air,Cab,Coupon,Dance,Deliver,Sink,Stadium,Zephyr}.lean
and OAI/NumberTheory/EllipticRank/Down/{Finish,Test}.lean.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq Conjectures.Bsd.ErUpperMegaA.Square
open Filter

namespace Assembly

def airspace (z : Archive) : Set Nat.Primes := {p : Nat.Primes | p ∉ z.E.bad}

def Light (x : HReal) : Prop :=
  0 < x ∧ Much 2 1 x⁻¹ ∧ (QS 10000).Mod x⁻¹

structure Layout (I E : Type) where
  d : Ballet.Recipe
  slot : I → HReal → Slot
  edge : E → Nat.Primes
  Legal : Set Nat.Primes → Prop

def Layout.Bound {I E : Type} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℝ}
    (L : Layout I E) (G : Gear r) (R : Window.Tracks S θ) (χ : Window.Color) (K : ℝ) : Prop :=
  ∀ (P : Window.Palette) (spin : Bool) (X U c ζ g : ℝ)
    (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool)
    (t : ℝ) (a : Fin n → Window.Style),
    0 < X → P.cap ≤ 4 * X ^ 4 → (∀ i ∈ s, x i ∈ Set.Icc 0 U) →
    Window.Separated s x → (∀ i, 0 < m i) →
    Window.off s m (fun i j =>
      P.sortedScore X R χ ζ g (x i) (x j) (Window.mark spin (σ i) (σ j)) t (a i, a j) +
      (Window.width ^ 2 * c - X⁻¹ / 4)) ≤
      (K * (1 + G.charge) * (1 + U ^ 2)) * ∑ i ∈ s, m i ^ 2

def Budget {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℝ}
    (G : Gear r) (R : Window.Tracks S θ) (χ : Window.Color) (K : ℝ) : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] [Nonempty E] (L : Layout I E),
    L.Legal S → L.Bound G R χ K

def Budgets (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Window.Color) (r : ℝ) : Prop :=
  ∀ G : Gear r, ∃ (R : Window.Tracks S θ) (K : ℝ), 1 ≤ K ∧
    Budget G R Window.clear K ∧ Budget G R χ K

def AirBudget (z : Archive) : Prop :=
  Budgets (airspace z) z.E.θ z.E.flip z.rankR

structure Cab (z : Archive) extends Freeze.Flare z.main where
  air : z.Air
  Y : Freeze.Dome z.E → VF.Output z
  dawn : ∀ {p : Freeze.Dome z.E}, VF.Dawn z (Y p)

namespace Cab

def ret {z : Archive} (F : Cab z) (p : Param) : VF.Output z :=
  F.Y ⟨fun _ => p.h, p.θ, p.c, True⟩

def lamp {z : Archive} (F : Cab z) (s : Slot) (p : Param) : (z.main.X s).Flag :=
  (F.ret p).Y s

def move {z : Archive} (F : Cab z) (s : Slot) (w : HReal) (p : Param) : (z.main.X s).Flag :=
  z.main.moveAut (F.torch.swing s F.air.home) (F.lamp s p) |> fun X => z.main.X s |>.scaleFlag w X

def dance {z : Archive} (F : Cab z) (G : Gear z.rankR) (d : Ballet.Recipe) (q : Ballet.Strip) (ε : HReal) :
    Ballet.Play d q ε (z.main.X ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩) :=
  { P := F.lamp ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩ (Param.y 0)
    y := ⟨F.lamp _ (Param.y 0), fun _ => F.lamp _ (Param.y 0)⟩
    x := ⟨F.lamp _ (Param.x z.rankR G.m 0), fun _ => F.lamp _ (Param.x z.rankR G.m 0)⟩
    M := fun _ => F.torch.swing _ F.air.home
    vote := fun _ => F.lamp _ (Param.y 0) }

def PAS {z : Archive} (F : Cab z) : Prop :=
  ∀ {s : Slot}, s.Good gS → ∀ (p q : Param),
    AlmostLE 2 ((z.main.X s).nd (F.lamp s p) (F.lamp s q)).val (std (Param.ρ z.rankR p q))

def Lease {z : Archive} (F : Cab z) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Param,
    AlmostLE 2 (VF.sectionCost z 1 ((F.ret p).K 1)) (std (K * (1 + p.h ^ 2 + p.v ^ 2)))

def Gauges {z : Archive} (F : Cab z) : Prop :=
  ∀ {s : Slot}, s.Good gS → 0 ≤ (z.main.X s).dim.val ∧ F.torch.calibrated

def Rent {z : Archive} (F : Cab z) (s : Slot) (N : z.main.G.R) (a : ℝ) : Prop :=
  ∀ p : Param, AlmostLE 2
    ((z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
      ((z.main.X s).cut (F.lamp s p) 0)).val / N.val)
    (std (a * (1 + p.h ^ 2 + p.v ^ 2)))

def Coupon {z : Archive} (F : Cab z) (s : Slot) (N : z.main.G.R) (a : ℝ) (u : HReal) : Prop :=
  0 < u ∧ ∀ p : Param,
    AlmostLE 2
      ((z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
        ((z.main.X s).cut (F.move s (std p.θ * hsqrt u) p) 0)).val / N.val)
      (std (a * (1 + p.h ^ 2 + p.v ^ 2) + Param.L z.rankR p))

def Coupons {z : Archive} (F : Cab z) : Prop :=
  (∀ {s : Slot}, Station.Needle s →
    F.Rent s (z.main.X s).volumeUnit 1 →
    F.Coupon s (z.main.X s).volumeUnit 1 s.a) ∧
  (F.Rent ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩ (z.main.G.res 1) 0 →
    F.Coupon ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩ (z.main.G.res 1) 0 1)

structure Lit {z : Archive} (F : Cab z) : Prop where
  pas : F.PAS
  lease : F.Lease
  gauges : F.Gauges
  coupons : F.Coupons

def Choreography {z : Archive} (F : Cab z) : Prop :=
  ∀ G : Gear z.rankR, ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : Ballet.Recipe) (q : Ballet.Strip) (ε : HReal),
    0 < ε → (F.dance G d q ε).Quota
      (z.main.slotBundle ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩ 0 ⟨fun _ => 0, True⟩) K

end Cab

structure Compass {z : Archive} (F : Cab z) (ξ ε : HReal) where
  arc : Light ξ
  tangent : Light ε
  sharp : ∀ p, p ∉ z.E.bad → Real.sin (z.E.θ p) ≠ 0

end Assembly

namespace HW

def Tests : Prop :=
  ∀ e : EC.Env, ∀ r : ℕ, (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ Window.CellTests S e.θ e.flip r

end HW

namespace Targets

def SqPassageAndSoundness : Prop :=
  SQ.Passage ∧ SQ.Soundness

def SqTightAndPassagePlus : Prop :=
  SQ.Tight ∧ SQ.PassagePlus

def SqEngineAward : Prop :=
  SQ.Eng.Engine

def VfProducerRun : Prop :=
  ∀ [PlaceAPI] [SQ.Passage], VF.Producer

def BalletRunway : Prop :=
  Ballet.RunTheorem

def BalletPerformanceOfRun : Prop :=
  Ballet.RunTheorem → Ballet.Theorem

def CouponsAndChoreography : Prop :=
  ∀ [PlaceAPI] [SQ.Passage] [SQ.PassagePlus] {z : Archive} (F : Assembly.Cab z),
    F.Coupons ∧ F.Choreography

def CabAirBudgetSink : Prop :=
  ∀ [PlaceAPI] [SQ.Soundness] [SQ.Tight] [SQ.PassagePlus] [SQ.Eng.Engine]
    {z : Archive} (F : Assembly.Cab z),
    F.Lit → F.Choreography → Ballet.Theorem → Assembly.AirBudget z

def AirBudgetDeliversCellTests : Prop :=
  ∀ {z : Archive}, Assembly.AirBudget z →
    ∀ r : ℕ, (r = 0 ∨ r = z.E.r ∧ z.E.Untwisted) →
      ∀ T : Set Nat.Primes, Tᶜ.Finite →
        ∃ S ⊆ T, Sᶜ.Finite ∧ Window.CellTests S z.E.θ z.E.flip r

def DownFinishToHwTests : Prop :=
  ∀ [PlaceAPI],
    SQ.Soundness →
    SQ.Tight →
    SQ.PassagePlus →
    SQ.Eng.Engine →
    VF.Producer →
    (∀ {z : Archive} (F : Assembly.Cab z), F.Coupons) →
    (∀ {z : Archive} (F : Assembly.Cab z), F.Choreography) →
    Ballet.Theorem →
    PNT.Effective →
    Desk.Arranges →
    (∀ [SQ.Passage] [VF.Producer], Down.Activate) →
    EC.Existence →
    HW.Tests

def UpperArithmeticOfTests : Prop :=
  PNT.Effective → EC.Existence → HW.Tests → HW.CompletionExistence → HW.Upper

def HeckeWeilFoldedCellCover : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ F : HeckeWeil.Win.Phys.Fold,
      0 < F.n ∧
      (∀ i : Fin F.n, 0 < (F.chart i).b) ∧
      1 - ε ≤ ∑ i : Fin F.n, F.mass i ∧
      (∀ z : HeckeWeil.Win.Phys.Plane, z 1 = 0 → F.Y z ≤ |z 0|)

end Targets

end Conjectures.Bsd.ErUpperMegaA
