import Conjectures.Bsd.ClosureExportRcBalletMega.M07BalletCore

/-!
Faithful zero-command execution interfaces for `RankCircuits.Torque.Ballet`:
`φ`, `room`, `radius`, `rate`, `toll`, `bill`, `factor`, `Span`, `Jog`, `Step`,
`Session`, `Play.Run`, `RunTheorem`, and `Theorem`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Torque/Ballet/{Run,Budget,Session,Chain,Ends,Finale,Keys,Kick,Line,Moment,Threshold}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Ballet

open NSA HX Square

def nr {d : Recipe} (r : d.RunIdx) : ℕ := r.val + 1

def φ (d : Recipe) (k : ℕ) : ℝ := if d.rank then (k : ℝ) else 0

def room (d : Recipe) (q : Strip) (K : ℝ) : ℝ :=
  K * q.δ d * (1 + q.C + (d.N : ℝ) * q.tail)

def radius (d : Recipe) (q : Strip) (x : ℝ) : ℝ :=
  6 * q.δ d * (1 + q.C) + q.δ d * x

def rate (d : Recipe) (q : Strip) (m K : ℝ) : ℝ :=
  K * (1 + m) * (1 + q.C)

def toll (d : Recipe) (q : Strip) (m K x : ℝ) : ℝ :=
  (q.δ d * (1 + q.C) + q.δ d * x) * rate d q m K

def bill (d : Recipe) (q : Strip) (m K : ℝ) : ℝ :=
  2 * toll d q m K q.C + (m / 2) * (41 * room d q K * (K * q.δ d))

def factor (m K : ℝ) : ℝ :=
  max 1 (4 * (1 + m) * K * K)

def Span {G : Scale} {κ : HX.Sig G} {V : SpaceObj G κ} (X Y : V.Flag) (e : ℝ) : Prop :=
  AlmostLE (std 1) (V.nd X Y).val (std e)

def Jog {G : Scale} {κ : HX.Sig G} {V : SpaceObj G κ} (X Y : V.Flag) (b : ℝ) : Prop :=
  0 ≤ b ∧ V.nudged X Y (std b)

/-- Lift of a raw midpoint step to the tangent view mirroring `Ballet.Step`. -/
structure TangentStep (Tang : Type) (Flag : Type) (Seen : Tang → Flag → Prop)
    (leTang : Tang → Tang → Prop) (trTang : Tang → ℝ) (L : Flag → Flag) where
  act : Tang → Tang
  seen : ∀ (X : Flag) (x : Tang), Seen x X → Seen (act x) (L X)
  mono : ∀ (x y : Tang), leTang x y → leTang (act x) (act y)
  trace : ∀ (x y : Tang), trTang (act x) - trTang (act y) = trTang x - trTang y

def Play.tick {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (r : d.RunIdx) (W : V.Flag) (t h : ℝ)
    (X : V.Flag) : V.Flag :=
  V.segFlag (V.addFlag X (V.scaleFlag (std (t * h)) W))
    (V.addFlag X (V.scaleFlag (std (-(t * h))) W)) (std (1 / 2 : ℝ))

def Play.store {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (S : ℕ → V.Flag) (k : ℕ) : V.Flag :=
  V.moveAut (p.M 0) (S k)

def Play.opening {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (S : ℕ → V.Flag) (r : d.RunIdx) : V.Flag :=
  V.prodFlag (V.moveAut (p.M (nr r)) p.y.base) (p.store S r.val)

def Play.ending {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (S : ℕ → V.Flag) (r : d.RunIdx) : V.Flag :=
  V.prodFlag (p.goal r) (p.store S (nr r))

/-- Price-independent runway mirroring `Ballet.Play.Run`. -/
structure Play.Run {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (K : ℝ) (S : ℕ → V.Flag) : Prop where
  zero : Span (S 0) p.y.base 0
  approx : ∀ k : ℕ, k ≤ d.N → Span (S k) (p.Y (std (φ d k))) (20 * room d q K)
  approach : ∀ (r : d.RunIdx) (W : V.Flag), p.Gate (nr r) W →
    ∀ (reach : ℝ → V.Flag → Prop),
    (∃ X : V.Flag, reach 0 X ∧ Span X (p.opening S r) 0) →
    (∀ t u : ℝ, t ≤ u → ∀ X : V.Flag, reach t X → reach u X) →
    (∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ q.C →
      ∀ X : V.Flag, reach t X → reach (t + h) (p.tick r W t h X)) →
    ∀ e : ℝ, 0 < e →
    ∃ X : V.Flag, reach q.C X ∧ Span X (p.ending S r) e

/-- Single-round session record mirroring `Ballet.Session`. -/
structure Session {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    (p : Play d q ε V) (a : C.Bundle V V') (m K : ℝ) (z : G.R)
    (S : ℕ → V.Flag) (r : d.RunIdx) where
  main : V.Flag
  mem : V.Flag
  main_fits : V.fits main C.RoofH.bound
  mem_fits : V.fits mem C.RoofH.bound
  main_in : Span main (p.center (.some r)) 0
  mem_in : Span mem (p.store S r.val) 0
  laws : Laws p a m K z
  run : p.Run K S

def Session.origin {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    {p : Play d q ε V} {a : C.Bundle V V'} {m K : ℝ} {z : G.R}
    {S : ℕ → V.Flag} {r : d.RunIdx} (s : Session p a m K z S r) : V.Flag :=
  V.prodFlag s.main s.mem

def Session.target {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    {p : Play d q ε V} {a : C.Bundle V V'} {m K : ℝ} {z : G.R}
    {S : ℕ → V.Flag} {r : d.RunIdx} (s : Session p a m K z S r) : V.Flag :=
  V.prodFlag (p.ante (.some r)) (p.vote (nr r))

def Session.price {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    {p : Play d q ε V} {a : C.Bundle V V'} {m K : ℝ} {z : G.R}
    {S : ℕ → V.Flag} {r : d.RunIdx} (s : Session p a m K z S r) (X : V.Flag) : HReal :=
  cost (C.bundlePair a) ε m X s.target

structure Session.Reach {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    {p : Play d q ε V} {a : C.Bundle V V'} {m K : ℝ} {z : G.R}
    {S : ℕ → V.Flag} {r : d.RunIdx} (s : Session p a m K z S r) (x : ℝ) (X : V.Flag) : Prop where
  move : Jog X s.origin (radius d q x)
  cap : Capped (hsub (s.price X) (s.price s.origin)) (toll d q m K x)

/-- Structural metric and nudge laws on `SpaceObj` used to chain `Session.settle`. -/
class SpaceLaws : Prop where
  nudged_refl : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X : V.Flag) (b : ℝ),
    0 ≤ b → V.nudged X X (std b)
  nudged_mono : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X Y : V.Flag) {a b : ℝ},
    a ≤ b → V.nudged X Y (std a) → V.nudged X Y (std b)
  nudged_trans : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X Y Z : V.Flag) {a b : ℝ},
    V.nudged X Y (std a) → V.nudged Y Z (std b) → V.nudged X Z (std (a + b))
  fits_of_nudged : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X Y : V.Flag)
    (bd : G.R) (b : ℝ), V.fits Y bd → V.nudged X Y (std b) → V.fits X bd
  much_of_span_zero : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X Y : V.Flag),
    Span X Y 0 → Much (V.nd X Y).val (std 1)
  span_of_much : ∀ {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) (X Y : V.Flag),
    Much (V.nd X Y).val (std 1) → Span X Y 0
  vote_zero : ∀ {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V), p.vote 0 = p.x.base
  vote_final : ∀ {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V),
    p.vote d.N = if d.rank then p.x.run (fun _ => ε) else p.x.base
  cost_move_eq : ∀ {G : Scale} {κ : HX.Sig G} {C : Curve G κ}
    {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    (p : Play d q ε V) (a : C.Bundle V V') (m : ℝ) (U : V.Flag) (j : ℕ),
    cost a ε m (V.moveAut (p.M 0) U) (V.moveAut (p.M 0) (p.vote j)) =
      cost a ε m U (p.vote j)
  step_cost_scale : ∀ (d : Recipe) (q : Strip) (m K : ℝ),
    0 < m → 1 ≤ K → (d.N : ℝ) * bill d q m K ≤ factor m K * q.loss d

/-- Finite-step machine hypothesis feeding `Play.Run` from `Fit`. -/
class RunMachineHyp : Prop where
  drive : ∀ {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) {z : G.R} {K : ℝ},
    Fit p z K →
    ∃ S : ℕ → V.Flag,
      Span (S 0) p.y.base 0 ∧
      (∀ k : ℕ, k ≤ d.N → Span (S k) (p.Y (std (φ d k))) (20 * room d q K)) ∧
      (∀ (r : d.RunIdx) (W : V.Flag), p.Gate (nr r) W →
        ∀ e : ℝ, 0 < e →
        ∃ (k : ℕ) (X₀ : V.Flag) (tSeq hSeq : ℕ → ℝ),
          Span X₀ (p.opening S r) 0 ∧
          tSeq 0 = 0 ∧
          (∀ i : ℕ, i < k → 0 ≤ tSeq i ∧ 0 < hSeq i ∧ tSeq i + hSeq i ≤ q.C ∧
            tSeq (i + 1) = tSeq i + hSeq i) ∧
          tSeq k ≤ q.C ∧
          Span (Nat.rec (motive := fun _ => V.Flag) X₀
            (fun i X => p.tick r W (tSeq i) (hSeq i) X) k) (p.ending S r) e)

/-- Price-free runway theorem target mirroring `Ballet.Fit → ∃ S, Play.Run`. -/
def RunTheorem : Prop :=
  ∀ {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) {z : G.R} {K : ℝ},
    Fit p z K → ∃ S : ℕ → V.Flag, p.Run K S

/-- Session settlement hypothesis linking `Session` geometry to per-round output flags. -/
def SessionSettleHyp : Prop :=
  ∀ {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    {p : Play d q ε V} {a : C.Bundle V V'} {m K : ℝ} {z : G.R}
    {S : ℕ → V.Flag} {r : d.RunIdx} (s : Session p a m K z S r),
    ∃ F U : V.Flag,
      Jog F s.main (radius d q q.C) ∧
      Jog U s.mem (radius d q q.C) ∧
      Span F (p.goal r) 0 ∧
      Span U (p.store S (nr r)) 0 ∧
      Capped
        (hadd (hsub (cost a ε m F (p.ante (.some r))) (cost a ε m s.main (p.ante (.some r))))
              (hsub (cost a ε m U (p.vote (nr r))) (cost a ε m s.mem (p.vote r.val))))
        (bill d q m K)

/-- Full Ballet performance theorem mirroring `Ballet.Theorem` in `Finale.lean`. -/
def Theorem : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κ : HX.Sig G} {C : Curve G κ}
      {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
      {d : Recipe} {q : Strip} {ε : HReal}
      (p : Play d q ε V) {z : G.R} (a : C.Bundle V V'),
      Floor C V ε →
      p.Packs z →
      p.Angle K →
      p.Quota a K →
      p.Perform a m K'

end Conjectures.Bsd.RcBalletMega.Ballet
