import Conjectures.Bsd.ClosureExportErUpperMegaA.M05SquareAndArchive

/-!
Faithful zero-sugar Ballet interface: Recipe, Strip, Bin, Dir, Card, Spin, Play,
Floor, Packs, Angle, Gate, Quota, Perform, Run, RunTheorem, and Theorem.
Adapted from OAI/NumberTheory/RankCircuits/Torque/Ballet/{Seams,Base,Run,Finale}.lean.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA.Ballet

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth Conjectures.Bsd.ErUpperMegaA.Square

structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 0 < N
  jitter : 0 < η
  small : η ≤ 1

abbrev Recipe.RunIdx (d : Recipe) := Fin d.N
abbrev Recipe.Reg (d : Recipe) := Option d.RunIdx

structure Strip where
  C : ℝ
  δ : Recipe → ℝ
  tail : ℝ
  loss : Recipe → ℝ
  premium : Recipe → ℝ
  clip : 0 ≤ C
  δ_pos : ∀ d, 0 < δ d
  tail_pos : 0 < tail
  premium_pos : ∀ d, 0 < premium d

inductive Bin
  | main
  | store

structure Dir where
  b : Bin → ℝ
  m : Bin → ℝ

structure Card where
  b : Bin → ℝ
  m : Bin → ℝ
  Sorted : Dir → ℝ → Prop

structure Spin {G : Scale} {κ : HX.Sig G} (V : HX.SpaceObj G κ) where
  base : V.Flag
  run : (HNat → HReal) → V.Flag

structure Play {G : Scale} {κ : HX.Sig G} (d : Recipe) (q : Strip) (ε : HReal)
    (V : HX.SpaceObj G κ) where
  P : V.Flag
  y : Spin V
  x : Spin V
  M : ℕ → V.Aut
  vote : ℕ → V.Flag

def fee {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH} {V : HX.SpaceObj G κC}
    {V' : HPrime → HX.SpaceObj G κH} (a : C.Bundle V V') (ε : HReal) (F : V.Flag) : HReal :=
  (C.bundleHeight a F).val / (G.res ε).val

def cost {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH} {V : HX.SpaceObj G κC}
    {V' : HPrime → HX.SpaceObj G κH} (a : C.Bundle V V') (ε : HReal) (m : ℝ)
    (F U : V.Flag) : HReal :=
  fee a ε F + (G.ofReal (m / 2)).val * (V.nd F U).val ^ 2

def no {d : Recipe} : d.Reg → ℕ
  | .none => 0
  | .some j => j.val + 1

def budget {d : Recipe} (q : Strip) : d.Reg → ℝ
  | .none => d.N * (8 * (1 + q.C) * q.δ d)
  | .some _ => 8 * (1 + q.C) * q.δ d

def tempo (d : Recipe) (ε : HReal) : HReal := ε / std (d.N : ℝ)

def Play.center {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (no r)) p.y.base

def Play.ante {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (no r)) p.x.base

def Play.post {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) : d.Reg → V.Flag
  | .none => if d.rank then V.moveAut (p.M 0) (p.x.run (fun _ => ε)) else p.ante .none
  | .some j => p.ante (.some j)

def Play.goal {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (j : d.RunIdx) : V.Flag :=
  V.moveAut (p.M (no (.some j))) (p.vote (no (.some j)))

def Play.Y {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (u : HReal) : V.Flag :=
  p.y.run (fun _ => tempo d ε * u)

def Play.X {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (u : HReal) : V.Flag :=
  p.x.run (fun _ => tempo d ε * u)

def Play.Perform {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH} {d : Recipe} {q : Strip}
    {ε : HReal} {V : HX.SpaceObj G κC} {V' : HPrime → HX.SpaceObj G κH}
    (p : Play d q ε V) (a : C.Bundle V V') (m K : ℝ) : Prop :=
  ∀ F : d.Reg → V.Flag, (∀ r, V.fits (F r) C.RoofH) →
    (∀ r, Much 2 (V.nd (F r) (p.center r)).val 1) →
    ∃ T : d.Reg → V.Flag,
      (∀ r, V.nudged (T r) (F r) (std (budget q r))) ∧
      (∀ j, Much 2 (V.nd (T (.some j)) (p.goal j)).val 1) ∧
      (∑ r : d.Reg, (cost a ε m (T r) (p.post r) - cost a ε m (F r) (p.ante r))) ≤
        std (K * q.loss d)

structure Play.Packs {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (z : G.R) : Prop where
  box : V.box p.P (1 / 2)
  y_zero : p.y.run (fun _ => 0) = p.y.base
  x_zero : p.x.run (fun _ => 0) = p.x.base
  y_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.y.run (fun _ => u)) = V.ntr p.y.base
  x_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.x.run (fun _ => u)) = V.ntr p.x.base
  y_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.y.run (fun _ => u))).val 1
  x_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.x.run (fun _ => u))).val 1
  z_pos : 0 < z.val

structure Play.Angle {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (K : ℝ) : Prop where
  line : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧ ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostEq 2 (V.nd (p.Y u) (p.Y v)).val ((G.ofReal (A * q.δ d)).val * (G.res |u - v|).val)
  tail : ∀ s c : ℝ, IsSign s → 0 < c →
    (V.ntail (p.Y (std s)) (p.Y 0) (G.ofReal (-(q.δ d * c)))).val ≤
      std (q.δ d * (K / (1 + c) ^ 2)) ∧
    (V.ntail (p.Y 0) (p.Y (std s)) (G.ofReal (-(q.δ d * c)))).val ≤
      std (q.δ d * (K / (1 + c) ^ 2))
  lipschitz : ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostLE 2 (V.nd (p.X u) (p.X v)).val ((G.ofReal (K * q.δ d)).val * (G.res |u - v|).val)
  switch : ∀ j : ℕ, j < d.N →
    ((V.nd (p.Y j) (p.X (j + 1))).val ^ 2 - (V.nd (p.Y j) (p.X j)).val ^ 2) ≤
      std (K * (q.δ d) ^ 2)

structure Play.Gate {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (j : ℕ) (R : V.Flag) : Prop where
  box : V.box R 4
  nonneg_npair : 0 ≤ (V.npair R R).val
  size_bound : ∀ D : Dir, (V.npair R R).val ≤ std (8 * (1 + q.C) * q.δ d + D.b .main * 0)

structure Play.Quota {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH} {d : Recipe} {q : Strip}
    {ε : HReal} {V : HX.SpaceObj G κC} {V' : HPrime → HX.SpaceObj G κH}
    (p : Play d q ε V) (a : C.Bundle V V') (K : ℝ) : Prop where
  gate : ∀ j : ℕ, 0 < j → j ≤ d.N →
    ∃ R : V.Flag, p.Gate j R ∧ fee (C.bundlePair a) ε (HX.prodFlag R R) ≤ std (K * q.premium d)
  ramp : ∀ j : ℕ, 0 < j → j ≤ d.N →
    fee a ε (V.moveAut (p.M j) p.P) ≤ std (K * q.premium d)
  jitter : ∀ (j : ℕ) (s : ℝ), j ≤ d.N → IsSign s →
    fee a ε (V.moveAut (p.M j) p.P) ≤ std (K * q.premium d)

structure Floor {G : Scale} {κC κH : HX.Sig G} (C : Curve G κC κH) (V : HX.SpaceObj G κC) (ε : HReal) : Prop where
  pos : 0 < ε
  small : Grow 2 ε 1
  inv : C.RoofH.Mod ε⁻¹
  large : Scale.lt (ScaleSeq.QS 400000) G
  dim_pos : 0 < V.dim.val
  dim : AlmostLE (G.res C.RoofH.v).val V.dim.val 1
  inv_dim : AlmostLE (G.res C.RoofH.v).val 1 V.dim.val

def φ (d : Recipe) (k : ℕ) : ℝ := if d.rank then k else 0

def room (d : Recipe) (q : Strip) (K : ℝ) : ℝ := K * q.δ d * (1 + q.C + d.N * q.tail)

def Span {G : Scale} {κ : HX.Sig G} (V : HX.SpaceObj G κ) (X Y : V.Flag) (e : ℝ) : Prop :=
  (V.nd X Y).val ≤ std e

structure Play.Run {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (K : ℝ) (S : ℕ → V.Flag) : Prop where
  zero : Span V (S 0) p.y.base 0
  approx : ∀ k, k ≤ d.N → Span V (S k) (p.Y (std (φ d k))) (20 * room d q K)
  approach : ∀ (r : d.RunIdx) (W : V.Flag), p.Gate (r.val + 1) W →
    ∀ (reach : ℝ → (HX.prodObj V V).Flag → Prop),
    (∃ X : (HX.prodObj V V).Flag, reach 0 X ∧ Span (HX.prodObj V V) X (HX.prodFlag (V.moveAut (p.M (r.val + 1)) p.y.base) (V.moveAut (p.M 0) (S r.val))) 0) →
    (∀ t u, t ≤ u → ∀ X : (HX.prodObj V V).Flag, reach t X → reach u X) →
    ∀ e : ℝ, 0 < e →
    ∃ X : (HX.prodObj V V).Flag, reach q.C X ∧ Span (HX.prodObj V V) X (HX.prodFlag (p.goal r) (V.moveAut (p.M 0) (S (r.val + 1)))) e

structure Fit {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) (z : G.R) (K : ℝ) : Prop where
  small : Grow 2 ε 1
  large : Scale.lt (ScaleSeq.QS 400000) G
  wide : (G.res G.v⁻¹).val ≤ V.dim.val
  pack : p.Packs z
  angle : p.Angle K
  one : 1 ≤ K

def RunTheorem : Prop :=
  ∀ {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : HX.SpaceObj G κ} (p : Play d q ε V) {z : G.R} {K : ℝ},
    Fit p z K → ∃ S : ℕ → V.Flag, p.Run K S

def Theorem : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH}
      {V : HX.SpaceObj G κC} {V' : HPrime → HX.SpaceObj G κH}
      {d : Recipe} {q : Strip} {ε : HReal}
      (p : Play d q ε V) {z : G.R} (a : C.Bundle V V'),
      Floor C V ε →
      p.Packs z →
      p.Angle K →
      p.Quota a K →
      p.Perform a m K'

end Conjectures.Bsd.ErUpperMegaA.Ballet
