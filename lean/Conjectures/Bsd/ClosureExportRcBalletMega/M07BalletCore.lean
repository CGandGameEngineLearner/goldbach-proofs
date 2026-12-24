import Conjectures.Bsd.ClosureExportRcBalletMega.M06HxSquareArchive

/-!
Faithful zero-command core interfaces for `RankCircuits.Torque.Ballet`:
`Recipe`, `Strip`, `Bin`, `Dir`, `Card`, `Spin`, `Play`, `fee`, `cost`, `no`,
`budget`, `tempo`, `Perform`, `Spin.Packs`, `Play.Packs`, `Play.Angle`,
`Play.Gate`, `Play.Quota`, `Floor`, `Wide`, `Fit`, and `Laws`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Torque/Ballet/{Seams,Base,Prices,Signals,Flags,Label,Alignment,Duet,Plane,Screen,Spots,Sway,Pack}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Ballet

open NSA HX Square

/-- Game-global recipe parameters mirroring `Assembly.Recipe` / `Ballet.Recipe`. -/
structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1 / 10
  integer : ∃ k : ℕ, η = (2 * (k : ℝ))⁻¹

namespace Recipe

def casts (d : Recipe) : Prop := 1 ≤ (d.N : ℝ)

def fee (d : Recipe) : ℝ := if d.rank then d.η ^ 2 else 1

abbrev RunIdx (d : Recipe) := Fin d.N
abbrev Reg (d : Recipe) := Option d.RunIdx

def edge (d : Recipe) {r : ℝ} (G : Assembly.Gear r) : ℝ :=
  if d.rank then G.g else 0

end Recipe

/-- Slot strip data mirroring `Assembly.Strip`. -/
structure Strip where
  x : ℝ
  ℓ : ℝ
  m : ℝ
  C : ℝ
  b : ℝ
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1 / 10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1 + C) ≤ b
  sign : σ = 1 ∨ σ = -1

namespace Strip

def s (q : Strip) : ℝ := Real.exp q.x
def band (q : Strip) : Set ℝ := Set.Ioc q.x (q.x + q.ℓ)
def amp (q : Strip) : ℝ := 8 * q.b * q.m * Real.sqrt q.s
def taxLog (q : Strip) (d : Recipe) : ℝ := Real.log (2 * (d.N : ℝ) / (d.η * q.ℓ))
def tail (q : Strip) : ℝ := ((1 + q.C) ^ 2)⁻¹
def diag (q : Strip) (d : Recipe) : ℝ := q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d
def lin (q : Strip) (d : Recipe) : ℝ := q.ℓ * q.m * q.b * (q.b / (d.N : ℝ) + q.tail + Real.sqrt d.η)
def cost (q : Strip) (d : Recipe) : ℝ := (d.N : ℝ) * q.diag d + q.lin d + d.fee
def δ (q : Strip) (d : Recipe) : ℝ := d.η / (2 * (d.N : ℝ) * (1 + q.C))
def loss (q : Strip) (d : Recipe) : ℝ := q.δ d * (1 + q.C)
def premium (q : Strip) (d : Recipe) : ℝ := q.δ d * (1 + q.C) ^ 2
def blemish (q : Strip) : ℝ := q.ℓ * q.m * q.b * q.tail
def buy (q : Strip) : ℝ := q.m * q.b

end Strip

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

structure Spin {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) where
  base : V.Flag
  run : (HNat → HReal) → V.Flag

structure Play {G : Scale} {κ : HX.Sig G} (d : Recipe) (q : Strip) (ε : HReal)
    (V : SpaceObj G κ) where
  P : V.Flag
  y : Spin V
  x : Spin V
  M : ℕ → V.Aut
  vote : ℕ → V.Flag

def fee {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {V : SpaceObj G κ}
    {V' : HReal → SpaceObj G κ} (a : C.Bundle V V') (ε : HReal) (F : V.Flag) : HReal :=
  hdiv (C.bundleHeight a F).val (G.res ε).val

def cost {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {V : SpaceObj G κ}
    {V' : HReal → SpaceObj G κ} (a : C.Bundle V V') (ε : HReal) (m : ℝ)
    (F U : V.Flag) : HReal :=
  hadd (fee a ε F) (hmul (G.ofReal (m / 2)).val (fun n => ((V.nd F U).val n) ^ 2))

def no {d : Recipe} : d.Reg → ℕ
  | .none => 0
  | .some j => j.val + 1

def budget {d : Recipe} (q : Strip) : d.Reg → ℝ
  | .none => (d.N : ℝ) * (8 * (1 + q.C) * q.δ d)
  | .some _ => 8 * (1 + q.C) * q.δ d

def tempo (d : Recipe) (ε : HReal) : HReal :=
  fun n => ε n / (d.N : ℝ)

def Play.center {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (no r)) p.y.base

def Play.ante {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (no r)) p.x.base

def Play.post {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) : d.Reg → V.Flag
  | .none => if d.rank then V.moveAut (p.M 0) (p.x.run (fun _ => ε)) else p.ante .none
  | .some j => p.ante (.some j)

def Play.goal {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (j : d.RunIdx) : V.Flag :=
  V.moveAut (p.M (no (.some j))) (p.vote (no (.some j)))

def Play.Y {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (u : HReal) : V.Flag :=
  p.y.run (fun _ => hmul (tempo d ε) u)

def Play.X {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (u : HReal) : V.Flag :=
  p.x.run (fun _ => hmul (tempo d ε) u)

def Play.Perform {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    (p : Play d q ε V) (a : C.Bundle V V') (m K : ℝ) : Prop :=
  ∀ F : d.Reg → V.Flag, (∀ r : d.Reg, V.fits (F r) C.RoofH.bound) →
    (∀ r : d.Reg, Much (V.nd (F r) (p.center r)).val (std 1)) →
    ∃ T : d.Reg → V.Flag,
      (∀ r : d.Reg, V.nudged (T r) (F r) (std (budget q r))) ∧
      (∀ j : d.RunIdx, Much (V.nd (T (.some j)) (p.goal j)).val (std 1)) ∧
      Capped (fun n => ∑ r : d.Reg,
        (cost a ε m (T r) (p.post r) n - cost a ε m (F r) (p.ante r) n)) (K * q.loss d)

structure Play.Packs {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (z : G.R) : Prop where
  box : V.box p.P (1 / 2)
  y_zero : p.y.run (fun _ => std 0) = p.y.base
  x_zero : p.x.run (fun _ => std 0) = p.x.base
  y_trace : ∀ u : HReal, Grow u (std 1) → V.ntr (p.y.run (fun _ => u)) = V.ntr p.y.base
  x_trace : ∀ u : HReal, Grow u (std 1) → V.ntr (p.x.run (fun _ => u)) = V.ntr p.x.base
  y_neutral : ∀ u : HReal, Grow u (std 1) → Much (V.npair p.P (p.y.run (fun _ => u))).val (std 1)
  x_neutral : ∀ u : HReal, Grow u (std 1) → Much (V.npair p.P (p.x.run (fun _ => u))).val (std 1)
  z_pos : ∀ n : ℕ, 0 < z.val n

structure Play.Angle {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (K : ℝ) : Prop where
  line : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧ ∀ u v : HReal, Grow u (std 1) → Grow v (std 1) →
    AlmostEq (std 2) (V.nd (p.Y u) (p.Y v)).val
      (hmul (G.ofReal (A * q.δ d)).val (G.res (habs (hsub u v))).val)
  tail : ∀ s c : ℝ, IsSign s → 0 < c →
    Capped (V.ntail (p.Y (std s)) (p.Y (std 0)) (G.ofReal (-(q.δ d * c)))).val
      (q.δ d * (K / (1 + c) ^ 2)) ∧
    Capped (V.ntail (p.Y (std 0)) (p.Y (std s)) (G.ofReal (-(q.δ d * c)))).val
      (q.δ d * (K / (1 + c) ^ 2))
  lipschitz : ∀ u v : HReal, Grow u (std 1) → Grow v (std 1) →
    AlmostLE (std 2) (V.nd (p.X u) (p.X v)).val
      (hmul (G.ofReal (K * q.δ d)).val (G.res (habs (hsub u v))).val)
  switch : ∀ j : ℕ, j < d.N →
    Capped (fun n => ((V.nd (p.Y (std (j : ℝ))) (p.X (std ((j + 1 : ℕ) : ℝ)))).val n) ^ 2 -
      ((V.nd (p.Y (std (j : ℝ))) (p.X (std (j : ℝ)))).val n) ^ 2)
      (K * (q.δ d) ^ 2)

structure Play.Gate {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (j : ℕ) (R : V.Flag) : Prop where
  box : V.box R 4
  nonneg_npair : ∀ n : ℕ, 0 ≤ (V.npair R R).val n
  size_bound : ∀ D : Dir, Capped (V.npair R R).val (8 * (1 + q.C) * q.δ d + 0 * D.b .main)

structure Play.Quota {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    (p : Play d q ε V) (a : C.Bundle V V') (K : ℝ) : Prop where
  gate : ∀ j : ℕ, 0 < j → j ≤ d.N →
    ∃ R : V.Flag, p.Gate j R ∧ Capped (fee (C.bundlePair a) ε (V.prodFlag R R)) (K * q.premium d)
  ramp : ∀ j : ℕ, 0 < j → j ≤ d.N →
    Capped (fee a ε (V.moveAut (p.M j) p.P)) (K * q.premium d)
  jitter : ∀ (j : ℕ) (s : ℝ), j ≤ d.N → IsSign s →
    Capped (fee a ε (V.moveAut (p.M j) p.P)) (K * q.premium d)

def Wide {G : Scale} {κ : HX.Sig G} (V : SpaceObj G κ) : Prop :=
  ∀ n : ℕ, (G.res (hinv G.val)).val n ≤ V.dim.val n

structure Floor {G : Scale} {κ : HX.Sig G} (C : Curve G κ) (V : SpaceObj G κ)
    (ε : HReal) : Prop where
  pos : ∀ n : ℕ, 0 < ε n
  small : Grow ε (std 1)
  inv : G.Mod (hinv ε)
  large : Scale.lt (QS 400000) G
  dim_pos : ∀ n : ℕ, 0 < V.dim.val n
  dim : AlmostLE (G.res C.RoofH.v).val V.dim.val (std 1)
  inv_dim : AlmostLE (G.res C.RoofH.v).val (std 1) V.dim.val

structure Fit {G : Scale} {κ : HX.Sig G} {d : Recipe} {q : Strip} {ε : HReal}
    {V : SpaceObj G κ} (p : Play d q ε V) (z : G.R) (K : ℝ) : Prop where
  small : Grow ε (std 1)
  large : Scale.lt (QS 400000) G
  wide : Wide V
  pack : p.Packs z
  angle : p.Angle K
  one : 1 ≤ K

structure Laws {G : Scale} {κ : HX.Sig G} {C : Curve G κ} {d : Recipe} {q : Strip}
    {ε : HReal} {V : SpaceObj G κ} {V' : HReal → SpaceObj G κ}
    (p : Play d q ε V) (a : C.Bundle V V') (m K : ℝ) (z : G.R) : Prop where
  fit : Fit p z K
  floor : Floor C V ε
  mp : 0 < m
  quota : p.Quota a K

end Conjectures.Bsd.RcBalletMega.Ballet
