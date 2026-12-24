import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M05HxSquarePas

/-!
Faithful zero-sugar SQ core interfaces: Fixture, Setup, Depicts, Carrier,
Passage, PassagePlus, Soundness, Tight, Sail, Bank, Sweep, Meter, and
internal Transfer/Book/Sweep API classes.
Adapted from OAI/NumberTheory/RankCircuits/SQ/{Setup,Passage,Carrier,Tight,Transfer,Book,Sweep,Meter}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.SQ

open NSA Growth Square

structure Fixture (z : Station) where
  p₀ : HPrime
  p₁ : HPrime
  p₂ : HPrime
  has₀ : z.Has p₀
  has₁ : z.Has p₁
  has₂ : z.Has p₂
  ne₀ : p₀ ≠ z.q
  ne₁ : p₁ ≠ z.q
  ne₂ : p₂ ≠ z.q
  ne₀₁ : p₀ ≠ p₁
  ne₀₂ : p₀ ≠ p₂
  ne₁₂ : p₁ ≠ p₂
  num₀ : Grow 2 p₀.num 1
  num₁ : Grow 2 p₁.num 1
  num₂ : Grow 2 p₂.num 1
  small : Grow 2 z.q.num 1
  ram : ∀ p : HPrime, z.Ram p → Grow 2 p.num 1
  diff : ∀ p : HPrime, p ≠ z.q → Grow 2 (z.diff p) 1
  effective : PNT.Effective

structure Setup (z : Station) extends Fixture z where
  g : Scale
  f : Scale
  W : Scale
  T : Scale
  J : Scale
  R : Scale
  Ω : Scale
  gaps : Scale.lt g f ∧ Scale.lt f W ∧ Scale.lt W T ∧ Scale.lt T J ∧
    Scale.lt J R ∧ Scale.lt R Ω ∧ Scale.lt Ω z.u
  logR : g.Mod (hlog R.v)
  logn : g.Mod (hlog z.n)
  logdg : g.Mod (hlog z.dg)
  cover : ∀ p : HPrime, R.v ≤ p.num ^ 2 → p.num ≤ R.v ^ 2 → z.Has p
  B : Slot
  base : Swatch
  coat : Swatch
  corrC : z.G.R
  len : z.G.R
  len_pos : 0 < len.val
  body : ∀ s : Slot, HReal → z.curve.Bundle (z.X s) z.Hobj
  globalSec : z.curve.Bundle (z.X B) z.Hobj
  source : ∀ (_b : HReal), (z.X B).Sub → (z.X hiSlot).Sub
  loss : ∀ (_b : HReal), (z.X B).Sub → z.G.R
  debt : (z.X B).Sub → z.G.R
  enter : ∀ (_s : Slot), Swatch
  enterY : ∀ (_s : Slot), HPrime → (z.X hiSlot).Sub
  loose : ∀ (s : Slot), (z.X B).Sub → (z.X s).Sub
  skin : ∀ (s : Slot), z.curve.Bundle (z.X s) z.Hobj
  read : ∀ (s : Slot), (z.X s).Sub → (z.X s).Sub
  scan : ∀ (s : Slot), (z.X B).Sub → (z.X s).Sub
  cost : ∀ (s : Slot), (z.X s).Sub → z.G.R
  energy : ∀ (s : Slot), (z.X s).Flag → z.G.R
  spin : ∀ (s : Slot), HReal → HX.SpaceHom (z.X s) (z.X s)
  command : ∀ (s : Slot), HReal → HX.SpaceHom (z.X s) (z.X s)
  Regular : z.G.R → (z.X B).Sub → Prop
  Clean : z.G.R → (z.X B).Sub → Prop
  Fixed : (z.X B).Sub → Prop
  Paid : ∀ (s : Slot), (z.X s).Sub → Prop
  PaidFlag : ∀ (s : Slot), (z.X s).Flag → Prop
  Sail : Slot → Prop
  Carrier : Slot → Prop

def Setup.space {z : Station} (k : Setup z) : HX.SpaceObj z.G z.κ := z.X k.B

structure Setup.Depicts {z : Station} (k : Setup z) (s : Slot)
    (Z : k.space.Sub) (U : (z.X s).Sub) : Prop where
  fixed : k.Fixed Z
  paid : k.Paid s U
  gap : k.f.Tiny (((z.X s).subDelta (k.scan s Z) (k.read s U)).val / k.B.mu)

structure Setup.CarrierData {z : Station} (k : Setup z) (s : Slot) : Prop where
  read_top : k.read s (z.X s).subTop = (z.X s).subTop
  read_dim : ∀ {U : (z.X s).Sub}, k.Paid s U →
    AlmostEq k.f.v (((z.X s).subDim (k.read s U)).val / k.B.mu) ((z.rad s).hl s U).val
  cost_gap : ∀ {U : (z.X s).Sub}, k.Paid s U →
    k.f.Mod ((k.cost s U).val - k.corrC.val * ((z.X s).subDim (k.read s U)).val)
  scan_top : k.scan s k.space.subTop = (z.X s).subTop
  scan_dim : ∀ {Z : k.space.Sub}, k.Fixed Z →
    AlmostEq k.T.v (((z.X s).subDim (k.scan s Z)).val) (((z.X k.B).subDim Z).val * s.nu)
  density : ∀ {Z : k.space.Sub} {U : (z.X s).Sub}, k.Depicts s Z U →
    ∀ {a b : HReal}, Station.Cell s a b →
      AlmostEq k.f.v (((z.rad s).dimMass U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.muOn s a b) ∧
      AlmostEq k.f.v (((z.rad s).hlMass s U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.nuOn s a b)

class Passage : Prop where
  forward : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {x : HReal}, k.f.Mod x → ∀ {U : (z.X s).Sub},
      k.f.Mod (min (z.curve.bundleD (k.body s x) U).val 0) →
      AlmostLE k.f.v (z.curve.bundleD (k.body s x) U).val
        (z.curve.bundleD (z.slotBundle s x k.base) U).val ∧
      z.Stable s k.f U
  strong : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {x : HReal}, k.f.Mod x → ∀ {U : (z.X s).Sub},
      z.Stable s k.Ω U → k.f.Mod (z.curve.bundleD (z.slotBundle s x k.base) U).val →
      AlmostEq k.f.v (z.curve.bundleD (k.body s x) U).val
        (z.curve.bundleD (z.slotBundle s x k.base) U).val

class PassagePlus : Prop where
  le : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {x : HReal}, k.f.Mod x → ∀ {U : (z.X s).Sub},
      k.W.Mod (z.curve.bundleD (z.slotBundle s x k.base) U).val →
      AlmostLE k.f.v (z.curve.bundleD (k.body s x) U).val
        (z.curve.bundleD (z.slotBundle s x k.base) U).val
  ge : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {x : HReal}, k.f.Mod x → ∀ {U : (z.X s).Sub},
      z.Stable s k.Ω U → k.W.Mod (z.curve.bundleD (z.slotBundle s x k.base) U).val →
      AlmostLE k.f.v (z.curve.bundleD (z.slotBundle s x k.base) U).val
        (z.curve.bundleD (k.body s x) U).val

class Soundness : Prop extends Passage where
  carrier : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f → k.CarrierData s

class Tight : Prop where
  loss_nonneg : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    AlmostLE k.W.v 0 (k.loss b Z).val
  loss_le : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ k.W.v →
    AlmostLE k.W.v (k.loss b Z).val (2 * (k.debt Z).val)
  source_upper : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    ∀ (U : (z.X hiSlot).Sub),
    AlmostLE k.W.v (z.curve.bundleD (z.secBundle b) U).val
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val +
        C.val * ((k.loss b Z).val + ((z.X hiSlot).subDelta (k.source b Z) U).val))
  source_lower : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    AlmostLE k.W.v
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val - C.val * (k.loss b Z).val)
      (z.curve.bundleD (z.secBundle b) (k.source b Z)).val
  spec_enter : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {p : HPrime}, z.Has p →
    z.curve.bundleSpec (z.secBundle k.W.v) (k.enter s) p (k.enterY s p) NSA.Scale.R.zero
  loose : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    k.Depicts s Z (k.loose s Z)
  loose_rebate : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    AlmostLE k.f.v
      (-(z.curve.bundleD (k.body s 0) (k.loose s Z)).val +
        (z.curve.bundleRefund (z.secBundle k.W.v) (k.enter s) z.q
          (k.source k.W.v Z) (z.X hiSlot).subBot).val)
      ((C.val + s.nu) * ((k.debt Z).val + s.mu) + C.val * (k.debt Z).val)

class TransferKettleAPI : Prop where
  kettle_density : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {Z : k.space.Sub} {U : (z.X s).Sub}, k.Depicts s Z U →
    ∀ {a b : HReal}, Station.Cell s a b →
      AlmostEq k.f.v (((z.rad s).hlMass s U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.nuOn s a b)
  dim_of_hl : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {Z : k.space.Sub} {U : (z.X s).Sub}, k.Depicts s Z U →
    (∀ {a b : HReal}, Station.Cell s a b →
      AlmostEq k.f.v (((z.rad s).hlMass s U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.nuOn s a b)) →
    ∀ {a b : HReal}, Station.Cell s a b →
      AlmostEq k.f.v (((z.rad s).dimMass U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.muOn s a b)
  read_top : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    k.read s (z.X s).subTop = (z.X s).subTop
  read_dim : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {U : (z.X s).Sub}, k.Paid s U →
    AlmostEq k.f.v (((z.X s).subDim (k.read s U)).val / k.B.mu) ((z.rad s).hl s U).val
  cost_gap : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {U : (z.X s).Sub}, k.Paid s U →
    k.f.Mod ((k.cost s U).val - k.corrC.val * ((z.X s).subDim (k.read s U)).val)
  scan_top : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    k.scan s k.space.subTop = (z.X s).subTop
  scan_dim : ∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {Z : k.space.Sub}, k.Fixed Z →
    AlmostEq k.T.v (((z.X s).subDim (k.scan s Z)).val) (((z.X k.B).subDim Z).val * s.nu)
  sail_of_good : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f → k.Sail s

def TransferDensityAndCarrier : Prop :=
  (∀ {z : Station} (k : Setup z) {s : Slot}, k.Sail s →
    ∀ {Z : k.space.Sub} {U : (z.X s).Sub}, k.Depicts s Z U →
    ∀ {a b : HReal}, Station.Cell s a b →
      AlmostEq k.f.v (((z.rad s).dimMass U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.muOn s a b) ∧
      AlmostEq k.f.v (((z.rad s).hlMass s U a b).val)
        ((((z.X k.B).subDim Z).val / k.len.val) * Station.nuOn s a b)) ∧
  Soundness

structure Bank {z : Station} (k : Setup z) (I : Type) where
  s : I → Slot
  good : ∀ i : I, (s i).Good k.f
  pot : z.G.R
  slope : I → z.G.R
  total : z.G.R

class BookBankAPI : Prop where
  short_loss_nonneg : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v → AlmostLE k.W.v 0 (k.loss b Z).val
  short_loss_debt : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ k.W.v → AlmostLE k.W.v (k.loss b Z).val (2 * (k.debt Z).val)
  source_ceiling : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    ∀ (U : (z.X hiSlot).Sub),
    AlmostLE k.W.v (z.curve.bundleD (z.secBundle b) U).val
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val +
        C.val * ((k.loss b Z).val + ((z.X hiSlot).subDelta (k.source b Z) U).val))
  regular_below : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    AlmostLE k.W.v
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val - C.val * (k.loss b Z).val)
      (z.curve.bundleD (z.secBundle b) (k.source b Z)).val
  enter_spec : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {p : HPrime}, z.Has p →
    z.curve.bundleSpec (z.secBundle k.W.v) (k.enter s) p (k.enterY s p) NSA.Scale.R.zero
  singleton_depicts : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    k.Depicts s Z (k.loose s Z)
  singleton_rebate : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    AlmostLE k.f.v
      (-(z.curve.bundleD (k.body s 0) (k.loose s Z)).val +
        (z.curve.bundleRefund (z.secBundle k.W.v) (k.enter s) z.q
          (k.source k.W.v Z) (z.X hiSlot).subBot).val)
      ((C.val + s.nu) * ((k.debt Z).val + s.mu) + C.val * (k.debt Z).val)

def BookSingletonAndTight : Prop :=
  (∀ {z : Station} (k : Setup z) {I : Type} (b : Bank k I) (i : I),
    (∀ j : I, j = i) → ∀ {Z : k.space.Sub} {C : z.G.R}, k.Clean C Z →
      k.Depicts (b.s i) Z (k.loose (b.s i) Z) ∧
      AlmostLE k.f.v
        (-(z.curve.bundleD (k.body (b.s i) 0) (k.loose (b.s i) Z)).val +
          (z.curve.bundleRefund (z.secBundle k.W.v) (k.enter (b.s i)) z.q
            (k.source k.W.v Z) (z.X hiSlot).subBot).val)
        ((C.val + (b.s i).nu) * ((k.debt Z).val + (b.s i).mu) + C.val * (k.debt Z).val)) ∧
  Tight

structure Sweep {z : Station} (k : Setup z) (I : Type) [Fintype I] where
  s : I → Slot
  good_f : ∀ i : I, (s i).Good k.f
  α : I → z.G.R
  r : I → z.G.R
  μ : I → z.G.R
  ν : I → z.G.R
  j : I → z.G.R
  p : I → z.G.R
  κ : z.G.R
  A : HReal
  A₀ : z.G.R
  slack : z.G.R
  H : z.G.R
  p_eq : ∀ i : I, p i = NSA.Scale.R.mul (NSA.Scale.R.mul (z.G.res 2) (α i)) (r i)
  α_nn : ∀ i : I, 0 ≤ (α i).val
  r_nn : ∀ i : I, 0 ≤ (r i).val
  j_nn : ∀ i : I, 0 ≤ (j i).val
  κ_nn : 0 ≤ κ.val
  μ_nn : ∀ i : I, 0 ≤ (μ i).val
  ν_nn : ∀ i : I, 0 ≤ (ν i).val
  A_nn : 0 ≤ (z.G.res A).val
  α_mod : ∀ i : I, k.g.Mod (α i).val
  r_mod : ∀ i : I, k.g.Mod (r i).val
  j_mod : ∀ i : I, k.g.Mod (j i).val
  κ_mod : k.g.Mod κ.val
  μ_mod : ∀ i : I, k.g.Mod (μ i).val
  A_mod : k.g.Mod (z.G.res A).val
  slack_ge : ∑ i : I, (p i).val * (2 * (j i).val + 3 * κ.val * (z.G.res A).val * (μ i).val) ≤ slack.val
  self_le : ∀ i : I, (μ i).val * (ν i).val ≤ (j i).val
  body_vol_upper : ∀ i : I,
    AlmostLE k.g.v (z.curve.bundleVol (k.body (s i) 0)).val (j i).val

structure Sweep.Run {z : Station} {k : Setup z} {I : Type} [Fintype I] (q : Sweep k I) where
  D : Type
  Z : k.space.Sub
  Paid : Prop
  debit : I → D → z.G.R
  credit : I → z.G.R
  burden : I → z.G.R
  expense : I → D → z.G.R
  tip : I → D → z.G.R
  statement : I → D → z.G.R
  traceAt : (I → D) → I → z.G.R
  trace : (I → D) → z.G.R
  trace_eq : ∀ d : I → D, (trace d).val = ∑ i : I, (traceAt d i).val
  allowance : Paid →
    AlmostLE k.g.v (q.κ.val * (k.debt Z).val + ∑ i : I, (q.α i).val * (burden i).val)
      (∑ i : I, (q.p i).val * (q.ν i).val * (q.μ i).val)
  collect_stmt : ∀ (i : I) (e : D),
    (debit i e).val + (tip i e).val ≤
      (statement i e).val + (q.r i).val * (z.curve.bundleVol (k.body (q.s i) 0)).val +
        4 * q.κ.val * (z.G.res q.A).val * (q.μ i).val * (q.r i).val
  restore : ∀ (d : I → D), Paid → ∀ i : I,
    AlmostLE k.g.v ((q.α i).val * ((expense i (d i)).val - (debit i (d i)).val))
      ((traceAt d i).val + (q.α i).val * (q.μ i).val * (q.r i).val * (q.κ.val * (z.G.res q.A).val))

def Sweep.Run.Select {z : Station} {k : Setup z} {I : Type} [Fintype I]
    {q : Sweep k I} (u : q.Run) (d : I → u.D) : Prop :=
  ∀ (i : I) (e : u.D), (u.debit i (d i)).val ≤ (u.debit i e).val

def SweepStatementAndEuler : Prop :=
  ∀ {z : Station} {k : Setup z} {I : Type} [Fintype I] {q : Sweep k I}
    (u : q.Run) (d : I → u.D),
    u.Paid → u.Select d →
    (∀ i : I,
      (u.debit i (d i)).val + (u.credit i).val ≤
        (u.burden i).val + (q.r i).val * (z.curve.bundleVol (k.body (q.s i) 0)).val +
          4 * q.κ.val * (z.G.res q.A).val * (q.μ i).val * (q.r i).val) →
    (∀ i : I, (q.p i).val = 2 * (q.α i).val * (q.r i).val) →
    AlmostLE k.g.v
      (q.κ.val * (k.debt u.Z).val + ∑ i : I, (q.α i).val * ((u.expense i (d i)).val + (u.credit i).val))
      (q.slack.val + (u.trace d).val)

end Conjectures.Bsd.RcSqVfMega.SQ
