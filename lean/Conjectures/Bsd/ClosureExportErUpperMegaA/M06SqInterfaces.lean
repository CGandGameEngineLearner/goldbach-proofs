import Conjectures.Bsd.ClosureExportErUpperMegaA.M03HwWindowPnt
import Conjectures.Bsd.ClosureExportErUpperMegaA.M05SquareAndArchive

/-!
Faithful zero-sugar SQ interfaces: Fixture, Setup, Carrier, Passage,
PassagePlus, Soundness, and Tight.
Adapted from OAI/NumberTheory/RankCircuits/{SQ/{Setup,Passage,Carrier,Tight},WFlags/PassagePlus}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA.SQ

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth Conjectures.Bsd.ErUpperMegaA.Square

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
  len_pos : 0 < len
  body : ∀ s : Slot, HReal → z.curve.Bundle (z.X s) z.Hobj
  globalSec : z.curve.Bundle (z.X B) z.Hobj
  source : ∀ (b : HReal), (z.X B).Sub → (z.Vsec b).Sub
  loss : ∀ (b : HReal), (z.X B).Sub → z.G.R
  debt : (z.X B).Sub → z.G.R
  enter : ∀ (s : Slot), Swatch
  enterY : ∀ (s : Slot), HPrime → (z.X s).Sub
  loose : ∀ (s : Slot), (z.X B).Sub → (z.X s).Sub
  skin : ∀ (s : Slot), z.curve.Bundle (z.X s) z.Hobj
  read : ∀ (s : Slot), (z.X s).Sub → (z.X s).Sub
  scan : ∀ (s : Slot), (z.X B).Sub → (z.X s).Sub
  cost : ∀ (s : Slot), (z.X s).Sub → z.G.R
  energy : ∀ (s : Slot), (z.X s).Flag → z.G.R
  spin : ∀ (s : Slot), HReal → HX.Hom (z.X s) (z.X s)
  command : ∀ (s : Slot), HReal → HX.Hom (z.X s) (z.X s)
  Regular : z.G.R → (z.X B).Sub → Prop
  Clean : z.G.R → (z.X B).Sub → Prop
  Fixed : (z.X B).Sub → Prop
  Paid : ∀ (s : Slot), (z.X s).Sub → Prop
  Depicts : ∀ (s : Slot), (z.X B).Sub → (z.X s).Sub → Prop
  Carrier : Slot → Prop

def Setup.space {z : Station} (k : Setup z) : HX.SpaceObj z.G z.κ := z.X k.B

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
  carrier : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f → k.Carrier s

class Tight : Prop where
  loss_nonneg : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    AlmostLE k.W.v 0 (k.loss b Z).val
  loss_le : ∀ {z : Station} {k : Setup z} {Z : k.space.Sub}, k.Fixed Z →
    ∀ {b : HReal}, 0 ≤ b → b ≤ k.W.v →
    AlmostLE k.W.v (k.loss b Z).val (2 * (k.debt Z).val)
  source_upper : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    ∀ (U : (z.Vsec b).Sub),
    AlmostLE k.W.v (z.curve.bundleD (z.secBundle b) U).val
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val +
        C.val * ((k.loss b Z).val + ((z.Vsec b).subDelta (k.source b Z) U).val))
  source_lower : ∀ {z : Station} {k : Setup z} {C : z.G.R} {Z : k.space.Sub},
    k.Regular C Z → ∀ {b : HReal}, 0 ≤ b → b ≤ 2 * k.W.v →
    AlmostLE k.W.v
      (b * (z.curve.bundleD k.globalSec Z).val / k.len.val - C.val * (k.loss b Z).val)
      (z.curve.bundleD (z.secBundle b) (k.source b Z)).val
  spec_enter : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {p : HPrime}, z.Has p →
    z.curve.bundleSpec (z.secBundle k.W.v) (k.enter s) p (k.source k.W.v (z.X k.B).subTop) 0
  loose : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    k.Depicts s Z (k.loose s Z)
  loose_rebate : ∀ {z : Station} (k : Setup z) {s : Slot}, s.Good k.f →
    ∀ {C : z.G.R} {Z : k.space.Sub}, k.Clean C Z →
    AlmostLE k.f.v
      (-(z.curve.bundleD (k.body s 0) (k.loose s Z)).val +
        (z.curve.bundleRefund (z.secBundle k.W.v) (k.enter s) z.q
          (k.source k.W.v Z) (z.Vsec k.W.v).subBot).val)
      ((C.val + s.nu) * ((k.debt Z).val + s.mu) + C.val * (k.debt Z).val)

end Conjectures.Bsd.ErUpperMegaA.SQ
