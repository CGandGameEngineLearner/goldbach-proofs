import Conjectures.ArxivProblems.HoweRigidTwo.JointBudget

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section JointTest. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.BoxDyadic RigidTwo.NumberBase RigidTwo.NumberFloor RigidTwo.NumberScalars RigidTwo.NumberOuter

namespace RigidTwo.JointTest

open RigidTwo.JointBase RigidTwo.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open RigidTwo.JointData RigidTwo.JointTail RigidTwo.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open RigidTwo.CutoffMenu

set_option maxHeartbeats 850000 in
theorem test {J : ℕ} (a : Menu J) (i : Fin J)
    (ht : threshold o M ≤ a.n i) (h : Entry o m (a.n i) (a.E i))
    (hv : 4*4410000 ≤ v o m) (hroom : JointBudget.Room o m (a.n i)) :
    Nonempty (CleanPackage.Test x a (cutoff o) (W s m) (v o m) (amb o) i) := by
  let l := JointPlan.make o u (a.n i)
  obtain ⟨C,hC⟩ := JointControl.control o u
  obtain ⟨hc,hl⟩ := JointQuota.costs o u h ht hv C hC
  obtain ⟨hb⟩ := LineCover.cover (JointBand.fit o u) C hC l rfl rfl
  obtain ⟨hm⟩ := JointCheck.build o u h l rfl (by rw [u.shape.top]; rfl)
    (by rw [u.shape.top]; rfl) rfl rfl
  obtain ⟨h1,h2,h3,h4,h5⟩ := JointControl.window o u
  exact ⟨⟨2^(64*rho o m),l,JointPlan.atIndex o u a i h,C,hb,hm,
    CleanNeeds.limit a (cutoff o) i,le_rfl,hc,win o m,
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h.hp,
    u.shape.top.symm.le,h1,h2,h3,h4,h5,hl,JointBudget.large o u.smalls.hm,
    JointBudget.energy o u h, JointBudget.fits o u hv hroom hc⟩⟩

end RigidTwo.JointTest
end

/- Upstream section JointClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.BoxDyadic RigidTwo.NumberBase RigidTwo.NumberFloor RigidTwo.NumberScalars RigidTwo.NumberOuter

namespace RigidTwo.JointClosure

open RigidTwo.JointBase RigidTwo.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
open RigidTwo.JointData RigidTwo.JointItem

include o in
set_option maxHeartbeats 850000 in
theorem compatible : NumberTests.Compatible s d r := by
  refine ⟨cutoff o,?_,?_⟩
  · unfold cutoff
    linarith only [Nat.mul_pos o.hC o.hc]
  intro R M _ _
  refine ⟨F o,threshold o M,(positive o).2.1,?_⟩
  intro J a h
  refine ⟨amb o,?_⟩
  filter_upwards [JointData.eventual o R M,entries o a,eventually_ge_atTop (4*4410000),
      JointBudget.eventual o a] with m hu he hm hroom
  obtain ⟨_,_,hw,hv,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  refine ⟨v o m,freq o m,k o m/50,2^Pbit o m,hw.trans hv,?_⟩
  exact fun x hx i => JointTest.test o (hu x hx) a i (h i) (he i) (hm.trans (hw.trans hv)) (hroom i)

set_option maxHeartbeats 850000 in
theorem budget : NumberTests.Budget :=
  JointBase.enough fun _ _ _ a => compatible a

end RigidTwo.JointClosure
end

/- Upstream section MassClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MassData RigidTwo.MassTarget

namespace RigidTwo.MassClosure

set_option maxHeartbeats 850000 in
def Supply := ∀ᶠ s : ℕ in atTop, ∃ r p : ℕ, MassFee.Choice (K s) r p ∧
  ∃ᶠ m : ℕ in atTop, Correlation s r p m

set_option maxHeartbeats 850000 in
theorem prime_mass (h : Supply) : BoxClosure.PrimeMass := by
  refine ⟨1/368640,by norm_num,?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with s hh hs
  obtain ⟨r,p,c,hf⟩ := hh
  exact reduction hs c hf

end RigidTwo.MassClosure
end

/- Upstream section SlotClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MassBox RigidTwo.MassRough RigidTwo.MassData RigidTwo.MassClass RigidTwo.SlotPrice RigidTwo.SlotSum

namespace RigidTwo.SlotClosure

open RigidTwo.SlotTail RigidTwo.MassRamp
set_option maxHeartbeats 850000 in
def TerminalBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m

set_option maxHeartbeats 850000 in
def ExchangeBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop, Exchange s r p n e m

set_option maxHeartbeats 850000 in
theorem supply (ht : TerminalBound) (hx : ExchangeBound) : MassClosure.Supply := by
  filter_upwards [ht,hx,eventually_ge_atTop 100] with s h1 h2 hs
  have hh : 0 < s := by omega
  obtain ⟨r,p,c⟩ := MassFee.choose (K := K s) (by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) hh) hh)
  obtain ⟨n,e,hn,he⟩ := h1 r p c
  refine ⟨r,p,c,?_⟩
  apply ((h2 r p c n e hn).and_eventually (he.and (SlotTail.eventual hs c hn e))).mono
  exact fun _ h => h.2.2 h.2.1 h.1

end RigidTwo.SlotClosure
end

/- Upstream section TerminalClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SlotRows RigidTwo.SlotIndex RigidTwo.TerminalMean RigidTwo.TerminalClip

namespace RigidTwo.TerminalClosure

set_option maxHeartbeats 850000 in
theorem terminal : SlotClosure.TerminalBound := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  exact fun _ _ c => TerminalEstimate.terminal hs c

end RigidTwo.TerminalClosure
end

/- Upstream section FreezeClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SlotRows RigidTwo.SlotIndex RigidTwo.TerminalMean RigidTwo.TerminalClip

namespace RigidTwo.FreezeClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.FreezeExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop,
      FreezeExchange.compare s p (denom s r p) n e m ≤ center s m / 128

set_option maxHeartbeats 850000 in
theorem exchange (h : Bound) : SlotClosure.ExchangeBound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (FreezeExchange.eventual hs p e hr
    (hr.trans_le hn))).mono
  intro m hh
  unfold SlotTail.Exchange
  linarith only [hh.1,(abs_le.mp hh.2).2]

end RigidTwo.FreezeClosure
end

/- Upstream section MarginClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SlotRows RigidTwo.SlotIndex RigidTwo.TerminalMean RigidTwo.TerminalClip

namespace RigidTwo.MarginClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.MarginExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      kept s p (denom s r p) n e d m ≤ 3 * center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : FreezeClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨d,h1,h2⟩ := ((h' r p c n e hn).and_eventually
    (MarginExchange.eventual hs p n e hr)).exists
  apply (h1.and_eventually h2).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

end RigidTwo.MarginClosure
end

/- Upstream section StairClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SlotRows RigidTwo.SlotIndex RigidTwo.TerminalMean RigidTwo.TerminalClip

namespace RigidTwo.StairClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.StairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      value s p (denom s r p) n e d m ≤ center s m / 256

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarginClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  apply (hd.1.and_eventually (StairExchange.eventual hs hd.2 p n e hr)).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

end RigidTwo.StairClosure
end

/- Upstream section MarkClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt RigidTwo.ShortCount

namespace RigidTwo.MarkClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.MarkExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P, Eligible s m J ε I P ∧
        value s p (denom s r p) n e d m I P ≤ center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : StairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ⟩ := hd.1
  obtain ⟨ε,he,hu⟩ := MarkExchange.eventual hs hd.2 p n e hr J
  apply ((hJ ε he).and_eventually hu).mono
  intro m hh
  obtain ⟨I,P,hI,hv⟩ := hh.1
  linarith only [hv,(abs_le.mp (hh.2 I P hI)).2]

end RigidTwo.MarkClosure
end

/- Upstream section TagClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.TagExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Square s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarkClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hf⟩ := hd.1
  exact TagExchange.reduce hs hd.2 hJ hf

end RigidTwo.TagClosure
end

/- Upstream section PairClosure. -/
section
open scoped BigOperators Classical
open Filter

namespace RigidTwo.PairClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.PairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Target s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : TagClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,?_⟩
  apply (hf.and_eventually (PairExchange.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end RigidTwo.PairClosure
end

/- Upstream section ArcClosure. -/
section
open scoped BigOperators Classical
open Filter

namespace RigidTwo.ArcClosure

open RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.ArcExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : PairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcExchange.eventual hs hd.2 J hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end RigidTwo.ArcClosure
end

/- Upstream section ArcConclusion. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcConclusion

open Filter RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.ArcTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcTransfer.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end RigidTwo.ArcConclusion
end

/- Upstream section SignalClosure. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SignalClosure

open Filter RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.SignalTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcConclusion.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (SignalTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end RigidTwo.SignalClosure
end

/- Upstream section GramClosure. -/
section
open scoped BigOperators Classical

namespace RigidTwo.GramClosure

open Filter RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.GramTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : SignalClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (GramTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

end RigidTwo.GramClosure
end

/- Upstream section SignedGoal. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SignedGoal

open Filter RigidTwo.BandFamily RigidTwo.BoxDyadic RigidTwo.ArcTask RigidTwo.SlotCut
open RigidTwo.StairGrid RigidTwo.MassBox RigidTwo.MassData RigidTwo.MassRamp RigidTwo.TagChoice

set_option maxHeartbeats 850000 in
def Slot : Prop := ∀ (s d : ℕ), 100 ≤ s → 8 ≤ d → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m →
  let b := bits s m
  let w := W s m
  ∀ H A C : ℕ, 2^(b/d) ≤ H → H ≤ A → A < C → C ≤ 2*H → 2*H ≤ 2^b →
    SignedSlot.estimate b w H (Finset.Ioc A C) (ShiftTriangle.delta w (SlotPrice.C w))

set_option maxHeartbeats 850000 in
def Minor : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∀ᶠ m : ℕ in atTop, PageRoot.Good s m →
        ∀ I P, Family J (bits s m) I P →
          SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y)
            s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (hsig : Slot) (hmin : Minor) : GramClosure.Bound := by
  filter_upwards [hmin,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  refine ⟨J,hJ,hpos,?_⟩
  have he := (hsig s d hs hd.2).and (hf.and ((PageWidth.eventual hs).and
    ((MarginScales.eventual hs hd.2).and
      ((StairExchange.grows hs).eventually (StairScale.eventual hd.2)))))
  apply ((PageRoot.frequent hs).and_eventually he).mono
  intro m hm I P hI i hi j hj y hy ha
  obtain ⟨hg,hs',hf',hw,hsc,ht⟩ := hm
  refine ⟨?_,hf' hg I P hI i hi j hj y hy ha⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hsc
  obtain ⟨hq,_,_,_⟩ := ht h1 h2
  obtain ⟨hl,hac,hr,_,_,_,hx,hH,hV,_⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have hv := (by positivity : 0 < (2:ℕ)^(b/d)).trans_le hV
  have hi' : 2^i ≤ 2^(b-1) := (Nat.le_mul_of_pos_right _ hv).trans hx
  have hb : 1 ≤ b := by omega
  have hh : 2*2^i ≤ (2:ℕ)^b := by
    refine (Nat.mul_le_mul_left 2 hi').trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hb]
  refine SignedSlot.reduce (by positivity) ?_ hw (hs' hg _ _ _ hH hl hac hr hh)
  intro u hu
  exact ((by positivity : (0:ℕ) < 2^i).trans_le hl).trans (Finset.mem_Ioc.mp hu).1

end RigidTwo.SignedGoal
end

/- Upstream section BalanceSlot. -/
section
open scoped BigOperators Classical

namespace RigidTwo.BalanceSlot

open Filter DirichletCharacter RigidTwo.SlotCut RigidTwo.BoxDyadic RigidTwo.BalancePack RigidTwo.BalancePoly
open RigidTwo.TwistTarget RigidTwo.PerronTime

set_option maxHeartbeats 850000 in
theorem slot (hband : Band) : SignedGoal.Slot := by
  intro s d hs hd
  let D := 10000*d
  have hD : 1 ≤ D := by unfold D; omega
  have ht := StairExchange.grows hs
  filter_upwards [hband s D hs hD,ht.eventually (PerronScale.eventual hd),
    ht.eventually PerronTime.eventual,ht.eventually BalanceMass.eventual,
    BalanceScale.eventual hs hd] with m hc hscale htime hrad hsize
  intro hgood
  let b := bits s m
  let w := W s m
  let v := index s m
  obtain ⟨hb,hδ,hδ',hH⟩ := hscale
  have hd₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hδ
  obtain ⟨r,hr,hw,hv,hfee,hlog,hlevel⟩ := hsize
  have hb₀ : v^4 ≤ b := (SlotCut.root s m _).mp le_rfl
  obtain ⟨a,ha,he⟩ := ShortSieve.uniform w (by omega) (PrimeMask.mask 1 w)
    (PrimeMask.prime 1 w) (fun _ hi => (PrimeMask.mem.mp hi).2.1) r hr
    PrimeModel.inv (fun _ hi => PrimeMask.limits hi)
  have h₁ : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    eq_one_iff_conductor_eq_one.mp rfl
  have hp := BalancePoly.poly a h₁ ha hw hv hb₀ rfl hd₀ hlog
  have hvb := (BalanceMoments.bounds a hv hb₀ rfl).1
  intro _ _ H A C hlow hha hac hch htop q hq hqb _ χ hχ k hk
  obtain ⟨hl,hh⟩ := hH H hlow
  obtain ⟨hwH,hm⟩ := hlevel H hlow
  have hA := BalancePoly.poly a hχ ha hw hv hb₀ rfl hd₀ hlog
  obtain ⟨hi,hsum⟩ := BalanceInput.input hb hδ hrad (nonneg a ha)
    hp (expands a _) hχ hA (expands a χ) (time b k)
  have he₀ : 0 ≤ ShortTail.fee r := by unfold ShortTail.fee; positivity
  have hdata := BalanceLocal.data a hb hw ha he he₀ hfee htop hvb hm hi hsum
  have hbox := BalanceStrip.box hb (hc hgood) hqb hχ hA hδ (htime k hk)
  exact PerronReplace.bound (g:=smooth a) (δ:=TwistPrice.width D b)
    (B:=fun z => BalanceStrip.series χ (BalancePoly.A a χ) (z-time b k*Complex.I))
    ⟨hdata,hbox,hb,Nat.zero_lt_of_lt hwH,htop,hδ,hδ',hl⟩ hh hwH hha hac hch

end RigidTwo.BalanceSlot
end

/- Upstream section WideGoal. -/
section
open scoped BigOperators Classical

namespace RigidTwo.WideGoal

open Filter RigidTwo.WideLate RigidTwo.TwistPrice RigidTwo.TwistTarget
open RigidTwo.WideBlocks RigidTwo.WideDiff

set_option maxHeartbeats 850000 in
def Dyadic : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ z : ℂ, |z.re-1| ≤ 4*radius D b → |z.im|+3 ≤ (2:ℝ)^(2*b+3) →
    ∀ j : ℕ, start D b ≤ j → j ≤ 5*b → (2:ℝ)^j ≤ |z.im|^3 →
      ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^(u D b)

set_option maxHeartbeats 850000 in
private theorem final_price {b : ℕ} (hb : 64 ≤ b) :
    2*(b:ℝ)*Real.sqrt b + 1 + (b:ℝ)*Real.sqrt b + 16 ≤ (b:ℝ)^2 := by
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  have hs : Real.sqrt b ≤ (b:ℝ)/8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

set_option maxHeartbeats 850000 in
theorem wide (h : Dyadic) : Wide := by
  intro D hD
  filter_upwards [h D hD,WideLate.eventual hD] with b hdy ht
  obtain ⟨hb,hl,he,h5,hN,_,_,_,hr⟩ := ht
  obtain ⟨ha,hinit,hprice⟩ := WideFee.price hD hb hl he
  obtain ⟨h₁,h₂,hi,_,_⟩ := TwistPrice.size hD (by omega : 2 ≤ b) hl
  have hpos : 0 < radius D b := by unfold TwistPrice.scale at h₂; linarith
  intro q hq hq' χ hχ z hz hT hn
  have ht' : |z.im|+3 ≤ (2:ℝ)^(2*b+3) := by
    unfold height at hT
    rw [pow_add,pow_mul',show (2:ℝ)^3 = 8 by norm_num]
    have hu : 1 ≤ ((2:ℝ)^b)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨m,hm,hm',hcut,hbig⟩ :=
    WideCutoff.exists_index hb h5 (NeZero.pos q) hq' hN (abs_nonneg _) ht'
  have hu := WideBlocks.bound (χ:=χ) hb hm hm' hz hprice (fun j hj hj' =>
    hdy q hq' χ hχ z hz ht' j hj (by omega) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      hj'.le).trans (hbig (hj.trans_lt hj'))))
  have hone : χ ≠ 1 ∨ z ≠ 1 := hn.imp_right fun h' h'' => by
    rw [h'',sub_self,norm_zero] at h'
    exact hpos.not_ge h'
  have hP (h' : χ = 1) := WideShort.pole hb hm hz hpos hr hi
    (hn.resolve_left (not_not.mpr h')) hinit hbig
  refine (WideTail.bound hχ (hz.trans hr) hone hcut (by positivity) hP).trans ?_
  have hi' := WideShort.initial χ hb ha hz hinit
  linarith only [hu,hi',final_price hb]

end RigidTwo.WideGoal
end
