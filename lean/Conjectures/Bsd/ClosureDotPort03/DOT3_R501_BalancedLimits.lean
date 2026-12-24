import Conjectures.Bsd.ClosureP15RKernelBalanced
import Conjectures.Bsd.ClosureP02DomChargeSpec

/-! Private actual saturated limit balance receiver. Original Pack 5416238561110a63c1628cfcdbb28a846c50250e,
accepted RKernelBalanced b7d6dbba4420f93ee0ed72a1287baed255c31a54 and P02DomChargeSpec 9cf10e5e4bc74872bf1ccf8aa5b58f05ea5183a9.
No assumed Balanced, RPack or RRegular; genuine limit hcut/degree/length still explicit. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open ClosureP15RKernelBalancedAux ClosureP02DomChargeSpecAux

theorem neutralSaturatedSubR501 {W : Coh} [W.Here]
    {A : W.C.Ob} {X : W.G.Cut} (ha : W.Neutral A)
    (hx : W.Reg A X) (hd : 0 ≤ W.deg A X) :
    W.Neutral (A.sub (W.sat A X)) := by
  let S := W.sat A X
  have hs : W.Saturated A S := (sat_spec hx).1
  change 0 ≤ W.charge.eval S at hd
  have hzero : W.charge.eval S = 0 :=
    le_antisymm (chargeNonpos W ha hs.le) hd
  have hjm : (A.incl S).Mono := inclMono A S
  have hAj : W.Neutral (A.incl S).tgt := by
    rw [inclTgt]
    exact ha
  refine Coh.neutral_iff.mpr ⟨?_, (W.charge.obj_sub A S hs.le).trans hzero, ?_⟩
  · refine (W.bundle_iff _).mpr ?_
    intro U hU hc
    have h1 := leKerOfCut W (A.incl S) hAj.bundle hU (by rw [hc]; exact bot_le)
    have hk : (A.incl S).ker = ⊥ := hjm
    rw [hk] at h1
    exact le_bot_iff.mp h1
  · intro Y hy
    have hle : W.sat (A.sub S) Y ≤ (A.incl S).src.full := (sat_spec hy).1.le
    have e := chargeMapMono W.charge hjm hle
    have q := chargeNonpos W hAj (mapLeFull (A.incl S) (W.sat (A.sub S) Y))
    show W.charge.eval (W.sat (A.sub S) Y) ≤ 0
    rw [← e]
    exact q

theorem rankSaturatedSubR501 {W : Coh} [W.Here]
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Reg A X) :
    W.r (A.sub (W.sat A X)) = len X := by
  obtain ⟨hs,he⟩ := sat_spec hx
  rw [rankSub W A hs.le, he] <;> rfl

theorem balancedFromSaturatedLimitsR501 {W : Coh} [W.Here]
    {P : GoodSet} {F : W.C.RF} (hf : F.IsRF P)
    (V : SlotV → W.G.Cut) (z : ℝ)
    (hr : ∀ i, W.Reg (F.obj i) (V i))
    (hcut : F.IsCut (fun i => W.sat (F.obj i) (V i)))
    (hdeg : ∀ w, 0 ≤ W.deg (F.T w) (V (.tape w)))
    (hlen : ∀ i, len (V i) = z * i.scale) :
    W.Balanced F (fun i => W.sat (F.obj i) (V i)) := by
  refine ⟨hcut, ?_, ?_, ?_⟩
  · intro i
    exact (sat_spec (hr i)).1
  · intro w
    exact neutralSaturatedSubR501 (hf.tape.neutral w) (hr (.tape w)) (hdeg w)
  · refine ⟨z, ?_⟩
    intro i
    exact (rankSaturatedSubR501 (hr i)).trans (hlen i)
end Dot3Private
