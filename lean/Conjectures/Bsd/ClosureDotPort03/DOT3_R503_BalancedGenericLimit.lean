import Conjectures.Bsd.ClosureDotPort03.DOT3_R499_CutCauchy
import Conjectures.Bsd.ClosureDotPort03.DOT3_R498_RegularDegreeLimit
import Conjectures.Bsd.ClosureDotPort03.DOT3_R502_EdgeLimit
import Conjectures.Bsd.ClosureDotPort03.DOT3_R500_SaturatedFamily
import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_BalancedLimits
/-! Private actual generic limit to balanced family receiver, original C04/Exact/Proof/Pack.lean
5416238561110a63c1628cfcdbb28a846c50250e. True measured image, support,
degree/length scale and stability hypotheses remain explicit. No RPack/RRegular assumption. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04

theorem balancedGenericLimitR503 {C : Sheet} [C.Length] [C.Ranked]
    {W : Coh} [W.Here] [W.Metric] {P : GoodSet} {F : W.C.RF}
    (hf : F.IsRF P) {l : Filter C.Cut} (cf : Cauchy l)
    (U : C.Cut) (hc : l ≤ Filter.principal (Set.Iic U))
    (g : SlotV → C.Cut → W.G.Cut) (σ : SlotV → ℝ)
    (hu : ∀ i, UniformContinuousOn (g i) (Set.Iic U))
    (hb : ∀ i x, x ≤ U → g i x ≤ (W.η.ob (F.obj i)).full)
    (hd : ∀ i x, x ≤ U → W.Reg (F.obj i) (g i x) ∧
      len x * σ i ≤ W.deg (F.obj i) (g i x))
    (hscale : ∀ i x, x ≤ U → len (g i x) = len x * i.scale)
    (htape : ∀ w : ℝ, σ (.tape w) = 0)
    (hstable : ∀ e x, x ≤ U →
      (W.η.arr (F.arr e)).map (g (rfNet.src e) x) ≤ g (rfNet.tgt e) x) :
    ∃ (V : SlotV → W.G.Cut) (z : ℝ),
      (∀ i, Tendsto (g i) l (𝓝 (V i))) ∧
      (∀ i, len (V i) = z * i.scale) ∧
      W.Balanced F (fun i => W.sat (F.obj i) (V i)) := by
  letI : NeBot l := cf.1
  have ev : ∀ᶠ x in l, x ≤ U := le_principal_iff.mp hc
  have ex (i : SlotV) : ∃ V : W.G.Cut,
      V ≤ (W.η.ob (F.obj i)).full ∧ Tendsto (g i) l (𝓝 V) :=
    cauchyCutImageLimitR499 cf U _ hc (g i) (hu i) (hb i)
  choose V hV hv using ex
  obtain ⟨z,hz⟩ := cauchyCutLengthLimitR499 cf
  have hrd (i : SlotV) : W.Reg (F.obj i) (V i) ∧
      z * σ i ≤ W.deg (F.obj i) (V i) :=
    regularDegreeLimitR498 (hf.toWeakRF.toSharpRF.toPeriodRF.toBaseRF.bundle i)
      (hv i) hz (ev.mono fun x hx => hd i x hx)
  have hlen (i : SlotV) : len (V i) = z * i.scale := by
    exact tendsto_nhds_unique_of_eventuallyEq
      ((Cut.len_lipschitz.continuous.tendsto _).comp (hv i))
      (hz.mul_const _) (ev.mono fun x hx => hscale i x hx)
  have hgen (e : rfNet.E) :
      (W.η.arr (F.arr e)).map (V (rfNet.src e)) ≤ V (rfNet.tgt e) := by
    have hsrc : (W.η.arr (F.arr e)).src =
        W.η.ob (F.obj (rfNet.src e)) :=
      (W.η.src_arr _).trans (congrArg W.η.ob (hf.toRFLaws.valid e).src)
    have hvs : V (rfNet.src e) ≤ (W.η.arr (F.arr e)).src.full := by
      rw [hsrc]
      exact hV _
    have hev : ∀ᶠ x in l, g (rfNet.src e) x ≤ (W.η.arr (F.arr e)).src.full := by
      rw [hsrc]
      exact ev.mono fun x hx => hb _ x hx
    exact stableEdgeLimitR502 (W.η.arr (F.arr e)) hvs (hv _) hev (hv _)
      (ev.mono fun x hx => hstable e x hx)
  have hcut := saturatedFamilyIsCutR500 hf.toRFLaws.valid V (fun i => (hrd i).1) hgen
  have hnet (w : ℝ) : 0 ≤ W.deg (F.T w) (V (.tape w)) := by
    simpa [htape w] using (hrd (.tape w)).2
  exact ⟨V,z,hv,hlen,balancedFromSaturatedLimitsR501 hf V z
    (fun i => (hrd i).1) hcut hnet hlen⟩
end Dot3Private
