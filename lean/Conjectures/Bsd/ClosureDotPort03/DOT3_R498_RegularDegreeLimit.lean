import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Private original C03/Coh/Defs.lean b42b555eb4be4345ea26be715328ff42e144b2a7,
C04/Exact/Proof/Pack.lean 5416238561110a63c1628cfcdbb28a846c50250e.
Actual accepted C03V2 f11c4f723417491991d28dc6fbfcb95443e6d063 Metric.closed.
Conditional on true limit data, not Rack completeness. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03

theorem regularDegreeLimitR498 {W : Coh} [W.Metric]
    {A : W.C.Ob} (hA : W.Bundle A)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {v : ι → W.G.Cut} {d : ι → ℝ}
    {V : W.G.Cut} {z : ℝ} {σ : ℝ}
    (hv : Tendsto v l (𝓝 V)) (hd : Tendsto d l (𝓝 z))
    (h : ∀ᶠ j in l, W.Reg A (v j) ∧ d j * σ ≤ W.deg A (v j)) :
    W.Reg A V ∧ z * σ ≤ W.deg A V := by
  exact (Coh.Metric.closed hA).mem_of_tendsto
    (hv.prodMk_nhds (hd.mul_const σ)) h
end Dot3Private
