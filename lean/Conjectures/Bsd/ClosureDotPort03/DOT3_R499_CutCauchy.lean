import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Private cut-limit receiver of original C04/Exact/Proof/Pack.lean 5416238561110a63c1628cfcdbb28a846c50250e.
Accepted C03V2 f11c4f723417491991d28dc6fbfcb95443e6d063 Cut.isComplete_Iic, Cut.len_lipschitz.
True uniform continuity and support remain explicit. Not full RRack completeness. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem cauchyCutImageLimitR499 {C D : Sheet}
    [C.Length] [C.Ranked] [D.Length] [D.Complete]
    {f : Filter C.Cut} (cf : Cauchy f) (U : C.Cut) (V : D.Cut)
    (hf : f ≤ Filter.principal (Set.Iic U)) (g : C.Cut → D.Cut)
    (hu : UniformContinuousOn g (Set.Iic U))
    (hb : ∀ x, x ≤ U → g x ≤ V) :
    ∃ Y : D.Cut, Y ≤ V ∧ Tendsto g f (𝓝 Y) := by
  have ev : ∀ᶠ x in f, x ≤ U := le_principal_iff.mp hf
  have cg := cf.map_of_le hu hf
  obtain ⟨Y,hY,hlim⟩ := Cut.isComplete_Iic V _ cg
    (le_principal_iff.mpr (mem_map.mpr (ev.mono fun x hx => hb x hx)))
  exact ⟨Y,hY,hlim⟩

theorem cauchyCutLengthLimitR499 {C : Sheet} [C.Length] [C.Ranked]
    {f : Filter C.Cut} (cf : Cauchy f) :
    ∃ z : ℝ, Tendsto (len : C.Cut → ℝ) f (𝓝 z) := by
  letI : NeBot f := cf.1
  have hm : Cauchy (Filter.map (len : C.Cut → ℝ) f) :=
    cf.map Cut.len_lipschitz.uniformContinuous
  letI : NeBot (Filter.map (len : C.Cut → ℝ) f) := hm.1
  obtain ⟨z,hz⟩ := cauchy_iff_exists_le_nhds.mp hm
  exact ⟨z,hz⟩
end Dot3Private
