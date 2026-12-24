import Conjectures.Bsd.ClosureP15RKernelBalanced
/-! Private actual Lipschitz edge stability on source ideal.
Original Cat/Length/Basic.lean 3565d71105209489625e20081f96a5c6820053ec.
Accepted C03V2 f11c4f723417491991d28dc6fbfcb95443e6d063 Charge.map and order-closed topology; no Rack premise. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem gapMapOnIdealR502 {C : Sheet} [C.Length] (f : C.Arr)
    {U V : C.Cut} (hu : U ≤ f.src.full) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  have hm : f.map (U ⊓ V) ≤ f.map U ⊓ f.map V :=
    le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right)
  have hml := len_mono hm
  have hkl : len ((U ⊓ V) ⊓ f.ker) ≤ len (U ⊓ f.ker) :=
    len_mono (inf_le_inf_right _ inf_le_left)
  have h1 : len (f.map U) + len (U ⊓ f.ker) = len U :=
    (Sheet.Length.charge C).map f hu
  have h2 : len (f.map (U ⊓ V)) + len ((U ⊓ V) ⊓ f.ker) = len (U ⊓ V) :=
    (Sheet.Length.charge C).map f (inf_le_left.trans hu)
  rw [gap_eq, gap_eq]
  linarith

theorem lipschitzMapOnIdealR502 {C : Sheet} [C.Length] [C.Ranked]
    (f : C.Arr) : LipschitzOnWith 1 f.map (Set.Iic f.src.full) := by
  refine .of_dist_le_mul fun U hu V hv => ?_
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq, d1_eq]
  simpa using add_le_add (gapMapOnIdealR502 f (V := V) hu) (gapMapOnIdealR502 f (V := U) hv)

theorem stableEdgeLimitR502 {C : Sheet} [C.Length] [C.Ranked]
    {ι : Type*} {l : Filter ι} [NeBot l] (f : C.Arr)
    {v w : ι → C.Cut} {V W : C.Cut}
    (hV : V ≤ f.src.full) (hv : Tendsto v l (𝓝 V))
    (ev : ∀ᶠ j in l, v j ≤ f.src.full) (hw : Tendsto w l (𝓝 W))
    (hs : ∀ᶠ j in l, f.map (v j) ≤ w j) : f.map V ≤ W := by
  have hv' : Tendsto v l (𝓝[Set.Iic f.src.full] V) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, ev⟩
  have hm : ContinuousWithinAt f.map (Set.Iic f.src.full) V :=
    ((lipschitzMapOnIdealR502 f).continuousOn V hV)
  exact le_of_tendsto_of_tendsto (hm.tendsto.comp hv') hw hs
end Dot3Private
