import Conjectures.LanglandsBridges.Assembly.ProfiniteOccurrence
import Conjectures.Liuxiv.FunctionFieldOpenWeil

open Liuxiv Liuxiv.WeilGroupDegree Liuxiv.WeilContinuousExtension Liuxiv.WeilIntegralTopology
open Liuxiv.FunctionFieldOpenWeil Liuxiv.FunctionFieldWeilProjection Liuxiv.AbsoluteInertia
namespace LiuCuspLink
noncomputable section

/-- A closed normal quotient of a profinite group is totally disconnected:
images of open subgroups separate the identity from every other point. -/
theorem quotientTD {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)] : TotallyDisconnectedSpace (G ⧸ N) := by
  have : ZeroDimensionalSpace G :=
    instZeroDimensionalSpaceOfT2SpaceOfTotallyDisconnectedSpaceOfWeaklyLocallyCompactSpace
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro x hx
  by_contra hn
  have ne : (1 : G ⧸ N) ≠ x := Ne.symm hn
  let f := QuotientGroup.mk' N
  have op : IsOpen (f ⁻¹' ({x}ᶜ : Set (G ⧸ N))) := isClosed_singleton.isOpen_compl.preimage
    (QuotientGroup.isQuotientMap_mk N).continuous
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op
    (show f 1 ≠ x by rw [map_one]; exact ne)
  let L : OpenSubgroup (G ⧸ N) := {
    toSubgroup := U.toOpenSubgroup.toSubgroup.map f
    isOpen' := QuotientGroup.isOpenMap_coe _ U.toOpenSubgroup.isOpen }
  have sub := L.isClopen.connectedComponent_subset (show (1 : G ⧸ N) ∈ (L : Set (G ⧸ N)) from L.one_mem)
  obtain ⟨y,hy,ey⟩ := sub hx
  exact hU hy ey

variable {Δ Y : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ] [IsTopologicalGroup Δ]

def degreeChartOfResidues (c : Δ →* Multiplicative ProfiniteInt) (hc : ContinuousResidues c)
    (z : weilSubgroup c) (hz : degInt c z = 1) (F : Y → weilSubgroup c) (deg : Y → ℕ)
    (hf : ∀ y, degInt c (F y) = (deg y : ℤ)) : DegreeChart (fun y => (F y).val) deg where
  W := weilSubgroup c
  d := degHom c
  z := z
  one := hz
  dense := by
    have h := dense_weil c z hz hc
    exact Dense.mono (by rintro _ ⟨w,rfl⟩; exact w.property) h
  closed := by
    have eq : (weilSubgroup c).subtype '' ((degHom c).ker : Set (weilSubgroup c)) = (c.ker : Set Δ) := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact (degInt_eq_zero_iff c w).mp (show degInt c w = 0 from hw)
      · intro hx
        have h : c x = 1 := hx
        let w : weilSubgroup c := ⟨x,0,by rw [h]; simp⟩
        exact ⟨w,show degInt c w = 0 from (degInt_eq_zero_iff c w).mpr h,rfl⟩
    rw [eq]; exact closed_ker c hc
  congruences := by
    intro m hm
    let j : ℕ+ := ⟨m,hm⟩
    refine ⟨{g | residue j (c g).toAdd = 0}, (isOpen_discrete ({0} : Set (ZMod j))).preimage (hc j), ?_, ?_⟩
    · simp
    · intro w hw
      change residue j (c w.val).toAdd = 0 at hw
      rw [← intCast_degInt,map_intCast] at hw
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (degInt c w) m).mp hw
  frob y := ⟨F y,rfl,hf y⟩

namespace Arithmetic
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] (p : ℕ) [Fact p.Prime] [CharP k p]
  (h : IsGlobalFunctionField k F) (U : Set (GlobalFunctionFieldPlace k F))

abbrev Fundamental := Absolute F ⧸ inertiaClosure generated U

local instance closedInertia : IsClosed ((inertiaClosure generated U : Subgroup (Absolute F)) : Set (Absolute F)) :=
  closed_inertiaClosure generated U

instance openTD : TotallyDisconnectedSpace (Fundamental U) := quotientTD (inertiaClosure generated U)

abbrev openFrob (a : ∀ v : U, Above v.val) (v : U) : Fundamental U :=
  (FunctionFieldOpenWeil.frobenius v.val p U v.property h (a v)).val

def openDegreeChart (a : ∀ v : U, Above v.val) :
    DegreeChart (openFrob p h U a) (fun v : U => v.val.degree) := by
  let c := quotientDegree (projection k F p) generated U (continuous_residues k F p) (fun v _ => geometric v p)
  have hc : ContinuousResidues c := by
    intro n
    apply (QuotientGroup.isQuotientMap_mk (inertiaClosure generated U)).continuous_iff.mpr
    exact continuous_residues k F p n
  let z := (degree_one p h U).choose
  exact degreeChartOfResidues c hc z (degree_one p h U).choose_spec
    (fun v : U => FunctionFieldOpenWeil.frobenius v.val p U v.property h (a v)) _
    (fun v => frobenius_deg v.val p h U v.property (a v))

#print axioms openDegreeChart
end Arithmetic
end
end LiuCuspLink
