import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Topology
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.DeriveCountable
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.Regular

/-!
# Restriction to strips and extraction of a fixed rectangle

A continuum crossing two levels of a continuous real function contains a
subcontinuum in the intervening strip meeting both levels. We prove this
using the compact Hausdorff space of connected components of the strip.
This applies to continua with no assumed path parametrization.

It follows that the common continuum event is a countable union of closed
crossing events for fixed rational rectangles. The direction is part of
the choice of rectangle. Neither side is assumed longer than the other.
-/

open Set TopologicalSpace MeasureTheory

namespace Peres

/-- A strip cut out of a compact connected set contains a subcontinuum
joining its faces, provided the original set reaches both levels. -/
theorem exists_continuum_in_strip {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} (hK : IsCompact K) (hc : IsPreconnected K)
    {p : Y → ℝ} (hp : Continuous p) {a b : ℝ} (hab : a < b)
    {x y : Y} (hx : x ∈ K) (hxa : p x ≤ a) (hy : y ∈ K) (hby : b ≤ p y) :
    ∃ L : Set Y, L ⊆ K ∩ p ⁻¹' Icc a b ∧ IsCompact L ∧ IsConnected L ∧
      (L ∩ {z | p z = a}).Nonempty ∧ (L ∩ {z | p z = b}).Nonempty := by
  let D := K ∩ p ⁻¹' Icc a b
  have hD : IsCompact D := hK.inter_right (isClosed_Icc.preimage hp)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let q := (ConnectedComponents.mk : D → ConnectedComponents D)
  have hq : Continuous q := ConnectedComponents.continuous_coe
  let A := {z : D | p z = a}
  let B := {z : D | p z = b}
  have hA : IsClosed A := isClosed_eq (hp.comp continuous_subtype_val) continuous_const
  have hB : IsClosed B := isClosed_eq (hp.comp continuous_subtype_val) continuous_const
  have hmeet : (q '' A ∩ q '' B).Nonempty := by
    by_contra h
    -- A clopen partition of the component space would separate the two faces.
    obtain ⟨U, hU, haU, hbU⟩ := exists_clopen_of_closed_subset_open
      (hA.isCompact.image hq).isClosed (hB.isCompact.image hq).isClosed.isOpen_compl
      (fun u hua hub => h ⟨u, hua, hub⟩)
    let E := ((↑) : D → Y) '' (q ⁻¹' U)
    let F := ((↑) : D → Y) '' (q ⁻¹' Uᶜ)
    have hE : IsClosed E :=
      ((hU.isClosed.preimage hq).isCompact.image continuous_subtype_val).isClosed
    have hF : IsClosed F :=
      ((hU.compl.isClosed.preimage hq).isCompact.image continuous_subtype_val).isClosed
    -- Add the parts below and above the strip to obtain a closed cover of K.
    have hcov : K ⊆ ({z | p z ≤ a} ∪ E) ∪ ({z | b ≤ p z} ∪ F) := by
      intro z hz
      by_cases hza : p z ≤ a
      · exact .inl (.inl hza)
      by_cases hzb : b ≤ p z
      · exact .inr (.inl hzb)
      let w : D := ⟨z, hz, le_of_not_ge hza, le_of_not_ge hzb⟩
      by_cases hw : q w ∈ U
      · exact .inl (.inr ⟨w, hw, rfl⟩)
      · exact .inr (.inr ⟨w, hw, rfl⟩)
    obtain ⟨z, _, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hc _ _
      ((isClosed_le hp continuous_const).union hE)
      ((isClosed_le continuous_const hp).union hF) hcov
      ⟨x, hx, Or.inl hxa⟩ ⟨y, hy, Or.inl hby⟩
    rcases hz₁ with hza | ⟨w, hw, rfl⟩
    · rcases hz₂ with hzb | ⟨w, hw, rfl⟩
      · exact hab.not_ge (le_trans hzb hza)
      · exact hw (haU ⟨w, le_antisymm hza w.property.2.1, rfl⟩)
    · rcases hz₂ with hzb | ⟨v, hv, hvw⟩
      · exact hbU hw ⟨w, le_antisymm w.property.2.2 hzb, rfl⟩
      · have : v = w := Subtype.ext hvw
        subst v
        exact hv hw
  -- The common component, viewed in Y, is the required compact witness.
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, hvu⟩ := hmeet
  have hv' : v ∈ connectedComponent u := ConnectedComponents.coe_eq_coe'.mp hvu
  refine ⟨((↑) : D → Y) '' connectedComponent u, ?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨u, ⟨u, mem_connectedComponent, rfl⟩, hu⟩, ⟨v, ⟨v, hv', rfl⟩, hv⟩⟩
  rintro _ ⟨w, _, rfl⟩
  exact w.property

/-- A choice of horizontal (`false`) or vertical (`true`) projection. -/
def projection (vertical : Bool) (z : ℂ) : ℝ := if vertical then z.im else z.re

theorem continuous_projection (v : Bool) : Continuous (projection v) := by
  cases v
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- An axis-aligned rational rectangle with a distinguished direction.
`a, b` bound the coordinate in that direction, and `c, d` bound the other. -/
structure RationalRectangle where
  vertical : Bool
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  hab : a < b
  hcd : c < d
  deriving Countable

namespace RationalRectangle

def region (R : RationalRectangle) : Set ℂ :=
  projection R.vertical ⁻¹' Icc (R.a : ℝ) (R.b : ℝ) ∩
    projection (!R.vertical) ⁻¹' Icc (R.c : ℝ) (R.d : ℝ)

theorem isClosed_region (R : RationalRectangle) : IsClosed R.region :=
  (isClosed_Icc.preimage (continuous_projection _)).inter
    (isClosed_Icc.preimage (continuous_projection _))

/-- The two lines supporting the specified pair of opposite faces. -/
def level (R : RationalRectangle) (r : ℚ) : Set ℂ :=
  {z | projection R.vertical z = (r : ℝ)}

theorem isClosed_level (R : RationalRectangle) (r : ℚ) : IsClosed (R.level r) :=
  isClosed_eq (continuous_projection _) continuous_const

end RationalRectangle

/-- A crossing inside `S` stays in the closed rectangle and meets both specified faces. -/
def HasCrossing (R : RationalRectangle) (S : Set ℂ) : Prop :=
  ∃ C : Set ℂ, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ C ⊆ R.region ∧
    (C ∩ R.level R.a).Nonempty ∧ (C ∩ R.level R.b).Nonempty

theorem HasCrossing.hasContinuum {S : Set ℂ} {R : RationalRectangle}
    (h : HasCrossing R S) : HasContinuum S := by
  obtain ⟨C, hC, hk, hc, _, ⟨x, hx, hxa⟩, y, hy, hyb⟩ := h
  refine ⟨C, hC, hk, hc, fun hsub => ?_⟩
  have hab : (R.a : ℝ) < R.b := Rat.cast_lt.mpr R.hab
  change projection R.vertical x = (R.a : ℝ) at hxa
  change projection R.vertical y = (R.b : ℝ) at hyb
  exact hab.ne (hxa.symm.trans ((congrArg (projection R.vertical) (hsub hx hy)).trans hyb))

/-- Any two points of a continuum with different projections suffice to
select a rational strip and put the other coordinate strictly inside bounds. -/
theorem exists_crossing_of_projection_lt {K : Set ℂ} (hk : IsCompact K)
    (hc : IsPreconnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    {v : Bool} (hxy : projection v x < projection v y) :
    ∃ R : RationalRectangle, R.vertical = v ∧ HasCrossing R K := by
  obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
  obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
  have hother := hk.image (continuous_projection (!v))
  obtain ⟨lo, hlo⟩ := hother.bddBelow
  obtain ⟨hi, hhi⟩ := hother.bddAbove
  obtain ⟨c, hclo⟩ := exists_rat_lt lo
  obtain ⟨d, hhid⟩ := exists_rat_gt hi
  have hwidth : (c : ℝ) < d := by
    have he := mem_image_of_mem (projection (!v)) hx
    exact hclo.trans_le ((hlo he).trans (hhi he)) |>.trans hhid
  let R : RationalRectangle := ⟨v, a, b, c, d, Rat.cast_lt.mp hab, Rat.cast_lt.mp hwidth⟩
  obtain ⟨L, hL, hlk, hlc, hla, hlb⟩ :=
    exists_continuum_in_strip hk hc (continuous_projection v) hab hx hxa.le hy hby.le
  refine ⟨R, rfl, L, hL.trans inter_subset_left, hlk, hlc, ?_, hla, hlb⟩
  intro z hz
  have he := mem_image_of_mem (projection (!v)) (hL hz).1
  exact ⟨(hL hz).2, hclo.le.trans (hlo he), (hhi he).trans hhid.le⟩

theorem hasContinuum_iff_exists_crossing {S : Set ℂ} :
    HasContinuum S ↔ ∃ R : RationalRectangle, HasCrossing R S := by
  constructor
  · rintro ⟨K, hK, hk, hc, hnt⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hnt
    have hp : ∃ v : Bool, projection v x ≠ projection v y := by
      by_cases hre : x.re = y.re
      · exact ⟨true, fun him => hxy (Complex.ext hre him)⟩
      · exact ⟨false, hre⟩
    obtain ⟨v, hv⟩ := hp
    have h : ∃ R : RationalRectangle, R.vertical = v ∧ HasCrossing R K := by
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact exists_crossing_of_projection_lt hk hc.isPreconnected hx hy hlt
      · exact exists_crossing_of_projection_lt hk hc.isPreconnected hy hx hgt
    obtain ⟨R, _, L, hL, hrest⟩ := h
    exact ⟨R, L, hL.trans hK, hrest⟩
  · rintro ⟨R, hR⟩
    exact hR.hasContinuum

/-- Crossing a specified rectangle is closed in a jointly continuous family
of paths on a compact time domain. -/
theorem isClosed_hasCrossing_inter_range {X T : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [CompactSpace T] {f g : X → T → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (R : RationalRectangle) :
    IsClosed {x : X | HasCrossing R (range (f x) ∩ range (g x))} := by
  apply isClosed_common_compact hf hg
    (P := fun C => IsConnected C ∧ C ⊆ R.region ∧
      (C ∩ R.level R.a).Nonempty ∧ (C ∩ R.level R.b).Nonempty)
  have hc : IsClosed {K : Compacts ℂ | IsConnected (K : Set ℂ)} := by
    simpa only [Metric.diam_nonneg, and_true] using isClosed_connected_diam_ge 0
  exact hc.inter ((Compacts.isClosed_subsets_of_isClosed R.isClosed_region).inter
    ((Compacts.isClosed_inter_nonempty_of_isClosed (R.isClosed_level R.a)).inter
      (Compacts.isClosed_inter_nonempty_of_isClosed (R.isClosed_level R.b))))

/-- A countable union over rational rectangles replaces any random choice
of a witness. No measurable selection of continua is required. -/
theorem hasContinuum_eq_iUnion_crossing {X : Type*} (S : X → Set ℂ) :
    {x | HasContinuum (S x)} = ⋃ R : RationalRectangle, {x | HasCrossing R (S x)} := by
  ext x
  rw [mem_iUnion]
  exact hasContinuum_iff_exists_crossing

theorem measure_hasContinuum_pos_iff_exists_crossing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : X → Set ℂ) :
    0 < μ {x | HasContinuum (S x)} ↔
      ∃ R : RationalRectangle, 0 < μ {x | HasCrossing R (S x)} := by
  rw [hasContinuum_eq_iUnion_crossing]
  constructor
  · exact fun h => exists_measure_pos_of_not_measure_iUnion_null h.ne'
  · rintro ⟨R, hR⟩
    exact hR.trans_le (measure_mono (subset_iUnion (fun R => {x | HasCrossing R (S x)}) R))

end Peres
