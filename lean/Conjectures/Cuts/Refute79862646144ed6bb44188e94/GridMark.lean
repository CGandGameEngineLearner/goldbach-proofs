import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Frame
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Passage
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Resolution

/-!
# The marked law on the actual planar grids

The location is a point of the compact square. The second mark is a
signed number in [-1,1]. The three large-scale path inequalities
provide positive interior mass only in the localization theorem. None
of the definitions of a limit or its extension requires positive mass.
-/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace Peres.GridMark
open Frame.Grid

abbrev Site := ↥(square 0 4)
abbrev Raw (E : Type*) := ApertureSample E Site

instance : CompactSpace Site := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ) 8).of_isClosed_subset (square_closed _ _)
  intro z hz
  simp only [mem_square, Complex.zero_re, Complex.zero_im, sub_zero] at hz
  rw [mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

instance : PolishSpace Site := (square_closed 0 4).polishSpace

def site (n : ℕ) (v : Vertex (resolution n)) : Site :=
  ⟨(grid (resolution n)).center v, in_window (resolution_pos n) v⟩

def region : Set Site := Subtype.val ⁻¹' core
theorem closed_region : IsClosed region := isClosed_closedBall.preimage continuous_subtype_val

variable {E : Type*} [MeasurableSpace E]

def values (H : Windows E) (n : ℕ) (e : E) : Vertex (resolution n) → ℝ :=
  H e n 0 ∘ (grid (resolution n)).center

def Observable (H : Windows E) : Prop :=
  ∀ n, Measurable (values H n)

def FrameEvent (H G : Windows E) (pi : Measure E) : Prop :=
  ∃ (L : ℝ) (S : Set E), 0 ≤ L ∧ 0 < pi S ∧ ∀ᵐ e ∂pi, e ∈ S → ∀ᶠ n in atTop,
    (paths n).frameBounds (values H n e) (values G n e) (coreVertices n) L

variable (π : Measure E) [IsProbabilityMeasure π] (H G : Windows E)

def sequence (L : ℝ) (n : ℕ) : FiniteMeasure (Raw E) :=
  (paths n).marked π (site n) (values H n) (values G n) (L+2)

def interior : Set (Raw E) := {z | z.2.1 ∈ region}

omit [MeasurableSpace E] in
theorem closed_interior [TopologicalSpace E] : IsClosed (interior (E := E)) :=
  closed_region.preimage (continuous_fst.comp continuous_snd)

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

structure Limit (π : Measure E) [IsProbabilityMeasure π] (H G : Windows E) (L : ℝ) where
  law : FiniteMeasure (Raw E)
  φ : ℕ → ℕ
  mono : StrictMono φ
  weak : Tendsto (sequence π H G L ∘ φ) atTop (𝓝 law)
  marginal : (law : Measure (Raw E)).map Prod.fst ≤ π.prod apertureLaw
  tilt : ∀ᵐ z ∂(law : Measure (Raw E)),
    z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ |(z.2.2 : ℝ)| ≤ z.1.2

  tests : ∀ f : (E × ℝ) → C(Site × ApertureTilt, ℝ), Integrable f (π.prod apertureLaw) →
    Tendsto (fun n => ∫ z, f z.1 z.2 ∂(sequence π H G L (φ n) : Measure (Raw E))) atTop
      (𝓝 (∫ z, f z.1 z.2 ∂(law : Measure (Raw E))))

theorem localize (hh : Observable H) (hg : Observable G)
    (hf : FrameEvent H G π) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ N : Limit π H G L,
      0 < (N.law : Measure (Raw E)) interior := by
  obtain ⟨L,S,hL,hS,hframe⟩ := hf
  obtain ⟨ν,φ,hm,hw,hd,hp,ht,hT⟩ :=
    aperture_marked_subsequence π paths site (h := values H) (g := values G)
      hh hg closed_region hL hS hframe
  exact ⟨L, hL, ⟨ν, φ, hm, hw, hd, ht, hT⟩, hp⟩

variable {π H G} {L : ℝ}

/-- Reintroduce the label history after taking the weak limit. The
projection is the full marked law, not only an upper bound. -/
structure Extension (N : Limit π H G L) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  ν : Measure Ω
  [finite : IsFiniteMeasure ν]
  raw : Ω → Raw E
  measurable : Measurable raw
  projected : ν.map raw = (N.law : Measure (Raw E))

namespace Extension
instance {N : Limit π H G L} (U : Extension N) : MeasurableSpace U.Ω := U.meas
instance {N : Limit π H G L} (U : Extension N) : IsFiniteMeasure U.ν := U.finite

variable {N : Limit π H G L} (U : Extension N)

omit [PolishSpace E] in
theorem pull {P : Raw E → Prop} (h : ∀ᵐ z ∂(N.law : Measure (Raw E)), P z) :
    ∀ᵐ ω ∂U.ν, P (U.raw ω) :=
  ae_of_ae_map U.measurable.aemeasurable (by rw [U.projected]; exact h)

def sample : MarkedSample (π.prod apertureLaw) U.ν Site where
  base := Prod.fst ∘ U.raw
  measurable := (measurable_fst.comp U.measurable).aemeasurable
  dominated := by rw [← Measure.map_map measurable_fst U.measurable, U.projected]; exact N.marginal
  x := fun ω => (U.raw ω).2.1
  b := fun ω => (U.raw ω).1.2
  q := fun ω => (U.raw ω).2.2.val
  aperture := (U.pull N.tilt).mono fun _ h => h.1.2
  slope_bound := (U.pull N.tilt).mono fun _ h => h.2
  R := U.raw ⁻¹' interior
  measurable_R := closed_interior.measurableSet.preimage U.measurable

omit [PolishSpace E] in
theorem mass : U.ν U.sample.R = (N.law : Measure (Raw E)) interior := by
  change U.ν (U.raw ⁻¹' interior) = _
  rw [← Measure.map_apply U.measurable closed_interior.measurableSet, U.projected]

end Extension

omit [PolishSpace E] in
/-- A common circle field, with a fixed absolute strip tolerance. The
localization and rotation hypotheses refer to the same extension law. -/
theorem null_of_extensions (N : Limit π H G L) (U : Extension N)
    (F : CircleObservations (π.prod apertureLaw) Site)
    {Z : Type*} (A : LocalFrames F U.sample Z)
    (D : ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, Nonempty (Resolution F U.sample a ε)) :
    (N.law : Measure (Raw E)) interior = 0 :=
  U.mass.symm.trans (interior_null A D)

/-- Only nondegeneracy of the one-field differences is needed for
uniqueness after integrating over the independent aperture. -/
def Diffuse (π : Measure E) (H : Windows E) : Prop :=
  ∀ᶠ n in atTop, ∀ v w : Vertex (resolution n), v ≠ w →
    NullSingletonClass (π.map (fun e => values H n e v - values H n e w))

def readRegular (H : Windows E) (p : E × ℝ) (n : ℕ) := H p.1 n 0

def selected (H G : Windows E) (n : ℕ) :=
  (paths n).criticalMark (site n) (values H n) (values G n)

def retained (H G : Windows E) (L : ℝ) (n : ℕ) :=
  (paths n).inBand (values H n) (values G n) (L + 2)

def point (p : Site × ApertureTilt) : ℂ := p.1.val

namespace Limit
variable (N : Limit π H G L)

omit [PolishSpace E] in
theorem graph (hh : Observable H) (hg : Observable G) (hd : Diffuse π H) :
    Annuli.GraphSelection (π.prod apertureLaw) N.law (retained H G L) (selected H G)
      N.φ point Prod.snd (readRegular H) (readRegular G) (L+2) where
  events n := (paths n).measurableSet_inBand (hh n) (hg n) (L+2)
  marks n := (paths n).measurable_criticalMark (site n) (hh n) (hg n)
  mono := N.mono
  limit := N.weak
  position := continuous_subtype_val.comp continuous_fst
  measurable := measurable_snd
  aperture := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture] with z hz
    exact ⟨le_trans (by norm_num) hz.1, hz.2.trans (by norm_num)⟩
  injective := by
    obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hd
    have hi : ∀ᵐ z ∂π.prod apertureLaw, ∀ n, n₀ ≤ n →
        Function.Injective (apertureScore (values H n z.1) (values G n z.1) z.2) :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn =>
        ae_apertureScore_injective_of_diffuse π (hh n) (hg n) (h₀ n hn)
    exact hi.mono fun _ hi' => eventually_atTop.mpr ⟨n₀,hi'⟩
  selected := ae_of_all _ fun _ => Eventually.of_forall fun _ hx => ⟨hx,rfl⟩

end Limit

/-- The larger spatial domain permits using circles centered at grid
points near the mark. Only the restriction to the square enters the
uniform small-ball estimate. -/
structure Circles (π : Measure E) where
  fields : CircleObservations (π.prod apertureLaw) Site
  H : (E × ℝ) → ℂ → ℕ → ℝ
  G : (E × ℝ) → ℂ → ℕ → ℝ
  first : ∀ x y j, fields.H x y j = H x y.val j
  second : ∀ x y j, fields.G x y j = G x y.val j

theorem core_inside : core ⊆ square 0 (4 : ℕ) :=
  (closedBall_subset_closedBall (by norm_num : (16:ℝ)/5 ≤ ↑(4:ℕ))).trans
    (disk_subset_square _ _)

open Annuli

theorem local_frames (N : Limit π H G L) (U : Extension N) (Y : Circles π)
    (hh : Observable H) (hg : Observable G) (hd : Diffuse π H) (hL : 0 ≤ L)
    {success : (E × ℝ) → ℕ → ℂ → Prop} {u : (E × ℝ) → ℕ → ℂ → ℝ} {C B l : ℝ}
    (hl : 0 ≤ l) (hB : 0 < B) (hC : 25 * C ≤ B^2)
    (net : AnnulusNet (π.prod apertureLaw) (planarLists 4 core) success u C)
    (ctl : ∀ᶠ j in atTop, ∀ z : ℂ, relevant 4 core j z →
      CenterControl (π.prod apertureLaw) Prod.snd (readRegular H) (readRegular G)
        Y.H Y.G success u B l 1 j z) :
    Nonempty (LocalFrames Y.fields U.sample ℂ) := by
  have he := (N.graph hh hg hd).local_exclusion_map U.measurable.aemeasurable
    U.projected.le core_inside ctl
  refine ⟨⟨_, _, _, C, B, L + 2 + l + 4*B + 1, net, hB, hC, by linarith, ?_⟩⟩
  filter_upwards [he] with ω h
  intro hin
  filter_upwards [h hin] with J hJ
  obtain ⟨z,hz,hz'⟩ := hJ
  refine ⟨z,hz,?_⟩
  intro j hj hs hu
  rw [Y.first, Y.second]
  exact hz' j hj hs hu

end Peres.GridMark
end
