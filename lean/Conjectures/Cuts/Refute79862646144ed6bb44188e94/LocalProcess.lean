import Conjectures.Cuts.Refute79862646144ed6bb44188e94.GridMark
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Rescale

/-! # An independent field on each rescaled annulus -/
noncomputable section
open MeasureTheory Filter ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal
namespace Peres.GridMark
open Annuli Frame.Grid

variable {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    {π : Measure E} {μ : Measure T} {H G : Windows E} {U V : Windows T}
    {D : Pattern}

def both (D : Pattern) (U V : Windows T) (l : ℝ≥0) : Set T :=
  display D U V l ∩ display D (-U) V l

theorem frequent_both [IsFiniteMeasure μ] (hp : FrequentPattern μ D U V)
    (hn : FrequentPattern μ D (-U) V) (ε : ℝ) (hε : 0 < ε) :
    ∃ l : ℝ≥0, μ.real (both D U V l)ᶜ ≤ ε := by
  obtain ⟨a,ha,hpa⟩ := hp _ (half_pos hε)
  obtain ⟨b,hb,hpb⟩ := hn _ (half_pos hε)
  let l : ℝ≥0 := ⟨a+b, add_nonneg ha hb⟩
  have hi : display D U V a ∩ display D (-U) V b ⊆ both D U V l :=
    inter_subset_inter (display_mono (le_add_of_nonneg_right hb))
      (display_mono (le_add_of_nonneg_left ha))
  refine ⟨l, ?_⟩
  refine (measureReal_mono (μ := μ) (compl_subset_compl.mpr hi)).trans ?_
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Domain Markov decomposition on deterministic annuli. The error u
simultaneously controls the two exterior values and the two shifts of
the circle centers. The summed-square bound concerns the base law. -/
structure AnnulusProcess (π : Measure E) (μ : Measure T) (H G : Windows E)
    (U V : Windows T) (Y : Circles π) where
  draw : ℕ → ℂ → (E × ℝ) → T
  measurable : ∀ j z, Measurable (draw j z)
  localLaw : ∀ᶠ j in atTop, ∀ z, relevant 4 core j z →
    HasLaw (draw j z) μ (π.prod apertureLaw)
  independent : ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J, ∀ s ⊆ Finset.Ico J (2 * J),
    (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
      iIndepFun (fun j : ↥s => draw j (z j)) (π.prod apertureLaw)
  u : (E × ℝ) → ℕ → ℂ → ℝ
  C : ℝ
  energy : ∀ᵐ x ∂π.prod apertureLaw, ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J,
    (∑ j ∈ Finset.Ico J (2 * J), (u x j (z j)) ^ 2) ≤ C * J
  osc_meas : ∀ j y, Measurable (fun x => u x j y)
  first_meas : ∀ j y, Measurable (fun x => Y.H x y j)
  second_meas : ∀ j y, Measurable (fun x => Y.G x y j)
  nearby : ∀ᶠ j in atTop, ∀ y, relevant 4 core j y → ∀ᵐ x ∂π.prod apertureLaw,
    ∀ t ∈ ball y (radius j / 4),
      |Y.H x t j - Y.H x y j| ≤ |u x j y| ∧ |Y.G x t j - Y.G x y j| ≤ |u x j y|
  exterior : ∀ᶠ j in atTop, ∀ y, relevant 4 core j y → ∀ᵐ x ∂π.prod apertureLaw,
    ∀ᶠ n in atTop, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      |H x.1 n 0 (y + (radius j : ℂ)*z) - U (draw j y x) n (j : ℤ) z - Y.H x y j| ≤ |u x j y| ∧
      |G x.1 n 0 (y + (radius j : ℂ)*z) - V (draw j y x) n (j : ℤ) z - Y.G x y j| ≤ |u x j y|

namespace AnnulusProcess

variable {Y : Circles π} (A : AnnulusProcess π μ H G U V Y)

def success (D : Pattern) (l : ℝ≥0) (x : E × ℝ) (j : ℕ) (z : ℂ) : Prop :=
  A.draw j z x ∈ both D U V l

theorem independent_events (me : ∀ l, MeasurableSet (both D U V l)) (l : ℝ≥0) :
    ∀ᶠ J in atTop, ∀ z ∈ planarLists 4 core J, ∀ s ⊆ Finset.Ico J (2 * J),
      (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
        iIndepSet (fun j : ↥s => {x | ¬ A.success D l x j (z j)}) (π.prod apertureLaw) := by
  filter_upwards [A.independent] with J hJ
  intro z hz s hs hd
  refine (iIndepSet_iff_meas_biInter (f := fun j : ↥s => A.draw j (z j) ⁻¹' (both D U V l)ᶜ)
    (fun j => (me l).compl.preimage (A.measurable j (z j)))).mpr ?_
  intro t
  exact (hJ z hz s hs hd).measure_inter_preimage_eq_mul t (sets := fun _ => (both D U V l)ᶜ)
    (fun _ _ => (me l).compl)

theorem net [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (me : ∀ l, MeasurableSet (both D U V l))
    (hp : FrequentPattern μ D U V) (hn : FrequentPattern μ D (-U) V) :
    ∃ l, AnnulusNet (π.prod apertureLaw) (planarLists 4 core) (A.success D l) A.u A.C := by
  refine planarNet_of_independent ?_ (A.independent_events me) A.energy
  intro ε hε
  obtain ⟨l,hl⟩ := frequent_both hp hn ε hε
  refine ⟨l,?_⟩
  filter_upwards [A.localLaw] with j hj
  intro y hy
  exact ((hj y hy).measureReal_eq (p := fun x => x ∉ both D U V l)
    (me l).compl).trans_le hl


theorem control (me : ∀ l, MeasurableSet (both localBand U V l))
    (hh : ∀ᵐ e ∂π, GradientBound (fun n => H e n 0))
    (hg : ∀ᵐ e ∂π, GradientBound (fun n => G e n 0)) (l : ℝ≥0) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ y, relevant 4 core j y →
      CenterControl (π.prod apertureLaw) Prod.snd (readRegular H) (readRegular G)
        Y.H Y.G (A.success localBand l) A.u B l 1 j y := by
  filter_upwards [Rescale.eventually_in_window, A.nearby, A.exterior] with j hw hn he
  intro y hy
  refine ⟨(me l).preimage (A.measurable j y), A.osc_meas j y, A.first_meas j y,
    A.second_meas j y, ?_, ?_⟩
  · filter_upwards [he y hy, Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture] with x hx hxH hxG hxb
    intro hsuccess hu
    have hb : x.2 ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hxb.1, hxb.2.trans (by norm_num)⟩
    refine Rescale.framePair (η := A.draw j y x) (U := U) (V := V)
      hb (hw y hy) hxH hxG hsuccess ?_
    filter_upwards [hx] with n hnx
    intro z hz hz'
    exact ⟨(hnx z hz hz').1.trans hu, (hnx z hz hz').2.trans hu⟩
  · filter_upwards [hn y hy] with x hx
    exact fun hu t ht => ⟨(hx t ht).1.trans hu, (hx t ht).2.trans hu⟩

end AnnulusProcess
end Peres.GridMark
end
