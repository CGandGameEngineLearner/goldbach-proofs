
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LocalData
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Residues


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

/-- Non-archimedean Bruhat–Schwartz functions, with no chosen level. -/
def Test {X : Type*} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f

namespace Test
variable {X : Type*} [TopologicalSpace X] {f g : X → ℂ}

theorem zero : Test (0 : X → ℂ) :=
  ⟨IsLocallyConstant.const _, by simp [HasCompactSupport, tsupport]⟩

theorem add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem mul (hf : Test f) (hg : IsLocallyConstant g) : Test (f * g) :=
  ⟨hf.1.mul hg, hf.2.mul_right⟩

theorem smul (hf : Test f) (c : ℂ) : Test (c • f) :=
  ⟨(IsLocallyConstant.const c).mul hf.1, hf.2.mul_left⟩

theorem sum {ι : Type*} {g : ι → X → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Test (g i)) :
    Test (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem integrable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (hf : Test f) : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

end Test

namespace Datum
variable (D : Datum F) {f : F → ℂ}

def cell (a : F) (n : ℤ) : Set F := {x | x - a ∈ D.B n}

def basic (a : F) (n : ℤ) : F → ℂ := (D.cell a n).indicator (fun _ => 1)

theorem basic_apply (a : F) (n : ℤ) (x : F) :
    D.basic a n x = if x - a ∈ D.B n then 1 else 0 := by
  by_cases h : x - a ∈ D.B n <;> simp [basic, cell, h]

theorem cell_zero (n : ℤ) : D.cell 0 n = (D.B n : Set F) := by
  ext x
  simp [cell]

variable [IsTopologicalRing F]

theorem cell_open (a : F) (n : ℤ) : IsOpen (D.cell a n) :=
  (D.opened n).preimage (continuous_id.sub continuous_const)

theorem cell_compact (a : F) (n : ℤ) : IsCompact (D.cell a n) := by
  convert (D.compact n).image (continuous_id.add (continuous_const (y := a))) using 1
  ext x
  exact ⟨fun h => ⟨x - a, h, sub_add_cancel _ _⟩, by
    rintro ⟨z,hz,rfl⟩
    simpa [cell] using hz⟩

omit [IsTopologicalRing F] in
theorem cell_self (a : F) (n : ℤ) : a ∈ D.cell a n := by simp [cell]

theorem cell_basis {s : Set F} {a : F} (h : s ∈ 𝓝 a) :
    ∃ n, D.cell a n ⊆ s := by
  have ht : Tendsto (fun x : F => x + a) (𝓝 0) (𝓝 a) := by
    simpa [Pi.add_def] using (continuous_id.add (continuous_const (y := a))).tendsto (0 : F)
  obtain ⟨n,hn⟩ := D.basis (ht h)
  exact ⟨n, fun x hx => show x ∈ s from by simpa using (show x - a + a ∈ s from hn hx)⟩

omit [IsTopologicalRing F] in
theorem bounded (hf : Test f) : ∃ L : ℤ, ∀ x, x ∉ D.B L → f x = 0 := by
  obtain ⟨n,hn⟩ := (show IsCompact (tsupport f) from hf.2).elim_directed_cover
    (fun i => (D.B i : Set F)) D.opened
    (fun x _ => mem_iUnion.mpr ⟨D.v x, D.mem.mpr (.inr le_rfl)⟩)
    (fun i j => ⟨min i j, D.mono (min_le_left _ _), D.mono (min_le_right _ _)⟩)
  exact ⟨n, fun _ hx => Classical.byContradiction fun h => hx (hn (subset_tsupport f h))⟩

/-- Compactness supplies one level for the whole support. -/
theorem level (hf : Test f) :
    ∃ n, ∀ a ∈ tsupport f, ∀ x, x - a ∈ D.B n → f x = f a := by
  apply (show IsCompact (tsupport f) from hf.2).induction_on
    (p := fun s => ∃ n, ∀ a ∈ s, ∀ x, x - a ∈ D.B n → f x = f a)
  · exact ⟨0, by simp⟩
  · rintro s t h ⟨n, hn⟩
    exact ⟨n, fun a ha => hn a (h ha)⟩
  · rintro s t ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun a ha x hx => ?_⟩
    exact ha.elim (fun h => hn _ h x (D.mono (le_max_left _ _) hx))
      (fun h => hm _ h x (D.mono (le_max_right _ _) hx))
  · intro z _
    obtain ⟨n,hn⟩ := D.cell_basis ((hf.1.isOpen_fiber (f z)).mem_nhds (show f z = f z from rfl))
    refine ⟨D.cell z n, mem_nhdsWithin_of_mem_nhds ((D.cell_open z n).mem_nhds
      (D.cell_self z n)), n, fun a ha x hx => ?_⟩
    have h : x - z ∈ D.B n := by simpa using (D.B n).add_mem hx (show a - z ∈ D.B n from ha)
    exact (show f x = f z from hn h).trans (show f a = f z from hn ha).symm

theorem decompose (hf : Test f) :
    ∃ (n : ℤ) (s : Finset F), f = ∑ a ∈ s, f a • D.basic a n := by
  obtain ⟨n,hn⟩ := D.level hf
  obtain ⟨s,hs⟩ := exists_residues (B := D.B) (c := n)
    (show IsCompact (tsupport f) from hf.2) (D.opened n)
  refine ⟨n,s,?_⟩
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ tsupport f
  · obtain ⟨a, ha, he⟩ := hs.cover x hx
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [D.basic_apply, he, hn a (hs.unit a ha) x he]
    · intro b hb hne
      have h : x - b ∉ D.B n := fun h => hne (hs.uniq _ hb _ ha
        (by simpa using (D.B n).sub_mem he h))
      simp [D.basic_apply, h]
  · have hz : f x = 0 := Classical.byContradiction fun h => hx (subset_tsupport f h)
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases h : x - a ∈ D.B n
    · simp [← hn a (hs.unit a ha) x h, hz]
    · simp [D.basic_apply, h]

variable [T2Space F]

theorem basic_test (a : F) (n : ℤ) : Test (D.basic a n) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_,
    HasCompactSupport.intro (D.cell_compact a n) (fun _ h => indicator_of_notMem h _)⟩
  by_cases h : x ∈ D.cell a n
  · filter_upwards [(D.cell_open a n).mem_nhds h] with y hy
    rw [basic, indicator_of_mem hy, indicator_of_mem h]
  · filter_upwards [(D.cell_compact a n).isClosed.isOpen_compl.mem_nhds h] with y hy
    rw [basic, indicator_of_notMem hy, indicator_of_notMem h]

theorem test_iff :
    Test f ↔ ∃ (n : ℤ) (s : Finset F), f = ∑ a ∈ s, f a • D.basic a n := by
  refine ⟨D.decompose, ?_⟩
  rintro ⟨n,s,h⟩
  rw [h]
  exact Test.sum _ fun a _ => (D.basic_test a n).smul _

end Datum

end LFInfra.TateFourier
