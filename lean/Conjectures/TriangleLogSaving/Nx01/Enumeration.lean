import Conjectures.TriangleLogSaving.Nx01.Tape
import Conjectures.TriangleLogSaving.Nx01.Upper
import Conjectures.TriangleLogSaving.Nx01.Lower
import Conjectures.TriangleLogSaving.Nx01.Counts

namespace XFour
open Finset
open scoped Classical

def pair (a b : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 < a x) ∧ (∀ x ∈ D, 0 < b x) ∧
  (∀ i ∈ I, sc a (tapeRow i)^2 = sc b (tapeRow i)^2) ∧ ¬ ∀ x ∈ D, a x = b x

noncomputable def flip (a b : ℕ → ℝ) :=
  I.filter fun i => sc a (tapeRow i) ≠ sc b (tapeRow i)

noncomputable def sets :=
  I.powerset.filter fun F => ∃ a b, pair a b ∧ flip a b = F

noncomputable def count (k p : ℕ) :=
  (sets.filter fun F => F.card = k ∧ (F ∩ range 28).card = p).card

lemma actual (a b : ℕ → ℝ) :
    flip a b = I.filter (fun i => sc a (r i) ≠ sc b (r i)) := by
  apply filter_congr
  intro i hi
  rw [tapeOK i hi]

lemma complete : sets = catalog := by
  ext T
  constructor
  · intro h
    obtain ⟨_,a,b,⟨ha,hb,eq,ne⟩,rfl⟩ := mem_filter.mp h
    rw [actual]
    refine insideTable a b ha hb ?_ ne
    intro i hi
    rw [← tapeOK i hi]
    exact eq i hi
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,pa,pb,ag,diff,fl⟩ := fromTable n (mem_range.mp hn)
    refine mem_filter.mpr ⟨mem_powerset.mpr (fl ▸ filter_subset ..),a,b,
      ⟨pa,pb,?_,diff⟩,(actual a b).trans fl⟩
    intro i hi
    rw [tapeOK i hi]
    exact ag i hi

lemma solution : sets.card = 1473 ∧ count 2 0 = 267 ∧ count 3 3 = 319 ∧
    count 3 2 = 823 ∧ count 3 0 = 64 := by
  unfold count
  rw [complete]
  exact sizes

end XFour
