import Conjectures.TriangleLogSaving.Pb04.SwClean

/- The positive criterion of Pb05 covers all eleven deletions outside
   the four final rows whenever a replacement meets the probes. -/
namespace F.Switch
open Finset Cup Cup.PB06
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem increase {A G : Finset (Finset ℕ)} (h : safe pos A) (sub : A ⊆ G)
    (hne : A.Nonempty) : safe pos G := by
  intro C hc f g hf hg hh
  by_cases hca : C ∈ A
  · apply h _ hca _ _ hf hg
    intro U hu
    exact hh U (mem_erase.mpr ⟨(mem_erase.mp hu).1,sub (mem_erase.mp hu).2⟩)
  obtain ⟨Y,hy⟩ := hne
  apply h Y hy _ _ hf hg
  intro U hu
  have he := (mem_erase.mp hu).2
  exact hh U (mem_erase.mpr ⟨fun e => hca (e ▸ he),sub he⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem bridge (i x : ℕ) :
    x ∈ r i ↔ x ∈ range 171 ∧ ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
  rw [← old_eq, old, mem_filter]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem restored : inserted = owH₀ := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem base_eq : (range 169).image ouRow = B := PB5.baseRows r bridge

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem master_eq : (range 184).image ouRow = M0 ∪ fixedThree := by
  rw [PB5.owRows184,PB5.owRows r bridge,M0,restored]
  rfl

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 32768 in
theorem testHead : ∀ i ∈ frontIds, i ≠ 2672 →
    PB5.keyRows ⊆ (masterIx.erase i).image normRow ∧
    2 ≤ ((masterIx.erase i).image normRow ∩ PB5.choiceRows).card := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem oldSafe {i : ℕ} (hi : i ∈ frontIds) (hne : i ≠ 2672) : safe pos (older i) := by
  have hsub : (range 169).image ouRow ∪ (masterIx.erase i).image normRow ⊆ (range 184).image ouRow := by
    rw [master_eq,base_eq]
    exact subOld _
  have h := (PB5.criterion _ hsub).mpr (testHead i hi hne)
  rw [base_eq] at h
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem someRow (i : ℕ) : (older i).Nonempty :=
  ⟨r 0,mem_union_left _ (mem_image_of_mem r (show 0 ∈ I \ L by decide +kernel))⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem fullSafe : safe pos (M0 ∪ fixedThree) :=
  increase (oldSafe (i := 630) (by decide +kernel) (by decide)) (subOld 630) (someRow 630)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem first {p : Move} (hp : p ∈ winners) (hi : p.1 ∈ frontIds) : safe pos (B ∪ F.Switch.realize p) := by
  rw [layout]
  have hv : ∀ q ∈ winners, q.1 ≠ 2672 := by decide +kernel
  exact increase (oldSafe hi (hv p hp)) (subset_insert _ _) (someRow _)

end F.Switch
