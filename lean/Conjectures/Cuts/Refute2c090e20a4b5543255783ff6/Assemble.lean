import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Plan
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Zone17
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Zone27

open OA09Flags
namespace OA09Search

open OA09Fix

def hasChoice (r : Table) (p : ℕ) : Prop :=
  ∃ u ∈ per p, View book info r p (mov p) u

lemma choice_at {r : Table} (h : Laws r) (g : ∀ i ∈ I, grade (r i) = grade (KAO.r i))
    {p : ℕ} {u : Board} (hP : p ∈ P) (hr : ready book info p u)
    (e : runBoard p u = per p) : hasChoice r p := by
  unfold hasChoice
  rw [← e]
  exact runBoard_ok h hP g hr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
theorem choices {r : Table} (h : Laws r) (g : ∀ i ∈ I, grade (r i) = grade (KAO.r i)) :
    ∀ p ∈ P, hasChoice r p := by
  intro p hp
  have ht : p < 28 := Finset.mem_range.mp hp
  have e : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact choice_at h g hp ready0 run0
  · exact choice_at h g hp ready1 run1
  · exact choice_at h g hp ready2 run2
  · exact choice_at h g hp ready3 run3
  · exact choice_at h g hp ready4 run4
  · exact choice_at h g hp ready5 run5
  · exact choice_at h g hp ready6 run6
  · exact choice_at h g hp ready7 run7
  · exact choice_at h g hp ready8 run8
  · exact choice_at h g hp ready9 run9
  · exact choice_at h g hp ready10 run10
  · exact choice_at h g hp ready11 run11
  · exact choice_at h g hp ready12 run12
  · exact choice_at h g hp ready13 run13
  · exact choice_at h g hp ready14 run14
  · exact choice_at h g hp ready15 run15
  · exact choice_at h g hp ready16 run16
  · exact choice_at h g hp ready17 run17
  · exact choice_at h g hp ready18 run18
  · exact choice_at h g hp ready19 run19
  · exact choice_at h g hp ready20 run20
  · exact choice_at h g hp ready21 run21
  · exact choice_at h g hp ready22 run22
  · exact choice_at h g hp ready23 run23
  · exact choice_at h g hp ready24 run24
  · exact choice_at h g hp ready25 run25
  · exact choice_at h g hp ready26 run26
  · exact choice_at h g hp ready27 run27

end OA09Search
