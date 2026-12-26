import Conjectures.TriangleLogSaving.Pb06.Master
import Conjectures.TriangleLogSaving.Pb06.Filter

namespace F.Cup.PB06
open Finset

theorem misses_anti {S T : Finset ℕ} (hst : S ⊆ T) : misses T ⊆ misses S := by
  intro t ht
  obtain ⟨hb,hlt⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hb, lt_of_le_of_lt (card_le_card (filter_subset_filter _ hst)) hlt⟩

def essential := masterIx \ ({4,2,8,9} : Finset ℕ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem essential_misses : misses essential = ∅ := by decide +kernel

theorem essential_subset {i j : ℕ}
    (hi : i ∈ ({4,2,8,9} : Finset ℕ)) (hj : j ∈ ({4,2,8,9} : Finset ℕ)) :
    essential ⊆ (masterIx.erase i).erase j := by
  intro k hk
  obtain ⟨hm,hne⟩ := mem_sdiff.mp hk
  exact mem_erase.mpr ⟨fun e => hne (e.symm ▸ hj), mem_erase.mpr ⟨fun e => hne (e.symm ▸ hi),hm⟩⟩

theorem erase_misses_empty {i j : ℕ}
    (hi : i ∈ ({4,2,8,9} : Finset ℕ)) (hj : j ∈ ({4,2,8,9} : Finset ℕ)) :
    misses ((masterIx.erase i).erase j) = ∅ := by
  exact subset_empty.mp (essential_misses ▸ misses_anti (essential_subset hi hj))

theorem trial_misses_empty {i j a : ℕ}
    (hi : i ∈ ({4,2,8,9} : Finset ℕ)) (hj : j ∈ ({4,2,8,9} : Finset ℕ)) :
    misses (trial i j a) = ∅ := by
  have hs : (masterIx.erase i).erase j ⊆ trial i j a := subset_insert _ _
  exact subset_empty.mp (erase_misses_empty hi hj ▸ misses_anti hs)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem misses_1856_2297 : misses (trial 1856 2297 1848) = {678} := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem misses_3090_4 : misses (trial 3090 4 2639) = {725} := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem misses_3090_2 : misses (trial 3090 2 2639) = {725} := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem misses_3090_8 : misses (trial 3090 8 2639) = {725} := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
private theorem refill_630 :
    ∀ a ∈ ({30,44,440,442} : Finset ℕ), misses (insert a (essential.erase 630)) = ∅ := by
  decide +kernel

theorem exclude_630_tail : ∀ j ∈ ({4,2,8,9} : Finset ℕ), ∀ a ∈ ({30,44,440,442} : Finset ℕ),
    (misses (trial 630 j a)).card ≠ 1 := by
  intro j hj a ha
  have hs : insert a (essential.erase 630) ⊆ trial 630 j a := by
    apply insert_subset_insert
    intro k hk
    obtain ⟨h630,hk⟩ := mem_erase.mp hk
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hk
    exact mem_erase.mpr ⟨fun e => hne (e.symm ▸ hj), mem_erase.mpr ⟨h630,hm⟩⟩
  have he : misses (trial 630 j a) = ∅ := subset_empty.mp (refill_630 a ha ▸ misses_anti hs)
  rw [he,card_empty]
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem exclude_630_441 : ∀ a ∈ ({665,667} : Finset ℕ),
    (misses (trial 630 441 a)).card ≠ 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem exclude_43_441 : (misses (trial 43 441 443)).card ≠ 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem misses_1856_2297_1852 : misses (trial 1856 2297 1852) = {640,675,678} := by decide +kernel

theorem exclude_1856_2297 : (misses (trial 1856 2297 1852)).card ≠ 1 := by
  rw [misses_1856_2297_1852]
  decide

end F.Cup.PB06
