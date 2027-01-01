import Mathlib
import Conjectures.SampleCompression.MissingWordDefect.Faces

namespace GapFaces

open Finset

private abbrev fiveSites : Finset (Fin 5) := univ

/-- Bit i records inclusion of the site i. -/
private def fiveRow (n : ℕ) : Finset (Fin 5) :=
  fiveSites.filter fun i => n.testBit i.val

private def fiveFamily : Finset (Finset (Fin 5)) :=
  fiveSites.powerset \ ({2, 3, 8, 12, 14, 17, 18, 25} : Finset ℕ).image fiveRow

/-- The upper levels by weight, with two exchanges at level 3 and one at level 5. -/
private def fiveLevel : ℕ → Finset (Finset (Fin 5))
  | 0 => ∅
  | 1 => {fiveSites}
  | 2 => fiveSites.powerset.filter fun t => 4 ≤ t.card
  | 3 => (fiveSites.powerset.filter fun t =>
      3 ≤ t.card ∧ t ≠ fiveRow 14 ∧ t ≠ fiveRow 25) ∪ {fiveRow 6, fiveRow 9}
  | 4 => fiveSites.powerset.filter fun t => 2 ≤ t.card
  | 5 => fiveSites.powerset.erase (fiveRow 2)
  | _ => fiveSites.powerset

private theorem fiveFlags (k : ℕ) :
    MaximalSize fiveSites k (fiveLevel k) ∧ fiveLevel k ⊆ fiveLevel (k+1) := by
  by_cases hk : k ≤ 5
  · interval_cases k <;> unfold MaximalSize Low <;> decide +kernel
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
  rw [Nat.add_comm 6 j]
  have bound (T : Finset (Fin 5)) : T.card < j + 6 := by
    have h := card_le_univ T
    simp at h
    omega
  have eq : small fiveSites (j + 6) = fiveSites.powerset := by
    exact filter_true_of_mem fun T _ => bound T
  exact ⟨⟨⟨Subset.rfl, fun T _ e => ((bound T).ne e).elim⟩, by rw [eq]; rfl⟩, Subset.rfl⟩

private theorem fiveSharp : Sharp fiveSites 4 fiveFamily := by
  unfold Sharp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem fiveBad : Bad fiveSites 4 fiveFamily ∅ := by
  unfold Bad
  decide +kernel

theorem five_seed : ∃ H h L, Seed (Finset.univ : Finset (Fin 5)) 3 H h L := by
  refine ⟨fiveFamily, ∅, fiveLevel, fiveSharp, ?_, ?_, fiveBad,
    ⟨fun k => (fiveFlags k).1, fun k => (fiveFlags k).2⟩, ?_, ?_, ?_⟩ <;>
    decide +kernel

end GapFaces

namespace GapFaces

open Finset

section
variable {X Y : Type*} (f : X ↪ Y)

/-- Rename every positive site of one binary word. -/
abbrev mapRows : Finset X ↪ Finset Y := (mapEmbedding f).toEmbedding

private theorem mapPower (U : Finset X) :
    (U.map f).powerset = U.powerset.map (mapRows f) := by
  ext T
  rw [mem_powerset, subset_map_iff, mem_map]
  simp only [mem_powerset]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private theorem mapSmall (U : Finset X) (k : ℕ) :
    small (U.map f) k = (small U k).map (mapRows f) := by
  unfold small
  rw [mapPower, filter_map]
  apply congrArg (Finset.map (mapRows f))
  ext T
  simp only [mem_filter, Function.comp_apply]
  change (_ ∧ (T.map f).card < k) ↔ _
  rw [card_map]

variable [DecidableEq X] [DecidableEq Y] {k d : ℕ}
  {U h : Finset X} {H : Finset (Finset X)} {L : ℕ → Finset (Finset X)}

private theorem mapGaps (A : Finset (Finset X)) (T : Finset X) :
    gaps (A.map (mapRows f)) (T.map f) = (gaps A T).map (mapRows f) := by
  unfold gaps
  rw [mapPower, Finset.map_sdiff]
  congr 1
  rw [map_eq_image (mapRows f) A, map_eq_image (mapRows f), image_image, image_image]
  apply image_congr
  intro v _
  exact (Finset.map_inter (f := f) T v).symm

private theorem mapSharp (s : Sharp U k H) :
    Sharp (U.map f) k (H.map (mapRows f)) := by
  refine ⟨by rw [mapPower]; exact map_subset_map.mpr s.1, ?_, ?_, ?_⟩
  · intro S sub n
    obtain ⟨T, t, rfl⟩ := subset_map_iff.mp sub
    rw [card_map] at n
    rw [mapGaps, s.2.1 T t n, map_empty]
  · intro S sub n
    obtain ⟨T, t, rfl⟩ := subset_map_iff.mp sub
    rw [card_map] at n
    rw [mapGaps, card_map, s.2.2.1 T t n]
  · intro b sub hn
    obtain ⟨a, ha, rfl⟩ := subset_map_iff.mp sub
    obtain ⟨T, t, n, g⟩ := s.2.2.2 a ha (fun m => hn (mem_map_of_mem (mapRows f) m))
    refine ⟨T.map f, map_subset_map.mpr t, by rw [card_map, n], ?_⟩
    rw [← Finset.map_inter, mapGaps]
    exact mem_map_of_mem (mapRows f) g

private theorem mapBad (b : Bad U k H h) :
    Bad (U.map f) k (H.map (mapRows f)) (h.map f) := by
  intro J sub n
  obtain ⟨I, i, rfl⟩ := subset_map_iff.mp sub
  rw [card_map] at n
  obtain ⟨z, az, bz, w, gw, e⟩ := b I i n
  refine ⟨f z, mem_map_of_mem f az, mt (mem_map' f).mp bz, w.map f, ?_, ?_⟩
  · rw [← map_insert, mapGaps]
    exact mem_map_of_mem (mapRows f) gw
  · rwa [mem_map' f, mem_map' f]

private theorem mapMaximalSize (s : MaximalSize U k H) :
    MaximalSize (U.map f) k (H.map (mapRows f)) := by
  refine ⟨⟨by rw [mapPower]; exact map_subset_map.mpr s.1.1, ?_⟩, ?_⟩
  · intro S sub n
    obtain ⟨T, t, rfl⟩ := subset_map_iff.mp sub
    rw [card_map] at n
    rw [mapGaps, map_nonempty]
    exact s.1.2 T t n
  · rw [mapSmall, card_map, card_map, s.2]

/-- Relabeling sites preserves the gap obstruction and the whole nested flag. -/
theorem Seed.map (s : Seed U d H h L) :
    Seed (U.map f) d (H.map (mapRows f)) (h.map f) (fun k => (L k).map (mapRows f)) := by
  obtain ⟨sh, n, row, bad, flag, lo, hi, out⟩ := s
  refine ⟨mapSharp f sh, ?_, mem_map_of_mem (mapRows f) row, mapBad f bad,
    ⟨fun k => mapMaximalSize f (flag.1 k), fun k => map_subset_map.mpr (flag.2 k)⟩,
    map_subset_map.mpr lo, map_subset_map.mpr hi, mt (mem_map' (mapRows f)).mp out⟩
  rw [mapSmall, card_map, card_map, n]

end

theorem five_on {X : Type} [DecidableEq X] (U : Finset X) (hu : U.card = 5) :
    ∃ H h L, Seed U 3 H h L := by
  let e : Fin 5 ≃ ↥U := (Finset.equivFinOfCardEq hu).symm
  let f : Fin 5 ↪ X := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have sites : univ.map f = U := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    · simp [hu]
  obtain ⟨H, h, L, s⟩ := five_seed
  have moved := s.map f
  rw [sites] at moved
  exact ⟨_, _, _, moved⟩

end GapFaces
