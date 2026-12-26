import Conjectures.TriangleLogSaving.Pa05.Meet.Base
import Conjectures.TriangleLogSaving.Pa05.Dim.Import
import Conjectures.TriangleLogSaving.Pa05.Dim.Signal

/- SPDX-License-Identifier: Apache-2.0
   Map both signal spaces and their intersection using the same
   injective readout map. Label pairs by the 42 distinct OU02 rows. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

theorem signal_meet_rank (k l : ℕ) :
    Module.finrank ℝ (signal (insert (fix k) M) ⊓ signal (insert (fix l) M) : Submodule ℝ W)
      = commonDim k l := by
  have h := (Submodule.equivMapOfInjective readings readings_inj
    (signal (insert (fix k) M) ⊓ signal (insert (fix l) M) : Submodule ℝ W)).finrank_eq
  rw [Submodule.map_inf readings readings_inj, readings_map, readings_map] at h
  exact h

def repairPair (p : ℕ × ℕ) := (fix p.1, fix p.2)

set_option maxRecDepth 8192 in
theorem repair_pair_labels :
    ((OU02.fixes ×ˢ OU02.fixes).filter fun p => p.1 ≠ p.2) = distinctIds.image repairPair := by
  ext ⟨C,U⟩
  rw [fixed_enum,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hc,hu⟩,ne⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨(k,l),mem_filter.mpr ⟨mem_product.mpr ⟨hk,hl⟩,fun h => ne (congrArg fix h)⟩,rfl⟩
  · intro mem
    obtain ⟨⟨k,l⟩,hp,eq⟩ := mem_image.mp mem
    obtain ⟨hs,ne⟩ := mem_filter.mp hp
    obtain ⟨hk,hl⟩ := mem_product.mp hs
    change (fix k,fix l) = (C,U) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨mem_image_of_mem _ hk,mem_image_of_mem _ hl⟩,fun h => ne (fix_inj hk hl h)⟩

end CollisionSpan
