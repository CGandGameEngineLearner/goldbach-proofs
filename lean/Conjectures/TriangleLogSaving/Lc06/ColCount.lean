import Conjectures.TriangleLogSaving.Lc06.ColCheck
import Conjectures.TriangleLogSaving.Lc06.LQuick
import Mathlib.Data.Finset.Prod

namespace LC06
open Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem full_raw : full = (List.range' 0 570).map rawPoint := by
  rfl

theorem unpack_mem (i : ℕ) : unpack i ∈ U := by
  apply List.mem_toFinset.mpr
  rw [full_raw]
  exact List.mem_map.mpr ⟨i % 570,
    List.mem_range'.mpr ⟨i % 570, Nat.mod_lt _ (by decide), by simp⟩, rfl⟩

def gap (z : ℕ × ℕ) : ℕ := (z.2 + k - z.1) % k

theorem packed_mem (w : ℕ) (h : 0 < packedGap w) : packedGap w ∈ U.offDiag.image gap := by
  let x := unpack (w % 1024)
  let y := unpack ((w >>> 10) % 1024)
  have he : packedGap w = gap (x,y) := by rfl
  rw [he] at h ⊢
  refine mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨unpack_mem _, unpack_mem _, ?_⟩, rfl⟩
  change x ≠ y
  intro e
  change 0 < (y + k - x) % k at h
  rw [e, Nat.add_sub_cancel_left, Nat.mod_self] at h
  exact Nat.lt_irrefl _ h

theorem gap_flip {x y : ℕ} (hx : x < k) (hy : y < k) (hxy : x ≠ y) :
    gap (y,x) = k - gap (x,y) := by
  unfold gap
  change x < 3486784401 at hx
  change y < 3486784401 at hy
  change (x+3486784401-y) % 3486784401 = 3486784401 - (y+3486784401-x) % 3486784401
  omega

theorem off_diag_card : U.offDiag.card = 324330 := by
  have hU : U.card = 570 := by
    rw [U,List.toFinset_card_of_nodup full_nd]
    rw [full_raw,List.length_map,List.length_range']
  rw [offDiag_card, hU]

theorem gaps_card (hr : Segment 0 1743392200 162159) :
    324318 ≤ (U.offDiag.image gap).card := by
  let S := U.offDiag.image gap
  let T := S.filter fun d => 0 < d ∧ d ≤ 1743392200
  have ht : 162159 ≤ T.card := hr.2 S packed_mem
  let f := fun d : ℕ => k - d
  have hfi : Set.InjOn f T := by
    intro x hx y hy hf
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    change 3486784401 - x = 3486784401 - y at hf
    omega
  have hd : Disjoint T (T.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    have ex := (mem_filter.mp hx).2.2
    have ey := (mem_filter.mp hy').2.2
    change 3486784401 - y ≤ 1743392200 at ex
    omega
  have hc : T ∪ T.image f ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_filter.mp hx).1
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_filter.mp hd').1
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    exact mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨hy,hx,Ne.symm hn⟩,
      gap_flip (U_lt _ hx) (U_lt _ hy) hn⟩
  have h := card_le_card hc
  rw [card_union_of_disjoint hd, card_image_iff.mpr hfi] at h
  exact (Nat.add_le_add ht ht).trans h

end LC06
