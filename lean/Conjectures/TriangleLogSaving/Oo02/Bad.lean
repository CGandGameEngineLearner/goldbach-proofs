import Conjectures.TriangleLogSaving.Oo02.Basic
import Conjectures.TriangleLogSaving.Of04.Counter

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def certifyBad (t : Bool) (i : ℕ) (p : Pattern) (m : ℕ) :=
  correct t p m && (OO02.rows t i).all fun e => flat p e.1 || fits m e.1

theorem bad {t : Bool} {i : ℕ} {p : Pattern} {m : ℕ} (hp : p ∈ patterns)
    (hc : certifyBad t i p m = true) : ¬ works t (block t i) := by
  obtain ⟨hm,hall⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨w,v,hw,hv,hn,hs,hpair⟩ := OF04.from_mass hp hm
  have hrow : ∃ e ∈ I, RowsAgree e w v := by
    by_cases he : p.er ∈ I
    · exact ⟨p.er,he,hs⟩
    refine ⟨0,mem_range.mpr (by decide),?_⟩
    intro j hj
    have hI := (mem_erase.mp hj).2
    exact hs j (mem_erase.mpr ⟨fun h => he (h ▸ hI),hI⟩)
  obtain ⟨e,he,hagree⟩ := hrow
  intro hworks
  apply hn (hworks (R e) (mem_union_left _ (mem_image_of_mem R he)) w v hw hv ?_)
  intro C hC
  obtain ⟨hne,hmem⟩ := mem_erase.mp hC
  rcases mem_union.mp hmem with hold|hnew
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hold
    rw [linS,linS,readout,readout]
    exact hagree _ (mem_erase.mpr ⟨fun h => hne (congrArg R h),hj⟩)
  · unfold block at hnew
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hnew)
    have hgood := in_candidates (List.mem_filter.mp ha).1
    exact hpair a.1 (basic hgood) (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall _ ha))

end
end OO02
