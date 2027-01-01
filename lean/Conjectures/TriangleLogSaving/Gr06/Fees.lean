import Conjectures.TriangleLogSaving.Gr06.Proto

-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Fees for the first four groups.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV

def idx (j : Fin 4) : Fin 7 := ⟨j.val,by omega⟩

private def pickTag (j : Fin 4) := (univ : Finset (Fin 10)).filter
  fun i => i.val < 3 ∨ i.val = j.val + 3

private lemma images (v : V) (j : Fin 4) :
    gs v (idx j) = univ.image (tag v) ∧ fs v (idx j) = (pickTag j).image (tag v) := by
  let r : Fin 10 := ⟨j.val,by omega⟩
  have he (x : Fin 10) : groupOf x = idx j ↔ x = r := by
    unfold r
    fin_cases x <;> simp [groupOf,idx,Fin.ext_iff] <;> omega
  have hx : extra v r = 0 := by unfold r; fin_cases j <;> rfl
  constructor
  · ext a
    simp [gs,towers,loc,he,hx]
  ext a
  simp [fs,chosen,loc,he,hx,sharp,pickTag, and_assoc, show r.val = j.val from rfl, and_comm]

private lemma tagInj {N : ℕ} {v : V} (h : RangeData N v) : Function.Injective (tag v) := by
  have := h.ds
  have := h.hh
  have := h.ss
  intro a b
  fin_cases a <;> fin_cases b <;> simp [tag] <;> omega

theorem fees {N : ℕ} {v : V} (h : RangeData N v) (j : Fin 4) :
   fs v (idx j) ⊆ gs v (idx j) ∧ gs v (idx j) = insert (-H v) (rest v) ∧
   (gs v (idx j)).card = 10 ∧ (fs v (idx j)).card = 4 ∧
   (∀ a ∈ gs v (idx j), |a| ≤ 30*(N:ℤ)) ∧
   (∀ a ∈ arms v, a ∈ fs v (idx j) ↔ a = D v j) := by
  obtain ⟨hg,hf⟩ := images v j
  rw [hg,hf,card_image_of_injective _ (tagInj h),card_image_of_injective _ (tagInj h)]
  refine ⟨image_mono _ (subset_univ _),?_,by simp,?_,?_,?_⟩
  · ext a
    simp [rest,arms,Fin.exists_fin_succ,tag,show D v 0 = 0 from rfl]
    tauto
  · fin_cases j <;> decide
  · intro a ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    have := h.ds
    have := h.hh
    have := h.ss
    fin_cases k <;> simp [tag, abs_le] <;> omega
  · intro a ha
    have := h.ds
    have := h.hh
    have := h.ss
    simp [arms,Fin.exists_fin_succ,show D v 0 = 0 from rfl] at ha
    fin_cases j <;> simp [pickTag,Fin.exists_fin_succ,tag,show D v 0 = 0 from rfl] <;> omega

end PairV
