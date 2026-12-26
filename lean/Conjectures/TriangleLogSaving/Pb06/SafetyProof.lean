import Conjectures.TriangleLogSaving.Pb06.SafetyGraph
import Conjectures.TriangleLogSaving.Pb06.SafetyLeft
import Conjectures.TriangleLogSaving.Pb06.SafetyMinor

/- Adapted from the-little-bee's Apache-2.0 Ow01 proof, commit 5d8301ba4,
lean/Conjectures/TriangleLogSaving/Ow01.lean and Ow01/{Frame,Triangles,Minors}.lean
in https://github.com/CGandGameEngineLearner/goldbach-proofs.
Changes for Pb06: a common 171-row inverse and a parametric certificate for
183 rows, with new graph, relation and minor checks for each of four families. -/

namespace PBGuard
open Finset

theorem certificate (t g u : ℕ) (pk : ℕ → ℕ)
    (hT : ∀ i < 171, ouRM t i = ouRM tbl0 i)
    (hG : ouGraphCheck t g = true) (hN : ouNoFour g = true)
    (hI : ouIndexOK t u = true)
    (hKT : ∀ r < 4, ouKT t pk r = true)
    (hL : ouLowProp pk)
    (hF : allTriples g (ouFF pk) = true) : Outcome t := by
  refine ⟨ouFree hG hN, ?_⟩
  intro C hC w v hw hv hm x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hC
  let m := fun y => w y + v y
  let d := fun y => w y - v y
  obtain ⟨a,b,c,hab,hbc,hc,ht,hcover⟩ := ouCover hG hN (ouFF pk) hF m
    (fun y hy => add_pos (hw y hy) (hv y hy))
  have hsup (i : ℕ) (hi : i < 183) (ha : i ≠ a) (hb : i ≠ b) (hc' : i ≠ c)
      (he' : i ≠ e) : ouLin (ouRow t i) d = 0 := by
    have hne : ouRow t i ≠ ouRow t e := fun h => he' (ouInj hI i e hi (mem_range.mp he) h)
    refine ouDiff _ _ _ (hm (ouRow t i) (mem_erase.mpr ⟨hne,mem_image_of_mem _ (mem_range.mpr hi)⟩)) ?_
    intro h
    rcases hcover i hi h with h|h|h
    · exact ha h
    · exact hb h
    · exact hc' h
  have hzero := ouK_sound hL a b c hab hbc hc ht e (fun i => ouLin (ouRow t i) d) hsup
    (ouK_real t pk hKT d)
  exact sub_eq_zero.mp (sharedFull t hT d (fun i hi => hzero i (by omega)) x hx)

end PBGuard
