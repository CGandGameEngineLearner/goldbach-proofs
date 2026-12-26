import Conjectures.TriangleLogSaving.On04.Reason
import Conjectures.TriangleLogSaving.On04.Depth

namespace ON04
open Finset OA07Frame OF02Frame OF05 OF04 OO02
open scoped Classical
noncomputable section

lemma equiv_key {t : Bool} {k : ℕ} (hk : 1 ≤ k) {e f : Item}
    (he : e ∈ items t) (hf : f ∈ items t) :
    changeable t k (pairSet e.1) (pairSet f.1) ↔ key t k e.2 = key t k f.2 := by
  by_cases a : k = 1
  · subst k
    exact classified le_rfl (fun _ => rfl) (depthOne t) he hf
  by_cases b : k = 2
  · subst k
    exact classified le_rfl (fun _ => rfl) (depthTwo t) he hf
  have eq : key t k = key t 3 := by funext x; simp [key,a,b]
  rw [eq]
  exact classified (by omega) (by omega) (depthThree t) he hf

end
end ON04
