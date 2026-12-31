import Conjectures.TriangleLogSaving.Lp08.Seats
import Conjectures.TriangleLogSaving.Lp08.Switch
import Conjectures.TriangleLogSaving.Lp08.Table

namespace LP08


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem complementary {a : Window} {S T : Switches}
    (ha : Accurate a) (hc : Compatible bag S T)
    (hf : Passed a bag table seats 0 15015) :
    vector S T 46605 = Finset.univ \ vector S T 381763200 := by
  have h1 := decode_seat ha hc hf (s := 1560) (p := (46605,34))
    (by decide) (by decide) (by decide +kernel)
  have h2 := decode_seat ha hc hf (s := 6825) (p := (381763200,4061))
    (by decide) (by decide) (by decide +kernel)
  have e1 : vector S T 46605 = decode 34 := h1.2.2
  have e2 : vector S T 381763200 = decode 4061 := h2.2.2
  rw [e1,e2]
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem finish {a : Window} {S T : Switches}
    (ha : Accurate a) (hc : Compatible bag S T)
    (hf : Passed a bag table seats 0 15015)
    (hs : countOK seats populated = true) :
    let F := LP01.I.image (vector S T)
    F.card = 3117 ∧ ∅ ∈ F ∧ (∀ w ∈ F, w.card ≤ 10) ∧ (∃ w ∈ F, w.card = 10) ∧
    (∀ t : Word, ∃ w ∈ F, ∃ c ∈ F, t = (w \ c) ∪ (c \ w)) ∧
    vector S T 46605 = Finset.univ \ vector S T 381763200 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := spectrum ha hc hf table_ok hs (by decide +kernel) (by decide +kernel)
  exact ⟨h1,h2,h3,h4,h5,complementary ha hc hf⟩

end LP08
