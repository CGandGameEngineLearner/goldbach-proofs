import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.IndexCheck
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RollTwo

namespace OA09Search

def base17 : Out := (0,210777787439802136988442319813244900240489872273751969997910830941849700532224,43207693822153082336725454153256200417837056)

def others : List ℕ := tailOwners.tail

def subprobe (u : Out) : Bool :=
  (memo2Key (6-u.1)).all (fun v => fastKnown (merge base17 (merge u v)))

set_option maxRecDepth 16384 in
theorem combineProbe (h : out27.all subprobe = true) : probe base17 = true := by
  apply fastProbe_ok
  change (sums (out27 :: others.map per) 6).all
    (fun v => fastKnown (merge base17 v)) = true
  rw [sums]
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
  have hx := List.all_eq_true.mp h u hu
  unfold subprobe at hx
  rw [memo2_eq] at hx
  split at hz
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact List.all_eq_true.mp hx v hv
  · exact (List.not_mem_nil hz).elim

end OA09Search
