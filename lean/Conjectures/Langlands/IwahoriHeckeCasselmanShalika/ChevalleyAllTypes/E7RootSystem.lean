import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.ExceptionalRoots

namespace LanglandsGroups.ChevalleyAllTypes.Coords

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def e7Check (x : ℕ) := stats e7 32 60 x && e7.all (checkReflection e7 x)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_0 : ((e7.drop 0).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_1 : ((e7.drop 14).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_2 : ((e7.drop 28).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_3 : ((e7.drop 42).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_4 : ((e7.drop 56).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_5 : ((e7.drop 70).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_6 : ((e7.drop 84).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_7 : ((e7.drop 98).take 14).all e7Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_block_8 : ((e7.drop 112).take 14).all e7Check = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e7_geometry : e7.length = 126 ∧ e7.Nodup ∧
    e7.all (stats e7 32 60) = true ∧ closed e7 = true := by
  have rows : e7.all e7Check = true := by
    have eq : e7 =
        ((e7.drop 0).take 14) ++
        ((e7.drop 14).take 14) ++
        ((e7.drop 28).take 14) ++
        ((e7.drop 42).take 14) ++
        ((e7.drop 56).take 14) ++
        ((e7.drop 70).take 14) ++
        ((e7.drop 84).take 14) ++
        ((e7.drop 98).take 14) ++
        ((e7.drop 112).take 14) := by rfl
    rw [eq]
    simp only [List.all_append, e7_block_0,
      e7_block_1,
      e7_block_2,
      e7_block_3,
      e7_block_4,
      e7_block_5,
      e7_block_6,
      e7_block_7,
      e7_block_8, Bool.and_self]
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact List.all_eq_true.mpr fun x hx =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows x hx)).1
  · exact List.all_eq_true.mpr fun x hx =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows x hx)).2

end LanglandsGroups.ChevalleyAllTypes.Coords
