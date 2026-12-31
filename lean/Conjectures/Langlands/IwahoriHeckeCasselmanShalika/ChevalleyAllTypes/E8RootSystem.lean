import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.ExceptionalRoots

namespace LanglandsGroups.ChevalleyAllTypes.Coords

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def e8Check (x : ℕ) := stats e8 56 126 x && e8.all (checkReflection e8 x)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_0 : ((e8.drop 0).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_1 : ((e8.drop 10).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_2 : ((e8.drop 20).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_3 : ((e8.drop 30).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_4 : ((e8.drop 40).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_5 : ((e8.drop 50).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_6 : ((e8.drop 60).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_7 : ((e8.drop 70).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_8 : ((e8.drop 80).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_9 : ((e8.drop 90).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_10 : ((e8.drop 100).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_11 : ((e8.drop 110).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_12 : ((e8.drop 120).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_13 : ((e8.drop 130).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_14 : ((e8.drop 140).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_15 : ((e8.drop 150).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_16 : ((e8.drop 160).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_17 : ((e8.drop 170).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_18 : ((e8.drop 180).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_19 : ((e8.drop 190).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_20 : ((e8.drop 200).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_21 : ((e8.drop 210).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_22 : ((e8.drop 220).take 10).all e8Check = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_block_23 : ((e8.drop 230).take 10).all e8Check = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem e8_geometry : e8.length = 240 ∧ e8.Nodup ∧
    e8.all (stats e8 56 126) = true ∧ closed e8 = true := by
  have rows : e8.all e8Check = true := by
    have eq : e8 =
        ((e8.drop 0).take 10) ++
        ((e8.drop 10).take 10) ++
        ((e8.drop 20).take 10) ++
        ((e8.drop 30).take 10) ++
        ((e8.drop 40).take 10) ++
        ((e8.drop 50).take 10) ++
        ((e8.drop 60).take 10) ++
        ((e8.drop 70).take 10) ++
        ((e8.drop 80).take 10) ++
        ((e8.drop 90).take 10) ++
        ((e8.drop 100).take 10) ++
        ((e8.drop 110).take 10) ++
        ((e8.drop 120).take 10) ++
        ((e8.drop 130).take 10) ++
        ((e8.drop 140).take 10) ++
        ((e8.drop 150).take 10) ++
        ((e8.drop 160).take 10) ++
        ((e8.drop 170).take 10) ++
        ((e8.drop 180).take 10) ++
        ((e8.drop 190).take 10) ++
        ((e8.drop 200).take 10) ++
        ((e8.drop 210).take 10) ++
        ((e8.drop 220).take 10) ++
        ((e8.drop 230).take 10) := by rfl
    rw [eq]
    simp only [List.all_append, e8_block_0,
      e8_block_1,
      e8_block_2,
      e8_block_3,
      e8_block_4,
      e8_block_5,
      e8_block_6,
      e8_block_7,
      e8_block_8,
      e8_block_9,
      e8_block_10,
      e8_block_11,
      e8_block_12,
      e8_block_13,
      e8_block_14,
      e8_block_15,
      e8_block_16,
      e8_block_17,
      e8_block_18,
      e8_block_19,
      e8_block_20,
      e8_block_21,
      e8_block_22,
      e8_block_23, Bool.and_self]
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact List.all_eq_true.mpr fun x hx =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows x hx)).1
  · exact List.all_eq_true.mpr fun x hx =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows x hx)).2

end LanglandsGroups.ChevalleyAllTypes.Coords
