import Conjectures.SampleCompression.NinePointVcTwo.Bridge

namespace NineVC

def ends4 : List ℕ :=
  [0xfee8fee8, 0xfde8fde8, 0xfbd8fbd8, 0x7f687f68, 0x77787778]

theorem n4x0 : Node true ends4 0xfbd8fbd8 := by
  exact last_node (by decide +kernel)

theorem n4x1 : Node true ends4 0xfde8fde8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n4x2 : Node true ends4 0x1bff1bff := by
  apply step 0 1 2 ![(0xfbd8fbd8, 0x4b092), (0xfbd8fbd8, 0x4b8a1), (0xfbd8fbd8, 0x49b0a), (0xfde8fde8, 0x4b98a), (0xfde8fde8, 0x4ba09), (0xfbd8fbd8, 0x4ba98), (0xfde8fde8, 0x49ab0), (0xfde8fde8, 0x4ab98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x0
    · exact n4x0
    · exact n4x0
    · exact n4x1
    · exact n4x1
    · exact n4x0
    · exact n4x1
    · exact n4x1

theorem n4x3 : Node true ends4 0xfee8fee8 := by
  exact last_node (by decide +kernel)

theorem n4x4 : Node true ends4 0x7f687f68 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n4x5 : Node true ends4 0x17ff17ff := by
  apply step 0 1 2 ![(0x7f687f68, 0x4b89a), (0x1bff1bff, 0x43029), (0x1bff1bff, 0x43128), (0x1bff1bff, 0x41302), (0x1bff1bff, 0x43218), (0x1bff1bff, 0x42301), (0x1bff1bff, 0x42310), (0xfee8fee8, 0x489ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x4
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x3

theorem n4x6 : Node true ends4 0x77787778 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n4x7 : Node true ends4 0x1efe1efe := by
  apply step 0 1 3 ![(0x77787778, 0x40123), (0x1bff1bff, 0x49b0a), (0x1bff1bff, 0x48b1a), (0x17ff17ff, 0x42103), (0x17ff17ff, 0x43298), (0x1bff1bff, 0x43092), (0x1bff1bff, 0x43182), (0x17ff17ff, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x6
    · exact n4x2
    · exact n4x2
    · exact n4x5
    · exact n4x5
    · exact n4x2
    · exact n4x2
    · exact n4x5

set_option maxHeartbeats 2000000 in
theorem n4x8 : Node true ends4 0x1fff1fff := by
  apply step 0 1 2 ![(0x1efe1efe, 0x43210), (0x1bff1bff, 0x43029), (0x1bff1bff, 0x43128), (0x17ff17ff, 0x43102), (0x17ff17ff, 0x42398), (0x1bff1bff, 0x42301), (0x1bff1bff, 0x42310), (0x17ff17ff, 0x42310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x7
    · exact n4x2
    · exact n4x2
    · exact n4x5
    · exact n4x5
    · exact n4x2
    · exact n4x2
    · exact n4x5

set_option maxHeartbeats 2000000 in
theorem n4x9 : Node true ends4 0x3dfd3dfd := by
  apply step 0 1 3 ![(0x1fff1fff, 0x49ba8), (0x1efe1efe, 0x409ba), (0x1fff1fff, 0x41283), (0x1fff1fff, 0x40b1a), (0x1fff1fff, 0x43892), (0x1fff1fff, 0x43029), (0x1efe1efe, 0x43128), (0x1fff1fff, 0x403a1)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x8
    · exact n4x7
    · exact n4x8
    · exact n4x8
    · exact n4x8
    · exact n4x8
    · exact n4x7
    · exact n4x8

set_option maxHeartbeats 2000000 in
theorem n4x10 : Node true ends4 0x3fff3fff := by
  apply step 0 1 2 ![(0x3dfd3dfd, 0x43218), (0x3dfd3dfd, 0x43210), (0x1bff1bff, 0x41382), (0x1bff1bff, 0x41302), (0x1bff1bff, 0x42381), (0x1bff1bff, 0x42301), (0x1fff1fff, 0x42138), (0x1fff1fff, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x9
    · exact n4x9
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x2
    · exact n4x8
    · exact n4x8

set_option maxHeartbeats 2000000 in
theorem n4x11 : Node true ends4 0xffffffff := by
  apply step 0 1 2 ![(0x3fff3fff, 0x4a983), (0x3fff3fff, 0x4a903), (0x3fff3fff, 0x4a183), (0x3fff3fff, 0x4a103), (0x3fff3fff, 0x42983), (0x3fff3fff, 0x42903), (0x3fff3fff, 0x42183), (0x3fff3fff, 0x42103)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n4x10
    · exact n4x10
    · exact n4x10
    · exact n4x10
    · exact n4x10
    · exact n4x10
    · exact n4x10
    · exact n4x10

theorem root4 : Node true ends4 0xffffffff := n4x11

end NineVC
