import Conjectures.SampleCompression.NinePointVcTwo.Bridge

namespace NineVC

def ends5 : List ℕ :=
  [0xac20fee8, 0xfbd8d840, 0xd840fee8, 0xfbd0b888, 0xfee8e088, 0xfbd8e088, 0xbb88f1d0, 0xfec8e0a8, 0xfdc8e0a8, 0xfde8c0a8, 0xfde8a0c8, 0xfbd8a0c8, 0xfbd880d8, 0xfbd840d8, 0xfea8c0e8, 0xfee880e8, 0xfde820e8, 0xfbd81350, 0xe2c0fea8, 0x3a08fbd8, 0xfbd8e240, 0x2e20fee8, 0xfec8a2e0, 0xfe88e2e0, 0xddc0f8a8, 0xe840fde8, 0x7110fbd8, 0x7210fbd8, 0x1b10fbd8, 0xd810fbd8, 0x5310fbd8, 0xfde8e440, 0xfde8c580, 0x3a10fbd8, 0xfee8e880, 0xfbd0a8c8, 0xfbd808d8, 0xfdc0a8e8, 0xfde84d08, 0xcac8fb50, 0xfbd08ac8, 0xfbc8a098, 0xfbd82098, 0xfaa80ce8, 0x1d087f68, 0x71207f68, 0xe48fea8, 0x74107778, 0x77782270, 0xfde04548, 0xfce8a980, 0x77782038, 0x3a287f40, 0xe287f48, 0x51607f48, 0x7f684068, 0x77784068, 0x77704078, 0x11607f68, 0xfbd80118, 0xfde80128, 0xfce801a8, 0xfee80228, 0x7f682260, 0xf1503398, 0x75703708, 0x5e48eca0, 0x77786008, 0x7f486028, 0xe8e801e8, 0x77780248, 0x5386248]

theorem n5x0 : Node false ends5 0xfde04548 := by
  exact last_node (by decide +kernel)

theorem n5x1 : Node false ends5 0xfbd0b888 := by
  exact last_node (by decide +kernel)

theorem n5x2 : Node false ends5 0x1d087f68 := by
  exact last_node (by decide +kernel)

theorem n5x3 : Node false ends5 0xfde84d08 := by
  exact last_node (by decide +kernel)

theorem n5x4 : Node false ends5 0xddc0f8a8 := by
  exact last_node (by decide +kernel)

theorem n5x5 : Node false ends5 0xbb88f1d0 := by
  exact last_node (by decide +kernel)

theorem n5x6 : Node false ends5 0xfbd8e088 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x7 : Node false ends5 0x12dc5fd := by
  apply step 0 1 4 ![(0xbb88f1d0, 0x4b18a), (0xfde04548, 0x8cab9), (0xfbd8e088, 0xa9b0c), (0xfbd0b888, 0x9abc8), (0xddc0f8a8, 0x2b1c8), (0xfbd0b888, 0x1cba8), (0x1d087f68, 0x3c0a9), (0xfde84d08, 0xc81b2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x5
    · exact n5x0
    · exact n5x6
    · exact n5x1
    · exact n5x4
    · exact n5x1
    · exact n5x2
    · exact n5x3

theorem n5x8 : Node false ends5 0xfbd880d8 := by
  exact last_node (by decide +kernel)

theorem n5x9 : Node false ends5 0xfbc8a098 := by
  exact last_node (by decide +kernel)

theorem n5x10 : Node false ends5 0xfde8c0a8 := by
  exact last_node (by decide +kernel)

theorem n5x11 : Node false ends5 0xfbd840d8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x12 : Node false ends5 0x13d8ddd := by
  apply step 0 2 4 ![(0xfbd840d8, 0x10b4a), (0x12dc5fd, 0x39a4), (0xbb88f1d0, 0xcab01), (0xddc0f8a8, 0xcab89), (0xfbd880d8, 0xb2c10), (0xfbd880d8, 0xc1b8a), (0xfbc8a098, 0xa8b1c), (0xfde8c0a8, 0xc1ba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x11
    · exact n5x7
    · exact n5x5
    · exact n5x4
    · exact n5x8
    · exact n5x8
    · exact n5x9
    · exact n5x10

theorem n5x13 : Node false ends5 0x74107778 := by
  exact last_node (by decide +kernel)

theorem n5x14 : Node false ends5 0x7210fbd8 := by
  exact last_node (by decide +kernel)

theorem n5x15 : Node false ends5 0xd840fee8 := by
  exact last_node (by decide +kernel)

theorem n5x16 : Node false ends5 0x71207f68 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x17 : Node false ends5 0x11b95bf := by
  apply step 1 2 3 ![(0x71207f68, 0xcb9a), (0xfbd840d8, 0xc2983), (0x13d8ddd, 0x14283), (0x74107778, 0x4a903), (0x12dc5fd, 0x340a1), (0x7210fbd8, 0x4b920), (0xddc0f8a8, 0xcab9), (0xd840fee8, 0x1cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x16
    · exact n5x11
    · exact n5x12
    · exact n5x13
    · exact n5x7
    · exact n5x14
    · exact n5x4
    · exact n5x15

theorem n5x18 : Node false ends5 0xfbd808d8 := by
  exact last_node (by decide +kernel)

theorem n5x19 : Node false ends5 0x77782270 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x20 : Node false ends5 0x7bacf := by
  apply step 0 1 2 ![(0x11b95bf, 0x48923), (0xfbd808d8, 0xc2b10), (0x71207f68, 0x40b29), (0x7210fbd8, 0x39c8a), (0xfbd808d8, 0xa9bc0), (0x77782270, 0xc1a38), (0xfbd840d8, 0xc0a93), (0xfbd8e088, 0xc9ab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x17
    · exact n5x18
    · exact n5x16
    · exact n5x14
    · exact n5x18
    · exact n5x19
    · exact n5x11
    · exact n5x6

theorem n5x21 : Node false ends5 0xfbd80118 := by
  exact last_node (by decide +kernel)

theorem n5x22 : Node false ends5 0x3a287f40 := by
  exact last_node (by decide +kernel)

theorem n5x23 : Node false ends5 0x77782038 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x24 : Node false ends5 0x12cf1e4 := by
  apply step 0 1 4 ![(0x77782038, 0x2cb98), (0x77782270, 0xb1842), (0xfbd808d8, 0xb4298), (0x11b95bf, 0x3014a), (0xfbd808d8, 0x20c1b), (0xfbd808d8, 0xc2183), (0xfbd80118, 0xc1238), (0x3a287f40, 0xacb98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x23
    · exact n5x19
    · exact n5x18
    · exact n5x17
    · exact n5x18
    · exact n5x18
    · exact n5x21
    · exact n5x22

set_option maxHeartbeats 2000000 in
theorem n5x25 : Node false ends5 0x13dcddd := by
  apply step 0 2 3 ![(0x12cf1e4, 0x43120), (0xfbd840d8, 0xc18b2), (0xfbd808d8, 0xa8b1c), (0x12dc5fd, 0x29b4), (0x7bacf, 0x394a8), (0x12dc5fd, 0x39a4), (0x13d8ddd, 0x43210), (0x11b95bf, 0x30249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x24
    · exact n5x11
    · exact n5x18
    · exact n5x7
    · exact n5x20
    · exact n5x7
    · exact n5x12
    · exact n5x17

theorem n5x26 : Node false ends5 0x5310fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x27 : Node false ends5 0x11bd35f := by
  apply step 0 1 3 ![(0xfbd840d8, 0xa0c39), (0x71207f68, 0x48a31), (0xfbd840d8, 0xc39a0), (0x13dcddd, 0x143a0), (0x5310fbd8, 0x3ca98), (0x5310fbd8, 0x4b821), (0x13dcddd, 0x14382), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x11
    · exact n5x16
    · exact n5x11
    · exact n5x25
    · exact n5x26
    · exact n5x26
    · exact n5x25
    · exact n5x6

set_option maxHeartbeats 2000000 in
theorem n5x28 : Node false ends5 0x11bb35f := by
  apply step 0 1 2 ![(0xfbd8e088, 0xb0c29), (0x11bd35f, 0x42301), (0x71207f68, 0x49b20), (0x7210fbd8, 0x48932), (0x13dcddd, 0x240b1), (0x11bd35f, 0x43210), (0x7210fbd8, 0x4a930), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x6
    · exact n5x27
    · exact n5x16
    · exact n5x14
    · exact n5x25
    · exact n5x27
    · exact n5x14
    · exact n5x6

theorem n5x29 : Node false ends5 0xfce8a980 := by
  exact last_node (by decide +kernel)

theorem n5x30 : Node false ends5 0x7110fbd8 := by
  exact last_node (by decide +kernel)

theorem n5x31 : Node false ends5 0xfee8e088 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x32 : Node false ends5 0x11787f7 := by
  apply step 0 1 3 ![(0x11bb35f, 0x23948), (0x11bd35f, 0x41203), (0x11bd35f, 0x40213), (0xfce8a980, 0x8cab9), (0x11bb35f, 0x42130), (0x7110fbd8, 0x48b21), (0x7110fbd8, 0x49b20), (0xfee8e088, 0x9a8bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x28
    · exact n5x27
    · exact n5x27
    · exact n5x29
    · exact n5x28
    · exact n5x30
    · exact n5x30
    · exact n5x31

theorem n5x33 : Node false ends5 0x3a08fbd8 := by
  exact last_node (by decide +kernel)

theorem n5x34 : Node false ends5 0xac20fee8 := by
  exact last_node (by decide +kernel)

theorem n5x35 : Node false ends5 0x1b10fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x36 : Node false ends5 0x11fa24e := by
  apply step 0 1 2 ![(0x13dcddd, 0x839c2), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x3a08fbd8, 0x1ba0c), (0x3a08fbd8, 0x8bc9a), (0x1b10fbd8, 0x3a184), (0x11bd35f, 0x823c1), (0x11bb35f, 0x3182c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x25
    · exact n5x27
    · exact n5x28
    · exact n5x33
    · exact n5x33
    · exact n5x35
    · exact n5x27
    · exact n5x28

set_option maxHeartbeats 2000000 in
theorem n5x37 : Node false ends5 0x11fb35f := by
  apply step 0 1 4 ![(0x11fa24e, 0x43210), (0x3a08fbd8, 0x38a1c), (0x3a08fbd8, 0x29b0c), (0xac20fee8, 0x9bca), (0x7bacf, 0x43289), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x11787f7, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x36
    · exact n5x33
    · exact n5x33
    · exact n5x34
    · exact n5x20
    · exact n5x27
    · exact n5x28
    · exact n5x32

theorem n5x38 : Node false ends5 0xfbd81350 := by
  exact last_node (by decide +kernel)

theorem n5x39 : Node false ends5 0xfbd82098 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x40 : Node false ends5 0x12fc5dd := by
  apply step 0 1 2 ![(0x11fb35f, 0x34920), (0x13dcddd, 0x43210), (0xfbd840d8, 0xc2b98), (0x3a08fbd8, 0x3892c), (0xfbd81350, 0xb1a40), (0xfbd0b888, 0xa8b1c), (0xfbd82098, 0xa8b1c), (0xddc0f8a8, 0x9ba8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x37
    · exact n5x25
    · exact n5x11
    · exact n5x33
    · exact n5x38
    · exact n5x1
    · exact n5x39
    · exact n5x4

set_option maxHeartbeats 2000000 in
theorem n5x41 : Node false ends5 0x12d8dfd := by
  apply step 0 1 4 ![(0x12fc5dd, 0x23489), (0x13dcddd, 0x43210), (0xfbd8e088, 0xa9b0c), (0x11fb35f, 0x32049), (0xddc0f8a8, 0xbc1a), (0xfbd8e088, 0xc1b8a), (0xfbd82098, 0xc1b8a), (0xfbd880d8, 0xc1b8a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x40
    · exact n5x25
    · exact n5x6
    · exact n5x37
    · exact n5x4
    · exact n5x6
    · exact n5x39
    · exact n5x8

theorem n5x42 : Node false ends5 0xfec8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x43 : Node false ends5 0x11b93df := by
  apply step 0 2 3 ![(0x11fb35f, 0x1384a), (0x12fc5dd, 0x143a0), (0x12fc5dd, 0x14382), (0x11fb35f, 0x43210), (0x12d8dfd, 0x341a0), (0x5310fbd8, 0x4b821), (0xddc0f8a8, 0xcba9), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x37
    · exact n5x40
    · exact n5x40
    · exact n5x37
    · exact n5x41
    · exact n5x26
    · exact n5x4
    · exact n5x42

theorem n5x44 : Node false ends5 0x7f684068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x45 : Node false ends5 0x119f2d8 := by
  apply step 0 2 3 ![(0x13dcddd, 0x41328), (0x12fc5dd, 0xb49a), (0x12fc5dd, 0x41328), (0x77782038, 0xc290b), (0x7f684068, 0xc2b90), (0x12fc5dd, 0x40329), (0x11b93df, 0x1384a), (0x12d8dfd, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x25
    · exact n5x40
    · exact n5x40
    · exact n5x23
    · exact n5x44
    · exact n5x40
    · exact n5x43
    · exact n5x41

set_option maxHeartbeats 2000000 in
theorem n5x46 : Node false ends5 0x12fcddd := by
  apply step 0 2 3 ![(0x119f2d8, 0x42138), (0x13dcddd, 0x43210), (0xfbd808d8, 0xa8b1c), (0xfbd8e088, 0xab8c1), (0x7bacf, 0x3498a), (0x12fc5dd, 0x43210), (0x12d8dfd, 0x23489), (0x11b93df, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x45
    · exact n5x25
    · exact n5x18
    · exact n5x6
    · exact n5x20
    · exact n5x40
    · exact n5x41
    · exact n5x43

set_option maxHeartbeats 2000000 in
theorem n5x47 : Node false ends5 0x18bf0fb := by
  apply step 0 1 3 ![(0xbb88f1d0, 0x3c0a9), (0xfbd808d8, 0xc28b1), (0xfbd808d8, 0xc29b0), (0x12fcddd, 0x40123), (0x7110fbd8, 0x3c0a9), (0xbb88f1d0, 0x8cba9), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x5
    · exact n5x18
    · exact n5x18
    · exact n5x46
    · exact n5x30
    · exact n5x5
    · exact n5x33
    · exact n5x11

theorem n5x48 : Node false ends5 0xfde820e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x49 : Node false ends5 0x18bf2ba := by
  apply step 0 2 3 ![(0x18bf0fb, 0x4821b), (0x12fcddd, 0xa1b04), (0xfbd81350, 0xc0932), (0x12fcddd, 0x41328), (0xfde820e8, 0xc209b), (0x18bf0fb, 0x43210), (0x12fcddd, 0x138a4), (0x13dcddd, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x47
    · exact n5x46
    · exact n5x38
    · exact n5x46
    · exact n5x48
    · exact n5x47
    · exact n5x46
    · exact n5x25

theorem n5x50 : Node false ends5 0xfbd8d840 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x51 : Node false ends5 0x11f939b := by
  apply step 0 2 3 ![(0x12fcddd, 0x14382), (0x18bf2ba, 0x13a48), (0x18bf2ba, 0x1384a), (0x18bf0fb, 0x1284b), (0xfbd880d8, 0xba9c0), (0x18bf0fb, 0x1384a), (0xfbd0b888, 0xa9b0c), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x46
    · exact n5x49
    · exact n5x49
    · exact n5x47
    · exact n5x8
    · exact n5x47
    · exact n5x1
    · exact n5x50

set_option maxHeartbeats 2000000 in
theorem n5x52 : Node false ends5 0x12dcdad := by
  apply step 0 1 4 ![(0x18bf2ba, 0x24831), (0x18bf0fb, 0x2983c), (0x12fcddd, 0x23489), (0xfde820e8, 0x8cba9), (0x11f939b, 0x34920), (0xfde820e8, 0xa8cb1), (0xfbd880d8, 0xc1ab0), (0x18bf0fb, 0x24831)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x49
    · exact n5x47
    · exact n5x46
    · exact n5x48
    · exact n5x51
    · exact n5x48
    · exact n5x8
    · exact n5x47

set_option maxHeartbeats 2000000 in
theorem n5x53 : Node false ends5 0x189f2d8 := by
  apply step 0 2 3 ![(0x12dcdad, 0x9b40a), (0x18bf2ba, 0xab10c), (0x18bf2ba, 0x8b12c), (0x12fcddd, 0x41328), (0x7f684068, 0xc2b09), (0x18bf2ba, 0x43201), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x52
    · exact n5x49
    · exact n5x49
    · exact n5x46
    · exact n5x44
    · exact n5x49
    · exact n5x51
    · exact n5x52

set_option maxHeartbeats 2000000 in
theorem n5x54 : Node false ends5 0x18bf2fa := by
  apply step 0 1 3 ![(0x18bf0fb, 0x84b12), (0x189f2d8, 0x43210), (0x18bf2ba, 0x43210), (0x12fcddd, 0x41328), (0x12fcddd, 0xa3814), (0x18bf0fb, 0x43210), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x47
    · exact n5x53
    · exact n5x49
    · exact n5x46
    · exact n5x46
    · exact n5x47
    · exact n5x51
    · exact n5x52

theorem n5x55 : Node false ends5 0xe840fde8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x56 : Node false ends5 0x1b2f3f := by
  apply step 0 1 3 ![(0x18bf2fa, 0x82b1c), (0x12fcddd, 0x34289), (0x12fcddd, 0x182b4), (0x18bf2fa, 0x12b8c), (0x12fcddd, 0x38492), (0x18bf2fa, 0x3498a), (0x11fb35f, 0x83142), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x54
    · exact n5x46
    · exact n5x46
    · exact n5x54
    · exact n5x46
    · exact n5x54
    · exact n5x37
    · exact n5x55

theorem n5x57 : Node false ends5 0x77780248 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x58 : Node false ends5 0x198f2d8 := by
  apply step 1 2 4 ![(0x18bf2fa, 0xa9c0b), (0x12fcddd, 0xa18c3), (0x77780248, 0x1bca8), (0x12fcddd, 0x3140a), (0x1b2f3f, 0x43a89), (0x11fb35f, 0x14a38), (0x18bf2fa, 0x492b0), (0x12fcddd, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x54
    · exact n5x46
    · exact n5x57
    · exact n5x46
    · exact n5x56
    · exact n5x37
    · exact n5x54
    · exact n5x46

set_option maxHeartbeats 2000000 in
theorem n5x59 : Node false ends5 0x198f3d8 := by
  apply step 0 2 4 ![(0x198f2d8, 0x43210), (0x18bf2fa, 0xa93c), (0x11fb35f, 0x1384a), (0x12fcddd, 0x3140a), (0x12fcddd, 0x8a41b), (0x1b10fbd8, 0x42301), (0x12fcddd, 0x9b40a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x58
    · exact n5x54
    · exact n5x37
    · exact n5x46
    · exact n5x46
    · exact n5x35
    · exact n5x46
    · exact n5x21

set_option maxHeartbeats 2000000 in
theorem n5x60 : Node false ends5 0x79adf := by
  apply step 1 2 3 ![(0x198f3d8, 0x42103), (0xfde820e8, 0xc092b), (0x12fcddd, 0x249b8), (0x18bf0fb, 0x24b89), (0xfde820e8, 0xbac81), (0x11fb35f, 0x41230), (0x3a08fbd8, 0x4b10a), (0xfec8e0a8, 0x98bac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x59
    · exact n5x48
    · exact n5x46
    · exact n5x47
    · exact n5x48
    · exact n5x37
    · exact n5x33
    · exact n5x42

set_option maxHeartbeats 2000000 in
theorem n5x61 : Node false ends5 0x1aecfee := by
  apply step 0 2 3 ![(0x18bf0fb, 0x84b21), (0x198f3d8, 0x43120), (0x13dcddd, 0x829b4), (0x79adf, 0x2490b), (0x1b2f3f, 0x3489a), (0x18bf2fa, 0x34021), (0x11fb35f, 0x23849), (0x12fcddd, 0x32409)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x47
    · exact n5x59
    · exact n5x25
    · exact n5x60
    · exact n5x56
    · exact n5x54
    · exact n5x37
    · exact n5x46

set_option maxHeartbeats 2000000 in
theorem n5x62 : Node false ends5 0x1abcdaf := by
  apply step 1 2 4 ![(0x1aecfee, 0x3920c), (0x1aecfee, 0x814ba), (0xfbd81350, 0xacb98), (0x1aecfee, 0x281cb), (0x1aecfee, 0x439a0), (0xfbd808d8, 0xc1ab0), (0x5310fbd8, 0x2cb98), (0xfbd880d8, 0xc1ab0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x61
    · exact n5x61
    · exact n5x38
    · exact n5x61
    · exact n5x61
    · exact n5x18
    · exact n5x26
    · exact n5x8

set_option maxHeartbeats 2000000 in
theorem n5x63 : Node false ends5 0x18bf1fb := by
  apply step 0 1 3 ![(0x1aecfee, 0x4812b), (0x1abcdaf, 0x43021), (0x1abcdaf, 0x43120), (0x1abcdaf, 0x4132), (0x1abcdaf, 0x84312), (0xbb88f1d0, 0xabc89), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x61
    · exact n5x62
    · exact n5x62
    · exact n5x62
    · exact n5x62
    · exact n5x5
    · exact n5x33
    · exact n5x11

set_option maxHeartbeats 2000000 in
theorem n5x64 : Node false ends5 0x11fb1bf := by
  apply step 0 1 4 ![(0x18bf1fb, 0x31a84), (0x18bf1fb, 0x394a), (0x18bf1fb, 0x1384a), (0x1aecfee, 0x1248b), (0x18bf1fb, 0x34a89), (0x1abcdaf, 0x314a8), (0x7210fbd8, 0x4b920), (0x7110fbd8, 0x4b920)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x63
    · exact n5x63
    · exact n5x63
    · exact n5x61
    · exact n5x63
    · exact n5x62
    · exact n5x14
    · exact n5x30

set_option maxHeartbeats 2000000 in
theorem n5x65 : Node false ends5 0x11bf1fb := by
  apply step 0 1 3 ![(0x18bf1fb, 0x41283), (0x18bf1fb, 0x4932), (0x18bf1fb, 0x14832), (0x1aecfee, 0x1a0bc), (0x11fb1bf, 0x34a10), (0x1abcdaf, 0x41328), (0xfde84d08, 0xc92b0), (0x11fb1bf, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x63
    · exact n5x63
    · exact n5x63
    · exact n5x61
    · exact n5x64
    · exact n5x62
    · exact n5x3
    · exact n5x64

set_option maxHeartbeats 2000000 in
theorem n5x66 : Node false ends5 0x1abcdef := by
  apply step 0 2 3 ![(0x18bf1fb, 0x84b21), (0x18bf1fb, 0x43102), (0x1abcdaf, 0x43210), (0x11bf1fb, 0x42138), (0x1aecfee, 0x3920c), (0x18bf1fb, 0x34021), (0x11fb1bf, 0x23849), (0x11bf1fb, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x63
    · exact n5x63
    · exact n5x62
    · exact n5x65
    · exact n5x61
    · exact n5x63
    · exact n5x64
    · exact n5x65

theorem n5x67 : Node false ends5 0xfbd0a8c8 := by
  exact last_node (by decide +kernel)

theorem n5x68 : Node false ends5 0xfbd8a0c8 := by
  exact last_node (by decide +kernel)

theorem n5x69 : Node false ends5 0xfec8a2e0 := by
  exact last_node (by decide +kernel)

theorem n5x70 : Node false ends5 0x7f682260 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x71 : Node false ends5 0x12f753f := by
  apply step 0 1 4 ![(0x7f682260, 0xabc89), (0x1aecfee, 0x301ac), (0x1abcdef, 0x3120c), (0xfbd0a8c8, 0xc89ba), (0x1abcdef, 0x341a8), (0x1aecfee, 0x4218b), (0xfbd8a0c8, 0xc89ba), (0xfec8a2e0, 0xa89bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x70
    · exact n5x61
    · exact n5x66
    · exact n5x67
    · exact n5x66
    · exact n5x61
    · exact n5x68
    · exact n5x69

theorem n5x72 : Node false ends5 0xfbd8e240 := by
  exact last_node (by decide +kernel)

theorem n5x73 : Node false ends5 0xfe88e2e0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x74 : Node false ends5 0x11babfb := by
  apply step 1 2 3 ![(0x3a287f40, 0x8cba9), (0x1abcdef, 0x143a0), (0x1aecfee, 0x42309), (0xfbd8e240, 0xa9c0b), (0x12f753f, 0x14832), (0xfbd8e240, 0xb9c0a), (0x12f753f, 0x41238), (0xfe88e2e0, 0xc9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x22
    · exact n5x66
    · exact n5x61
    · exact n5x72
    · exact n5x71
    · exact n5x72
    · exact n5x71
    · exact n5x73

theorem n5x75 : Node false ends5 0xfaa80ce8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x76 : Node false ends5 0x11b57df := by
  apply step 1 2 3 ![(0xfaa80ce8, 0x1ba8c), (0x1aecfee, 0x4138a), (0x1abcdef, 0x24398), (0x1aecfee, 0x2039c), (0x11babfb, 0x3094a), (0x12f753f, 0x42130), (0x11babfb, 0x23049), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x75
    · exact n5x61
    · exact n5x66
    · exact n5x61
    · exact n5x74
    · exact n5x71
    · exact n5x74
    · exact n5x42

theorem n5x77 : Node false ends5 0x75703708 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x78 : Node false ends5 0x12c757c := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x7f682260, 0x8cb9a), (0x11b57df, 0x12384), (0x12f753f, 0x34012), (0x12f753f, 0x439a0), (0x1abcdef, 0x40923), (0x11babfb, 0x41238), (0x11b57df, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x77
    · exact n5x70
    · exact n5x76
    · exact n5x71
    · exact n5x71
    · exact n5x66
    · exact n5x74
    · exact n5x76

set_option maxHeartbeats 2000000 in
theorem n5x79 : Node false ends5 0x12f757f := by
  apply step 1 2 3 ![(0x12c757c, 0x43210), (0x11b57df, 0x104a3), (0x1aecfee, 0x4218b), (0x12f753f, 0x43210), (0x1abcdef, 0x4318a), (0x11babfb, 0x3104a), (0x1aecfee, 0x301ac), (0x11b57df, 0x31402)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x78
    · exact n5x76
    · exact n5x61
    · exact n5x71
    · exact n5x66
    · exact n5x74
    · exact n5x61
    · exact n5x76

theorem n5x80 : Node false ends5 0x3a10fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x81 : Node false ends5 0x12dd1fd := by
  apply step 0 1 4 ![(0x1abcdef, 0x932c0), (0x77782270, 0xbac09), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0xfde820e8, 0xc8b21), (0x1abcdef, 0x40329), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x66
    · exact n5x19
    · exact n5x80
    · exact n5x79
    · exact n5x48
    · exact n5x66
    · exact n5x61
    · exact n5x79

set_option maxHeartbeats 2000000 in
theorem n5x82 : Node false ends5 0x12db1fd := by
  apply step 0 1 4 ![(0x3a10fbd8, 0x30a1c), (0x12dd1fd, 0x43210), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0x1abcdef, 0xa3401), (0x1abcdef, 0x43021), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x80
    · exact n5x81
    · exact n5x80
    · exact n5x79
    · exact n5x66
    · exact n5x66
    · exact n5x61
    · exact n5x79

set_option maxHeartbeats 2000000 in
theorem n5x83 : Node false ends5 0x11bb5bb := by
  apply step 1 2 3 ![(0x1aecfee, 0x43021), (0x12f757f, 0x4130a), (0x12db1fd, 0x14823), (0x1aecfee, 0x1248b), (0x12dd1fd, 0x34a01), (0x12dd1fd, 0x138a4), (0x12f757f, 0x41328), (0x12f757f, 0x13240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x61
    · exact n5x79
    · exact n5x82
    · exact n5x61
    · exact n5x81
    · exact n5x81
    · exact n5x79
    · exact n5x79

set_option maxHeartbeats 2000000 in
theorem n5x84 : Node false ends5 0x12cf1ec := by
  apply step 0 1 4 ![(0x75703708, 0x2bc98), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a), (0x1abcdef, 0x9a4b0), (0x12db1fd, 0x492b0), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x77
    · exact n5x81
    · exact n5x82
    · exact n5x83
    · exact n5x66
    · exact n5x82
    · exact n5x61
    · exact n5x79

set_option maxHeartbeats 2000000 in
theorem n5x85 : Node false ends5 0x12df1fd := by
  apply step 0 1 3 ![(0x12cf1ec, 0x43210), (0x12db1fd, 0x40293), (0x1abcdef, 0x43120), (0x12dd1fd, 0x41230), (0x11bb5bb, 0x3984a), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x84
    · exact n5x82
    · exact n5x66
    · exact n5x81
    · exact n5x83
    · exact n5x81
    · exact n5x82
    · exact n5x83

set_option maxHeartbeats 2000000 in
theorem n5x86 : Node false ends5 0x18bd1af := by
  apply step 0 1 2 ![(0x12df1fd, 0x84b9a), (0x1abcdef, 0x34012), (0x1abcdef, 0x43120), (0x12df1fd, 0x14a38), (0x1abcdef, 0x43210), (0x1b10fbd8, 0x2cb98), (0x3a10fbd8, 0x4b920), (0x12df1fd, 0x24b10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x85
    · exact n5x66
    · exact n5x66
    · exact n5x85
    · exact n5x66
    · exact n5x35
    · exact n5x80
    · exact n5x85

set_option maxHeartbeats 2000000 in
theorem n5x87 : Node false ends5 0x13d8dad := by
  apply step 0 1 4 ![(0x18bd1af, 0x32948), (0x1abcdef, 0x32948), (0xfbd0b888, 0x9bac0), (0x12df1fd, 0x3a94), (0x12f757f, 0x84239), (0x12f757f, 0x40239), (0x12df1fd, 0x43120), (0x1abcdef, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x86
    · exact n5x66
    · exact n5x1
    · exact n5x85
    · exact n5x79
    · exact n5x79
    · exact n5x85
    · exact n5x66

set_option maxHeartbeats 2000000 in
theorem n5x88 : Node false ends5 0x11bd39b := by
  apply step 0 2 3 ![(0x12df1fd, 0x41238), (0x12df1fd, 0x49ba), (0x18bd1af, 0x41238), (0x1abcdef, 0x41238), (0x13d8dad, 0x341a0), (0x1abcdef, 0x41328), (0x12f757f, 0x14832), (0x12f757f, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x85
    · exact n5x85
    · exact n5x86
    · exact n5x66
    · exact n5x87
    · exact n5x66
    · exact n5x79
    · exact n5x79

theorem n5x89 : Node false ends5 0xf1503398 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x90 : Node false ends5 0x183df90 := by
  apply step 0 2 3 ![(0x12f757f, 0xb8a14), (0x13d8dad, 0x9042b), (0x18bd1af, 0x24983), (0x12df1fd, 0xb1ca8), (0xf1503398, 0x1204b), (0x18bd1af, 0x1a4b0), (0x13d8dad, 0x8142b), (0xf1503398, 0x3ac10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x79
    · exact n5x87
    · exact n5x86
    · exact n5x85
    · exact n5x89
    · exact n5x86
    · exact n5x87
    · exact n5x89

set_option maxHeartbeats 2000000 in
theorem n5x91 : Node false ends5 0x7b1cf := by
  apply step 0 1 2 ![(0x11bd39b, 0x48932), (0x11bd39b, 0x40239), (0x13d8dad, 0x84312), (0xfde820e8, 0xc2b98), (0x12df1fd, 0x34a18), (0x12df1fd, 0x24903), (0x11bd39b, 0x41023), (0x12df1fd, 0x24b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x88
    · exact n5x88
    · exact n5x87
    · exact n5x48
    · exact n5x85
    · exact n5x85
    · exact n5x88
    · exact n5x85

set_option maxHeartbeats 2000000 in
theorem n5x92 : Node false ends5 0x18bf1f5 := by
  apply step 0 1 3 ![(0x183df90, 0x42839), (0x1abcdef, 0x43021), (0x1abcdef, 0x1a38c), (0x12f757f, 0x1a430), (0x7b1cf, 0x34a89), (0x18bd1af, 0x34012), (0x13d8dad, 0x1348a), (0x11bd39b, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x90
    · exact n5x66
    · exact n5x66
    · exact n5x79
    · exact n5x91
    · exact n5x86
    · exact n5x87
    · exact n5x88

set_option maxHeartbeats 2000000 in
theorem n5x93 : Node false ends5 0x13d89b9 := by
  apply step 0 2 4 ![(0x1abcdef, 0x93c02), (0x18bf1f5, 0x1384a), (0x18bf1f5, 0x23849), (0x3a10fbd8, 0x28b1c), (0x18bf1f5, 0x8413a), (0x1abcdef, 0x4031a), (0x1aecfee, 0x42318), (0x12f757f, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x66
    · exact n5x92
    · exact n5x92
    · exact n5x80
    · exact n5x92
    · exact n5x66
    · exact n5x61
    · exact n5x79

set_option maxHeartbeats 2000000 in
theorem n5x94 : Node false ends5 0x1a9ccb8 := by
  apply step 0 2 3 ![(0x12df1fd, 0x84b12), (0x18bf1f5, 0x4138a), (0x18bf1f5, 0x82b94), (0x13d89b9, 0x42031), (0x3a10fbd8, 0x82b1c), (0x18bf1f5, 0x34021), (0xf1503398, 0x2cb98), (0x1aecfee, 0x23490)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x85
    · exact n5x92
    · exact n5x92
    · exact n5x93
    · exact n5x80
    · exact n5x92
    · exact n5x89
    · exact n5x61

set_option maxHeartbeats 2000000 in
theorem n5x95 : Node false ends5 0x7b3c7 := by
  apply step 0 2 3 ![(0x13d89b9, 0x84312), (0x13d89b9, 0x249b8), (0x12f757f, 0x42318), (0x12df1fd, 0x42390), (0x12df1fd, 0x43281), (0x18bf1f5, 0x34a89), (0x18bf1f5, 0x24930), (0x12df1fd, 0x24903)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x93
    · exact n5x93
    · exact n5x79
    · exact n5x85
    · exact n5x85
    · exact n5x92
    · exact n5x92
    · exact n5x85

set_option maxHeartbeats 2000000 in
theorem n5x96 : Node false ends5 0x1a9cdb9 := by
  apply step 1 2 4 ![(0x1a9ccb8, 0x43210), (0x18bf1f5, 0x34021), (0x1abcdef, 0x2938c), (0x12f757f, 0x28341), (0x7b3c7, 0x4389a), (0x1abcdef, 0x43012), (0x13d89b9, 0x24398), (0x12df1fd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x94
    · exact n5x92
    · exact n5x66
    · exact n5x79
    · exact n5x95
    · exact n5x66
    · exact n5x93
    · exact n5x85

set_option maxHeartbeats 2000000 in
theorem n5x97 : Node false ends5 0x3579bdf := by
  apply step 0 2 3 ![(0x1a9cdb9, 0x4130a), (0x18bf1f5, 0x4b21), (0x12df1fd, 0x24903), (0x1aecfee, 0x2049b), (0x12df1fd, 0x34812), (0x1aecfee, 0x3148a), (0x1abcdef, 0x23498), (0x12f757f, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x96
    · exact n5x92
    · exact n5x85
    · exact n5x61
    · exact n5x85
    · exact n5x61
    · exact n5x66
    · exact n5x79

theorem n5x98 : Node false ends5 0x51607f48 := by
  exact last_node (by decide +kernel)

theorem n5x99 : Node false ends5 0x11607f68 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x100 : Node false ends5 0x12dd53d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x51607f48, 0x48b12), (0x3579bdf, 0x3401a), (0x3579bdf, 0x13402), (0x7f682260, 0xc8b21), (0x3579bdf, 0x40231), (0x11607f68, 0x48b12), (0x3579bdf, 0x40132)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x98
    · exact n5x97
    · exact n5x97
    · exact n5x70
    · exact n5x97
    · exact n5x99
    · exact n5x97

theorem n5x101 : Node false ends5 0xfde80128 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x102 : Node false ends5 0x12cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x3a10fbd8, 0x9cba8), (0x3579bdf, 0x94a3), (0xfde80128, 0xc812b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x100
    · exact n5x97
    · exact n5x100
    · exact n5x80
    · exact n5x97
    · exact n5x101
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x103 : Node false ends5 0x13cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x34029), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x12cd5fc, 0x43210), (0x3579bdf, 0x493a), (0x12cd5fc, 0x43120), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x100
    · exact n5x97
    · exact n5x100
    · exact n5x102
    · exact n5x97
    · exact n5x102
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x104 : Node false ends5 0x1b4fcc := by
  apply step 0 1 3 ![(0x13cd5fc, 0x92cb0), (0x13cd5fc, 0x43812), (0x13cd5fc, 0x23904), (0x3579bdf, 0x24130), (0x3579bdf, 0x32498), (0x3579bdf, 0x32049), (0x13cd5fc, 0x83412), (0x3579bdf, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x103
    · exact n5x103
    · exact n5x103
    · exact n5x97
    · exact n5x97
    · exact n5x97
    · exact n5x103
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x105 : Node false ends5 0x12f6767 := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x1b4fcc, 0x14a3), (0x3a10fbd8, 0x1ac0b), (0x13cd5fc, 0x24893), (0x3579bdf, 0x41328), (0x3579bdf, 0x13402), (0x3579bdf, 0x32140), (0xfbd8e088, 0xb9a8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x104
    · exact n5x80
    · exact n5x103
    · exact n5x97
    · exact n5x97
    · exact n5x97
    · exact n5x6

theorem n5x106 : Node false ends5 0x77704078 := by
  exact last_node (by decide +kernel)

theorem n5x107 : Node false ends5 0x77784068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x108 : Node false ends5 0x12ddd2d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x77704078, 0xc3a90), (0x12f6767, 0x42318), (0x12f6767, 0x34012), (0x77784068, 0xc81b2), (0x3579bdf, 0x40231), (0x77784068, 0xc3a90), (0x77782038, 0xc3a09)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x106
    · exact n5x105
    · exact n5x105
    · exact n5x107
    · exact n5x97
    · exact n5x107
    · exact n5x23

set_option maxHeartbeats 2000000 in
theorem n5x109 : Node false ends5 0x1b7c38 := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x12f6767, 0x4309a), (0x3579bdf, 0x12b48), (0x3579bdf, 0x214b0), (0x12f6767, 0x4318a), (0x12f6767, 0x24103), (0x3579bdf, 0x43281), (0x3579bdf, 0x24310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x105
    · exact n5x97
    · exact n5x97
    · exact n5x105
    · exact n5x105
    · exact n5x97
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x110 : Node false ends5 0x1b7c7c := by
  apply step 0 1 3 ![(0x3579bdf, 0x40329), (0x12f6767, 0x4309a), (0x1b7c38, 0x43210), (0x13cd5fc, 0x4123), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x3579bdf, 0x38a49), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x105
    · exact n5x109
    · exact n5x103
    · exact n5x97
    · exact n5x97
    · exact n5x97
    · exact n5x48

set_option maxHeartbeats 2000000 in
theorem n5x111 : Node false ends5 0x13ddd3d := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x3579bdf, 0x104b2), (0x12ddd2d, 0x43210), (0x3579bdf, 0x42013), (0x1b7c7c, 0x349a0), (0x13cd5fc, 0x3a94), (0x3579bdf, 0x34029), (0x12f6767, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x97
    · exact n5x108
    · exact n5x97
    · exact n5x110
    · exact n5x103
    · exact n5x97
    · exact n5x105

theorem n5x112 : Node false ends5 0xe287f48 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x113 : Node false ends5 0x12c5dfc := by
  apply step 0 1 4 ![(0x13ddd3d, 0x30429), (0xe287f48, 0xc9ab), (0x13ddd3d, 0x24183), (0x13ddd3d, 0x39a4), (0x3579bdf, 0x39402), (0x3579bdf, 0x4092b), (0x3a287f40, 0xca9b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x111
    · exact n5x112
    · exact n5x111
    · exact n5x111
    · exact n5x97
    · exact n5x97
    · exact n5x22
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x114 : Node false ends5 0x12c66ec := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x12c5dfc, 0x4013a), (0x13ddd3d, 0x82b94), (0x13ddd3d, 0x249b0), (0x12c5dfc, 0x34102), (0x75703708, 0x21034), (0x12c5dfc, 0x42318), (0x3579bdf, 0x24839)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x97
    · exact n5x113
    · exact n5x111
    · exact n5x111
    · exact n5x113
    · exact n5x77
    · exact n5x113
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x115 : Node false ends5 0x12f66ee := by
  apply step 1 2 3 ![(0x12c66ec, 0x43210), (0x3579bdf, 0x43218), (0x13ddd3d, 0x24983), (0x7f682260, 0xabc89), (0x3579bdf, 0x84329), (0x12c5dfc, 0x34102), (0x3579bdf, 0x23948), (0xfaa80ce8, 0x9cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x114
    · exact n5x97
    · exact n5x111
    · exact n5x70
    · exact n5x97
    · exact n5x113
    · exact n5x97
    · exact n5x75

theorem n5x116 : Node false ends5 0xfdc0a8e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x117 : Node false ends5 0x1f6e13 := by
  apply step 0 1 4 ![(0x12f66ee, 0x42310), (0x12f66ee, 0x201bc), (0x12f66ee, 0x210bc), (0xfdc0a8e8, 0xba98c), (0x12f66ee, 0x48239), (0x13ddd3d, 0x40392), (0x13ddd3d, 0x41382), (0x12f66ee, 0x1240b)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x115
    · exact n5x115
    · exact n5x115
    · exact n5x116
    · exact n5x115
    · exact n5x111
    · exact n5x111
    · exact n5x115

set_option maxHeartbeats 2000000 in
theorem n5x118 : Node false ends5 0x11f99bb := by
  apply step 0 2 3 ![(0x1f6e13, 0x18432), (0x3579bdf, 0x43201), (0x13ddd3d, 0x24183), (0x3579bdf, 0x41230), (0x12f66ee, 0x43209), (0x3579bdf, 0x41320), (0xfdc0a8e8, 0xcba9), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x117
    · exact n5x97
    · exact n5x111
    · exact n5x97
    · exact n5x115
    · exact n5x97
    · exact n5x116
    · exact n5x50

theorem n5x119 : Node false ends5 0xfce801a8 := by
  exact last_node (by decide +kernel)

theorem n5x120 : Node false ends5 0xe48fea8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x121 : Node false ends5 0x13f9595 := by
  apply step 1 2 3 ![(0x13ddd3d, 0x3a94), (0x11f99bb, 0x41302), (0x11f99bb, 0x42301), (0xfce801a8, 0x8c9ab), (0x13ddd3d, 0x340a1), (0xf1503398, 0x49b02), (0xf1503398, 0x4ab01), (0xe48fea8, 0xacb9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x111
    · exact n5x118
    · exact n5x118
    · exact n5x119
    · exact n5x111
    · exact n5x89
    · exact n5x89
    · exact n5x120

set_option maxHeartbeats 2000000 in
theorem n5x122 : Node false ends5 0x13f9898 := by
  apply step 0 2 3 ![(0x13ddd3d, 0x81ac3), (0x13ddd3d, 0x90ac3), (0x12f66ee, 0x42318), (0x11f99bb, 0x42310), (0x13ddd3d, 0x34092), (0x1b10fbd8, 0x1b284), (0x3579bdf, 0x3c892), (0x12f66ee, 0x23140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x111
    · exact n5x111
    · exact n5x115
    · exact n5x118
    · exact n5x111
    · exact n5x35
    · exact n5x97
    · exact n5x115

set_option maxHeartbeats 2000000 in
theorem n5x123 : Node false ends5 0x13f9d9d := by
  apply step 0 2 4 ![(0x13f9898, 0x43210), (0x13f9595, 0x43210), (0x3579bdf, 0x923c0), (0x3579bdf, 0x2301c), (0x1b7c7c, 0x43182), (0x3579bdf, 0x43201), (0x12f66ee, 0x42318), (0x11f99bb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x122
    · exact n5x121
    · exact n5x97
    · exact n5x97
    · exact n5x110
    · exact n5x97
    · exact n5x115
    · exact n5x118

set_option maxHeartbeats 2000000 in
theorem n5x124 : Node false ends5 0x183dd50 := by
  apply step 0 2 3 ![(0x77780248, 0xc3209), (0x13f9d9d, 0x9ba4), (0x13f9d9d, 0xcb09a), (0x13f9d9d, 0x2409b), (0x13f9d9d, 0x3409a), (0x13f9d9d, 0xc0ba9), (0x13ddd3d, 0x29340), (0x13f9d9d, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x57
    · exact n5x123
    · exact n5x123
    · exact n5x123
    · exact n5x123
    · exact n5x123
    · exact n5x111
    · exact n5x123

set_option maxHeartbeats 2000000 in
theorem n5x125 : Node false ends5 0x198fbd8 := by
  apply step 1 2 4 ![(0x13ddd3d, 0x90ab4), (0x3579bdf, 0x1483a), (0x183dd50, 0x902b4), (0x13f9d9d, 0x1843a), (0x13f9d9d, 0x8a41b), (0x1b10fbd8, 0xac8b1), (0x3579bdf, 0xb489a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x111
    · exact n5x97
    · exact n5x124
    · exact n5x123
    · exact n5x123
    · exact n5x35
    · exact n5x97
    · exact n5x21

set_option maxHeartbeats 2000000 in
theorem n5x126 : Node false ends5 0x1eeacc := by
  apply step 1 2 3 ![(0x13ddd3d, 0x839a4), (0x198fbd8, 0x42031), (0x3579bdf, 0x94328), (0x198fbd8, 0x98ac3), (0x13f9d9d, 0x839a4), (0x13ddd3d, 0x3a418), (0x198fbd8, 0x9cb82), (0x13f9d9d, 0x38249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x111
    · exact n5x125
    · exact n5x97
    · exact n5x125
    · exact n5x123
    · exact n5x111
    · exact n5x125
    · exact n5x123

set_option maxHeartbeats 2000000 in
theorem n5x127 : Node false ends5 0x1a9dcf0 := by
  apply step 1 2 3 ![(0x75703708, 0xbc09a), (0x3579bdf, 0x40a31), (0x13f9d9d, 0x90ac3), (0x13ddd3d, 0x43210), (0x1eeacc, 0x43821), (0x198fbd8, 0xacb98), (0x1a9ccb8, 0x930c2), (0x13ddd3d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x77
    · exact n5x97
    · exact n5x123
    · exact n5x111
    · exact n5x126
    · exact n5x125
    · exact n5x94
    · exact n5x111

set_option maxHeartbeats 2000000 in
theorem n5x128 : Node false ends5 0x358bbf8 := by
  apply step 1 2 4 ![(0x1a9dcf0, 0xa8cb1), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x31482), (0x13f9d9d, 0x31428), (0x3579bdf, 0x4a893), (0x3579bdf, 0xa148b), (0x198fbd8, 0x42039), (0x13f9d9d, 0x1843a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x127
    · exact n5x111
    · exact n5x97
    · exact n5x123
    · exact n5x97
    · exact n5x97
    · exact n5x125
    · exact n5x123

set_option maxHeartbeats 2000000 in
theorem n5x129 : Node false ends5 0x13fc5d5 := by
  apply step 0 1 2 ![(0x13f9d9d, 0x930c2), (0x3579bdf, 0x30492), (0x358bbf8, 0x39204), (0x3579bdf, 0x40312), (0x3579bdf, 0x32940), (0xfbd0b888, 0xa8b1c), (0x13f9d9d, 0x43210), (0xfde820e8, 0x8cba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x123
    · exact n5x97
    · exact n5x128
    · exact n5x97
    · exact n5x97
    · exact n5x1
    · exact n5x123
    · exact n5x48

set_option maxHeartbeats 2000000 in
theorem n5x130 : Node false ends5 0x1a8cdf8 := by
  apply step 1 2 4 ![(0x75703708, 0xb1248), (0x13fc5d5, 0x3a94), (0x13fc5d5, 0xb89a4), (0x13f9d9d, 0x23489), (0x3579bdf, 0x4983a), (0x13f9d9d, 0xba489), (0x13f9d9d, 0x24938), (0x358bbf8, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x77
    · exact n5x129
    · exact n5x129
    · exact n5x123
    · exact n5x97
    · exact n5x123
    · exact n5x123
    · exact n5x128

set_option maxHeartbeats 2000000 in
theorem n5x131 : Node false ends5 0x1ace5ec := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x358bbf8, 0x98b2c), (0x13f9d9d, 0x28439), (0x13ddd3d, 0x34102), (0x3579bdf, 0x49a83), (0x13f9d9d, 0x24983), (0x1a8cdf8, 0x4821b), (0x358bbf8, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x77
    · exact n5x128
    · exact n5x123
    · exact n5x111
    · exact n5x97
    · exact n5x123
    · exact n5x130
    · exact n5x128

set_option maxHeartbeats 2000000 in
theorem n5x132 : Node false ends5 0x1b3c1f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x483a9), (0x1ace5ec, 0x4318a), (0x13ddd3d, 0x201b4), (0x13fc5d5, 0x34a90), (0x13fc5d5, 0x34892), (0x1ace5ec, 0x349a8), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x131
    · exact n5x131
    · exact n5x111
    · exact n5x129
    · exact n5x129
    · exact n5x131
    · exact n5x129
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x133 : Node false ends5 0x1b3c3f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x4310a), (0x1b3c1f, 0x43210), (0x1b3c1f, 0x43128), (0x13f9d9d, 0x24013), (0x3579bdf, 0x43281), (0x13fc5d5, 0x14283), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x131
    · exact n5x132
    · exact n5x132
    · exact n5x123
    · exact n5x97
    · exact n5x129
    · exact n5x129
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x134 : Node false ends5 0x35abbfa := by
  apply step 1 2 3 ![(0x358bbf8, 0x43210), (0x13fc5d5, 0xa18b4), (0x1ace5ec, 0x42309), (0x3579bdf, 0x1482b), (0x1b3c3f, 0x34a89), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x34128), (0x13f9d9d, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x128
    · exact n5x129
    · exact n5x131
    · exact n5x97
    · exact n5x133
    · exact n5x111
    · exact n5x97
    · exact n5x123

theorem n5x135 : Node false ends5 0xfea8c0e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x136 : Node false ends5 0x11b9bdf := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x3579bdf, 0x4a103), (0x35abbfa, 0x2094b), (0x11b95bf, 0x42310), (0x35abbfa, 0x3184a), (0x3579bdf, 0x43012), (0xddc0f8a8, 0xcba9), (0xfea8c0e8, 0x98bca)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x97
    · exact n5x134
    · exact n5x17
    · exact n5x134
    · exact n5x97
    · exact n5x4
    · exact n5x135

theorem n5x137 : Node false ends5 0x2e20fee8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x138 : Node false ends5 0x11b4bfb := by
  apply step 0 1 3 ![(0x11b9bdf, 0x24938), (0x35abbfa, 0x43128), (0xe48fea8, 0x1b8ca), (0x2e20fee8, 0x18abc), (0x11b9bdf, 0x43128), (0x35abbfa, 0x32049), (0x3579bdf, 0x34128), (0x2e20fee8, 0x1b8ac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x136
    · exact n5x134
    · exact n5x120
    · exact n5x137
    · exact n5x136
    · exact n5x134
    · exact n5x97
    · exact n5x137

theorem n5x139 : Node false ends5 0xfee80228 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x140 : Node false ends5 0x176a7f := by
  apply step 1 2 3 ![(0x35abbfa, 0x43281), (0x11b4bfb, 0x41032), (0x11b4bfb, 0x42031), (0x11b4bfb, 0x42130), (0xfee80228, 0xb89ac), (0x2e20fee8, 0x398ac), (0x2e20fee8, 0x3a89c), (0x2e20fee8, 0x3c8a9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x138
    · exact n5x138
    · exact n5x138
    · exact n5x139
    · exact n5x137
    · exact n5x137
    · exact n5x137

set_option maxHeartbeats 2000000 in
theorem n5x141 : Node false ends5 0x11b5bfb := by
  apply step 1 2 3 ![(0x35abbfa, 0x41382), (0x176a7f, 0x41302), (0x3579bdf, 0x43128), (0x2e20fee8, 0x1cb8a), (0x11b9bdf, 0x43128), (0x2e20fee8, 0x1b8ac), (0x11b4bfb, 0x43210), (0xfbd8d840, 0xcb9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x140
    · exact n5x97
    · exact n5x137
    · exact n5x136
    · exact n5x137
    · exact n5x138
    · exact n5x50

set_option maxHeartbeats 2000000 in
theorem n5x142 : Node false ends5 0x1b7c7f := by
  apply step 0 1 3 ![(0x35abbfa, 0x4b281), (0x11b9bdf, 0x40329), (0x35abbfa, 0x40329), (0x11b5bfb, 0x40132), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x11b9bdf, 0x41328), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x136
    · exact n5x134
    · exact n5x141
    · exact n5x97
    · exact n5x97
    · exact n5x136
    · exact n5x48

set_option maxHeartbeats 2000000 in
theorem n5x143 : Node false ends5 0x12f77af := by
  apply step 0 1 4 ![(0x35abbfa, 0x34120), (0x35abbfa, 0x2481b), (0x3579bdf, 0x21384), (0x3a10fbd8, 0x1ac0b), (0x3579bdf, 0x42183), (0x1b7c7f, 0x42301), (0x11b9bdf, 0x41238), (0x11b5bfb, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x134
    · exact n5x97
    · exact n5x80
    · exact n5x97
    · exact n5x142
    · exact n5x136
    · exact n5x141

set_option maxHeartbeats 2000000 in
theorem n5x144 : Node false ends5 0x172f3f := by
  apply step 0 1 3 ![(0x12f77af, 0x2849b), (0x12f77af, 0x43021), (0x35abbfa, 0x40329), (0x12f77af, 0x43128), (0x12f77af, 0x41320), (0x12f77af, 0x43209), (0xd840fee8, 0x4ab90), (0x3579bdf, 0x3142)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x143
    · exact n5x143
    · exact n5x134
    · exact n5x143
    · exact n5x143
    · exact n5x143
    · exact n5x15
    · exact n5x97

set_option maxHeartbeats 2000000 in
theorem n5x145 : Node false ends5 0x1f3b3f := by
  apply step 0 2 3 ![(0x172f3f, 0x18432), (0x172f3f, 0x40123), (0x3579bdf, 0x12483), (0x12f77af, 0x13248), (0x12f77af, 0x42310), (0x3579bdf, 0x43102), (0x172f3f, 0x34218), (0x172f3f, 0x21340)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x144
    · exact n5x144
    · exact n5x97
    · exact n5x143
    · exact n5x143
    · exact n5x97
    · exact n5x144
    · exact n5x144

set_option maxHeartbeats 2000000 in
theorem n5x146 : Node false ends5 0x35bbbfb := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x1b10fbd8, 0x49203), (0x1f3b3f, 0x42183), (0x35abbfa, 0x1384a), (0x12f77af, 0x3841a), (0x3579bdf, 0x3410a), (0x3579bdf, 0x34128), (0x12f77af, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x134
    · exact n5x35
    · exact n5x145
    · exact n5x134
    · exact n5x143
    · exact n5x97
    · exact n5x97
    · exact n5x143

set_option maxHeartbeats 2000000 in
theorem n5x147 : Node false ends5 0x13f8bbb := by
  apply step 0 2 4 ![(0xfde820e8, 0xcba9), (0x35bbbfb, 0x14238), (0xfbd0b888, 0x9bac0), (0x35bbbfb, 0x12c38), (0x35bbbfb, 0x34982), (0xfde820e8, 0xc0ba9), (0xfbd8e088, 0xa9b0c), (0xfdc0a8e8, 0xcba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x48
    · exact n5x146
    · exact n5x1
    · exact n5x146
    · exact n5x146
    · exact n5x48
    · exact n5x6
    · exact n5x116

set_option maxHeartbeats 2000000 in
theorem n5x148 : Node false ends5 0x12fc1e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x35bbbfb, 0x23498), (0x13f8bbb, 0x43210), (0x13f8bbb, 0x312c), (0x35bbbfb, 0x3418a), (0x13f8bbb, 0x24398), (0x35bbbfb, 0x134a8), (0x13f8bbb, 0xa031c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x146
    · exact n5x147
    · exact n5x147
    · exact n5x146
    · exact n5x147
    · exact n5x146
    · exact n5x147

set_option maxHeartbeats 2000000 in
theorem n5x149 : Node false ends5 0x1b74fc := by
  apply step 0 1 2 ![(0x35bbbfb, 0x341a0), (0x13f8bbb, 0x43092), (0x13f8bbb, 0x43182), (0x13f8bbb, 0x140ab), (0x13f8bbb, 0x2489b), (0x35bbbfb, 0x3492), (0x35bbbfb, 0x3401a), (0x35bbbfb, 0x3490a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x147
    · exact n5x147
    · exact n5x147
    · exact n5x147
    · exact n5x146
    · exact n5x146
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x150 : Node false ends5 0x1abcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x12fc1e5, 0x14a83), (0x35bbbfb, 0x24389), (0x1b74fc, 0x24903), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x41832), (0x13f8bbb, 0x23489), (0x35bbbfb, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x148
    · exact n5x146
    · exact n5x149
    · exact n5x146
    · exact n5x146
    · exact n5x147
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x151 : Node false ends5 0x12fc1aa := by
  apply step 0 1 4 ![(0x1abcbfb, 0x93c20), (0x1abcbfb, 0x3094a), (0x1abcbfb, 0x23489), (0x1abcbfb, 0x3104a), (0x1abcbfb, 0x48239), (0x1abcbfb, 0x43021), (0x1abcbfb, 0x43210), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x152 : Node false ends5 0x17bc1c := by
  apply step 0 1 3 ![(0x1abcbfb, 0x40231), (0x1abcbfb, 0xa903c), (0x1abcbfb, 0x148ba), (0x1abcbfb, 0x214b8), (0x12fc1aa, 0x42301), (0x1abcbfb, 0x4301a), (0x35bbbfb, 0x14328), (0x1abcbfb, 0x341a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x151
    · exact n5x150
    · exact n5x146
    · exact n5x150

set_option maxHeartbeats 2000000 in
theorem n5x153 : Node false ends5 0x13fd51d := by
  apply step 0 1 2 ![(0x17bc1c, 0x349a0), (0x12cd5fc, 0x39a4), (0x12fc1aa, 0x41328), (0x1abcbfb, 0x10b4a), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x152
    · exact n5x102
    · exact n5x151
    · exact n5x150
    · exact n5x150
    · exact n5x146
    · exact n5x146
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x154 : Node false ends5 0x11bc5aa := by
  apply step 0 1 2 ![(0x13fd51d, 0x39428), (0x35bbbfb, 0x43201), (0x13fd51d, 0x41238), (0x13fd51d, 0x148b2), (0x35bbbfb, 0x32940), (0x1abcbfb, 0x349a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x153
    · exact n5x146
    · exact n5x153
    · exact n5x153
    · exact n5x146
    · exact n5x150
    · exact n5x146
    · exact n5x150

set_option maxHeartbeats 2000000 in
theorem n5x155 : Node false ends5 0x12fdd1d := by
  apply step 0 1 2 ![(0x13fd51d, 0x34092), (0x35bbbfb, 0x43201), (0x11bc5aa, 0x41238), (0x13fd51d, 0x43120), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x12c5dfc, 0x24183), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x153
    · exact n5x146
    · exact n5x154
    · exact n5x153
    · exact n5x150
    · exact n5x146
    · exact n5x113
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x156 : Node false ends5 0x1a8ddf8 := by
  apply step 1 2 4 ![(0x35bbbfb, 0xab98c), (0x12fdd1d, 0x3a94), (0x12fdd1d, 0xb89a4), (0x12fdd1d, 0x30429), (0x35bbbfb, 0xa8b49), (0x1abcbfb, 0xa4b01), (0x1abcbfb, 0x940b2), (0x35bbbfb, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x155
    · exact n5x155
    · exact n5x155
    · exact n5x146
    · exact n5x150
    · exact n5x150
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x157 : Node false ends5 0x183dcd0 := by
  apply step 0 2 3 ![(0x35bbbfb, 0xacb98), (0x1a8ddf8, 0x4183a), (0x13fd51d, 0xc9ab0), (0x1a8ddf8, 0x4231), (0x1a8ddf8, 0xacb89), (0x35bbbfb, 0xc9a3), (0x12fdd1d, 0x9c03a), (0x35bbbfb, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x156
    · exact n5x153
    · exact n5x156
    · exact n5x156
    · exact n5x146
    · exact n5x155
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x158 : Node false ends5 0x1acddac := by
  apply step 0 1 4 ![(0x12fdd1d, 0x829b4), (0x1a8ddf8, 0x90ac3), (0x183dcd0, 0x821b4), (0x12fdd1d, 0x30429), (0x1abcbfb, 0x4938a), (0x35bbbfb, 0x40392), (0x12fdd1d, 0x8b429), (0x1a8ddf8, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x155
    · exact n5x156
    · exact n5x157
    · exact n5x155
    · exact n5x150
    · exact n5x146
    · exact n5x155
    · exact n5x156

set_option maxHeartbeats 2000000 in
theorem n5x159 : Node false ends5 0x1acddfc := by
  apply step 0 2 3 ![(0x1a8ddf8, 0x43210), (0x35bbbfb, 0xa094b), (0x1acddac, 0x43210), (0x1abcbfb, 0x4293), (0x1abcbfb, 0x39a40), (0x13fd51d, 0x39a4), (0x1abcbfb, 0x34201), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x156
    · exact n5x146
    · exact n5x158
    · exact n5x150
    · exact n5x150
    · exact n5x153
    · exact n5x150
    · exact n5x155

set_option maxHeartbeats 2000000 in
theorem n5x160 : Node false ends5 0x12fc5e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x1abcbfb, 0x3094a), (0x1acddfc, 0x32498), (0x1abcbfb, 0x32409), (0x1abcbfb, 0x39402), (0x1abcbfb, 0x43021), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x150
    · exact n5x159
    · exact n5x150
    · exact n5x150
    · exact n5x150
    · exact n5x146
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x161 : Node false ends5 0x13fc5f5 := by
  apply step 0 1 2 ![(0x7b3c7, 0x394a0), (0x12dd1fd, 0x3a94), (0x1abcbfb, 0x30a49), (0x35bbbfb, 0x413a), (0x12fc5e5, 0x43210), (0x1abcbfb, 0x3094a), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x3a1c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x95
    · exact n5x81
    · exact n5x150
    · exact n5x146
    · exact n5x160
    · exact n5x150
    · exact n5x146
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x162 : Node false ends5 0x11bc5bb := by
  apply step 0 1 2 ![(0x13fc5f5, 0x34298), (0x13fc5f5, 0x39a4), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x413a), (0x13fc5f5, 0x24893), (0xfde820e8, 0xc1b8a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x161
    · exact n5x161
    · exact n5x146
    · exact n5x146
    · exact n5x161
    · exact n5x48
    · exact n5x146
    · exact n5x150

set_option maxHeartbeats 2000000 in
theorem n5x163 : Node false ends5 0x11bcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x13fc5f5, 0x14a83), (0x1abcbfb, 0x43210), (0x11bc5bb, 0x42310), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x43210), (0x11b4bfb, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x161
    · exact n5x150
    · exact n5x162
    · exact n5x146
    · exact n5x146
    · exact n5x146
    · exact n5x138

set_option maxHeartbeats 2000000 in
theorem n5x164 : Node false ends5 0x1fbb3b := by
  apply step 0 2 3 ![(0x13fc5f5, 0x18b24), (0x11bcbfb, 0x41302), (0x11bcbfb, 0x2184b), (0x13fc5f5, 0x42031), (0x35bbbfb, 0x41230), (0x13fc5f5, 0x43021), (0x1abcbfb, 0x2184b), (0x11bcbfb, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x161
    · exact n5x163
    · exact n5x163
    · exact n5x161
    · exact n5x146
    · exact n5x161
    · exact n5x150
    · exact n5x163

set_option maxHeartbeats 2000000 in
theorem n5x165 : Node false ends5 0x1adddfd := by
  apply step 1 2 3 ![(0x1acddfc, 0x43210), (0x35bbbfb, 0xa410b), (0x1fbb3b, 0x9024b), (0x35bbbfb, 0x43201), (0x35bbbfb, 0x43298), (0x13fc5f5, 0x3a94), (0x1abcbfb, 0x34201), (0x11bcbfb, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x159
    · exact n5x146
    · exact n5x164
    · exact n5x146
    · exact n5x146
    · exact n5x161
    · exact n5x150
    · exact n5x163

theorem n5x166 : Node false ends5 0xfbd08ac8 := by
  exact last_node (by decide +kernel)

theorem n5x167 : Node false ends5 0xcac8fb50 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x168 : Node false ends5 0x18fb3af := by
  apply step 0 1 4 ![(0x1adddfd, 0x829b4), (0xcac8fb50, 0x9bc8a), (0xfbd08ac8, 0xbc9a), (0x1adddfd, 0x130a4), (0x1adddfd, 0x84293), (0xcac8fb50, 0x8cba9), (0x35bbbfb, 0x1438a), (0x1adddfd, 0x14302)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x165
    · exact n5x167
    · exact n5x166
    · exact n5x165
    · exact n5x165
    · exact n5x167
    · exact n5x146
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x169 : Node false ends5 0x18bd5df := by
  apply step 1 2 3 ![(0x18fb3af, 0x3049a), (0x18fb3af, 0x413a8), (0x18fb3af, 0x42398), (0x1adddfd, 0x24183), (0x35bbbfb, 0x3904a), (0x35bbbfb, 0x31a40), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x168
    · exact n5x168
    · exact n5x168
    · exact n5x165
    · exact n5x146
    · exact n5x146
    · exact n5x146
    · exact n5x146

theorem n5x170 : Node false ends5 0xfdc8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x171 : Node false ends5 0x12f7737 := by
  apply step 0 2 3 ![(0x18bd5df, 0x120b4), (0x1adddfd, 0x1ac3), (0x18bd5df, 0x214b0), (0xfde8c0a8, 0xab98c), (0x18fb3af, 0x24138), (0x18fb3af, 0x1204b), (0x35bbbfb, 0x23418), (0xfdc8e0a8, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x169
    · exact n5x165
    · exact n5x169
    · exact n5x10
    · exact n5x168
    · exact n5x168
    · exact n5x146
    · exact n5x170

set_option maxHeartbeats 2000000 in
theorem n5x172 : Node false ends5 0x17af3f := by
  apply step 0 1 3 ![(0x12f7737, 0x43128), (0x18bd5df, 0x401ab), (0x1adddfd, 0x42301), (0x18bd5df, 0x14203), (0x18fb3af, 0x41320), (0x1adddfd, 0x340a1), (0x12f7737, 0x38421), (0x12f7737, 0x40321)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x171
    · exact n5x169
    · exact n5x165
    · exact n5x169
    · exact n5x168
    · exact n5x165
    · exact n5x171
    · exact n5x171

set_option maxHeartbeats 2000000 in
theorem n5x173 : Node false ends5 0x18fb3bf := by
  apply step 0 2 3 ![(0x12f7737, 0x18342), (0x18bd5df, 0x43021), (0x18fb3af, 0x43210), (0x1adddfd, 0x24093), (0x35bbbfb, 0x3814a), (0x18bd5df, 0x34102), (0x12f7737, 0x28431), (0x17af3f, 0x31240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x171
    · exact n5x169
    · exact n5x168
    · exact n5x165
    · exact n5x146
    · exact n5x169
    · exact n5x171
    · exact n5x172

set_option maxHeartbeats 2000000 in
theorem n5x174 : Node false ends5 0x187b1f7 := by
  apply step 0 1 4 ![(0x1adddfd, 0x38c12), (0x18fb3bf, 0x394a), (0x18fb3bf, 0x1384a), (0x1adddfd, 0x130c2), (0x1adddfd, 0x43821), (0x18fb3bf, 0x43012), (0x35bbbfb, 0x31a40), (0xfde820e8, 0xc2b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x165
    · exact n5x173
    · exact n5x173
    · exact n5x165
    · exact n5x165
    · exact n5x173
    · exact n5x146
    · exact n5x48

theorem n5x175 : Node false ends5 0xd810fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x176 : Node false ends5 0x13f8eae := by
  apply step 0 1 3 ![(0x1adddfd, 0x82bc1), (0x187b1f7, 0x32489), (0x187b1f7, 0x82c31), (0x1adddfd, 0x218b4), (0x18fb3bf, 0x38429), (0x18fb3bf, 0x32984), (0xd810fbd8, 0x3a094), (0x1adddfd, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x165
    · exact n5x174
    · exact n5x174
    · exact n5x165
    · exact n5x173
    · exact n5x173
    · exact n5x175
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x177 : Node false ends5 0x187b3f7 := by
  apply step 0 2 3 ![(0x13f8eae, 0xa18bc), (0x18fb3bf, 0x403a9), (0x18fb3bf, 0x43210), (0x13f8eae, 0x240b9), (0x1adddfd, 0x4389a), (0x187b1f7, 0x43210), (0x13f8eae, 0x24389), (0x1adddfd, 0x130c2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x176
    · exact n5x173
    · exact n5x173
    · exact n5x176
    · exact n5x165
    · exact n5x174
    · exact n5x176
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x178 : Node false ends5 0x18fb3ff := by
  apply step 0 1 2 ![(0x18fb3bf, 0x34a90), (0x35bbbfb, 0x30a41), (0x1adddfd, 0x43201), (0x187b3f7, 0x43210), (0x1adddfd, 0x34102), (0x187b3f7, 0x34120), (0x18fb3bf, 0x43210), (0x35bbbfb, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x173
    · exact n5x146
    · exact n5x165
    · exact n5x177
    · exact n5x165
    · exact n5x177
    · exact n5x173
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x179 : Node false ends5 0x1acf5ec := by
  apply step 0 1 4 ![(0x1adddfd, 0x9acb0), (0x1adddfd, 0x90ac3), (0x18fb3ff, 0x8123c), (0x1adddfd, 0xa09c3), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1a8ddf8, 0x43120), (0x1adddfd, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x165
    · exact n5x165
    · exact n5x178
    · exact n5x165
    · exact n5x178
    · exact n5x178
    · exact n5x156
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x180 : Node false ends5 0x12fdd8d := by
  apply step 1 2 3 ![(0x1acf5ec, 0x42318), (0x18fb3ff, 0x412b0), (0x18fb3ff, 0x24938), (0x1adddfd, 0x24183), (0x1adddfd, 0x24813), (0x1adddfd, 0x39a4), (0x35bbbfb, 0x23498), (0x1adddfd, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x179
    · exact n5x178
    · exact n5x178
    · exact n5x165
    · exact n5x165
    · exact n5x165
    · exact n5x146
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x181 : Node false ends5 0x18bd8fa := by
  apply step 1 2 3 ![(0x1acf5ec, 0x43120), (0x1adddfd, 0xa18b4), (0x18fb3ff, 0x42398), (0x12fdd8d, 0x41328), (0x18fb3ff, 0x3a489), (0x1acf5ec, 0x3a0c1), (0x1adddfd, 0x34201), (0x1adddfd, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x179
    · exact n5x165
    · exact n5x178
    · exact n5x180
    · exact n5x178
    · exact n5x179
    · exact n5x165
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x182 : Node false ends5 0x1acf5fc := by
  apply step 0 1 3 ![(0x1acf5ec, 0x43210), (0x35bbbfb, 0x40392), (0x12fdd8d, 0x8b41a), (0x18fb3ff, 0x1a4b), (0x18fb3ff, 0x93a48), (0x13fd51d, 0x39a4), (0x18bd8fa, 0x34102), (0x12fdd8d, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x179
    · exact n5x146
    · exact n5x180
    · exact n5x178
    · exact n5x178
    · exact n5x153
    · exact n5x181
    · exact n5x180

set_option maxHeartbeats 2000000 in
theorem n5x183 : Node false ends5 0x183ddd0 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x1acf5fc, 0x42839), (0x1acf5fc, 0x42398), (0x1acf5fc, 0x4231), (0x1acf5fc, 0x34021), (0x18fb3ff, 0xa31c), (0x18fb3ff, 0x34210), (0x1acf5fc, 0x3924)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x57
    · exact n5x182
    · exact n5x182
    · exact n5x182
    · exact n5x182
    · exact n5x178
    · exact n5x178
    · exact n5x182

set_option maxHeartbeats 2000000 in
theorem n5x184 : Node false ends5 0x1acfdac := by
  apply step 0 1 4 ![(0x1acf5fc, 0x98cb2), (0x1acf5fc, 0x90ca3), (0x183ddd0, 0x821b4), (0x1acf5fc, 0x43210), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1acf5fc, 0x4812b), (0x1acf5fc, 0x42318)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x182
    · exact n5x182
    · exact n5x183
    · exact n5x182
    · exact n5x178
    · exact n5x178
    · exact n5x182
    · exact n5x182

theorem n5x185 : Node false ends5 0xe8e801e8 := by
  exact last_node (by decide +kernel)

theorem n5x186 : Node false ends5 0x77786008 := by
  exact last_node (by decide +kernel)

theorem n5x187 : Node false ends5 0xe2c0fea8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x188 : Node false ends5 0x1a8a9fc := by
  apply step 1 2 4 ![(0xe8e801e8, 0x1a0bc), (0x1acf5fc, 0xabc98), (0x1acf5fc, 0x9bca8), (0xe2c0fea8, 0x4ab09), (0x18fb3ff, 0x4a398), (0x1adddfd, 0x34120), (0x1adddfd, 0x34210), (0x77786008, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x185
    · exact n5x182
    · exact n5x182
    · exact n5x187
    · exact n5x178
    · exact n5x165
    · exact n5x165
    · exact n5x186

theorem n5x189 : Node false ends5 0x7f486028 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x190 : Node false ends5 0x12c7770 := by
  apply step 0 2 3 ![(0x1acfdac, 0xba89c), (0x1acf5fc, 0x41230), (0x1acf5fc, 0x42318), (0x1a8a9fc, 0x4239), (0x1acfdac, 0x34892), (0x1acf5fc, 0x43210), (0x35bbbfb, 0x1302c), (0x7f486028, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x184
    · exact n5x182
    · exact n5x182
    · exact n5x188
    · exact n5x184
    · exact n5x182
    · exact n5x146
    · exact n5x189

set_option maxHeartbeats 2000000 in
theorem n5x191 : Node false ends5 0x1a9acfc := by
  apply step 0 1 3 ![(0x1acf5fc, 0x4812b), (0x1adddfd, 0x34210), (0x12c7770, 0x82143), (0x1acf5fc, 0x34210), (0x18fb3ff, 0x394a8), (0x1adddfd, 0x43210), (0x1a8a9fc, 0x34210), (0x1adddfd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x182
    · exact n5x165
    · exact n5x190
    · exact n5x182
    · exact n5x178
    · exact n5x165
    · exact n5x188
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x192 : Node false ends5 0x1acadfc := by
  apply step 0 1 3 ![(0x35bbbfb, 0x42381), (0x1adddfd, 0x940b2), (0x1acfdac, 0x43120), (0x1adddfd, 0x41230), (0x18fb3ff, 0x94a38), (0x1adddfd, 0x43210), (0x1a9acfc, 0x34210), (0x1acf5fc, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x146
    · exact n5x165
    · exact n5x184
    · exact n5x165
    · exact n5x178
    · exact n5x165
    · exact n5x191
    · exact n5x182

set_option maxHeartbeats 2000000 in
theorem n5x193 : Node false ends5 0x1acfdfc := by
  apply step 0 2 3 ![(0x1acf5fc, 0x4821b), (0x35bbbfb, 0xa094b), (0x1acfdac, 0x43210), (0x18fb3ff, 0x40293), (0x18fb3ff, 0x493a8), (0x1acf5fc, 0x43210), (0x1acadfc, 0x43210), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x182
    · exact n5x146
    · exact n5x184
    · exact n5x178
    · exact n5x178
    · exact n5x182
    · exact n5x192
    · exact n5x155

set_option maxHeartbeats 2000000 in
theorem n5x194 : Node false ends5 0x1a9fca8 := by
  apply step 1 2 3 ![(0x1acfdfc, 0x4821b), (0x1adddfd, 0xa09b4), (0x1adddfd, 0x90ab4), (0x7f684068, 0xc3a90), (0x1acfdfc, 0x84213), (0x1adddfd, 0xac938), (0x1adddfd, 0x9ca38), (0x7f684068, 0xba9c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x193
    · exact n5x165
    · exact n5x165
    · exact n5x44
    · exact n5x193
    · exact n5x165
    · exact n5x165
    · exact n5x44

set_option maxHeartbeats 2000000 in
theorem n5x195 : Node false ends5 0x1adfcac := by
  apply step 0 1 3 ![(0x1acfdfc, 0x43210), (0x1adddfd, 0x9bc02), (0x1a9fca8, 0x43210), (0x1adddfd, 0x41032), (0x18fb3ff, 0x3948a), (0x1adddfd, 0x43210), (0x1acfdfc, 0x34120), (0x1adddfd, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x193
    · exact n5x165
    · exact n5x194
    · exact n5x165
    · exact n5x178
    · exact n5x165
    · exact n5x193
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x196 : Node false ends5 0x13cabac := by
  apply step 0 1 4 ![(0x7f684068, 0xcba9), (0x1adfcac, 0x34210), (0x7f684068, 0xca9b), (0x1adddfd, 0x21cb0), (0x1adfcac, 0x43a01), (0x7f684068, 0xc0ab9), (0x7f486028, 0xc0ba9), (0x7f684068, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x44
    · exact n5x195
    · exact n5x44
    · exact n5x165
    · exact n5x195
    · exact n5x44
    · exact n5x189
    · exact n5x44

set_option maxHeartbeats 2000000 in
theorem n5x197 : Node false ends5 0x13cafac := by
  apply step 0 1 3 ![(0x1adfcac, 0x82bc1), (0x1adfcac, 0x2831c), (0x1acfdfc, 0x41328), (0x1adfcac, 0x14230), (0x1adfcac, 0x43a01), (0x1adfcac, 0x34210), (0x13cabac, 0x43210), (0x35bbbfb, 0x31420)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x195
    · exact n5x193
    · exact n5x195
    · exact n5x195
    · exact n5x195
    · exact n5x196
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x198 : Node false ends5 0x183ddd1 := by
  apply step 0 2 3 ![(0x1adfcac, 0xab18c), (0x1adfcac, 0x9ac3), (0x1adfcac, 0x24938), (0x1adfcac, 0x42183), (0x13cafac, 0x43928), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x13cafac, 0x923c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x195
    · exact n5x195
    · exact n5x195
    · exact n5x197
    · exact n5x178
    · exact n5x178
    · exact n5x197

set_option maxHeartbeats 2000000 in
theorem n5x199 : Node false ends5 0x1afbcac := by
  apply step 1 2 3 ![(0x1adfcac, 0x43210), (0x13cafac, 0x8142b), (0x1adfcac, 0x2841b), (0x35bbbfb, 0x2184b), (0x1adfcac, 0x34a01), (0x183ddd1, 0x314a8), (0x1adfcac, 0x82cb1), (0x13cafac, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x197
    · exact n5x195
    · exact n5x146
    · exact n5x195
    · exact n5x198
    · exact n5x195
    · exact n5x197

set_option maxHeartbeats 2000000 in
theorem n5x200 : Node false ends5 0x18bf5c5 := by
  apply step 0 1 3 ![(0x183ddd0, 0x42839), (0x1adfcac, 0xa9c3), (0x35bbbfb, 0x28b49), (0x1afbcac, 0x14a38), (0x1afbcac, 0x43281), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x34120), (0x1acfdfc, 0x3a14)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x183
    · exact n5x195
    · exact n5x146
    · exact n5x199
    · exact n5x199
    · exact n5x178
    · exact n5x178
    · exact n5x193

set_option maxHeartbeats 2000000 in
theorem n5x201 : Node false ends5 0x359e248 := by
  apply step 1 2 4 ![(0x1adfcac, 0xc9a8b), (0x18bf5c5, 0xcba90), (0x18bf5c5, 0x92c03), (0x18bf5c5, 0x83c12), (0x18bf5c5, 0x384a9), (0x18bf5c5, 0x4103a), (0x18bf5c5, 0x294b8), (0x1adfcac, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x200
    · exact n5x200
    · exact n5x200
    · exact n5x200
    · exact n5x200
    · exact n5x200
    · exact n5x195

set_option maxHeartbeats 2000000 in
theorem n5x202 : Node false ends5 0x359f258 := by
  apply step 0 1 4 ![(0x359e248, 0x43210), (0x1adfcac, 0x90cb2), (0x1acfdfc, 0x138a4), (0x1adfcac, 0x1a38c), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x43021), (0x1adfcac, 0x14832), (0x18bf5c5, 0x4103a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x201
    · exact n5x195
    · exact n5x193
    · exact n5x195
    · exact n5x199
    · exact n5x195
    · exact n5x195
    · exact n5x200

set_option maxHeartbeats 2000000 in
theorem n5x203 : Node false ends5 0x359f3c8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xb9ac0), (0x18bf5c5, 0x4012b), (0x18bf5c5, 0x184ab), (0x359f258, 0x42301), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x4923), (0x35bbbfb, 0x1384a), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x200
    · exact n5x200
    · exact n5x202
    · exact n5x199
    · exact n5x195
    · exact n5x146
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x204 : Node false ends5 0x35ad9d8 := by
  apply step 0 3 4 ![(0x359f3c8, 0x9c0b2), (0x359f3c8, 0xab8c1), (0x1adfcac, 0xa8cb1), (0x18bf5c5, 0x3104a), (0x18bf5c5, 0x42839), (0x1adfcac, 0x90bc2), (0x1afbcac, 0x43812), (0x1afbcac, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x203
    · exact n5x203
    · exact n5x195
    · exact n5x200
    · exact n5x200
    · exact n5x195
    · exact n5x199
    · exact n5x199

set_option maxHeartbeats 2000000 in
theorem n5x205 : Node false ends5 0x3d9fad8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xa8bc1), (0x18bf5c5, 0xa1b84), (0x35ad9d8, 0x8ac1b), (0x359f3c8, 0x42301), (0x1afbcac, 0x34812), (0x1adfcac, 0x43021), (0x35bbbfb, 0x31482), (0x35ad9d8, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x195
    · exact n5x200
    · exact n5x204
    · exact n5x203
    · exact n5x199
    · exact n5x195
    · exact n5x146
    · exact n5x204

set_option maxHeartbeats 2000000 in
theorem n5x206 : Node false ends5 0x183ddd3 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x3d9fad8, 0x9c3a), (0x1acfdfc, 0x42398), (0x18fb3ff, 0x42103), (0x1adddfd, 0x34812), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x1adddfd, 0x14a83)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x57
    · exact n5x205
    · exact n5x193
    · exact n5x178
    · exact n5x165
    · exact n5x178
    · exact n5x178
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x207 : Node false ends5 0x18bf5cf := by
  apply step 0 1 2 ![(0x183ddd3, 0x42839), (0x1adddfd, 0x43120), (0x35bbbfb, 0x31a40), (0x183ddd3, 0x43120), (0x1adddfd, 0x34012), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x24839), (0x1adddfd, 0x24983)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x206
    · exact n5x165
    · exact n5x146
    · exact n5x206
    · exact n5x165
    · exact n5x178
    · exact n5x178
    · exact n5x165

set_option maxHeartbeats 2000000 in
theorem n5x208 : Node false ends5 0x3dddfdd := by
  apply step 0 2 4 ![(0x3d9fad8, 0x34128), (0x1acfdfc, 0x9cb2), (0x18bf5cf, 0x293c0), (0x1adddfd, 0x29c3), (0x1acfdfc, 0x43812), (0x18fb3ff, 0x4039a), (0x1adddfd, 0x42389), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x205
    · exact n5x193
    · exact n5x207
    · exact n5x165
    · exact n5x193
    · exact n5x178
    · exact n5x165
    · exact n5x146

set_option maxHeartbeats 2000000 in
theorem n5x209 : Node false ends5 0x11f7377 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x3dddfdd, 0xa1b4), (0x3dddfdd, 0x24390), (0x3dddfdd, 0x134a0), (0x3dddfdd, 0x34290), (0xfde8c0a8, 0xba98c), (0xe2c0fea8, 0xb9ca), (0xac20fee8, 0x1bca8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x208
    · exact n5x208
    · exact n5x208
    · exact n5x10
    · exact n5x187
    · exact n5x34

theorem n5x210 : Node false ends5 0xfde8a0c8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x211 : Node false ends5 0x17abbf := by
  apply step 1 2 3 ![(0x3dddfdd, 0x83429), (0x11f7377, 0x81342), (0x11f7377, 0x82341), (0x11f7377, 0x34821), (0x3dddfdd, 0x382c1), (0xfde8a0c8, 0xc09ba), (0xfde8a0c8, 0xc0ab9), (0xd840fee8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x209
    · exact n5x209
    · exact n5x209
    · exact n5x208
    · exact n5x210
    · exact n5x210
    · exact n5x15

set_option maxHeartbeats 2000000 in
theorem n5x212 : Node false ends5 0x172fbf := by
  apply step 0 1 3 ![(0x11f7377, 0x43928), (0x3dddfdd, 0x403a1), (0xfde8a0c8, 0x9bca0), (0x11f7377, 0x43021), (0x3dddfdd, 0x41203), (0x11f7377, 0x40132), (0x17abbf, 0x43210), (0xfde8a0c8, 0xa8bc9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x209
    · exact n5x208
    · exact n5x210
    · exact n5x209
    · exact n5x208
    · exact n5x209
    · exact n5x211
    · exact n5x210

set_option maxHeartbeats 2000000 in
theorem n5x213 : Node false ends5 0x12f773f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x3dddfdd, 0x13402), (0x17abbf, 0x2410b), (0x3dddfdd, 0x124b8), (0x12f753f, 0x43210), (0x172fbf, 0x21348), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x208
    · exact n5x211
    · exact n5x208
    · exact n5x71
    · exact n5x212
    · exact n5x209

set_option maxHeartbeats 2000000 in
theorem n5x214 : Node false ends5 0x1faebf := by
  apply step 0 1 4 ![(0x12f773f, 0x34821), (0x12f773f, 0x39420), (0x12f773f, 0x38421), (0x12f773f, 0x24103), (0x12f773f, 0x83249), (0x3dddfdd, 0x28314), (0x12f773f, 0x41382), (0x3dddfdd, 0x41203)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x213
    · exact n5x213
    · exact n5x213
    · exact n5x213
    · exact n5x213
    · exact n5x208
    · exact n5x213
    · exact n5x208

set_option maxHeartbeats 2000000 in
theorem n5x215 : Node false ends5 0x18fbbbf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x813c2), (0x183ddd3, 0x43201), (0x18fb3bf, 0x42389), (0x1faebf, 0x2418b), (0x1faebf, 0x3481a), (0x18bd5df, 0x34102), (0x12f773f, 0x28431), (0x12f773f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x206
    · exact n5x173
    · exact n5x214
    · exact n5x214
    · exact n5x169
    · exact n5x213
    · exact n5x213

set_option maxHeartbeats 2000000 in
theorem n5x216 : Node false ends5 0x11babbf := by
  apply step 1 2 3 ![(0x7f684068, 0xc0ba9), (0x18fbbbf, 0x1483a), (0x18fbbbf, 0x24839), (0xfde8a0c8, 0xc0a9b), (0x18fbbbf, 0x34829), (0xfde8a0c8, 0xc0b9a), (0x18fbbbf, 0x34210), (0xd840fee8, 0x4b9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x44
    · exact n5x215
    · exact n5x215
    · exact n5x210
    · exact n5x215
    · exact n5x210
    · exact n5x215
    · exact n5x15

theorem n5x217 : Node false ends5 0x5e48eca0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x218 : Node false ends5 0x11b577f := by
  apply step 1 2 3 ![(0x5e48eca0, 0x9cb8a), (0x18fbbbf, 0x1403a), (0x11babbf, 0x42138), (0x18fbbbf, 0x14238), (0x11babbf, 0x43128), (0x18fbbbf, 0x14328), (0xe2c0fea8, 0x1bc8a), (0xfee8e088, 0xc89ba)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x217
    · exact n5x215
    · exact n5x216
    · exact n5x215
    · exact n5x216
    · exact n5x215
    · exact n5x187
    · exact n5x31

set_option maxHeartbeats 2000000 in
theorem n5x219 : Node false ends5 0x1b2fbf := by
  apply step 0 1 3 ![(0x11b577f, 0x48132), (0x5e48eca0, 0xcba9), (0x11b577f, 0x14283), (0x18fbbbf, 0x1428b), (0x11b577f, 0x34281), (0x18fbbbf, 0x34289), (0x11b577f, 0x43128), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x218
    · exact n5x217
    · exact n5x218
    · exact n5x215
    · exact n5x218
    · exact n5x215
    · exact n5x218
    · exact n5x55

set_option maxHeartbeats 2000000 in
theorem n5x220 : Node false ends5 0x11f737f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x18fbbbf, 0xa41b), (0x18fbbbf, 0x24138), (0x3dddfdd, 0x134a0), (0x18fbbbf, 0x34128), (0x11babbf, 0x3104a), (0x1b2fbf, 0x31248), (0x11b577f, 0x34012)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x215
    · exact n5x215
    · exact n5x208
    · exact n5x215
    · exact n5x216
    · exact n5x219
    · exact n5x218

theorem n5x221 : Node false ends5 0xfde8e440 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x222 : Node false ends5 0x11b2bff := by
  apply step 0 1 2 ![(0x11f737f, 0x38241), (0x3dddfdd, 0x32410), (0x3dddfdd, 0x42301), (0x11f737f, 0x40213), (0x11f737f, 0x32148), (0x18fbbbf, 0x24310), (0x11f737f, 0x14832), (0xfde8e440, 0x9cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x220
    · exact n5x208
    · exact n5x208
    · exact n5x220
    · exact n5x220
    · exact n5x215
    · exact n5x220
    · exact n5x221

set_option maxHeartbeats 2000000 in
theorem n5x223 : Node false ends5 0x12f777f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x18fbbbf, 0x24138), (0x11f737f, 0x42301), (0x18fbbbf, 0x42318), (0x12f757f, 0x43210), (0x11b2bff, 0x23418), (0x11f737f, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x215
    · exact n5x220
    · exact n5x215
    · exact n5x79
    · exact n5x222
    · exact n5x220

set_option maxHeartbeats 2000000 in
theorem n5x224 : Node false ends5 0x12f5f3f := by
  apply step 0 1 3 ![(0x3dddfdd, 0x41238), (0x12f777f, 0x24b09), (0x12f777f, 0x43120), (0x12f777f, 0x14203), (0x3dddfdd, 0x214b8), (0x12f777f, 0x34021), (0x12f777f, 0x31428), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x223
    · exact n5x223
    · exact n5x223
    · exact n5x208
    · exact n5x223
    · exact n5x223
    · exact n5x209

set_option maxHeartbeats 2000000 in
theorem n5x225 : Node false ends5 0x13c5f5c := by
  apply step 0 1 3 ![(0x3dddfdd, 0xb9ca0), (0x3dddfdd, 0x4201b), (0x12f777f, 0x43120), (0x12f5f3f, 0x43012), (0x12f5f3f, 0x34201), (0x12f777f, 0x34021), (0x12f777f, 0x21034), (0x12f777f, 0x3214)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x223
    · exact n5x224
    · exact n5x224
    · exact n5x223
    · exact n5x223
    · exact n5x223

set_option maxHeartbeats 2000000 in
theorem n5x226 : Node false ends5 0x1acbbbc := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4183a), (0x3dddfdd, 0x1348a), (0x3dddfdd, 0x42839), (0x12f777f, 0x4920b), (0x12f5f3f, 0x4983a), (0x18fbbbf, 0x3148a), (0x13c5f5c, 0x82314), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x208
    · exact n5x223
    · exact n5x224
    · exact n5x215
    · exact n5x225
    · exact n5x223

set_option maxHeartbeats 2000000 in
theorem n5x227 : Node false ends5 0x1afbbbf := by
  apply step 1 2 3 ![(0x1acbbbc, 0x43210), (0x12f5f3f, 0x18432), (0x18bd5df, 0x24893), (0x12f777f, 0x42318), (0x3dddfdd, 0x82413), (0x18fbbbf, 0x34120), (0x12f5f3f, 0x28341), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x226
    · exact n5x224
    · exact n5x169
    · exact n5x223
    · exact n5x208
    · exact n5x215
    · exact n5x224
    · exact n5x223

set_option maxHeartbeats 2000000 in
theorem n5x228 : Node false ends5 0x11bcddf := by
  apply step 0 2 3 ![(0x7f684068, 0xc1ba8), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x2490b), (0xfde820e8, 0xc1a8b), (0x1afbbbf, 0x3490a), (0xfde820e8, 0xc1b8a), (0xd810fbd8, 0x3ac89), (0x3dddfdd, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x44
    · exact n5x227
    · exact n5x227
    · exact n5x48
    · exact n5x227
    · exact n5x48
    · exact n5x175
    · exact n5x208

set_option maxHeartbeats 2000000 in
theorem n5x229 : Node false ends5 0x19bcddf := by
  apply step 0 2 4 ![(0x3dddfdd, 0xa81c3), (0x3dddfdd, 0x92c3), (0x1afbbbf, 0x2831c), (0x11b4bfb, 0x32049), (0x3dddfdd, 0x483a9), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x24938), (0x11bcddf, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x227
    · exact n5x138
    · exact n5x208
    · exact n5x227
    · exact n5x227
    · exact n5x228

set_option maxHeartbeats 2000000 in
theorem n5x230 : Node false ends5 0x19bcfdf := by
  apply step 0 1 3 ![(0x19bcddf, 0x4821b), (0x1afbbbf, 0x34201), (0x3dddfdd, 0x23498), (0x19bcddf, 0x2049b), (0x3dddfdd, 0x29304), (0x19bcddf, 0x43210), (0x19bcddf, 0x23498), (0x3dddfdd, 0x20394)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x229
    · exact n5x227
    · exact n5x208
    · exact n5x229
    · exact n5x208
    · exact n5x229
    · exact n5x229
    · exact n5x208

theorem n5x231 : Node false ends5 0xfde8c580 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x232 : Node false ends5 0x11fa3bf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x304a1), (0x3dddfdd, 0x34201), (0xfde8c580, 0xb98a4), (0x19bcfdf, 0x38412), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x43120), (0xfde8c580, 0x9cab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x230
    · exact n5x208
    · exact n5x208
    · exact n5x231
    · exact n5x230
    · exact n5x230
    · exact n5x227
    · exact n5x231

set_option maxHeartbeats 2000000 in
theorem n5x233 : Node false ends5 0x11f8bbf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x34210), (0x3dddfdd, 0x34201), (0x11fa3bf, 0x1302c), (0x11fa3bf, 0x83241), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x34210), (0x11fa3bf, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x230
    · exact n5x208
    · exact n5x208
    · exact n5x232
    · exact n5x232
    · exact n5x230
    · exact n5x227
    · exact n5x232

theorem n5x234 : Node false ends5 0xfee880e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5x235 : Node false ends5 0x11b1bff := by
  apply step 0 1 2 ![(0x11f8bbf, 0x14382), (0x19bcfdf, 0x4392), (0x19bcfdf, 0x14382), (0xfee880e8, 0x9acb8), (0x11f8bbf, 0x24389), (0x3dddfdd, 0x41382), (0xfee880e8, 0x98abc), (0x1afbbbf, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x233
    · exact n5x230
    · exact n5x230
    · exact n5x234
    · exact n5x233
    · exact n5x208
    · exact n5x234
    · exact n5x227

set_option maxHeartbeats 2000000 in
theorem n5x236 : Node false ends5 0x11fabbf := by
  apply step 1 2 3 ![(0x19bcfdf, 0x43201), (0x1afbbbf, 0x1483a), (0x1afbbbf, 0x2481b), (0x11fa3bf, 0x42310), (0x1afbbbf, 0x3481a), (0x11fa3bf, 0x43210), (0x11f8bbf, 0x43210), (0x11b1bff, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x230
    · exact n5x227
    · exact n5x227
    · exact n5x232
    · exact n5x227
    · exact n5x232
    · exact n5x233
    · exact n5x235

set_option maxHeartbeats 2000000 in
theorem n5x237 : Node false ends5 0x11fbbbf := by
  apply step 0 2 3 ![(0x19bcfdf, 0x814b2), (0x19bcfdf, 0x43102), (0x1afbbbf, 0x43210), (0x11fb1bf, 0x42310), (0x1afbbbf, 0x42310), (0x11fb1bf, 0x43210), (0x11fabbf, 0x43210), (0x11b1bff, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x230
    · exact n5x230
    · exact n5x227
    · exact n5x64
    · exact n5x227
    · exact n5x64
    · exact n5x236
    · exact n5x235

set_option maxHeartbeats 2000000 in
theorem n5x238 : Node false ends5 0x1f3fbf := by
  apply step 0 1 3 ![(0x11fbbbf, 0x43829), (0x19bcfdf, 0x43298), (0x19bcfdf, 0x12483), (0x11fbbbf, 0x42013), (0x11fbbbf, 0x34829), (0x19bcfdf, 0x34298), (0x11fbbbf, 0x43210), (0x1afbbbf, 0x21438)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x237
    · exact n5x230
    · exact n5x230
    · exact n5x237
    · exact n5x237
    · exact n5x230
    · exact n5x237
    · exact n5x227

set_option maxHeartbeats 2000000 in
theorem n5x239 : Node false ends5 0x18bd39b := by
  apply step 0 2 3 ![(0x3dddfdd, 0xb8412), (0x11fbbbf, 0xa104b), (0x3dddfdd, 0x824b1), (0x11fbbbf, 0x24b10), (0x11fbbbf, 0x43812), (0x1afbbbf, 0x42398), (0x11fbbbf, 0x1834a), (0x11fbbbf, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x237
    · exact n5x208
    · exact n5x237
    · exact n5x237
    · exact n5x227
    · exact n5x237
    · exact n5x237

set_option maxHeartbeats 2000000 in
theorem n5x240 : Node false ends5 0x18bd9fb := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x19bcfdf, 0x94a3), (0x18bd39b, 0x42389), (0x11fbbbf, 0x42301), (0x11fbbbf, 0x34a89), (0x3dddfdd, 0x42983), (0x11fbbbf, 0x23489), (0x12db1fd, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x230
    · exact n5x239
    · exact n5x237
    · exact n5x237
    · exact n5x208
    · exact n5x237
    · exact n5x82

set_option maxHeartbeats 2000000 in
theorem n5x241 : Node false ends5 0x11bb1ff := by
  apply step 0 1 2 ![(0x1f3fbf, 0x34a81), (0x3dddfdd, 0x41320), (0x3dddfdd, 0x42301), (0x11fbbbf, 0x41302), (0x11fbbbf, 0x24839), (0x11fbbbf, 0x43201), (0x11fbbbf, 0x43210), (0x1f3fbf, 0x13428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x238
    · exact n5x208
    · exact n5x208
    · exact n5x237
    · exact n5x237
    · exact n5x237
    · exact n5x237
    · exact n5x238

set_option maxHeartbeats 2000000 in
theorem n5x242 : Node false ends5 0x1afbfbf := by
  apply step 0 1 3 ![(0x19bcfdf, 0x824b1), (0x18bd9fb, 0x42398), (0x3dddfdd, 0x182b4), (0x11bb1ff, 0x41320), (0x1f3fbf, 0x34829), (0x19bcfdf, 0x34201), (0x1afbbbf, 0x43210), (0x11fbbbf, 0x34120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x230
    · exact n5x240
    · exact n5x208
    · exact n5x241
    · exact n5x238
    · exact n5x230
    · exact n5x227
    · exact n5x237

set_option maxHeartbeats 2000000 in
theorem n5x243 : Node false ends5 0x359f3d9 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x1afbfbf, 0x14a03), (0x1afbfbf, 0x24903), (0x3dddfdd, 0x134a0), (0x1afbfbf, 0x34182), (0x12dcdad, 0x43021), (0x3dddfdd, 0x183a4), (0x1afbfbf, 0x2349)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x242
    · exact n5x242
    · exact n5x208
    · exact n5x242
    · exact n5x52
    · exact n5x208
    · exact n5x242

set_option maxHeartbeats 2000000 in
theorem n5x244 : Node false ends5 0x12fc5ef := by
  apply step 0 1 4 ![(0x3dddfdd, 0x34218), (0x3dddfdd, 0x24310), (0x1afbfbf, 0x28439), (0x1afbfbf, 0x30429), (0x1afbfbf, 0x43821), (0x1afbfbf, 0x42031), (0x3dddfdd, 0x39204), (0x3dddfdd, 0x29384)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x208
    · exact n5x242
    · exact n5x242
    · exact n5x242
    · exact n5x242
    · exact n5x208
    · exact n5x208

set_option maxHeartbeats 2000000 in
theorem n5x245 : Node false ends5 0x35bfb5b := by
  apply step 0 1 3 ![(0x3dddfdd, 0x4290b), (0x359f3d9, 0x42301), (0x12fc5ef, 0x41238), (0x18bf1fb, 0x14a03), (0x1afbfbf, 0x34812), (0x1afbfbf, 0x34021), (0x35abbfa, 0x1384a), (0x1afbfbf, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x243
    · exact n5x244
    · exact n5x63
    · exact n5x242
    · exact n5x242
    · exact n5x134
    · exact n5x242

set_option maxHeartbeats 2000000 in
theorem n5x246 : Node false ends5 0x161efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x439a0), (0x35bfb5b, 0x40a39), (0x35bfb5b, 0x41a38), (0x35bfb5b, 0x431a0), (0x35bfb5b, 0x32948), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x5e48eca0, 0xac9b8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x242
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x217

set_option maxHeartbeats 2000000 in
theorem n5x247 : Node false ends5 0x1e36fe := by
  apply step 0 2 3 ![(0x1afbfbf, 0x43a90), (0x161efe, 0x43102), (0x35bfb5b, 0x42839), (0x35bfb5b, 0x43290), (0x35bfb5b, 0x3184a), (0x35bfb5b, 0x30a49), (0x1afbfbf, 0x349a0), (0x161efe, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x242
    · exact n5x246
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x242
    · exact n5x246

set_option maxHeartbeats 2000000 in
theorem n5x248 : Node false ends5 0x1e3efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x438a1), (0x35bfb5b, 0x4093a), (0x35bfb5b, 0x1284b), (0x35bfb5b, 0x431a0), (0x1afbfbf, 0x348a1), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x1e36fe, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x242
    · exact n5x245
    · exact n5x245
    · exact n5x245
    · exact n5x242
    · exact n5x245
    · exact n5x245
    · exact n5x247

set_option maxHeartbeats 2000000 in
theorem n5x249 : Node false ends5 0x19b9bdf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4310a), (0x1afbfbf, 0x43021), (0x1afbfbf, 0x8214b), (0x11b95bf, 0x42310), (0x1e3efe, 0x3481a), (0x1afbfbf, 0x34021), (0x1afbfbf, 0x34201), (0x11b9bdf, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x208
    · exact n5x242
    · exact n5x242
    · exact n5x17
    · exact n5x248
    · exact n5x242
    · exact n5x242
    · exact n5x136

set_option maxHeartbeats 2000000 in
theorem n5x250 : Node false ends5 0x11a37fa := by
  apply step 0 1 2 ![(0x19b9bdf, 0x4381a), (0x35bfb5b, 0x90a4b), (0x35bfb5b, 0x1384a), (0x19b9bdf, 0x4183a), (0x19b9bdf, 0x4281b), (0x1afbfbf, 0x41328), (0x35bfb5b, 0x1284b), (0x5e48eca0, 0x8cb9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5x249
    · exact n5x245
    · exact n5x245
    · exact n5x249
    · exact n5x249
    · exact n5x242
    · exact n5x245
    · exact n5x217

end NineVC
