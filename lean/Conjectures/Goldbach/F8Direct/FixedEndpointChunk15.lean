import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs23
import Conjectures.Goldbach.F8Direct.FixedTrigs24
import Conjectures.Goldbach.F8Direct.FixedTrigs25

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes15 : List Box := [
  ⟨⟨5512676973336, 5512816114431⟩, ⟨-4635469951899, -4635322486830⟩⟩,
  ⟨⟨-7006773556050, -7006593605615⟩, ⟨1545774341009, 1545866385226⟩⟩,
  ⟨⟨6885177395707, 6885393773896⟩, ⟨1919807873686, 1919909318260⟩⟩,
  ⟨⟨-5122081090316, -5121860461662⟩, ⟨-4947007119749, -4946858100356⟩⟩,
  ⟨⟨2094421368747, 2094498018391⟩, ⟨6777632997330, 6777811237833⟩⟩,
  ⟨⟨1475261175959, 1475337527098⟩, ⟨-6911608478200, -6911431833804⟩⟩,
  ⟨⟨-4680685730712, -4680468338863⟩, ⟨5259471379169, 5259634126571⟩⟩,
  ⟨⟨6658498924189, 6658749701349⟩, ⟨-2205103150511, -2204977143306⟩⟩,
  ⟨⟨-6833351406093, -6833137879520⟩, ⟨-1462477310994, -1462366329102⟩⟩,
  ⟨⟨5102139861544, 5102246744316⟩, ⟨4736580175313, 4736660611968⟩⟩,
  ⟨⟨-1905829490562, -1905743173288⟩, ⟨-6669120199284, -6668875594815⟩⟩,
  ⟨⟨-1860303043654, -1860212708710⟩, ⟨6654944140474, 6655219709559⟩⟩,
  ⟨⟨5081099534280, 5081240137206⟩, ⟨-4645364188003, -4645274185706⟩⟩,
  ⟨⟨-6752834100097, -6752623129557⟩, ⟨1203271818454, 1203366819817⟩⟩,
  ⟨⟨6308641132963, 6308862395548⟩, ⟨2626759775216, 2626964338732⟩⟩,
  ⟨⟨-3837530924039, -3837398264304⟩, ⟨-5624238485108, -5624122769562⟩⟩,
  ⟨⟨99755438756, 99843112266⟩, ⟨6782793531933, 6783000011249⟩⟩,
  ⟨⟨3680466579475, 3680575567487⟩, ⟨-5668838724593, -5668672486064⟩⟩,
  ⟨⟨-6208133108606, -6207945438847⟩, ⟨2609164558310, 2609225571507⟩⟩,
  ⟨⟨6567965371298, 6568307007213⟩, ⟨1369994985347, 1370117354862⟩⟩,
  ⟨⟨-4582273048931, -4582192233040⟩, ⟨-4867659070964, -4867553199948⟩⟩,
  ⟨⟨921966489494, 922074856219⟩, ⟨6596577790843, 6596818406588⟩⟩,
  ⟨⟨3087121655062, 3087285976415⟩, ⟨-5875014259762, -5874864102305⟩⟩,
  ⟨⟨-5931467967715, -5931280233496⟩, ⟨2923404273047, 2923571075368⟩⟩,
  ⟨⟨6485395911840, 6485569080897⟩, ⟨1162613771733, 1162685276088⟩⟩
]

def chunkBox15 : Box := ⟨⟨5239324345875, 5243344545830⟩, ⟨-1343109527203, -1339467988170⟩⟩

private theorem chunk15_eq : sumBoxes chunkBoxes15 = chunkBox15 := by decide

private theorem pair_375 : Encloses ⟨⟨5512676973336, 5512816114431⟩, ⟨-4635469951899, -4635322486830⟩⟩ (paired 375) := by
  let box1 : Box := ⟨mulBoundsE ⟨8388235148791, 8388235148792⟩ ⟨-70958347644389, -70955446017570⟩, negBoundsE (mulBoundsE ⟨8388235148791, 8388235148792⟩ ⟨272384049797140, 272384823412540⟩)⟩
  have h1 : Encloses box1 (value 1126) := by
    exact endpoint_power_boxE (n := 1126) (Nat.succ_pos 1125)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig1126.1 FixedTrigs.trig1126.2
  let box2 : Box := ⟨mulBoundsE ⟨8384512834364, 8384512834365⟩ ⟨-256056707898726, -256054939733080⟩, negBoundsE (mulBoundsE ⟨8384512834364, 8384512834365⟩ ⟨116889218533523, 116893395097936⟩)⟩
  have h2 : Encloses box2 (value 1127) := by
    exact endpoint_power_boxE (n := 1127) (Nat.succ_pos 1126)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig1127.1 FixedTrigs.trig1127.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5512676973336, 5512816114431⟩, ⟨-4635469951899, -4635322486830⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_376 : Encloses ⟨⟨-7006773556050, -7006593605615⟩, ⟨1545774341009, 1545866385226⟩⟩ (paired 376) := by
  let box1 : Box := ⟨mulBoundsE ⟨8377083047496, 8377083047497⟩ ⟨-63073614646606, -63071855072076⟩, negBoundsE (mulBoundsE ⟨8377083047496, 8377083047497⟩ ⟨-274317540044608, -274317102065981⟩)⟩
  have h1 : Encloses box1 (value 1129) := by
    exact endpoint_power_boxE (n := 1129) (Nat.succ_pos 1128)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig1129.1 FixedTrigs.trig1129.2
  let box2 : Box := ⟨mulBoundsE ⟨8373375553157, 8373375553158⟩ ⟨172430174055552, 172434462820776⟩, negBoundsE (mulBoundsE ⟨8373375553157, 8373375553158⟩ ⟨-222476626886372, -222473970949204⟩)⟩
  have h2 : Encloses box2 (value 1130) := by
    exact endpoint_power_boxE (n := 1130) (Nat.succ_pos 1129)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig1130.1 FixedTrigs.trig1130.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7006773556050, -7006593605615⟩, ⟨1545774341009, 1545866385226⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_377 : Encloses ⟨⟨6885177395707, 6885393773896⟩, ⟨1919807873686, 1919909318260⟩⟩ (paired 377) := by
  let box1 : Box := ⟨mulBoundsE ⟨8365975308182, 8365975308183⟩ ⟨184303038723054, 184307379043549⟩, negBoundsE (mulBoundsE ⟨8365975308182, 8365975308183⟩ ⟨212741962909315, 212744834461191⟩)⟩
  have h1 : Encloses box1 (value 1132) := by
    exact endpoint_power_boxE (n := 1132) (Nat.succ_pos 1131)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig1132.1 FixedTrigs.trig1132.2
  let box2 : Box := ⟨mulBoundsE ⟨8362282535851, 8362282535852⟩ ⟨-47374035528952, -47371094462226⟩, negBoundsE (mulBoundsE ⟨8362282535851, 8362282535852⟩ ⟨277459640789864, 277460182600803⟩)⟩
  have h2 : Encloses box2 (value 1133) := by
    exact endpoint_power_boxE (n := 1133) (Nat.succ_pos 1132)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig1133.1 FixedTrigs.trig1133.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6885177395707, 6885393773896⟩, ⟨1919807873686, 1919909318260⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_378 : Encloses ⟨⟨-5122081090316, -5121860461662⟩, ⟨-4947007119749, -4946858100356⟩⟩ (paired 378) := by
  let box1 : Box := ⟨mulBoundsE ⟨8354911637517, 8354911637518⟩ ⟨-263235377317625, -263234302087711⟩, negBoundsE (mulBoundsE ⟨8354911637517, 8354911637518⟩ ⟨-99678854480510, -99675921542147⟩)⟩
  have h1 : Encloses box1 (value 1135) := by
    exact endpoint_power_boxE (n := 1135) (Nat.succ_pos 1134)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig1135.1 FixedTrigs.trig1135.2
  let box2 : Box := ⟨mulBoundsE ⟨8351233490018, 8351233490019⟩ ⟨-90719985335076, -90713624838359⟩, negBoundsE (mulBoundsE ⟨8351233490018, 8351233490019⟩ ⟨-266456713652043, -266454625243363⟩)⟩
  have h2 : Encloses box2 (value 1136) := by
    exact endpoint_power_boxE (n := 1136) (Nat.succ_pos 1135)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig1136.1 FixedTrigs.trig1136.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5122081090316, -5121860461662⟩, ⟨-4947007119749, -4946858100356⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_379 : Encloses ⟨⟨2094421368747, 2094498018391⟩, ⟨6777632997330, 6777811237833⟩⟩ (paired 379) := by
  let box1 : Box := ⟨mulBoundsE ⟨8343891744872, 8343891744873⟩ ⟨278723572615229, 278724022779412⟩, negBoundsE (mulBoundsE ⟨8343891744872, 8343891744873⟩ ⟨-39259650856027, -39256770598158⟩)⟩
  have h1 : Encloses box1 (value 1138) := by
    exact endpoint_power_boxE (n := 1138) (Nat.succ_pos 1137)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig1138.1 FixedTrigs.trig1138.2
  let box2 : Box := ⟨mulBoundsE ⟨8340228125927, 8340228125928⟩ ⟨208159089368695, 208161225861148⟩, negBoundsE (mulBoundsE ⟨8340228125927, 8340228125928⟩ ⟨189464823035313, 189467956964081⟩)⟩
  have h2 : Encloses box2 (value 1139) := by
    exact endpoint_power_boxE (n := 1139) (Nat.succ_pos 1138)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig1139.1 FixedTrigs.trig1139.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2094421368747, 2094498018391⟩, ⟨6777632997330, 6777811237833⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_380 : Encloses ⟨⟨1475261175959, 1475337527098⟩, ⟨-6911608478200, -6911431833804⟩⟩ (paired 380) := by
  let box1 : Box := ⟨mulBoundsE ⟨8332915342297, 8332915342298⟩ ⟨-224285099412252, -224283216031249⟩, negBoundsE (mulBoundsE ⟨8332915342297, 8332915342298⟩ ⟨170071329155025, 170074401887819⟩)⟩
  have h1 : Encloses box1 (value 1141) := by
    exact endpoint_power_boxE (n := 1141) (Nat.succ_pos 1140)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig1141.1 FixedTrigs.trig1141.2
  let box2 : Box := ⟨mulBoundsE ⟨8329266156511, 8329266156512⟩ ⟨-274238282826482, -274237586861268⟩, negBoundsE (mulBoundsE ⟨8329266156511, 8329266156512⟩ ⟨-63418461204760, -63415565853181⟩)⟩
  have h2 : Encloses box2 (value 1142) := by
    exact endpoint_power_boxE (n := 1142) (Nat.succ_pos 1141)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig1142.1 FixedTrigs.trig1142.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1475261175959, 1475337527098⟩, ⟨-6911608478200, -6911431833804⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_381 : Encloses ⟨⟨-4680685730712, -4680468338863⟩, ⟨5259471379169, 5259634126571⟩⟩ (paired 381) := by
  let box1 : Box := ⟨mulBoundsE ⟨8321982144487, 8321982144488⟩ ⟨111223616592675, 111230094950102⟩, negBoundsE (mulBoundsE ⟨8321982144487, 8321982144488⟩ ⟨-258568018213216, -258565423233989⟩)⟩
  have h1 : Encloses box1 (value 1144) := by
    exact endpoint_power_boxE (n := 1144) (Nat.succ_pos 1143)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig1144.1 FixedTrigs.trig1144.2
  let box2 : Box := ⟨mulBoundsE ⟨8318347297341, 8318347297342⟩ ⟨269655678057377, 269656552941492⟩, negBoundsE (mulBoundsE ⟨8318347297341, 8318347297342⟩ ⟨-80709211502518, -80706300593845⟩)⟩
  have h2 : Encloses box2 (value 1145) := by
    exact endpoint_power_boxE (n := 1145) (Nat.succ_pos 1144)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig1145.1 FixedTrigs.trig1145.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4680685730712, -4680468338863⟩, ⟨5259471379169, 5259634126571⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_382 : Encloses ⟨⟨6658498924189, 6658749701349⟩, ⟨-2205103150511, -2204977143306⟩⟩ (paired 382) := by
  let box1 : Box := ⟨mulBoundsE ⟨8311091868749, 8311091868750⟩ ⟨32690708350812, 32693585779502⟩, negBoundsE (mulBoundsE ⟨8311091868749, 8311091868750⟩ ⟨279569810046175, 279570194004945⟩)⟩
  have h1 : Encloses box1 (value 1147) := by
    exact endpoint_power_boxE (n := 1147) (Nat.succ_pos 1146)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig1147.1 FixedTrigs.trig1147.2
  let box2 : Box := ⟨mulBoundsE ⟨8307471266587, 8307471266588⟩ ⟨-192904913029555, -192899294843358⟩, negBoundsE (mulBoundsE ⟨8307471266587, 8307471266588⟩ ⟨204978404806991, 204982290075612⟩)⟩
  have h2 : Encloses box2 (value 1148) := by
    exact endpoint_power_boxE (n := 1148) (Nat.succ_pos 1147)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig1148.1 FixedTrigs.trig1148.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6658498924189, 6658749701349⟩, ⟨-2205103150511, -2204977143306⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_383 : Encloses ⟨⟨-6833351406093, -6833137879520⟩, ⟨-1462477310994, -1462366329102⟩⟩ (paired 383) := by
  let box1 : Box := ⟨mulBoundsE ⟨8300244234974, 8300244234975⟩ ⟨-169426745302732, -169421262730421⟩, negBoundsE (mulBoundsE ⟨8300244234974, 8300244234975⟩ ⟨-224776374237203, -224773043875101⟩)⟩
  have h1 : Encloses box1 (value 1150) := by
    exact endpoint_power_boxE (n := 1150) (Nat.succ_pos 1149)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig1150.1 FixedTrigs.trig1150.2
  let box2 : Box := ⟨mulBoundsE ⟨8296637784995, 8296637784996⟩ ⟨62328798682048, 62330557912398⟩, negBoundsE (mulBoundsE ⟨8296637784995, 8296637784996⟩ ⟨-274487326995497, -274486893590325⟩)⟩
  have h2 : Encloses box2 (value 1151) := by
    exact endpoint_power_boxE (n := 1151) (Nat.succ_pos 1150)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig1151.1 FixedTrigs.trig1151.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6833351406093, -6833137879520⟩, ⟨-1462477310994, -1462366329102⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_384 : Encloses ⟨⟨5102139861544, 5102246744316⟩, ⟨4736580175313, 4736660611968⟩⟩ (paired 384) := by
  let box1 : Box := ⟨mulBoundsE ⟨8289438965605, 8289438965606⟩ ⟨260487367196677, 260488079836116⟩, negBoundsE (mulBoundsE ⟨8289438965605, 8289438965606⟩ ⟨106649508789182, 106651296779700⟩)⟩
  have h1 : Encloses box1 (value 1153) := by
    exact endpoint_power_boxE (n := 1153) (Nat.succ_pos 1152)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1153.1 FixedTrigs.trig1153.2
  let box2 : Box := ⟨mulBoundsE ⟨8285846575852, 8285846575853⟩ ⟨87274758097597, 87277676018341⟩, negBoundsE (mulBoundsE ⟨8285846575852, 8285846575853⟩ ⟨267601890705381, 267602834419016⟩)⟩
  have h2 : Encloses box2 (value 1154) := by
    exact endpoint_power_boxE (n := 1154) (Nat.succ_pos 1153)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig1154.1 FixedTrigs.trig1154.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5102139861544, 5102246744316⟩, ⟨4736580175313, 4736660611968⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_385 : Encloses ⟨⟨-1905829490562, -1905743173288⟩, ⟨-6669120199284, -6668875594815⟩⟩ (paired 385) := by
  let box1 : Box := ⟨mulBoundsE ⟨8278675785607, 8278675785608⟩ ⟨-278124449047278, -278123610178235⟩, negBoundsE (mulBoundsE ⟨8278675785607, 8278675785608⟩ ⟨43300853981051, 43305997016122⟩)⟩
  have h1 : Encloses box1 (value 1156) := by
    exact endpoint_power_boxE (n := 1156) (Nat.succ_pos 1155)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig1156.1 FixedTrigs.trig1156.2
  let box2 : Box := ⟨mulBoundsE ⟨8275097364958, 8275097364959⟩ ⟨-213420592384651, -213418495560156⟩, negBoundsE (mulBoundsE ⟨8275097364958, 8275097364959⟩ ⟨-183523416937151, -183520242048012⟩)⟩
  have h2 : Encloses box2 (value 1157) := by
    exact endpoint_power_boxE (n := 1157) (Nat.succ_pos 1156)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig1157.1 FixedTrigs.trig1157.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1905829490562, -1905743173288⟩, ⟨-6669120199284, -6668875594815⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_386 : Encloses ⟨⟨-1860303043654, -1860212708710⟩, ⟨6654944140474, 6655219709559⟩⟩ (paired 386) := by
  let box1 : Box := ⟨mulBoundsE ⟨8267954422440, 8267954422441⟩ ⟨214509108772800, 214511148742999⟩, negBoundsE (mulBoundsE ⟨8267954422440, 8267954422441⟩ ⟨-182247455217305, -182244345636241⟩)⟩
  have h1 : Encloses box1 (value 1159) := by
    exact endpoint_power_boxE (n := 1159) (Nat.succ_pos 1158)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig1159.1 FixedTrigs.trig1159.2
  let box2 : Box := ⟨mulBoundsE ⟨8264389880596, 8264389880597⟩ ⟨277960232148225, 277961267995355⟩, negBoundsE (mulBoundsE ⟨8264389880596, 8264389880597⟩ ⟨44336279964665, 44342554587124⟩)⟩
  have h2 : Encloses box2 (value 1160) := by
    exact endpoint_power_boxE (n := 1160) (Nat.succ_pos 1159)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig1160.1 FixedTrigs.trig1160.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1860303043654, -1860212708710⟩, ⟨6654944140474, 6655219709559⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_387 : Encloses ⟨⟨5081099534280, 5081240137206⟩, ⟨-4645364188003, -4645274185706⟩⟩ (paired 387) := by
  let box1 : Box := ⟨mulBoundsE ⟨8257274606026, 8257274606027⟩ ⟨-85879419857482, -85875359454969⟩, negBoundsE (mulBoundsE ⟨8257274606026, 8257274606027⟩ ⟨268053901030658, 268055179126752⟩)⟩
  have h1 : Encloses box1 (value 1162) := by
    exact endpoint_power_boxE (n := 1162) (Nat.succ_pos 1161)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig1162.1 FixedTrigs.trig1162.2
  let box2 : Box := ⟨mulBoundsE ⟨8253723853505, 8253723853506⟩ ⟨-259196747088060, -259196014286009⟩, negBoundsE (mulBoundsE ⟨8253723853505, 8253723853506⟩ ⟨109750636569000, 109752427252013⟩)⟩
  have h2 : Encloses box2 (value 1163) := by
    exact endpoint_power_boxE (n := 1163) (Nat.succ_pos 1162)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig1163.1 FixedTrigs.trig1163.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5081099534280, 5081240137206⟩, ⟨-4645364188003, -4645274185706⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_388 : Encloses ⟨⟨-6752834100097, -6752623129557⟩, ⟨1203271818454, 1203366819817⟩⟩ (paired 388) := by
  let box1 : Box := ⟨mulBoundsE ⟨8246636068725, 8246636068726⟩ ⟨-70490842811760, -70487941592442⟩, negBoundsE (mulBoundsE ⟨8246636068725, 8246636068726⟩ ⟨-272506179009230, -272505410223116⟩)⟩
  have h1 : Encloses box1 (value 1165) := by
    exact endpoint_power_boxE (n := 1165) (Nat.succ_pos 1164)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig1165.1 FixedTrigs.trig1165.2
  let box2 : Box := ⟨mulBoundsE ⟨8243099016850, 8243099016851⟩ ⟨160061893455904, 160066194948274⟩, negBoundsE (mulBoundsE ⟨8243099016850, 8243099016851⟩ ⟨-231534527717179, -231532052846252⟩)⟩
  have h2 : Encloses box2 (value 1166) := by
    exact endpoint_power_boxE (n := 1166) (Nat.succ_pos 1165)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig1166.1 FixedTrigs.trig1166.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6752834100097, -6752623129557⟩, ⟨1203271818454, 1203366819817⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_389 : Encloses ⟨⟨6308641132963, 6308862395548⟩, ⟨2626759775216, 2626964338732⟩⟩ (paired 389) := by
  let box1 : Box := ⟨mulBoundsE ⟨8236038545304, 8236038545305⟩ ⟨206356419308591, 206361110837989⟩, negBoundsE (mulBoundsE ⟨8236038545304, 8236038545305⟩ ⟨191423391037850, 191430233422956⟩)⟩
  have h1 : Encloses box1 (value 1168) := by
    exact endpoint_power_boxE (n := 1168) (Nat.succ_pos 1167)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig1168.1 FixedTrigs.trig1168.2
  let box2 : Box := ⟨mulBoundsE ⟨8232515106193, 8232515106194⟩ ⟨-9254624104668, -9251752532227⟩, negBoundsE (mulBoundsE ⟨8232515106193, 8232515106194⟩ ⟨281322766844336, 281322915688565⟩)⟩
  have h2 : Encloses box2 (value 1169) := by
    exact endpoint_power_boxE (n := 1169) (Nat.succ_pos 1168)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig1169.1 FixedTrigs.trig1169.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6308641132963, 6308862395548⟩, ⟨2626759775216, 2626964338732⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_390 : Encloses ⟨⟨-3837530924039, -3837398264304⟩, ⟨-5624238485108, -5624122769562⟩⟩ (paired 390) := by
  let box1 : Box := ⟨mulBoundsE ⟨8225481772909, 8225481772910⟩ ⟨-277346568496512, -277346222584489⟩, negBoundsE (mulBoundsE ⟨8225481772909, 8225481772910⟩ ⟨-48033567616757, -48031814165824⟩)⟩
  have h1 : Encloses box1 (value 1171) := by
    exact endpoint_power_boxE (n := 1171) (Nat.succ_pos 1170)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig1171.1 FixedTrigs.trig1171.2
  let box2 : Box := ⟨mulBoundsE ⟨8221971859469, 8221971859470⟩ ⟨-146093264743483, -146089069265520⟩, negBoundsE (mulBoundsE ⟨8221971859469, 8221971859470⟩ ⟨-240595229752952, -240593022490356⟩)⟩
  have h2 : Encloses box2 (value 1172) := by
    exact endpoint_power_boxE (n := 1172) (Nat.succ_pos 1171)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig1172.1 FixedTrigs.trig1172.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3837530924039, -3837398264304⟩, ⟨-5624238485108, -5624122769562⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_391 : Encloses ⟨⟨99755438756, 99843112266⟩, ⟨6782793531933, 6783000011249⟩⟩ (paired 391) := by
  let box1 : Box := ⟨mulBoundsE ⟨8214965491039, 8214965491040⟩ ⟨257980720468499, 257981935048181⟩, negBoundsE (mulBoundsE ⟨8214965491039, 8214965491040⟩ ⟨-112579435441470, -112576484278176⟩)⟩
  have h1 : Encloses box1 (value 1174) := by
    exact endpoint_power_boxE (n := 1174) (Nat.succ_pos 1173)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig1174.1 FixedTrigs.trig1174.2
  let box2 : Box := ⟨mulBoundsE ⟨8211469016953, 8211469016954⟩ ⟨254669335257264, 254671125456788⟩, negBoundsE (mulBoundsE ⟨8211469016953, 8211469016954⟩ ⟨119878028639512, 119882153973836⟩)⟩
  have h2 : Encloses box2 (value 1175) := by
    exact endpoint_power_boxE (n := 1175) (Nat.succ_pos 1174)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig1175.1 FixedTrigs.trig1175.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨99755438756, 99843112266⟩, ⟨6782793531933, 6783000011249⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_392 : Encloses ⟨⟨3680466579475, 3680575567487⟩, ⟨-5668838724593, -5668672486064⟩⟩ (paired 392) := by
  let box1 : Box := ⟨mulBoundsE ⟨8204489441517, 8204489441518⟩ ⟨-151856633246474, -151853547961702⟩, negBoundsE (mulBoundsE ⟨8204489441517, 8204489441518⟩ ⟨236997453386011, 236999146209681⟩)⟩
  have h1 : Encloses box1 (value 1177) := by
    exact endpoint_power_boxE (n := 1177) (Nat.succ_pos 1176)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig1177.1 FixedTrigs.trig1177.2
  let box2 : Box := ⟨mulBoundsE ⟨8201006321241, 8201006321242⟩ ⟨-278242774565128, -278242120473353⟩, negBoundsE (mulBoundsE ⟨8201006321241, 8201006321242⟩ ⟨42533895363742, 42537907460568⟩)⟩
  have h2 : Encloses box2 (value 1178) := by
    exact endpoint_power_boxE (n := 1178) (Nat.succ_pos 1177)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig1178.1 FixedTrigs.trig1178.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3680466579475, 3680575567487⟩, ⟨-5668838724593, -5668672486064⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_393 : Encloses ⟨⟨-6208133108606, -6207945438847⟩, ⟨2609164558310, 2609225571507⟩⟩ (paired 393) := by
  let box1 : Box := ⟨mulBoundsE ⟨8194053368468, 8194053368469⟩ ⟨-7360076205973, -7354952763613⟩, negBoundsE (mulBoundsE ⟨8194053368468, 8194053368469⟩ ⟨-281378895081979, -281378706336095⟩)⟩
  have h1 : Encloses box1 (value 1180) := by
    exact endpoint_power_boxE (n := 1180) (Nat.succ_pos 1179)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig1180.1 FixedTrigs.trig1180.2
  let box2 : Box := ⟨mulBoundsE ⟨8190583517214, 8190583517215⟩ ⟨205982201244566, 205983525030621⟩, negBoundsE (mulBoundsE ⟨8190583517214, 8190583517215⟩ ⟨-191832193625915, -191830285691835⟩)⟩
  have h2 : Encloses box2 (value 1181) := by
    exact endpoint_power_boxE (n := 1181) (Nat.succ_pos 1180)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig1181.1 FixedTrigs.trig1181.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6208133108606, -6207945438847⟩, ⟨2609164558310, 2609225571507⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_394 : Encloses ⟨⟨6567965371298, 6568307007213⟩, ⟨1369994985347, 1370117354862⟩⟩ (paired 394) := by
  let box1 : Box := ⟨mulBoundsE ⟨8183657018286, 8183657018287⟩ ⟨165506094880433, 165510416610954⟩, negBoundsE (mulBoundsE ⟨8183657018286, 8183657018287⟩ ⟨227672121840895, 227674691674039⟩)⟩
  have h1 : Encloses box1 (value 1183) := by
    exact endpoint_power_boxE (n := 1183) (Nat.succ_pos 1182)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig1183.1 FixedTrigs.trig1183.2
  let box2 : Box := ⟨mulBoundsE ⟨8180200352021, 8180200352022⟩ ⟨-60430497801125, -60423065904900⟩, negBoundsE (mulBoundsE ⟨8180200352021, 8180200352022⟩ ⟨274911468940193, 274913108670482⟩)⟩
  have h2 : Encloses box2 (value 1184) := by
    exact endpoint_power_boxE (n := 1184) (Nat.succ_pos 1183)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig1184.1 FixedTrigs.trig1184.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6567965371298, 6568307007213⟩, ⟨1369994985347, 1370117354862⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_395 : Encloses ⟨⟨-4582273048931, -4582192233040⟩, ⟨-4867659070964, -4867553199948⟩⟩ (paired 395) := by
  let box1 : Box := ⟨mulBoundsE ⟨8173300139614, 8173300139615⟩ ⟨-265982446841748, -265981452265732⟩, negBoundsE (mulBoundsE ⟨8173300139614, 8173300139615⟩ ⟨-92097960177090, -92095036700925⟩)⟩
  have h1 : Encloses box1 (value 1186) := by
    exact endpoint_power_boxE (n := 1186) (Nat.succ_pos 1185)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig1186.1 FixedTrigs.trig1186.2
  let box2 : Box := ⟨mulBoundsE ⟨8169856575046, 8169856575047⟩ ⟨-108223905858993, -108222116515246⟩, negBoundsE (mulBoundsE ⟨8169856575046, 8169856575047⟩ ⟨-259838661849201, -259837938997757⟩)⟩
  have h2 : Encloses box2 (value 1187) := by
    exact endpoint_power_boxE (n := 1187) (Nat.succ_pos 1186)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig1187.1 FixedTrigs.trig1187.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4582273048931, -4582192233040⟩, ⟨-4867659070964, -4867553199948⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_396 : Encloses ⟨⟨921966489494, 922074856219⟩, ⟨6596577790843, 6596818406588⟩⟩ (paired 396) := by
  let box1 : Box := ⟨mulBoundsE ⟨8162982483316, 8162982483317⟩ ⟨270360861824407, 270361711742391⟩, negBoundsE (mulBoundsE ⟨8162982483316, 8162982483317⟩ ⟨-78314525456664, -78311616950621⟩)⟩
  have h1 : Encloses box1 (value 1189) := by
    exact endpoint_power_boxE (n := 1189) (Nat.succ_pos 1188)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig1189.1 FixedTrigs.trig1189.2
  let box2 : Box := ⟨mulBoundsE ⟨8159551937889, 8159551937890⟩ ⟨238667139232297, 238670027216222⟩, negBoundsE (mulBoundsE ⟨8159551937889, 8159551937890⟩ ⟨149213490141075, 149218880783461⟩)⟩
  have h2 : Encloses box2 (value 1190) := by
    exact endpoint_power_boxE (n := 1190) (Nat.succ_pos 1189)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig1190.1 FixedTrigs.trig1190.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨921966489494, 922074856219⟩, ⟨6596577790843, 6596818406588⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_397 : Encloses ⟨⟨3087121655062, 3087285976415⟩, ⟨-5875014259762, -5874864102305⟩⟩ (paired 397) := by
  let box1 : Box := ⟨mulBoundsE ⟨8152703802450, 8152703802451⟩ ⟨-174178562173086, -174173054942054⟩, negBoundsE (mulBoundsE ⟨8152703802450, 8152703802451⟩ ⟨221111262781249, 221114701401254⟩)⟩
  have h1 : Encloses box1 (value 1192) := by
    exact endpoint_power_boxE (n := 1192) (Nat.succ_pos 1191)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig1192.1 FixedTrigs.trig1192.2
  let box2 : Box := ⟨mulBoundsE ⟨8149286194334, 8149286194335⟩ ⟨-280880437996139, -280880271904953⟩, negBoundsE (mulBoundsE ⟨8149286194334, 8149286194335⟩ ⟨18285425422229, 18287171773407⟩)⟩
  have h2 : Encloses box2 (value 1193) := by
    exact endpoint_power_boxE (n := 1193) (Nat.succ_pos 1192)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig1193.1 FixedTrigs.trig1193.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3087121655062, 3087285976415⟩, ⟨-5875014259762, -5874864102305⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_398 : Encloses ⟨⟨-5931467967715, -5931280233496⟩, ⟨2923404273047, 2923571075368⟩⟩ (paired 398) := by
  let box1 : Box := ⟨mulBoundsE ⟨8142463852247, 8142463852248⟩ ⟨11039168645816, 11042040433264⟩, negBoundsE (mulBoundsE ⟨8142463852247, 8142463852248⟩ ⟨-281258447798375, -281258281068197⟩)⟩
  have h1 : Encloses box1 (value 1195) := by
    exact endpoint_power_boxE (n := 1195) (Nat.succ_pos 1194)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig1195.1 FixedTrigs.trig1195.2
  let box2 : Box := ⟨mulBoundsE ⟨8139059100331, 8139059100332⟩ ⟨216169505465242, 216173124932596⟩, negBoundsE (mulBoundsE ⟨8139059100331, 8139059100332⟩ ⟨-180275166820099, -180269565056618⟩)⟩
  have h2 : Encloses box2 (value 1196) := by
    exact endpoint_power_boxE (n := 1196) (Nat.succ_pos 1195)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig1196.1 FixedTrigs.trig1196.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5931467967715, -5931280233496⟩, ⟨2923404273047, 2923571075368⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_399 : Encloses ⟨⟨6485395911840, 6485569080897⟩, ⟨1162613771733, 1162685276088⟩⟩ (paired 399) := by
  let box1 : Box := ⟨mulBoundsE ⟨8132262390084, 8132262390085⟩ ⟨157777965073424, 157781005207939⟩, negBoundsE (mulBoundsE ⟨8132262390084, 8132262390085⟩ ⟨233095244732962, 233096976521509⟩)⟩
  have h1 : Encloses box1 (value 1198) := by
    exact endpoint_power_boxE (n := 1198) (Nat.succ_pos 1197)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig1198.1 FixedTrigs.trig1198.2
  let box2 : Box := ⟨mulBoundsE ⟨8128870413966, 8128870413967⟩ ⟨-66726229335183, -66723274486251⟩, negBoundsE (mulBoundsE ⟨8128870413966, 8128870413967⟩ ⟨273451580174256, 273452323614193⟩)⟩
  have h2 : Encloses box2 (value 1199) := by
    exact endpoint_power_boxE (n := 1199) (Nat.succ_pos 1198)
      (sqrt_from_checked_block FixedSqrtTable.block24_checked (by
        simp only [FixedSqrtTable.block24, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig1199.1 FixedTrigs.trig1199.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6485395911840, 6485569080897⟩, ⟨1162613771733, 1162685276088⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk15_list_sound : List.Forall₂ Encloses chunkBoxes15 ((List.range' 375 25).map paired) := by
  dsimp only [chunkBoxes15]
  refine List.Forall₂.cons pair_375 ?_
  refine List.Forall₂.cons pair_376 ?_
  refine List.Forall₂.cons pair_377 ?_
  refine List.Forall₂.cons pair_378 ?_
  refine List.Forall₂.cons pair_379 ?_
  refine List.Forall₂.cons pair_380 ?_
  refine List.Forall₂.cons pair_381 ?_
  refine List.Forall₂.cons pair_382 ?_
  refine List.Forall₂.cons pair_383 ?_
  refine List.Forall₂.cons pair_384 ?_
  refine List.Forall₂.cons pair_385 ?_
  refine List.Forall₂.cons pair_386 ?_
  refine List.Forall₂.cons pair_387 ?_
  refine List.Forall₂.cons pair_388 ?_
  refine List.Forall₂.cons pair_389 ?_
  refine List.Forall₂.cons pair_390 ?_
  refine List.Forall₂.cons pair_391 ?_
  refine List.Forall₂.cons pair_392 ?_
  refine List.Forall₂.cons pair_393 ?_
  refine List.Forall₂.cons pair_394 ?_
  refine List.Forall₂.cons pair_395 ?_
  refine List.Forall₂.cons pair_396 ?_
  refine List.Forall₂.cons pair_397 ?_
  refine List.Forall₂.cons pair_398 ?_
  refine List.Forall₂.cons pair_399 ?_
  exact List.Forall₂.nil

theorem chunk15_encloses : Encloses chunkBox15 (blockValue 375 25) := by
  rw [← chunk15_eq]
  exact sum_sound chunk15_list_sound

def powerBox1201 : Box := ⟨⟨-7670061201242, -7670043240781⟩, ⟨2671826518292, 2671877793538⟩⟩
theorem power1201 : Encloses powerBox1201 (value 1201) := by
  let pointBox : Box := ⟨mulBoundsE ⟨8122099175461, 8122099175462⟩ ⟨-265809398697206, -265808776269478⟩, negBoundsE (mulBoundsE ⟨8122099175461, 8122099175462⟩ ⟨-92595119003436, -92593342036910⟩)⟩
  have h : Encloses pointBox (value 1201) := by
    exact endpoint_power_boxE (n := 1201) (Nat.succ_pos 1200)
      (sqrt_from_checked_block FixedSqrtTable.block25_checked (by
        simp only [FixedSqrtTable.block25, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1201.1 FixedTrigs.trig1201.2
  have heq : pointBox = powerBox1201 := by decide
  rw [heq] at h
  exact h

def powerBox1202 : Box := ⟨⟨-3186283589629, -3186198559362⟩, ⟨7467343832415, 7467378201589⟩⟩
theorem power1202 : Encloses powerBox1202 (value 1202) := by
  let pointBox : Box := ⟨mulBoundsE ⟨8118719895442, 8118719895443⟩ ⟨-110468043082469, -110465095094063⟩, negBoundsE (mulBoundsE ⟨8118719895442, 8118719895443⟩ ⟨-258893043786564, -258891852211769⟩)⟩
  have h : Encloses pointBox (value 1202) := by
    exact endpoint_power_boxE (n := 1202) (Nat.succ_pos 1201)
      (sqrt_from_checked_block FixedSqrtTable.block25_checked (by
        simp only [FixedSqrtTable.block25, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig1202.1 FixedTrigs.trig1202.2
  have heq : pointBox = powerBox1202 := by decide
  rw [heq] at h
  exact h

end F8Direct.FixedEndpoint