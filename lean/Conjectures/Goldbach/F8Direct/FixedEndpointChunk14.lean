import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs21
import Conjectures.Goldbach.F8Direct.FixedTrigs22
import Conjectures.Goldbach.F8Direct.FixedTrigs23

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes14 : List Box := [
  ⟨⟨4837412369375, 4837491425407⟩, ⟨-6305860051794, -6305711484460⟩⟩,
  ⟨⟨-6424615685572, -6424449367283⟩, ⟨4623679932270, 4623791441261⟩⟩,
  ⟨⟨7475312595041, 7475498326451⟩, ⟨-2503462288121, -2503310260199⟩⟩,
  ⟨⟨-7850983016160, -7850764544969⟩, ⟨113135279927, 113235117606⟩⟩,
  ⟨⟨7465375304457, 7465626600617⟩, ⟨2328264546898, 2328339849997⟩⟩,
  ⟨⟨-6307367702200, -6307218712166⟩, ⟨-4569930602668, -4569787935060⟩⟩,
  ⟨⟨4451623867290, 4451760108553⟩, ⟨6353207989349, 6353322611485⟩⟩,
  ⟨⟨-2066391610065, -2066287777510⟩, ⟨-7445466383894, -7445178690076⟩⟩,
  ⟨⟨-596455377300, -596340195049⟩, ⟨7672743170700, 7672995938281⟩⟩,
  ⟨⟨3220817293251, 3220991328532⟩, ⟨-6956056681143, -6955862470544⟩⟩,
  ⟨⟨-5463645187872, -5463524311467⟩, ⟨5333297068214, 5333414797821⟩⟩,
  ⟨⟨6999137452293, 6999345438258⟩, ⟨-2974412875112, -2974272419604⟩⟩,
  ⟨⟨-7573271554748, -7572949233534⟩, ⟨171644364749, 171793602013⟩⟩,
  ⟨⟨7050598985709, 7050742927198⟩, ⟨2686863538690, 2687002548345⟩⟩,
  ⟨⟨-5455822541664, -5455714621885⟩, ⟨-5169263349042, -5169182111110⟩⟩,
  ⟨⟨2987507769252, 2987573521951⟩, ⟨6864315630687, 6864508087280⟩⟩,
  ⟨⟨-8615329505, -8488331352⟩, ⟨-7457304221121, -7457019738626⟩⟩,
  ⟨⟨-2999429442141, -2999295472725⟩, ⟨6795620743719, 6795758288443⟩⟩,
  ⟨⟨5509024534900, 5509193984423⟩, ⟨-4939706542636, -4939548687206⟩⟩,
  ⟨⟨-7042920474663, -7042742646002⟩, ⟨2173839466275, 2173898927204⟩⟩,
  ⟨⟨7270786398291, 7271035372885⟩, ⟨1020880680439, 1020981961175⟩⟩,
  ⟨⟨-6095078120673, -6094944971299⟩, ⟨-4042920395248, -4042817001016⟩⟩,
  ⟨⟨3693883798412, 3694018049513⟩, ⟨6279935653461, 6280060419798⟩⟩,
  ⟨⟨-515524259463, -515382655378⟩, ⟨-7239771474845, -7239421952255⟩⟩,
  ⟨⟨-2793696513684, -2793632553931⟩, ⟨6668563251080, 6668720942125⟩⟩
]

def chunkBox14 : Box := ⟨⟨-232336447439, -228458310762⟩, ⟨-518163549166, -514288217322⟩⟩

private theorem chunk14_eq : sumBoxes chunkBoxes14 = chunkBox14 := by decide

private theorem pair_350 : Encloses ⟨⟨4837412369375, 4837491425407⟩, ⟨-6305860051794, -6305711484460⟩⟩ (paired 350) := by
  let box1 : Box := ⟨mulBoundsE ⟨8682372888038, 8682372888039⟩ ⟨-120004109791308, -120002309495032⟩, negBoundsE (mulBoundsE ⟨8682372888038, 8682372888039⟩ ⟨254611838796556, 254612639012666⟩)⟩
  have h1 : Encloses box1 (value 1051) := by
    exact endpoint_power_boxE (n := 1051) (Nat.succ_pos 1050)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig1051.1 FixedTrigs.trig1051.2
  let box2 : Box := ⟨mulBoundsE ⟨8678245303832, 8678245303833⟩ ⟨-276961240506104, -276960477511963⟩, negBoundsE (mulBoundsE ⟨8678245303832, 8678245303833⟩ ⟨50206009100041, 50210027217765⟩)⟩
  have h2 : Encloses box2 (value 1052) := by
    exact endpoint_power_boxE (n := 1052) (Nat.succ_pos 1051)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig1052.1 FixedTrigs.trig1052.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4837412369375, 4837491425407⟩, ⟨-6305860051794, -6305711484460⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_351 : Encloses ⟨⟨-6424615685572, -6424449367283⟩, ⟨4623679932270, 4623791441261⟩⟩ (paired 351) := by
  let box1 : Box := ⟨mulBoundsE ⟨8670007764905, 8670007764906⟩ ⟨41839830099365, 41843841702159⟩, negBoundsE (mulBoundsE ⟨8670007764905, 8670007764906⟩ ⟨-278347988331687, -278347344067979⟩)⟩
  have h1 : Encloses box1 (value 1054) := by
    exact endpoint_power_boxE (n := 1054) (Nat.succ_pos 1053)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig1054.1 FixedTrigs.trig1054.2
  let box2 : Box := ⟨mulBoundsE ⟨8665897782325, 8665897782326⟩ ⟨250534707775396, 250536096414922⟩, negBoundsE (mulBoundsE ⟨8665897782325, 8665897782326⟩ ⟨-128298701540684, -128295724212880⟩)⟩
  have h2 : Encloses box2 (value 1055) := by
    exact endpoint_power_boxE (n := 1055) (Nat.succ_pos 1054)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig1055.1 FixedTrigs.trig1055.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6424615685572, -6424449367283⟩, ⟨4623679932270, 4623791441261⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_352 : Encloses ⟨⟨7475312595041, 7475498326451⟩, ⟨-2503462288121, -2503310260199⟩⟩ (paired 352) := by
  let box1 : Box := ⟨mulBoundsE ⟨8657695321630, 8657695321631⟩ ⟨42098066553650, 42100948204596⟩, negBoundsE (mulBoundsE ⟨8657695321630, 8657695321631⟩ ⟨278308571040225, 278309049919618⟩)⟩
  have h1 : Encloses box1 (value 1057) := by
    exact endpoint_power_boxE (n := 1057) (Nat.succ_pos 1056)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1057.1 FixedTrigs.trig1057.2
  let box2 : Box := ⟨mulBoundsE ⟨8653602815931, 8653602815932⟩ ⟨-201034016933182, -201030858677764⟩, negBoundsE (mulBoundsE ⟨8653602815931, 8653602815932⟩ ⟨197010771868748, 197015237761596⟩)⟩
  have h2 : Encloses box2 (value 1058) := by
    exact endpoint_power_boxE (n := 1058) (Nat.succ_pos 1057)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig1058.1 FixedTrigs.trig1058.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7475312595041, 7475498326451⟩, ⟨-2503462288121, -2503310260199⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_353 : Encloses ⟨⟨-7850983016160, -7850764544969⟩, ⟨113135279927, 113235117606⟩⟩ (paired 353) := by
  let box1 : Box := ⟨mulBoundsE ⟨8645435185215, 8645435185216⟩ ⟨-124337622157463, -124332320671629⟩, negBoundsE (mulBoundsE ⟨8645435185215, 8645435185216⟩ ⟨-252526388853568, -252524014207812⟩)⟩
  have h1 : Encloses box1 (value 1060) := by
    exact endpoint_power_boxE (n := 1060) (Nat.succ_pos 1059)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig1060.1 FixedTrigs.trig1060.2
  let box2 : Box := ⟨mulBoundsE ⟨8641360032886, 8641360032887⟩ ⟨131331959708136, 131333771983077⟩, negBoundsE (mulBoundsE ⟨8641360032886, 8641360032887⟩ ⟨-248957946327179, -248957070080657⟩)⟩
  have h2 : Encloses box2 (value 1061) := by
    exact endpoint_power_boxE (n := 1061) (Nat.succ_pos 1060)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig1061.1 FixedTrigs.trig1061.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7850983016160, -7850764544969⟩, ⟨113135279927, 113235117606⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_354 : Encloses ⟨⟨7465375304457, 7465626600617⟩, ⟨2328264546898, 2328339849997⟩⟩ (paired 354) := by
  let box1 : Box := ⟨mulBoundsE ⟨8633226986347, 8633226986348⟩ ⟨196533650183700, 196535568597802⟩, negBoundsE (mulBoundsE ⟨8633226986347, 8633226986348⟩ ⟨201499473252244, 201500836206042⟩)⟩
  have h1 : Encloses box1 (value 1063) := by
    exact endpoint_power_boxE (n := 1063) (Nat.succ_pos 1062)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig1063.1 FixedTrigs.trig1063.2
  let box2 : Box := ⟨mulBoundsE ⟨8629169065095, 8629169065096⟩ ⟨-46893379407736, -46887101691410⟩, negBoundsE (mulBoundsE ⟨8629169065095, 8629169065096⟩ ⟨277541284445076, 277542377163011⟩)⟩
  have h2 : Encloses box2 (value 1064) := by
    exact endpoint_power_boxE (n := 1064) (Nat.succ_pos 1063)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig1064.1 FixedTrigs.trig1064.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7465375304457, 7465626600617⟩, ⟨2328264546898, 2328339849997⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_355 : Encloses ⟨⟨-6307367702200, -6307218712166⟩, ⟨-4569930602668, -4569787935060⟩⟩ (paired 355) := by
  let box1 : Box := ⟨mulBoundsE ⟨8621070359355, 8621070359356⟩ ⟨-250378123244126, -250376196812622⟩, negBoundsE (mulBoundsE ⟨8621070359355, 8621070359356⟩ ⟨-128607828456254, -128603681939508⟩)⟩
  have h1 : Encloses box1 (value 1066) := by
    exact endpoint_power_boxE (n := 1066) (Nat.succ_pos 1065)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig1066.1 FixedTrigs.trig1066.2
  let box2 : Box := ⟨mulBoundsE ⟨8617029548091, 8617029548092⟩ ⟨-44468522102023, -44465582682619⟩, negBoundsE (mulBoundsE ⟨8617029548091, 8617029548092⟩ ⟨-277940615969909, -277940104198643⟩)⟩
  have h2 : Encloses box2 (value 1067) := by
    exact endpoint_power_boxE (n := 1067) (Nat.succ_pos 1066)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig1067.1 FixedTrigs.trig1067.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6307367702200, -6307218712166⟩, ⟨-4569930602668, -4569787935060⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_356 : Encloses ⟨⟨4451623867290, 4451760108553⟩, ⟨6353207989349, 6353322611485⟩⟩ (paired 356) := by
  let box1 : Box := ⟨mulBoundsE ⟨8608964942161, 8608964942162⟩ ⟨278592954487237, 278593252661994⟩, negBoundsE (mulBoundsE ⟨8608964942161, 8608964942162⟩ ⟨40174305353396, 40176056294202⟩)⟩
  have h1 : Encloses box1 (value 1069) := by
    exact endpoint_power_boxE (n := 1069) (Nat.succ_pos 1068)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig1069.1 FixedTrigs.trig1069.2
  let box2 : Box := ⟨mulBoundsE ⟨8604941120982, 8604941120983⟩ ⟨133102650710888, 133106808964706⟩, negBoundsE (mulBoundsE ⟨8604941120982, 8604941120983⟩ ⟨248013705263763, 248015702892110⟩)⟩
  have h2 : Encloses box2 (value 1070) := by
    exact endpoint_power_boxE (n := 1070) (Nat.succ_pos 1069)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig1070.1 FixedTrigs.trig1070.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4451623867290, 4451760108553⟩, ⟨6353207989349, 6353322611485⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_357 : Encloses ⟨⟨-2066391610065, -2066287777510⟩, ⟨-7445466383894, -7445178690076⟩⟩ (paired 357) := by
  let box1 : Box := ⟨mulBoundsE ⟨8596910376236, 8596910376237⟩ ⟨-276089504372838, -276088234708568⟩, negBoundsE (mulBoundsE ⟨8596910376236, 8596910376237⟩ ⟨54797390626353, 54803679088548⟩)⟩
  have h1 : Encloses box1 (value 1072) := by
    exact endpoint_power_boxE (n := 1072) (Nat.succ_pos 1071)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig1072.1 FixedTrigs.trig1072.2
  let box2 : Box := ⟨mulBoundsE ⟨8592903426414, 8592903426415⟩ ⟨-208532252342328, -208530121389150⟩, negBoundsE (mulBoundsE ⟨8592903426414, 8592903426415⟩ ⟨-189059515623072, -189056383123764⟩)⟩
  have h2 : Encloses box2 (value 1073) := by
    exact endpoint_power_boxE (n := 1073) (Nat.succ_pos 1072)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig1073.1 FixedTrigs.trig1073.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2066391610065, -2066287777510⟩, ⟨-7445466383894, -7445178690076⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_358 : Encloses ⟨⟨-596455377300, -596340195049⟩, ⟨7672743170700, 7672995938281⟩⟩ (paired 358) := by
  let box1 : Box := ⟨mulBoundsE ⟨8584906306555, 8584906306556⟩ ⟨240996558855965, 240998755199852⟩, negBoundsE (mulBoundsE ⟨8584906306555, 8584906306556⟩ ⟨-145426619771641, -145422426324044⟩)⟩
  have h1 : Encloses box1 (value 1075) := by
    exact endpoint_power_boxE (n := 1075) (Nat.succ_pos 1074)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig1075.1 FixedTrigs.trig1075.2
  let box2 : Box := ⟨mulBoundsE ⟨8580916110520, 8580916110521⟩ ⟨260672234420101, 260673815313519⟩, negBoundsE (mulBoundsE ⟨8580916110520, 8580916110521⟩ ⟨106194640371687, 106198736367135⟩)⟩
  have h2 : Encloses box2 (value 1076) := by
    exact endpoint_power_boxE (n := 1076) (Nat.succ_pos 1075)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig1076.1 FixedTrigs.trig1076.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-596455377300, -596340195049⟩, ⟨7672743170700, 7672995938281⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_359 : Encloses ⟨⟨3220817293251, 3220991328532⟩, ⟨-6956056681143, -6955862470544⟩⟩ (paired 359) := by
  let box1 : Box := ⟨mulBoundsE ⟨8572952381555, 8572952381556⟩ ⟨-175473257744436, -175467682915508⟩, negBoundsE (mulBoundsE ⟨8572952381555, 8572952381556⟩ ⟨220085223339706, 220088729696310⟩)⟩
  have h1 : Encloses box1 (value 1078) := by
    exact endpoint_power_boxE (n := 1078) (Nat.succ_pos 1077)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig1078.1 FixedTrigs.trig1078.2
  let box2 : Box := ⟨mulBoundsE ⟨8568978822880, 8568978822881⟩ ⟨-281352609120977, -281352469800657⟩, negBoundsE (mulBoundsE ⟨8568978822880, 8568978822881⟩ ⟨-8302703786469, -8299832313074⟩)⟩
  have h2 : Encloses box2 (value 1079) := by
    exact endpoint_power_boxE (n := 1079) (Nat.succ_pos 1078)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig1079.1 FixedTrigs.trig1079.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3220817293251, 3220991328532⟩, ⟨-6956056681143, -6955862470544⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_360 : Encloses ⟨⟨-5463645187872, -5463524311467⟩, ⟨5333297068214, 5333414797821⟩⟩ (paired 360) := by
  let box1 : Box := ⟨mulBoundsE ⟨8561048253089, 8561048253090⟩ ⟨86012940247092, 86015913982327⟩, negBoundsE (mulBoundsE ⟨8561048253089, 8561048253090⟩ ⟨-268011072341584, -268010124406505⟩)⟩
  have h1 : Encloses box1 (value 1081) := by
    exact endpoint_power_boxE (n := 1081) (Nat.succ_pos 1080)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig1081.1 FixedTrigs.trig1081.2
  let box2 : Box := ⟨mulBoundsE ⟨8557091216477, 8557091216478⟩ ⟨265771593515990, 265772594486009⟩, negBoundsE (mulBoundsE ⟨8557091216477, 8557091216478⟩ ⟨-92701821124225, -92698896927347⟩)⟩
  have h2 : Encloses box2 (value 1082) := by
    exact endpoint_power_boxE (n := 1082) (Nat.succ_pos 1081)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig1082.1 FixedTrigs.trig1082.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5463645187872, -5463524311467⟩, ⟨5333297068214, 5333414797821⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_361 : Encloses ⟨⟨6999137452293, 6999345438258⟩, ⟨-2974412875112, -2974272419604⟩⟩ (paired 361) := by
  let box1 : Box := ⟨mulBoundsE ⟨8549193576385, 8549193576386⟩ ⟨16785314187910, 16789313488476⟩, negBoundsE (mulBoundsE ⟨8549193576385, 8549193576386⟩ ⟨280973782962803, 280974074420742⟩)⟩
  have h1 : Encloses box1 (value 1084) := by
    exact endpoint_power_boxE (n := 1084) (Nat.succ_pos 1083)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig1084.1 FixedTrigs.trig1084.2
  let box2 : Box := ⟨mulBoundsE ⟨8545252947655, 8545252947656⟩ ⟨-213756750605809, -213753900830703⟩, negBoundsE (mulBoundsE ⟨8545252947655, 8545252947656⟩ ⟨183128453540797, 183132788459818⟩)⟩
  have h2 : Encloses box2 (value 1085) := by
    exact endpoint_power_boxE (n := 1085) (Nat.succ_pos 1084)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig1085.1 FixedTrigs.trig1085.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6999137452293, 6999345438258⟩, ⟨-2974412875112, -2974272419604⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_362 : Encloses ⟨⟨-7573271554748, -7572949233534⟩, ⟨171644364749, 171793602013⟩⟩ (paired 362) := by
  let box1 : Box := ⟨mulBoundsE ⟨8537388010004, 8537388010005⟩ ⟨-119271345457585, -119269545885864⟩, negBoundsE (mulBoundsE ⟨8537388010004, 8537388010005⟩ ⟨-254956714158614, -254955918802210⟩)⟩
  have h1 : Encloses box1 (value 1087) := by
    exact endpoint_power_boxE (n := 1087) (Nat.succ_pos 1086)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig1087.1 FixedTrigs.trig1087.2
  let box2 : Box := ⟨mulBoundsE ⟨8533463676075, 8533463676076⟩ ⟨130468161627888, 130476992943757⟩, negBoundsE (mulBoundsE ⟨8533463676075, 8533463676076⟩ ⟨-249411504106821, -249407377261073⟩)⟩
  have h2 : Encloses box2 (value 1088) := by
    exact endpoint_power_boxE (n := 1088) (Nat.succ_pos 1087)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig1088.1 FixedTrigs.trig1088.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7573271554748, -7572949233534⟩, ⟨171644364749, 171793602013⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_363 : Encloses ⟨⟨7050598985709, 7050742927198⟩, ⟨2686863538690, 2687002548345⟩⟩ (paired 363) := by
  let box1 : Box := ⟨mulBoundsE ⟨8525631215796, 8525631215797⟩ ⟨206385933126741, 206388938530937⟩, negBoundsE (mulBoundsE ⟨8525631215796, 8525631215797⟩ ⟨191393713128685, 191398087699970⟩)⟩
  have h1 : Encloses box1 (value 1090) := by
    exact endpoint_power_boxE (n := 1090) (Nat.succ_pos 1089)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig1090.1 FixedTrigs.trig1090.2
  let box2 : Box := ⟨mulBoundsE ⟨8521723064678, 8521723064679⟩ ⟨-26404486813689, -26402739167268⟩, negBoundsE (mulBoundsE ⟨8521723064678, 8521723064679⟩ ⟨280233744395510, 280233959347015⟩)⟩
  have h2 : Encloses box2 (value 1091) := by
    exact endpoint_power_boxE (n := 1091) (Nat.succ_pos 1090)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig1091.1 FixedTrigs.trig1091.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7050598985709, 7050742927198⟩, ⟨2686863538690, 2687002548345⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_364 : Encloses ⟨⟨-5455822541664, -5455714621885⟩, ⟨-5169263349042, -5169182111110⟩⟩ (paired 364) := by
  let box1 : Box := ⟨mulBoundsE ⟨8513922858865, 8513922858866⟩ ⟨-263958714243645, -263958058968267⟩, negBoundsE (mulBoundsE ⟨8513922858865, 8513922858866⟩ ⟨-97746134039164, -97744353251592⟩)⟩
  have h1 : Encloses box1 (value 1093) := by
    exact endpoint_power_boxE (n := 1093) (Nat.succ_pos 1092)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig1093.1 FixedTrigs.trig1093.2
  let box2 : Box := ⟨mulBoundsE ⟨8510030779641, 8510030779642⟩ ⟨-83627359797406, -83624445853510⟩, negBoundsE (mulBoundsE ⟨8510030779641, 8510030779642⟩ ⟨-268765909722426, -268765004325472⟩)⟩
  have h2 : Encloses box2 (value 1094) := by
    exact endpoint_power_boxE (n := 1094) (Nat.succ_pos 1093)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig1094.1 FixedTrigs.trig1094.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5455822541664, -5455714621885⟩, ⟨-5169263349042, -5169182111110⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_365 : Encloses ⟨⟨2987507769252, 2987573521951⟩, ⟨6864315630687, 6864508087280⟩⟩ (paired 365) := by
  let box1 : Box := ⟨mulBoundsE ⟨8502262607525, 8502262607526⟩ ⟨281177540657880, 281177829836140⟩, negBoundsE (mulBoundsE ⟨8502262607525, 8502262607526⟩ ⟨-12935923331745, -12930798686263⟩)⟩
  have h1 : Encloses box1 (value 1096) := by
    exact endpoint_power_boxE (n := 1096) (Nat.succ_pos 1095)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig1096.1 FixedTrigs.trig1096.2
  let box2 : Box := ⟨mulBoundsE ⟨8498386490338, 8498386490339⟩ ⟨182354681436388, 182356569920621⟩, negBoundsE (mulBoundsE ⟨8498386490338, 8498386490339⟩ ⟨214416235152249, 214417482522270⟩)⟩
  have h2 : Encloses box2 (value 1097) := by
    exact endpoint_power_boxE (n := 1097) (Nat.succ_pos 1096)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig1097.1 FixedTrigs.trig1097.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2987507769252, 2987573521951⟩, ⟨6864315630687, 6864508087280⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_366 : Encloses ⟨⟨-8615329505, -8488331352⟩, ⟨-7457304221121, -7457019738626⟩⟩ (paired 366) := by
  let box1 : Box := ⟨mulBoundsE ⟨8490650133258, 8490650133259⟩ ⟨-252953540691049, -252952206141086⟩, negBoundsE (mulBoundsE ⟨8490650133258, 8490650133259⟩ ⟨123461086280219, 123464055072376⟩)⟩
  have h1 : Encloses box1 (value 1099) := by
    exact endpoint_power_boxE (n := 1099) (Nat.succ_pos 1098)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig1099.1 FixedTrigs.trig1099.2
  let box2 : Box := ⟨mulBoundsE ⟨8486789869302, 8486789869303⟩ ⟨-252785736768325, -252782859873219⟩, negBoundsE (mulBoundsE ⟨8486789869302, 8486789869303⟩ ⟨-123810587099790, -123804122025477⟩)⟩
  have h2 : Encloses box2 (value 1100) := by
    exact endpoint_power_boxE (n := 1100) (Nat.succ_pos 1099)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig1100.1 FixedTrigs.trig1100.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8615329505, -8488331352⟩, ⟨-7457304221121, -7457019738626⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_367 : Encloses ⟨⟨-2999429442141, -2999295472725⟩, ⟨6795620743719, 6795758288443⟩⟩ (paired 367) := by
  let box1 : Box := ⟨mulBoundsE ⟨8479085110683, 8479085110684⟩ ⟨181580432782084, 181584760674998⟩, negBoundsE (mulBoundsE ⟨8479085110683, 8479085110684⟩ ⟨-215073315060542, -215070493836508⟩)⟩
  have h1 : Encloses box1 (value 1102) := by
    exact endpoint_power_boxE (n := 1102) (Nat.succ_pos 1101)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig1102.1 FixedTrigs.trig1102.2
  let box2 : Box := ⟨mulBoundsE ⟨8475240592185, 8475240592186⟩ ⟨281278063787192, 281278183248702⟩, negBoundsE (mulBoundsE ⟨8475240592185, 8475240592186⟩ ⟨10524322886915, 10526068441926⟩)⟩
  have h2 : Encloses box2 (value 1103) := by
    exact endpoint_power_boxE (n := 1103) (Nat.succ_pos 1102)
      (sqrt_from_checked_block FixedSqrtTable.block22_checked (by
        simp only [FixedSqrtTable.block22, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig1103.1 FixedTrigs.trig1103.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2999429442141, -2999295472725⟩, ⟨6795620743719, 6795758288443⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_368 : Encloses ⟨⟨5509024534900, 5509193984423⟩, ⟨-4939706542636, -4939548687206⟩⟩ (paired 368) := by
  let box1 : Box := ⟨mulBoundsE ⟨8467567217509, 8467567217510⟩ ⟨-77302200919589, -77298152921684⟩, negBoundsE (mulBoundsE ⟨8467567217509, 8467567217510⟩ ⟨270652051908648, 270653204517843⟩)⟩
  have h1 : Encloses box1 (value 1105) := by
    exact endpoint_power_boxE (n := 1105) (Nat.succ_pos 1104)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1105.1 FixedTrigs.trig1105.2
  let box2 : Box := ⟨mulBoundsE ⟨8463738337722, 8463738337723⟩ ⟨-260550062646027, -260548477163961⟩, negBoundsE (mulBoundsE ⟨8463738337722, 8463738337723⟩ ⟨106497906938648, 106502003539376⟩)⟩
  have h2 : Encloses box2 (value 1106) := by
    exact endpoint_power_boxE (n := 1106) (Nat.succ_pos 1105)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig1106.1 FixedTrigs.trig1106.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5509024534900, 5509193984423⟩, ⟨-4939706542636, -4939548687206⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_369 : Encloses ⟨⟨-7042920474663, -7042742646002⟩, ⟨2173839466275, 2173898927204⟩⟩ (paired 369) := by
  let box1 : Box := ⟨mulBoundsE ⟨8456096134504, 8456096134505⟩ ⟨-42660374379044, -42656362198215⟩, negBoundsE (mulBoundsE ⟨8456096134504, 8456096134505⟩ ⟨-278224025906738, -278223370081038⟩)⟩
  have h1 : Encloses box1 (value 1108) := by
    exact endpoint_power_boxE (n := 1108) (Nat.succ_pos 1107)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig1108.1 FixedTrigs.trig1108.2
  let box2 : Box := ⟨mulBoundsE ⟨8452282787688, 8452282787689⟩ ⟨191859354863098, 191861262860156⟩, negBoundsE (mulBoundsE ⟨8452282787688, 8452282787689⟩ ⟨-205956449264076, -205955125238632⟩)⟩
  have h2 : Encloses box2 (value 1109) := by
    exact endpoint_power_boxE (n := 1109) (Nat.succ_pos 1108)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig1109.1 FixedTrigs.trig1109.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7042920474663, -7042742646002⟩, ⟨2173839466275, 2173898927204⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_370 : Encloses ⟨⟨7270786398291, 7271035372885⟩, ⟨1020880680439, 1020981961175⟩⟩ (paired 370) := by
  let box1 : Box := ⟨mulBoundsE ⟨8444671545453, 8444671545454⟩ ⟨156555593310921, 156558690053785⟩, negBoundsE (mulBoundsE ⟨8444671545453, 8444671545454⟩ ⟨233917965699757, 233919715946071⟩)⟩
  have h1 : Encloses box1 (value 1111) := by
    exact endpoint_power_boxE (n := 1111) (Nat.succ_pos 1110)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig1111.1 FixedTrigs.trig1111.2
  let box2 : Box := ⟨mulBoundsE ⟨8440873626868, 8440873626869⟩ ⟨-85835640856876, -85830436521043⟩, negBoundsE (mulBoundsE ⟨8440873626868, 8440873626869⟩ ⟨268067931703076, 268069558043786⟩)⟩
  have h2 : Encloses box2 (value 1112) := by
    exact endpoint_power_boxE (n := 1112) (Nat.succ_pos 1111)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig1112.1 FixedTrigs.trig1112.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7270786398291, 7271035372885⟩, ⟨1020880680439, 1020981961175⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_371 : Encloses ⟨⟨-6095078120673, -6094944971299⟩, ⟨-4042920395248, -4042817001016⟩⟩ (paired 371) := by
  let box1 : Box := ⟨mulBoundsE ⟨8433293137125, 8433293137126⟩ ⟨-241997653022395, -241996087596338⟩, negBoundsE (mulBoundsE ⟨8433293137125, 8433293137126⟩ ⟨-143757120656005, -143754112853961⟩)⟩
  have h1 : Encloses box1 (value 1114) := by
    exact endpoint_power_boxE (n := 1114) (Nat.succ_pos 1113)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig1114.1 FixedTrigs.trig1114.2
  let box2 : Box := ⟨mulBoundsE ⟨8429510543018, 8429510543019⟩ ⟨-38584618789896, -38581738845794⟩, negBoundsE (mulBoundsE ⟨8429510543018, 8429510543019⟩ ⟨-278818264176242, -278817820827657⟩)⟩
  have h2 : Encloses box2 (value 1115) := by
    exact endpoint_power_boxE (n := 1115) (Nat.succ_pos 1114)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig1115.1 FixedTrigs.trig1115.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6095078120673, -6094944971299⟩, ⟨-4042920395248, -4042817001016⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_372 : Encloses ⟨⟨3693883798412, 3694018049513⟩, ⟨6279935653461, 6280060419798⟩⟩ (paired 372) := by
  let box1 : Box := ⟨mulBoundsE ⟨8421960599234, 8421960599235⟩ ⟨280486877986276, 280487075826738⟩, negBoundsE (mulBoundsE ⟨8421960599234, 8421960599235⟩ ⟨23562197100531, 23563944239633⟩)⟩
  have h1 : Encloses box1 (value 1117) := by
    exact endpoint_power_boxE (n := 1117) (Nat.succ_pos 1116)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig1117.1 FixedTrigs.trig1117.2
  let box2 : Box := ⟨mulBoundsE ⟨8418193226825, 8418193226826⟩ ⟨157097541137225, 157101832096008⟩, negBoundsE (mulBoundsE ⟨8418193226825, 8418193226826⟩ ⟨233553602153758, 233556025983180⟩)⟩
  have h2 : Encloses box2 (value 1118) := by
    exact endpoint_power_boxE (n := 1118) (Nat.succ_pos 1117)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig1118.1 FixedTrigs.trig1118.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3693883798412, 3694018049513⟩, ⟨6279935653461, 6280060419798⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_373 : Encloses ⟨⟨-515524259463, -515382655378⟩, ⟨-7239771474845, -7239421952255⟩⟩ (paired 373) := by
  let box1 : Box := ⟨mulBoundsE ⟨8410673624407, 8410673624408⟩ ⟨-261852615881296, -261849387603634⟩, negBoundsE (mulBoundsE ⟨8410673624407, 8410673624408⟩ ⟨103253653717235, 103262354251790⟩)⟩
  have h1 : Encloses box1 (value 1120) := by
    exact endpoint_power_boxE (n := 1120) (Nat.succ_pos 1119)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig1120.1 FixedTrigs.trig1120.2
  let box2 : Box := ⟨mulBoundsE ⟨8406921371879, 8406921371880⟩ ⟨-244710557642002, -244709046266389⟩, negBoundsE (mulBoundsE ⟨8406921371879, 8406921371880⟩ ⟨-139088793179807, -139085795113769⟩)⟩
  have h2 : Encloses box2 (value 1121) := by
    exact endpoint_power_boxE (n := 1121) (Nat.succ_pos 1120)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig1121.1 FixedTrigs.trig1121.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-515524259463, -515382655378⟩, ⟨-7239771474845, -7239421952255⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_374 : Encloses ⟨⟨-2793696513684, -2793632553931⟩, ⟨6668563251080, 6668720942125⟩⟩ (paired 374) := by
  let box1 : Box := ⟨mulBoundsE ⟨8399431908145, 8399431908146⟩ ⟨187407634066826, 187409532659728⟩, negBoundsE (mulBoundsE ⟨8399431908145, 8399431908146⟩ ⟨-210015373928660, -210014086200423⟩)⟩
  have h1 : Encloses box1 (value 1123) := by
    exact endpoint_power_boxE (n := 1123) (Nat.succ_pos 1122)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig1123.1 FixedTrigs.trig1123.2
  let box2 : Box := ⟨mulBoundsE ⟨8395694674631, 8395694674632⟩ ⟨281152585705822, 281152830589305⟩, negBoundsE (mulBoundsE ⟨8395694674631, 8395694674632⟩ ⟨13463408732755, 13467407198374⟩)⟩
  have h2 : Encloses box2 (value 1124) := by
    exact endpoint_power_boxE (n := 1124) (Nat.succ_pos 1123)
      (sqrt_from_checked_block FixedSqrtTable.block23_checked (by
        simp only [FixedSqrtTable.block23, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig1124.1 FixedTrigs.trig1124.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2793696513684, -2793632553931⟩, ⟨6668563251080, 6668720942125⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk14_list_sound : List.Forall₂ Encloses chunkBoxes14 ((List.range' 350 25).map paired) := by
  dsimp only [chunkBoxes14]
  refine List.Forall₂.cons pair_350 ?_
  refine List.Forall₂.cons pair_351 ?_
  refine List.Forall₂.cons pair_352 ?_
  refine List.Forall₂.cons pair_353 ?_
  refine List.Forall₂.cons pair_354 ?_
  refine List.Forall₂.cons pair_355 ?_
  refine List.Forall₂.cons pair_356 ?_
  refine List.Forall₂.cons pair_357 ?_
  refine List.Forall₂.cons pair_358 ?_
  refine List.Forall₂.cons pair_359 ?_
  refine List.Forall₂.cons pair_360 ?_
  refine List.Forall₂.cons pair_361 ?_
  refine List.Forall₂.cons pair_362 ?_
  refine List.Forall₂.cons pair_363 ?_
  refine List.Forall₂.cons pair_364 ?_
  refine List.Forall₂.cons pair_365 ?_
  refine List.Forall₂.cons pair_366 ?_
  refine List.Forall₂.cons pair_367 ?_
  refine List.Forall₂.cons pair_368 ?_
  refine List.Forall₂.cons pair_369 ?_
  refine List.Forall₂.cons pair_370 ?_
  refine List.Forall₂.cons pair_371 ?_
  refine List.Forall₂.cons pair_372 ?_
  refine List.Forall₂.cons pair_373 ?_
  refine List.Forall₂.cons pair_374 ?_
  exact List.Forall₂.nil

theorem chunk14_encloses : Encloses chunkBox14 (blockValue 350 25) := by
  rw [← chunk14_eq]
  exact sum_sound chunk14_list_sound

end F8Direct.FixedEndpoint