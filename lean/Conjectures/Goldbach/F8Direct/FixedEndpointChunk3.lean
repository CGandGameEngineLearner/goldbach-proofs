import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs04
import Conjectures.Goldbach.F8Direct.FixedTrigs05
import Conjectures.Goldbach.F8Direct.FixedTrigs06

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes3 : List Box := [
  ⟨⟨10391197505031, 10391447894239⟩, ⟨28223925467856, 28224094436892⟩⟩,
  ⟨⟨24716277458121, 24716395478229⟩, ⟨17877016652102, 17877311670396⟩⟩,
  ⟨⟨30238722620079, 30239024105052⟩, ⟨6294914765442, 6295387482965⟩⟩,
  ⟨⟨31190894248435, 31191140290068⟩, ⟨-1535346543366, -1534890900966⟩⟩,
  ⟨⟨31217041918082, 31217212533881⟩, ⟨-4440944584532, -4440573317980⟩⟩,
  ⟨⟨31707682816350, 31707876810119⟩, ⟨-2388969864164, -2388594311381⟩⟩,
  ⟨⟨31692480516130, 31692720036307⟩, ⟨4635643492703, 4636160724829⟩⟩,
  ⟨⟨28029770528397, 28029981200886⟩, ⟨15909594240176, 15910020371675⟩⟩,
  ⟨⟨16563622134015, 16564000219313⟩, ⟨27847350195569, 27847497698106⟩⟩,
  ⟨⟨-4051079558201, -4050719226053⟩, ⟨32291266079006, 32291411388121⟩⟩,
  ⟨⟨-26109123718855, -26108855902984⟩, ⟨19624119257125, 19624778232826⟩⟩,
  ⟨⟨-31352640105454, -31352504791045⟩, ⟨-9483155158203, -9482660779377⟩⟩,
  ⟨⟨-6687728452921, -6687452122584⟩, ⟨-32137925887196, -32137845043838⟩⟩,
  ⟨⟨27617877783260, 27618181548358⟩, ⟨-17835777682657, -17835442092977⟩⟩,
  ⟨⟨23924226920420, 23924523137909⟩, ⟨22594424757376, 22594653526559⟩⟩,
  ⟨⟨-19689088869500, -19688641774803⟩, ⟨26383103548342, 26383349633608⟩⟩,
  ⟨⟨-26253698165285, -26253423976144⟩, ⟨-19854860225896, -19854506591623⟩⟩,
  ⟨⟨22978979380962, 22979209944232⟩, ⟨-23539940085002, -23539745585654⟩⟩,
  ⟨⟨17308504911799, 17308985669071⟩, ⟨27934168873671, 27934372451925⟩⟩,
  ⟨⟨-32175949129410, -32175853240558⟩, ⟨6441882880185, 6442216243315⟩⟩,
  ⟨⟨8784059748618, 8784463525309⟩, ⟨-31554538357273, -31554413844243⟩⟩,
  ⟨⟨21563140178279, 21563470384759⟩, ⟨24559613364909, 24559952976487⟩⟩,
  ⟨⟨-32581112109016, -32581066260619⟩, ⟨1119929264706, 1120252821414⟩⟩,
  ⟨⟨22324346297544, 22324769619324⟩, ⟨-23630423091617, -23630063218662⟩⟩,
  ⟨⟨-2610320661637, -2609997178212⟩, ⟨32301329178158, 32301368402099⟩⟩
]

def chunkBox3 : Box := ⟨⟨198738084195243, 198744887924054⟩, ⟨127636400537420, 127644092374516⟩⟩

private theorem chunk3_eq : sumBoxes chunkBoxes3 = chunkBox3 := by decide

private theorem pair_75 : Encloses ⟨⟨10391197505031, 10391447894239⟩, ⟨28223925467856, 28224094436892⟩⟩ (paired 75) := by
  let box1 : Box := ⟨mulBoundsE ⟨18723436937995, 18723436937996⟩ ⟨-78633438019950, -78630643305448⟩, negBoundsE (mulBoundsE ⟨18723436937995, 18723436937996⟩ ⟨-270269100494359, -270268279134082⟩)⟩
  have h1 : Encloses box1 (value 226) := by
    exact endpoint_power_boxE (n := 226) (Nat.succ_pos 225)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig226.1 FixedTrigs.trig226.2
  let box2 : Box := ⟨mulBoundsE ⟨18682150367492, 18682150367493⟩ ⟨-235367361831927, -235366390228844⟩, negBoundsE (mulBoundsE ⟨18682150367492, 18682150367493⟩ ⟨154370756380330, 154372478980068⟩)⟩
  have h2 : Encloses box2 (value 227) := by
    exact endpoint_power_boxE (n := 227) (Nat.succ_pos 226)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig227.1 FixedTrigs.trig227.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10391197505031, 10391447894239⟩, ⟨28223925467856, 28224094436892⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_76 : Encloses ⟨⟨24716277458121, 24716395478229⟩, ⟨17877016652102, 17877311670396⟩⟩ (paired 76) := by
  let box1 : Box := ⟨mulBoundsE ⟨18600390017306, 18600390017307⟩ ⟨93206173886910, 93207836552744⟩, negBoundsE (mulBoundsE ⟨18600390017306, 18600390017307⟩ ⟨-265595129751170, -265594541430185⟩)⟩
  have h1 : Encloses box1 (value 229) := by
    exact endpoint_power_boxE (n := 229) (Nat.succ_pos 228)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig229.1 FixedTrigs.trig229.2
  let box2 : Box := ⟨mulBoundsE ⟨18559910339254, 18559910339255⟩ ⟨-281431571251046, -281431447679692⟩, negBoundsE (mulBoundsE ⟨18559910339254, 18559910339255⟩ ⟨4944570693503, 4948455263291⟩)⟩
  have h2 : Encloses box2 (value 230) := by
    exact endpoint_power_boxE (n := 230) (Nat.succ_pos 229)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig230.1 FixedTrigs.trig230.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨24716277458121, 24716395478229⟩, ⟨17877016652102, 17877311670396⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_77 : Encloses ⟨⟨30238722620079, 30239024105052⟩, ⟨6294914765442, 6295387482965⟩⟩ (paired 77) := by
  let box1 : Box := ⟨mulBoundsE ⟨18479737565574, 18479737565575⟩ ⟨199251401767937, 199255347496903⟩, negBoundsE (mulBoundsE ⟨18479737565574, 18479737565575⟩ ⟨-198814884610734, -198809350618003⟩)⟩
  have h1 : Encloses box1 (value 232) := by
    exact endpoint_power_boxE (n := 232) (Nat.succ_pos 231)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig232.1 FixedTrigs.trig232.2
  let box2 : Box := ⟨mulBoundsE ⟨18440038835372, 18440038835373⟩ ⟨-261894354917405, -261893707172624⟩, negBoundsE (mulBoundsE ⟨18440038835372, 18440038835373⟩ ⟨-103149654671855, -103147984858685⟩)⟩
  have h2 : Encloses box2 (value 233) := by
    exact endpoint_power_boxE (n := 233) (Nat.succ_pos 232)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig233.1 FixedTrigs.trig233.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨30238722620079, 30239024105052⟩, ⟨6294914765442, 6295387482965⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_78 : Encloses ⟨⟨31190894248435, 31191140290068⟩, ⟨-1535346543366, -1534890900966⟩⟩ (paired 78) := by
  let box1 : Box := ⟨mulBoundsE ⟨18361402917042, 18361402917043⟩ ⟨246676272482153, 246677686911121⟩, negBoundsE (mulBoundsE ⟨18361402917042, 18361402917043⟩ ⟨-135569243623957, -135566369977002⟩)⟩
  have h1 : Encloses box1 (value 235) := by
    exact endpoint_power_boxE (n := 235) (Nat.succ_pos 234)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig235.1 FixedTrigs.trig235.2
  let box2 : Box := ⟨mulBoundsE ⟨18322460343156, 18322460343157⟩ ⟨-231965413329079, -231963051001050⟩, negBoundsE (mulBoundsE ⟨18322460343156, 18322460343157⟩ ⟨-159440944009245, -159436824052548⟩)⟩
  have h2 : Encloses box2 (value 236) := by
    exact endpoint_power_boxE (n := 236) (Nat.succ_pos 235)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig236.1 FixedTrigs.trig236.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨31190894248435, 31191140290068⟩, ⟨-1535346543366, -1534890900966⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_79 : Encloses ⟨⟨31217041918082, 31217212533881⟩, ⟨-4440944584532, -4440573317980⟩⟩ (paired 79) := by
  let box1 : Box := ⟨mulBoundsE ⟨18245312799060, 18245312799061⟩ ⟨261003962459966, 261005487787494⟩, negBoundsE (mulBoundsE ⟨18245312799060, 18245312799061⟩ ⟨-105380810798400, -105376831785515⟩)⟩
  have h1 : Encloses box1 (value 238) := by
    exact endpoint_power_boxE (n := 238) (Nat.succ_pos 237)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig238.1 FixedTrigs.trig238.2
  let box2 : Box := ⟨mulBoundsE ⟨18207102677960, 18207102677961⟩ ⟨-221053150255647, -221052041128083⟩, negBoundsE (mulBoundsE ⟨18207102677960, 18207102677961⟩ ⟨-174253316813827, -174251564535671⟩)⟩
  have h2 : Encloses box2 (value 239) := by
    exact endpoint_power_boxE (n := 239) (Nat.succ_pos 238)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig239.1 FixedTrigs.trig239.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨31217041918082, 31217212533881⟩, ⟨-4440944584532, -4440573317980⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_80 : Encloses ⟨⟨31707682816350, 31707876810119⟩, ⟨-2388969864164, -2388594311381⟩⟩ (paired 80) := by
  let box1 : Box := ⟨mulBoundsE ⟨18131397141418, 18131397141419⟩ ⟨256568733960389, 256569458403506⟩, negBoundsE (mulBoundsE ⟨18131397141418, 18131397141419⟩ ⟨-115761202074741, -115759521884567⟩)⟩
  have h1 : Encloses box1 (value 241) := by
    exact endpoint_power_boxE (n := 241) (Nat.succ_pos 240)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig241.1 FixedTrigs.trig241.2
  let box2 : Box := ⟨mulBoundsE ⟨18093896796948, 18093896796949⟩ ⟨-236157594461361, -236155302571160⟩, negBoundsE (mulBoundsE ⟨18093896796948, 18093896796949⟩ ⟨-153163087651457, -153158929093719⟩)⟩
  have h2 : Encloses box2 (value 242) := by
    exact endpoint_power_boxE (n := 242) (Nat.succ_pos 241)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig242.1 FixedTrigs.trig242.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨31707682816350, 31707876810119⟩, ⟨-2388969864164, -2388594311381⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_81 : Encloses ⟨⟨31692480516130, 31692720036307⟩, ⟨4635643492703, 4636160724829⟩⟩ (paired 81) := by
  let box1 : Box := ⟨mulBoundsE ⟨18019588898608, 18019588898609⟩ ⟨229261947837308, 229264374363701⟩, negBoundsE (mulBoundsE ⟨18019588898608, 18019588898609⟩ ⟨-163301074022705, -163296940533035⟩)⟩
  have h1 : Encloses box1 (value 244) := by
    exact endpoint_power_boxE (n := 244) (Nat.succ_pos 243)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig244.1 FixedTrigs.trig244.2
  let box2 : Box := ⟨mulBoundsE ⟨17982776625434, 17982776625435⟩ ⟨-266335836714540, -266334519124502⟩, negBoundsE (mulBoundsE ⟨17982776625434, 17982776625435⟩ ⟨-91071925474599, -91067971462560⟩)⟩
  have h2 : Encloses box2 (value 245) := by
    exact endpoint_power_boxE (n := 245) (Nat.succ_pos 244)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig245.1 FixedTrigs.trig245.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨31692480516130, 31692720036307⟩, ⟨4635643492703, 4636160724829⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_82 : Encloses ⟨⟨28029770528397, 28029981200886⟩, ⟨15909594240176, 15910020371675⟩⟩ (paired 82) := by
  let box1 : Box := ⟨mulBoundsE ⟨17909823883995, 17909823883996⟩ ⟨160233998868335, 160236925578226⟩, negBoundsE (mulBoundsE ⟨17909823883995, 17909823883996⟩ ⟨-231415538119102, -231413844723641⟩)⟩
  have h1 : Encloses box1 (value 247) := by
    exact endpoint_power_boxE (n := 247) (Nat.succ_pos 246)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig247.1 FixedTrigs.trig247.2
  let box2 : Box := ⟨mulBoundsE ⟨17873678894814, 17873678894815⟩ ⟨-280855621186993, -280855236141807⟩, negBoundsE (mulBoundsE ⟨17873678894814, 17873678894815⟩ ⟨18662720018323, 18667733923902⟩)⟩
  have h2 : Encloses box2 (value 248) := by
    exact endpoint_power_boxE (n := 248) (Nat.succ_pos 247)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig248.1 FixedTrigs.trig248.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨28029770528397, 28029981200886⟩, ⟨15909594240176, 15910020371675⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_83 : Encloses ⟨⟨16563622134015, 16564000219313⟩, ⟨27847350195569, 27847497698106⟩⟩ (paired 83) := by
  let box1 : Box := ⟨mulBoundsE ⟨17802040614970, 17802040614971⟩ ⟨31409062291538, 31414026486893⟩, negBoundsE (mulBoundsE ⟨17802040614970, 17802040614971⟩ ⟨-279717082667902, -279716478668570⟩)⟩
  have h1 : Encloses box1 (value 250) := by
    exact endpoint_power_boxE (n := 250) (Nat.succ_pos 249)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig250.1 FixedTrigs.trig250.2
  let box2 : Box := ⟨mulBoundsE ⟨17766542991185, 17766542991186⟩ ⟨-230946324369478, -230945308485731⟩, negBoundsE (mulBoundsE ⟨17766542991185, 17766542991186⟩ ⟨160909645463145, 160911377136635⟩)⟩
  have h2 : Encloses box2 (value 251) := by
    exact endpoint_power_boxE (n := 251) (Nat.succ_pos 250)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig251.1 FixedTrigs.trig251.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨16563622134015, 16564000219313⟩, ⟨27847350195569, 27847497698106⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_84 : Encloses ⟨⟨-4051079558201, -4050719226053⟩, ⟨32291266079006, 32291411388121⟩⟩ (paired 84) := by
  let box1 : Box := ⟨mulBoundsE ⟨17696180168231, 17696180168232⟩ ⟨-141316714183913, -141313770457918⟩, negBoundsE (mulBoundsE ⟨17696180168231, 17696180168232⟩ ⟨-243430753664188, -243429246184832⟩)⟩
  have h1 : Encloses box1 (value 253) := by
    exact endpoint_power_boxE (n := 253) (Nat.succ_pos 252)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig253.1 FixedTrigs.trig253.2
  let box2 : Box := ⟨mulBoundsE ⟨17661310813822, 17661310813823⟩ ⟨-77034930011848, -77032136800336⟩, negBoundsE (mulBoundsE ⟨17661310813822, 17661310813823⟩ ⟨270728238648094, 270729044038611⟩)⟩
  have h2 : Encloses box2 (value 254) := by
    exact endpoint_power_boxE (n := 254) (Nat.succ_pos 253)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig254.1 FixedTrigs.trig254.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4051079558201, -4050719226053⟩, ⟨32291266079006, 32291411388121⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_85 : Encloses ⟨⟨-26109123718855, -26108855902984⟩, ⟨19624119257125, 19624778232826⟩⟩ (paired 85) := by
  let box1 : Box := ⟨mulBoundsE ⟨17592186044416, 17592186044417⟩ ⟨-271546395752757, -271543819823058⟩, negBoundsE (mulBoundsE ⟨17592186044416, 17592186044417⟩ ⟨-74108908296114, -74099282158884⟩)⟩
  have h1 : Encloses box1 (value 256) := by
    exact endpoint_power_boxE (n := 256) (Nat.succ_pos 255)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig256.1 FixedTrigs.trig256.2
  let box2 : Box := ⟨mulBoundsE ⟨17557926642780, 17557926642781⟩ ⟨146483139041562, 146484851500625⟩, negBoundsE (mulBoundsE ⟨17557926642780, 17557926642781⟩ ⟨240354697865497, 240355617129618⟩)⟩
  have h2 : Encloses box2 (value 257) := by
    exact endpoint_power_boxE (n := 257) (Nat.succ_pos 256)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig257.1 FixedTrigs.trig257.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-26109123718855, -26108855902984⟩, ⟨19624119257125, 19624778232826⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_86 : Encloses ⟨⟨-31352640105454, -31352504791045⟩, ⟨-9483155158203, -9482660779377⟩⟩ (paired 86) := by
  let box1 : Box := ⟨mulBoundsE ⟨17490004041389, 17490004041390⟩ ⟨-224190525717347, -224188713915607⟩, negBoundsE (mulBoundsE ⟨17490004041389, 17490004041390⟩ ⟨170195989586457, 170198941998794⟩)⟩
  have h1 : Encloses box1 (value 259) := by
    exact endpoint_power_boxE (n := 259) (Nat.succ_pos 258)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig259.1 FixedTrigs.trig259.2
  let box2 : Box := ⟨mulBoundsE ⟨17456337014904, 17456337014905⟩ ⟨280922855652700, 280923222235868⟩, negBoundsE (mulBoundsE ⟨17456337014904, 17456337014905⟩ ⟨17615912538713, 17620926051221⟩)⟩
  have h2 : Encloses box2 (value 260) := by
    exact endpoint_power_boxE (n := 260) (Nat.succ_pos 259)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig260.1 FixedTrigs.trig260.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-31352640105454, -31352504791045⟩, ⟨-9483155158203, -9482660779377⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_87 : Encloses ⟨⟨-6687728452921, -6687452122584⟩, ⟨-32137925887196, -32137845043838⟩⟩ (paired 87) := by
  let box1 : Box := ⟨mulBoundsE ⟨17389582135529, 17389582135530⟩ ⟨36061643446049, 36064409354528⟩, negBoundsE (mulBoundsE ⟨17389582135529, 17389582135530⟩ ⟨279154989230747, 279155392687093⟩)⟩
  have h1 : Encloses box1 (value 262) := by
    exact endpoint_power_boxE (n := 262) (Nat.succ_pos 261)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig262.1 FixedTrigs.trig262.2
  let box2 : Box := ⟨mulBoundsE ⟨17356490607664, 17356490607665⟩ ⟨144585417399423, 144587127542467⟩, negBoundsE (mulBoundsE ⟨17356490607664, 17356490607665⟩ ⟨-241501949078773, -241501042245474⟩)⟩
  have h2 : Encloses box2 (value 263) := by
    exact endpoint_power_boxE (n := 263) (Nat.succ_pos 262)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig263.1 FixedTrigs.trig263.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6687728452921, -6687452122584⟩, ⟨-32137925887196, -32137845043838⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_88 : Encloses ⟨⟨27617877783260, 27618181548358⟩, ⟨-17835777682657, -17835442092977⟩⟩ (paired 88) := by
  let box1 : Box := ⟨mulBoundsE ⟨17290870370430, 17290870370431⟩ ⟨271921864520595, 271922626831347⟩, negBoundsE (mulBoundsE ⟨17290870370430, 17290870370431⟩ ⟨72706616033636, 72709405354947⟩)⟩
  have h1 : Encloses box1 (value 265) := by
    exact endpoint_power_boxE (n := 265) (Nat.succ_pos 264)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig265.1 FixedTrigs.trig265.2
  let box2 : Box := ⟨mulBoundsE ⟨17258338130191, 17258338130192⟩ ⟨-178003704273941, -177999513762921⟩, negBoundsE (mulBoundsE ⟨17258338130191, 17258338130192⟩ ⟨-218046267071062, -218043588348283⟩)⟩
  have h2 : Encloses box2 (value 266) := by
    exact endpoint_power_boxE (n := 266) (Nat.succ_pos 265)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig266.1 FixedTrigs.trig266.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨27617877783260, 27618181548358⟩, ⟨-17835777682657, -17835442092977⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_89 : Encloses ⟨⟨23924226920420, 23924523137909⟩, ⟨22594424757376, 22594653526559⟩⟩ (paired 89) := by
  let box1 : Box := ⟨mulBoundsE ⟨17193820752472, 17193820752473⟩ ⟨140553729941038, 140557791126526⟩, negBoundsE (mulBoundsE ⟨17193820752472, 17193820752473⟩ ⟨-243870339918435, -243868281686423⟩)⟩
  have h1 : Encloses box1 (value 268) := by
    exact endpoint_power_boxE (n := 268) (Nat.succ_pos 267)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig268.1 FixedTrigs.trig268.2
  let box2 : Box := ⟨mulBoundsE ⟨17161832221040, 17161832221041⟩ ⟨-251571572979833, -251570783407099⟩, negBoundsE (mulBoundsE ⟨17161832221040, 17161832221041⟩ ⟨126253282979140, 126254973004261⟩)⟩
  have h2 : Encloses box2 (value 269) := by
    exact endpoint_power_boxE (n := 269) (Nat.succ_pos 268)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig269.1 FixedTrigs.trig269.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨23924226920420, 23924523137909⟩, ⟨22594424757376, 22594653526559⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_90 : Encloses ⟨⟨-19689088869500, -19688641774803⟩, ⟨26383103548342, 26383349633608⟩⟩ (paired 90) := by
  let box1 : Box := ⟨mulBoundsE ⟨17098387152771, 17098387152772⟩ ⟨-222515459965135, -222514364172640⟩, negBoundsE (mulBoundsE ⟨17098387152771, 17098387152772⟩ ⟨-172382071309571, -172380322103472⟩)⟩
  have h1 : Encloses box1 (value 271) := by
    exact endpoint_power_boxE (n := 271) (Nat.succ_pos 270)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig271.1 FixedTrigs.trig271.2
  let box2 : Box := ⟨mulBoundsE ⟨17066927352151, 17066927352152⟩ ⟨101788869402564, 101795145264741⟩, negBoundsE (mulBoundsE ⟨17066927352151, 17066927352152⟩ ⟨262423216526761, 262425522638446⟩)⟩
  have h2 : Encloses box2 (value 272) := by
    exact endpoint_power_boxE (n := 272) (Nat.succ_pos 271)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig272.1 FixedTrigs.trig272.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-19689088869500, -19688641774803⟩, ⟨26383103548342, 26383349633608⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_91 : Encloses ⟨⟨-26253698165285, -26253423976144⟩, ⟨-19854860225896, -19854506591623⟩⟩ (paired 91) := by
  let box1 : Box := ⟨mulBoundsE ⟨17004525215050, 17004525215051⟩ ⟨-175417332342224, -175414365329009⟩, negBoundsE (mulBoundsE ⟨17004525215050, 17004525215051⟩ ⟨220129576225397, 220131451660962⟩)⟩
  have h1 : Encloses box1 (value 274) := by
    exact endpoint_power_boxE (n := 274) (Nat.succ_pos 273)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig274.1 FixedTrigs.trig274.2
  let box2 : Box := ⟨mulBoundsE ⟨16973579738604, 16973579738605⟩ ⟨259629610948746, 259631185438650⟩, negBoundsE (mulBoundsE ⟨16973579738604, 16973579738605⟩ ⟨-108722822627991, -108718837121845⟩)⟩
  have h2 : Encloses box2 (value 275) := by
    exact endpoint_power_boxE (n := 275) (Nat.succ_pos 274)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig275.1 FixedTrigs.trig275.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-26253698165285, -26253423976144⟩, ⟨-19854860225896, -19854506591623⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_92 : Encloses ⟨⟨22978979380962, 22979209944232⟩, ⟨-23539940085002, -23539745585654⟩⟩ (paired 92) := by
  let box1 : Box := ⟨mulBoundsE ⟨16912192269008, 16912192269009⟩ ⟨237480149918344, 237481099674542⟩, negBoundsE (mulBoundsE ⟨16912192269008, 16912192269009⟩ ⟨151098828113409, 151100546403676⟩)⟩
  have h1 : Encloses box1 (value 277) := by
    exact endpoint_power_boxE (n := 277) (Nat.succ_pos 276)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig277.1 FixedTrigs.trig277.2
  let box2 : Box := ⟨mulBoundsE ⟨16881747253737, 16881747253738⟩ ⟨-145230616776797, -145227723987916⟩, negBoundsE (mulBoundsE ⟨16881747253737, 16881747253738⟩ ⟨-241116190953713, -241114669390631⟩)⟩
  have h2 : Encloses box2 (value 278) := by
    exact endpoint_power_boxE (n := 278) (Nat.succ_pos 277)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig278.1 FixedTrigs.trig278.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨22978979380962, 22979209944232⟩, ⟨-23539940085002, -23539745585654⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_93 : Encloses ⟨⟨17308504911799, 17308985669071⟩, ⟨27934168873671, 27934372451925⟩⟩ (paired 93) := by
  let box1 : Box := ⟨mulBoundsE ⟨16821347248815, 16821347248816⟩ ⟨94708236580405, 94714492797588⟩, negBoundsE (mulBoundsE ⟨16821347248815, 16821347248816⟩ ⟨-265063177182220, -265061034320828⟩)⟩
  have h1 : Encloses box1 (value 280) := by
    exact endpoint_power_boxE (n := 280) (Nat.succ_pos 279)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig280.1 FixedTrigs.trig280.2
  let box2 : Box := ⟨mulBoundsE ⟨16791389349262, 16791389349263⟩ ⟨-195267997009844, -195266205428513⟩, negBoundsE (mulBoundsE ⟨16791389349262, 16791389349263⟩ ⟨202728062693473, 202729328602275⟩)⟩
  have h2 : Encloses box2 (value 281) := by
    exact endpoint_power_boxE (n := 281) (Nat.succ_pos 280)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig281.1 FixedTrigs.trig281.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨17308504911799, 17308985669071⟩, ⟨27934168873671, 27934372451925⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_94 : Encloses ⟨⟨-32175949129410, -32175853240558⟩, ⟨6441882880185, 6442216243315⟩⟩ (paired 94) := by
  let box1 : Box := ⟨mulBoundsE ⟨16731950616365, 16731950616366⟩ ⟨-281471630825043, -281471566807684⟩, negBoundsE (mulBoundsE ⟨16731950616365, 16731950616366⟩ ⟨-1379791778074, -1378159202974⟩)⟩
  have h1 : Encloses box1 (value 283) := by
    exact endpoint_power_boxE (n := 283) (Nat.succ_pos 282)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig283.1 FixedTrigs.trig283.2
  let box2 : Box := ⟨mulBoundsE ⟨16702466980037, 16702466980038⟩ ⟨260268689109841, 260270240927081⟩, negBoundsE (mulBoundsE ⟨16702466980037, 16702466980038⟩ ⟨107179947973377, 107183930451701⟩)⟩
  have h2 : Encloses box2 (value 284) := by
    exact endpoint_power_boxE (n := 284) (Nat.succ_pos 283)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig284.1 FixedTrigs.trig284.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-32175949129410, -32175853240558⟩, ⟨6441882880185, 6442216243315⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_95 : Encloses ⟨⟨8784059748618, 8784463525309⟩, ⟨-31554538357273, -31554413844243⟩⟩ (paired 95) := by
  let box1 : Box := ⟨mulBoundsE ⟨16643964288974, 16643964288975⟩ ⟨121354631765364, 121358702358200⟩, negBoundsE (mulBoundsE ⟨16643964288974, 16643964288975⟩ ⟨253969029190470, 253970817181375⟩)⟩
  have h1 : Encloses box1 (value 286) := by
    exact endpoint_power_boxE (n := 286) (Nat.succ_pos 285)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig286.1 FixedTrigs.trig286.2
  let box2 : Box := ⟨mulBoundsE ⟨16614942533175, 16614942533176⟩ ⟨-27247566886947, -27244804179087⟩, negBoundsE (mulBoundsE ⟨16614942533175, 16614942533176⟩ ⟨-280153345599941, -280153027329551⟩)⟩
  have h2 : Encloses box2 (value 287) := by
    exact endpoint_power_boxE (n := 287) (Nat.succ_pos 286)
      (sqrt_from_checked_block FixedSqrtTable.block5_checked (by
        simp only [FixedSqrtTable.block5, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig287.1 FixedTrigs.trig287.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8784059748618, 8784463525309⟩, ⟨-31554538357273, -31554413844243⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_96 : Encloses ⟨⟨21563140178279, 21563470384759⟩, ⟨24559613364909, 24559952976487⟩⟩ (paired 96) := by
  let box1 : Box := ⟨mulBoundsE ⟨16557351571215, 16557351571216⟩ ⟨150547135962298, 150550040166537⟩, negBoundsE (mulBoundsE ⟨16557351571215, 16557351571216⟩ ⟨-237831161620202, -237829579955714⟩)⟩
  have h1 : Encloses box1 (value 289) := by
    exact endpoint_power_boxE (n := 289) (Nat.succ_pos 288)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig289.1 FixedTrigs.trig289.2
  let box2 : Box := ⟨mulBoundsE ⟨16528779761192, 16528779761193⟩ ⟨-216402386136844, -216399672147649⟩, negBoundsE (mulBoundsE ⟨16528779761192, 16528779761193⟩ ⟨179994450499905, 179998649478056⟩)⟩
  have h2 : Encloses box2 (value 290) := by
    exact endpoint_power_boxE (n := 290) (Nat.succ_pos 289)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig290.1 FixedTrigs.trig290.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨21563140178279, 21563470384759⟩, ⟨24559613364909, 24559952976487⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_97 : Encloses ⟨⟨-32581112109016, -32581066260619⟩, ⟨1119929264706, 1120252821414⟩⟩ (paired 97) := by
  let box1 : Box := ⟨mulBoundsE ⟨16472077090609, 16472077090610⟩ ⟨-279950768999738, -279950314114900⟩, negBoundsE (mulBoundsE ⟨16472077090609, 16472077090610⟩ ⟨29253084561833, 29256975851433⟩)⟩
  have h1 : Encloses box1 (value 292) := by
    exact endpoint_power_boxE (n := 292) (Nat.succ_pos 291)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig292.1 FixedTrigs.trig292.2
  let box2 : Box := ⟨mulBoundsE ⟨16443943718938, 16443943718939⟩ ⟨277268749468215, 277269078603190⟩, negBoundsE (mulBoundsE ⟨16443943718938, 16443943718939⟩ ⟨48477131702037, 48478772153660⟩)⟩
  have h2 : Encloses box2 (value 293) := by
    exact endpoint_power_boxE (n := 293) (Nat.succ_pos 292)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig293.1 FixedTrigs.trig293.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-32581112109016, -32581066260619⟩, ⟨1119929264706, 1120252821414⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_98 : Encloses ⟨⟨22324346297544, 22324769619324⟩, ⟨-23630423091617, -23630063218662⟩⟩ (paired 98) := by
  let box1 : Box := ⟨mulBoundsE ⟨16388106736936, 16388106736937⟩ ⟨216609333617356, 216611262781514⟩, negBoundsE (mulBoundsE ⟨16388106736936, 16388106736937⟩ ⟨179743168226778, 179746148012393⟩)⟩
  have h1 : Encloses box1 (value 295) := by
    exact endpoint_power_boxE (n := 295) (Nat.succ_pos 294)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig295.1 FixedTrigs.trig295.2
  let box2 : Box := ⟨mulBoundsE ⟨16360400704042, 16360400704043⟩ ⟨-167111769646810, -167106418974752⟩, negBoundsE (mulBoundsE ⟨16360400704042, 16360400704043⟩ ⟨-226502626508378, -226499419851824⟩)⟩
  have h2 : Encloses box2 (value 296) := by
    exact endpoint_power_boxE (n := 296) (Nat.succ_pos 295)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig296.1 FixedTrigs.trig296.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨22324346297544, 22324769619324⟩, ⟨-23630423091617, -23630063218662⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_99 : Encloses ⟨⟨-2610320661637, -2609997178212⟩, ⟨32301329178158, 32301368402099⟩⟩ (paired 99) := by
  let box1 : Box := ⟨mulBoundsE ⟨16305407604900, 16305407604901⟩ ⟨-51719851547823, -51717077673923⟩, negBoundsE (mulBoundsE ⟨16305407604900, 16305407604901⟩ ⟨-276683061760326, -276682506126857⟩)⟩
  have h1 : Encloses box1 (value 298) := by
    exact endpoint_power_boxE (n := 298) (Nat.succ_pos 297)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig298.1 FixedTrigs.trig298.2
  let box2 : Box := ⟨mulBoundsE ⟨16278118200662, 16278118200663⟩ ⟨-6672708436950, -6669893409822⟩, negBoundsE (mulBoundsE ⟨16278118200662, 16278118200663⟩ ⟨281395845768931, 281395967449251⟩)⟩
  have h2 : Encloses box2 (value 299) := by
    exact endpoint_power_boxE (n := 299) (Nat.succ_pos 298)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig299.1 FixedTrigs.trig299.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2610320661637, -2609997178212⟩, ⟨32301329178158, 32301368402099⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk3_list_sound : List.Forall₂ Encloses chunkBoxes3 ((List.range' 75 25).map paired) := by
  dsimp only [chunkBoxes3]
  refine List.Forall₂.cons pair_75 ?_
  refine List.Forall₂.cons pair_76 ?_
  refine List.Forall₂.cons pair_77 ?_
  refine List.Forall₂.cons pair_78 ?_
  refine List.Forall₂.cons pair_79 ?_
  refine List.Forall₂.cons pair_80 ?_
  refine List.Forall₂.cons pair_81 ?_
  refine List.Forall₂.cons pair_82 ?_
  refine List.Forall₂.cons pair_83 ?_
  refine List.Forall₂.cons pair_84 ?_
  refine List.Forall₂.cons pair_85 ?_
  refine List.Forall₂.cons pair_86 ?_
  refine List.Forall₂.cons pair_87 ?_
  refine List.Forall₂.cons pair_88 ?_
  refine List.Forall₂.cons pair_89 ?_
  refine List.Forall₂.cons pair_90 ?_
  refine List.Forall₂.cons pair_91 ?_
  refine List.Forall₂.cons pair_92 ?_
  refine List.Forall₂.cons pair_93 ?_
  refine List.Forall₂.cons pair_94 ?_
  refine List.Forall₂.cons pair_95 ?_
  refine List.Forall₂.cons pair_96 ?_
  refine List.Forall₂.cons pair_97 ?_
  refine List.Forall₂.cons pair_98 ?_
  refine List.Forall₂.cons pair_99 ?_
  exact List.Forall₂.nil

theorem chunk3_encloses : Encloses chunkBox3 (blockValue 75 25) := by
  rw [← chunk3_eq]
  exact sum_sound chunk3_list_sound

end F8Direct.FixedEndpoint