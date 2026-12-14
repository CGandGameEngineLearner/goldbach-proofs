import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs03
import Conjectures.Goldbach.F8Direct.FixedTrigs04

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes2 : List Box := [
  ⟨⟨-2311818423456, -2311601661884⟩, ⟨-6851378146582, -6850832511307⟩⟩,
  ⟨⟨-3799023101318, -3798468990976⟩, ⟨-1975453496119, -1975176583649⟩⟩,
  ⟨⟨-1479564232428, -1479222784834⟩, ⟨-98598272639, -98554238514⟩⟩,
  ⟨⟨1157010570718, 1157798611818⟩, ⟨180263129757, 180337011308⟩⟩,
  ⟨⟨3315348270215, 3315785890260⟩, ⟨1577192096718, 1577391668353⟩⟩,
  ⟨⟨2714374112735, 2714549421049⟩, ⟨5380938589246, 5381285824924⟩⟩,
  ⟨⟨-4104579700495, -4104299857054⟩, ⟨7144770273200, 7145304281561⟩⟩,
  ⟨⟨-9984295154104, -9983869973727⟩, ⟨-2591601967265, -2591533039874⟩⟩,
  ⟨⟨3500675359866, 3500950789113⟩, ⟨-11746422338801, -11745644526238⟩⟩,
  ⟨⟨11468140911483, 11468427053562⟩, ⟨8151778578602, 8151967825107⟩⟩,
  ⟨⟨-14849833242450, -14849413137421⟩, ⟨5283554377814, 5283660353725⟩⟩,
  ⟨⟨8950812257524, 8951066404744⟩, ⟨-14846733950497, -14846243051016⟩⟩,
  ⟨⟨-2263023959569, -2262779605059⟩, ⟨18662354472163, 18662860361586⟩⟩,
  ⟨⟨-909234708022, -909018529557⟩, ⟨-20136773614343, -20136358773975⟩⟩,
  ⟨⟨-796225754989, -796043334989⟩, ⟨21399948610711, 21400280966505⟩⟩,
  ⟨⟨7952112121083, 7952324261336⟩, ⟨-21131701644359, -21131267206812⟩⟩,
  ⟨⟨-18757989350579, -18757524262312⟩, ⟨14407575028334, 14407705288335⟩⟩,
  ⟨⟨24443371798414, 24443726166966⟩, ⟨3123282837249, 3123603861102⟩⟩,
  ⟨⟨-10932832038678, -10932584052573⟩, ⟨-23096283597730, -23096007869101⟩⟩,
  ⟨⟨-18420644797532, -18420438253307⟩, ⟨18896097841915, 18896537713922⟩⟩,
  ⟨⟨22042830623826, 22042992221907⟩, ⟨15859098402420, 15859387162743⟩⟩,
  ⟨⟨17426941476371, 17427158752585⟩, ⟨-21730825147073, -21730616439090⟩⟩,
  ⟨⟨-17175395193372, -17175168285862⟩, ⟨-22735840852083, -22735634357503⟩⟩,
  ⟨⟨-28443219524041, -28442853812481⟩, ⟨6026288880828, 6026764631213⟩⟩,
  ⟨⟨-11921917866671, -11921371922454⟩, ⟨27093754674496, 27093993718328⟩⟩
]

def chunkBox2 : Box := ⟨⟨-43177979545469, -43169878891150⟩, ⟨6245284765962, 6253212071633⟩⟩

private theorem chunk2_eq : sumBoxes chunkBoxes2 = chunkBox2 := by decide

private theorem pair_50 : Encloses ⟨⟨-2311818423456, -2311601661884⟩, ⟨-6851378146582, -6850832511307⟩⟩ (paired 50) := by
  let box1 : Box := ⟨mulBoundsE ⟨22906108748001, 22906108748002⟩ ⟨-278040919580311, -278040625607516⟩, negBoundsE (mulBoundsE ⟨22906108748001, 22906108748002⟩ ⟨-43835609465135, -43834026990734⟩)⟩
  have h1 : Encloses box1 (value 151) := by
    exact endpoint_power_boxE (n := 151) (Nat.succ_pos 150)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig151.1 FixedTrigs.trig151.2
  let box2 : Box := ⟨mulBoundsE ⟨22830635367375, 22830635367376⟩ ⟨-250460431370894, -250458053899410⟩, negBoundsE (mulBoundsE ⟨22830635367375, 22830635367376⟩ ⟨-128448396033167, -128443256695467⟩)⟩
  have h2 : Encloses box2 (value 152) := by
    exact endpoint_power_boxE (n := 152) (Nat.succ_pos 151)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig152.1 FixedTrigs.trig152.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2311818423456, -2311601661884⟩, ⟨-6851378146582, -6850832511307⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_51 : Encloses ⟨⟨-3799023101318, -3798468990976⟩, ⟨-1975453496119, -1975176583649⟩⟩ (paired 51) := by
  let box1 : Box := ⟨mulBoundsE ⟨22681900003195, 22681900003196⟩ ⟨-156888425835291, -156884314522655⟩, negBoundsE (mulBoundsE ⟨22681900003195, 22681900003196⟩ ⟨-233699319228358, -233696998938458⟩)⟩
  have h1 : Encloses box1 (value 154) := by
    exact endpoint_power_boxE (n := 154) (Nat.succ_pos 153)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig154.1 FixedTrigs.trig154.2
  let box2 : Box := ⟨mulBoundsE ⟨22608614189637, 22608614189638⟩ ⟨-110102297399648, -110099523421013⟩, negBoundsE (mulBoundsE ⟨22608614189637, 22608614189638⟩ ⟨-259048725351142, -259047605629873⟩)⟩
  have h2 : Encloses box2 (value 155) := by
    exact endpoint_power_boxE (n := 155) (Nat.succ_pos 154)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig155.1 FixedTrigs.trig155.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3799023101318, -3798468990976⟩, ⟨-1975453496119, -1975176583649⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_52 : Encloses ⟨⟨-1479564232428, -1479222784834⟩, ⟨-98598272639, -98554238514⟩⟩ (paired 52) := by
  let box1 : Box := ⟨mulBoundsE ⟨22464148721860, 22464148721861⟩ ⟨-41387631053413, -41386049258015⟩, negBoundsE (mulBoundsE ⟨22464148721860, 22464148721861⟩ ⟨-278415822285470, -278415541686139⟩)⟩
  have h1 : Encloses box1 (value 157) := by
    exact endpoint_power_boxE (n := 157) (Nat.succ_pos 156)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig157.1 FixedTrigs.trig157.2
  let box2 : Box := ⟨mulBoundsE ⟨22392946803535, 22392946803536⟩ ⟨-22924100661460, -22921395556749⟩, negBoundsE (mulBoundsE ⟨22392946803535, 22392946803536⟩ ⟨-280540169032925, -280539897024134⟩)⟩
  have h2 : Encloses box2 (value 158) := by
    exact endpoint_power_boxE (n := 158) (Nat.succ_pos 157)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig158.1 FixedTrigs.trig158.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1479564232428, -1479222784834⟩, ⟨-98598272639, -98554238514⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_53 : Encloses ⟨⟨1157010570718, 1157798611818⟩, ⟨180263129757, 180337011308⟩⟩ (paired 53) := by
  let box1 : Box := ⟨mulBoundsE ⟨22252550768713, 22252550768714⟩ ⟨-19442729102980, -19435517636698⟩, negBoundsE (mulBoundsE ⟨22252550768713, 22252550768714⟩ ⟨-280803200747824, -280802650304810⟩)⟩
  have h1 : Encloses box1 (value 160) := by
    exact endpoint_power_boxE (n := 160) (Nat.succ_pos 159)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig160.1 FixedTrigs.trig160.2
  let box2 : Box := ⟨mulBoundsE ⟨22183335824157, 22183335824158⟩ ⟨-34186976487004, -34184211333440⟩, negBoundsE (mulBoundsE ⟨22183335824157, 22183335824158⟩ ⟨-279391509048751, -279391123757468⟩)⟩
  have h2 : Encloses box2 (value 161) := by
    exact endpoint_power_boxE (n := 161) (Nat.succ_pos 160)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig161.1 FixedTrigs.trig161.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1157010570718, 1157798611818⟩, ⟨180263129757, 180337011308⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_54 : Encloses ⟨⟨3315348270215, 3315785890260⟩, ⟨1577192096718, 1577391668353⟩⟩ (paired 54) := by
  let box1 : Box := ⟨mulBoundsE ⟨22046821691873, 22046821691874⟩ ⟨-94475712348424, -94474106219217⟩, negBoundsE (mulBoundsE ⟨22046821691873, 22046821691874⟩ ⟨-265146764848810, -265146188264703⟩)⟩
  have h1 : Encloses box1 (value 163) := by
    exact endpoint_power_boxE (n := 163) (Nat.succ_pos 162)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig163.1 FixedTrigs.trig163.2
  let box2 : Box := ⟨mulBoundsE ⟨21979502995205, 21979502995206⟩ ⟨-137226238974116, -137222245751552⟩, negBoundsE (mulBoundsE ⟨21979502995205, 21979502995206⟩ ⟨-245760362617743, -245758385203916⟩)⟩
  have h2 : Encloses box2 (value 164) := by
    exact endpoint_power_boxE (n := 164) (Nat.succ_pos 163)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig164.1 FixedTrigs.trig164.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3315348270215, 3315785890260⟩, ⟨1577192096718, 1577391668353⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_55 : Encloses ⟨⟨2714374112735, 2714549421049⟩, ⟨5380938589246, 5381285824924⟩⟩ (paired 55) := by
  let box1 : Box := ⟨mulBoundsE ⟨21846695114715, 21846695114716⟩ ⟨-229651609482019, -229649921240362⟩, negBoundsE (mulBoundsE ⟨21846695114715, 21846695114716⟩ ⟨-162754896608739, -162752023594820⟩)⟩
  have h1 : Encloses box1 (value 166) := by
    exact endpoint_power_boxE (n := 166) (Nat.succ_pos 165)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig166.1 FixedTrigs.trig166.2
  let box2 : Box := ⟨mulBoundsE ⟨21781187635571, 21781187635572⟩ ⟨-265420308766099, -265419736602536⟩, negBoundsE (mulBoundsE ⟨21781187635571, 21781187635572⟩ ⟨-93704453073806, -93702847454538⟩)⟩
  have h2 : Encloses box2 (value 167) := by
    exact endpoint_power_boxE (n := 167) (Nat.succ_pos 166)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig167.1 FixedTrigs.trig167.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2714374112735, 2714549421049⟩, ⟨5380938589246, 5381285824924⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_56 : Encloses ⟨⟨-4104579700495, -4104299857054⟩, ⟨7144770273200, 7145304281561⟩⟩ (paired 56) := by
  let box1 : Box := ⟨mulBoundsE ⟨21651921285435, 21651921285436⟩ ⟨-267000985010088, -267000058348983⟩, negBoundsE (mulBoundsE ⟨21651921285435, 21651921285436⟩ ⟨89099012184876, 89101817621526⟩)⟩
  have h1 : Encloses box1 (value 169) := by
    exact endpoint_power_boxE (n := 169) (Nat.succ_pos 168)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig169.1 FixedTrigs.trig169.2
  let box2 : Box := ⟨mulBoundsE ⟨21588145237370, 21588145237371⟩ ⟨-214275311243177, -214272591929827⟩, negBoundsE (mulBoundsE ⟨21588145237370, 21588145237371⟩ ⟨182521450752607, 182525599645235⟩)⟩
  have h2 : Encloses box2 (value 170) := by
    exact endpoint_power_boxE (n := 170) (Nat.succ_pos 169)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig170.1 FixedTrigs.trig170.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4104579700495, -4104299857054⟩, ⟨7144770273200, 7145304281561⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_57 : Encloses ⟨⟨-9984295154104, -9983869973727⟩, ⟨-2591601967265, -2591533039874⟩⟩ (paired 57) := by
  let box1 : Box := ⟨mulBoundsE ⟨21462265766389, 21462265766390⟩ ⟨1429635925221, 1433520310360⟩, negBoundsE (mulBoundsE ⟨21462265766389, 21462265766390⟩ ⟨281471298304335, 281471374068949⟩)⟩
  have h1 : Encloses box1 (value 172) := by
    exact endpoint_power_boxE (n := 172) (Nat.succ_pos 171)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig172.1 FixedTrigs.trig172.2
  let box2 : Box := ⟨mulBoundsE ⟨21400146198283, 21400146198284⟩ ⟨132754988489173, 132756685203279⟩, negBoundsE (mulBoundsE ⟨21400146198283, 21400146198284⟩ ⟨248201217099451, 248202047713128⟩)⟩
  have h2 : Encloses box2 (value 173) := by
    exact endpoint_power_boxE (n := 173) (Nat.succ_pos 172)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig173.1 FixedTrigs.trig173.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9984295154104, -9983869973727⟩, ⟨-2591601967265, -2591533039874⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_58 : Encloses ⟨⟨3500675359866, 3500950789113⟩, ⟨-11746422338801, -11745644526238⟩⟩ (paired 58) := by
  let box1 : Box := ⟨mulBoundsE ⟨21277508247545, 21277508247546⟩ ⟨281466694829219, 281466779983681⟩, negBoundsE (mulBoundsE ⟨21277508247545, 21277508247546⟩ ⟨2151744334939, 2155572452383⟩)⟩
  have h1 : Encloses box1 (value 175) := by
    exact endpoint_power_boxE (n := 175) (Nat.succ_pos 174)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig175.1 FixedTrigs.trig175.2
  let box2 : Box := ⟨mulBoundsE ⟨21216974673256, 21216974673257⟩ ⟨235824464502439, 235828033086854⟩, negBoundsE (mulBoundsE ⟨21216974673256, 21216974673257⟩ ⟨-153672179649775, -153665699839429⟩)⟩
  have h2 : Encloses box2 (value 176) := by
    exact endpoint_power_boxE (n := 176) (Nat.succ_pos 175)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig176.1 FixedTrigs.trig176.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3500675359866, 3500950789113⟩, ⟨-11746422338801, -11745644526238⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_59 : Encloses ⟨⟨11468140911483, 11468427053562⟩, ⟨8151778578602, 8151967825107⟩⟩ (paired 59) := by
  let box1 : Box := ⟨mulBoundsE ⟨21097441470400, 21097441470401⟩ ⟨-76037245524523, -76034453233652⟩, negBoundsE (mulBoundsE ⟨21097441470400, 21097441470401⟩ ⟨-271010936483690, -271010141046804⟩)⟩
  have h1 : Encloses box1 (value 178) := by
    exact endpoint_power_boxE (n := 178) (Nat.succ_pos 177)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig178.1 FixedTrigs.trig178.2
  let box2 : Box := ⟨mulBoundsE ⟨21038427532507, 21038427532508⟩ ⟨-229684830635433, -229683802438757⟩, negBoundsE (mulBoundsE ⟨21038427532507, 21038427532508⟩ ⟨-162706975023099, -162705240745614⟩)⟩
  have h2 : Encloses box2 (value 179) := by
    exact endpoint_power_boxE (n := 179) (Nat.succ_pos 178)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig179.1 FixedTrigs.trig179.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11468140911483, 11468427053562⟩, ⟨8151778578602, 8151967825107⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_60 : Encloses ⟨⟨-14849833242450, -14849413137421⟩, ⟨5283554377814, 5283660353725⟩⟩ (paired 60) := by
  let box1 : Box := ⟨mulBoundsE ⟨20921870250408, 20921870250409⟩ ⟨-188124172135761, -188122394985480⟩, negBoundsE (mulBoundsE ⟨20921870250408, 20921870250409⟩ ⟨209374164243089, 209375375268297⟩)⟩
  have h1 : Encloses box1 (value 181) := by
    exact endpoint_power_boxE (n := 181) (Nat.succ_pos 180)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig181.1 FixedTrigs.trig181.2
  let box2 : Box := ⟨mulBoundsE ⟨20864313414397, 20864313414398⟩ ⟨11688181302548, 11692066776426⟩, negBoundsE (mulBoundsE ⟨20864313414397, 20864313414398⟩ ⟨281232009119946, 281232224447119⟩)⟩
  have h2 : Encloses box2 (value 182) := by
    exact endpoint_power_boxE (n := 182) (Nat.succ_pos 181)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig182.1 FixedTrigs.trig182.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-14849833242450, -14849413137421⟩, ⟨5283554377814, 5283660353725⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_61 : Encloses ⟨⟨8950812257524, 8951066404744⟩, ⟨-14846733950497, -14846243051016⟩⟩ (paired 61) := by
  let box1 : Box := ⟨mulBoundsE ⟨20750610587436, 20750610587437⟩ ⟨279833276659558, 279833868218525⟩, negBoundsE (mulBoundsE ⟨20750610587436, 20750610587437⟩ ⟨-30355998128177, -30350978214919⟩)⟩
  have h1 : Encloses box1 (value 184) := by
    exact endpoint_power_boxE (n := 184) (Nat.succ_pos 183)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig184.1 FixedTrigs.trig184.2
  let box2 : Box := ⟨mulBoundsE ⟨20694451863118, 20694451863119⟩ ⟨158845590234098, 158848453845695⟩, negBoundsE (mulBoundsE ⟨20694451863118, 20694451863119⟩ ⟨-232370755922316, -232369112503369⟩)⟩
  have h2 : Encloses box2 (value 185) := by
    exact endpoint_power_boxE (n := 185) (Nat.succ_pos 184)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig185.1 FixedTrigs.trig185.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8950812257524, 8951066404744⟩, ⟨-14846733950497, -14846243051016⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_62 : Encloses ⟨⟨-2263023959569, -2262779605059⟩, ⟨18662354472163, 18662860361586⟩⟩ (paired 62) := by
  let box1 : Box := ⟨mulBoundsE ⟨20583488855032, 20583488855033⟩ ⟨-263743214076141, -263742193469236⟩, negBoundsE (mulBoundsE ⟨20583488855032, 20583488855033⟩ ⟨-98327135758257, -98324319569686⟩)⟩
  have h1 : Encloses box1 (value 187) := by
    exact endpoint_power_boxE (n := 187) (Nat.succ_pos 186)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig187.1 FixedTrigs.trig187.2
  let box2 : Box := ⟨mulBoundsE ⟨20528672542384, 20528672542385⟩ ⟨-233420775422597, -233418448334579⟩, negBoundsE (mulBoundsE ⟨20528672542384, 20528672542385⟩ ⟨157298444295906, 157302556993720⟩)⟩
  have h2 : Encloses box2 (value 188) := by
    exact endpoint_power_boxE (n := 188) (Nat.succ_pos 187)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig188.1 FixedTrigs.trig188.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2263023959569, -2262779605059⟩, ⟨18662354472163, 18662860361586⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_63 : Encloses ⟨⟨-909234708022, -909018529557⟩, ⟨-20136773614343, -20136358773975⟩⟩ (paired 63) := by
  let box1 : Box := ⟨mulBoundsE ⟨20420341060384, 20420341060385⟩ ⟨237828780570040, 237830966034480⟩, negBoundsE (mulBoundsE ⟨20420341060384, 20420341060385⟩ ⟨150547358216416, 150551389711860⟩)⟩
  have h1 : Encloses box1 (value 190) := by
    exact endpoint_power_boxE (n := 190) (Nat.succ_pos 189)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig190.1 FixedTrigs.trig190.2
  let box2 : Box := ⟨mulBoundsE ⟨20366814517310, 20366814517311⟩ ⟨251018901666565, 251019698104226⟩, negBoundsE (mulBoundsE ⟨20366814517310, 20366814517311⟩ ⟨-127348690532288, -127346999415103⟩)⟩
  have h2 : Encloses box2 (value 191) := by
    exact endpoint_power_boxE (n := 191) (Nat.succ_pos 190)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig191.1 FixedTrigs.trig191.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-909234708022, -909018529557⟩, ⟨-20136773614343, -20136358773975⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_64 : Encloses ⟨⟨-796225754989, -796043334989⟩, ⟨21399948610711, 21400280966505⟩⟩ (paired 64) := by
  let box1 : Box := ⟨mulBoundsE ⟨20261012167795, 20261012167796⟩ ⟨-243920237419678, -243919357359395⟩, negBoundsE (mulBoundsE ⟨20261012167795, 20261012167796⟩ ⟨-140468980745832, -140467275469212⟩)⟩
  have h1 : Encloses box1 (value 193) := by
    exact endpoint_power_boxE (n := 193) (Nat.succ_pos 192)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig193.1 FixedTrigs.trig193.2
  let box2 : Box := ⟨mulBoundsE ⟨20208725597615, 20208725597616⟩ ⟨-233462855708190, -233461197228930⟩, negBoundsE (mulBoundsE ⟨20208725597615, 20208725597616⟩ ⟨157236083195941, 157239002687734⟩)⟩
  have h2 : Encloses box2 (value 194) := by
    exact endpoint_power_boxE (n := 194) (Nat.succ_pos 193)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig194.1 FixedTrigs.trig194.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-796225754989, -796043334989⟩, ⟨21399948610711, 21400280966505⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_65 : Encloses ⟨⟨7952112121083, 7952324261336⟩, ⟨-21131701644359, -21131267206812⟩⟩ (paired 65) := by
  let box1 : Box := ⟨mulBoundsE ⟨20105355479332, 20105355479333⟩ ⟨273473405550028, 273474645862278⟩, negBoundsE (mulBoundsE ⟨20105355479332, 20105355479333⟩ ⟨66631694947328, 66636752518050⟩)⟩
  have h1 : Encloses box1 (value 196) := by
    exact endpoint_power_boxE (n := 196) (Nat.succ_pos 195)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig196.1 FixedTrigs.trig196.2
  let box2 : Box := ⟨mulBoundsE ⟨20054261736049, 20054261736050⟩ ⟨162555207780646, 162556941838659⟩, negBoundsE (mulBoundsE ⟨20054261736049, 20054261736050⟩ ⟨-229791038508020, -229790011342791⟩)⟩
  have h2 : Encloses box2 (value 197) := by
    exact endpoint_power_boxE (n := 197) (Nat.succ_pos 196)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig197.1 FixedTrigs.trig197.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7952112121083, 7952324261336⟩, ⟨-21131701644359, -21131267206812⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_66 : Encloses ⟨⟨-18757989350579, -18757524262312⟩, ⟨14407575028334, 14407705288335⟩⟩ (paired 66) := by
  let box1 : Box := ⟨mulBoundsE ⟨19953232067034, 19953232067035⟩ ⟨-270606718857311, -270606223094650⟩, negBoundsE (mulBoundsE ⟨19953232067034, 19953232067035⟩ ⟨77460779307544, 77462432377738⟩)⟩
  have h1 : Encloses box1 (value 199) := by
    exact endpoint_power_boxE (n := 199) (Nat.succ_pos 198)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig199.1 FixedTrigs.trig199.2
  let box2 : Box := ⟨mulBoundsE ⟨19903286476643, 19903286476644⟩ ⟨-6013834119684, -6007753785108⟩, negBoundsE (mulBoundsE ⟨19903286476643, 19903286476644⟩ ⟨281410697767947, 281410882704081⟩)⟩
  have h2 : Encloses box2 (value 200) := by
    exact endpoint_power_boxE (n := 200) (Nat.succ_pos 199)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig200.1 FixedTrigs.trig200.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-18757989350579, -18757524262312⟩, ⟨14407575028334, 14407705288335⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_67 : Encloses ⟨⟨24443371798414, 24443726166966⟩, ⟨3123282837249, 3123603861102⟩⟩ (paired 67) := by
  let box1 : Box := ⟨mulBoundsE ⟨19804510251663, 19804510251664⟩ ⟨146379531180786, 146382426386186⟩, negBoundsE (mulBoundsE ⟨19804510251663, 19804510251664⟩ ⟨-240418677681735, -240417143175967⟩)⟩
  have h1 : Encloses box1 (value 202) := by
    exact endpoint_power_boxE (n := 202) (Nat.succ_pos 201)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig202.1 FixedTrigs.trig202.2
  let box2 : Box := ⟨mulBoundsE ⟨19755670447964, 19755670447965⟩ ⟨-201525177291551, -201523030679799⟩, negBoundsE (mulBoundsE ⟨19755670447964, 19755670447965⟩ ⟨-196511569832755, -196508534246309⟩)⟩
  have h2 : Encloses box2 (value 203) := by
    exact endpoint_power_boxE (n := 203) (Nat.succ_pos 202)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig203.1 FixedTrigs.trig203.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨24443371798414, 24443726166966⟩, ⟨3123282837249, 3123603861102⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_68 : Encloses ⟨⟨-10932832038678, -10932584052573⟩, ⟨-23096283597730, -23096007869101⟩⟩ (paired 68) := by
  let box1 : Box := ⟨mulBoundsE ⟨19659065123575, 19659065123576⟩ ⟨114457376196119, 114460156388611⟩, negBoundsE (mulBoundsE ⟨19659065123575, 19659065123576⟩ ⟨257151811013092, 257152975424937⟩)⟩
  have h1 : Encloses box1 (value 205) := by
    exact endpoint_power_boxE (n := 205) (Nat.succ_pos 204)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig205.1 FixedTrigs.trig205.2
  let box2 : Box := ⟨mulBoundsE ⟨19611290897127, 19611290897128⟩ ⟨271651088040547, 271651860345481⟩, negBoundsE (mulBoundsE ⟨19611290897127, 19611290897128⟩ ⟨-73714616990610, -73711826788765⟩)⟩
  have h2 : Encloses box2 (value 206) := by
    exact endpoint_power_boxE (n := 206) (Nat.succ_pos 205)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig206.1 FixedTrigs.trig206.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10932832038678, -10932584052573⟩, ⟨-23096283597730, -23096007869101⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_69 : Encloses ⟨⟨-18420644797532, -18420438253307⟩, ⟨18896097841915, 18896537713922⟩⟩ (paired 69) := by
  let box1 : Box := ⟨mulBoundsE ⟨19516778101736, 19516778101737⟩ ⟨-281366025402256, -281365799851081⟩, negBoundsE (mulBoundsE ⟨19516778101736, 19516778101737⟩ ⟨7831835274117, 7837972228157⟩)⟩
  have h1 : Encloses box1 (value 208) := by
    exact endpoint_power_boxE (n := 208) (Nat.succ_pos 207)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig208.1 FixedTrigs.trig208.2
  let box2 : Box := ⟨mulBoundsE ⟨19470031260712, 19470031260713⟩ ⟨-15740162337565, -15737402455102⟩, negBoundsE (mulBoundsE ⟨19470031260712, 19470031260713⟩ ⟨281034508442792, 281034715909951⟩)⟩
  have h2 : Encloses box2 (value 209) := by
    exact endpoint_power_boxE (n := 209) (Nat.succ_pos 208)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig209.1 FixedTrigs.trig209.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-18420644797532, -18420438253307⟩, ⟨18896097841915, 18896537713922⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_70 : Encloses ⟨⟨22042830623826, 22042992221907⟩, ⟨15859098402420, 15859387162743⟩⟩ (paired 70) := by
  let box1 : Box := ⟨mulBoundsE ⟨19377536527344, 19377536527345⟩ ⟨43466683139697, 43468322031572⟩, negBoundsE (mulBoundsE ⟨19377536527344, 19377536527345⟩ ⟨-278098583878196, -278098283184614⟩)⟩
  have h1 : Encloses box1 (value 211) := by
    exact endpoint_power_boxE (n := 211) (Nat.succ_pos 210)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig211.1 FixedTrigs.trig211.2
  let box2 : Box := ⟨mulBoundsE ⟨19331780769209, 19331780769210⟩ ⟨-277379605550127, -277378895417509⟩, negBoundsE (mulBoundsE ⟨19331780769209, 19331780769210⟩ ⟨-47844546664891, -47840643656457⟩)⟩
  have h2 : Encloses box2 (value 212) := by
    exact endpoint_power_boxE (n := 212) (Nat.succ_pos 211)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig212.1 FixedTrigs.trig212.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨22042830623826, 22042992221907⟩, ⟨15859098402420, 15859387162743⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_71 : Encloses ⟨⟨17426941476371, 17427158752585⟩, ⟨-21730825147073, -21730616439090⟩⟩ (paired 71) := by
  let box1 : Box := ⟨mulBoundsE ⟨19241233288899, 19241233288900⟩ ⟨278884743482983, 278885166632651⟩, negBoundsE (mulBoundsE ⟨19241233288899, 19241233288900⟩ ⟨38095130295205, 38097897072417⟩)⟩
  have h1 : Encloses box1 (value 214) := by
    exact endpoint_power_boxE (n := 214) (Nat.succ_pos 213)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig214.1 FixedTrigs.trig214.2
  let box2 : Box := ⟨mulBoundsE ⟨19196434081925, 19196434081926⟩ ⟨24003700166886, 24006461924352⟩, negBoundsE (mulBoundsE ⟨19196434081925, 19196434081926⟩ ⟨-280449637355174, -280449350329564⟩)⟩
  have h2 : Encloses box2 (value 215) := by
    exact endpoint_power_boxE (n := 215) (Nat.succ_pos 214)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig215.1 FixedTrigs.trig215.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨17426941476371, 17427158752585⟩, ⟨-21730825147073, -21730616439090⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_72 : Encloses ⟨⟨-17175395193372, -17175168285862⟩, ⟨-22735840852083, -22735634357503⟩⟩ (paired 72) := by
  let box1 : Box := ⟨mulBoundsE ⟨19107766475888, 19107766475889⟩ ⟨22511053618310, 22513814979008⟩, negBoundsE (mulBoundsE ⟨19107766475888, 19107766475889⟩ ⟨280573121159143, 280573393806050⟩)⟩
  have h1 : Encloses box1 (value 217) := by
    exact endpoint_power_boxE (n := 217) (Nat.succ_pos 216)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig217.1 FixedTrigs.trig217.2
  let box2 : Box := ⟨mulBoundsE ⟨19063890949615, 19063890949616⟩ ⟨276153951272552, 276154533805773⟩, negBoundsE (mulBoundsE ⟨19063890949615, 19063890949616⟩ ⟨-54471534110623, -54468758529142⟩)⟩
  have h2 : Encloses box2 (value 218) := by
    exact endpoint_power_boxE (n := 218) (Nat.succ_pos 217)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig218.1 FixedTrigs.trig218.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-17175395193372, -17175168285862⟩, ⟨-22735840852083, -22735634357503⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_73 : Encloses ⟨⟨-28443219524041, -28442853812481⟩, ⟨6026288880828, 6026764631213⟩⟩ (paired 73) := by
  let box1 : Box := ⟨mulBoundsE ⟨18977039058516, 18977039058517⟩ ⟨-248746898719287, -248744429262702⟩, negBoundsE (mulBoundsE ⟨18977039058516, 18977039058517⟩ ⟨131731055796757, 131736264259226⟩)⟩
  have h1 : Encloses box1 (value 220) := by
    exact endpoint_power_boxE (n := 220) (Nat.succ_pos 219)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig220.1 FixedTrigs.trig220.2
  let box2 : Box := ⟨mulBoundsE ⟨18934055902400, 18934055902401⟩ ⟨173524303597824, 173527265228346⟩, negBoundsE (mulBoundsE ⟨18934055902400, 18934055902401⟩ ⟨221622550196525, 221624402447937⟩)⟩
  have h2 : Encloses box2 (value 221) := by
    exact endpoint_power_boxE (n := 221) (Nat.succ_pos 220)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig221.1 FixedTrigs.trig221.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-28443219524041, -28442853812481⟩, ⟨6026288880828, 6026764631213⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_74 : Encloses ⟨⟨-11921917866671, -11921371922454⟩, ⟨27093754674496, 27093993718328⟩⟩ (paired 74) := by
  let box1 : Box := ⟨mulBoundsE ⟨18848958591239, 18848958591240⟩ ⟨-248247042048731, -248246211970840⟩, negBoundsE (mulBoundsE ⟨18848958591239, 18848958591240⟩ ⟨-132672528499372, -132670831876852⟩)⟩
  have h1 : Encloses box1 (value 223) := by
    exact endpoint_power_boxE (n := 223) (Nat.succ_pos 222)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig223.1 FixedTrigs.trig223.2
  let box2 : Box := ⟨mulBoundsE ⟨18806837960740, 18806837960741⟩ ⟨-70379437968319, -70372098960485⟩, negBoundsE (mulBoundsE ⟨18806837960740, 18806837960741⟩ ⟨272534221882263, 272536099140351⟩)⟩
  have h2 : Encloses box2 (value 224) := by
    exact endpoint_power_boxE (n := 224) (Nat.succ_pos 223)
      (sqrt_from_checked_block FixedSqrtTable.block4_checked (by
        simp only [FixedSqrtTable.block4, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig224.1 FixedTrigs.trig224.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11921917866671, -11921371922454⟩, ⟨27093754674496, 27093993718328⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk2_list_sound : List.Forall₂ Encloses chunkBoxes2 ((List.range' 50 25).map paired) := by
  dsimp only [chunkBoxes2]
  refine List.Forall₂.cons pair_50 ?_
  refine List.Forall₂.cons pair_51 ?_
  refine List.Forall₂.cons pair_52 ?_
  refine List.Forall₂.cons pair_53 ?_
  refine List.Forall₂.cons pair_54 ?_
  refine List.Forall₂.cons pair_55 ?_
  refine List.Forall₂.cons pair_56 ?_
  refine List.Forall₂.cons pair_57 ?_
  refine List.Forall₂.cons pair_58 ?_
  refine List.Forall₂.cons pair_59 ?_
  refine List.Forall₂.cons pair_60 ?_
  refine List.Forall₂.cons pair_61 ?_
  refine List.Forall₂.cons pair_62 ?_
  refine List.Forall₂.cons pair_63 ?_
  refine List.Forall₂.cons pair_64 ?_
  refine List.Forall₂.cons pair_65 ?_
  refine List.Forall₂.cons pair_66 ?_
  refine List.Forall₂.cons pair_67 ?_
  refine List.Forall₂.cons pair_68 ?_
  refine List.Forall₂.cons pair_69 ?_
  refine List.Forall₂.cons pair_70 ?_
  refine List.Forall₂.cons pair_71 ?_
  refine List.Forall₂.cons pair_72 ?_
  refine List.Forall₂.cons pair_73 ?_
  refine List.Forall₂.cons pair_74 ?_
  exact List.Forall₂.nil

theorem chunk2_encloses : Encloses chunkBox2 (blockValue 50 25) := by
  rw [← chunk2_eq]
  exact sum_sound chunk2_list_sound

end F8Direct.FixedEndpoint