import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs07
import Conjectures.Goldbach.F8Direct.FixedTrigs08
import Conjectures.Goldbach.F8Direct.FixedTrigs09

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes5 : List Box := [
  ⟨⟨-11215460273601, -11215042515689⟩, ⟨25832244198698, 25832385901115⟩⟩,
  ⟨⟨26493228621202, 26493388158586⟩, ⟨8986084868206, 8986443230472⟩⟩,
  ⟨⟨8395827648151, 8396062608153⟩, ⟨-26491295830405, -26491236313709⟩⟩,
  ⟨⟨-25946294659882, -25946186719509⟩, ⟨-9422539463960, -9422185937296⟩⟩,
  ⟨⟨-11934384575670, -11934090333086⟩, ⟨24685072986334, 24685172406984⟩⟩,
  ⟨⟨22291289904777, 22291673301990⟩, ⟨15644390032234, 15644743806480⟩⟩,
  ⟨⟨20001685395166, 20001895750821⟩, ⟨-18209032564388, -18208813060068⟩⟩,
  ⟨⟨-11934821845861, -11934587083956⟩, ⟨-24068062341456, -24067972934892⟩⟩,
  ⟨⟨-26472232329527, -26472049418112⟩, ⟨3331749514003, 3332209624047⟩⟩,
  ⟨⟨-6966734264479, -6966386176207⟩, ⟨25565841012628, 25565971188244⟩⟩,
  ⟨⟨19912885272663, 19913105484545⟩, ⟨17204466108419, 17204739684935⟩⟩,
  ⟨⟨24484398543937, 24484462571902⟩, ⟨-9139225943148, -9138943705481⟩⟩,
  ⟨⟨5090390253441, 5090730840676⟩, ⟨-25449810907774, -25449699015632⟩⟩,
  ⟨⟨-17865018750195, -17864589616519⟩, ⟨-18578543826957, -18578259604740⟩⟩,
  ⟨⟨-25451456553894, -25451337924020⟩, ⟨2711156669391, 2711440334785⟩⟩,
  ⟨⟨-14455639265398, -14455475519610⟩, ⟨20906648530537, 20906813534604⟩⟩,
  ⟨⟨5115863774535, 5116314060391⟩, ⟨24716785082331, 24716970921743⟩⟩,
  ⟨⟨20579097621612, 20579328440157⟩, ⟨14309072799521, 14309318193511⟩⟩,
  ⟨⟨24760229109804, 24760354516072⟩, ⟨-2541581870268, -2541300968808⟩⟩,
  ⟨⟨17854417436157, 17854567809037⟩, ⟨-17092145347535, -17091919136984⟩⟩,
  ⟨⟨4726956293543, 4727289928909⟩, ⟨-24084913853896, -24084783679832⟩⟩,
  ⟨⟨-8867529023184, -8867171232489⟩, ⟨-22702842258916, -22702733276940⟩⟩,
  ⟨⟨-18836970172789, -18836840576550⟩, ⟨-15197277062244, -15197050223762⟩⟩,
  ⟨⟨-23529614059296, -23529491491944⟩, ⟨-4898555783496, -4898278265770⟩⟩,
  ⟨⟨-23275428281380, -23275135869311⟩, ⟨5278190520025, 5278701010405⟩⟩
]

def chunkBox5 : Box := ⟨⟨-27045314180168, -27039211005763⟩, ⟨-28704124732116, -28698266286589⟩⟩

private theorem chunk5_eq : sumBoxes chunkBoxes5 = chunkBox5 := by decide

private theorem pair_125 : Encloses ⟨⟨-11215460273601, -11215042515689⟩, ⟨25832244198698, 25832385901115⟩⟩ (paired 125) := by
  let box1 : Box := ⟨mulBoundsE ⟨14515963563478, 14515963563479⟩ ⟨-46787978534195, -46782888648954⟩, negBoundsE (mulBoundsE ⟨14515963563478, 14515963563479⟩ ⟨-277559963904144, -277559070940651⟩)⟩
  have h1 : Encloses box1 (value 376) := by
    exact endpoint_power_boxE (n := 376) (Nat.succ_pos 375)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig376.1 FixedTrigs.trig376.2
  let box2 : Box := ⟨mulBoundsE ⟨14496698838913, 14496698838914⟩ ⟨170911677991105, 170914692733267⟩, negBoundsE (mulBoundsE ⟨14496698838913, 14496698838914⟩ ⟨223643534969697, 223645392182711⟩)⟩
  have h2 : Encloses box2 (value 377) := by
    exact endpoint_power_boxE (n := 377) (Nat.succ_pos 376)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig377.1 FixedTrigs.trig377.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11215460273601, -11215042515689⟩, ⟨25832244198698, 25832385901115⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_126 : Encloses ⟨⟨26493228621202, 26493388158586⟩, ⟨8986084868206, 8986443230472⟩⟩ (paired 126) := by
  let box1 : Box := ⟨mulBoundsE ⟨14458398378755, 14458398378756⟩ ⟨280706428583450, 280706605542056⟩, negBoundsE (mulBoundsE ⟨14458398378755, 14458398378756⟩ ⟨-20785786650341, -20784096298669⟩)⟩
  have h1 : Encloses box1 (value 379) := by
    exact endpoint_power_boxE (n := 379) (Nat.succ_pos 378)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig379.1 FixedTrigs.trig379.2
  let box2 : Box := ⟨mulBoundsE ⟨14439361637940, 14439361637941⟩ ⟨-235374524834849, -235371592070681⟩, negBoundsE (mulBoundsE ⟨14439361637940, 14439361637941⟩ ⟨154359544463060, 154364837649420⟩)⟩
  have h2 : Encloses box2 (value 380) := by
    exact endpoint_power_boxE (n := 380) (Nat.succ_pos 379)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig380.1 FixedTrigs.trig380.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨26493228621202, 26493388158586⟩, ⟨8986084868206, 8986443230472⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_127 : Encloses ⟨⟨8395827648151, 8396062608153⟩, ⟨-26491295830405, -26491236313709⟩⟩ (paired 127) := by
  let box1 : Box := ⟨mulBoundsE ⟨14401512656358, 14401512656359⟩ ⟨12235610820031, 12238426454489⟩, negBoundsE (mulBoundsE ⟨14401512656358, 14401512656359⟩ ⟨281208762883426, 281208939139673⟩)⟩
  have h1 : Encloses box1 (value 382) := by
    exact endpoint_power_boxE (n := 382) (Nat.succ_pos 381)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig382.1 FixedTrigs.trig382.2
  let box2 : Box := ⟨mulBoundsE ⟨14382699437803, 14382699437804⟩ ⟨-152059749497645, -152057970557268⟩, negBoundsE (mulBoundsE ⟨14382699437803, 14382699437804⟩ ⟨-236868106403057, -236867118125209⟩)⟩
  have h2 : Encloses box2 (value 383) := by
    exact endpoint_power_boxE (n := 383) (Nat.succ_pos 382)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig383.1 FixedTrigs.trig383.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8395827648151, 8396062608153⟩, ⟨-26491295830405, -26491236313709⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_128 : Encloses ⟨⟨-25946294659882, -25946186719509⟩, ⟨-9422539463960, -9422185937296⟩⟩ (paired 128) := by
  let box1 : Box := ⟨mulBoundsE ⟨14345293134055, 14345293134056⟩ ⟨-280689257736284, -280688911106399⟩, negBoundsE (mulBoundsE ⟨14345293134055, 14345293134056⟩ ⟨21017076292082, 21021020582794⟩)⟩
  have h1 : Encloses box1 (value 385) := by
    exact endpoint_power_boxE (n := 385) (Nat.succ_pos 384)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig385.1 FixedTrigs.trig385.2
  let box2 : Box := ⟨mulBoundsE ⟨14326699097551, 14326699097552⟩ ⟨228708481346159, 228710254958180⟩, negBoundsE (mulBoundsE ⟨14326699097551, 14326699097552⟩ ⟨-164075224720638, -164072228433656⟩)⟩
  have h2 : Encloses box2 (value 386) := by
    exact endpoint_power_boxE (n := 386) (Nat.succ_pos 385)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig386.1 FixedTrigs.trig386.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-25946294659882, -25946186719509⟩, ⟨-9422539463960, -9422185937296⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_129 : Encloses ⟨⟨-11934384575670, -11934090333086⟩, ⟨24685072986334, 24685172406984⟩⟩ (paired 129) := by
  let box1 : Box := ⟨mulBoundsE ⟨14289726909211, 14289726909212⟩ ⟨-46712554961474, -46708596276723⟩, negBoundsE (mulBoundsE ⟨14289726909211, 14289726909212⟩ ⟨-277572477056461, -277571773155662⟩)⟩
  have h1 : Encloses box1 (value 388) := by
    exact endpoint_power_boxE (n := 388) (Nat.succ_pos 387)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig388.1 FixedTrigs.trig388.2
  let box2 : Box := ⟨mulBoundsE ⟨14271347831626, 14271347831627⟩ ⟨188608304220325, 188610143808286⟩, negBoundsE (mulBoundsE ⟨14271347831626, 14271347831627⟩ ⟨208936502915426, 208937758989786⟩)⟩
  have h2 : Encloses box2 (value 389) := by
    exact endpoint_power_boxE (n := 389) (Nat.succ_pos 388)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig389.1 FixedTrigs.trig389.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11934384575670, -11934090333086⟩, ⟨24685072986334, 24685172406984⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_130 : Encloses ⟨⟨22291289904777, 22291673301990⟩, ⟨15644390032234, 15644743806480⟩⟩ (paired 130) := by
  let box1 : Box := ⟨mulBoundsE ⟨14234801426354, 14234801426355⟩ ⟨267319663174159, 267320598018121⟩, negBoundsE (mulBoundsE ⟨14234801426354, 14234801426355⟩ ⟨-88138314647660, -88135453009376⟩)⟩
  have h1 : Encloses box1 (value 391) := by
    exact endpoint_power_boxE (n := 391) (Nat.succ_pos 390)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig391.1 FixedTrigs.trig391.2
  let box2 : Box := ⟨mulBoundsE ⟨14216633197602, 14216633197603⟩ ⟨-173690392038291, -173683737199492⟩, negBoundsE (mulBoundsE ⟨14216633197602, 14216633197603⟩ ⟨221495033598875, 221499172676187⟩)⟩
  have h2 : Encloses box2 (value 392) := by
    exact endpoint_power_boxE (n := 392) (Nat.succ_pos 391)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig392.1 FixedTrigs.trig392.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨22291289904777, 22291673301990⟩, ⟨15644390032234, 15644743806480⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_131 : Encloses ⟨⟨20001685395166, 20001895750821⟩, ⟨-18209032564388, -18208813060068⟩⟩ (paired 131) := by
  let box1 : Box := ⟨mulBoundsE ⟨14180504465250, 14180504465251⟩ ⟨142078327045161, 142081272334866⟩, negBoundsE (mulBoundsE ⟨14180504465250, 14180504465251⟩ ⟨242983795132099, 242985311290396⟩)⟩
  have h1 : Encloses box1 (value 394) := by
    exact endpoint_power_boxE (n := 394) (Nat.succ_pos 393)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig394.1 FixedTrigs.trig394.2
  let box2 : Box := ⟨mulBoundsE ⟨14162543084431, 14162543084432⟩ ⟨-255268351333888, -255267119623009⟩, negBoundsE (mulBoundsE ⟨14162543084431, 14162543084432⟩ ⟨-118603891633469, -118601047152622⟩)⟩
  have h2 : Encloses box2 (value 395) := by
    exact endpoint_power_boxE (n := 395) (Nat.succ_pos 394)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig395.1 FixedTrigs.trig395.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨20001685395166, 20001895750821⟩, ⟨-18209032564388, -18208813060068⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_132 : Encloses ⟨⟨-11934821845861, -11934587083956⟩, ⟨-24068062341456, -24067972934892⟩⟩ (paired 132) := by
  let box1 : Box := ⟨mulBoundsE ⟨14126824129490, 14126824129491⟩ ⟨-196565405160813, -196563548752036⟩, negBoundsE (mulBoundsE ⟨14126824129490, 14126824129491⟩ ⟨201470359057310, 201471678698422⟩)⟩
  have h1 : Encloses box1 (value 397) := by
    exact endpoint_power_boxE (n := 397) (Nat.succ_pos 396)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig397.1 FixedTrigs.trig397.2
  let box2 : Box := ⟨mulBoundsE ⟨14109065701188, 14109065701189⟩ ⟨41283310344952, 41286135084863⟩, negBoundsE (mulBoundsE ⟨14109065701188, 14109065701189⟩ ⟨-278431073905537, -278430611552326⟩)⟩
  have h2 : Encloses box2 (value 398) := by
    exact endpoint_power_boxE (n := 398) (Nat.succ_pos 397)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig398.1 FixedTrigs.trig398.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11934821845861, -11934587083956⟩, ⟨-24068062341456, -24067972934892⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_133 : Encloses ⟨⟨-26472232329527, -26472049418112⟩, ⟨3331749514003, 3332209624047⟩⟩ (paired 133) := by
  let box1 : Box := ⟨mulBoundsE ⟨14073748835532, 14073748835533⟩ ⟨-253777706402963, -253774426196349⟩, negBoundsE (mulBoundsE ⟨14073748835532, 14073748835533⟩ ⟨-121765284476768, -121757779641036⟩)⟩
  have h1 : Encloses box1 (value 400) := by
    exact endpoint_power_boxE (n := 400) (Nat.succ_pos 399)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig400.1 FixedTrigs.trig400.2
  let box2 : Box := ⟨mulBoundsE ⟨14056189566267, 14056189566268⟩ ⟨276010930272945, 276011308766774⟩, negBoundsE (mulBoundsE ⟨14056189566267, 14056189566268⟩ ⟨-55191649836716, -55189950351232⟩)⟩
  have h2 : Encloses box2 (value 401) := by
    exact endpoint_power_boxE (n := 401) (Nat.succ_pos 400)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig401.1 FixedTrigs.trig401.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-26472232329527, -26472049418112⟩, ⟨3331749514003, 3332209624047⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_134 : Encloses ⟨⟨-6966734264479, -6966386176207⟩, ⟨25565841012628, 25565971188244⟩⟩ (paired 134) := by
  let box1 : Box := ⟨mulBoundsE ⟨14021267302207, 14021267302208⟩ ⟨18391097617524, 18393914352649⟩, negBoundsE (mulBoundsE ⟨14021267302207, 14021267302208⟩ ⟨-280873538644452, -280873301973120⟩)⟩
  have h1 : Encloses box1 (value 403) := by
    exact endpoint_power_boxE (n := 403) (Nat.succ_pos 402)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig403.1 FixedTrigs.trig403.2
  let box2 : Box := ⟨mulBoundsE ⟨14003903497029, 14003903497030⟩ ⟨158439350645957, 158443526905925⟩, negBoundsE (mulBoundsE ⟨14003903497029, 14003903497030⟩ ⟨232645480546970, 232647860079590⟩)⟩
  have h2 : Encloses box2 (value 404) := by
    exact endpoint_power_boxE (n := 404) (Nat.succ_pos 403)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig404.1 FixedTrigs.trig404.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6966734264479, -6966386176207⟩, ⟨25565841012628, 25565971188244⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_135 : Encloses ⟨⟨19912885272663, 19913105484545⟩, ⟨17204466108419, 17204739684935⟩⟩ (paired 135) := by
  let box1 : Box := ⟨mulBoundsE ⟨13969368540642, 13969368540643⟩ ⟨262222576593897, 262224077929862⟩, negBoundsE (mulBoundsE ⟨13969368540642, 13969368540643⟩ ⟨-102310808573064, -102306777695913⟩)⟩
  have h1 : Encloses box1 (value 406) := by
    exact endpoint_power_boxE (n := 406) (Nat.succ_pos 405)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig406.1 FixedTrigs.trig406.2
  let box2 : Box := ⟨mulBoundsE ⟨13952196599866, 13952196599867⟩ ⟨-139184973761378, -139182034337650⟩, negBoundsE (mulBoundsE ⟨13952196599866, 13952196599867⟩ ⟨244654351801471, 244655835161748⟩)⟩
  have h2 : Encloses box2 (value 407) := by
    exact endpoint_power_boxE (n := 407) (Nat.succ_pos 406)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig407.1 FixedTrigs.trig407.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨19912885272663, 19913105484545⟩, ⟨17204466108419, 17204739684935⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_136 : Encloses ⟨⟨24484398543937, 24484462571902⟩, ⟨-9139225943148, -9138943705481⟩⟩ (paired 136) := by
  let box1 : Box := ⟨mulBoundsE ⟨13918041844596, 13918041844597⟩ ⟨214042197025545, 214043408048825⟩, negBoundsE (mulBoundsE ⟨13918041844596, 13918041844597⟩ ⟨182793621581689, 182795449818918⟩)⟩
  have h1 : Encloses box1 (value 409) := by
    exact endpoint_power_boxE (n := 409) (Nat.succ_pos 408)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig409.1 FixedTrigs.trig409.2
  let box2 : Box := ⟨mulBoundsE ⟨13901058260668, 13901058260669⟩ ⟨-281467665917613, -281467581953054⟩, negBoundsE (mulBoundsE ⟨13901058260668, 13901058260669⟩ ⟨-2036441354917, -2032556948672⟩)⟩
  have h2 : Encloses box2 (value 410) := by
    exact endpoint_power_boxE (n := 410) (Nat.succ_pos 409)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig410.1 FixedTrigs.trig410.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨24484398543937, 24484462571902⟩, ⟨-9139225943148, -9138943705481⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_137 : Encloses ⟨⟨5090390253441, 5090730840676⟩, ⟨-25449810907774, -25449699015632⟩⟩ (paired 137) := by
  let box1 : Box := ⟨mulBoundsE ⟨13867276781181, 13867276781182⟩ ⟨-45131905280064, -45127947804249⟩, negBoundsE (mulBoundsE ⟨13867276781181, 13867276781182⟩ ⟨277833156438217, 277833838229839⟩)⟩
  have h1 : Encloses box1 (value 412) := by
    exact endpoint_power_boxE (n := 412) (Nat.succ_pos 411)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig412.1 FixedTrigs.trig412.2
  let box2 : Box := ⟨mulBoundsE ⟨13850478135667, 13850478135668⟩ ⟨-148638557270151, -148635597995355⟩, negBoundsE (mulBoundsE ⟨13850478135667, 13850478135668⟩ ⟨-239030462790945, -239028871492551⟩)⟩
  have h2 : Encloses box2 (value 413) := by
    exact endpoint_power_boxE (n := 413) (Nat.succ_pos 412)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig413.1 FixedTrigs.trig413.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5090390253441, 5090730840676⟩, ⟨-25449810907774, -25449699015632⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_138 : Encloses ⟨⟨-17865018750195, -17864589616519⟩, ⟨-18578543826957, -18578259604740⟩⟩ (paired 138) := by
  let box1 : Box := ⟨mulBoundsE ⟨13817063181954, 13817063181955⟩ ⟨-254930862174377, -254929622793756⟩, negBoundsE (mulBoundsE ⟨13817063181954, 13817063181955⟩ ⟨119324743601272, 119327589218549⟩)⟩
  have h1 : Encloses box1 (value 415) := by
    exact endpoint_power_boxE (n := 415) (Nat.succ_pos 414)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig415.1 FixedTrigs.trig415.2
  let box2 : Box := ⟨mulBoundsE ⟨13800446142651, 13800446142652⟩ ⟨109130982114263, 109138493885174⟩, negBoundsE (mulBoundsE ⟨13800446142651, 13800446142652⟩ ⟨-259458159135954, -259455211161165⟩)⟩
  have h2 : Encloses box2 (value 416) := by
    exact endpoint_power_boxE (n := 416) (Nat.succ_pos 415)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig416.1 FixedTrigs.trig416.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-17865018750195, -17864589616519⟩, ⟨-18578543826957, -18578259604740⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_139 : Encloses ⟨⟨-25451456553894, -25451337924020⟩, ⟨2711156669391, 2711440334785⟩⟩ (paired 139) := by
  let box1 : Box := ⟨mulBoundsE ⟨13767391134364, 13767391134365⟩ ⟨-249414556934951, -249412628304791⟩, negBoundsE (mulBoundsE ⟨13767391134364, 13767391134365⟩ ⟨-130466686642973, -130462593846793⟩)⟩
  have h1 : Encloses box1 (value 418) := by
    exact endpoint_power_boxE (n := 418) (Nat.succ_pos 417)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig418.1 FixedTrigs.trig418.2
  let box2 : Box := ⟨mulBoundsE ⟨13750952452520, 13750952452521⟩ ⟨271265103604778, 271265600961878⟩, negBoundsE (mulBoundsE ⟨13750952452520, 13750952452521⟩ ⟨-75122563406650, -75120854609847⟩)⟩
  have h2 : Encloses box2 (value 419) := by
    exact endpoint_power_boxE (n := 419) (Nat.succ_pos 418)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig419.1 FixedTrigs.trig419.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-25451456553894, -25451337924020⟩, ⟨2711156669391, 2711440334785⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_140 : Encloses ⟨⟨-14455639265398, -14455475519610⟩, ⟨20906648530537, 20906813534604⟩⟩ (paired 140) := by
  let box1 : Box := ⟨mulBoundsE ⟨13718250973524, 13718250973525⟩ ⟨-61601587478256, -61599885335465⟩, negBoundsE (mulBoundsE ⟨13718250973524, 13718250973525⟩ ⟨-274651827192689, -274651410692411⟩)⟩
  have h1 : Encloses box1 (value 421) := by
    exact endpoint_power_boxE (n := 421) (Nat.succ_pos 420)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig421.1 FixedTrigs.trig421.2
  let box2 : Box := ⟨mulBoundsE ⟨13701987481174, 13701987481175⟩ ⟨235280608209664, 235282267816989⟩, negBoundsE (mulBoundsE ⟨13701987481174, 13701987481175⟩ ⟨154500318222366, 154503290846556⟩)⟩
  have h2 : Encloses box2 (value 422) := by
    exact endpoint_power_boxE (n := 422) (Nat.succ_pos 421)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig422.1 FixedTrigs.trig422.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-14455639265398, -14455475519610⟩, ⟨20906648530537, 20906813534604⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_141 : Encloses ⟨⟨5115863774535, 5116314060391⟩, ⟨24716785082331, 24716970921743⟩⟩ (paired 141) := by
  let box1 : Box := ⟨mulBoundsE ⟨13669633274320, 13669633274321⟩ ⟨158186002484974, 158191371810535⟩, negBoundsE (mulBoundsE ⟨13669633274320, 13669633274321⟩ ⟨-232820126910618, -232817079429224⟩)⟩
  have h1 : Encloses box1 (value 424) := by
    exact endpoint_power_boxE (n := 424) (Nat.succ_pos 423)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig424.1 FixedTrigs.trig424.2
  let box2 : Box := ⟨mulBoundsE ⟨13653541881721, 13653541881722⟩ ⟨52902291952985, 52906199180073⟩, negBoundsE (mulBoundsE ⟨13653541881721, 13653541881722⟩ ⟨276458111918148, 276458892022686⟩)⟩
  have h2 : Encloses box2 (value 425) := by
    exact endpoint_power_boxE (n := 425) (Nat.succ_pos 424)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig425.1 FixedTrigs.trig425.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5115863774535, 5116314060391⟩, ⟨24716785082331, 24716970921743⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_142 : Encloses ⟨⟨20579097621612, 20579328440157⟩, ⟨14309072799521, 14309318193511⟩⟩ (paired 142) := by
  let box1 : Box := ⟨mulBoundsE ⟨13621528843810, 13621528843811⟩ ⟨275487500445509, 275488126707309⟩, negBoundsE (mulBoundsE ⟨13621528843810, 13621528843811⟩ ⟨-57747647254890, -57744812816089⟩)⟩
  have h1 : Encloses box1 (value 427) := by
    exact endpoint_power_boxE (n := 427) (Nat.succ_pos 426)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig427.1 FixedTrigs.trig427.2
  let box2 : Box := ⟨mulBoundsE ⟨13605606536973, 13605606536974⟩ ⟨-149937933586349, -149933785369927⟩, negBoundsE (mulBoundsE ⟨13605606536973, 13605606536974⟩ ⟨238216009762904, 238218248757298⟩)⟩
  have h2 : Encloses box2 (value 428) := by
    exact endpoint_power_boxE (n := 428) (Nat.succ_pos 427)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig428.1 FixedTrigs.trig428.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨20579097621612, 20579328440157⟩, ⟨14309072799521, 14309318193511⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_143 : Encloses ⟨⟨24760229109804, 24760354516072⟩, ⟨-2541581870268, -2541300968808⟩⟩ (paired 143) := by
  let box1 : Box := ⟨mulBoundsE ⟨13573928713929, 13573928713930⟩ ⟨245463848025142, 245465891117168⟩, negBoundsE (mulBoundsE ⟨13573928713929, 13573928713930⟩ ⟨137748299126555, 137752411328102⟩)⟩
  have h1 : Encloses box1 (value 430) := by
    exact endpoint_power_boxE (n := 430) (Nat.succ_pos 429)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig430.1 FixedTrigs.trig430.2
  let box2 : Box := ⟨mulBoundsE ⟨13558172552247, 13558172552248⟩ ⟨-268287166947851, -268286608912504⟩, negBoundsE (mulBoundsE ⟨13558172552247, 13558172552248⟩ ⟨85147884742520, 85149599427921⟩)⟩
  have h2 : Encloses box2 (value 431) := by
    exact endpoint_power_boxE (n := 431) (Nat.succ_pos 430)
      (sqrt_from_checked_block FixedSqrtTable.block8_checked (by
        simp only [FixedSqrtTable.block8, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig431.1 FixedTrigs.trig431.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨24760229109804, 24760354516072⟩, ⟨-2541581870268, -2541300968808⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_144 : Encloses ⟨⟨17854417436157, 17854567809037⟩, ⟨-17092145347535, -17091919136984⟩⟩ (paired 144) := by
  let box1 : Box := ⟨mulBoundsE ⟨13526824134459, 13526824134460⟩ ⟨107032205853767, 107033936436405⟩, negBoundsE (mulBoundsE ⟨13526824134459, 13526824134460⟩ ⟨260330374231136, 260331067391936⟩)⟩
  have h1 : Encloses box1 (value 433) := by
    exact endpoint_power_boxE (n := 433) (Nat.succ_pos 432)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig433.1 FixedTrigs.trig433.2
  let box2 : Box := ⟨mulBoundsE ⟨13511231248429, 13511231248430⟩ ⟨-264800798524451, -264799398436300⟩, negBoundsE (mulBoundsE ⟨13511231248429, 13511231248430⟩ ⟨-95443459191409, -95439440583222⟩)⟩
  have h2 : Encloses box2 (value 434) := by
    exact endpoint_power_boxE (n := 434) (Nat.succ_pos 433)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig434.1 FixedTrigs.trig434.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨17854417436157, 17854567809037⟩, ⟨-17092145347535, -17091919136984⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_145 : Encloses ⟨⟨4726956293543, 4727289928909⟩, ⟨-24084913853896, -24084783679832⟩⟩ (paired 145) := by
  let box1 : Box := ⟨mulBoundsE ⟨13480206566273, 13480206566274⟩ ⟨-64515842865753, -64511867486182⟩, negBoundsE (mulBoundsE ⟨13480206566273, 13480206566274⟩ ⟨273981502045222, 273982456627168⟩)⟩
  have h1 : Encloses box1 (value 436) := by
    exact endpoint_power_boxE (n := 436) (Nat.succ_pos 435)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig436.1 FixedTrigs.trig436.2
  let box2 : Box := ⟨mulBoundsE ⟨13464774155300, 13464774155301⟩ ⟨-163407651473114, -163404656913534⟩, negBoundsE (mulBoundsE ⟨13464774155300, 13464774155301⟩ ⟨-229187687787470, -229185922233995⟩)⟩
  have h2 : Encloses box2 (value 437) := by
    exact endpoint_power_boxE (n := 437) (Nat.succ_pos 436)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig437.1 FixedTrigs.trig437.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4726956293543, 4727289928909⟩, ⟨-24084913853896, -24084783679832⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_146 : Encloses ⟨⟨-8867529023184, -8867171232489⟩, ⟨-22702842258916, -22702733276940⟩⟩ (paired 146) := by
  let box1 : Box := ⟨mulBoundsE ⟨13434067674839, 13434067674840⟩ ⟨-202943142839989, -202941835527235⟩, negBoundsE (mulBoundsE ⟨13434067674839, 13434067674840⟩ ⟨195043968065557, 195045821138021⟩)⟩
  have h1 : Encloses box1 (value 439) := by
    exact endpoint_power_boxE (n := 439) (Nat.succ_pos 438)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig439.1 FixedTrigs.trig439.2
  let box2 : Box := ⟨mulBoundsE ⟨13418793005119, 13418793005120⟩ ⟨-17173492152875, -17167295872863⟩, negBoundsE (mulBoundsE ⟨13418793005119, 13418793005120⟩ ⟨-280950994161138, -280950563317811⟩)⟩
  have h2 : Encloses box2 (value 440) := by
    exact endpoint_power_boxE (n := 440) (Nat.succ_pos 439)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig440.1 FixedTrigs.trig440.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8867529023184, -8867171232489⟩, ⟨-22702842258916, -22702733276940⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_147 : Encloses ⟨⟨-18836970172789, -18836840576550⟩, ⟨-15197277062244, -15197050223762⟩⟩ (paired 147) := by
  let box1 : Box := ⟨mulBoundsE ⟨13388399323952, 13388399323953⟩ ⟨-273522949169208, -273521967323510⟩, negBoundsE (mulBoundsE ⟨13388399323952, 13388399323953⟩ ⟨66433147613360, 66437125142109⟩)⟩
  have h1 : Encloses box1 (value 442) := by
    exact endpoint_power_boxE (n := 442) (Nat.succ_pos 441)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig442.1 FixedTrigs.trig442.2
  let box2 : Box := ⟨mulBoundsE ⟨13373279726442, 13373279726443⟩ ⟨122638423313937, 122640168043380⟩, negBoundsE (mulBoundsE ⟨13373279726442, 13373279726443⟩ ⟨-253353441723260, -253352649351268⟩)⟩
  have h2 : Encloses box2 (value 443) := by
    exact endpoint_power_boxE (n := 443) (Nat.succ_pos 442)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig443.1 FixedTrigs.trig443.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-18836970172789, -18836840576550⟩, ⟨-15197277062244, -15197050223762⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_148 : Encloses ⟨⟨-23529614059296, -23529491491944⟩, ⟨-4898555783496, -4898278265770⟩⟩ (paired 148) := by
  let box1 : Box := ⟨mulBoundsE ⟨13343193569711, 13343193569712⟩ ⟨-273209702477326, -273208976027879⟩, negBoundsE (mulBoundsE ⟨13343193569711, 13343193569712⟩ ⟨-67712715896143, -67709873912552⟩)⟩
  have h1 : Encloses box1 (value 445) := by
    exact endpoint_power_boxE (n := 445) (Nat.succ_pos 444)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig445.1 FixedTrigs.trig445.2
  let box2 : Box := ⟨mulBoundsE ⟨13328226438170, 13328226438171⟩ ⟨223396776112633, 223398637311938⟩, negBoundsE (mulBoundsE ⟨13328226438170, 13328226438171⟩ ⟨-171237098938749, -171234083296882⟩)⟩
  have h2 : Encloses box2 (value 446) := by
    exact endpoint_power_boxE (n := 446) (Nat.succ_pos 445)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig446.1 FixedTrigs.trig446.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-23529614059296, -23529491491944⟩, ⟨-4898555783496, -4898278265770⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_149 : Encloses ⟨⟨-23275428281380, -23275135869311⟩, ⟨5278190520025, 5278701010405⟩⟩ (paired 149) := by
  let box1 : Box := ⟨mulBoundsE ⟨13298442654715, 13298442654716⟩ ⟨-219098898821873, -219093146201848⟩, negBoundsE (mulBoundsE ⟨13298442654715, 13298442654716⟩ ⟨-176710794176070, -176701690939413⟩)⟩
  have h1 : Encloses box1 (value 448) := by
    exact endpoint_power_boxE (n := 448) (Nat.succ_pos 447)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig448.1 FixedTrigs.trig448.2
  let box2 : Box := ⟨mulBoundsE ⟨13283625443814, 13283625443815⟩ ⟨273853753354629, 273854190418442⟩, negBoundsE (mulBoundsE ⟨13283625443814, 13283625443815⟩ ⟨-65055940782543, -65054237076242⟩)⟩
  have h2 : Encloses box2 (value 449) := by
    exact endpoint_power_boxE (n := 449) (Nat.succ_pos 448)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig449.1 FixedTrigs.trig449.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-23275428281380, -23275135869311⟩, ⟨5278190520025, 5278701010405⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk5_list_sound : List.Forall₂ Encloses chunkBoxes5 ((List.range' 125 25).map paired) := by
  dsimp only [chunkBoxes5]
  refine List.Forall₂.cons pair_125 ?_
  refine List.Forall₂.cons pair_126 ?_
  refine List.Forall₂.cons pair_127 ?_
  refine List.Forall₂.cons pair_128 ?_
  refine List.Forall₂.cons pair_129 ?_
  refine List.Forall₂.cons pair_130 ?_
  refine List.Forall₂.cons pair_131 ?_
  refine List.Forall₂.cons pair_132 ?_
  refine List.Forall₂.cons pair_133 ?_
  refine List.Forall₂.cons pair_134 ?_
  refine List.Forall₂.cons pair_135 ?_
  refine List.Forall₂.cons pair_136 ?_
  refine List.Forall₂.cons pair_137 ?_
  refine List.Forall₂.cons pair_138 ?_
  refine List.Forall₂.cons pair_139 ?_
  refine List.Forall₂.cons pair_140 ?_
  refine List.Forall₂.cons pair_141 ?_
  refine List.Forall₂.cons pair_142 ?_
  refine List.Forall₂.cons pair_143 ?_
  refine List.Forall₂.cons pair_144 ?_
  refine List.Forall₂.cons pair_145 ?_
  refine List.Forall₂.cons pair_146 ?_
  refine List.Forall₂.cons pair_147 ?_
  refine List.Forall₂.cons pair_148 ?_
  refine List.Forall₂.cons pair_149 ?_
  exact List.Forall₂.nil

theorem chunk5_encloses : Encloses chunkBox5 (blockValue 125 25) := by
  rw [← chunk5_eq]
  exact sum_sound chunk5_list_sound

end F8Direct.FixedEndpoint