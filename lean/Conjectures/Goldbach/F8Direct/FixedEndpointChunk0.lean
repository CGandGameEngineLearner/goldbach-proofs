import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs00
import Conjectures.Goldbach.F8Direct.FixedTrigs01

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes0 : List Box := [
  ⟨⟨363721249875051, 363722207429867⟩, ⟨181244230499119, 181244682743638⟩⟩,
  ⟨⟨-166664074286771, -166662143261988⟩, ⟨207756638991094, 207757890863079⟩⟩,
  ⟨⟨-127381172431952, -127380267021524⟩, ⟨72705301833316, 72706764915843⟩⟩,
  ⟨⟨-31828972476317, -31828340284117⟩, ⟨-82207500820832, -82206405592334⟩⟩,
  ⟨⟨-62173113514900, -62172627399715⟩, ⟨-68088999116379, -68088244530292⟩⟩,
  ⟨⟨-69151033254046, -69149654900106⟩, ⟨-102668222552916, -102667695656565⟩⟩,
  ⟨⟨-60470380775856, -60469305044134⟩, ⟨-16574221122095, -16573674185436⟩⟩,
  ⟨⟨-98234024157, -98002289135⟩, ⟨27637312553165, 27638178850821⟩⟩,
  ⟨⟨35879450752179, 35880108275862⟩, ⟨-67995729329886, -67995048744792⟩⟩,
  ⟨⟨-73681314577617, -73680438683694⟩, ⟨-70141814030811, -70141143625423⟩⟩,
  ⟨⟨-7085355411283, -7084693625522⟩, ⟨-15048409591344, -15047034347917⟩⟩,
  ⟨⟨-24535581817921, -24534670102142⟩, ⟨-86404997783204, -86404672610214⟩⟩,
  ⟨⟨-57991555001043, -57991145277750⟩, ⟨26723407673755, 26723926205147⟩⟩,
  ⟨⟨-7559222446655, -7558666912482⟩, ⟨-17778677088834, -17777627040459⟩⟩,
  ⟨⟨-26473427232799, -26472688744535⟩, ⟨70111193338817, 70111532194852⟩⟩,
  ⟨⟨-28952052030787, -28951415458852⟩, ⟨-74731606622959, -74731329970257⟩⟩,
  ⟨⟨-3497864189797, -3497237985264⟩, ⟨-49980207851307, -49979232251750⟩⟩,
  ⟨⟨-5159777088674, -5159067278009⟩, ⟨5732942113722, 5733530856254⟩⟩,
  ⟨⟨29933397690006, 29934451501770⟩, ⟨5880245986547, 5880729881881⟩⟩,
  ⟨⟨-33088644985825, -33088242388043⟩, ⟨-45940073372229, -45939843838061⟩⟩,
  ⟨⟨-25296811440942, -25296256655668⟩, ⟨-64264838202154, -64264590448565⟩⟩,
  ⟨⟨53910546218916, 53911434519884⟩, ⟨44230257330583, 44231460801340⟩⟩,
  ⟨⟨43193927403495, 43194280323043⟩, ⟨-44206939812078, -44206407490005⟩⟩,
  ⟨⟨46301187367975, 46301744425298⟩, ⟨-14510444962608, -14510025615476⟩⟩,
  ⟨⟨-13609239715135, -13609019244809⟩, ⟨29631775003995, 29632194858921⟩⟩
]

def chunkBox0 : Box := ⟨⟨-251758067394855, -251739656081765⟩, ⟨-148889376935523, -148872083775770⟩⟩

private theorem chunk0_eq : sumBoxes chunkBoxes0 = chunkBox0 := by decide

private theorem pair_0 : Encloses ⟨⟨363721249875051, 363722207429867⟩, ⟨181244230499119, 181244682743638⟩⟩ (paired 0) := by
  let box1 : Box := ⟨mulBoundsE ⟨281474976710656, 281474976710657⟩ ⟨281474948563158, 281475004858154⟩, negBoundsE (mulBoundsE ⟨281474976710656, 281474976710657⟩ ⟨-28147498, 28147498⟩)⟩
  have h1 : Encloses box1 (value 1) := by
    exact endpoint_power_boxE (n := 1) (Nat.succ_pos 0)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1.1 FixedTrigs.trig1.2
  let box2 : Box := ⟨mulBoundsE ⟨199032864766430, 199032864766431⟩ ⟨-116315109344160, -116313834770304⟩, negBoundsE (mulBoundsE ⟨199032864766430, 199032864766431⟩ ⟨256318088680305, 256318648637486⟩)⟩
  have h2 : Encloses box2 (value 2) := by
    exact endpoint_power_boxE (n := 2) (Nat.succ_pos 1)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig2.1 FixedTrigs.trig2.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨363721249875051, 363722207429867⟩, ⟨181244230499119, 181244682743638⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_1 : Encloses ⟨⟨-166664074286771, -166662143261988⟩, ⟨207756638991094, 207757890863079⟩⟩ (paired 1) := by
  let box1 : Box := ⟨mulBoundsE ⟨140737488355328, 140737488355329⟩ ⟨-185346564166952, -185343934554113⟩, negBoundsE (mulBoundsE ⟨140737488355328, 140737488355329⟩ ⟨-211838793760109, -211837036690381⟩)⟩
  have h1 : Encloses box1 (value 4) := by
    exact endpoint_power_boxE (n := 4) (Nat.succ_pos 3)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig4.1 FixedTrigs.trig4.2
  let box2 : Box := ⟨mulBoundsE ⟨125879436378039, 125879436378040⟩ ⟨165447063169482, 165448441075625⟩, negBoundsE (mulBoundsE ⟨125879436378039, 125879436378040⟩ ⟨227716960465069, 227717795272240⟩)⟩
  have h2 : Encloses box2 (value 5) := by
    exact endpoint_power_boxE (n := 5) (Nat.succ_pos 4)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig5.1 FixedTrigs.trig5.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-166664074286771, -166662143261988⟩, ⟨207756638991094, 207757890863079⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_2 : Encloses ⟨⟨-127381172431952, -127380267021524⟩, ⟨72705301833316, 72706764915843⟩⟩ (paired 2) := by
  let box1 : Box := ⟨mulBoundsE ⟨106387541237727, 106387541237728⟩ ⟨-84928290858666, -84926919403011⟩, negBoundsE (mulBoundsE ⟨106387541237727, 106387541237728⟩ ⟨-268357198541803, -268356745383333⟩)⟩
  have h1 : Encloses box1 (value 7) := by
    exact endpoint_power_boxE (n := 7) (Nat.succ_pos 6)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig7.1 FixedTrigs.trig7.2
  let box2 : Box := ⟨mulBoundsE ⟨99516432383215, 99516432383216⟩ ⟨269495106595317, 269496201334953⟩, negBoundsE (mulBoundsE ⟨99516432383215, 99516432383216⟩ ⟨-81243780368688, -81240126593173⟩)⟩
  have h2 : Encloses box2 (value 8) := by
    exact endpoint_power_boxE (n := 8) (Nat.succ_pos 7)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig8.1 FixedTrigs.trig8.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-127381172431952, -127380267021524⟩, ⟨72705301833316, 72706764915843⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_3 : Encloses ⟨⟨-31828972476317, -31828340284117⟩, ⟨-82207500820832, -82206405592334⟩⟩ (paired 3) := by
  let box1 : Box := ⟨mulBoundsE ⟨89010203074852, 89010203074853⟩ ⟨-275733894040570, -275733347983669⟩, negBoundsE (mulBoundsE ⟨89010203074852, 89010203074853⟩ ⟨56559629784302, 56562123320731⟩)⟩
  have h1 : Encloses box1 (value 10) := by
    exact endpoint_power_boxE (n := 10) (Nat.succ_pos 9)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig10.1 FixedTrigs.trig10.2
  let box2 : Box := ⟨mulBoundsE ⟨84867898693024, 84867898693025⟩ ⟨-183628912678676, -183627388643674⟩, negBoundsE (mulBoundsE ⟨84867898693024, 84867898693025⟩ ⟨-213328579765454, -213327562546546⟩)⟩
  have h2 : Encloses box2 (value 11) := by
    exact endpoint_power_boxE (n := 11) (Nat.succ_pos 10)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig11.1 FixedTrigs.trig11.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-31828972476317, -31828340284117⟩, ⟨-82207500820832, -82206405592334⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_4 : Encloses ⟨⟨-62173113514900, -62172627399715⟩, ⟨-68088999116379, -68088244530292⟩⟩ (paired 4) := by
  let box1 : Box := ⟨mulBoundsE ⟨78067112406946, 78067112406947⟩ ⟨45133520375101, 45134933606627⟩, negBoundsE (mulBoundsE ⟨78067112406946, 78067112406947⟩ ⟨277832661821477, 277832935701903⟩)⟩
  have h1 : Encloses box1 (value 13) := by
    exact endpoint_power_boxE (n := 13) (Nat.succ_pos 12)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig13.1 FixedTrigs.trig13.2
  let box2 : Box := ⟨mulBoundsE ⟨75227351842960, 75227351842961⟩ ⟨279467404736133, 279467757032929⟩, negBoundsE (mulBoundsE ⟨75227351842960, 75227351842961⟩ ⟨33555156727141, 33557695910584⟩)⟩
  have h2 : Encloses box2 (value 14) := by
    exact endpoint_power_boxE (n := 14) (Nat.succ_pos 13)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig14.1 FixedTrigs.trig14.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-62173113514900, -62172627399715⟩, ⟨-68088999116379, -68088244530292⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_5 : Encloses ⟨⟨-69151033254046, -69149654900106⟩, ⟨-102668222552916, -102667695656565⟩⟩ (paired 5) := by
  let box1 : Box := ⟨mulBoundsE ⟨70368744177664, 70368744177665⟩ ⟨-37385615107362, -37380816030722⟩, negBoundsE (mulBoundsE ⟨70368744177664, 70368744177665⟩ ⟨278981121703200, 278981807898610⟩)⟩
  have h1 : Encloses box1 (value 16) := by
    exact endpoint_power_boxE (n := 16) (Nat.succ_pos 15)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig16.1 FixedTrigs.trig16.2
  let box2 : Box := ⟨mulBoundsE ⟨68267709408606, 68267709408607⟩ ⟨246580067911541, 246580804235438⟩, negBoundsE (mulBoundsE ⟨68267709408606, 68267709408607⟩ ⟨-135744060582148, -135742595446889⟩)⟩
  have h2 : Encloses box2 (value 17) := by
    exact endpoint_power_boxE (n := 17) (Nat.succ_pos 16)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig17.1 FixedTrigs.trig17.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-69151033254046, -69149654900106⟩, ⟨-102668222552916, -102667695656565⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_6 : Encloses ⟨⟨-60470380775856, -60469305044134⟩, ⟨-16574221122095, -16573674185436⟩⟩ (paired 6) := by
  let box1 : Box := ⟨mulBoundsE ⟨64574788348274, 64574788348275⟩ ⟨-202727231962937, -202726138844348⟩, negBoundsE (mulBoundsE ⟨64574788348274, 64574788348275⟩ ⟨-195269960100814, -195268416416940⟩)⟩
  have h1 : Encloses box1 (value 19) := by
    exact endpoint_power_boxE (n := 19) (Nat.succ_pos 18)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig19.1 FixedTrigs.trig19.2
  let box2 : Box := ⟨mulBoundsE ⟨62939718189019, 62939718189020⟩ ⟨62434323405604, 62438012708093⟩, negBoundsE (mulBoundsE ⟨62939718189019, 62939718189020⟩ ⟨-274463338295957, -274462476107109⟩)⟩
  have h2 : Encloses box2 (value 20) := by
    exact endpoint_power_boxE (n := 20) (Nat.succ_pos 19)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig20.1 FixedTrigs.trig20.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-60470380775856, -60469305044134⟩, ⟨-16574221122095, -16573674185436⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_7 : Encloses ⟨⟨-98234024157, -98002289135⟩, ⟨27637312553165, 27638178850821⟩⟩ (paired 7) := by
  let box1 : Box := ⟨mulBoundsE ⟨60010666670890, 60010666670891⟩ ⟨270142679703615, 270143457282947⟩, negBoundsE (mulBoundsE ⟨60010666670890, 60010666670891⟩ ⟨-79063850876596, -79061226931171⟩)⟩
  have h1 : Encloses box1 (value 22) := by
    exact endpoint_power_boxE (n := 22) (Nat.succ_pos 21)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig22.1 FixedTrigs.trig22.2
  let box2 : Box := ⟨mulBoundsE ⟨58691589840551, 58691589840552⟩ ⟨276684857310871, 276685173617774⟩, negBoundsE (mulBoundsE ⟨58691589840551, 58691589840552⟩ ⟨51705789186047, 51707260885789⟩)⟩
  have h2 : Encloses box2 (value 23) := by
    exact endpoint_power_boxE (n := 23) (Nat.succ_pos 22)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig23.1 FixedTrigs.trig23.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-98234024157, -98002289135⟩, ⟨27637312553165, 27638178850821⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_8 : Encloses ⟨⟨35879450752179, 35880108275862⟩, ⟨-67995729329886, -67995048744792⟩⟩ (paired 8) := by
  let box1 : Box := ⟨mulBoundsE ⟨56294995342131, 56294995342132⟩ ⟨-86979694446667, -86977120214299⟩, negBoundsE (mulBoundsE ⟨56294995342131, 56294995342132⟩ ⟨267698890146261, 267699724612782⟩)⟩
  have h1 : Encloses box1 (value 25) := by
    exact endpoint_power_boxE (n := 25) (Nat.succ_pos 24)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig25.1 FixedTrigs.trig25.2
  let box2 : Box := ⟨mulBoundsE ⟨55201784570604, 55201784570605⟩ ⟨-271652978890197, -271652251376338⟩, negBoundsE (mulBoundsE ⟨55201784570604, 55201784570605⟩ ⟨-73710326777254, -73707707452808⟩)⟩
  have h2 : Encloses box2 (value 26) := by
    exact endpoint_power_boxE (n := 26) (Nat.succ_pos 25)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig26.1 FixedTrigs.trig26.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨35879450752179, 35880108275862⟩, ⟨-67995729329886, -67995048744792⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_9 : Encloses ⟨⟨-73681314577617, -73680438683694⟩, ⟨-70141814030811, -70141143625423⟩⟩ (paired 9) := by
  let box1 : Box := ⟨mulBoundsE ⟨53193770618863, 53193770618864⟩ ⟨-146044248385440, -146040348707914⟩, negBoundsE (mulBoundsE ⟨53193770618863, 53193770618864⟩ ⟨240622766310099, 240624819185301⟩)⟩
  have h1 : Encloses box1 (value 28) := by
    exact endpoint_power_boxE (n := 28) (Nat.succ_pos 27)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig28.1 FixedTrigs.trig28.2
  let box2 : Box := ⟨mulBoundsE ⟨52268590988663, 52268590988664⟩ ⟨248155971050947, 248156719180335⟩, negBoundsE (mulBoundsE ⟨52268590988663, 52268590988664⟩ ⟨-132841232229175, -132839711197792⟩)⟩
  have h2 : Encloses box2 (value 29) := by
    exact endpoint_power_boxE (n := 29) (Nat.succ_pos 28)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig29.1 FixedTrigs.trig29.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-73681314577617, -73680438683694⟩, ⟨-70141814030811, -70141143625423⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_10 : Encloses ⟨⟨-7085355411283, -7084693625522⟩, ⟨-15048409591344, -15047034347917⟩⟩ (paired 10) := by
  let box1 : Box := ⟨mulBoundsE ⟨50554398205096, 50554398205097⟩ ⟨-274289994082688, -274289619105386⟩, negBoundsE (mulBoundsE ⟨50554398205096, 50554398205097⟩ ⟨-63193019932427, -63191544194798⟩)⟩
  have h1 : Encloses box1 (value 31) := by
    exact endpoint_power_boxE (n := 31) (Nat.succ_pos 30)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig31.1 FixedTrigs.trig31.2
  let box2 : Box := ⟨mulBoundsE ⟨49758216191607, 49758216191608⟩ ⟨-238601452447846, -238598089799589⟩, negBoundsE (mulBoundsE ⟨49758216191607, 49758216191608⟩ ⟨-149329332849506, -149323052648831⟩)⟩
  have h2 : Encloses box2 (value 32) := by
    exact endpoint_power_boxE (n := 32) (Nat.succ_pos 31)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig32.1 FixedTrigs.trig32.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7085355411283, -7084693625522⟩, ⟨-15048409591344, -15047034347917⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_11 : Encloses ⟨⟨-24535581817921, -24534670102142⟩, ⟨-86404997783204, -86404672610214⟩⟩ (paired 11) := by
  let box1 : Box := ⟨mulBoundsE ⟨48272560258898, 48272560258899⟩ ⟨21715146489747, 21717738588841⟩, negBoundsE (mulBoundsE ⟨48272560258898, 48272560258899⟩ ⟨280635863590505, 280636115528723⟩)⟩
  have h1 : Encloses box1 (value 34) := by
    exact endpoint_power_boxE (n := 34) (Nat.succ_pos 33)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig34.1 FixedTrigs.trig34.2
  let box2 : Box := ⟨mulBoundsE ⟨47577954833324, 47577954833325⟩ ⟨167183868415251, 167186632256563⟩, negBoundsE (mulBoundsE ⟨47577954833324, 47577954833325⟩ ⟨-226445650696223, -226443982563236⟩)⟩
  have h2 : Encloses box2 (value 35) := by
    exact endpoint_power_boxE (n := 35) (Nat.succ_pos 34)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig35.1 FixedTrigs.trig35.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-24535581817921, -24534670102142⟩, ⟨-86404997783204, -86404672610214⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_12 : Encloses ⟨⟨-57991555001043, -57991145277750⟩, ⟨26723407673755, 26723926205147⟩⟩ (paired 12) := by
  let box1 : Box := ⟨mulBoundsE ⟨46274201123030, 46274201123031⟩ ⟨-94622972634165, -94621481218556⟩, negBoundsE (mulBoundsE ⟨46274201123030, 46274201123031⟩ ⟨-265094208774511, -265093669948630⟩)⟩
  have h1 : Encloses box1 (value 37) := by
    exact endpoint_power_boxE (n := 37) (Nat.succ_pos 36)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig37.1 FixedTrigs.trig37.2
  let box2 : Box := ⟨mulBoundsE ⟨45661270734750, 45661270734751⟩ ⟨261589802951378, 261590817219852⟩, negBoundsE (mulBoundsE ⟨45661270734750, 45661270734751⟩ ⟨-103917984994532, -103915334611146⟩)⟩
  have h2 : Encloses box2 (value 38) := by
    exact endpoint_power_boxE (n := 38) (Nat.succ_pos 37)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig38.1 FixedTrigs.trig38.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-57991555001043, -57991145277750⟩, ⟨26723407673755, 26723926205147⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_13 : Encloses ⟨⟨-7559222446655, -7558666912482⟩, ⟨-17778677088834, -17777627040459⟩⟩ (paired 13) := by
  let box1 : Box := ⟨mulBoundsE ⟨44505101537426, 44505101537427⟩ ⟨224130791554492, 224133958156268⟩, negBoundsE (mulBoundsE ⟨44505101537426, 44505101537427⟩ ⟨170270251804451, 170275436977245⟩)⟩
  have h1 : Encloses box1 (value 40) := by
    exact endpoint_power_boxE (n := 40) (Nat.succ_pos 39)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig40.1 FixedTrigs.trig40.2
  let box2 : Box := ⟨mulBoundsE ⟨43959005990410, 43959005990411⟩ ⟨275317420997308, 275317772211661⟩, negBoundsE (mulBoundsE ⟨43959005990410, 43959005990411⟩ ⟨58551662724995, 58553136727823⟩)⟩
  have h2 : Encloses box2 (value 41) := by
    exact endpoint_power_boxE (n := 41) (Nat.succ_pos 40)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig41.1 FixedTrigs.trig41.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7559222446655, -7558666912482⟩, ⟨-17778677088834, -17777627040459⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_14 : Encloses ⟨⟨-26473427232799, -26472688744535⟩, ⟨70111193338817, 70111532194852⟩⟩ (paired 14) := by
  let box1 : Box := ⟨mulBoundsE ⟨42924531532778, 42924531532779⟩ ⟨-212778389583803, -212777287892799⟩, negBoundsE (mulBoundsE ⟨42924531532778, 42924531532779⟩ ⟨-184266270961489, -184264623519866⟩)⟩
  have h1 : Encloses box1 (value 43) := by
    exact endpoint_power_boxE (n := 43) (Nat.succ_pos 42)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig43.1 FixedTrigs.trig43.2
  let box2 : Box := ⟨mulBoundsE ⟨42433949346512, 42433949346513⟩ ⟨-39637271139718, -39633486990509⟩, negBoundsE (mulBoundsE ⟨42433949346512, 42433949346513⟩ ⟨278670122664838, 278670703893647⟩)⟩
  have h2 : Encloses box2 (value 44) := by
    exact endpoint_power_boxE (n := 44) (Nat.succ_pos 43)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig44.1 FixedTrigs.trig44.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-26473427232799, -26472688744535⟩, ⟨70111193338817, 70111532194852⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_15 : Encloses ⟨⟨-28952052030787, -28951415458852⟩, ⟨-74731606622959, -74731329970257⟩⟩ (paired 15) := by
  let box1 : Box := ⟨mulBoundsE ⟨41501221174873, 41501221174874⟩ ⟨-161421806097872, -161418996200914⟩, negBoundsE (mulBoundsE ⟨41501221174873, 41501221174874⟩ ⟨230588896210455, 230590534698503⟩)⟩
  have h1 : Encloses box1 (value 46) := by
    exact endpoint_power_boxE (n := 46) (Nat.succ_pos 45)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig46.1 FixedTrigs.trig46.2
  let box2 : Box := ⟨mulBoundsE ⟨41057345084769, 41057345084770⟩ ⟨35316787431514, 35318311273704⟩, negBoundsE (mulBoundsE ⟨41057345084769, 41057345084770⟩ ⟨-279250604945838, -279250364512444⟩)⟩
  have h2 : Encloses box2 (value 47) := by
    exact endpoint_power_boxE (n := 47) (Nat.succ_pos 46)
      (sqrt_from_checked_block FixedSqrtTable.block0_checked (by
        simp only [FixedSqrtTable.block0, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig47.1 FixedTrigs.trig47.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-28952052030787, -28951415458852⟩, ⟨-74731606622959, -74731329970257⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_16 : Encloses ⟨⟨-3497864189797, -3497237985264⟩, ⟨-49980207851307, -49979232251750⟩⟩ (paired 16) := by
  let box1 : Box := ⟨mulBoundsE ⟨40210710958665, 40210710958666⟩ ⟨-230226496957319, -230224852624716⟩, negBoundsE (mulBoundsE ⟨40210710958665, 40210710958666⟩ ⟨161937785048031, 161940596183614⟩)⟩
  have h1 : Encloses box1 (value 49) := by
    exact endpoint_power_boxE (n := 49) (Nat.succ_pos 48)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig49.1 FixedTrigs.trig49.2
  let box2 : Box := ⟨mulBoundsE ⟨39806572953286, 39806572953287⟩ ⟨-207833013749968, -207830246842034⟩, negBoundsE (mulBoundsE ⟨39806572953286, 39806572953287⟩ ⟨-189828733666532, -189824674811693⟩)⟩
  have h2 : Encloses box2 (value 50) := by
    exact endpoint_power_boxE (n := 50) (Nat.succ_pos 49)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig50.1 FixedTrigs.trig50.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3497864189797, -3497237985264⟩, ⟨-49980207851307, -49979232251750⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_17 : Encloses ⟨⟨-5159777088674, -5159067278009⟩, ⟨5732942113722, 5733530856254⟩⟩ (paired 17) := by
  let box1 : Box := ⟨mulBoundsE ⟨39033556203473, 39033556203474⟩ ⟨179374851417077, 179378925972909⟩, negBoundsE (mulBoundsE ⟨39033556203473, 39033556203474⟩ ⟨-216916261784050, -216913636627036⟩)⟩
  have h1 : Encloses box1 (value 52) := by
    exact endpoint_power_boxE (n := 52) (Nat.succ_pos 51)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig52.1 FixedTrigs.trig52.2
  let box2 : Box := ⟨mulBoundsE ⟨38663561538419, 38663561538420⟩ ⟨218654086541110, 218655140493036⟩, negBoundsE (mulBoundsE ⟨38663561538419, 38663561538420⟩ ⟨-177252963926445, -177251328094842⟩)⟩
  have h2 : Encloses box2 (value 53) := by
    exact endpoint_power_boxE (n := 53) (Nat.succ_pos 52)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig53.1 FixedTrigs.trig53.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5159777088674, -5159067278009⟩, ⟨5732942113722, 5733530856254⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_18 : Encloses ⟨⟨29933397690006, 29934451501770⟩, ⟨5880245986547, 5880729881881⟩⟩ (paired 18) := by
  let box1 : Box := ⟨mulBoundsE ⟨37954078117033, 37954078117034⟩ ⟨64649682545724, 64652351669722⟩, negBoundsE (mulBoundsE ⟨37954078117033, 37954078117034⟩ ⟨-273949974145201, -273949317694471⟩)⟩
  have h1 : Encloses box1 (value 55) := by
    exact endpoint_power_boxE (n := 55) (Nat.succ_pos 54)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig55.1 FixedTrigs.trig55.2
  let box2 : Box := ⟨mulBoundsE ⟨37613675921480, 37613675921481⟩ ⟨-158771470410145, -158766277684484⟩, negBoundsE (mulBoundsE ⟨37613675921480, 37613675921481⟩ ⟨-232424815910496, -232421857161004⟩)⟩
  have h2 : Encloses box2 (value 56) := by
    exact endpoint_power_boxE (n := 56) (Nat.succ_pos 55)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig56.1 FixedTrigs.trig56.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨29933397690006, 29934451501770⟩, ⟨5880245986547, 5880729881881⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_19 : Encloses ⟨⟨-33088644985825, -33088242388043⟩, ⟨-45940073372229, -45939843838061⟩⟩ (paired 19) := by
  let box1 : Box := ⟨mulBoundsE ⟨36959475131149, 36959475131150⟩ ⟨18420486831483, 18423134559503⟩, negBoundsE (mulBoundsE ⟨36959475131149, 36959475131150⟩ ⟨280871386857214, 280871612754857⟩)⟩
  have h1 : Encloses box1 (value 58) := by
    exact endpoint_power_boxE (n := 58) (Nat.succ_pos 57)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig58.1 FixedTrigs.trig58.2
  let box2 : Box := ⟨mulBoundsE ⟨36644920686313, 36644920686314⟩ ⟨272736888277511, 272737310234010⟩, negBoundsE (mulBoundsE ⟨36644920686313, 36644920686314⟩ ⟨-69589827133314, -69588291884649⟩)⟩
  have h2 : Encloses box2 (value 59) := by
    exact endpoint_power_boxE (n := 59) (Nat.succ_pos 58)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig59.1 FixedTrigs.trig59.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-33088644985825, -33088242388043⟩, ⟨-45940073372229, -45939843838061⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_20 : Encloses ⟨⟨-25296811440942, -25296256655668⟩, ⟨-64264838202154, -64264590448565⟩⟩ (paired 20) := by
  let box1 : Box := ⟨mulBoundsE ⟨36039177797216, 36039177797217⟩ ⟨-28066903737381, -28065381326393⟩, negBoundsE (mulBoundsE ⟨36039177797216, 36039177797217⟩ ⟨280072129008304, 280072331491349⟩)⟩
  have h1 : Encloses box1 (value 61) := by
    exact endpoint_power_boxE (n := 61) (Nat.succ_pos 60)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig61.1 FixedTrigs.trig61.2
  let box2 : Box := ⟨mulBoundsE ⟨35747357789628, 35747357789629⟩ ⟨170888433808248, 170891267352804⟩, negBoundsE (mulBoundsE ⟨35747357789628, 35747357789629⟩ ⟨-223663167851993, -223661421174320⟩)⟩
  have h2 : Encloses box2 (value 62) := by
    exact endpoint_power_boxE (n := 62) (Nat.succ_pos 61)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig62.1 FixedTrigs.trig62.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-25296811440942, -25296256655668⟩, ⟨-64264838202154, -64264590448565⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_21 : Encloses ⟨⟨53910546218916, 53911434519884⟩, ⟨44230257330583, 44231460801340⟩⟩ (paired 21) := by
  let box1 : Box := ⟨mulBoundsE ⟨35184372088832, 35184372088833⟩ ⟨234575238899267, 234579450244792⟩, negBoundsE (mulBoundsE ⟨35184372088832, 35184372088833⟩ ⟨-155572518465389, -155564956591663⟩)⟩
  have h1 : Encloses box1 (value 64) := by
    exact endpoint_power_boxE (n := 64) (Nat.succ_pos 63)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig64.1 FixedTrigs.trig64.2
  let box2 : Box := ⟨mulBoundsE ⟨34912674029809, 34912674029810⟩ ⟨-198242881888849, -198239964296649⟩, negBoundsE (mulBoundsE ⟨34912674029809, 34912674029810⟩ ⟨199820137792138, 199822219761666⟩)⟩
  have h2 : Encloses box2 (value 65) := by
    exact endpoint_power_boxE (n := 65) (Nat.succ_pos 64)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig65.1 FixedTrigs.trig65.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨53910546218916, 53911434519884⟩, ⟨44230257330583, 44231460801340⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_22 : Encloses ⟨⟨43193927403495, 43194280323043⟩, ⟨-44206939812078, -44206407490005⟩⟩ (paired 22) := by
  let box1 : Box := ⟨mulBoundsE ⟨34387641504944, 34387641504945⟩ ⟨90982174882324, 90983721430922⟩, negBoundsE (mulBoundsE ⟨34387641504944, 34387641504945⟩ ⟨266364641674108, 266365179751796⟩)⟩
  have h1 : Encloses box1 (value 67) := by
    exact endpoint_power_boxE (n := 67) (Nat.succ_pos 66)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig67.1 FixedTrigs.trig67.2
  let box2 : Box := ⟨mulBoundsE ⟨34133854704303, 34133854704304⟩ ⟨-264528970748532, -264527618546673⟩, negBoundsE (mulBoundsE ⟨34133854704303, 34133854704304⟩ ⟨-96194147182992, -96190299621073⟩)⟩
  have h2 : Encloses box2 (value 68) := by
    exact endpoint_power_boxE (n := 68) (Nat.succ_pos 67)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig68.1 FixedTrigs.trig68.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨43193927403495, 43194280323043⟩, ⟨-44206939812078, -44206407490005⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_23 : Encloses ⟨⟨46301187367975, 46301744425298⟩, ⟨-14510444962608, -14510025615476⟩⟩ (paired 23) := by
  let box1 : Box := ⟨mulBoundsE ⟨33642694497630, 33642694497631⟩ ⟨137118220646806, 137122154838428⟩, negBoundsE (mulBoundsE ⟨33642694497630, 33642694497631⟩ ⟨245816472237835, 245818419405313⟩)⟩
  have h1 : Encloses box1 (value 70) := by
    exact endpoint_power_boxE (n := 70) (Nat.succ_pos 69)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig70.1 FixedTrigs.trig70.2
  let box2 : Box := ⟨mulBoundsE ⟨33404933960074, 33404933960075⟩ ⟨-252047307734541, -252046576079471⟩, negBoundsE (mulBoundsE ⟨33404933960074, 33404933960075⟩ ⟨125300856245824, 125302428701041⟩)⟩
  have h2 : Encloses box2 (value 71) := by
    exact endpoint_power_boxE (n := 71) (Nat.succ_pos 70)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig71.1 FixedTrigs.trig71.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨46301187367975, 46301744425298⟩, ⟨-14510444962608, -14510025615476⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_24 : Encloses ⟨⟨-13609239715135, -13609019244809⟩, ⟨29631775003995, 29632194858921⟩⟩ (paired 24) := by
  let box1 : Box := ⟨mulBoundsE ⟨32944154181219, 32944154181220⟩ ⟨162323314717932, 162324928619831⟩, negBoundsE (mulBoundsE ⟨32944154181219, 32944154181220⟩ ⟨-229954913487515, -229953957150851⟩)⟩
  have h1 : Encloses box1 (value 73) := by
    exact endpoint_power_boxE (n := 73) (Nat.succ_pos 72)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig73.1 FixedTrigs.trig73.2
  let box2 : Box := ⟨mulBoundsE ⟨32720801408085, 32720801408086⟩ ⟨280502171582724, 280502443221736⟩, negBoundsE (mulBoundsE ⟨32720801408085, 32720801408086⟩ ⟨23378539866596, 23381188730582⟩)⟩
  have h2 : Encloses box2 (value 74) := by
    exact endpoint_power_boxE (n := 74) (Nat.succ_pos 73)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig74.1 FixedTrigs.trig74.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13609239715135, -13609019244809⟩, ⟨29631775003995, 29632194858921⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk0_list_sound : List.Forall₂ Encloses chunkBoxes0 ((List.range' 0 25).map paired) := by
  dsimp only [chunkBoxes0]
  refine List.Forall₂.cons pair_0 ?_
  refine List.Forall₂.cons pair_1 ?_
  refine List.Forall₂.cons pair_2 ?_
  refine List.Forall₂.cons pair_3 ?_
  refine List.Forall₂.cons pair_4 ?_
  refine List.Forall₂.cons pair_5 ?_
  refine List.Forall₂.cons pair_6 ?_
  refine List.Forall₂.cons pair_7 ?_
  refine List.Forall₂.cons pair_8 ?_
  refine List.Forall₂.cons pair_9 ?_
  refine List.Forall₂.cons pair_10 ?_
  refine List.Forall₂.cons pair_11 ?_
  refine List.Forall₂.cons pair_12 ?_
  refine List.Forall₂.cons pair_13 ?_
  refine List.Forall₂.cons pair_14 ?_
  refine List.Forall₂.cons pair_15 ?_
  refine List.Forall₂.cons pair_16 ?_
  refine List.Forall₂.cons pair_17 ?_
  refine List.Forall₂.cons pair_18 ?_
  refine List.Forall₂.cons pair_19 ?_
  refine List.Forall₂.cons pair_20 ?_
  refine List.Forall₂.cons pair_21 ?_
  refine List.Forall₂.cons pair_22 ?_
  refine List.Forall₂.cons pair_23 ?_
  refine List.Forall₂.cons pair_24 ?_
  exact List.Forall₂.nil

theorem chunk0_encloses : Encloses chunkBox0 (blockValue 0 25) := by
  rw [← chunk0_eq]
  exact sum_sound chunk0_list_sound

end F8Direct.FixedEndpoint