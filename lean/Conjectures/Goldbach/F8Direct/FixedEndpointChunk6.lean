import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs09
import Conjectures.Goldbach.F8Direct.FixedTrigs10

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes6 : List Box := [
  ⟨⟨-19472604628871, -19472437828292⟩, ⟨13509216663350, 13509470398571⟩⟩,
  ⟨⟨-13768229800026, -13768008043692⟩, ⟨19086925115943, 19087139424158⟩⟩,
  ⟨⟨-7553346072253, -7553165653606⟩, ⟨22116242943071, 22116401336729⟩⟩,
  ⟨⟨-1769375120785, -1769049622826⟩, ⟨23140217879118, 23140361258453⟩⟩,
  ⟨⟨3079865344653, 3080242495007⟩, ⟨22839527491349, 22839682290905⟩⟩,
  ⟨⟨6818033834716, 6818213519986⟩, ⟨21846868138168, 21847028992684⟩⟩,
  ⟨⟨9466146409904, 9466411955826⟩, ⟨20661886770698, 20662041803710⟩⟩,
  ⟨⟨11133542421738, 11133802190970⟩, ⟨19632205849387, 19632453517093⟩⟩,
  ⟨⟨11940437470982, 11940758424636⟩, ⟨18967672699789, 18967870328028⟩⟩,
  ⟨⟨11973604814211, 11973744798746⟩, ⟨18763164781856, 18763304062792⟩⟩,
  ⟨⟨11266634388150, 11266828552265⟩, ⟨19017488320371, 19017624888964⟩⟩,
  ⟨⟨9801726449070, 9801988119927⟩, ⟨19641998291033, 19642255904558⟩⟩,
  ⟨⟨7527462470741, 7527745629917⟩, ⟨20459908996862, 20460037549197⟩⟩,
  ⟨⟨4393687126580, 4394015872442⟩, ⟨21200294428060, 21200496256578⟩⟩,
  ⟨⟨403272106438, 403591754425⟩, ⟨21498464599284, 21498635510102⟩⟩,
  ⟨⟨-4322066773569, -4321643963660⟩, ⟨20913025852986, 20913225100874⟩⟩,
  ⟨⟨-9469954422003, -9469729891703⟩, ⟨18977310861115, 18977608891105⟩⟩,
  ⟨⟨-14480918694976, -14480772639599⟩, ⟨15297275581796, 15297376552389⟩⟩,
  ⟨⟨-18537047602160, -18536896995153⟩, ⟨9698340442149, 9698583222719⟩⟩,
  ⟨⟨-20638954377858, -20638793963846⟩, ⟨2405422204195, 2405689174768⟩⟩,
  ⟨⟨-19806736995188, -19806185710814⟩, ⟨-5798231516711, -5797776779519⟩⟩,
  ⟨⟨-15410779252928, -15410636687518⟩, ⟨-13515887152340, -13515729647835⟩⟩,
  ⟨⟨-7582218689102, -7581969215636⟩, ⟨-18895140516795, -18894966475443⟩⟩,
  ⟨⟨2444990529383, 2445353470031⟩, ⟨-20074088156229, -20073899336248⟩⟩,
  ⟨⟨12271521972594, 12271648789737⟩, ⟨-15902055480616, -15901875364620⟩⟩
]

def chunkBox6 : Box := ⟨⟨-50291307090559, -50284944642430⟩, ⟨295488055087889, 295493038860712⟩⟩

private theorem chunk6_eq : sumBoxes chunkBoxes6 = chunkBox6 := by decide

private theorem pair_150 : Encloses ⟨⟨-19472604628871, -19472437828292⟩, ⟨13509216663350, 13509470398571⟩⟩ (paired 150) := by
  let box1 : Box := ⟨mulBoundsE ⟨13254139002470, 13254139002471⟩ ⟨-135236189602843, -135233257900982⟩, negBoundsE (mulBoundsE ⟨13254139002470, 13254139002471⟩ ⟨-246860461140159, -246859022143951⟩)⟩
  have h1 : Encloses box1 (value 451) := by
    exact endpoint_power_boxE (n := 451) (Nat.succ_pos 450)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig451.1 FixedTrigs.trig451.2
  let box2 : Box := ⟨mulBoundsE ⟨13239469225975, 13239469225976⟩ ⟨278606605996343, 278607217274938⟩, negBoundsE (mulBoundsE ⟨13239469225975, 13239469225976⟩ ⟨40077335664272, 40081289558328⟩)⟩
  have h2 : Encloses box2 (value 452) := by
    exact endpoint_power_boxE (n := 452) (Nat.succ_pos 451)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig452.1 FixedTrigs.trig452.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-19472604628871, -19472437828292⟩, ⟨13509216663350, 13509470398571⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_151 : Encloses ⟨⟨-13768229800026, -13768008043692⟩, ⟨19086925115943, 19087139424158⟩⟩ (paired 151) := by
  let box1 : Box := ⟨mulBoundsE ⟨13210275212000, 13210275212001⟩ ⟨-43315058232740, -43312232481195⟩, negBoundsE (mulBoundsE ⟨13210275212000, 13210275212001⟩ ⟨-278122679446858, -278122196981800⟩)⟩
  have h1 : Encloses box1 (value 454) := by
    exact endpoint_power_boxE (n := 454) (Nat.succ_pos 453)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig454.1 FixedTrigs.trig454.2
  let box2 : Box := ⟨mulBoundsE ⟨13195750441020, 13195750441021⟩ ⟨250321741616123, 250323642978437⟩, negBoundsE (mulBoundsE ⟨13195750441020, 13195750441021⟩ ⟨128709696760625, 128713785114893⟩)⟩
  have h2 : Encloses box2 (value 455) := by
    exact endpoint_power_boxE (n := 455) (Nat.succ_pos 454)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig455.1 FixedTrigs.trig455.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13768229800026, -13768008043692⟩, ⟨19086925115943, 19087139424158⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_152 : Encloses ⟨⟨-7553346072253, -7553165653606⟩, ⟨22116242943071, 22116401336729⟩⟩ (paired 152) := by
  let box1 : Box := ⟨mulBoundsE ⟨13166844052654, 13166844052655⟩ ⟨41648264447171, 41649959320073⟩, negBoundsE (mulBoundsE ⟨13166844052654, 13166844052655⟩ ⟨-278376718061491, -278376419308793⟩)⟩
  have h1 : Encloses box1 (value 457) := by
    exact endpoint_power_boxE (n := 457) (Nat.succ_pos 456)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig457.1 FixedTrigs.trig457.2
  let box2 : Box := ⟨mulBoundsE ⟨13152461913951, 13152461913952⟩ ⟨203340307168695, 203342471570066⟩, negBoundsE (mulBoundsE ⟨13152461913951, 13152461913952⟩ ⟨194627445652440, 194630536345299⟩)⟩
  have h2 : Encloses box2 (value 458) := by
    exact endpoint_power_boxE (n := 458) (Nat.succ_pos 457)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig458.1 FixedTrigs.trig458.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7553346072253, -7553165653606⟩, ⟨22116242943071, 22116401336729⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_153 : Encloses ⟨⟨-1769375120785, -1769049622826⟩, ⟨23140217879118, 23140361258453⟩⟩ (paired 153) := by
  let box1 : Box := ⟨mulBoundsE ⟨13123838459100, 13123838459101⟩ ⟨111789484276742, 111794691307585⟩, negBoundsE (mulBoundsE ⟨13123838459100, 13123838459101⟩ ⟨-258323895174312, -258321792395034⟩)⟩
  have h1 : Encloses box1 (value 460) := by
    exact endpoint_power_boxE (n := 460) (Nat.succ_pos 459)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig460.1 FixedTrigs.trig460.2
  let box2 : Box := ⟨mulBoundsE ⟨13109596633463, 13109596633464⟩ ⟨149899247523383, 149901023573286⟩, negBoundsE (mulBoundsE ⟨13109596633463, 13109596633464⟩ ⟨238239123755703, 238240097176837⟩)⟩
  have h2 : Encloses box2 (value 461) := by
    exact endpoint_power_boxE (n := 461) (Nat.succ_pos 460)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig461.1 FixedTrigs.trig461.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1769375120785, -1769049622826⟩, ⟨23140217879118, 23140361258453⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_154 : Encloses ⟨⟨3079865344653, 3080242495007⟩, ⟨22839527491349, 22839682290905⟩⟩ (paired 154) := by
  let box1 : Box := ⟨mulBoundsE ⟨13081251526497, 13081251526498⟩ ⟨164873106729215, 164874904261544⟩, negBoundsE (mulBoundsE ⟨13081251526497, 13081251526498⟩ ⟨-228133669552440, -228132591151270⟩)⟩
  have h1 : Encloses box1 (value 463) := by
    exact endpoint_power_boxE (n := 463) (Nat.succ_pos 462)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig463.1 FixedTrigs.trig463.2
  let box2 : Box := ⟨mulBoundsE ⟨13067147747165, 13067147747166⟩ ⟨98702404951939, 98708729546688⟩, negBoundsE (mulBoundsE ⟨13067147747165, 13067147747166⟩ ⟨263599656873571, 263601911792846⟩)⟩
  have h2 : Encloses box2 (value 464) := by
    exact endpoint_power_boxE (n := 464) (Nat.succ_pos 463)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig464.1 FixedTrigs.trig464.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3079865344653, 3080242495007⟩, ⟨22839527491349, 22839682290905⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_155 : Encloses ⟨⟨6818033834716, 6818213519986⟩, ⟨21846868138168, 21847028992684⟩⟩ (paired 155) := by
  let box1 : Box := ⟨mulBoundsE ⟨13039076505835, 13039076505836⟩ ⟨202151887270669, 202154068542603⟩, negBoundsE (mulBoundsE ⟨13039076505835, 13039076505836⟩ ⟨-195864608115004, -195861512874544⟩)⟩
  have h1 : Encloses box1 (value 466) := by
    exact endpoint_power_boxE (n := 466) (Nat.succ_pos 465)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig466.1 FixedTrigs.trig466.2
  let box2 : Box := ⟨mulBoundsE ⟨13025108556988, 13025108556989⟩ ⟨55028015375928, 55029714796291⟩, negBoundsE (mulBoundsE ⟨13025108556988, 13025108556989⟩ ⟨276043261654300, 276043639189955⟩)⟩
  have h2 : Encloses box2 (value 467) := by
    exact endpoint_power_boxE (n := 467) (Nat.succ_pos 466)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig467.1 FixedTrigs.trig467.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6818033834716, 6818213519986⟩, ⟨21846868138168, 21847028992684⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_156 : Encloses ⟨⟨9466146409904, 9466411955826⟩, ⟨20661886770698, 20662041803710⟩⟩ (paired 156) := by
  let box1 : Box := ⟨mulBoundsE ⟨12997306799446, 12997306799447⟩ ⟨226498508512525, 226500319019201⟩, negBoundsE (mulBoundsE ⟨12997306799446, 12997306799447⟩ ⟨-167112777869993, -167109773552876⟩)⟩
  have h1 : Encloses box1 (value 469) := by
    exact endpoint_power_boxE (n := 469) (Nat.succ_pos 468)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig469.1 FixedTrigs.trig469.2
  let box2 : Box := ⟨mulBoundsE ⟨12983472514739, 12983472514740⟩ ⟨21514741248835, 21518685711345⟩, negBoundsE (mulBoundsE ⟨12983472514739, 12983472514740⟩ ⟨280651196926812, 280651550444061⟩)⟩
  have h2 : Encloses box2 (value 470) := by
    exact endpoint_power_boxE (n := 470) (Nat.succ_pos 469)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig470.1 FixedTrigs.trig470.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9466146409904, 9466411955826⟩, ⟨20661886770698, 20662041803710⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_157 : Encloses ⟨⟨11133542421738, 11133802190970⟩, ⟨19632205849387, 19632453517093⟩⟩ (paired 157) := by
  let box1 : Box := ⟨mulBoundsE ⟨12955935956667, 12955935956668⟩ ⟨241042816656978, 241045592256632⟩, negBoundsE (mulBoundsE ⟨12955935956667, 12955935956668⟩ ⟨-145350014710343, -145344698636817⟩)⟩
  have h1 : Encloses box1 (value 472) := by
    exact endpoint_power_boxE (n := 472) (Nat.succ_pos 471)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig472.1 FixedTrigs.trig472.2
  let box2 : Box := ⟨mulBoundsE ⟨12942233217818, 12942233217819⟩ ⟨-843398222429, -840527153274⟩, negBoundsE (mulBoundsE ⟨12942233217818, 12942233217819⟩ ⟨281473685085534, 281473749800231⟩)⟩
  have h2 : Encloses box2 (value 473) := by
    exact endpoint_power_boxE (n := 473) (Nat.succ_pos 472)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig473.1 FixedTrigs.trig473.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11133542421738, 11133802190970⟩, ⟨19632205849387, 19632453517093⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_158 : Encloses ⟨⟨11940437470982, 11940758424636⟩, ⟨18967672699789, 18967870328028⟩⟩ (paired 158) := by
  let box1 : Box := ⟨mulBoundsE ⟨12914957669654, 12914957669655⟩ ⟨248355995919619, 248357928207440⟩, negBoundsE (mulBoundsE ⟨12914957669654, 12914957669655⟩ ⟨-132467041262145, -132463001859864⟩)⟩
  have h1 : Encloses box1 (value 475) := by
    exact endpoint_power_boxE (n := 475) (Nat.succ_pos 474)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig475.1 FixedTrigs.trig475.2
  let box2 : Box := ⟨mulBoundsE ⟨12901384405085, 12901384405086⟩ ⟨-11897372013727, -11892303952505⟩, negBoundsE (mulBoundsE ⟨12901384405085, 12901384405086⟩ ⟨281223398644201, 281223666731205⟩)⟩
  have h2 : Encloses box2 (value 476) := by
    exact endpoint_power_boxE (n := 476) (Nat.succ_pos 475)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig476.1 FixedTrigs.trig476.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11940437470982, 11940758424636⟩, ⟨18967672699789, 18967870328028⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_159 : Encloses ⟨⟨11973604814211, 11973744798746⟩, ⟨18763164781856, 18763304062792⟩⟩ (paired 159) := by
  let box1 : Box := ⟨mulBoundsE ⟨12874365769345, 12874365769346⟩ ⟨250024086414322, 250025459348951⟩, negBoundsE (mulBoundsE ⟨12874365769345, 12874365769346⟩ ⟨-129290962936442, -129288042262319⟩)⟩
  have h1 : Encloses box1 (value 478) := by
    exact endpoint_power_boxE (n := 478) (Nat.succ_pos 477)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig478.1 FixedTrigs.trig478.2
  let box2 : Box := ⟨mulBoundsE ⟨12860919952863, 12860919952864⟩ ⟨-11771344788233, -11769655447145⟩, negBoundsE (mulBoundsE ⟨12860919952863, 12860919952864⟩ ⟨281228701955994, 281228826540437⟩)⟩
  have h2 : Encloses box2 (value 479) := by
    exact endpoint_power_boxE (n := 479) (Nat.succ_pos 478)
      (sqrt_from_checked_block FixedSqrtTable.block9_checked (by
        simp only [FixedSqrtTable.block9, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig479.1 FixedTrigs.trig479.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11973604814211, 11973744798746⟩, ⟨18763164781856, 18763304062792⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_160 : Encloses ⟨⟨11266634388150, 11266828552265⟩, ⟨19017488320371, 19017624888964⟩⟩ (paired 160) := by
  let box1 : Box := ⟨mulBoundsE ⟨12834154221555, 12834154221556⟩ ⟨246490424458320, 246491870962047⟩, negBoundsE (mulBoundsE ⟨12834154221555, 12834154221556⟩ ⟨-135906862468796, -135903929476519⟩)⟩
  have h1 : Encloses box1 (value 481) := by
    exact endpoint_power_boxE (n := 481) (Nat.succ_pos 480)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig481.1 FixedTrigs.trig481.2
  let box2 : Box := ⟨mulBoundsE ⟨12820833871083, 12820833871084⟩ ⟨-609602943407, -606788174297⟩, negBoundsE (mulBoundsE ⟨12820833871083, 12820833871084⟩ ⟨281474288501173, 281474350756528⟩)⟩
  have h2 : Encloses box2 (value 482) := by
    exact endpoint_power_boxE (n := 482) (Nat.succ_pos 481)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig482.1 FixedTrigs.trig482.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11266634388150, 11266828552265⟩, ⟨19017488320371, 19017624888964⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_161 : Encloses ⟨⟨9801726449070, 9801988119927⟩, ⟨19641998291033, 19642255904558⟩⟩ (paired 161) := by
  let box1 : Box := ⟨mulBoundsE ⟨12794317123211, 12794317123212⟩ ⟨237058296165350, 237061238387647⟩, negBoundsE (mulBoundsE ⟨12794317123211, 12794317123212⟩ ⟨-151761816887398, -151756415737149⟩)⟩
  have h1 : Encloses box1 (value 484) := by
    exact endpoint_power_boxE (n := 484) (Nat.succ_pos 483)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig484.1 FixedTrigs.trig484.2
  let box2 : Box := ⟨mulBoundsE ⟨12781120299562, 12781120299563⟩ ⟨21439613848876, 21442431291446⟩, negBoundsE (mulBoundsE ⟨12781120299562, 12781120299563⟩ ⟨280657033109970, 280657299732209⟩)⟩
  have h2 : Encloses box2 (value 485) := by
    exact endpoint_power_boxE (n := 485) (Nat.succ_pos 484)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig485.1 FixedTrigs.trig485.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9801726449070, 9801988119927⟩, ⟨19641998291033, 19642255904558⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_162 : Encloses ⟨⟨7527462470741, 7527745629917⟩, ⟨20459908996862, 20460037549197⟩⟩ (paired 162) := by
  let box1 : Box := ⟨mulBoundsE ⟨12754848698711, 12754848698712⟩ ⟨220029249995925, 220030406298888⟩, negBoundsE (mulBoundsE ⟨12754848698711, 12754848698712⟩ ⟨-175543033320599, -175541218239670⟩)⟩
  have h1 : Encloses box1 (value 487) := by
    exact endpoint_power_boxE (n := 487) (Nat.succ_pos 486)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig487.1 FixedTrigs.trig487.2
  let box2 : Box := ⟨mulBoundsE ⟨12741773504399, 12741773504400⟩ ⟨53962858102675, 53967955803714⟩, negBoundsE (mulBoundsE ⟨12741773504399, 12741773504400⟩ ⟨276252809559406, 276253832429713⟩)⟩
  have h2 : Encloses box2 (value 488) := by
    exact endpoint_power_boxE (n := 488) (Nat.succ_pos 487)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig488.1 FixedTrigs.trig488.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7527462470741, 7527745629917⟩, ⟨20459908996862, 20460037549197⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_163 : Encloses ⟨⟨4393687126580, 4394015872442⟩, ⟨21200294428060, 21200496256578⟩⟩ (paired 163) := by
  let box1 : Box := ⟨mulBoundsE ⟨12715743296407, 12715743296408⟩ ⟨192986086679034, 192991643634767⟩, negBoundsE (mulBoundsE ⟨12715743296407, 12715743296408⟩ ⟨-204900586349608, -204896741492217⟩)⟩
  have h1 : Encloses box1 (value 490) := by
    exact endpoint_power_boxE (n := 490) (Nat.succ_pos 489)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig490.1 FixedTrigs.trig490.2
  let box2 : Box := ⟨mulBoundsE ⟨12702787874504, 12702787874505⟩ ⟨95823585773101, 95825307671509⟩, negBoundsE (mulBoundsE ⟨12702787874504, 12702787874505⟩ ⟨264661430744667, 264662054187099⟩)⟩
  have h2 : Encloses box2 (value 491) := by
    exact endpoint_power_boxE (n := 491) (Nat.succ_pos 490)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig491.1 FixedTrigs.trig491.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4393687126580, 4394015872442⟩, ⟨21200294428060, 21200496256578⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_164 : Encloses ⟨⟨403272106438, 403591754425⟩, ⟨21498464599284, 21498635510102⟩⟩ (paired 164) := by
  let box1 : Box := ⟨mulBoundsE ⟨12676995385203, 12676995385204⟩ ⟨153327569531390, 153330539422857⟩, negBoundsE (mulBoundsE ⟨12676995385203, 12676995385204⟩ ⟨-236048198933702, -236046553072506⟩)⟩
  have h1 : Encloses box1 (value 493) := by
    exact endpoint_power_boxE (n := 493) (Nat.succ_pos 492)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig493.1 FixedTrigs.trig493.2
  let box2 : Box := ⟨mulBoundsE ⟨12664157918229, 12664157918230⟩ ⟨144515693251344, 144519824880839⟩, negBoundsE (mulBoundsE ⟨12664157918229, 12664157918230⟩ ⟨241541425664191, 241543576817309⟩)⟩
  have h2 : Encloses box2 (value 494) := by
    exact endpoint_power_boxE (n := 494) (Nat.succ_pos 493)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig494.1 FixedTrigs.trig494.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨403272106438, 403591754425⟩, ⟨21498464599284, 21498635510102⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_165 : Encloses ⟨⟨-4322066773569, -4321643963660⟩, ⟨20913025852986, 20913225100874⟩⟩ (paired 165) := by
  let box1 : Box := ⟨mulBoundsE ⟨12638599551274, 12638599551275⟩ ⟨99058255410611, 99064581009638⟩, negBoundsE (mulBoundsE ⟨12638599551274, 12638599551275⟩ ⟨-263468393192716, -263466129985832⟩)⟩
  have h1 : Encloses box1 (value 496) := by
    exact endpoint_power_boxE (n := 496) (Nat.succ_pos 495)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig496.1 FixedTrigs.trig496.2
  let box2 : Box := ⟨mulBoundsE ⟨12625878260127, 12625878260128⟩ ⟨195508950130974, 195512044069812⟩, negBoundsE (mulBoundsE ⟨12625878260127, 12625878260128⟩ ⟨202492888021750, 202495064466628⟩)⟩
  have h2 : Encloses box2 (value 497) := by
    exact endpoint_power_boxE (n := 497) (Nat.succ_pos 496)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig497.1 FixedTrigs.trig497.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4322066773569, -4321643963660⟩, ⟨20913025852986, 20913225100874⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_166 : Encloses ⟨⟨-9469954422003, -9469729891703⟩, ⟨18977310861115, 18977608891105⟩⟩ (paired 166) := by
  let box1 : Box := ⟨mulBoundsE ⟨12600550494882, 12600550494883⟩ ⟨29954100426932, 29955792386983⟩, negBoundsE (mulBoundsE ⟨12600550494882, 12600550494883⟩ ⟨-279876630273274, -279876399908285⟩)⟩
  have h1 : Encloses box1 (value 499) := by
    exact endpoint_power_boxE (n := 499) (Nat.succ_pos 498)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig499.1 FixedTrigs.trig499.2
  let box2 : Box := ⟨mulBoundsE ⟨12587943637803, 12587943637804⟩ ⟨241735390852207, 241738717847725⟩, negBoundsE (mulBoundsE ⟨12587943637803, 12587943637804⟩ ⟨144188874332309, 144195307889686⟩)⟩
  have h2 : Encloses box2 (value 500) := by
    exact endpoint_power_boxE (n := 500) (Nat.succ_pos 499)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig500.1 FixedTrigs.trig500.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9469954422003, -9469729891703⟩, ⟨18977310861115, 18977608891105⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_167 : Encloses ⟨⟨-14480918694976, -14480772639599⟩, ⟨15297275581796, 15297376552389⟩⟩ (paired 167) := by
  let box1 : Box := ⟨mulBoundsE ⟨12562843027309, 12562843027310⟩ ⟨-51096468922705, -51093638813409⟩, negBoundsE (mulBoundsE ⟨12562843027309, 12562843027310⟩ ⟨-276798867303980, -276798307481536⟩)⟩
  have h1 : Encloses box1 (value 502) := by
    exact endpoint_power_boxE (n := 502) (Nat.succ_pos 501)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig502.1 FixedTrigs.trig502.2
  let box2 : Box := ⟨mulBoundsE ⟨12550348898880, 12550348898881⟩ ⟨273625363330196, 273625806083954⟩, negBoundsE (mulBoundsE ⟨12550348898880, 12550348898881⟩ ⟨66008252653548, 66009956807993⟩)⟩
  have h2 : Encloses box2 (value 503) := by
    exact endpoint_power_boxE (n := 503) (Nat.succ_pos 502)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig503.1 FixedTrigs.trig503.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-14480918694976, -14480772639599⟩, ⟨15297275581796, 15297376552389⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_168 : Encloses ⟨⟨-18537047602160, -18536896995153⟩, ⟨9698340442149, 9698583222719⟩⟩ (paired 168) := by
  let box1 : Box := ⟨mulBoundsE ⟨12525472067882, 12525472067883⟩ ⟨-136775380876627, -136772446204278⟩, negBoundsE (mulBoundsE ⟨12525472067882, 12525472067883⟩ ⟨-246011010693429, -246009554452839⟩)⟩
  have h1 : Encloses box1 (value 505) := by
    exact endpoint_power_boxE (n := 505) (Nat.succ_pos 504)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig505.1 FixedTrigs.trig505.2
  let box2 : Box := ⟨mulBoundsE ⟨12513088998055, 12513088998056⟩ ⟨280069389417415, 280069839661664⟩, negBoundsE (mulBoundsE ⟨12513088998055, 12513088998056⟩ ⟨-28094234181473, -28090230649358⟩)⟩
  have h2 : Encloses box2 (value 506) := by
    exact endpoint_power_boxE (n := 506) (Nat.succ_pos 505)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig506.1 FixedTrigs.trig506.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-18537047602160, -18536896995153⟩, ⟨9698340442149, 9698583222719⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_169 : Encloses ⟨⟨-20638954377858, -20638793963846⟩, ⟨2405422204195, 2405689174768⟩⟩ (paired 169) := by
  let box1 : Box := ⟨mulBoundsE ⟨12488432641097, 12488432641098⟩ ⟨-214701153506450, -214698363806813⟩, negBoundsE (mulBoundsE ⟨12488432641097, 12488432641098⟩ ⟨-182024597800756, -182020328981553⟩)⟩
  have h1 : Encloses box1 (value 508) := by
    exact endpoint_power_boxE (n := 508) (Nat.succ_pos 507)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig508.1 FixedTrigs.trig508.2
  let box2 : Box := ⟨mulBoundsE ⟨12476158994258, 12476158994259⟩ ⟨250722838430844, 250723665091755⟩, negBoundsE (mulBoundsE ⟨12476158994258, 12476158994259⟩ ⟨-127930596237619, -127928846125755⟩)⟩
  have h2 : Encloses box2 (value 509) := by
    exact endpoint_power_boxE (n := 509) (Nat.succ_pos 508)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig509.1 FixedTrigs.trig509.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-20638954377858, -20638793963846⟩, ⟨2405422204195, 2405689174768⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_170 : Encloses ⟨⟨-19806736995188, -19806185710814⟩, ⟨-5798231516711, -5797776779519⟩⟩ (paired 170) := by
  let box1 : Box := ⟨mulBoundsE ⟨12451719873839, 12451719873840⟩ ⟨-268214969387005, -268214062984035⟩, negBoundsE (mulBoundsE ⟨12451719873839, 12451719873840⟩ ⟨-85377865296751, -85375006657701⟩)⟩
  have h1 : Encloses box1 (value 511) := by
    exact endpoint_power_boxE (n := 511) (Nat.succ_pos 510)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig511.1 FixedTrigs.trig511.2
  let box2 : Box := ⟨mulBoundsE ⟨12439554047901, 12439554047902⟩ ⟨179686448129086, 179698014981001⟩, negBoundsE (mulBoundsE ⟨12439554047901, 12439554047902⟩ ⟨-216657505396035, -216650077302840⟩)⟩
  have h2 : Encloses box2 (value 512) := by
    exact endpoint_power_boxE (n := 512) (Nat.succ_pos 511)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig512.1 FixedTrigs.trig512.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-19806736995188, -19806185710814⟩, ⟨-5798231516711, -5797776779519⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_171 : Encloses ⟨⟨-15410779252928, -15410636687518⟩, ⟨-13515887152340, -13515729647835⟩⟩ (paired 171) := by
  let box1 : Box := ⟨mulBoundsE ⟨12415328992685, 12415328992686⟩ ⟨-279405673419180, -279405282418825⟩, negBoundsE (mulBoundsE ⟨12415328992685, 12415328992686⟩ ⟨34068244662366, 34071066201035⟩)⟩
  have h1 : Encloses box1 (value 514) := by
    exact endpoint_power_boxE (n := 514) (Nat.succ_pos 513)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig514.1 FixedTrigs.trig514.2
  let box2 : Box := ⟨mulBoundsE ⟨12403269418210, 12403269418211⟩ ⟨70046055592111, 70048899535552⟩, negBoundsE (mulBoundsE ⟨12403269418210, 12403269418211⟩ ⟨-272620098088512, -272619348024586⟩)⟩
  have h2 : Encloses box2 (value 515) := by
    exact endpoint_power_boxE (n := 515) (Nat.succ_pos 514)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig515.1 FixedTrigs.trig515.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15410779252928, -15410636687518⟩, ⟨-13515887152340, -13515729647835⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_172 : Encloses ⟨⟨-7582218689102, -7581969215636⟩, ⟨-18895140516795, -18894966475443⟩⟩ (paired 172) := by
  let box1 : Box := ⟨mulBoundsE ⟨12379255321302, 12379255321303⟩ ⟨-234683393231912, -234681690003611⟩, negBoundsE (mulBoundsE ⟨12379255321302, 12379255321303⟩ ⟨155408480415497, 155411514750555⟩)⟩
  have h1 : Encloses box1 (value 517) := by
    exact endpoint_power_boxE (n := 517) (Nat.succ_pos 516)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig517.1 FixedTrigs.trig517.2
  let box2 : Box := ⟨mulBoundsE ⟨12367300460646, 12367300460647⟩ ⟨-62345857436753, -62341884391926⟩, negBoundsE (mulBoundsE ⟨12367300460646, 12367300460647⟩ ⟨-274484349009175, -274483425163579⟩)⟩
  have h2 : Encloses box2 (value 518) := by
    exact endpoint_power_boxE (n := 518) (Nat.succ_pos 517)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig518.1 FixedTrigs.trig518.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7582218689102, -7581969215636⟩, ⟨-18895140516795, -18894966475443⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_173 : Encloses ⟨⟨2444990529383, 2445353470031⟩, ⟨-20074088156229, -20073899336248⟩⟩ (paired 173) := by
  let box1 : Box := ⟨mulBoundsE ⟨12343494277917, 12343494277918⟩ ⟨-132133400216378, -132126960633004⟩, negBoundsE (mulBoundsE ⟨12343494277917, 12343494277918⟩ ⟨248533737460219, 248536792576855⟩)⟩
  have h1 : Encloses box1 (value 520) := by
    exact endpoint_power_boxE (n := 520) (Nat.succ_pos 519)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig520.1 FixedTrigs.trig520.2
  let box2 : Box := ⟨mulBoundsE ⟨12331642624413, 12331642624414⟩ ⟨-188070175579590, -188068337077632⟩, negBoundsE (mulBoundsE ⟨12331642624413, 12331642624414⟩ ⟨-209423926551745, -209422674708450⟩)⟩
  have h2 : Encloses box2 (value 521) := by
    exact endpoint_power_boxE (n := 521) (Nat.succ_pos 520)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig521.1 FixedTrigs.trig521.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2444990529383, 2445353470031⟩, ⟨-20074088156229, -20073899336248⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_174 : Encloses ⟨⟨12271521972594, 12271648789737⟩, ⟨-15902055480616, -15901875364620⟩⟩ (paired 174) := by
  let box1 : Box := ⟨mulBoundsE ⟨12308041372876, 12308041372877⟩ ⟨11789009241528, 11790698584213⟩, negBoundsE (mulBoundsE ⟨12308041372876, 12308041372877⟩ ⟨281227891202298, 281228015899093⟩)⟩
  have h1 : Encloses box1 (value 523) := by
    exact endpoint_power_boxE (n := 523) (Nat.succ_pos 522)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig523.1 FixedTrigs.trig523.2
  let box2 : Box := ⟨mulBoundsE ⟨12296291450033, 12296291450034⟩ ⟨-269108915053681, -269107703033640⟩, negBoundsE (mulBoundsE ⟨12296291450033, 12296291450034⟩ ⟨-82517940086452, -82513941858872⟩)⟩
  have h2 : Encloses box2 (value 524) := by
    exact endpoint_power_boxE (n := 524) (Nat.succ_pos 523)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig524.1 FixedTrigs.trig524.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨12271521972594, 12271648789737⟩, ⟨-15902055480616, -15901875364620⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk6_list_sound : List.Forall₂ Encloses chunkBoxes6 ((List.range' 150 25).map paired) := by
  dsimp only [chunkBoxes6]
  refine List.Forall₂.cons pair_150 ?_
  refine List.Forall₂.cons pair_151 ?_
  refine List.Forall₂.cons pair_152 ?_
  refine List.Forall₂.cons pair_153 ?_
  refine List.Forall₂.cons pair_154 ?_
  refine List.Forall₂.cons pair_155 ?_
  refine List.Forall₂.cons pair_156 ?_
  refine List.Forall₂.cons pair_157 ?_
  refine List.Forall₂.cons pair_158 ?_
  refine List.Forall₂.cons pair_159 ?_
  refine List.Forall₂.cons pair_160 ?_
  refine List.Forall₂.cons pair_161 ?_
  refine List.Forall₂.cons pair_162 ?_
  refine List.Forall₂.cons pair_163 ?_
  refine List.Forall₂.cons pair_164 ?_
  refine List.Forall₂.cons pair_165 ?_
  refine List.Forall₂.cons pair_166 ?_
  refine List.Forall₂.cons pair_167 ?_
  refine List.Forall₂.cons pair_168 ?_
  refine List.Forall₂.cons pair_169 ?_
  refine List.Forall₂.cons pair_170 ?_
  refine List.Forall₂.cons pair_171 ?_
  refine List.Forall₂.cons pair_172 ?_
  refine List.Forall₂.cons pair_173 ?_
  refine List.Forall₂.cons pair_174 ?_
  exact List.Forall₂.nil

theorem chunk6_encloses : Encloses chunkBox6 (blockValue 150 25) := by
  rw [← chunk6_eq]
  exact sum_sound chunk6_list_sound

end F8Direct.FixedEndpoint