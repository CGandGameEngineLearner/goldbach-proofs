import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs15
import Conjectures.Goldbach.F8Direct.FixedTrigs16
import Conjectures.Goldbach.F8Direct.FixedTrigs17

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes10 : List Box := [
  ⟨⟨-5005567084827, -5005440269734⟩, ⟨11646867063692, 11647130285969⟩⟩,
  ⟨⟨-5331710535752, -5331569766150⟩, ⟨-11426544158064, -11426347931265⟩⟩,
  ⟨⟨11953210677775, 11953356143330⟩, ⟨3796656704676, 3796761961489⟩⟩,
  ⟨⟨-10927350308684, -10927097634749⟩, ⟨6018323600679, 6018425016207⟩⟩,
  ⟨⟨3332917601811, 3333085296353⟩, ⟨-11952847483261, -11952631728057⟩⟩,
  ⟨⟨6004443990754, 6004567292915⟩, ⟨10784035380427, 10784183265782⟩⟩,
  ⟨⟨-11736573522379, -11736345171256⟩, ⟨-3606017820148, -3605884711477⟩⟩,
  ⟨⟨10990043428423, 10990218931403⟩, ⟨-5327551017229, -5327456094286⟩⟩,
  ⟨⟨-4563279323197, -4563081695070⟩, ⟨11259615648448, 11259879061619⟩⟩,
  ⟨⟨-3966421664012, -3966281755453⟩, ⟨-11416422405350, -11416257064880⟩⟩,
  ⟨⟨10361946155182, 10362131534908⟩, ⟨6096968989167, 6097091578448⟩⟩,
  ⟨⟨-11811446078937, -11811094077889⟩, ⟨1881563802921, 1881801879381⟩⟩,
  ⟨⟨8001717160014, 8001796242368⟩, ⟨-8805752361137, -8805595809293⟩⟩,
  ⟨⟨-909524955857, -909367203727⟩, ⟨11801639890427, 11801899299556⟩⟩,
  ⟨⟨-6348543274285, -6348430954597⟩, ⟨-9918022946803, -9917881797775⟩⟩,
  ⟨⟨10924909986561, 10925054549368⟩, ⟨4229939110591, 4230105977009⟩⟩,
  ⟨⟨-11297736164513, -11297423253784⟩, ⟨2865308264299, 2865671025466⟩⟩,
  ⟨⟨7634397534183, 7634511310148⟩, ⟨-8728058998112, -8727932813954⟩⟩,
  ⟨⟨-1483158118954, -1482981663959⟩, ⟨11440912610219, 11441213320731⟩⟩,
  ⟨⟨-4961424074155, -4961327535193⟩, ⟨-10350694341024, -10350481221218⟩⟩,
  ⟨⟨9665348388628, 9665553508568⟩, ⟨6082648613508, 6082723006997⟩⟩,
  ⟨⟨-11361673516295, -11361419672772⟩, ⟨-150637868863, -150489193423⟩⟩,
  ⟨⟨9801777294843, 9801922951789⟩, ⟨-5633492400720, -5633377965500⟩⟩,
  ⟨⟨-5664800852597, -5664611644715⟩, ⟨9718172155405, 9718310900484⟩⟩,
  ⟨⟨220387409931, 220531924686⟩, ⟨-11190402583751, -11190149036910⟩⟩
]

def chunkBox10 : Box := ⟨⟨-6478109846339, -6473742613212⟩, ⟨-883792550003, -879288788900⟩⟩

private theorem chunk10_eq : sumBoxes chunkBoxes10 = chunkBox10 := by decide

private theorem pair_250 : Encloses ⟨⟨-5005567084827, -5005440269734⟩, ⟨11646867063692, 11647130285969⟩⟩ (paired 250) := by
  let box1 : Box := ⟨mulBoundsE ⟨10271167776954, 10271167776955⟩ ⟨134731492039982, 134733308205788⟩, negBoundsE (mulBoundsE ⟨10271167776954, 10271167776955⟩ ⟨-247134710601308, -247133811189960⟩)⟩
  have h1 : Encloses box1 (value 751) := by
    exact endpoint_power_boxE (n := 751) (Nat.succ_pos 750)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig751.1 FixedTrigs.trig751.2
  let box2 : Box := ⟨mulBoundsE ⟨10264336271192, 10264336271193⟩ ⟨272085259415591, 272086919642823⟩, negBoundsE (mulBoundsE ⟨10264336271192, 10264336271193⟩ ⟨72089298115833, 72095616349816⟩)⟩
  have h2 : Encloses box2 (value 752) := by
    exact endpoint_power_boxE (n := 752) (Nat.succ_pos 751)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig752.1 FixedTrigs.trig752.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5005567084827, -5005440269734⟩, ⟨11646867063692, 11647130285969⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_251 : Encloses ⟨⟨-5331710535752, -5331569766150⟩, ⟨-11426544158064, -11426347931265⟩⟩ (paired 251) := by
  let box1 : Box := ⟨mulBoundsE ⟨10250714053815, 10250714053816⟩ ⟨-274283686462185, -274282737447417⟩, negBoundsE (mulBoundsE ⟨10250714053815, 10250714053816⟩ ⟨63218884253393, 63222915010737⟩)⟩
  have h1 : Encloses box1 (value 754) := by
    exact endpoint_power_boxE (n := 754) (Nat.succ_pos 753)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig754.1 FixedTrigs.trig754.2
  let box2 : Box := ⟨mulBoundsE ⟨10243923252106, 10243923252107⟩ ⟨-127967615868540, -127964697549082⟩, negBoundsE (mulBoundsE ⟨10243923252106, 10243923252107⟩ ⟨-250705336631860, -250703978285884⟩)⟩
  have h2 : Encloses box2 (value 755) := by
    exact endpoint_power_boxE (n := 755) (Nat.succ_pos 754)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig755.1 FixedTrigs.trig755.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5331710535752, -5331569766150⟩, ⟨-11426544158064, -11426347931265⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_252 : Encloses ⟨⟨11953210677775, 11953356143330⟩, ⟨3796656704676, 3796761961489⟩⟩ (paired 252) := by
  let box1 : Box := ⟨mulBoundsE ⟨10230382038980, 10230382038981⟩ ⟨231872150116869, 231873224756496⟩, negBoundsE (mulBoundsE ⟨10230382038980, 10230382038981⟩ ⟨159571064027039, 159572913326442⟩)⟩
  have h1 : Encloses box1 (value 757) := by
    exact endpoint_power_boxE (n := 757) (Nat.succ_pos 756)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig757.1 FixedTrigs.trig757.2
  let box2 : Box := ⟨mulBoundsE ⟨10223631538714, 10223631538715⟩ ⟨-97071081291426, -97068151712177⟩, negBoundsE (mulBoundsE ⟨10223631538714, 10223631538715⟩ ⟨264207069053837, 264208116442766⟩)⟩
  have h2 : Encloses box2 (value 758) := by
    exact endpoint_power_boxE (n := 758) (Nat.succ_pos 757)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig758.1 FixedTrigs.trig758.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11953210677775, 11953356143330⟩, ⟨3796656704676, 3796761961489⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_253 : Encloses ⟨⟨-10927350308684, -10927097634749⟩, ⟨6018323600679, 6018425016207⟩⟩ (paired 253) := by
  let box1 : Box := ⟨mulBoundsE ⟨10210170530192, 10210170530193⟩ ⟨-43305614897994, -43299398002048⟩, negBoundsE (mulBoundsE ⟨10210170530192, 10210170530193⟩ ⟨-278124674729161, -278123670671154⟩)⟩
  have h1 : Encloses box1 (value 760) := by
    exact endpoint_power_boxE (n := 760) (Nat.succ_pos 759)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig760.1 FixedTrigs.trig760.2
  let box2 : Box := ⟨mulBoundsE ⟨10203459934311, 10203459934312⟩ ⟨258109536545012, 258110285881166⟩, negBoundsE (mulBoundsE ⟨10203459934311, 10203459934312⟩ ⟨-112283736896368, -112281943942895⟩)⟩
  have h2 : Encloses box2 (value 761) := by
    exact endpoint_power_boxE (n := 761) (Nat.succ_pos 760)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig761.1 FixedTrigs.trig761.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10927350308684, -10927097634749⟩, ⟨6018323600679, 6018425016207⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_254 : Encloses ⟨⟨3332917601811, 3333085296353⟩, ⟨-11952847483261, -11952631728057⟩⟩ (paired 254) := by
  let box1 : Box := ⟨mulBoundsE ⟨10190078341754, 10190078341755⟩ ⟨-168897654634597, -168894585213252⟩, negBoundsE (mulBoundsE ⟨10190078341754, 10190078341755⟩ ⟨225170697193147, 225172565798097⟩)⟩
  have h1 : Encloses box1 (value 763) := by
    exact endpoint_power_boxE (n := 763) (Nat.succ_pos 762)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig763.1 FixedTrigs.trig763.2
  let box2 : Box := ⟨mulBoundsE ⟨10183407258655, 10183407258656⟩ ⟨-261133537473512, -261131973736362⟩, negBoundsE (mulBoundsE ⟨10183407258655, 10183407258656⟩ ⟨-105063202708561, -105059108945209⟩)⟩
  have h2 : Encloses box2 (value 764) := by
    exact endpoint_power_boxE (n := 764) (Nat.succ_pos 763)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig764.1 FixedTrigs.trig764.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3332917601811, 3333085296353⟩, ⟨-11952847483261, -11952631728057⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_255 : Encloses ⟨⟨6004443990754, 6004567292915⟩, ⟨10784035380427, 10784183265782⟩⟩ (paired 255) := by
  let box1 : Box := ⟨mulBoundsE ⟨10170104304238, 10170104304239⟩ ⟨278533110055233, 278533573647294⟩, negBoundsE (mulBoundsE ⟨10170104304238, 10170104304239⟩ ⟨-40588876797182, -40585995903149⟩)⟩
  have h1 : Encloses box1 (value 766) := by
    exact endpoint_power_boxE (n := 766) (Nat.succ_pos 765)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig766.1 FixedTrigs.trig766.2
  let box2 : Box := ⟨mulBoundsE ⟨10163472347677, 10163472347678⟩ ⟨112420245582314, 112423196512003⟩, negBoundsE (mulBoundsE ⟨10163472347677, 10163472347678⟩ ⟨258048844549273, 258050057425411⟩)⟩
  have h2 : Encloses box2 (value 767) := by
    exact endpoint_power_boxE (n := 767) (Nat.succ_pos 766)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig767.1 FixedTrigs.trig767.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6004443990754, 6004567292915⟩, ⟨10784035380427, 10784183265782⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_256 : Encloses ⟨⟨-11736573522379, -11736345171256⟩, ⟨-3606017820148, -3605884711477⟩⟩ (paired 256) := by
  let box1 : Box := ⟨mulBoundsE ⟨10150247264200, 10150247264201⟩ ⟨-228676219478011, -228675111412003⟩, negBoundsE (mulBoundsE ⟨10150247264200, 10150247264201⟩ ⟨-164121624226635, -164119767853473⟩)⟩
  have h1 : Encloses box1 (value 769) := by
    exact endpoint_power_boxE (n := 769) (Nat.succ_pos 768)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig769.1 FixedTrigs.trig769.2
  let box2 : Box := ⟨mulBoundsE ⟨10143654053199, 10143654053200⟩ ⟨96846615095065, 96851842795231⟩, negBoundsE (mulBoundsE ⟨10143654053199, 10143654053200⟩ ⟨-264289376642746, -264287540606902⟩)⟩
  have h2 : Encloses box2 (value 770) := by
    exact endpoint_power_boxE (n := 770) (Nat.succ_pos 769)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig770.1 FixedTrigs.trig770.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11736573522379, -11736345171256⟩, ⟨-3606017820148, -3605884711477⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_257 : Encloses ⟨⟨10990043428423, 10990218931403⟩, ⟨-5327551017229, -5327456094286⟩⟩ (paired 257) := by
  let box1 : Box := ⟨mulBoundsE ⟨10130506083897, 10130506083898⟩ ⟨54897720145732, 54901742466073⟩, negBoundsE (mulBoundsE ⟨10130506083897, 10130506083898⟩ ⟨276068746719724, 276069576576260⟩)⟩
  have h1 : Encloses box1 (value 772) := by
    exact endpoint_power_boxE (n := 772) (Nat.succ_pos 771)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig772.1 FixedTrigs.trig772.2
  let box2 : Box := ⟨mulBoundsE ⟨10123951242652, 10123951242653⟩ ⟨-250622422103565, -250621567540443⟩, negBoundsE (mulBoundsE ⟨10123951242652, 10123951242653⟩ ⟨128127071683336, 128128880420361⟩)⟩
  have h2 : Encloses box2 (value 773) := by
    exact endpoint_power_boxE (n := 773) (Nat.succ_pos 772)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig773.1 FixedTrigs.trig773.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10990043428423, 10990218931403⟩, ⟨-5327551017229, -5327456094286⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_258 : Encloses ⟨⟨-4563279323197, -4563081695070⟩, ⟨11259615648448, 11259879061619⟩⟩ (paired 258) := by
  let box1 : Box := ⟨mulBoundsE ⟨10110879641019, 10110879641020⟩ ⟨144855644098531, 144859776745610⟩, negBoundsE (mulBoundsE ⟨10110879641019, 10110879641020⟩ ⟨-241339857471421, -241337700840364⟩)⟩
  have h1 : Encloses box1 (value 775) := by
    exact endpoint_power_boxE (n := 775) (Nat.succ_pos 774)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig775.1 FixedTrigs.trig775.2
  let box2 : Box := ⟨mulBoundsE ⟨10104362798807, 10104362798808⟩ ⟨272065951716742, 272067321686779⟩, negBoundsE (mulBoundsE ⟨10104362798807, 10104362798808⟩ ⟨72163244818080, 72168424637848⟩)⟩
  have h2 : Encloses box2 (value 776) := by
    exact endpoint_power_boxE (n := 776) (Nat.succ_pos 775)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig776.1 FixedTrigs.trig776.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4563279323197, -4563081695070⟩, ⟨11259615648448, 11259879061619⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_259 : Encloses ⟨⟨-3966421664012, -3966281755453⟩, ⟨-11416422405350, -11416257064880⟩⟩ (paired 259) := by
  let box1 : Box := ⟨mulBoundsE ⟨10091366828415, 10091366828416⟩ ⟨-268203365298264, -268202441164322⟩, negBoundsE (mulBoundsE ⟨10091366828415, 10091366828416⟩ ⟨85411452162766, 85414368028910⟩)⟩
  have h1 : Encloses box1 (value 778) := by
    exact endpoint_power_boxE (n := 778) (Nat.succ_pos 777)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig778.1 FixedTrigs.trig778.2
  let box2 : Box := ⟨mulBoundsE ⟨10084887619510, 10084887619511⟩ ⟨-157673561998342, -157670581798257⟩, negBoundsE (mulBoundsE ⟨10084887619510, 10084887619511⟩ ⟨-233169629567147, -233167932559719⟩)⟩
  have h2 : Encloses box2 (value 779) := by
    exact endpoint_power_boxE (n := 779) (Nat.succ_pos 778)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig779.1 FixedTrigs.trig779.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3966421664012, -3966281755453⟩, ⟨-11416422405350, -11416257064880⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_260 : Encloses ⟨⟨10361946155182, 10362131534908⟩, ⟨6096968989167, 6097091578448⟩⟩ (paired 260) := by
  let box1 : Box := ⟨mulBoundsE ⟨10071966553833, 10071966553834⟩ ⟨259394657834516, 259395836525428⟩, negBoundsE (mulBoundsE ⟨10071966553833, 10071966553834⟩ ⟨109279212532945, 109282158775682⟩)⟩
  have h1 : Encloses box1 (value 781) := by
    exact endpoint_power_boxE (n := 781) (Nat.succ_pos 780)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig781.1 FixedTrigs.trig781.2
  let box2 : Box := ⟨mulBoundsE ⟨10065524617418, 10065524617419⟩ ⟨-30207520653868, -30203516091839⟩, negBoundsE (mulBoundsE ⟨10065524617418, 10065524617419⟩ ⟨279849343120836, 279849823111308⟩)⟩
  have h2 : Encloses box2 (value 782) := by
    exact endpoint_power_boxE (n := 782) (Nat.succ_pos 781)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig782.1 FixedTrigs.trig782.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10361946155182, 10362131534908⟩, ⟨6096968989167, 6097091578448⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_261 : Encloses ⟨⟨-11811446078937, -11811094077889⟩, ⟨1881563802921, 1881801879381⟩⟩ (paired 261) := by
  let box1 : Box := ⟨mulBoundsE ⟨10052677739666, 10052677739667⟩ ⟨-129931743438346, -129924084739032⟩, negBoundsE (mulBoundsE ⟨10052677739666, 10052677739667⟩ ⟨-249695395652273, -249691827528403⟩)⟩
  have h1 : Encloses box1 (value 784) := by
    exact endpoint_power_boxE (n := 784) (Nat.succ_pos 783)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig784.1 FixedTrigs.trig784.2
  let box2 : Box := ⟨mulBoundsE ⟨10046272719748, 10046272719749⟩ ⟨200914561281159, 200916760011995⟩, negBoundsE (mulBoundsE ⟨10046272719748, 10046272719749⟩ ⟨-197133643890756, -197130543898670⟩)⟩
  have h2 : Encloses box2 (value 785) := by
    exact endpoint_power_boxE (n := 785) (Nat.succ_pos 784)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig785.1 FixedTrigs.trig785.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11811446078937, -11811094077889⟩, ⟨1881563802921, 1881801879381⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_262 : Encloses ⟨⟨8001717160014, 8001796242368⟩, ⟨-8805752361137, -8805595809293⟩⟩ (paired 262) := by
  let box1 : Box := ⟨mulBoundsE ⟨10033499322695, 10033499322696⟩ ⟨-55325644448580, -55323888248526⟩, negBoundsE (mulBoundsE ⟨10033499322695, 10033499322696⟩ ⟨275984102787274, 275984493210911⟩)⟩
  have h1 : Encloses box1 (value 787) := by
    exact endpoint_power_boxE (n := 787) (Nat.succ_pos 786)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig787.1 FixedTrigs.trig787.2
  let box2 : Box := ⟨mulBoundsE ⟨10027130868024, 10027130868025⟩ ⟨-279980150173018, -279979687541092⟩, negBoundsE (mulBoundsE ⟨10027130868024, 10027130868025⟩ ⟨28970528933860, 28974532881845⟩)⟩
  have h2 : Encloses box2 (value 788) := by
    exact endpoint_power_boxE (n := 788) (Nat.succ_pos 787)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig788.1 FixedTrigs.trig788.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8001717160014, 8001796242368⟩, ⟨-8805752361137, -8805595809293⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_263 : Encloses ⟨⟨-909524955857, -909367203727⟩, ⟨11801639890427, 11801899299556⟩⟩ (paired 263) := by
  let box1 : Box := ⟨mulBoundsE ⟨10014430253848, 10014430253849⟩ ⟨213485861181065, 213488676746785⟩, negBoundsE (mulBoundsE ⟨10014430253848, 10014430253849⟩ ⟨-183445179533080, -183440904330864⟩)⟩
  have h1 : Encloses box1 (value 790) := by
    exact endpoint_power_boxE (n := 790) (Nat.succ_pos 789)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig790.1 FixedTrigs.trig790.2
  let box2 : Box := ⟨mulBoundsE ⟨10008098017835, 10008098017836⟩ ⟨239199453431801, 239201072819370⟩, negBoundsE (mulBoundsE ⟨10008098017835, 10008098017836⟩ ⟨148360874217609, 148363892120028⟩)⟩
  have h2 : Encloses box2 (value 791) := by
    exact endpoint_power_boxE (n := 791) (Nat.succ_pos 790)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig791.1 FixedTrigs.trig791.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-909524955857, -909367203727⟩, ⟨11801639890427, 11801899299556⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_264 : Encloses ⟨⟨-6348543274285, -6348430954597⟩, ⟨-9918022946803, -9917881797775⟩⟩ (paired 264) := by
  let box1 : Box := ⟨mulBoundsE ⟨9995469497956, 9995469497957⟩ ⟨-280948695017258, -280948466550462⟩, negBoundsE (mulBoundsE ⟨9995469497956, 9995469497957⟩ ⟨17204884167395, 17207756988058⟩)⟩
  have h1 : Encloses box1 (value 793) := by
    exact endpoint_power_boxE (n := 793) (Nat.succ_pos 792)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig793.1 FixedTrigs.trig793.2
  let box2 : Box := ⟨mulBoundsE ⟨9989173138592, 9989173138593⟩ ⟨-102239430495232, -102236494161309⟩, negBoundsE (mulBoundsE ⟨9989173138592, 9989173138593⟩ ⟨-262251502853958, -262250400187400⟩)⟩
  have h2 : Encloses box2 (value 794) := by
    exact endpoint_power_boxE (n := 794) (Nat.succ_pos 793)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig794.1 FixedTrigs.trig794.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6348543274285, -6348430954597⟩, ⟨-9918022946803, -9917881797775⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_265 : Encloses ⟨⟨10924909986561, 10925054549368⟩, ⟨4229939110591, 4230105977009⟩⟩ (paired 265) := by
  let box1 : Box := ⟨mulBoundsE ⟨9976616033517, 9976616033518⟩ ⟨236484974987726, 236487290767954⟩, negBoundsE (mulBoundsE ⟨9976616033517, 9976616033518⟩ ⟨152649362881550, 152653579210678⟩)⟩
  have h1 : Encloses box1 (value 796) := by
    exact endpoint_power_boxE (n := 796) (Nat.succ_pos 795)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig796.1 FixedTrigs.trig796.2
  let box2 : Box := ⟨mulBoundsE ⟨9970355213299, 9970355213300⟩ ⟨-71791482122153, -71789718176776⟩, negBoundsE (mulBoundsE ⟨9970355213299, 9970355213300⟩ ⟨272165645106501, 272166136966961⟩)⟩
  have h2 : Encloses box2 (value 797) := by
    exact endpoint_power_boxE (n := 797) (Nat.succ_pos 796)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig797.1 FixedTrigs.trig797.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10924909986561, 10925054549368⟩, ⟨4229939110591, 4230105977009⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_266 : Encloses ⟨⟨-11297736164513, -11297423253784⟩, ⟨2865308264299, 2865671025466⟩⟩ (paired 266) := by
  let box1 : Box := ⟨mulBoundsE ⟨9957868852467, 9957868852468⟩ ⟨-103732798235674, -103729859863831⟩, negBoundsE (mulBoundsE ⟨9957868852467, 9957868852468⟩ ⟨-261664416031770, -261663297312184⟩)⟩
  have h1 : Encloses box1 (value 799) := by
    exact endpoint_power_boxE (n := 799) (Nat.succ_pos 798)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig799.1 FixedTrigs.trig799.2
  let box2 : Box := ⟨mulBoundsE ⟨9951643238321, 9951643238322⟩ ⟨215744631838609, 215750542080410⟩, negBoundsE (mulBoundsE ⟨9951643238321, 9951643238322⟩ ⟨-180783834196154, -180774693180441⟩)⟩
  have h2 : Encloses box2 (value 800) := by
    exact endpoint_power_boxE (n := 800) (Nat.succ_pos 799)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig800.1 FixedTrigs.trig800.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11297736164513, -11297423253784⟩, ⟨2865308264299, 2865671025466⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_267 : Encloses ⟨⟨7634397534183, 7634511310148⟩, ⟨-8728058998112, -8727932813954⟩⟩ (paired 267) := by
  let box1 : Box := ⟨mulBoundsE ⟨9939226959951, 9939226959952⟩ ⟨-63799914086124, -63797018433554⟩, negBoundsE (mulBoundsE ⟨9939226959951, 9939226959952⟩ ⟨274149095098308, 274149794979946⟩)⟩
  have h1 : Encloses box1 (value 802) := by
    exact endpoint_power_boxE (n := 802) (Nat.succ_pos 801)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig802.1 FixedTrigs.trig802.2
  let box2 : Box := ⟨mulBoundsE ⟨9933036223156, 9933036223157⟩ ⟨-280177870721128, -280177544080005⟩, negBoundsE (mulBoundsE ⟨9933036223156, 9933036223157⟩ ⟨26991427805558, 26994303200269⟩)⟩
  have h2 : Encloses box2 (value 803) := by
    exact endpoint_power_boxE (n := 803) (Nat.succ_pos 802)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig803.1 FixedTrigs.trig803.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7634397534183, 7634511310148⟩, ⟨-8728058998112, -8727932813954⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_268 : Encloses ⟨⟨-1483158118954, -1482981663959⟩, ⟨11440912610219, 11441213320731⟩⟩ (paired 268) := by
  let box1 : Box := ⟨mulBoundsE ⟨9920689374104, 9920689374105⟩ ⟨205936263744215, 205939278438246⟩, negBoundsE (mulBoundsE ⟨9920689374104, 9920689374105⟩ ⟨-191881835310331, -191877458294446⟩)⟩
  have h1 : Encloses box1 (value 805) := by
    exact endpoint_power_boxE (n := 805) (Nat.succ_pos 804)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig805.1 FixedTrigs.trig805.2
  let box2 : Box := ⟨mulBoundsE ⟨9914533190220, 9914533190221⟩ ⟨248169207105557, 248171200121401⟩, negBoundsE (mulBoundsE ⟨9914533190220, 9914533190221⟩ ⟨132812500963471, 132816658442953⟩)⟩
  have h2 : Encloses box2 (value 806) := by
    exact endpoint_power_boxE (n := 806) (Nat.succ_pos 805)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig806.1 FixedTrigs.trig806.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1483158118954, -1482981663959⟩, ⟨11440912610219, 11441213320731⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_269 : Encloses ⟨⟨-4961424074155, -4961327535193⟩, ⟨-10350694341024, -10350481221218⟩⟩ (paired 269) := by
  let box1 : Box := ⟨mulBoundsE ⟨9902255125831, 9902255125832⟩ ⟨-277327592626687, -277326665456268⟩, negBoundsE (mulBoundsE ⟨9902255125831, 9902255125832⟩ ⟨48141231551427, 48146379397968⟩)⟩
  have h1 : Encloses box1 (value 808) := by
    exact endpoint_power_boxE (n := 808) (Nat.succ_pos 807)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig808.1 FixedTrigs.trig808.2
  let box2 : Box := ⟨mulBoundsE ⟨9896133174627, 9896133174628⟩ ⟨-136383556921162, -136381738814755⟩, negBoundsE (mulBoundsE ⟨9896133174627, 9896133174628⟩ ⟨-246227862276742, -246226951557227⟩)⟩
  have h2 : Encloses box2 (value 809) := by
    exact endpoint_power_boxE (n := 809) (Nat.succ_pos 808)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig809.1 FixedTrigs.trig809.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4961424074155, -4961327535193⟩, ⟨-10350694341024, -10350481221218⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_270 : Encloses ⟨⟨9665348388628, 9665553508568⟩, ⟨6082648613508, 6082723006997⟩⟩ (paired 270) := by
  let box1 : Box := ⟨mulBoundsE ⟨9883923258596, 9883923258597⟩ ⟨260068257810691, 260068977057459⟩, negBoundsE (mulBoundsE ⟨9883923258596, 9883923258597⟩ ⟨107667470202907, 107669259066416⟩)⟩
  have h1 : Encloses box1 (value 811) := by
    exact endpoint_power_boxE (n := 811) (Nat.succ_pos 810)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig811.1 FixedTrigs.trig811.2
  let box2 : Box := ⟨mulBoundsE ⟨9877835223982, 9877835223983⟩ ⟨-15196612834500, -15191487506078⟩, negBoundsE (mulBoundsE ⟨9877835223982, 9877835223983⟩ ⟨281064424319256, 281064754241267⟩)⟩
  have h2 : Encloses box2 (value 812) := by
    exact endpoint_power_boxE (n := 812) (Nat.succ_pos 811)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig812.1 FixedTrigs.trig812.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9665348388628, 9665553508568⟩, ⟨6082648613508, 6082723006997⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_271 : Encloses ⟨⟨-11361673516295, -11361419672772⟩, ⟨-150637868863, -150489193423⟩⟩ (paired 271) := by
  let box1 : Box := ⟨mulBoundsE ⟨9865692828213, 9865692828214⟩ ⟨-165276284340915, -165272023571815⟩, negBoundsE (mulBoundsE ⟨9865692828213, 9865692828214⟩ ⟨-227844669507270, -227842139136988⟩)⟩
  have h1 : Encloses box1 (value 814) := by
    exact endpoint_power_boxE (n := 814) (Nat.succ_pos 813)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig814.1 FixedTrigs.trig814.2
  let box2 : Box := ⟨mulBoundsE ⟨9859638398169, 9859638398170⟩ ⟨158974625319717, 158977608711060⟩, negBoundsE (mulBoundsE ⟨9859638398169, 9859638398170⟩ ⟨-232282489092405, -232280776599721⟩)⟩
  have h2 : Encloses box2 (value 815) := by
    exact endpoint_power_boxE (n := 815) (Nat.succ_pos 814)
      (sqrt_from_checked_block FixedSqrtTable.block16_checked (by
        simp only [FixedSqrtTable.block16, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig815.1 FixedTrigs.trig815.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11361673516295, -11361419672772⟩, ⟨-150637868863, -150489193423⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_272 : Encloses ⟨⟨9801777294843, 9801922951789⟩, ⟨-5633492400720, -5633377965500⟩⟩ (paired 272) := by
  let box1 : Box := ⟨mulBoundsE ⟨9847562902642, 9847562902643⟩ ⟨25416026528515, 25418901431056⟩, negBoundsE (mulBoundsE ⟨9847562902642, 9847562902643⟩ ⟨280324861378772, 280325172197007⟩)⟩
  have h1 : Encloses box1 (value 817) := by
    exact endpoint_power_boxE (n := 817) (Nat.succ_pos 816)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig817.1 FixedTrigs.trig817.2
  let box2 : Box := ⟨mulBoundsE ⟨9841541769152, 9841541769153⟩ ⟨-254907397911881, -254906108682884⟩, negBoundsE (mulBoundsE ⟨9841541769152, 9841541769153⟩ ⟨119374855248256, 119377817167100⟩)⟩
  have h2 : Encloses box2 (value 818) := by
    exact endpoint_power_boxE (n := 818) (Nat.succ_pos 817)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig818.1 FixedTrigs.trig818.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9801777294843, 9801922951789⟩, ⟨-5633492400720, -5633377965500⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_273 : Encloses ⟨⟨-5664800852597, -5664611644715⟩, ⟨9718172155405, 9718310900484⟩⟩ (paired 273) := by
  let box1 : Box := ⟨mulBoundsE ⟨9829532561787, 9829532561788⟩ ⟨118161488638157, 118166713411825⟩, negBoundsE (mulBoundsE ⟨9829532561787, 9829532561788⟩ ⟨-255472066394627, -255469839293700⟩)⟩
  have h1 : Encloses box1 (value 820) := by
    exact endpoint_power_boxE (n := 820) (Nat.succ_pos 819)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig820.1 FixedTrigs.trig820.2
  let box2 : Box := ⟨mulBoundsE ⟨9823544420774, 9823544420775⟩ ⟨280547414448957, 280547607882203⟩, negBoundsE (mulBoundsE ⟨9823544420774, 9823544420775⟩ ⟨22830168787830, 22831915805543⟩)⟩
  have h2 : Encloses box2 (value 821) := by
    exact endpoint_power_boxE (n := 821) (Nat.succ_pos 820)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig821.1 FixedTrigs.trig821.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5664800852597, -5664611644715⟩, ⟨9718172155405, 9718310900484⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_274 : Encloses ⟨⟨220387409931, 220531924686⟩, ⟨-11190402583751, -11190149036910⟩⟩ (paired 274) := by
  let box1 : Box := ⟨mulBoundsE ⟨9811600897305, 9811600897306⟩ ⟨-227886982039887, -227885865863359⟩, negBoundsE (mulBoundsE ⟨9811600897305, 9811600897306⟩ ⟨165213902713516, 165215760837456⟩)⟩
  have h1 : Encloses box1 (value 823) := by
    exact endpoint_power_boxE (n := 823) (Nat.succ_pos 822)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig823.1 FixedTrigs.trig823.2
  let box2 : Box := ⟨mulBoundsE ⟨9805645448563, 9805645448564⟩ ⟨-234354729263573, -234351697764215⟩, negBoundsE (mulBoundsE ⟨9805645448563, 9805645448564⟩ ⟨-155908879979520, -155903461068566⟩)⟩
  have h2 : Encloses box2 (value 824) := by
    exact endpoint_power_boxE (n := 824) (Nat.succ_pos 823)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig824.1 FixedTrigs.trig824.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨220387409931, 220531924686⟩, ⟨-11190402583751, -11190149036910⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk10_list_sound : List.Forall₂ Encloses chunkBoxes10 ((List.range' 250 25).map paired) := by
  dsimp only [chunkBoxes10]
  refine List.Forall₂.cons pair_250 ?_
  refine List.Forall₂.cons pair_251 ?_
  refine List.Forall₂.cons pair_252 ?_
  refine List.Forall₂.cons pair_253 ?_
  refine List.Forall₂.cons pair_254 ?_
  refine List.Forall₂.cons pair_255 ?_
  refine List.Forall₂.cons pair_256 ?_
  refine List.Forall₂.cons pair_257 ?_
  refine List.Forall₂.cons pair_258 ?_
  refine List.Forall₂.cons pair_259 ?_
  refine List.Forall₂.cons pair_260 ?_
  refine List.Forall₂.cons pair_261 ?_
  refine List.Forall₂.cons pair_262 ?_
  refine List.Forall₂.cons pair_263 ?_
  refine List.Forall₂.cons pair_264 ?_
  refine List.Forall₂.cons pair_265 ?_
  refine List.Forall₂.cons pair_266 ?_
  refine List.Forall₂.cons pair_267 ?_
  refine List.Forall₂.cons pair_268 ?_
  refine List.Forall₂.cons pair_269 ?_
  refine List.Forall₂.cons pair_270 ?_
  refine List.Forall₂.cons pair_271 ?_
  refine List.Forall₂.cons pair_272 ?_
  refine List.Forall₂.cons pair_273 ?_
  refine List.Forall₂.cons pair_274 ?_
  exact List.Forall₂.nil

theorem chunk10_encloses : Encloses chunkBox10 (blockValue 250 25) := by
  rw [← chunk10_eq]
  exact sum_sound chunk10_list_sound

end F8Direct.FixedEndpoint