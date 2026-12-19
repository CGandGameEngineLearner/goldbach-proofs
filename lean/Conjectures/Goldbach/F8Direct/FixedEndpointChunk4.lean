import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs06
import Conjectures.Goldbach.F8Direct.FixedTrigs07

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes4 : List Box := [
  ⟨⟨-15334095822052, -15333761479163⟩, ⟨-28424558668938, -28424396852086⟩⟩,
  ⟨⟨26562999486157, 26563321807928⟩, ⟨18162639665791, 18163183607890⟩⟩,
  ⟨⟨-31278280688616, -31278202301055⟩, ⟨-7010494645595, -7010110331144⟩⟩,
  ⟨⟨31858218239608, 31858239089948⟩, ⟨-2028794933559, -2028481561914⟩⟩,
  ⟨⟨-30762960591082, -30762891260485⟩, ⟨7996303685867, 7996554400624⟩⟩,
  ⟨⟨29686106567732, 29686219169212⟩, ⟨-10952627708026, -10952311265722⟩⟩,
  ⟨⟨-29444725887203, -29444496431748⟩, ⟨11174859226012, 11175499195386⟩⟩,
  ⟨⟨30086896575576, 30087008315157⟩, ⟨-8777589274000, -8777211083401⟩⟩,
  ⟨⟨-30965666237264, -30965614956777⟩, ⟨3684535012054, 3684904261539⟩⟩,
  ⟨⟨30753574039856, 30753630502604⟩, ⟨4080901312867, 4081334286996⟩⟩,
  ⟨⟨-27572567616218, -27572415485194⟩, ⟨-13857495665835, -13857180473544⟩⟩,
  ⟨⟨19522046652775, 19522372597266⟩, ⟨23681982336837, 23682192351583⟩⟩,
  ⟨⟨-5862954513038, -5862649709799⟩, ⟨-29952639934858, -29952587590748⟩⟩,
  ⟨⟨-11308864258225, -11308430688823⟩, ⟨28162386301431, 28162539863774⟩⟩,
  ⟨⟨25938468120490, 25938724578373⟩, ⟨-15414580655873, -15414071515466⟩⟩,
  ⟨⟨-29439875088393, -29439831266991⟩, ⟨-5749178482415, -5748934881122⟩⟩,
  ⟨⟨16188682407158, 16189056615449⟩, ⟨25039478939841, 25039662247465⟩⟩,
  ⟨⟨8864382341731, 8864866829568⟩, ⟨-28279990426463, -28279886136374⟩⟩,
  ⟨⟨-27988341901142, -27988235529828⟩, ⟨9178985493782, 9179347149029⟩⟩,
  ⟨⟨22304796347726, 22304972523463⟩, ⟨18956670380704, 18956888500903⟩⟩,
  ⟨⟨6489959299318, 6490256609151⟩, ⟨-28355366991929, -28355295886305⟩⟩,
  ⟨⟨-28408096084841, -28407987288722⟩, ⟨5332001265692, 5332417732763⟩⟩,
  ⟨⟨14477330357120, 14477754695714⟩, ⟨24802880608355, 24803051170811⟩⟩,
  ⟨⟨19786776807108, 19787075207893⟩, ⟨-20558446834158, -20558180996334⟩⟩,
  ⟨⟨-24082764205192, -24082509003074⟩, ⟨-14954236255366, -14953987009897⟩⟩
]

def chunkBox4 : Box := ⟨⟨-9928955650911, -9923526859933⟩, ⟨-34062376247782, -34055060815294⟩⟩

private theorem chunk4_eq : sumBoxes chunkBoxes4 = chunkBox4 := by decide

private theorem pair_100 : Encloses ⟨⟨-15334095822052, -15333761479163⟩, ⟨-28424558668938, -28424396852086⟩⟩ (paired 100) := by
  let box1 : Box := ⟨mulBoundsE ⟨16223947939954, 16223947939955⟩ ⟨-111479225249391, -111476333611155⟩, negBoundsE (mulBoundsE ⟨16223947939954, 16223947939955⟩ ⟨258458047502054, 258459227159824⟩)⟩
  have h1 : Encloses box1 (value 301) := by
    exact endpoint_power_boxE (n := 301) (Nat.succ_pos 300)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig301.1 FixedTrigs.trig301.2
  let box2 : Box := ⟨mulBoundsE ⟨16197064826308, 16197064826309⟩ ⟨154811007369520, 154813921191769⟩, negBoundsE (mulBoundsE ⟨16197064826308, 16197064826309⟩ ⟨-235077959132641, -235076328671332⟩)⟩
  have h2 : Encloses box2 (value 302) := by
    exact endpoint_power_boxE (n := 302) (Nat.succ_pos 301)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig302.1 FixedTrigs.trig302.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15334095822052, -15333761479163⟩, ⟨-28424558668938, -28424396852086⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_101 : Encloses ⟨⟨26562999486157, 26563321807928⟩, ⟨18162639665791, 18163183607890⟩⟩ (paired 101) := by
  let box1 : Box := ⟨mulBoundsE ⟨16143697087068, 16143697087069⟩ ⟨220461790361601, 220465928111064⟩, negBoundsE (mulBoundsE ⟨16143697087068, 16143697087069⟩ ⟨-175000015421573, -174993412738616⟩)⟩
  have h1 : Encloses box1 (value 304) := by
    exact endpoint_power_boxE (n := 304) (Nat.succ_pos 303)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig304.1 FixedTrigs.trig304.2
  let box2 : Box := ⟨mulBoundsE ⟨16117210281555, 16117210281556⟩ ⟨-243080232705218, -243078748146925⟩, negBoundsE (mulBoundsE ⟨16117210281555, 16117210281556⟩ ⟨141915870643330, 141918756649906⟩)⟩
  have h2 : Encloses box2 (value 305) := by
    exact endpoint_power_boxE (n := 305) (Nat.succ_pos 304)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig305.1 FixedTrigs.trig305.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨26562999486157, 26563321807928⟩, ⟨18162639665791, 18163183607890⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_102 : Encloses ⟨⟨-31278280688616, -31278202301055⟩, ⟨-7010494645595, -7010110331144⟩⟩ (paired 102) := by
  let box1 : Box := ⟨mulBoundsE ⟨16064625442263, 16064625442264⟩ ⟨-270848356046484, -270847865228994⟩, negBoundsE (mulBoundsE ⟨16064625442263, 16064625442264⟩ ⟨76611597478027, 76613250085919⟩)⟩
  have h1 : Encloses box1 (value 307) := by
    exact endpoint_power_boxE (n := 307) (Nat.succ_pos 306)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig307.1 FixedTrigs.trig307.2
  let box2 : Box := ⟨mulBoundsE ⟨16038525302454, 16038525302455⟩ ⟨277641595690786, 277642479770640⟩, negBoundsE (mulBoundsE ⟨16038525302454, 16038525302455⟩ ⟨-46295755785000, -46290666391054⟩)⟩
  have h2 : Encloses box2 (value 308) := by
    exact endpoint_power_boxE (n := 308) (Nat.succ_pos 307)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig308.1 FixedTrigs.trig308.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-31278280688616, -31278202301055⟩, ⟨-7010494645595, -7010110331144⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_103 : Encloses ⟨⟨31858218239608, 31858239089948⟩, ⟨-2028794933559, -2028481561914⟩⟩ (paired 103) := by
  let box1 : Box := ⟨mulBoundsE ⟨15986704406723, 15986704406724⟩ ⟨281393083162157, 281393231759792⟩, negBoundsE (mulBoundsE ⟨15986704406723, 15986704406724⟩ ⟨6784326466374, 6788211210142⟩)⟩
  have h1 : Encloses box1 (value 310) := by
    exact endpoint_power_boxE (n := 310) (Nat.succ_pos 309)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig310.1 FixedTrigs.trig310.2
  let box2 : Box := ⟨mulBoundsE ⟨15960981615473, 15960981615474⟩ ⟨-279979439570075, -279979220707517⟩, negBoundsE (mulBoundsE ⟨15960981615473, 15960981615474⟩ ⟨-28979037239082, -28977401874397⟩)⟩
  have h2 : Encloses box2 (value 311) := by
    exact endpoint_power_boxE (n := 311) (Nat.succ_pos 310)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig311.1 FixedTrigs.trig311.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨31858218239608, 31858239089948⟩, ⟨-2028794933559, -2028481561914⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_104 : Encloses ⟨⟨-30762960591082, -30762891260485⟩, ⟨7996303685867, 7996554400624⟩⟩ (paired 104) := by
  let box1 : Box := ⟨mulBoundsE ⟨15909906343340, 15909906343341⟩ ⟨-274048354958083, -274047935759290⟩, negBoundsE (mulBoundsE ⟨15909906343340, 15909906343341⟩ ⟨-64233031223258, -64231384692541⟩)⟩
  have h1 : Encloses box1 (value 313) := by
    exact endpoint_power_boxE (n := 313) (Nat.succ_pos 312)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig313.1 FixedTrigs.trig313.2
  let box2 : Box := ⟨mulBoundsE ⟨15884551894810, 15884551894811⟩ ⟨270634459067516, 270635267740850⟩, negBoundsE (mulBoundsE ⟨15884551894810, 15884551894811⟩ ⟨77360953404737, 77363746922656⟩)⟩
  have h2 : Encloses box2 (value 314) := by
    exact endpoint_power_boxE (n := 314) (Nat.succ_pos 313)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig314.1 FixedTrigs.trig314.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-30762960591082, -30762891260485⟩, ⟨7996303685867, 7996554400624⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_105 : Encloses ⟨⟨29686106567732, 29686219169212⟩, ⟨-10952627708026, -10952311265722⟩⟩ (paired 105) := by
  let box1 : Box := ⟨mulBoundsE ⟨15834204535529, 15834204535530⟩ ⟨264938710733429, 264940085744989⟩, negBoundsE (mulBoundsE ⟨15834204535529, 15834204535530⟩ ⟨95052097884455, 95056058410967⟩)⟩
  have h1 : Encloses box1 (value 316) := by
    exact endpoint_power_boxE (n := 316) (Nat.succ_pos 315)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig316.1 FixedTrigs.trig316.2
  let box2 : Box := ⟨mulBoundsE ⟨15809209721943, 15809209721944⟩ ⟨-263189141969484, -263188514342683⟩, negBoundsE (mulBoundsE ⟨15809209721943, 15809209721944⟩ ⟨-99799647519793, -99797980213003⟩)⟩
  have h2 : Encloses box2 (value 317) := by
    exact endpoint_power_boxE (n := 317) (Nat.succ_pos 316)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig317.1 FixedTrigs.trig317.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨29686106567732, 29686219169212⟩, ⟨-10952627708026, -10952311265722⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_106 : Encloses ⟨⟨-29444725887203, -29444496431748⟩, ⟨11174859226012, 11175499195386⟩⟩ (paired 106) := by
  let box1 : Box := ⟨mulBoundsE ⟨15759573148176, 15759573148177⟩ ⟨-262571273033653, -262570199958658⟩, negBoundsE (mulBoundsE ⟨15759573148176, 15759573148177⟩ ⟨-101415298087801, -101412420435153⟩)⟩
  have h1 : Encloses box1 (value 319) := by
    exact endpoint_power_boxE (n := 319) (Nat.succ_pos 318)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig319.1 FixedTrigs.trig319.2
  let box2 : Box := ⟨mulBoundsE ⟨15734929547254, 15734929547255⟩ ⟨263737734709347, 263740764577628⟩, negBoundsE (mulBoundsE ⟨15734929547254, 15734929547255⟩ ⟨98330709251595, 98339275212206⟩)⟩
  have h2 : Encloses box2 (value 320) := by
    exact endpoint_power_boxE (n := 320) (Nat.succ_pos 319)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig320.1 FixedTrigs.trig320.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-29444725887203, -29444496431748⟩, ⟨11174859226012, 11175499195386⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_107 : Encloses ⟨⟨30086896575576, 30087008315157⟩, ⟨-8777589274000, -8777211083401⟩⟩ (paired 107) := by
  let box1 : Box := ⟨mulBoundsE ⟨15685987190600, 15685987190601⟩ ⟨268546896678109, 268548134815124⟩, negBoundsE (mulBoundsE ⟨15685987190600, 15685987190601⟩ ⟨84321153544016, 84325154418294⟩)⟩
  have h1 : Encloses box1 (value 322) := by
    exact endpoint_power_boxE (n := 322) (Nat.succ_pos 321)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig322.1 FixedTrigs.trig322.2
  let box2 : Box := ⟨mulBoundsE ⟨15661686653637, 15661686653638⟩ ⟨-271764941807426, -271764173659406⟩, negBoundsE (mulBoundsE ⟨15661686653637, 15661686653638⟩ ⟨-73296603987239, -73293814151902⟩)⟩
  have h2 : Encloses box2 (value 323) := by
    exact endpoint_power_boxE (n := 323) (Nat.succ_pos 322)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig323.1 FixedTrigs.trig323.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨30086896575576, 30087008315157⟩, ⟨-8777589274000, -8777211083401⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_108 : Encloses ⟨⟨-30965666237264, -30965614956777⟩, ⟨3684535012054, 3684904261539⟩⟩ (paired 108) := by
  let box1 : Box := ⟨mulBoundsE ⟨15613422481389, 15613422481390⟩ ⟨-278182601876795, -278181959474573⟩, negBoundsE (mulBoundsE ⟨15613422481389, 15613422481390⟩ ⟨-42929577477576, -42925678127030⟩)⟩
  have h1 : Encloses box1 (value 325) := by
    exact endpoint_power_boxE (n := 325) (Nat.succ_pos 324)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig325.1 FixedTrigs.trig325.2
  let box2 : Box := ⟨mulBoundsE ⟨15589457121934, 15589457121935⟩ ⟨280489131508038, 280489414011491⟩, negBoundsE (mulBoundsE ⟨15589457121934, 15589457121935⟩ ⟨23534344778054, 23537106406113⟩)⟩
  have h2 : Encloses box2 (value 326) := by
    exact endpoint_power_boxE (n := 326) (Nat.succ_pos 325)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig326.1 FixedTrigs.trig326.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-30965666237264, -30965614956777⟩, ⟨3684535012054, 3684904261539⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_109 : Encloses ⟨⟨30753574039856, 30753630502604⟩, ⟨4080901312867, 4081334286996⟩⟩ (paired 109) := by
  let box1 : Box := ⟨mulBoundsE ⟨15541855615019, 15541855615020⟩ ⟨280500036056841, 280500504744720⟩, negBoundsE (mulBoundsE ⟨15541855615019, 15541855615020⟩ ⟨-23406798484202, -23401782491782⟩)⟩
  have h1 : Encloses box1 (value 328) := by
    exact endpoint_power_boxE (n := 328) (Nat.succ_pos 327)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig328.1 FixedTrigs.trig328.2
  let box2 : Box := ⟨mulBoundsE ⟨15518217798123, 15518217798124⟩ ⟨-276892562065018, -276892007325410⟩, negBoundsE (mulBoundsE ⟨15518217798123, 15518217798124⟩ ⟨50583416703409, 50586246509817⟩)⟩
  have h2 : Encloses box2 (value 329) := by
    exact endpoint_power_boxE (n := 329) (Nat.succ_pos 328)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig329.1 FixedTrigs.trig329.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨30753574039856, 30753630502604⟩, ⟨4080901312867, 4081334286996⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_110 : Encloses ⟨⟨-27572567616218, -27572415485194⟩, ⟨-13857495665835, -13857180473544⟩⟩ (paired 110) := by
  let box1 : Box := ⟨mulBoundsE ⟨15471263930137, 15471263930138⟩ ⟨-258897718839956, -258897026856662⟩, negBoundsE (mulBoundsE ⟨15471263930137, 15471263930138⟩ ⟨110454188551568, 110455864190144⟩)⟩
  have h1 : Encloses box1 (value 331) := by
    exact endpoint_power_boxE (n := 331) (Nat.succ_pos 330)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig331.1 FixedTrigs.trig331.2
  let box2 : Box := ⟨mulBoundsE ⟨15447946262130, 15447946262131⟩ ⟨243105504744738, 243107583676057⟩, negBoundsE (mulBoundsE ⟨15447946262130, 15447946262131⟩ ⟨-141872997555929, -141868932646965⟩)⟩
  have h2 : Encloses box2 (value 332) := by
    exact endpoint_power_boxE (n := 332) (Nat.succ_pos 331)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig332.1 FixedTrigs.trig332.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-27572567616218, -27572415485194⟩, ⟨-13857495665835, -13857180473544⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_111 : Encloses ⟨⟨19522046652775, 19522372597266⟩, ⟨23681982336837, 23682192351583⟩⟩ (paired 111) := by
  let box1 : Box := ⟨mulBoundsE ⟨15401625479408, 15401625479409⟩ ⟨195007495431867, 195010525562194⟩, negBoundsE (mulBoundsE ⟨15401625479408, 15401625479409⟩ ⟨-202978033955296, -202975907498587⟩)⟩
  have h1 : Encloses box1 (value 334) := by
    exact endpoint_power_boxE (n := 334) (Nat.succ_pos 333)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig334.1 FixedTrigs.trig334.2
  let box2 : Box := ⟨mulBoundsE ⟨15378620798189, 15378620798190⟩ ⟨-162015848208802, -162012917108194⟩, negBoundsE (mulBoundsE ⟨15378620798189, 15378620798190⟩ ⟨230171909727059, 230173623990341⟩)⟩
  have h2 : Encloses box2 (value 335) := by
    exact endpoint_power_boxE (n := 335) (Nat.succ_pos 334)
      (sqrt_from_checked_block FixedSqrtTable.block6_checked (by
        simp only [FixedSqrtTable.block6, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig335.1 FixedTrigs.trig335.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨19522046652775, 19522372597266⟩, ⟨23681982336837, 23682192351583⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_112 : Encloses ⟨⟨-5862954513038, -5862649709799⟩, ⟨-29952639934858, -29952587590748⟩⟩ (paired 112) := by
  let box1 : Box := ⟨mulBoundsE ⟨15332919000856, 15332919000857⟩ ⟨-78474758759300, -78473105134626⟩, negBoundsE (mulBoundsE ⟨15332919000856, 15332919000857⟩ ⟨270314389021218, 270314890683818⟩)⟩
  have h1 : Encloses box1 (value 337) := by
    exact endpoint_power_boxE (n := 337) (Nat.succ_pos 336)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig337.1 FixedTrigs.trig337.2
  let box2 : Box := ⟨mulBoundsE ⟨15310220366648, 15310220366649⟩ ⟨29194055673259, 29198003336276⟩, negBoundsE (mulBoundsE ⟨15310220366648, 15310220366649⟩ ⟨-279956930851415, -279956470923096⟩)⟩
  have h2 : Encloses box2 (value 338) := by
    exact endpoint_power_boxE (n := 338) (Nat.succ_pos 337)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig338.1 FixedTrigs.trig338.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5862954513038, -5862649709799⟩, ⟨-29952639934858, -29952587590748⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_113 : Encloses ⟨⟨-11308864258225, -11308430688823⟩, ⟨28162386301431, 28162539863774⟩⟩ (paired 113) := by
  let box1 : Box := ⟨mulBoundsE ⟨15265123890584, 15265123890585⟩ ⟨-77668307869657, -77663232819602⟩, negBoundsE (mulBoundsE ⟨15265123890584, 15265123890585⟩ ⟨-270548665755179, -270547224546513⟩)⟩
  have h1 : Encloses box1 (value 340) := by
    exact endpoint_power_boxE (n := 340) (Nat.succ_pos 339)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig340.1 FixedTrigs.trig340.2
  let box2 : Box := ⟨mulBoundsE ⟨15242724577138, 15242724577139⟩ ⟨131046217093778, 131049140958764⟩, negBoundsE (mulBoundsE ⟨15242724577138, 15242724577139⟩ ⟨249107048293133, 249108440677211⟩)⟩
  have h2 : Encloses box2 (value 341) := by
    exact endpoint_power_boxE (n := 341) (Nat.succ_pos 340)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig341.1 FixedTrigs.trig341.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-11308864258225, -11308430688823⟩, ⟨28162386301431, 28162539863774⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_114 : Encloses ⟨⟨25938468120490, 25938724578373⟩, ⟨-15414580655873, -15414071515466⟩⟩ (paired 114) := by
  let box1 : Box := ⟨mulBoundsE ⟨15198220176818, 15198220176819⟩ ⟨223855288525765, 223857875968025⟩, negBoundsE (mulBoundsE ⟨15198220176818, 15198220176819⟩ ⟨170633154212410, 170637375386318⟩)⟩
  have h1 : Encloses box1 (value 343) := by
    exact endpoint_power_boxE (n := 343) (Nat.succ_pos 342)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig343.1 FixedTrigs.trig343.2
  let box2 : Box := ⟨mulBoundsE ⟨15176113663041, 15176113663042⟩ ⟨-256907710095698, -256905544721931⟩, negBoundsE (mulBoundsE ⟨15176113663041, 15176113663042⟩ ⟨-115011943660590, -115006727835588⟩)⟩
  have h2 : Encloses box2 (value 344) := by
    exact endpoint_power_boxE (n := 344) (Nat.succ_pos 343)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig344.1 FixedTrigs.trig344.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨25938468120490, 25938724578373⟩, ⟨-15414580655873, -15414071515466⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_115 : Encloses ⟨⟨-29439875088393, -29439831266991⟩, ⟨-5749178482415, -5748934881122⟩⟩ (paired 115) := by
  let box1 : Box := ⟨mulBoundsE ⟨15132188495189, 15132188495190⟩ ⟨-280877883752695, -280877647734397⟩, negBoundsE (mulBoundsE ⟨15132188495189, 15132188495190⟩ ⟨18324617485830, 18327434204694⟩)⟩
  have h1 : Encloses box1 (value 346) := by
    exact endpoint_power_boxE (n := 346) (Nat.succ_pos 345)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig346.1 FixedTrigs.trig346.2
  let box2 : Box := ⟨mulBoundsE ⟨15110368457169, 15110368457170⟩ ⟨267120045555547, 267120625498637⟩, negBoundsE (mulBoundsE ⟨15110368457169, 15110368457170⟩ ⟨-88741429054170, -88739712051232⟩)⟩
  have h2 : Encloses box2 (value 347) := by
    exact endpoint_power_boxE (n := 347) (Nat.succ_pos 346)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig347.1 FixedTrigs.trig347.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-29439875088393, -29439831266991⟩, ⟨-5749178482415, -5748934881122⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_116 : Encloses ⟨⟨16188682407158, 16189056615449⟩, ⟨25039478939841, 25039662247465⟩⟩ (paired 116) := by
  let box1 : Box := ⟨mulBoundsE ⟨15067010065188, 15067010065189⟩ ⟨184328962193036, 184330793354835⟩, negBoundsE (mulBoundsE ⟨15067010065188, 15067010065189⟩ ⟨-212722636286869, -212721413475352⟩)⟩
  have h1 : Encloses box1 (value 349) := by
    exact endpoint_power_boxE (n := 349) (Nat.succ_pos 348)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig349.1 FixedTrigs.trig349.2
  let box2 : Box := ⟨mulBoundsE ⟨15045470368592, 15045470368593⟩ ⟨-118274827666000, -118269660653344⟩, negBoundsE (mulBoundsE ⟨15045470368592, 15045470368593⟩ ⟨255419802729930, 255422007539352⟩)⟩
  have h2 : Encloses box2 (value 350) := by
    exact endpoint_power_boxE (n := 350) (Nat.succ_pos 349)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig350.1 FixedTrigs.trig350.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨16188682407158, 16189056615449⟩, ⟨25039478939841, 25039662247465⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_117 : Encloses ⟨⟨8864382341731, 8864866829568⟩, ⟨-28279990426463, -28279886136374⟩⟩ (paired 117) := by
  let box1 : Box := ⟨mulBoundsE ⟨15002666667722, 15002666667723⟩ ⟨42480268079211, 42487614260635⟩, negBoundsE (mulBoundsE ⟨15002666667722, 15002666667723⟩ ⟨278249807588089, 278250964177601⟩)⟩
  have h1 : Encloses box1 (value 352) := by
    exact endpoint_power_boxE (n := 352) (Nat.succ_pos 351)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig352.1 FixedTrigs.trig352.2
  let box2 : Box := ⟨mulBoundsE ⟨14981401360552, 14981401360553⟩ ⟨-124007803103642, -124006057012611⟩, negBoundsE (mulBoundsE ⟨14981401360552, 14981401360553⟩ ⟨-252686854188720, -252686052987153⟩)⟩
  have h2 : Encloses box2 (value 353) := by
    exact endpoint_power_boxE (n := 353) (Nat.succ_pos 352)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig353.1 FixedTrigs.trig353.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8864382341731, 8864866829568⟩, ⟨-28279990426463, -28279886136374⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_118 : Encloses ⟨⟨-27988341901142, -27988235529828⟩, ⟨9178985493782, 9179347149029⟩⟩ (paired 118) := by
  let box1 : Box := ⟨mulBoundsE ⟨14939140623723, 14939140623724⟩ ⟨-249521833444550, -249520476884511⟩, negBoundsE (mulBoundsE ⟨14939140623723, 14939140623724⟩ ⟨-130260234603912, -130257370669441⟩)⟩
  have h1 : Encloses box1 (value 355) := by
    exact endpoint_power_boxE (n := 355) (Nat.succ_pos 354)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig355.1 FixedTrigs.trig355.2
  let box2 : Box := ⟨mulBoundsE ⟨14918143929406, 14918143929407⟩ ⟨278209304783136, 278209953323658⟩, negBoundsE (mulBoundsE ⟨14918143929406, 14918143929407⟩ ⟨42748049180956, 42752004913116⟩)⟩
  have h2 : Encloses box2 (value 356) := by
    exact endpoint_power_boxE (n := 356) (Nat.succ_pos 355)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig356.1 FixedTrigs.trig356.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-27988341901142, -27988235529828⟩, ⟨9178985493782, 9179347149029⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_119 : Encloses ⟨⟨22304796347726, 22304972523463⟩, ⟨18956670380704, 18956888500903⟩⟩ (paired 119) := by
  let box1 : Box := ⟨mulBoundsE ⟨14876414773738, 14876414773739⟩ ⟨243076531307583, 243078045662453⟩, negBoundsE (mulBoundsE ⟨14876414773738, 14876414773739⟩ ⟨-141922557600039, -141919612636863⟩)⟩
  have h1 : Encloses box1 (value 358) := by
    exact endpoint_power_boxE (n := 358) (Nat.succ_pos 357)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig358.1 FixedTrigs.trig358.2
  let box2 : Box := ⟨mulBoundsE ⟨14855681084535, 14855681084536⟩ ⟨-179201598146855, -179199776561621⟩, negBoundsE (mulBoundsE ⟨14855681084535, 14855681084536⟩ ⟨217059945852165, 217061129566539⟩)⟩
  have h2 : Encloses box2 (value 359) := by
    exact endpoint_power_boxE (n := 359) (Nat.succ_pos 358)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig359.1 FixedTrigs.trig359.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨22304796347726, 22304972523463⟩, ⟨18956670380704, 18956888500903⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_120 : Encloses ⟨⟨6489959299318, 6490256609151⟩, ⟨-28355366991929, -28355295886305⟩⟩ (paired 120) := by
  let box1 : Box := ⟨mulBoundsE ⟨14814472458455, 14814472458456⟩ ⟨10543255987152, 10546015092407⟩, negBoundsE (mulBoundsE ⟨14814472458455, 14814472458456⟩ ⟨281277316645203, 281277474193072⟩)⟩
  have h1 : Encloses box1 (value 361) := by
    exact endpoint_power_boxE (n := 361) (Nat.succ_pos 360)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig361.1 FixedTrigs.trig361.2
  let box2 : Box := ⟨mulBoundsE ⟨14793996329169, 14793996329170⟩ ⟨-112924942023932, -112922048242688⟩, negBoundsE (mulBoundsE ⟨14793996329169, 14793996329170⟩ ⟨-257830864912199, -257829669801438⟩)⟩
  have h2 : Encloses box2 (value 362) := by
    exact endpoint_power_boxE (n := 362) (Nat.succ_pos 361)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig362.1 FixedTrigs.trig362.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6489959299318, 6490256609151⟩, ⟨-28355366991929, -28355295886305⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_121 : Encloses ⟨⟨-28408096084841, -28407987288722⟩, ⟨5332001265692, 5332417732763⟩⟩ (paired 121) := by
  let box1 : Box := ⟨mulBoundsE ⟨14753297500121, 14753297500122⟩ ⟨-260928938981129, -260926956335229⟩, negBoundsE (mulBoundsE ⟨14753297500121, 14753297500122⟩ ⟨-105571381762186, -105566190852300⟩)⟩
  have h1 : Encloses box1 (value 364) := by
    exact endpoint_power_boxE (n := 364) (Nat.succ_pos 363)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig364.1 FixedTrigs.trig364.2
  let box2 : Box := ⟨mulBoundsE ⟨14733073642088, 14733073642089⟩ ⟨281448708437162, 281448801616555⟩, negBoundsE (mulBoundsE ⟨14733073642088, 14733073642089⟩ ⟨-3843358751326, -3840600194539⟩)⟩
  have h2 : Encloses box2 (value 365) := by
    exact endpoint_power_boxE (n := 365) (Nat.succ_pos 364)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig365.1 FixedTrigs.trig365.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-28408096084841, -28407987288722⟩, ⟨5332001265692, 5332417732763⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_122 : Encloses ⟨⟨14477330357120, 14477754695714⟩, ⟨24802880608355, 24803051170811⟩⟩ (paired 122) := by
  let box1 : Box := ⟨mulBoundsE ⟨14692874184787, 14692874184788⟩ ⟨189473012778477, 189474854119868⟩, negBoundsE (mulBoundsE ⟨14692874184787, 14692874184788⟩ ⟨-208153922792508, -208152659921256⟩)⟩
  have h1 : Encloses box1 (value 367) := by
    exact endpoint_power_boxE (n := 367) (Nat.succ_pos 366)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig367.1 FixedTrigs.trig367.2
  let box2 : Box := ⟨mulBoundsE ⟨14672897460137, 14672897460138⟩ ⟨-87998670783449, -87992374406220⟩, negBoundsE (mulBoundsE ⟨14672897460137, 14672897460138⟩ ⟨267365693026934, 267367700391450⟩)⟩
  have h2 : Encloses box2 (value 368) := by
    exact endpoint_power_boxE (n := 368) (Nat.succ_pos 367)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig368.1 FixedTrigs.trig368.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨14477330357120, 14477754695714⟩, ⟨24802880608355, 24803051170811⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_123 : Encloses ⟨⟨19786776807108, 19787075207893⟩, ⟨-20558446834158, -20558180996334⟩⟩ (paired 123) := by
  let box1 : Box := ⟨mulBoundsE ⟨14633187245349, 14633187245350⟩ ⟨145959337336015, 145963414169226⟩, negBoundsE (mulBoundsE ⟨14633187245349, 14633187245350⟩ ⟨240671816898927, 240673960640240⟩)⟩
  have h1 : Encloses box1 (value 370) := by
    exact endpoint_power_boxE (n := 370) (Nat.succ_pos 369)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig370.1 FixedTrigs.trig370.2
  let box2 : Box := ⟨mulBoundsE ⟨14613452661528, 14613452661529⟩ ⟨-234965455620478, -234963790354235⟩, negBoundsE (mulBoundsE ⟨14613452661528, 14613452661529⟩ ⟨-154984675092243, -154981701330517⟩)⟩
  have h2 : Encloses box2 (value 371) := by
    exact endpoint_power_boxE (n := 371) (Nat.succ_pos 370)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig371.1 FixedTrigs.trig371.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨19786776807108, 19787075207893⟩, ⟨-20558446834158, -20558180996334⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_124 : Encloses ⟨⟨-24082764205192, -24082509003074⟩, ⟨-14954236255366, -14953987009897⟩⟩ (paired 124) := by
  let box1 : Box := ⟨mulBoundsE ⟨14574221845350, 14574221845351⟩ ⟨-266853974002758, -266853389175888⟩, negBoundsE (mulBoundsE ⟨14574221845350, 14574221845351⟩ ⟨89538379205347, 89540096736309⟩)⟩
  have h1 : Encloses box1 (value 373) := by
    exact endpoint_power_boxE (n := 373) (Nat.succ_pos 372)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig373.1 FixedTrigs.trig373.2
  let box2 : Box := ⟨mulBoundsE ⟨14554724549871, 14554724549872⟩ ⟨198522696657111, 198527046420804⟩, negBoundsE (mulBoundsE ⟨14554724549871, 14554724549872⟩ ⟨-199541122050344, -199538021704196⟩)⟩
  have h2 : Encloses box2 (value 374) := by
    exact endpoint_power_boxE (n := 374) (Nat.succ_pos 373)
      (sqrt_from_checked_block FixedSqrtTable.block7_checked (by
        simp only [FixedSqrtTable.block7, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig374.1 FixedTrigs.trig374.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-24082764205192, -24082509003074⟩, ⟨-14954236255366, -14953987009897⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk4_list_sound : List.Forall₂ Encloses chunkBoxes4 ((List.range' 100 25).map paired) := by
  dsimp only [chunkBoxes4]
  refine List.Forall₂.cons pair_100 ?_
  refine List.Forall₂.cons pair_101 ?_
  refine List.Forall₂.cons pair_102 ?_
  refine List.Forall₂.cons pair_103 ?_
  refine List.Forall₂.cons pair_104 ?_
  refine List.Forall₂.cons pair_105 ?_
  refine List.Forall₂.cons pair_106 ?_
  refine List.Forall₂.cons pair_107 ?_
  refine List.Forall₂.cons pair_108 ?_
  refine List.Forall₂.cons pair_109 ?_
  refine List.Forall₂.cons pair_110 ?_
  refine List.Forall₂.cons pair_111 ?_
  refine List.Forall₂.cons pair_112 ?_
  refine List.Forall₂.cons pair_113 ?_
  refine List.Forall₂.cons pair_114 ?_
  refine List.Forall₂.cons pair_115 ?_
  refine List.Forall₂.cons pair_116 ?_
  refine List.Forall₂.cons pair_117 ?_
  refine List.Forall₂.cons pair_118 ?_
  refine List.Forall₂.cons pair_119 ?_
  refine List.Forall₂.cons pair_120 ?_
  refine List.Forall₂.cons pair_121 ?_
  refine List.Forall₂.cons pair_122 ?_
  refine List.Forall₂.cons pair_123 ?_
  refine List.Forall₂.cons pair_124 ?_
  exact List.Forall₂.nil

theorem chunk4_encloses : Encloses chunkBox4 (blockValue 100 25) := by
  rw [← chunk4_eq]
  exact sum_sound chunk4_list_sound

end F8Direct.FixedEndpoint