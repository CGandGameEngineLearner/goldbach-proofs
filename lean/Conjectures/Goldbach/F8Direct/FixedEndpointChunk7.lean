import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs10
import Conjectures.Goldbach.F8Direct.FixedTrigs11
import Conjectures.Goldbach.F8Direct.FixedTrigs12

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes7 : List Box := [
  ⟨⟨18778184637436, 18778350560992⟩, ⟨-6741557231329, -6741357789415⟩⟩,
  ⟨⟨19168856603443, 19169089044540⟩, ⟨5030987427947, 5031233539043⟩⟩,
  ⟨⟨12388671477048, 12388852067406⟩, ⟨15298729102547, 15298959430021⟩⟩,
  ⟨⟨302755386282, 303118783101⟩, ⟨19552407867875, 19552625208512⟩⟩,
  ⟨⟨-12230680223117, -12230514476070⟩, ⟨15091054859212, 15091235834489⟩⟩,
  ⟨⟨-19043383516769, -19043243948773⟩, ⟨3114307352065, 3114488896858⟩⟩,
  ⟨⟨-15861828046752, -15861685583919⟩, ⟨-10763420070554, -10763065707691⟩⟩,
  ⟨⟨-3520529735123, -3520301929603⟩, ⟨-18714297701594, -18714138436106⟩⟩,
  ⟨⟨11186781941134, 11187032746508⟩, ⟨-15255123166012, -15254993075630⟩⟩,
  ⟨⟨18717678496320, 18717839910187⟩, ⟨-1683064074383, -1682806630158⟩⟩,
  ⟨⟨13166314953557, 13166408169864⟩, ⟨13237365410302, 13237542898377⟩⟩,
  ⟨⟨-2296471547925, -2296105307928⟩, ⟨18405746709698, 18406155329246⟩⟩,
  ⟨⟨-16073053669084, -16072917993130⟩, ⟨9013869439314, 9013987330502⟩⟩,
  ⟨⟨-16462661451166, -16462510067562⟩, ⟨-8011621817896, -8011450011000⟩⟩,
  ⟨⟨-2281007028237, -2280771468513⟩, ⟨-18046670477705, -18046396283744⟩⟩,
  ⟨⟨14092453212715, 14092530880358⟩, ⟨-11315037459956, -11314807313910⟩⟩,
  ⟨⟨16734413569822, 16734640411907⟩, ⟨6510928565620, 6511179165701⟩⟩,
  ⟨⟨2222579562449, 2222805465414⟩, ⟨17702332196930, 17702505057737⟩⟩,
  ⟨⟨-14692089316448, -14691860836719⟩, ⟨9919785333540, 9919960421393⟩⟩,
  ⟨⟨-15156286643043, -15156050204114⟩, ⟨-8975268482506, -8975079887216⟩⟩,
  ⟨⟨2074591898166, 2074766892011⟩, ⟨-17378974682298, -17378828154205⟩⟩,
  ⟨⟨16757219256654, 16757416297042⟩, ⟨-4653199484850, -4652963743605⟩⟩,
  ⟨⟨10245597229510, 10245721862363⟩, ⟨13916537836282, 13916802720880⟩⟩,
  ⟨⟨-9668688840628, -9668486135535⟩, ⟨14191913581273, 14192099991234⟩⟩,
  ⟨⟨-16374896596425, -16374749401838⟩, ⟨-4802728555948, -4802520640536⟩⟩
]

def chunkBox7 : Box := ⟨⟨12174521609819, 12179375737989⟩, ⟨34645002477574, 34650368150777⟩⟩

private theorem chunk7_eq : sumBoxes chunkBoxes7 = chunkBox7 := by decide

private theorem pair_175 : Encloses ⟨⟨18778184637436, 18778350560992⟩, ⟨-6741557231329, -6741357789415⟩⟩ (paired 175) := by
  let box1 : Box := ⟨mulBoundsE ⟨12272892206279, 12272892206280⟩ ⟨160168316375924, 160171302719007⟩, negBoundsE (mulBoundsE ⟨12272892206279, 12272892206280⟩ ⟨231459273313405, 231461000029265⟩)⟩
  have h1 : Encloses box1 (value 526) := by
    exact endpoint_power_boxE (n := 526) (Nat.succ_pos 525)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig526.1 FixedTrigs.trig526.2
  let box2 : Box := ⟨mulBoundsE ⟨12261242567008, 12261242567009⟩ ⟨-270761355210631, -270760535370298⟩, negBoundsE (mulBoundsE ⟨12261242567008, 12261242567009⟩ ⟨76918487949418, 76921338077321⟩)⟩
  have h2 : Encloses box2 (value 527) := by
    exact endpoint_power_boxE (n := 527) (Nat.succ_pos 526)
      (sqrt_from_checked_block FixedSqrtTable.block10_checked (by
        simp only [FixedSqrtTable.block10, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig527.1 FixedTrigs.trig527.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨18778184637436, 18778350560992⟩, ⟨-6741557231329, -6741357789415⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_176 : Encloses ⟨⟨19168856603443, 19169089044540⟩, ⟨5030987427947, 5031233539043⟩⟩ (paired 176) := by
  let box1 : Box := ⟨mulBoundsE ⟨12238042465680, 12238042465681⟩ ⟨262477608530196, 262478704923299⟩, negBoundsE (mulBoundsE ⟨12238042465680, 12238042465681⟩ ⟨101651765107782, 101654700659992⟩)⟩
  have h1 : Encloses box1 (value 529) := by
    exact endpoint_power_boxE (n := 529) (Nat.succ_pos 528)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig529.1 FixedTrigs.trig529.2
  let box2 : Box := ⟨mulBoundsE ⟨12226491691549, 12226491691550⟩ ⟨-178578893297470, -178574639530567⟩, negBoundsE (mulBoundsE ⟨12226491691549, 12226491691550⟩ ⟨217572765739905, 217575493317237⟩)⟩
  have h2 : Encloses box2 (value 530) := by
    exact endpoint_power_boxE (n := 530) (Nat.succ_pos 529)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig530.1 FixedTrigs.trig530.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨19168856603443, 19169089044540⟩, ⟨5030987427947, 5031233539043⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_177 : Encloses ⟨⟨12388671477048, 12388852067406⟩, ⟨15298729102547, 15298959430021⟩⟩ (paired 177) := by
  let box1 : Box := ⟨mulBoundsE ⟨12203487923868, 12203487923869⟩ ⟨272112617174875, 272113969305922⟩, negBoundsE (mulBoundsE ⟨12203487923868, 12203487923869⟩ ⟨-71992269947301, -71987147334323⟩)⟩
  have h1 : Encloses box1 (value 532) := by
    exact endpoint_power_boxE (n := 532) (Nat.succ_pos 531)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig532.1 FixedTrigs.trig532.2
  let box2 : Box := ⟨mulBoundsE ⟨12192034624373, 12192034624374⟩ ⟨-13649264780706, -13646448929880⟩, negBoundsE (mulBoundsE ⟨12192034624373, 12192034624374⟩ ⟨281143815636957, 281144005734349⟩)⟩
  have h2 : Encloses box2 (value 533) := by
    exact endpoint_power_boxE (n := 533) (Nat.succ_pos 532)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig533.1 FixedTrigs.trig533.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨12388671477048, 12388852067406⟩, ⟨15298729102547, 15298959430021⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_178 : Encloses ⟨⟨302755386282, 303118783101⟩, ⟨19552407867875, 19552625208512⟩⟩ (paired 178) := by
  let box1 : Box := ⟨mulBoundsE ⟨12169224436715, 12169224436716⟩ ⟨170843938864230, 170846953416989⟩, negBoundsE (mulBoundsE ⟨12169224436715, 12169224436716⟩ ⟨-223697143063459, -223695286687887⟩)⟩
  have h1 : Encloses box1 (value 535) := by
    exact endpoint_power_boxE (n := 535) (Nat.succ_pos 534)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig535.1 FixedTrigs.trig535.2
  let box2 : Box := ⟨mulBoundsE ⟨12157867248579, 12157867248580⟩ ⟨163988841733738, 163994237609489⟩, negBoundsE (mulBoundsE ⟨12157867248579, 12157867248580⟩ ⟨228766718968141, 228769892657885⟩)⟩
  have h2 : Encloses box2 (value 536) := by
    exact endpoint_power_boxE (n := 536) (Nat.succ_pos 535)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig536.1 FixedTrigs.trig536.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨302755386282, 303118783101⟩, ⟨19552407867875, 19552625208512⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_179 : Encloses ⟨⟨-12230680223117, -12230514476070⟩, ⟨15091054859212, 15091235834489⟩⟩ (paired 179) := by
  let box1 : Box := ⟨mulBoundsE ⟨12135247941083, 12135247941084⟩ ⟨-11014405711034, -11011590241823⟩, negBoundsE (mulBoundsE ⟨12135247941083, 12135247941084⟩ ⟨-281259528878499, -281259364627969⟩)⟩
  have h1 : Encloses box1 (value 538) := by
    exact endpoint_power_boxE (n := 538) (Nat.succ_pos 537)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig538.1 FixedTrigs.trig538.2
  let box2 : Box := ⟨mulBoundsE ⟨12123985527574, 12123985527575⟩ ⟨272926373260314, 272927403221007⟩, negBoundsE (mulBoundsE ⟨12123985527574, 12123985527575⟩ ⟨68838929873843, 68842967060292⟩)⟩
  have h2 : Encloses box2 (value 539) := by
    exact endpoint_power_boxE (n := 539) (Nat.succ_pos 538)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig539.1 FixedTrigs.trig539.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-12230680223117, -12230514476070⟩, ⟨15091054859212, 15091235834489⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_180 : Encloses ⟨⟨-19043383516769, -19043243948773⟩, ⟨3114307352065, 3114488896858⟩⟩ (paired 180) := by
  let box1 : Box := ⟨mulBoundsE ⟨12101554452806, 12101554452807⟩ ⟨-194241800422582, -194239949091010⟩, negBoundsE (mulBoundsE ⟨12101554452806, 12101554452807⟩ ⟨-203712818164536, -203711517337896⟩)⟩
  have h1 : Encloses box1 (value 541) := by
    exact endpoint_power_boxE (n := 541) (Nat.succ_pos 540)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig541.1 FixedTrigs.trig541.2
  let box2 : Box := ⟨mulBoundsE ⟨12090385503077, 12090385503078⟩ ⟨248924347811360, 248925744037130⟩, negBoundsE (mulBoundsE ⟨12090385503077, 12090385503078⟩ ⟨-131395845891863, -131392921395283⟩)⟩
  have h2 : Encloses box2 (value 542) := by
    exact endpoint_power_boxE (n := 542) (Nat.succ_pos 541)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig542.1 FixedTrigs.trig542.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-19043383516769, -19043243948773⟩, ⟨3114307352065, 3114488896858⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_181 : Encloses ⟨⟨-15861828046752, -15861685583919⟩, ⟨-10763420070554, -10763065707691⟩⟩ (paired 181) := by
  let box1 : Box := ⟨mulBoundsE ⟨12068140064724, 12068140064725⟩ ⟨-281034342557435, -281033879757974⟩, negBoundsE (mulBoundsE ⟨12068140064724, 12068140064725⟩ ⟨-15751386848362, -15744064690324⟩)⟩
  have h1 : Encloses box1 (value 544) := by
    exact endpoint_power_boxE (n := 544) (Nat.succ_pos 543)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig544.1 FixedTrigs.trig544.2
  let box2 : Box := ⟨mulBoundsE ⟨12057063293170, 12057063293171⟩ ⟨89002714042427, 89005576646058⟩, negBoundsE (mulBoundsE ⟨12057063293170, 12057063293171⟩ ⟨-267033100289047, -267032156489673⟩)⟩
  have h2 : Encloses box2 (value 545) := by
    exact endpoint_power_boxE (n := 545) (Nat.succ_pos 544)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig545.1 FixedTrigs.trig545.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15861828046752, -15861685583919⟩, ⟨-10763420070554, -10763065707691⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_182 : Encloses ⟨⟨-3520529735123, -3520301929603⟩, ⟨-18714297701594, -18714138436106⟩⟩ (paired 182) := by
  let box1 : Box := ⟨mulBoundsE ⟨12035000944781, 12035000944782⟩ ⟨-210188477828941, -210187232663796⟩, negBoundsE (mulBoundsE ⟨12035000944781, 12035000944782⟩ ⟨187213475952188, 187215312748399⟩)⟩
  have h1 : Encloses box1 (value 547) := by
    exact endpoint_power_boxE (n := 547) (Nat.succ_pos 546)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig547.1 FixedTrigs.trig547.2
  let box2 : Box := ⟨mulBoundsE ⟨12024015090419, 12024015090420⟩ ⟨-127971116841491, -127967030353864⟩, negBoundsE (mulBoundsE ⟨12024015090419, 12024015090420⟩ ⟨-250704113496093, -250702223661130⟩)⟩
  have h2 : Encloses box2 (value 548) := by
    exact endpoint_power_boxE (n := 548) (Nat.succ_pos 547)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig548.1 FixedTrigs.trig548.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3520529735123, -3520301929603⟩, ⟨-18714297701594, -18714138436106⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_183 : Encloses ⟨⟨11186781941134, 11187032746508⟩, ⟨-15255123166012, -15254993075630⟩⟩ (paired 183) := by
  let box1 : Box := ⟨mulBoundsE ⟨12002133334178, 12002133334179⟩ ⟨-8286136588768, -8281069292303⟩, negBoundsE (mulBoundsE ⟨12002133334178, 12002133334179⟩ ⟨281352958222210, 281353161987321⟩)⟩
  have h1 : Encloses box1 (value 550) := by
    exact endpoint_power_boxE (n := 550) (Nat.succ_pos 549)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig550.1 FixedTrigs.trig550.2
  let box2 : Box := ⟨mulBoundsE ⟨11991237160044, 11991237160045⟩ ⟨-270886167642762, -270885352291704⟩, negBoundsE (mulBoundsE ⟨11991237160044, 11991237160045⟩ ⟨-76480621762892, -76477772051081⟩)⟩
  have h2 : Encloses box2 (value 551) := by
    exact endpoint_power_boxE (n := 551) (Nat.succ_pos 550)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig551.1 FixedTrigs.trig551.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨11186781941134, 11187032746508⟩, ⟨-15255123166012, -15254993075630⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_184 : Encloses ⟨⟨18717678496320, 18717839910187⟩, ⟨-1683064074383, -1682806630158⟩⟩ (paired 184) := by
  let box1 : Box := ⟨mulBoundsE ⟨11969533545583, 11969533545584⟩ ⟨204647836156088, 204649981877224⟩, negBoundsE (mulBoundsE ⟨11969533545583, 11969533545584⟩ ⟨193252146956890, 193255232664134⟩)⟩
  have h1 : Encloses box1 (value 553) := by
    exact endpoint_power_boxE (n := 553) (Nat.succ_pos 552)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig553.1 FixedTrigs.trig553.2
  let box2 : Box := ⟨mulBoundsE ⟨11958725838146, 11958725838147⟩ ⟨-235730693032381, -235729041461605⟩, negBoundsE (mulBoundsE ⟨11958725838146, 11958725838147⟩ ⟨153815263765499, 153818234786851⟩)⟩
  have h2 : Encloses box2 (value 554) := by
    exact endpoint_power_boxE (n := 554) (Nat.succ_pos 553)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig554.1 FixedTrigs.trig554.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨18717678496320, 18717839910187⟩, ⟨-1683064074383, -1682806630158⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_185 : Encloses ⟨⟨13166314953557, 13166408169864⟩, ⟨13237365410302, 13237542898377⟩⟩ (paired 185) := by
  let box1 : Box := ⟨mulBoundsE ⟨11937197961395, 11937197961396⟩ ⟨279579014324702, 279579521691586⟩, negBoundsE (mulBoundsE ⟨11937197961395, 11937197961396⟩ ⟨-32614785228827, -32610835827830⟩)⟩
  have h1 : Encloses box1 (value 556) := by
    exact endpoint_power_boxE (n := 556) (Nat.succ_pos 555)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig556.1 FixedTrigs.trig556.2
  let box2 : Box := ⟨mulBoundsE ⟨11926477529990, 11926477529991⟩ ⟨-30907561403894, -30905869243070⟩, negBoundsE (mulBoundsE ⟨11926477529990, 11926477529991⟩ ⟨279772892643443, 279773128561308⟩)⟩
  have h2 : Encloses box2 (value 557) := by
    exact endpoint_power_boxE (n := 557) (Nat.succ_pos 556)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig557.1 FixedTrigs.trig557.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13166314953557, 13166408169864⟩, ⟨13237365410302, 13237542898377⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_186 : Encloses ⟨⟨-2296471547925, -2296105307928⟩, ⟨18405746709698, 18406155329246⟩⟩ (paired 186) := by
  let box1 : Box := ⟨mulBoundsE ⟨11905123032054, 11905123032055⟩ ⟨147760904602273, 147763921161607⟩, negBoundsE (mulBoundsE ⟨11905123032054, 11905123032055⟩ ⟨-239572156605939, -239570544282282⟩)⟩
  have h1 : Encloses box1 (value 559) := by
    exact endpoint_power_boxE (n := 559) (Nat.succ_pos 558)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig559.1 FixedTrigs.trig559.2
  let box2 : Box := ⟨mulBoundsE ⟨11894488708331, 11894488708332⟩ ⟨202231798960588, 202237446524378⟩, negBoundsE (mulBoundsE ⟨11894488708331, 11894488708332⟩ ⟨195774730551212, 195782786489378⟩)⟩
  have h2 : Encloses box2 (value 560) := by
    exact endpoint_power_boxE (n := 560) (Nat.succ_pos 559)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig560.1 FixedTrigs.trig560.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2296471547925, -2296105307928⟩, ⟨18405746709698, 18406155329246⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_187 : Encloses ⟨⟨-16073053669084, -16072917993130⟩, ⟨9013869439314, 9013987330502⟩⟩ (paired 187) := by
  let box1 : Box := ⟨mulBoundsE ⟨11873305274406, 11873305274407⟩ ⟨-103920793304048, -103917912327346⟩, negBoundsE (mulBoundsE ⟨11873305274406, 11873305274407⟩ ⟨-261589789996416, -261588690544842⟩)⟩
  have h1 : Encloses box1 (value 562) := by
    exact endpoint_power_boxE (n := 562) (Nat.succ_pos 561)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig562.1 FixedTrigs.trig562.2
  let box2 : Box := ⟨mulBoundsE ⟨11862755911795, 11862755911796⟩ ⟨277361782178790, 277362117907614⟩, negBoundsE (mulBoundsE ⟨11862755911795, 11862755911796⟩ ⟨-47943639142183, -47941942294118⟩)⟩
  have h2 : Encloses box2 (value 563) := by
    exact endpoint_power_boxE (n := 563) (Nat.succ_pos 562)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig563.1 FixedTrigs.trig563.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-16073053669084, -16072917993130⟩, ⟨9013869439314, 9013987330502⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_188 : Encloses ⟨⟨-16462661451166, -16462510067562⟩, ⟨-8011621817896, -8011450011000⟩⟩ (paired 188) := by
  let box1 : Box := ⟨mulBoundsE ⟨11841741270118, 11841741270119⟩ ⟨-273846644794971, -273845944807971⟩, negBoundsE (mulBoundsE ⟨11841741270118, 11841741270119⟩ ⟨-65088817609466, -65085977738283⟩)⟩
  have h1 : Encloses box1 (value 565) := by
    exact endpoint_power_boxE (n := 565) (Nat.succ_pos 564)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig565.1 FixedTrigs.trig565.2
  let box2 : Box := ⟨mulBoundsE ⟨11831275743310, 11831275743311⟩ ⟨117567356366085, 117570257289993⟩, negBoundsE (mulBoundsE ⟨11831275743310, 11831275743311⟩ ⟨-255746078355626, -255744833323268⟩)⟩
  have h2 : Encloses box2 (value 566) := by
    exact endpoint_power_boxE (n := 566) (Nat.succ_pos 565)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig566.1 FixedTrigs.trig566.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-16462661451166, -16462510067562⟩, ⟨-8011621817896, -8011450011000⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_189 : Encloses ⟨⟨-2281007028237, -2280771468513⟩, ⟨-18046670477705, -18046396283744⟩⟩ (paired 189) := by
  let box1 : Box := ⟨mulBoundsE ⟨11810427664128, 11810427664129⟩ ⟨-205156235782395, -205152397602755⟩, negBoundsE (mulBoundsE ⟨11810427664128, 11810427664129⟩ ⟨192714297056301, 192719852235034⟩)⟩
  have h1 : Encloses box1 (value 568) := by
    exact endpoint_power_boxE (n := 568) (Nat.succ_pos 567)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig568.1 FixedTrigs.trig568.2
  let box2 : Box := ⟨mulBoundsE ⟨11800044868571, 11800044868572⟩ ⟨-150928024076496, -150926246657494⟩, negBoundsE (mulBoundsE ⟨11800044868571, 11800044868572⟩ ⟨-237590815067169, -237589834587726⟩)⟩
  have h2 : Encloses box2 (value 569) := by
    exact endpoint_power_boxE (n := 569) (Nat.succ_pos 568)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig569.1 FixedTrigs.trig569.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2281007028237, -2280771468513⟩, ⟨-18046670477705, -18046396283744⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_190 : Encloses ⟨⟨14092453212715, 14092530880358⟩, ⟨-11315037459956, -11314807313910⟩⟩ (paired 190) := by
  let box1 : Box := ⟨mulBoundsE ⟨11779361163154, 11779361163155⟩ ⟨55573877785769, 55575577419882⟩, negBoundsE (mulBoundsE ⟨11779361163154, 11779361163155⟩ ⟨275933881753533, 275934262518236⟩)⟩
  have h1 : Encloses box1 (value 571) := by
    exact endpoint_power_boxE (n := 571) (Nat.succ_pos 570)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig571.1 FixedTrigs.trig571.2
  let box2 : Box := ⟨mulBoundsE ⟨11769060014560, 11769060014561⟩ ⟨-281420096334391, -281419939916372⟩, negBoundsE (mulBoundsE ⟨11769060014560, 11769060014561⟩ ⟨5559443990357, 5564567185145⟩)⟩
  have h2 : Encloses box2 (value 572) := by
    exact endpoint_power_boxE (n := 572) (Nat.succ_pos 571)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig572.1 FixedTrigs.trig572.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨14092453212715, 14092530880358⟩, ⟨-11315037459956, -11314807313910⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_191 : Encloses ⟨⟨16734413569822, 16734640411907⟩, ⟨6510928565620, 6511179165701⟩⟩ (paired 191) := by
  let box1 : Box := ⟨mulBoundsE ⟨11748538534232, 11748538534233⟩ ⟨266373041302738, 266374375795509⟩, negBoundsE (mulBoundsE ⟨11748538534232, 11748538534233⟩ ⟨90955181637157, 90959192783009⟩)⟩
  have h1 : Encloses box1 (value 574) := by
    exact endpoint_power_boxE (n := 574) (Nat.succ_pos 573)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig574.1 FixedTrigs.trig574.2
  let box2 : Box := ⟨mulBoundsE ⟨11738317968110, 11738317968111⟩ ⟨-134676271841619, -134672168014300⟩, negBoundsE (mulBoundsE ⟨11738317968110, 11738317968111⟩ ⟨247164973355538, 247166967895953⟩)⟩
  have h2 : Encloses box2 (value 575) := by
    exact endpoint_power_boxE (n := 575) (Nat.succ_pos 574)
      (sqrt_from_checked_block FixedSqrtTable.block11_checked (by
        simp only [FixedSqrtTable.block11, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig575.1 FixedTrigs.trig575.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨16734413569822, 16734640411907⟩, ⟨6510928565620, 6511179165701⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_192 : Encloses ⟨⟨2222579562449, 2222805465414⟩, ⟨17702332196930, 17702505057737⟩⟩ (paired 192) := by
  let box1 : Box := ⟨mulBoundsE ⟨11717956603313, 11717956603314⟩ ⟨207619651658215, 207620919134144⟩, negBoundsE (mulBoundsE ⟨11717956603313, 11717956603314⟩ ⟨-190058758021718, -190056915486170⟩)⟩
  have h1 : Encloses box1 (value 577) := by
    exact endpoint_power_boxE (n := 577) (Nat.succ_pos 576)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig577.1 FixedTrigs.trig577.2
  let box2 : Box := ⟨mulBoundsE ⟨11707815574495, 11707815574496⟩ ⟨154360887583635, 154365050085392⟩, negBoundsE (mulBoundsE ⟨11707815574495, 11707815574496⟩ ⟨235371392510832, 235373704234914⟩)⟩
  have h2 : Encloses box2 (value 578) := by
    exact endpoint_power_boxE (n := 578) (Nat.succ_pos 577)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig578.1 FixedTrigs.trig578.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2222579562449, 2222805465414⟩, ⟨17702332196930, 17702505057737⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_193 : Encloses ⟨⟨-14692089316448, -14691860836719⟩, ⟨9919785333540, 9919960421393⟩⟩ (paired 193) := by
  let box1 : Box := ⟨mulBoundsE ⟨11687612253878, 11687612253879⟩ ⟨-74488228252454, -74483101574127⟩, negBoundsE (mulBoundsE ⟨11687612253878, 11687612253879⟩ ⟨-271441389153098, -271439991005745⟩)⟩
  have h1 : Encloses box1 (value 580) := by
    exact endpoint_power_boxE (n := 580) (Nat.succ_pos 579)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig580.1 FixedTrigs.trig580.2
  let box2 : Box := ⟨mulBoundsE ⟨11677549736081, 11677549736082⟩ ⟨279584471911912, 279584848077901⟩, negBoundsE (mulBoundsE ⟨11677549736081, 11677549736082⟩ ⟨-32567963993607, -32565143038425⟩)⟩
  have h2 : Encloses box2 (value 581) := by
    exact endpoint_power_boxE (n := 581) (Nat.succ_pos 580)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig581.1 FixedTrigs.trig581.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-14692089316448, -14691860836719⟩, ⟨9919785333540, 9919960421393⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_194 : Encloses ⟨⟨-15156286643043, -15156050204114⟩, ⟨-8975268482506, -8975079887216⟩⟩ (paired 194) := by
  let box1 : Box := ⟨mulBoundsE ⟨11657502425614, 11657502425615⟩ ⟨-276984048853332, -276983489057737⟩, negBoundsE (mulBoundsE ⟨11657502425614, 11657502425615⟩ ⟨-50082919141531, -50080033041691⟩)⟩
  have h1 : Encloses box1 (value 583) := by
    exact endpoint_power_boxE (n := 583) (Nat.succ_pos 582)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig583.1 FixedTrigs.trig583.2
  let box2 : Box := ⟨mulBoundsE ⟨11647517410997, 11647517410998⟩ ⟨89041565347137, 89046718876466⟩, negBoundsE (mulBoundsE ⟨11647517410997, 11647517410998⟩ ⟨-267020128324219, -267018459287169⟩)⟩
  have h2 : Encloses box2 (value 584) := by
    exact endpoint_power_boxE (n := 584) (Nat.succ_pos 583)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig584.1 FixedTrigs.trig584.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15156286643043, -15156050204114⟩, ⟨-8975268482506, -8975079887216⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_195 : Encloses ⟨⟨2074591898166, 2074766892011⟩, ⟨-17378974682298, -17378828154205⟩⟩ (paired 195) := by
  let box1 : Box := ⟨mulBoundsE ⟨11627624113111, 11627624113112⟩ ⟨-158723156220144, -158720173461031⟩, negBoundsE (mulBoundsE ⟨11627624113111, 11627624113112⟩ ⟨232454723487662, 232456432950631⟩)⟩
  have h1 : Encloses box1 (value 586) := by
    exact endpoint_power_boxE (n := 586) (Nat.succ_pos 585)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig586.1 FixedTrigs.trig586.2
  let box2 : Box := ⟨mulBoundsE ⟨11617715611854, 11617715611855⟩ ⟨-209123166718081, -209121912255833⟩, negBoundsE (mulBoundsE ⟨11617715611854, 11617715611855⟩ ⟨-188404548885344, -188402709711576⟩)⟩
  have h2 : Encloses box2 (value 587) := by
    exact endpoint_power_boxE (n := 587) (Nat.succ_pos 586)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig587.1 FixedTrigs.trig587.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2074591898166, 2074766892011⟩, ⟨-17378974682298, -17378828154205⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_196 : Encloses ⟨⟨16757219256654, 16757416297042⟩, ⟨-4653199484850, -4652963743605⟩⟩ (paired 196) := by
  let box1 : Box := ⟨mulBoundsE ⟨11597974364606, 11597974364607⟩ ⟨153711490294065, 153714461077861⟩, negBoundsE (mulBoundsE ⟨11597974364606, 11597974364607⟩ ⟨235796723101313, 235798373458364⟩)⟩
  have h1 : Encloses box1 (value 589) := by
    exact endpoint_power_boxE (n := 589) (Nat.succ_pos 588)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig589.1 FixedTrigs.trig589.2
  let box2 : Box := ⟨mulBoundsE ⟨11588141404496, 11588141404497⟩ ⟨-253191334181643, -253189521391933⟩, negBoundsE (mulBoundsE ⟨11588141404496, 11588141404497⟩ ⟨122972634197006, 122976708574435⟩)⟩
  have h2 : Encloses box2 (value 590) := by
    exact endpoint_power_boxE (n := 590) (Nat.succ_pos 589)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig590.1 FixedTrigs.trig590.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨16757219256654, 16757416297042⟩, ⟨-4653199484850, -4652963743605⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_197 : Encloses ⟨⟨10245597229510, 10245721862363⟩, ⟨13916537836282, 13916802720880⟩⟩ (paired 197) := by
  let box1 : Box := ⟨mulBoundsE ⟨11568550280757, 11568550280758⟩ ⟨275311825437109, 275313168109118⟩, negBoundsE (mulBoundsE ⟨11568550280757, 11568550280758⟩ ⟨-58579493051727, -58573255540654⟩)⟩
  have h1 : Encloses box1 (value 592) := by
    exact endpoint_power_boxE (n := 592) (Nat.succ_pos 591)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig592.1 FixedTrigs.trig592.2
  let box2 : Box := ⟨mulBoundsE ⟨11558791906789, 11558791906790⟩ ⟨26045966400348, 26047657603032⟩, negBoundsE (mulBoundsE ⟨11558791906789, 11558791906790⟩ ⟨280267136708995, 280267344293380⟩)⟩
  have h2 : Encloses box2 (value 593) := by
    exact endpoint_power_boxE (n := 593) (Nat.succ_pos 592)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig593.1 FixedTrigs.trig593.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10245597229510, 10245721862363⟩, ⟨13916537836282, 13916802720880⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_198 : Encloses ⟨⟨-9668688840628, -9668486135535⟩, ⟨14191913581273, 14192099991234⟩⟩ (paired 198) := by
  let box1 : Box := ⟨mulBoundsE ⟨11539349013450, 11539349013451⟩ ⟨37252628691369, 37256580782284⟩, negBoundsE (mulBoundsE ⟨11539349013450, 11539349013451⟩ ⟨-278998954304231, -278998382379160⟩)⟩
  have h1 : Encloses box1 (value 595) := by
    exact endpoint_power_boxE (n := 595) (Nat.succ_pos 594)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig595.1 FixedTrigs.trig595.2
  let box2 : Box := ⟨mulBoundsE ⟨11529664287436, 11529664287437⟩ ⟨273325703156490, 273326696407810⟩, negBoundsE (mulBoundsE ⟨11529664287436, 11529664287437⟩ ⟨67236028472448, 67240006914003⟩)⟩
  have h2 : Encloses box2 (value 596) := by
    exact endpoint_power_boxE (n := 596) (Nat.succ_pos 595)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig596.1 FixedTrigs.trig596.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9668688840628, -9668486135535⟩, ⟨14191913581273, 14192099991234⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_199 : Encloses ⟨⟨-16374896596425, -16374749401838⟩, ⟨-4802728555948, -4802520640536⟩⟩ (paired 199) := by
  let box1 : Box := ⟨mulBoundsE ⟨11510367764644, 11510367764645⟩ ⟨-253490484580083, -253488655949142⟩, negBoundsE (mulBoundsE ⟨11510367764644, 11510367764645⟩ ⟨-122358921900833, -122354790763619⟩)⟩
  have h1 : Encloses box1 (value 598) := by
    exact endpoint_power_boxE (n := 598) (Nat.succ_pos 597)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig598.1 FixedTrigs.trig598.2
  let box2 : Box := ⟨mulBoundsE ⟨11500755764834, 11500755764835⟩ ⟨147062904992471, 147064677343601⟩, negBoundsE (mulBoundsE ⟨11500755764834, 11500755764835⟩ ⟨-240001318550537, -240000364519644⟩)⟩
  have h2 : Encloses box2 (value 599) := by
    exact endpoint_power_boxE (n := 599) (Nat.succ_pos 598)
      (sqrt_from_checked_block FixedSqrtTable.block12_checked (by
        simp only [FixedSqrtTable.block12, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig599.1 FixedTrigs.trig599.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-16374896596425, -16374749401838⟩, ⟨-4802728555948, -4802520640536⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk7_list_sound : List.Forall₂ Encloses chunkBoxes7 ((List.range' 175 25).map paired) := by
  dsimp only [chunkBoxes7]
  refine List.Forall₂.cons pair_175 ?_
  refine List.Forall₂.cons pair_176 ?_
  refine List.Forall₂.cons pair_177 ?_
  refine List.Forall₂.cons pair_178 ?_
  refine List.Forall₂.cons pair_179 ?_
  refine List.Forall₂.cons pair_180 ?_
  refine List.Forall₂.cons pair_181 ?_
  refine List.Forall₂.cons pair_182 ?_
  refine List.Forall₂.cons pair_183 ?_
  refine List.Forall₂.cons pair_184 ?_
  refine List.Forall₂.cons pair_185 ?_
  refine List.Forall₂.cons pair_186 ?_
  refine List.Forall₂.cons pair_187 ?_
  refine List.Forall₂.cons pair_188 ?_
  refine List.Forall₂.cons pair_189 ?_
  refine List.Forall₂.cons pair_190 ?_
  refine List.Forall₂.cons pair_191 ?_
  refine List.Forall₂.cons pair_192 ?_
  refine List.Forall₂.cons pair_193 ?_
  refine List.Forall₂.cons pair_194 ?_
  refine List.Forall₂.cons pair_195 ?_
  refine List.Forall₂.cons pair_196 ?_
  refine List.Forall₂.cons pair_197 ?_
  refine List.Forall₂.cons pair_198 ?_
  refine List.Forall₂.cons pair_199 ?_
  exact List.Forall₂.nil

theorem chunk7_encloses : Encloses chunkBox7 (blockValue 175 25) := by
  rw [← chunk7_eq]
  exact sum_sound chunk7_list_sound

end F8Direct.FixedEndpoint