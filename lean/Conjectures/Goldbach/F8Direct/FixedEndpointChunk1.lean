import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs01
import Conjectures.Goldbach.F8Direct.FixedTrigs02
import Conjectures.Goldbach.F8Direct.FixedTrigs03

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes1 : List Box := [
  ⟨⟨15318712540955, 15319468935829⟩, ⟨-4964209029648, -4964008794067⟩⟩,
  ⟨⟨13975705243, 14402305240⟩, ⟨-439464345400, -438585122839⟩⟩,
  ⟨⟨-12600811675734, -12600332030178⟩, ⟨5322166058656, 5322390898593⟩⟩,
  ⟨⟨56610446725, 56869016975⟩, ⟨-25666381873471, -25665785465877⟩⟩,
  ⟨⟨-2476587101699, -2476166091246⟩, ⟨35333167149288, 35333904251258⟩⟩,
  ⟨⟨41277252582702, 41277806245752⟩, ⟨-11961273540452, -11960764136311⟩⟩,
  ⟨⟨20740424620106, 20740853363673⟩, ⟨-43822262135458, -43821926834984⟩⟩,
  ⟨⟨29619464118111, 29619943976446⟩, ⟨-42926335053144, -42926090111933⟩⟩,
  ⟨⟨53677598819818, 53677824255978⟩, ⟨7702963527670, 7703623829942⟩⟩,
  ⟨⟨-29775960323539, -29775290369233⟩, ⟨46179694234931, 46180026838133⟩⟩,
  ⟨⟨14688596186330, 14689015898862⟩, ⟨-52527010920066, -52526891776326⟩⟩,
  ⟨⟨-36919866636574, -36919464089296⟩, ⟨38337524793416, 38338012086686⟩⟩,
  ⟨⟨46294126609741, 46294337327125⟩, ⟨21827976312271, 21828714231233⟩⟩,
  ⟨⟨35718889817957, 35719281450556⟩, ⟨-32926568689546, -32926090922448⟩⟩,
  ⟨⟨14142006069344, 14142446014033⟩, ⟨-43306953006565, -43306633100911⟩⟩,
  ⟨⟨18232393659472, 18232776439631⟩, ⟨-38095920321217, -38095622674925⟩⟩,
  ⟨⟨35892100540475, 35892567608100⟩, ⟨-14494943093026, -14494428387252⟩⟩,
  ⟨⟨20746921284859, 20747685879090⟩, ⟨28265324944377, 28265587021405⟩⟩,
  ⟨⟨-29682573084396, -29682151439230⟩, ⟨10127007387971, 10127277165086⟩⟩,
  ⟨⟨13362648926749, 13362918418937⟩, ⟨-24219709846253, -24219365588228⟩⟩,
  ⟨⟨-6434820576259, -6434315617719⟩, ⟨23122778936167, 23123245464584⟩⟩,
  ⟨⟨10174271222710, 10174451907830⟩, ⟨-17700580967098, -17700079304928⟩⟩,
  ⟨⟨-15981417349696, -15980941009081⟩, ⟨5588419806036, 5588595151295⟩⟩,
  ⟨⟨9259125613248, 9259463427550⟩, ⟨9909472307444, 9909825003132⟩⟩,
  ⟨⟨7611866351700, 7612275285902⟩, ⟨-6977538346172, -6977238809251⟩⟩
]

def chunkBox1 : Box := ⟨⟨252954948368348, 252965727111526⟩, ⟨-128312655709289, -128302309088933⟩⟩

private theorem chunk1_eq : sumBoxes chunkBoxes1 = chunkBox1 := by decide

private theorem pair_25 : Encloses ⟨⟨15318712540955, 15319468935829⟩, ⟨-4964209029648, -4964008794067⟩⟩ (paired 25) := by
  let box1 : Box := ⟨mulBoundsE ⟨32287394174137, 32287394174138⟩ ⟨-13470188971695, -13466415776289⟩, negBoundsE (mulBoundsE ⟨32287394174137, 32287394174138⟩ ⟨281152452437302, 281152686582363⟩)⟩
  have h1 : Encloses box1 (value 76) := by
    exact endpoint_power_boxE (n := 76) (Nat.succ_pos 75)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig76.1 FixedTrigs.trig76.2
  let box2 : Box := ⟨mulBoundsE ⟨32077050604909, 32077050604910⟩ ⟨-147982515433855, -147979676033737⟩, negBoundsE (mulBoundsE ⟨32077050604909, 32077050604910⟩ ⟨239435573064212, 239437094443811⟩)⟩
  have h2 : Encloses box2 (value 77) := by
    exact endpoint_power_boxE (n := 77) (Nat.succ_pos 76)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig77.1 FixedTrigs.trig77.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨15318712540955, 15319468935829⟩, ⟨-4964209029648, -4964008794067⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_26 : Encloses ⟨⟨13975705243, 14402305240⟩, ⟨-439464345400, -438585122839⟩⟩ (paired 26) := by
  let box1 : Box := ⟨mulBoundsE ⟨31668409071059, 31668409071060⟩ ⟨-245994971153991, -245994171861781⟩, negBoundsE (mulBoundsE ⟨31668409071059, 31668409071060⟩ ⟨136801376833997, 136802960461815⟩)⟩
  have h1 : Encloses box1 (value 79) := by
    exact endpoint_power_boxE (n := 79) (Nat.succ_pos 78)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig79.1 FixedTrigs.trig79.2
  let box2 : Box := ⟨mulBoundsE ⟨31469859094509, 31469859094510⟩ ⟨-247675019094915, -247672007803686⟩, negBoundsE (mulBoundsE ⟨31469859094509, 31469859094510⟩ ⟨133735390584726, 133741660971101⟩)⟩
  have h2 : Encloses box2 (value 80) := by
    exact endpoint_power_boxE (n := 80) (Nat.succ_pos 79)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig80.1 FixedTrigs.trig80.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13975705243, 14402305240⟩, ⟨-439464345400, -438585122839⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_27 : Encloses ⟨⟨-12600811675734, -12600332030178⟩, ⟨5322166058656, 5322390898593⟩⟩ (paired 27) := by
  let box1 : Box := ⟨mulBoundsE ⟨31083711230039, 31083711230040⟩ ⟨-167090781737881, -167087957973983⟩, negBoundsE (mulBoundsE ⟨31083711230039, 31083711230040⟩ ⟨226514722844676, 226516425695561⟩)⟩
  have h1 : Encloses box1 (value 82) := by
    exact endpoint_power_boxE (n := 82) (Nat.succ_pos 81)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig82.1 FixedTrigs.trig82.2
  let box2 : Box := ⟨mulBoundsE ⟨30895892524260, 30895892524261⟩ ⟨-53309211560910, -53307682711755⟩, negBoundsE (mulBoundsE ⟨30895892524260, 30895892524261⟩ ⟨276380678301729, 276381013488348⟩)⟩
  have h2 : Encloses box2 (value 83) := by
    exact endpoint_power_boxE (n := 83) (Nat.succ_pos 82)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig83.1 FixedTrigs.trig83.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-12600811675734, -12600332030178⟩, ⟨5322166058656, 5322390898593⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_28 : Encloses ⟨⟨56610446725, 56869016975⟩, ⟨-25666381873471, -25665785465877⟩⟩ (paired 28) := by
  let box1 : Box := ⟨mulBoundsE ⟨30530247781169, 30530247781170⟩ ⟨254754885423471, 254756079296718⟩, negBoundsE (mulBoundsE ⟨30530247781169, 30530247781170⟩ ⟨119697451769680, 119700181727601⟩)⟩
  have h1 : Encloses box1 (value 85) := by
    exact endpoint_power_boxE (n := 85) (Nat.succ_pos 84)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig85.1 FixedTrigs.trig85.2
  let box2 : Box := ⟨mulBoundsE ⟨30352227326083, 30352227326084⟩ ⟨255722881094464, 255724078100783⟩, negBoundsE (mulBoundsE ⟨30352227326083, 30352227326084⟩ ⟨-117617992054872, -117615207167949⟩)⟩
  have h2 : Encloses box2 (value 86) := by
    exact endpoint_power_boxE (n := 86) (Nat.succ_pos 85)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig86.1 FixedTrigs.trig86.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨56610446725, 56869016975⟩, ⟨-25666381873471, -25665785465877⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_29 : Encloses ⟨⟨-2476587101699, -2476166091246⟩, ⟨35333167149288, 35333904251258⟩⟩ (paired 29) := by
  let box1 : Box := ⟨mulBoundsE ⟨30005333335445, 30005333335446⟩ ⟨-237387271298551, -237384435834442⟩, negBoundsE (mulBoundsE ⟨30005333335445, 30005333335446⟩ ⟨-151251144888642, -151245923969855⟩)⟩
  have h1 : Encloses box1 (value 88) := by
    exact endpoint_power_boxE (n := 88) (Nat.succ_pos 87)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig88.1 FixedTrigs.trig88.2
  let box2 : Box := ⟨mulBoundsE ⟨29836287858813, 29836287858814⟩ ⟨-215369296723533, -215368176448082⟩, negBoundsE (mulBoundsE ⟨29836287858813, 29836287858814⟩ ⟨181229583978550, 181231287285303⟩)⟩
  have h2 : Encloses box2 (value 89) := by
    exact endpoint_power_boxE (n := 89) (Nat.succ_pos 88)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig89.1 FixedTrigs.trig89.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2476587101699, -2476166091246⟩, ⟨35333167149288, 35333904251258⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_30 : Encloses ⟨⟨41277252582702, 41277806245752⟩, ⟨-11961273540452, -11960764136311⟩⟩ (paired 30) := by
  let box1 : Box := ⟨mulBoundsE ⟨29506595000243, 29506595000244⟩ ⟨251265833890642, 251267127415974⟩, negBoundsE (mulBoundsE ⟨29506595000243, 29506595000244⟩ ⟨-126860842636769, -126858043004073⟩)⟩
  have h1 : Encloses box1 (value 91) := by
    exact endpoint_power_boxE (n := 91) (Nat.succ_pos 90)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig91.1 FixedTrigs.trig91.2
  let box2 : Box := ⟨mulBoundsE ⟨29345794920275, 29345794920276⟩ ⟨-143278864913168, -143274854976980⟩, negBoundsE (mulBoundsE ⟨29345794920275, 29345794920276⟩ ⟨-242281666180406, -242279595120826⟩)⟩
  have h2 : Encloses box2 (value 92) := by
    exact endpoint_power_boxE (n := 92) (Nat.succ_pos 91)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig92.1 FixedTrigs.trig92.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨41277252582702, 41277806245752⟩, ⟨-11961273540452, -11960764136311⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_31 : Encloses ⟨⟨20740424620106, 20740853363673⟩, ⟨-43822262135458, -43821926834984⟩⟩ (paired 31) := by
  let box1 : Box := ⟨mulBoundsE ⟨29031927126956, 29031927126957⟩ ⟨239697588654389, 239699105335346⟩, negBoundsE (mulBoundsE ⟨29031927126956, 29031927126957⟩ ⟨147554892237678, 147557730744751⟩)⟩
  have h1 : Encloses box1 (value 94) := by
    exact endpoint_power_boxE (n := 94) (Nat.succ_pos 93)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig94.1 FixedTrigs.trig94.2
  let box2 : Box := ⟨mulBoundsE ⟨28878723275880, 28878723275881⟩ ⟨38813895278053, 38816549426328⟩, negBoundsE (mulBoundsE ⟨28878723275880, 28878723275881⟩ ⟨-278786040888072, -278785626348919⟩)⟩
  have h2 : Encloses box2 (value 95) := by
    exact endpoint_power_boxE (n := 95) (Nat.succ_pos 94)
      (sqrt_from_checked_block FixedSqrtTable.block1_checked (by
        simp only [FixedSqrtTable.block1, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig95.1 FixedTrigs.trig95.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨20740424620106, 20740853363673⟩, ⟨-43822262135458, -43821926834984⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_32 : Encloses ⟨⟨29619464118111, 29619943976446⟩, ⟨-42926335053144, -42926090111933⟩⟩ (paired 32) := by
  let box1 : Box := ⟨mulBoundsE ⟨28579453818423, 28579453818424⟩ ⟨239658095331121, 239658990983997⟩, negBoundsE (mulBoundsE ⟨28579453818423, 28579453818424⟩ ⟨147620124111946, 147621778781100⟩)⟩
  have h1 : Encloses box1 (value 97) := by
    exact endpoint_power_boxE (n := 97) (Nat.succ_pos 96)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig97.1 FixedTrigs.trig97.2
  let box2 : Box := ⟨mulBoundsE ⟨28433266395204, 28433266395205⟩ ⟨-52331306409257, -52327456311936⟩, negBoundsE (mulBoundsE ⟨28433266395204, 28433266395205⟩ ⟨-276568271854103, -276567510236371⟩)⟩
  have h2 : Encloses box2 (value 98) := by
    exact endpoint_power_boxE (n := 98) (Nat.succ_pos 97)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig98.1 FixedTrigs.trig98.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨29619464118111, 29619943976446⟩, ⟨-42926335053144, -42926090111933⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_33 : Encloses ⟨⟨53677598819818, 53677824255978⟩, ⟨7702963527670, 7703623829942⟩⟩ (paired 33) := by
  let box1 : Box := ⟨mulBoundsE ⟨28147497671065, 28147497671066⟩ ⟨258742763561687, 258744779041068⟩, negBoundsE (mulBoundsE ⟨28147497671065, 28147497671066⟩ ⟨-110816879703627, -110811848818377⟩)⟩
  have h1 : Encloses box1 (value 100) := by
    exact endpoint_power_boxE (n := 100) (Nat.succ_pos 99)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig100.1 FixedTrigs.trig100.2
  let box2 : Box := ⟨mulBoundsE ⟨28007806994059, 28007806994060⟩ ⟨-279420172687222, -279419932613612⟩, negBoundsE (mulBoundsE ⟨28007806994059, 28007806994060⟩ ⟨-33950704429984, -33949124451407⟩)⟩
  have h2 : Encloses box2 (value 101) := by
    exact endpoint_power_boxE (n := 101) (Nat.succ_pos 100)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig101.1 FixedTrigs.trig101.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨53677598819818, 53677824255978⟩, ⟨7702963527670, 7703623829942⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_34 : Encloses ⟨⟨-29775960323539, -29775290369233⟩, ⟨46179694234931, 46180026838133⟩⟩ (paired 34) := by
  let box1 : Box := ⟨mulBoundsE ⟨27734553562362, 27734553562363⟩ ⟨-179381096269839, -179379396124506⟩, negBoundsE (mulBoundsE ⟨27734553562362, 27734553562363⟩ ⟨-216912726306508, -216911619082986⟩)⟩
  have h1 : Encloses box1 (value 103) := by
    exact endpoint_power_boxE (n := 103) (Nat.succ_pos 102)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig103.1 FixedTrigs.trig103.2
  let box2 : Box := ⟨mulBoundsE ⟨27600892285302, 27600892285303⟩ ⟨123401506669685, 123406630511281⟩, negBoundsE (mulBoundsE ⟨27600892285302, 27600892285303⟩ ⟨252980279381951, 252982558696947⟩)⟩
  have h2 : Encloses box2 (value 104) := by
    exact endpoint_power_boxE (n := 104) (Nat.succ_pos 103)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig104.1 FixedTrigs.trig104.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-29775960323539, -29775290369233⟩, ⟨46179694234931, 46180026838133⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_35 : Encloses ⟨⟨14688596186330, 14689015898862⟩, ⟨-52527010920066, -52526891776326⟩⟩ (paired 35) := by
  let box1 : Box := ⟨mulBoundsE ⟨27339266548640, 27339266548641⟩ ⟨71053921093563, 71056652079442⟩, negBoundsE (mulBoundsE ⟨27339266548640, 27339266548641⟩ ⟨272358421059282, 272359152590585⟩)⟩
  have h1 : Encloses box1 (value 106) := by
    exact endpoint_power_boxE (n := 106) (Nat.succ_pos 105)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig106.1 FixedTrigs.trig106.2
  let box2 : Box := ⟨mulBoundsE ⟨27211213073946, 27211213073947⟩ ⟨-80553323764867, -80551726062351⟩, negBoundsE (mulBoundsE ⟨27211213073946, 27211213073947⟩ ⟨-269702776051406, -269702278592839⟩)⟩
  have h2 : Encloses box2 (value 107) := by
    exact endpoint_power_boxE (n := 107) (Nat.succ_pos 106)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig107.1 FixedTrigs.trig107.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨14688596186330, 14689015898862⟩, ⟨-52527010920066, -52526891776326⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_36 : Encloses ⟨⟨-36919866636574, -36919464089296⟩, ⟨38337524793416, 38338012086686⟩⟩ (paired 36) := by
  let box1 : Box := ⟨mulBoundsE ⟨26960413132547, 26960413132548⟩ ⟨-163718531454372, -163716855669521⟩, negBoundsE (mulBoundsE ⟨26960413132547, 26960413132548⟩ ⟨-228964863358760, -228963863154791⟩)⟩
  have h1 : Encloses box1 (value 109) := by
    exact endpoint_power_boxE (n := 109) (Nat.succ_pos 108)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig109.1 FixedTrigs.trig109.2
  let box2 : Box := ⟨mulBoundsE ⟨26837586010238, 26837586010239⟩ ⟨222748470254083, 222751008751132⟩, negBoundsE (mulBoundsE ⟨26837586010238, 26837586010239⟩ ⟨172075594039358, 172079700032666⟩)⟩
  have h2 : Encloses box2 (value 110) := by
    exact endpoint_power_boxE (n := 110) (Nat.succ_pos 109)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig110.1 FixedTrigs.trig110.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-36919866636574, -36919464089296⟩, ⟨38337524793416, 38338012086686⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_37 : Encloses ⟨⟨46294126609741, 46294337327125⟩, ⟨21827976312271, 21828714231233⟩⟩ (paired 37) := by
  let box1 : Box := ⟨mulBoundsE ⟨26596885309431, 26596885309432⟩ ⟨277258512198165, 277259612348101⟩, negBoundsE (mulBoundsE ⟨26596885309431, 26596885309432⟩ ⟨-48537320174607, -48531210107843⟩)⟩
  have h1 : Encloses box1 (value 112) := by
    exact endpoint_power_boxE (n := 112) (Nat.succ_pos 111)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig112.1 FixedTrigs.trig112.2
  let box2 : Box := ⟨mulBoundsE ⟨26478938451950, 26478938451951⟩ ⟨-213620928221563, -213619793315491⟩, negBoundsE (mulBoundsE ⟨26478938451950, 26478938451951⟩ ⟨183287185163339, 183288892066245⟩)⟩
  have h2 : Encloses box2 (value 113) := by
    exact endpoint_power_boxE (n := 113) (Nat.succ_pos 112)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig113.1 FixedTrigs.trig113.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨46294126609741, 46294337327125⟩, ⟨21827976312271, 21828714231233⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_38 : Encloses ⟨⟨35718889817957, 35719281450556⟩, ⟨-32926568689546, -32926090922448⟩⟩ (paired 38) := by
  let box1 : Box := ⟨mulBoundsE ⟨26247676918201, 26247676918202⟩ ⟨120799537314360, 120802327115177⟩, negBoundsE (mulBoundsE ⟨26247676918201, 26247676918202⟩ ⟨254234113712227, 254235343780038⟩)⟩
  have h1 : Encloses box1 (value 115) := by
    exact endpoint_power_boxE (n := 115) (Nat.succ_pos 114)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig115.1 FixedTrigs.trig115.2
  let box2 : Box := ⟨mulBoundsE ⟨26134295494331, 26134295494332⟩ ⟨-263382017044345, -263380600936335⟩, negBoundsE (mulBoundsE ⟨26134295494331, 26134295494332⟩ ⟨-99291675602574, -99287765297842⟩)⟩
  have h2 : Encloses box2 (value 116) := by
    exact endpoint_power_boxE (n := 116) (Nat.succ_pos 115)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig116.1 FixedTrigs.trig116.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨35718889817957, 35719281450556⟩, ⟨-32926568689546, -32926090922448⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_39 : Encloses ⟨⟨14142006069344, 14142446014033⟩, ⟨-43306953006565, -43306633100911⟩⟩ (paired 39) := by
  let box1 : Box := ⟨mulBoundsE ⟨25911871913335, 25911871913336⟩ ⟨-49335468076546, -49332752195037⟩, negBoundsE (mulBoundsE ⟨25911871913335, 25911871913336⟩ ⟨277117598341153, 277118120788031⟩)⟩
  have h1 : Encloses box1 (value 118) := by
    exact endpoint_power_boxE (n := 118) (Nat.succ_pos 117)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig118.1 FixedTrigs.trig118.2
  let box2 : Box := ⟨mulBoundsE ⟨25802768810170, 25802768810171⟩ ⟨-203817220435989, -203815148571270⟩, negBoundsE (mulBoundsE ⟨25802768810170, 25802768810171⟩ ⟨-194133210085335, -194130244982663⟩)⟩
  have h2 : Encloses box2 (value 119) := by
    exact endpoint_power_boxE (n := 119) (Nat.succ_pos 118)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig119.1 FixedTrigs.trig119.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨14142006069344, 14142446014033⟩, ⟨-43306953006565, -43306633100911⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_40 : Encloses ⟨⟨18232393659472, 18232776439631⟩, ⟨-38095920321217, -38095622674925⟩⟩ (paired 40) := by
  let box1 : Box := ⟨mulBoundsE ⟨25588634246423, 25588634246424⟩ ⟨-41886340940275, -41883572409662⟩, negBoundsE (mulBoundsE ⟨25588634246423, 25588634246424⟩ ⟨278340950831485, 278341410724195⟩)⟩
  have h1 : Encloses box1 (value 121) := by
    exact endpoint_power_boxE (n := 121) (Nat.succ_pos 120)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig121.1 FixedTrigs.trig121.2
  let box2 : Box := ⟨mulBoundsE ⟨25483547008799, 25483547008800⟩ ⟨-243443887026303, -243442439028574⟩, negBoundsE (mulBoundsE ⟨25483547008799, 25483547008800⟩ ⟨-141293978004184, -141291152182654⟩)⟩
  have h2 : Encloses box2 (value 122) := by
    exact endpoint_power_boxE (n := 122) (Nat.succ_pos 121)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig122.1 FixedTrigs.trig122.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨18232393659472, 18232776439631⟩, ⟨-38095920321217, -38095622674925⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_41 : Encloses ⟨⟨35892100540475, 35892567608100⟩, ⟨-14494943093026, -14494428387252⟩⟩ (paired 41) := by
  let box1 : Box := ⟨mulBoundsE ⟨25277199102548, 25277199102549⟩ ⟨133053500580477, 133057482903042⟩, negBoundsE (mulBoundsE ⟨25277199102548, 25277199102549⟩ ⟨248040166086523, 248042079762131⟩)⟩
  have h1 : Encloses box1 (value 124) := by
    exact endpoint_power_boxE (n := 124) (Nat.succ_pos 123)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig124.1 FixedTrigs.trig124.2
  let box2 : Box := ⟨mulBoundsE ⟨25175887275607, 25175887275608⟩ ⟨-267698177640035, -267696954013349⟩, negBoundsE (mulBoundsE ⟨25175887275607, 25175887275608⟩ ⟨86981850627680, 86985683836600⟩)⟩
  have h2 : Encloses box2 (value 125) := by
    exact endpoint_power_boxE (n := 125) (Nat.succ_pos 124)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig125.1 FixedTrigs.trig125.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨35892100540475, 35892567608100⟩, ⟨-14494943093026, -14494428387252⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_42 : Encloses ⟨⟨20746921284859, 20747685879090⟩, ⟨28265324944377, 28265587021405⟩⟩ (paired 42) := by
  let box1 : Box := ⟨mulBoundsE ⟨24976865282194, 24976865282195⟩ ⟨278365059759800, 278365342205560⟩, negBoundsE (mulBoundsE ⟨24976865282194, 24976865282195⟩ ⟨-41725812160467, -41724230273737⟩)⟩
  have h1 : Encloses box1 (value 127) := by
    exact endpoint_power_boxE (n := 127) (Nat.succ_pos 126)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig127.1 FixedTrigs.trig127.2
  let box2 : Box := ⟨mulBoundsE ⟨24879108095803, 24879108095804⟩ ⟨44725849801318, 44734216641966⟩, negBoundsE (mulBoundsE ⟨24879108095803, 24879108095804⟩ ⟨277897470249500, 277898847210144⟩)⟩
  have h2 : Encloses box2 (value 128) := by
    exact endpoint_power_boxE (n := 128) (Nat.succ_pos 127)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig128.1 FixedTrigs.trig128.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨20746921284859, 20747685879090⟩, ⟨28265324944377, 28265587021405⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_43 : Encloses ⟨⟨-29682573084396, -29682151439230⟩, ⟨10127007387971, 10127277165086⟩⟩ (paired 43) := by
  let box1 : Box := ⟨mulBoundsE ⟨24686988555834, 24686988555835⟩ ⟨-100044562805633, -100040651178169⟩, negBoundsE (mulBoundsE ⟨24686988555834, 24686988555835⟩ ⟨-263096968267225, -263095541367562⟩)⟩
  have h1 : Encloses box1 (value 130) := by
    exact endpoint_power_boxE (n := 130) (Nat.succ_pos 129)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig130.1 FixedTrigs.trig130.2
  let box2 : Box := ⟨mulBoundsE ⟨24592582900067, 24592582900068⟩ ⟨239303065409605, 239303964715720⟩, negBoundsE (mulBoundsE ⟨24592582900067, 24592582900068⟩ ⟨-148196611350803, -148194955987862⟩)⟩
  have h2 : Encloses box2 (value 131) := by
    exact endpoint_power_boxE (n := 131) (Nat.succ_pos 130)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig131.1 FixedTrigs.trig131.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-29682573084396, -29682151439230⟩, ⟨10127007387971, 10127277165086⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_44 : Encloses ⟨⟨13362648926749, 13362918418937⟩, ⟨-24219709846253, -24219365588228⟩⟩ (paired 44) := by
  let box1 : Box := ⟨mulBoundsE ⟨24406975847737, 24406975847738⟩ ⟨-125002764155848, -124999967608140⟩, negBoundsE (mulBoundsE ⟨24406975847737, 24406975847738⟩ ⟨252195360314818, 252196634297973⟩)⟩
  have h1 : Encloses box1 (value 133) := by
    exact endpoint_power_boxE (n := 133) (Nat.succ_pos 132)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig133.1 FixedTrigs.trig133.2
  let box2 : Box := ⟨mulBoundsE ⟨24315734497158, 24315734497159⟩ ⟨-280155976449404, -280155663893194⟩, negBoundsE (mulBoundsE ⟨24315734497158, 24315734497159⟩ ⟨-27220444556109, -27217738245002⟩)⟩
  have h2 : Encloses box2 (value 134) := by
    exact endpoint_power_boxE (n := 134) (Nat.succ_pos 133)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig134.1 FixedTrigs.trig134.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13362648926749, 13362918418937⟩, ⟨-24219709846253, -24219365588228⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_45 : Encloses ⟨⟨-6434820576259, -6434315617719⟩, ⟨23122778936167, 23123245464584⟩⟩ (paired 45) := by
  let box1 : Box := ⟨mulBoundsE ⟨24136280129449, 24136280129450⟩ ⟨196903949379974, 196909408260091⟩, negBoundsE (mulBoundsE ⟨24136280129449, 24136280129450⟩ ⟨-201138510123003, -201134655447364⟩)⟩
  have h1 : Encloses box1 (value 136) := by
    exact endpoint_power_boxE (n := 136) (Nat.succ_pos 135)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig136.1 FixedTrigs.trig136.2
  let box2 : Box := ⟨mulBoundsE ⟨24048030180839, 24048030180840⟩ ⟨272943747457796, 272944178933167⟩, negBoundsE (mulBoundsE ⟨24048030180839, 24048030180840⟩ ⟨68772421794587, 68774013548389⟩)⟩
  have h2 : Encloses box2 (value 137) := by
    exact endpoint_power_boxE (n := 137) (Nat.succ_pos 136)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig137.1 FixedTrigs.trig137.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6434820576259, -6434315617719⟩, ⟨23122778936167, 23123245464584⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_46 : Encloses ⟨⟨10174271222710, 10174451907830⟩, ⟨-17700580967098, -17700079304928⟩⟩ (paired 46) := by
  let box1 : Box := ⟨mulBoundsE ⟨23874395922790, 23874395922791⟩ ⟨-159553417340118, -159551747369699⟩, negBoundsE (mulBoundsE ⟨23874395922790, 23874395922791⟩ ⟨231885555098083, 231886527774643⟩)⟩
  have h1 : Encloses box1 (value 139) := by
    exact endpoint_power_boxE (n := 139) (Nat.succ_pos 138)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig139.1 FixedTrigs.trig139.2
  let box2 : Box := ⟨mulBoundsE ⟨23788977416662, 23788977416663⟩ ⟨-280510384443977, -280509922515578⟩, negBoundsE (mulBoundsE ⟨23788977416662, 23788977416663⟩ ⟨23283058707114, 23288018284799⟩)⟩
  have h2 : Encloses box2 (value 140) := by
    exact endpoint_power_boxE (n := 140) (Nat.succ_pos 139)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig140.1 FixedTrigs.trig140.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10174271222710, 10174451907830⟩, ⟨-17700580967098, -17700079304928⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_47 : Encloses ⟨⟨-15981417349696, -15980941009081⟩, ⟨5588419806036, 5588595151295⟩⟩ (paired 47) := by
  let box1 : Box := ⟨mulBoundsE ⟨23620855328257, 23620855328258⟩ ⟨-9950390676194, -9947687952419⟩, negBoundsE (mulBoundsE ⟨23620855328257, 23620855328258⟩ ⟨-281299166863230, -281299017027326⟩)⟩
  have h1 : Encloses box1 (value 142) := by
    exact endpoint_power_boxE (n := 142) (Nat.succ_pos 141)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig142.1 FixedTrigs.trig142.2
  let box2 : Box := ⟨mulBoundsE ⟨23538120029121, 23538120029122⟩ ⟨181121605935240, 181124589916773⟩, negBoundsE (mulBoundsE ⟨23538120029121, 23538120029122⟩ ⟨-215459987635170, -215458041173457⟩)⟩
  have h2 : Encloses box2 (value 143) := by
    exact endpoint_power_boxE (n := 143) (Nat.succ_pos 142)
      (sqrt_from_checked_block FixedSqrtTable.block2_checked (by
        simp only [FixedSqrtTable.block2, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig143.1 FixedTrigs.trig143.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-15981417349696, -15980941009081⟩, ⟨5588419806036, 5588595151295⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_48 : Encloses ⟨⟨9259125613248, 9259463427550⟩, ⟨9909472307444, 9909825003132⟩⟩ (paired 48) := by
  let box1 : Box := ⟨mulBoundsE ⟨23375224507756, 23375224507757⟩ ⟨253332705494313, 253333955163760⟩, negBoundsE (mulBoundsE ⟨23375224507756, 23375224507757⟩ ⟨122678619386831, 122681412167405⟩)⟩
  have h1 : Encloses box1 (value 145) := by
    exact endpoint_power_boxE (n := 145) (Nat.succ_pos 144)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig145.1 FixedTrigs.trig145.2
  let box2 : Box := ⟨mulBoundsE ⟨23295034821995, 23295034821996⟩ ⟨142323497264660, 142326325119108⟩, negBoundsE (mulBoundsE ⟨23295034821995, 23295034821996⟩ ⟨242840334110738, 242841793354618⟩)⟩
  have h2 : Encloses box2 (value 146) := by
    exact endpoint_power_boxE (n := 146) (Nat.succ_pos 145)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig146.1 FixedTrigs.trig146.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9259125613248, 9259463427550⟩, ⟨9909472307444, 9909825003132⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_49 : Encloses ⟨⟨7611866351700, 7612275285902⟩, ⟨-6977538346172, -6977238809251⟩⟩ (paired 49) := by
  let box1 : Box := ⟨mulBoundsE ⟨23137100561515, 23137100561516⟩ ⟨-137204837580029, -137200844412619⟩, negBoundsE (mulBoundsE ⟨23137100561515, 23137100561516⟩ ⟨245770333989837, 245772311075910⟩)⟩
  have h1 : Encloses box1 (value 148) := by
    exact endpoint_power_boxE (n := 148) (Nat.succ_pos 147)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig148.1 FixedTrigs.trig148.2
  let box2 : Box := ⟨mulBoundsE ⟨23059328574872, 23059328574873⟩ ⟨-230583242085707, -230582257042791⟩, negBoundsE (mulBoundsE ⟨23059328574872, 23059328574873⟩ ⟨161429515218827, 161431187778700⟩)⟩
  have h2 : Encloses box2 (value 149) := by
    exact endpoint_power_boxE (n := 149) (Nat.succ_pos 148)
      (sqrt_from_checked_block FixedSqrtTable.block3_checked (by
        simp only [FixedSqrtTable.block3, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig149.1 FixedTrigs.trig149.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7611866351700, 7612275285902⟩, ⟨-6977538346172, -6977238809251⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk1_list_sound : List.Forall₂ Encloses chunkBoxes1 ((List.range' 25 25).map paired) := by
  dsimp only [chunkBoxes1]
  refine List.Forall₂.cons pair_25 ?_
  refine List.Forall₂.cons pair_26 ?_
  refine List.Forall₂.cons pair_27 ?_
  refine List.Forall₂.cons pair_28 ?_
  refine List.Forall₂.cons pair_29 ?_
  refine List.Forall₂.cons pair_30 ?_
  refine List.Forall₂.cons pair_31 ?_
  refine List.Forall₂.cons pair_32 ?_
  refine List.Forall₂.cons pair_33 ?_
  refine List.Forall₂.cons pair_34 ?_
  refine List.Forall₂.cons pair_35 ?_
  refine List.Forall₂.cons pair_36 ?_
  refine List.Forall₂.cons pair_37 ?_
  refine List.Forall₂.cons pair_38 ?_
  refine List.Forall₂.cons pair_39 ?_
  refine List.Forall₂.cons pair_40 ?_
  refine List.Forall₂.cons pair_41 ?_
  refine List.Forall₂.cons pair_42 ?_
  refine List.Forall₂.cons pair_43 ?_
  refine List.Forall₂.cons pair_44 ?_
  refine List.Forall₂.cons pair_45 ?_
  refine List.Forall₂.cons pair_46 ?_
  refine List.Forall₂.cons pair_47 ?_
  refine List.Forall₂.cons pair_48 ?_
  refine List.Forall₂.cons pair_49 ?_
  exact List.Forall₂.nil

theorem chunk1_encloses : Encloses chunkBox1 (blockValue 25 25) := by
  rw [← chunk1_eq]
  exact sum_sound chunk1_list_sound

end F8Direct.FixedEndpoint