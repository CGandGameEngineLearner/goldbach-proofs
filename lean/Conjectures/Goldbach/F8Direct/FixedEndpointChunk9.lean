import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs14
import Conjectures.Goldbach.F8Direct.FixedTrigs15

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes9 : List Box := [
  ⟨⟨13922589576122, 13922761954443⟩, ⟨4327730522998, 4327966410726⟩⟩,
  ⟨⟨-8052477712549, -8052329822096⟩, ⟨12052939015286, 12053206015598⟩⟩,
  ⟨⟨-9002837463384, -9002759446590⟩, ⟨-11253961649738, -11253795768252⟩⟩,
  ⟨⟨13468366880443, 13468574631280⟩, ⟨-4890727498978, -4890481597874⟩⟩,
  ⟨⟨38964600629, 39218106612⟩, ⟨14246506061327, 14246884578680⟩⟩,
  ⟨⟨-13248315254341, -13248126701115⟩, ⟨-5014111281175, -5013986140014⟩⟩,
  ⟨⟨9550800583005, 9550914583957⟩, ⟨-10351714222092, -10351594056731⟩⟩,
  ⟨⟨5756155643348, 5756300458470⟩, ⟨12766830576279, 12766986732752⟩⟩,
  ⟨⟨-13925359230732, -13925033616506⟩, ⟨42281456456, 42496491599⟩⟩,
  ⟨⟨5845454409035, 5845653193209⟩, ⟨-12552433550855, -12552062941888⟩⟩,
  ⟨⟨8635155011647, 8635268918310⟩, ⟨10724221094756, 10724350928692⟩⟩,
  ⟨⟨-13410907608012, -13410740451672⟩, ⟨2757708908889, 2757901719979⟩⟩,
  ⟨⟨3895131771228, 3895379982849⟩, ⟨-13045852468675, -13045629968603⟩⟩,
  ⟨⟨9424259349074, 9424421506596⟩, ⟨9720234044673, 9720400838878⟩⟩,
  ⟨⟨-13072518611196, -13072365779838⟩, ⟨3221989662532, 3222108912363⟩⟩,
  ⟨⟨4008470380273, 4008641407381⟩, ⟨-12775007985918, -12774795450016⟩⟩,
  ⟨⟨8615753891030, 8615905025316⟩, ⟨10151691651636, 10151867876537⟩⟩,
  ⟨⟨-13140850636883, -13140605784528⟩, ⟨1632244734007, 1632536522422⟩⟩,
  ⟨⟨6005782669241, 6005956623840⟩, ⟨-11719835509141, -11719667177767⟩⟩,
  ⟨⟨6085116658319, 6085239998722⟩, ⟨11597361541978, 11597470710741⟩⟩,
  ⟨⟨-12884101989818, -12883788358826⟩, ⟨-1914927219198, -1914572669585⟩⟩,
  ⟨⟨9246629207350, 9246717523739⟩, ⟨-9073142328447, -9072947397276⟩⟩,
  ⟨⟨1441532838180, 1441666946873⟩, ⟨12803295658751, 12803520708030⟩⟩,
  ⟨⟨-10802534393930, -10802393512837⟩, ⟨-6893659080596, -6893541491737⟩⟩,
  ⟨⟨12151504906481, 12151759741137⟩, ⟨-3845472707268, -3845292474212⟩⟩
]

def chunkBox9 : Box := ⟨⟨10551765474560, 10556237128726⟩, ⟨2714189427487, 2719331313042⟩⟩

private theorem chunk9_eq : sumBoxes chunkBoxes9 = chunkBox9 := by decide

private theorem pair_225 : Encloses ⟨⟨13922589576122, 13922761954443⟩, ⟨4327730522998, 4327966410726⟩⟩ (paired 225) := by
  let box1 : Box := ⟨mulBoundsE ⟨10825960642717, 10825960642718⟩ ⟨242869682686324, 242872424408088⟩, negBoundsE (mulBoundsE ⟨10825960642717, 10825960642718⟩ ⟨142271047196714, 142276410534991⟩)⟩
  have h1 : Encloses box1 (value 676) := by
    exact endpoint_power_boxE (n := 676) (Nat.succ_pos 675)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig676.1 FixedTrigs.trig676.2
  let box2 : Box := ⟨mulBoundsE ⟨10817962148354, 10817962148355⟩ ⟨-119207459902903, -119205718501803⟩, negBoundsE (mulBoundsE ⟨10817962148354, 10817962148355⟩ ⟨254985794106323, 254986564418002⟩)⟩
  have h2 : Encloses box2 (value 677) := by
    exact endpoint_power_boxE (n := 677) (Nat.succ_pos 676)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig677.1 FixedTrigs.trig677.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13922589576122, 13922761954443⟩, ⟨4327730522998, 4327966410726⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_226 : Encloses ⟨⟨-8052477712549, -8052329822096⟩, ⟨12052939015286, 12053206015598⟩⟩ (paired 226) := by
  let box1 : Box := ⟨mulBoundsE ⟨10802018201372, 10802018201373⟩ ⟨68429093016733, 68431992459003⟩, negBoundsE (mulBoundsE ⟨10802018201372, 10802018201373⟩ ⟨-273030451477151, -273029703937975⟩)⟩
  have h1 : Encloses box1 (value 679) := by
    exact endpoint_power_boxE (n := 679) (Nat.succ_pos 678)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig679.1 FixedTrigs.trig679.2
  let box2 : Box := ⟨mulBoundsE ⟨10794072618685, 10794072618686⟩ ⟨278461437440832, 278462392375362⟩, negBoundsE (mulBoundsE ⟨10794072618685, 10794072618686⟩ ⟨41071513304662, 41077727731429⟩)⟩
  have h2 : Encloses box2 (value 680) := by
    exact endpoint_power_boxE (n := 680) (Nat.succ_pos 679)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig680.1 FixedTrigs.trig680.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8052477712549, -8052329822096⟩, ⟨12052939015286, 12053206015598⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_227 : Encloses ⟨⟨-9002837463384, -9002759446590⟩, ⟨-11253961649738, -11253795768252⟩⟩ (paired 227) := by
  let box1 : Box := ⟨mulBoundsE ⟨10778233912253, 10778233912254⟩ ⟨-280997172249647, -280996886278058⟩, negBoundsE (mulBoundsE ⟨10778233912253, 10778233912254⟩ ⟨16394099184083, 16398098380601⟩)⟩
  have h1 : Encloses box1 (value 682) := by
    exact endpoint_power_boxE (n := 682) (Nat.succ_pos 681)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig682.1 FixedTrigs.trig682.2
  let box2 : Box := ⟨mulBoundsE ⟨10770340660435, 10770340660436⟩ ⟨-45922285928773, -45920533198162⟩, negBoundsE (mulBoundsE ⟨10770340660435, 10770340660436⟩ ⟨-277703941546342, -277703608482532⟩)⟩
  have h2 : Encloses box2 (value 683) := by
    exact endpoint_power_boxE (n := 683) (Nat.succ_pos 682)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig683.1 FixedTrigs.trig683.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9002837463384, -9002759446590⟩, ⟨-11253961649738, -11253795768252⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_228 : Encloses ⟨⟨13468366880443, 13468574631280⟩, ⟨-4890727498978, -4890481597874⟩⟩ (paired 228) := by
  let box1 : Box := ⟨mulBoundsE ⟨10754606041864, 10754606041865⟩ ⟨104793339449843, 104796221617200⟩, negBoundsE (mulBoundsE ⟨10754606041864, 10754606041865⟩ ⟨261239213851332, 261240322544711⟩)⟩
  have h1 : Encloses box1 (value 685) := by
    exact endpoint_power_boxE (n := 685) (Nat.succ_pos 684)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig685.1 FixedTrigs.trig685.2
  let box2 : Box := ⟨mulBoundsE ⟨10746764548994, 10746764548995⟩ ⟨-247890854996451, -247888297939708⟩, negBoundsE (mulBoundsE ⟨10746764548994, 10746764548995⟩ ⟨133334952656026, 133340283697328⟩)⟩
  have h2 : Encloses box2 (value 686) := by
    exact endpoint_power_boxE (n := 686) (Nat.succ_pos 685)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig686.1 FixedTrigs.trig686.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨13468366880443, 13468574631280⟩, ⟨-4890727498978, -4890481597874⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_229 : Encloses ⟨⟨38964600629, 39218106612⟩, ⟨14246506061327, 14246884578680⟩⟩ (paired 229) := by
  let box1 : Box := ⟨mulBoundsE ⟨10731132883194, 10731132883195⟩ ⟨210890240845231, 210894783170572⟩, negBoundsE (mulBoundsE ⟨10731132883194, 10731132883195⟩ ⟨-186423659039525, -186416855117750⟩)⟩
  have h1 : Encloses box1 (value 688) := by
    exact endpoint_power_boxE (n := 688) (Nat.succ_pos 687)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig688.1 FixedTrigs.trig688.2
  let box2 : Box := ⟨mulBoundsE ⟨10723342586063, 10723342586064⟩ ⟨210018565466533, 210020674071442⟩, negBoundsE (mulBoundsE ⟨10723342586063, 10723342586064⟩ ⟨187401540308606, 187404667073696⟩)⟩
  have h2 : Encloses box2 (value 689) := by
    exact endpoint_power_boxE (n := 689) (Nat.succ_pos 688)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig689.1 FixedTrigs.trig689.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨38964600629, 39218106612⟩, ⟨14246506061327, 14246884578680⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_230 : Encloses ⟨⟨-13248315254341, -13248126701115⟩, ⟨-5014111281175, -5013986140014⟩⟩ (paired 230) := by
  let box1 : Box := ⟨mulBoundsE ⟨10707812755198, 10707812755199⟩ ⟨-248947116186455, -248946239800633⟩, negBoundsE (mulBoundsE ⟨10707812755198, 10707812755199⟩ ⟨-131354299932082, -131352487634212⟩)⟩
  have h1 : Encloses box1 (value 691) := by
    exact endpoint_power_boxE (n := 691) (Nat.succ_pos 690)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig691.1 FixedTrigs.trig691.2
  let box2 : Box := ⟨mulBoundsE ⟨10700073099141, 10700073099142⟩ ⟨99377492369295, 99381575410424⟩, negBoundsE (mulBoundsE ⟨10700073099141, 10700073099142⟩ ⟨-263348172718151, -263346694377009⟩)⟩
  have h2 : Encloses box2 (value 692) := by
    exact endpoint_power_boxE (n := 692) (Nat.succ_pos 691)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig692.1 FixedTrigs.trig692.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13248315254341, -13248126701115⟩, ⟨-5014111281175, -5013986140014⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_231 : Encloses ⟨⟨9550800583005, 9550914583957⟩, ⟨-10351714222092, -10351594056731⟩⟩ (paired 231) := by
  let box1 : Box := ⟨mulBoundsE ⟨10684644002291, 10684644002292⟩ ⟨-29574662093556, -29571785829866⟩, negBoundsE (mulBoundsE ⟨10684644002291, 10684644002292⟩ ⟨279916930971970, 279917283548039⟩)⟩
  have h1 : Encloses box1 (value 694) := by
    exact endpoint_power_boxE (n := 694) (Nat.succ_pos 693)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig694.1 FixedTrigs.trig694.2
  let box2 : Box := ⟨mulBoundsE ⟨10676954441020, 10676954441021⟩ ⟨-281382437359289, -281382310304238⟩, negBoundsE (mulBoundsE ⟨10676954441020, 10676954441021⟩ ⟨7218163723261, 7220978794873⟩)⟩
  have h2 : Encloses box2 (value 695) := by
    exact endpoint_power_boxE (n := 695) (Nat.succ_pos 694)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig695.1 FixedTrigs.trig695.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9550800583005, 9550914583957⟩, ⟨-10351714222092, -10351594056731⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_232 : Encloses ⟨⟨5756155643348, 5756300458470⟩, ⟨12766830576279, 12766986732752⟩⟩ (paired 232) := by
  let box1 : Box := ⟨mulBoundsE ⟨10661624993860, 10661624993861⟩ ⟨269423270080147, 269424136498734⟩, negBoundsE (mulBoundsE ⟨10661624993860, 10661624993861⟩ ⟨-81481674095487, -81478819503119⟩)⟩
  have h1 : Encloses box1 (value 697) := by
    exact endpoint_power_boxE (n := 697) (Nat.succ_pos 696)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig697.1 FixedTrigs.trig697.2
  let box2 : Box := ⟨mulBoundsE ⟨10653984989300, 10653984989301⟩ ⟨117537669840428, 117540628771019⟩, negBoundsE (mulBoundsE ⟨10653984989300, 10653984989301⟩ ⟨255758453140239, 255759722106309⟩)⟩
  have h2 : Encloses box2 (value 698) := by
    exact endpoint_power_boxE (n := 698) (Nat.succ_pos 697)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig698.1 FixedTrigs.trig698.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5756155643348, 5756300458470⟩, ⟨12766830576279, 12766986732752⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_233 : Encloses ⟨⟨-13925359230732, -13925033616506⟩, ⟨42281456456, 42496491599⟩⟩ (paired 233) := by
  let box1 : Box := ⟨mulBoundsE ⟨10638754123772, 10638754123773⟩ ⟨-183722343278221, -183715620364412⟩, negBoundsE (mulBoundsE ⟨10638754123772, 10638754123773⟩ ⟨-213252063549403, -213247640447787⟩)⟩
  have h1 : Encloses box1 (value 700) := by
    exact endpoint_power_boxE (n := 700) (Nat.succ_pos 699)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig700.1 FixedTrigs.trig700.2
  let box2 : Box := ⟨mulBoundsE ⟨10631163145907, 10631163145908⟩ ⟨184838024981742, 184839918361461⟩, negBoundsE (mulBoundsE ⟨10631163145907, 10631163145908⟩ ⟨-212280444882050, -212279177784557⟩)⟩
  have h2 : Encloses box2 (value 701) := by
    exact endpoint_power_boxE (n := 701) (Nat.succ_pos 700)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig701.1 FixedTrigs.trig701.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13925359230732, -13925033616506⟩, ⟨42281456456, 42496491599⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_234 : Encloses ⟨⟨5845454409035, 5845653193209⟩, ⟨-12552433550855, -12552062941888⟩⟩ (paired 234) := by
  let box1 : Box := ⟨mulBoundsE ⟨10616029809914, 10616029809915⟩ ⟨-115756777335322, -115753879238213⟩, negBoundsE (mulBoundsE ⟨10616029809914, 10616029809915⟩ ⟨256570754502971, 256571980000292⟩)⟩
  have h1 : Encloses box1 (value 703) := by
    exact endpoint_power_boxE (n := 703) (Nat.succ_pos 702)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig703.1 FixedTrigs.trig703.2
  let box2 : Box := ⟨mulBoundsE ⟨10608487336628, 10608487336629⟩ ⟨-270938884858609, -270936510676155⟩, negBoundsE (mulBoundsE ⟨10608487336628, 10608487336629⟩ ⟨-76299299573252, -76290692574890⟩)⟩
  have h2 : Encloses box2 (value 704) := by
    exact endpoint_power_boxE (n := 704) (Nat.succ_pos 703)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig704.1 FixedTrigs.trig704.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5845454409035, 5845653193209⟩, ⟨-12552433550855, -12552062941888⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_235 : Encloses ⟨⟨8635155011647, 8635268918310⟩, ⟨10724221094756, 10724350928692⟩⟩ (paired 235) := by
  let box1 : Box := ⟨mulBoundsE ⟨10593450493723, 10593450493724⟩ ⟨281346360463590, 281346501829772⟩, negBoundsE (mulBoundsE ⟨10593450493723, 10593450493724⟩ ⟨-8507209860719, -8504338371094⟩)⟩
  have h1 : Encloses box1 (value 706) := by
    exact endpoint_power_boxE (n := 706) (Nat.succ_pos 705)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig706.1 FixedTrigs.trig706.2
  let box2 : Box := ⟨mulBoundsE ⟨10585956010653, 10585956010654⟩ ⟨51938447551779, 51941334803408⟩, negBoundsE (mulBoundsE ⟨10585956010653, 10585956010654⟩ ⟨276641013095407, 276641591788538⟩)⟩
  have h2 : Encloses box2 (value 707) := by
    exact endpoint_power_boxE (n := 707) (Nat.succ_pos 706)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig707.1 FixedTrigs.trig707.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8635155011647, 8635268918310⟩, ⟨10724221094756, 10724350928692⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_236 : Encloses ⟨⟨-13410907608012, -13410740451672⟩, ⟨2757708908889, 2757901719979⟩⟩ (paired 236) := by
  let box1 : Box := ⟨mulBoundsE ⟨10571014639748, 10571014639749⟩ ⟨-135520689645710, -135518872558292⟩, negBoundsE (mulBoundsE ⟨10571014639748, 10571014639749⟩ ⟨-246703819795275, -246702914993739⟩)⟩
  have h1 : Encloses box1 (value 709) := by
    exact endpoint_power_boxE (n := 709) (Nat.succ_pos 708)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig709.1 FixedTrigs.trig709.2
  let box2 : Box := ⟨mulBoundsE ⟨10563567640134, 10563567640135⟩ ⟨221725836414643, 221728472064760⟩, negBoundsE (mulBoundsE ⟨10563567640134, 10563567640135⟩ ⟨-173395403670566, -173391171499480⟩)⟩
  have h2 : Encloses box2 (value 710) := by
    exact endpoint_power_boxE (n := 710) (Nat.succ_pos 709)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig710.1 FixedTrigs.trig710.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13410907608012, -13410740451672⟩, ⟨2757708908889, 2757901719979⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_237 : Encloses ⟨⟨3895131771228, 3895379982849⟩, ⟨-13045852468675, -13045629968603⟩⟩ (paired 237) := by
  let box1 : Box := ⟨mulBoundsE ⟨10548720735200, 10548720735201⟩ ⟨-153897107466188, -153891697271650⟩, negBoundsE (mulBoundsE ⟨10548720735200, 10548720735201⟩ ⟨235677685337594, 235680673396098⟩)⟩
  have h1 : Encloses box1 (value 712) := by
    exact endpoint_power_boxE (n := 712) (Nat.succ_pos 711)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig712.1 FixedTrigs.trig712.2
  let box2 : Box := ⟨mulBoundsE ⟨10541320719743, 10541320719744⟩ ⟨-258014398787962, -258013185018987⟩, negBoundsE (mulBoundsE ⟨10541320719743, 10541320719744⟩ ⟨-112505011941238, -112502060887216⟩)⟩
  have h2 : Encloses box2 (value 713) := by
    exact endpoint_power_boxE (n := 713) (Nat.succ_pos 712)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig713.1 FixedTrigs.trig713.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3895131771228, 3895379982849⟩, ⟨-13045852468675, -13045629968603⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_238 : Encloses ⟨⟨9424259349074, 9424421506596⟩, ⟨9720234044673, 9720400838878⟩⟩ (paired 238) := by
  let box1 : Box := ⟨mulBoundsE ⟨10526567289533, 10526567289534⟩ ⟨280771400393208, 280771735338846⟩, negBoundsE (mulBoundsE ⟨10526567289533, 10526567289534⟩ ⟨19884909850436, 19888910104310⟩)⟩
  have h1 : Encloses box1 (value 715) := by
    exact endpoint_power_boxE (n := 715) (Nat.succ_pos 714)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig715.1 FixedTrigs.trig715.2
  let box2 : Box := ⟨mulBoundsE ⟨10519213766253, 10519213766254⟩ ⟨28787678213645, 28791682073332⟩, negBoundsE (mulBoundsE ⟨10519213766253, 10519213766254⟩ ⟨279998550017501, 279999010075916⟩)⟩
  have h2 : Encloses box2 (value 716) := by
    exact endpoint_power_boxE (n := 716) (Nat.succ_pos 715)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig716.1 FixedTrigs.trig716.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9424259349074, 9424421506596⟩, ⟨9720234044673, 9720400838878⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_239 : Encloses ⟨⟨-13072518611196, -13072365779838⟩, ⟨3221989662532, 3222108912363⟩⟩ (paired 239) := by
  let box1 : Box := ⟨mulBoundsE ⟨10504552834019, 10504552834020⟩ ⟨-123610941803474, -123607972762862⟩, negBoundsE (mulBoundsE ⟨10504552834019, 10504552834020⟩ ⟨-252881795497228, -252880459313444⟩)⟩
  have h1 : Encloses box1 (value 718) := by
    exact endpoint_power_boxE (n := 718) (Nat.succ_pos 717)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig718.1 FixedTrigs.trig718.2
  let box2 : Box := ⟨mulBoundsE ⟨10497245318120, 10497245318121⟩ ⟨226830687545216, 226831814484497⟩, negBoundsE (mulBoundsE ⟨10497245318120, 10497245318121⟩ ⟨-166661502833085, -166659642361240⟩)⟩
  have h2 : Encloses box2 (value 719) := by
    exact endpoint_power_boxE (n := 719) (Nat.succ_pos 718)
      (sqrt_from_checked_block FixedSqrtTable.block14_checked (by
        simp only [FixedSqrtTable.block14, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig719.1 FixedTrigs.trig719.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13072518611196, -13072365779838⟩, ⟨3221989662532, 3222108912363⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_240 : Encloses ⟨⟨4008470380273, 4008641407381⟩, ⟨-12775007985918, -12774795450016⟩⟩ (paired 240) := by
  let box1 : Box := ⟨mulBoundsE ⟨10482675921344, 10482675921345⟩ ⟨-152681368909198, -152678341084887⟩, negBoundsE (mulBoundsE ⟨10482675921344, 10482675921345⟩ ⟨236466973389017, 236468643945641⟩)⟩
  have h1 : Encloses box1 (value 721) := by
    exact endpoint_power_boxE (n := 721) (Nat.succ_pos 720)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig721.1 FixedTrigs.trig721.2
  let box2 : Box := ⟨mulBoundsE ⟨10475413935075, 10475413935076⟩ ⟨-260496609823478, -260495044238628⟩, negBoundsE (mulBoundsE ⟨10475413935075, 10475413935076⟩ ⟨-106632627807889, -106628588670736⟩)⟩
  have h2 : Encloses box2 (value 722) := by
    exact endpoint_power_boxE (n := 722) (Nat.succ_pos 721)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig722.1 FixedTrigs.trig722.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4008470380273, 4008641407381⟩, ⟨-12775007985918, -12774795450016⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_241 : Encloses ⟨⟨8615753891030, 8615905025316⟩, ⟨10151691651636, 10151867876537⟩⟩ (paired 241) := by
  let box1 : Box := ⟨mulBoundsE ⟨10460935125204, 10460935125205⟩ ⟨281450436265337, 281450544539521⟩, negBoundsE (mulBoundsE ⟨10460935125204, 10460935125205⟩ ⟨3710677399560, 3714674474925⟩)⟩
  have h1 : Encloses box1 (value 724) := by
    exact endpoint_power_boxE (n := 724) (Nat.succ_pos 723)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig724.1 FixedTrigs.trig724.2
  let box2 : Box := ⟨mulBoundsE ⟨10453718197732, 10453718197733⟩ ⟨49654506771784, 49658467837980⟩, negBoundsE (mulBoundsE ⟨10453718197732, 10453718197733⟩ ⟨277059902049030, 277060647214802⟩)⟩
  have h2 : Encloses box2 (value 725) := by
    exact endpoint_power_boxE (n := 725) (Nat.succ_pos 724)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig725.1 FixedTrigs.trig725.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8615753891030, 8615905025316⟩, ⟨10151691651636, 10151867876537⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_242 : Encloses ⟨⟨-13140850636883, -13140605784528⟩, ⟨1632244734007, 1632536522422⟩⟩ (paired 242) := by
  let box1 : Box := ⟨mulBoundsE ⟨10439329039917, 10439329039918⟩ ⟨-150496236095964, -150494399923775⟩, negBoundsE (mulBoundsE ⟨10439329039917, 10439329039918⟩ ⟨-237864587456017, -237863578179937⟩)⟩
  have h1 : Encloses box1 (value 727) := by
    exact endpoint_power_boxE (n := 727) (Nat.succ_pos 726)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig727.1 FixedTrigs.trig727.2
  let box2 : Box := ⟨mulBoundsE ⟨10432156707198, 10432156707199⟩ ⟨203955060052622, 203959829095667⟩, negBoundsE (mulBoundsE ⟨10432156707198, 10432156707199⟩ ⟨-193986743828817, -193979880917011⟩)⟩
  have h2 : Encloses box2 (value 728) := by
    exact endpoint_power_boxE (n := 728) (Nat.succ_pos 727)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig728.1 FixedTrigs.trig728.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-13140850636883, -13140605784528⟩, ⟨1632244734007, 1632536522422⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_243 : Encloses ⟨⟨6005782669241, 6005956623840⟩, ⟨-11719835509141, -11719667177767⟩⟩ (paired 243) := by
  let box1 : Box := ⟨mulBoundsE ⟨10417856280041, 10417856280042⟩ ⟨-112807056730846, -112803005043479⟩, negBoundsE (mulBoundsE ⟨10417856280041, 10417856280042⟩ ⟨257881290359214, 257882948506696⟩)⟩
  have h1 : Encloses box1 (value 730) := by
    exact endpoint_power_boxE (n := 730) (Nat.succ_pos 729)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig730.1 FixedTrigs.trig730.2
  let box2 : Box := ⟨mulBoundsE ⟨10410728084694, 10410728084695⟩ ⟨-275263360257484, -275262711506601⟩, negBoundsE (mulBoundsE ⟨10410728084694, 10410728084695⟩ ⟨-58809809207468, -58806917313052⟩)⟩
  have h2 : Encloses box2 (value 731) := by
    exact endpoint_power_boxE (n := 731) (Nat.succ_pos 730)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig731.1 FixedTrigs.trig731.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6005782669241, 6005956623840⟩, ⟨-11719835509141, -11719667177767⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_244 : Encloses ⟨⟨6085116658319, 6085239998722⟩, ⟨11597361541978, 11597470710741⟩⟩ (paired 244) := by
  let box1 : Box := ⟨mulBoundsE ⟨10396515479999, 10396515480000⟩ ⟨275926998190984, 275927390353362⟩, negBoundsE (mulBoundsE ⟨10396515479999, 10396515480000⟩ ⟨-55609744129442, -55607987813997⟩)⟩
  have h1 : Encloses box1 (value 733) := by
    exact endpoint_power_boxE (n := 733) (Nat.succ_pos 732)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig733.1 FixedTrigs.trig733.2
  let box2 : Box := ⟨mulBoundsE ⟨10389430971183, 10389430971184⟩ ⟨111251578787329, 111254527949219⟩, negBoundsE (mulBoundsE ⟨10389430971183, 10389430971184⟩ ⟨258554849756871, 258556049891278⟩)⟩
  have h2 : Encloses box2 (value 734) := by
    exact endpoint_power_boxE (n := 734) (Nat.succ_pos 733)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig734.1 FixedTrigs.trig734.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6085116658319, 6085239998722⟩, ⟨11597361541978, 11597470710741⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_245 : Encloses ⟨⟨-12884101989818, -12883788358826⟩, ⟨-1914927219198, -1914572669585⟩⟩ (paired 245) := by
  let box1 : Box := ⟨mulBoundsE ⟨10375305293718, 10375305293719⟩ ⟨-207111194775859, -207105689323839⟩, negBoundsE (mulBoundsE ⟨10375305293718, 10375305293719⟩ ⟨-190619504594968, -190611435925271⟩)⟩
  have h1 : Encloses box1 (value 736) := by
    exact endpoint_power_boxE (n := 736) (Nat.succ_pos 735)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig736.1 FixedTrigs.trig736.2
  let box2 : Box := ⟨mulBoundsE ⟨10368264027014, 10368264027015⟩ ⟨142519448732702, 142522453915592⟩, negBoundsE (mulBoundsE ⟨10368264027014, 10368264027015⟩ ⟨-242726837208935, -242725286136227⟩)⟩
  have h2 : Encloses box2 (value 737) := by
    exact endpoint_power_boxE (n := 737) (Nat.succ_pos 736)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig737.1 FixedTrigs.trig737.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-12884101989818, -12883788358826⟩, ⟨-1914927219198, -1914572669585⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_246 : Encloses ⟨⟨9246629207350, 9246717523739⟩, ⟨-9073142328447, -9072947397276⟩⟩ (paired 246) := by
  let box1 : Box := ⟨mulBoundsE ⟨10354224394267, 10354224394268⟩ ⟨-27924126685146, -27922378743432⟩, negBoundsE (mulBoundsE ⟨10354224394267, 10354224394268⟩ ⟨280086400420689, 280086624532887⟩)⟩
  have h1 : Encloses box1 (value 739) := by
    exact endpoint_power_boxE (n := 739) (Nat.succ_pos 738)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig739.1 FixedTrigs.trig739.2
  let box2 : Box := ⟨mulBoundsE ⟨10347225931559, 10347225931560⟩ ⟨-279479175761986, -279478522420504⟩, negBoundsE (mulBoundsE ⟨10347225931559, 10347225931560⟩ ⟨33459908669714, 33464987107003⟩)⟩
  have h2 : Encloses box2 (value 740) := by
    exact endpoint_power_boxE (n := 740) (Nat.succ_pos 739)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig740.1 FixedTrigs.trig740.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9246629207350, 9246717523739⟩, ⟨-9073142328447, -9072947397276⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_247 : Encloses ⟨⟨1441532838180, 1441666946873⟩, ⟨12803295658751, 12803520708030⟩⟩ (paired 247) := by
  let box1 : Box := ⟨mulBoundsE ⟨10333271473515, 10333271473516⟩ ⟨238225455494596, 238227725876075⟩, negBoundsE (mulBoundsE ⟨10333271473515, 10333271473516⟩ ⟨-149922929912071, -149918722435268⟩)⟩
  have h1 : Encloses box1 (value 742) := by
    exact endpoint_power_boxE (n := 742) (Nat.succ_pos 741)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig742.1 FixedTrigs.trig742.2
  let box2 : Box := ⟨mulBoundsE ⟨10326315382876, 10326315382877⟩ ⟨199091207025280, 199092590652581⟩, negBoundsE (mulBoundsE ⟨10326315382876, 10326315382877⟩ ⟨198972858497818, 198974782585832⟩)⟩
  have h2 : Encloses box2 (value 743) := by
    exact endpoint_power_boxE (n := 743) (Nat.succ_pos 742)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig743.1 FixedTrigs.trig743.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1441532838180, 1441666946873⟩, ⟨12803295658751, 12803520708030⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_248 : Encloses ⟨⟨-10802534393930, -10802393512837⟩, ⟨-6893659080596, -6893541491737⟩⟩ (paired 248) := by
  let box1 : Box := ⟨mulBoundsE ⟨10312445241783, 10312445241784⟩ ⟨-266133889713754, -266132918450263⟩, negBoundsE (mulBoundsE ⟨10312445241783, 10312445241784⟩ ⟨-91659349791906, -91656484165713⟩)⟩
  have h1 : Encloses box1 (value 745) := by
    exact endpoint_power_boxE (n := 745) (Nat.succ_pos 744)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig745.1 FixedTrigs.trig745.2
  let box2 : Box := ⟨mulBoundsE ⟨10305531097364, 10305531097365⟩ ⟨28734308896209, 28737184866370⟩, negBoundsE (mulBoundsE ⟨10305531097364, 10305531097365⟩ ⟨-280004492336453, -280004148180716⟩)⟩
  have h2 : Encloses box2 (value 746) := by
    exact endpoint_power_boxE (n := 746) (Nat.succ_pos 745)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig746.1 FixedTrigs.trig746.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10802534393930, -10802393512837⟩, ⟨-6893659080596, -6893541491737⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_249 : Encloses ⟨⟨12151504906481, 12151759741137⟩, ⟨-3845472707268, -3845292474212⟩⟩ (paired 249) := by
  let box1 : Box := ⟨mulBoundsE ⟨10291744427516, 10291744427517⟩ ⟨99666421309013, 99671655525743⟩, negBoundsE (mulBoundsE ⟨10291744427516, 10291744427517⟩ ⟨263237056123238, 263238946334430⟩)⟩
  have h1 : Encloses box1 (value 748) := by
    exact endpoint_power_boxE (n := 748) (Nat.succ_pos 747)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig748.1 FixedTrigs.trig748.2
  let box2 : Box := ⟨mulBoundsE ⟨10284871809436, 10284871809437⟩ ⟨-232829453702486, -232827717136637⟩, negBoundsE (mulBoundsE ⟨10284871809436, 10284871809437⟩ ⟨158172473946734, 158175515066183⟩)⟩
  have h2 : Encloses box2 (value 749) := by
    exact endpoint_power_boxE (n := 749) (Nat.succ_pos 748)
      (sqrt_from_checked_block FixedSqrtTable.block15_checked (by
        simp only [FixedSqrtTable.block15, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig749.1 FixedTrigs.trig749.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨12151504906481, 12151759741137⟩, ⟨-3845472707268, -3845292474212⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk9_list_sound : List.Forall₂ Encloses chunkBoxes9 ((List.range' 225 25).map paired) := by
  dsimp only [chunkBoxes9]
  refine List.Forall₂.cons pair_225 ?_
  refine List.Forall₂.cons pair_226 ?_
  refine List.Forall₂.cons pair_227 ?_
  refine List.Forall₂.cons pair_228 ?_
  refine List.Forall₂.cons pair_229 ?_
  refine List.Forall₂.cons pair_230 ?_
  refine List.Forall₂.cons pair_231 ?_
  refine List.Forall₂.cons pair_232 ?_
  refine List.Forall₂.cons pair_233 ?_
  refine List.Forall₂.cons pair_234 ?_
  refine List.Forall₂.cons pair_235 ?_
  refine List.Forall₂.cons pair_236 ?_
  refine List.Forall₂.cons pair_237 ?_
  refine List.Forall₂.cons pair_238 ?_
  refine List.Forall₂.cons pair_239 ?_
  refine List.Forall₂.cons pair_240 ?_
  refine List.Forall₂.cons pair_241 ?_
  refine List.Forall₂.cons pair_242 ?_
  refine List.Forall₂.cons pair_243 ?_
  refine List.Forall₂.cons pair_244 ?_
  refine List.Forall₂.cons pair_245 ?_
  refine List.Forall₂.cons pair_246 ?_
  refine List.Forall₂.cons pair_247 ?_
  refine List.Forall₂.cons pair_248 ?_
  refine List.Forall₂.cons pair_249 ?_
  exact List.Forall₂.nil

theorem chunk9_encloses : Encloses chunkBox9 (blockValue 225 25) := by
  rw [← chunk9_eq]
  exact sum_sound chunk9_list_sound

end F8Direct.FixedEndpoint