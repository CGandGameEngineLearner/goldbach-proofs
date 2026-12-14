import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs20
import Conjectures.Goldbach.F8Direct.FixedTrigs21

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes13 : List Box := [
  ⟨⟨-5987835421931, -5987730696014⟩, ⟨-6484907250436, -6484686684403⟩⟩,
  ⟨⟨5467404730880, 5467625906445⟩, ⟨6880376707665, 6880549476598⟩⟩,
  ⟨⟨-4853754071004, -4853687507730⟩, ⟨-7280981864069, -7280862800742⟩⟩,
  ⟨⟨4140133188320, 4140270280534⟩, ⟨7666243338856, 7666408007371⟩⟩,
  ⟨⟨-3323222892630, -3323102738806⟩, ⟨-8013923947843, -8013697417599⟩⟩,
  ⟨⟨2402169738824, 2402442253392⟩, ⟨8297558858869, 8297799158831⟩⟩,
  ⟨⟨-1382070483770, -1381964928829⟩, ⟨-8489973225937, -8489746285616⟩⟩,
  ⟨⟨272523346655, 272599514819⟩, ⟨8560624846204, 8560777260862⟩⟩,
  ⟨⟨908687810089, 908880403139⟩, ⟨-8480351951977, -8479974781205⟩⟩,
  ⟨⟨-2136823758869, -2136722936776⟩, ⟨8219331915337, 8219558587354⟩⟩,
  ⟨⟨3377512711472, 3377619226004⟩, ⟨-7753135048452, -7752983846399⟩⟩,
  ⟨⟨-4588628592519, -4588559553765⟩, ⟨7061237913057, 7061392114563⟩⟩,
  ⟨⟨5719013926885, 5719195012517⟩, ⟨-6133184352487, -6133074660465⟩⟩,
  ⟨⟨-6711656040496, -6711458188113⟩, ⟨4968913246255, 4969098818862⟩⟩,
  ⟨⟨7503962264785, 7504087642279⟩, ⟨-3583971993167, -3583907892471⟩⟩,
  ⟨⟨-8033803993592, -8033612444580⟩, ⟨2009890331658, 2009997364148⟩⟩,
  ⟨⟨8241298861883, 8241811496413⟩, ⟨-297915727337, -297681510315⟩⟩,
  ⟨⟨-8077989950983, -8077767098127⟩, ⟨-1482456893334, -1482357179704⟩⟩,
  ⟨⟨7508614127454, 7508753521517⟩, ⟨3242327026409, 3242466987595⟩⟩,
  ⟨⟨-6522317801931, -6522166127210⟩, ⟨-4878937808850, -4878860261140⟩⟩,
  ⟨⟨5135179427854, 5135304623731⟩, ⟨6279098802900, 6279296049528⟩⟩,
  ⟨⟨-3397819377238, -3397569831953⟩, ⟨-7329242083568, -7329037195805⟩⟩,
  ⟨⟨1395570399541, 1395657532432⟩, ⟨7923304830659, 7923490375072⟩⟩,
  ⟨⟨749438015514, 749544723676⟩, ⟨-7977533062767, -7977311724787⟩⟩,
  ⟨⟨-2885295090513, -2885115537827⟩, ⟨7440027241797, 7440196284772⟩⟩
]

def chunkBox13 : Box := ⟨⟨-5079708925320, -5075665452832⟩, ⟨362419849442, 366848244905⟩⟩

private theorem chunk13_eq : sumBoxes chunkBoxes13 = chunkBox13 := by decide

private theorem pair_325 : Encloses ⟨⟨-5987835421931, -5987730696014⟩, ⟨-6484907250436, -6484686684403⟩⟩ (paired 325) := by
  let box1 : Box := ⟨mulBoundsE ⟨9009794449304, 9009794449305⟩ ⟨-273864378092754, -273862878431192⟩, negBoundsE (mulBoundsE ⟨9009794449304, 9009794449305⟩ ⟨-65017578738931, -65011273755147⟩)⟩
  have h1 : Encloses box1 (value 976) := by
    exact endpoint_power_boxE (n := 976) (Nat.succ_pos 975)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig976.1 FixedTrigs.trig976.2
  let box2 : Box := ⟨mulBoundsE ⟨9005182319772, 9005182319773⟩ ⟨-86844647446174, -86842874458018⟩, negBoundsE (mulBoundsE ⟨9005182319772, 9005182319773⟩ ⟨-267743311028187, -267742725008903⟩)⟩
  have h2 : Encloses box2 (value 977) := by
    exact endpoint_power_boxE (n := 977) (Nat.succ_pos 976)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig977.1 FixedTrigs.trig977.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5987835421931, -5987730696014⟩, ⟨-6484907250436, -6484686684403⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_326 : Encloses ⟨⟨5467404730880, 5467625906445⟩, ⟨6880376707665, 6880549476598⟩⟩ (paired 326) := by
  let box1 : Box := ⟨mulBoundsE ⟨8995979269520, 8995979269521⟩ ⟨277854995400059, 277855512633864⟩, negBoundsE (mulBoundsE ⟨8995979269520, 8995979269521⟩ ⟨44994311362546, 44997251073257⟩)⟩
  have h1 : Encloses box1 (value 979) := by
    exact endpoint_power_boxE (n := 979) (Nat.succ_pos 978)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig979.1 FixedTrigs.trig979.2
  let box2 : Box := ⟨mulBoundsE ⟨8991388312717, 8991388312718⟩ ⟨106833619402097, 106840025794485⟩, negBoundsE (mulBoundsE ⟨8991388312717, 8991388312718⟩ ⟨260410086847161, 260412554158443⟩)⟩
  have h2 : Encloses box2 (value 980) := by
    exact endpoint_power_boxE (n := 980) (Nat.succ_pos 979)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig980.1 FixedTrigs.trig980.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5467404730880, 5467625906445⟩, ⟨6880376707665, 6880549476598⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_327 : Encloses ⟨⟨-4853754071004, -4853687507730⟩, ⟨-7280981864069, -7280862800742⟩⟩ (paired 327) := by
  let box1 : Box := ⟨mulBoundsE ⟨8982227446036, 8982227446037⟩ ⟨-280605672273328, -280605394684175⟩, negBoundsE (mulBoundsE ⟨8982227446036, 8982227446037⟩ ⟨-22107931352365, -22105057390624⟩)⟩
  have h1 : Encloses box1 (value 982) := by
    exact endpoint_power_boxE (n := 982) (Nat.succ_pos 981)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig982.1 FixedTrigs.trig982.2
  let box2 : Box := ⟨mulBoundsE ⟨8977657500461, 8977657500462⟩ ⟨-128571389516607, -128569580300093⟩, negBoundsE (mulBoundsE ⟨8977657500461, 8977657500462⟩ ⟨-250395702185563, -250394844637985⟩)⟩
  have h2 : Encloses box2 (value 983) := by
    exact endpoint_power_boxE (n := 983) (Nat.succ_pos 982)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig983.1 FixedTrigs.trig983.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4853754071004, -4853687507730⟩, ⟨-7280981864069, -7280862800742⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_328 : Encloses ⟨⟨4140133188320, 4140270280534⟩, ⟨7666243338856, 7666408007371⟩⟩ (paired 328) := by
  let box1 : Box := ⟨mulBoundsE ⟨8968538496076, 8968538496077⟩ ⟨281452442558867, 281452534434884⟩, negBoundsE (mulBoundsE ⟨8968538496076, 8968538496077⟩ ⟨-3559416907839, -3556545767685⟩)⟩
  have h1 : Encloses box1 (value 985) := by
    exact endpoint_power_boxE (n := 985) (Nat.succ_pos 984)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig985.1 FixedTrigs.trig985.2
  let box2 : Box := ⟨mulBoundsE ⟨8963989401948, 8963989401949⟩ ⟨151588243602068, 151592456462148⟩, negBoundsE (mulBoundsE ⟨8963989401948, 8963989401949⟩ ⟨237166573085263, 237168871184172⟩)⟩
  have h2 : Encloses box2 (value 986) := by
    exact endpoint_power_boxE (n := 986) (Nat.succ_pos 985)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig986.1 FixedTrigs.trig986.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4140133188320, 4140270280534⟩, ⟨7666243338856, 7666408007371⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_329 : Encloses ⟨⟨-3323222892630, -3323102738806⟩, ⟨-8013923947843, -8013697417599⟩⟩ (paired 329) := by
  let box1 : Box := ⟨mulBoundsE ⟨8954911941997, 8954911941998⟩ ⟨-279674506862063, -279673877148077⟩, negBoundsE (mulBoundsE ⟨8954911941997, 8954911941998⟩ ⟨31785934759565, 31791068447979⟩)⟩
  have h1 : Encloses box1 (value 988) := by
    exact endpoint_power_boxE (n := 988) (Nat.succ_pos 987)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig988.1 FixedTrigs.trig988.2
  let box2 : Box := ⟨mulBoundsE ⟨8950383541231, 8950383541232⟩ ⟨-175309210951314, -175306062342060⟩, negBoundsE (mulBoundsE ⟨8950383541231, 8950383541232⟩ ⟨-220217695588823, -220215707867663⟩)⟩
  have h2 : Encloses box2 (value 989) := by
    exact endpoint_power_boxE (n := 989) (Nat.succ_pos 988)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig989.1 FixedTrigs.trig989.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3323222892630, -3323102738806⟩, ⟨-8013923947843, -8013697417599⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_330 : Encloses ⟨⟨2402169738824, 2402442253392⟩, ⟨8297558858869, 8297799158831⟩⟩ (paired 330) := by
  let box1 : Box := ⟨mulBoundsE ⟨8941347311223, 8941347311224⟩ ⟨274509152723198, 274509585524745⟩, negBoundsE (mulBoundsE ⟨8941347311223, 8941347311224⟩ ⟨-62232453385542, -62230694200353⟩)⟩
  have h1 : Encloses box1 (value 991) := by
    exact endpoint_power_boxE (n := 991) (Nat.succ_pos 990)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig991.1 FixedTrigs.trig991.2
  let box2 : Box := ⟨mulBoundsE ⟨8936839447407, 8936839447408⟩ ⟨198980655026863, 198988805134308⟩, negBoundsE (mulBoundsE ⟨8936839447407, 8936839447408⟩ ⟨199078090947244, 199083899369774⟩)⟩
  have h2 : Encloses box2 (value 992) := by
    exact endpoint_power_boxE (n := 992) (Nat.succ_pos 991)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig992.1 FixedTrigs.trig992.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2402169738824, 2402442253392⟩, ⟨8297558858869, 8297799158831⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_331 : Encloses ⟨⟨-1382070483770, -1381964928829⟩, ⟨-8489973225937, -8489746285616⟩⟩ (paired 331) := by
  let box1 : Box := ⟨mulBoundsE ⟨8927844136172, 8927844136173⟩ ⟨-265188127347876, -265186723870653⟩, negBoundsE (mulBoundsE ⟨8927844136172, 8927844136173⟩ ⟨94357868650771, 94361942819237⟩)⟩
  have h1 : Encloses box1 (value 994) := by
    exact endpoint_power_boxE (n := 994) (Nat.succ_pos 993)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig994.1 FixedTrigs.trig994.2
  let box2 : Box := ⟨mulBoundsE ⟨8923356654543, 8923356654544⟩ ⟨-221727906676737, -221725981274851⟩, negBoundsE (mulBoundsE ⟨8923356654543, 8923356654544⟩ ⟨-173395097614944, -173392015313001⟩)⟩
  have h2 : Encloses box2 (value 995) := by
    exact endpoint_power_boxE (n := 995) (Nat.succ_pos 994)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig995.1 FixedTrigs.trig995.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1382070483770, -1381964928829⟩, ⟨-8489973225937, -8489746285616⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_332 : Encloses ⟨⟨272523346655, 272599514819⟩, ⟨8560624846204, 8560777260862⟩⟩ (paired 332) := by
  let box1 : Box := ⟨mulBoundsE ⟨8914401954190, 8914401954191⟩ ⟨250968695726185, 250969545697567⟩, negBoundsE (mulBoundsE ⟨8914401954190, 8914401954191⟩ ⟨-127447610443822, -127445802445555⟩)⟩
  have h1 : Encloses box1 (value 997) := by
    exact endpoint_power_boxE (n := 997) (Nat.succ_pos 996)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig997.1 FixedTrigs.trig997.2
  let box2 : Box := ⟨mulBoundsE ⟨8909934701614, 8909934701615⟩ ⟨242483647622329, 242485203463663⟩, negBoundsE (mulBoundsE ⟨8909934701614, 8909934701615⟩ ⟨142930179792390, 142933185840032⟩)⟩
  have h2 : Encloses box2 (value 998) := by
    exact endpoint_power_boxE (n := 998) (Nat.succ_pos 997)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig998.1 FixedTrigs.trig998.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨272523346655, 272599514819⟩, ⟨8560624846204, 8560777260862⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_333 : Encloses ⟨⟨908687810089, 908880403139⟩, ⟨-8480351951977, -8479974781205⟩⟩ (paired 333) := by
  let box1 : Box := ⟨mulBoundsE ⟨8901020307485, 8901020307486⟩ ⟨-231200758252422, -231196292459011⟩, negBoundsE (mulBoundsE ⟨8901020307485, 8901020307486⟩ ⟨160543317462426, 160551090023089⟩)⟩
  have h1 : Encloses box1 (value 1000) := by
    exact endpoint_power_boxE (n := 1000) (Nat.succ_pos 999)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig1000.1 FixedTrigs.trig1000.2
  let box2 : Box := ⟨mulBoundsE ⟨8896573132434, 8896573132435⟩ ⟨-260067550736322, -260065925390775⟩, negBoundsE (mulBoundsE ⟨8896573132434, 8896573132435⟩ ⟨-107674982404580, -107670825701487⟩)⟩
  have h2 : Encloses box2 (value 1001) := by
    exact endpoint_power_boxE (n := 1001) (Nat.succ_pos 1000)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig1001.1 FixedTrigs.trig1001.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨908687810089, 908880403139⟩, ⟨-8480351951977, -8479974781205⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_334 : Encloses ⟨⟨-2136823758869, -2136722936776⟩, ⟨8219331915337, 8219558587354⟩⟩ (paired 334) := by
  let box1 : Box := ⟨mulBoundsE ⟨8887698743061, 8887698743062⟩ ⟨205364888060662, 205367065911716⟩, negBoundsE (mulBoundsE ⟨8887698743061, 8887698743062⟩ ⟨-192493078651728, -192489933905354⟩)⟩
  have h1 : Encloses box1 (value 1003) := by
    exact endpoint_power_boxE (n := 1003) (Nat.succ_pos 1002)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig1003.1 FixedTrigs.trig1003.2
  let box2 : Box := ⟨mulBoundsE ⟨8883271495592, 8883271495593⟩ ⟨273173532255585, 273174547963729⟩, negBoundsE (mulBoundsE ⟨8883271495592, 8883271495593⟩ ⟨67851547273252, 67855583279769⟩)⟩
  have h2 : Encloses box2 (value 1004) := by
    exact endpoint_power_boxE (n := 1004) (Nat.succ_pos 1003)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig1004.1 FixedTrigs.trig1004.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2136823758869, -2136722936776⟩, ⟨8219331915337, 8219558587354⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_335 : Encloses ⟨⟨3377512711472, 3377619226004⟩, ⟨-7753135048452, -7752983846399⟩⟩ (paired 335) := by
  let box1 : Box := ⟨mulBoundsE ⟨8874436812655, 8874436812656⟩ ⟨-173181985001534, -173178903330596⟩, negBoundsE (mulBoundsE ⟨8874436812655, 8874436812656⟩ ⟨221892474473051, 221894397159301⟩)⟩
  have h1 : Encloses box1 (value 1006) := by
    exact endpoint_power_boxE (n := 1006) (Nat.succ_pos 1005)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig1006.1 FixedTrigs.trig1006.2
  let box2 : Box := ⟨mulBoundsE ⟨8870029344386, 8870029344387⟩ ⟨-280447835208452, -280447538357119⟩, negBoundsE (mulBoundsE ⟨8870029344386, 8870029344387⟩ ⟨-24027620681963, -24024746189104⟩)⟩
  have h2 : Encloses box2 (value 1007) := by
    exact endpoint_power_boxE (n := 1007) (Nat.succ_pos 1006)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig1007.1 FixedTrigs.trig1007.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3377512711472, 3377619226004⟩, ⟨-7753135048452, -7752983846399⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_336 : Encloses ⟨⟨-4588628592519, -4588559553765⟩, ⟨7061237913057, 7061392114563⟩⟩ (paired 336) := by
  let box1 : Box := ⟨mulBoundsE ⟨8861234072670, 8861234072671⟩ ⟨134647248008234, 134649064075989⟩, negBoundsE (mulBoundsE ⟨8861234072670, 8861234072671⟩ ⟨-247180619790395, -247179720955149⟩)⟩
  have h1 : Encloses box1 (value 1009) := by
    exact endpoint_power_boxE (n := 1009) (Nat.succ_pos 1008)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig1009.1 FixedTrigs.trig1009.2
  let box2 : Box := ⟨mulBoundsE ⟨8856846236762, 8856846236763⟩ ⟨280542475453827, 280542852572189⟩, negBoundsE (mulBoundsE ⟨8856846236762, 8856846236763⟩ ⟨-22892526623385, -22888525303523⟩)⟩
  have h2 : Encloses box2 (value 1010) := by
    exact endpoint_power_boxE (n := 1010) (Nat.succ_pos 1009)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig1010.1 FixedTrigs.trig1010.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4588628592519, -4588559553765⟩, ⟨7061237913057, 7061392114563⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_337 : Encloses ⟨⟨5719013926885, 5719195012517⟩, ⟨-6133184352487, -6133074660465⟩⟩ (paired 337) := by
  let box1 : Box := ⟨mulBoundsE ⟨8848090084115, 8848090084116⟩ ⟨-90154855720279, -90149585318987⟩, negBoundsE (mulBoundsE ⟨8848090084115, 8848090084116⟩ ⟨266646356178291, 266648082735564⟩)⟩
  have h1 : Encloses box1 (value 1012) := by
    exact endpoint_power_boxE (n := 1012) (Nat.succ_pos 1011)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig1012.1 FixedTrigs.trig1012.2
  let box2 : Box := ⟨mulBoundsE ⟨8843721735251, 8843721735252⟩ ⟨-272222714256524, -272222223729110⟩, negBoundsE (mulBoundsE ⟨8843721735251, 8843721735252⟩ ⟨71574881364697, 71576645194973⟩)⟩
  have h2 : Encloses box2 (value 1013) := by
    exact endpoint_power_boxE (n := 1013) (Nat.succ_pos 1012)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig1013.1 FixedTrigs.trig1013.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5719013926885, 5719195012517⟩, ⟨-6133184352487, -6133074660465⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_338 : Encloses ⟨⟨-6711656040496, -6711458188113⟩, ⟨4968913246255, 4969098818862⟩⟩ (paired 338) := by
  let box1 : Box := ⟨mulBoundsE ⟨8835004412546, 8835004412547⟩ ⟨40523957723473, 40527968416766⟩, negBoundsE (mulBoundsE ⟨8835004412546, 8835004412547⟩ ⟨-278542605529867, -278541979888454⟩)⟩
  have h1 : Encloses box1 (value 1015) := by
    exact endpoint_power_boxE (n := 1015) (Nat.succ_pos 1014)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig1015.1 FixedTrigs.trig1015.2
  let box2 : Box := ⟨mulBoundsE ⟨8830655406911, 8830655406912⟩ ⟨254474012792840, 254476306620445⟩, negBoundsE (mulBoundsE ⟨8830655406911, 8830655406912⟩ ⟨-120296267057967, -120290977926237⟩)⟩
  have h2 : Encloses box2 (value 1016) := by
    exact endpoint_power_boxE (n := 1016) (Nat.succ_pos 1015)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig1016.1 FixedTrigs.trig1016.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6711656040496, -6711458188113⟩, ⟨4968913246255, 4969098818862⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_339 : Encloses ⟨⟨7503962264785, 7504087642279⟩, ⟨-3583971993167, -3583907892471⟩⟩ (paired 339) := by
  let box1 : Box := ⟨mulBoundsE ⟨8821976628002, 8821976628003⟩ ⟨12887790650763, 12890662696463⟩, negBoundsE (mulBoundsE ⟨8821976628002, 8821976628003⟩ ⟨281179619219209, 281179804452316⟩)⟩
  have h1 : Encloses box1 (value 1018) := by
    exact endpoint_power_boxE (n := 1018) (Nat.succ_pos 1017)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig1018.1 FixedTrigs.trig1018.2
  let box2 : Box := ⟨mulBoundsE ⟨8817646823261, 8817646823262⟩ ⟨-226646837798608, -226645708981977⟩, negBoundsE (mulBoundsE ⟨8817646823261, 8817646823262⟩ ⟨166911111245028, 166912972129125⟩)⟩
  have h2 : Encloses box2 (value 1019) := by
    exact endpoint_power_boxE (n := 1019) (Nat.succ_pos 1018)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig1019.1 FixedTrigs.trig1019.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7503962264785, 7504087642279⟩, ⟨-3583971993167, -3583907892471⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_340 : Encloses ⟨⟨-8033803993592, -8033612444580⟩, ⟨2009890331658, 2009997364148⟩⟩ (paired 340) := by
  let box1 : Box := ⟨mulBoundsE ⟨8809006304945, 8809006304946⟩ ⟨-68214162418442, -68212400341361⟩, negBoundsE (mulBoundsE ⟨8809006304945, 8809006304946⟩ ⟨-273084673726772, -273084204028081⟩)⟩
  have h1 : Encloses box1 (value 1021) := by
    exact endpoint_power_boxE (n := 1021) (Nat.succ_pos 1020)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig1021.1 FixedTrigs.trig1021.2
  let box2 : Box := ⟨mulBoundsE ⟨8804695560227, 8804695560228⟩ ⟨188578628267252, 188582988906922⟩, negBoundsE (mulBoundsE ⟨8804695560227, 8804695560228⟩ ⟨-208964254150994, -208961302386488⟩)⟩
  have h2 : Encloses box2 (value 1022) := by
    exact endpoint_power_boxE (n := 1022) (Nat.succ_pos 1021)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig1022.1 FixedTrigs.trig1022.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8033803993592, -8033612444580⟩, ⟨2009890331658, 2009997364148⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_341 : Encloses ⟨⟨8241298861883, 8241811496413⟩, ⟨-297915727337, -297681510315⟩⟩ (paired 341) := by
  let box1 : Box := ⟨mulBoundsE ⟨8796093022208, 8796093022209⟩ ⟨123029798951583, 123042084586017⟩, negBoundsE (mulBoundsE ⟨8796093022208, 8796093022209⟩ ⟨253157957030394, 253163362020859⟩)⟩
  have h1 : Encloses box1 (value 1024) := by
    exact endpoint_power_boxE (n := 1024) (Nat.succ_pos 1023)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig1024.1 FixedTrigs.trig1024.2
  let box2 : Box := ⟨mulBoundsE ⟨8791801198082, 8791801198083⟩ ⟨-140764565696843, -140760445015835⟩, negBoundsE (mulBoundsE ⟨8791801198082, 8791801198083⟩ ⟨243748989706953, 243751080681328⟩)⟩
  have h2 : Encloses box2 (value 1025) := by
    exact endpoint_power_boxE (n := 1025) (Nat.succ_pos 1024)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig1025.1 FixedTrigs.trig1025.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8241298861883, 8241811496413⟩, ⟨-297915727337, -297681510315⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_342 : Encloses ⟨⟨-8077989950983, -8077767098127⟩, ⟨-1482456893334, -1482357179704⟩⟩ (paired 342) := by
  let box1 : Box := ⟨mulBoundsE ⟨8783236362928, 8783236362929⟩ ⟨-174478524020157, -174475438522620⟩, negBoundsE (mulBoundsE ⟨8783236362928, 8783236362929⟩ ⟨-220876378285521, -220874439067020⟩)⟩
  have h1 : Encloses box1 (value 1027) := by
    exact endpoint_power_boxE (n := 1027) (Nat.succ_pos 1026)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig1027.1 FixedTrigs.trig1027.2
  let box2 : Box := ⟨mulBoundsE ⟨8778963321390, 8778963321391⟩ ⟨84432553436467, 84436611643105⟩, negBoundsE (mulBoundsE ⟨8778963321390, 8778963321391⟩ ⟨-268513130546563, -268511873646881⟩)⟩
  have h2 : Encloses box2 (value 1028) := by
    exact endpoint_power_boxE (n := 1028) (Nat.succ_pos 1027)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig1028.1 FixedTrigs.trig1028.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8077989950983, -8077767098127⟩, ⟨-1482456893334, -1482357179704⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_343 : Encloses ⟨⟨7508614127454, 7508753521517⟩, ⟨3242327026409, 3242466987595⟩⟩ (paired 343) := by
  let box1 : Box := ⟨mulBoundsE ⟨8770435914500, 8770435914501⟩ ⟨219307323799421, 219310051470521⟩, negBoundsE (mulBoundsE ⟨8770435914500, 8770435914501⟩ ⟨176440083624582, 176444389054074⟩)⟩
  have h1 : Encloses box1 (value 1030) := by
    exact endpoint_power_boxE (n := 1030) (Nat.succ_pos 1029)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig1030.1 FixedTrigs.trig1030.2
  let box2 : Box := ⟨mulBoundsE ⟨8766181518948, 8766181518949⟩ ⟨-21683497011310, -21681750176017⟩, negBoundsE (mulBoundsE ⟨8766181518948, 8766181518949⟩ ⟨280638511260766, 280638697781787⟩)⟩
  have h2 : Encloses box2 (value 1031) := by
    exact endpoint_power_boxE (n := 1031) (Nat.succ_pos 1030)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig1031.1 FixedTrigs.trig1031.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7508614127454, 7508753521517⟩, ⟨3242327026409, 3242466987595⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_344 : Encloses ⟨⟨-6522317801931, -6522166127210⟩, ⟨-4878937808850, -4878860261140⟩⟩ (paired 344) := by
  let box1 : Box := ⟨mulBoundsE ⟨8757691268511, 8757691268512⟩ ⟨-254147795865027, -254146989130083⟩, negBoundsE (mulBoundsE ⟨8757691268511, 8757691268512⟩ ⟨-120985467473428, -120983666197495⟩)⟩
  have h1 : Encloses box1 (value 1033) := by
    exact endpoint_power_boxE (n := 1033) (Nat.succ_pos 1032)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig1033.1 FixedTrigs.trig1033.2
  let box2 : Box := ⟨mulBoundsE ⟨8753455383732, 8753455383733⟩ ⟨-44544044810897, -44539974703632⟩, negBoundsE (mulBoundsE ⟨8753455383732, 8753455383733⟩ ⟨-277928703187265, -277928011720890⟩)⟩
  have h2 : Encloses box2 (value 1034) := by
    exact endpoint_power_boxE (n := 1034) (Nat.succ_pos 1033)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig1034.1 FixedTrigs.trig1034.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6522317801931, -6522166127210⟩, ⟨-4878937808850, -4878860261140⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_345 : Encloses ⟨⟨5135179427854, 5135304623731⟩, ⟨6279098802900, 6279296049528⟩⟩ (paired 345) := by
  let box1 : Box := ⟨mulBoundsE ⟨8745002020694, 8745002020695⟩ ⟨275714044152192, 275715127235235⟩, negBoundsE (mulBoundsE ⟨8745002020694, 8745002020695⟩ ⟨56651015460776, 56656173080306⟩)⟩
  have h1 : Encloses box1 (value 1036) := by
    exact endpoint_power_boxE (n := 1036) (Nat.succ_pos 1035)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig1036.1 FixedTrigs.trig1036.2
  let box2 : Box := ⟨mulBoundsE ⟨8740784512843, 8740784512844⟩ ⟨110478595373552, 110481543386076⟩, negBoundsE (mulBoundsE ⟨8740784512843, 8740784512844⟩ ⟨258886091295088, 258887283018313⟩)⟩
  have h2 : Encloses box2 (value 1037) := by
    exact endpoint_power_boxE (n := 1037) (Nat.succ_pos 1036)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig1037.1 FixedTrigs.trig1037.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5135179427854, 5135304623731⟩, ⟨6279098802900, 6279296049528⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_346 : Encloses ⟨⟨-3397819377238, -3397569831953⟩, ⟨-7329242083568, -7329037195805⟩⟩ (paired 346) := by
  let box1 : Box := ⟨mulBoundsE ⟨8732367770869, 8732367770870⟩ ⟨-281159353853804, -281159217563952⟩, negBoundsE (mulBoundsE ⟨8732367770869, 8732367770870⟩ ⟨13326488929035, 13328234721820⟩)⟩
  have h1 : Encloses box1 (value 1039) := by
    exact endpoint_power_boxE (n := 1039) (Nat.succ_pos 1038)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig1039.1 FixedTrigs.trig1039.2
  let box2 : Box := ⟨mulBoundsE ⟨8728168507452, 8728168507453⟩ ⟨-171726153010947, -171718241772836⟩, negBoundsE (mulBoundsE ⟨8728168507452, 8728168507453⟩ ⟨-223026307957848, -223021447158869⟩)⟩
  have h2 : Encloses box2 (value 1040) := by
    exact endpoint_power_boxE (n := 1040) (Nat.succ_pos 1039)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig1040.1 FixedTrigs.trig1040.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3397819377238, -3397569831953⟩, ⟨-7329242083568, -7329037195805⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_347 : Encloses ⟨⟨1395570399541, 1395657532432⟩, ⟨7923304830659, 7923490375072⟩⟩ (paired 347) := by
  let box1 : Box := ⟨mulBoundsE ⟨8719788122891, 8719788122892⟩ ⟨268422031615983, 268422948483159⟩, negBoundsE (mulBoundsE ⟨8719788122891, 8719788122892⟩ ⟨-84721758243617, -84718843127999⟩)⟩
  have h1 : Encloses box1 (value 1042) := by
    exact endpoint_power_boxE (n := 1042) (Nat.succ_pos 1041)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig1042.1 FixedTrigs.trig1042.2
  let box2 : Box := ⟨mulBoundsE ⟨8715606972748, 8715606972749⟩ ⟨223478246867770, 223480143561782⟩, negBoundsE (mulBoundsE ⟨8715606972748, 8715606972749⟩ ⟨171127689127396, 171130764864764⟩)⟩
  have h2 : Encloses box2 (value 1043) := by
    exact endpoint_power_boxE (n := 1043) (Nat.succ_pos 1042)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig1043.1 FixedTrigs.trig1043.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1395570399541, 1395657532432⟩, ⟨7923304830659, 7923490375072⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_348 : Encloses ⟨⟨749438015514, 749544723676⟩, ⟨-7977533062767, -7977311724787⟩⟩ (paired 348) := by
  let box1 : Box := ⟨mulBoundsE ⟨8707262684599, 8707262684600⟩ ⟨-236613347490653, -236611034968065⟩, negBoundsE (mulBoundsE ⟨8707262684599, 8707262684600⟩ ⟨152453897662153, 152458113355349⟩)⟩
  have h1 : Encloses box1 (value 1045) := by
    exact endpoint_power_boxE (n := 1045) (Nat.succ_pos 1044)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig1045.1 FixedTrigs.trig1045.2
  let box2 : Box := ⟨mulBoundsE ⟨8703099517885, 8703099517886⟩ ⟨-260965936849769, -260964799331483⟩, negBoundsE (mulBoundsE ⟨8703099517885, 8703099517886⟩ ⟨-105477719722777, -105474778936683⟩)⟩
  have h2 : Encloses box2 (value 1046) := by
    exact endpoint_power_boxE (n := 1046) (Nat.succ_pos 1045)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig1046.1 FixedTrigs.trig1046.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨749438015514, 749544723676⟩, ⟨-7977533062767, -7977311724787⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_349 : Encloses ⟨⟨-2885295090513, -2885115537827⟩, ⟨7440027241797, 7440196284772⟩⟩ (paired 349) := by
  let box1 : Box := ⟨mulBoundsE ⟨8694791067764, 8694791067765⟩ ⟨186342523587098, 186348100213519⟩, negBoundsE (mulBoundsE ⟨8694791067764, 8694791067765⟩ ⟨-210960599160034, -210956874281448⟩)⟩
  have h1 : Encloses box1 (value 1048) := by
    exact endpoint_power_boxE (n := 1048) (Nat.succ_pos 1047)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig1048.1 FixedTrigs.trig1048.2
  let box2 : Box := ⟨mulBoundsE ⟨8690645755935, 8690645755936⟩ ⟨279880885075563, 279881121189829⟩, negBoundsE (mulBoundsE ⟨8690645755935, 8690645755936⟩ ⟨29912109609176, 29913857963188⟩)⟩
  have h2 : Encloses box2 (value 1049) := by
    exact endpoint_power_boxE (n := 1049) (Nat.succ_pos 1048)
      (sqrt_from_checked_block FixedSqrtTable.block21_checked (by
        simp only [FixedSqrtTable.block21, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig1049.1 FixedTrigs.trig1049.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2885295090513, -2885115537827⟩, ⟨7440027241797, 7440196284772⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk13_list_sound : List.Forall₂ Encloses chunkBoxes13 ((List.range' 325 25).map paired) := by
  dsimp only [chunkBoxes13]
  refine List.Forall₂.cons pair_325 ?_
  refine List.Forall₂.cons pair_326 ?_
  refine List.Forall₂.cons pair_327 ?_
  refine List.Forall₂.cons pair_328 ?_
  refine List.Forall₂.cons pair_329 ?_
  refine List.Forall₂.cons pair_330 ?_
  refine List.Forall₂.cons pair_331 ?_
  refine List.Forall₂.cons pair_332 ?_
  refine List.Forall₂.cons pair_333 ?_
  refine List.Forall₂.cons pair_334 ?_
  refine List.Forall₂.cons pair_335 ?_
  refine List.Forall₂.cons pair_336 ?_
  refine List.Forall₂.cons pair_337 ?_
  refine List.Forall₂.cons pair_338 ?_
  refine List.Forall₂.cons pair_339 ?_
  refine List.Forall₂.cons pair_340 ?_
  refine List.Forall₂.cons pair_341 ?_
  refine List.Forall₂.cons pair_342 ?_
  refine List.Forall₂.cons pair_343 ?_
  refine List.Forall₂.cons pair_344 ?_
  refine List.Forall₂.cons pair_345 ?_
  refine List.Forall₂.cons pair_346 ?_
  refine List.Forall₂.cons pair_347 ?_
  refine List.Forall₂.cons pair_348 ?_
  refine List.Forall₂.cons pair_349 ?_
  exact List.Forall₂.nil

theorem chunk13_encloses : Encloses chunkBox13 (blockValue 325 25) := by
  rw [← chunk13_eq]
  exact sum_sound chunk13_list_sound

end F8Direct.FixedEndpoint