import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs17
import Conjectures.Goldbach.F8Direct.FixedTrigs18

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes11 : List Box := [
  ⟨⟨5093951039621, 5094033942409⟩, ⟨9903254645861, 9903424915438⟩⟩,
  ⟨⟨-9056626288903, -9056466813706⟩, ⟨-6385476901199, -6385411517636⟩⟩,
  ⟨⟨10909470474729, 10909936384393⟩, ⟨1599577040285, 1599861782267⟩⟩,
  ⟨⟨-10449194470015, -10448977565740⟩, ⟨3346330109072, 3346549935303⟩⟩,
  ⟨⟨7969140356283, 7969254837489⟩, ⟨-7462648422119, -7462570593095⟩⟩,
  ⟨⟨-4114137409825, -4114010859626⟩, ⟨10055003608967, 10055162248841⟩⟩,
  ⟨⟨-310953468491, -310788968002⟩, ⟨-10806630766254, -10806339520617⟩⟩,
  ⟨⟨4516599033101, 4516847936048⟩, ⟨9763938029113, 9764196360493⟩⟩,
  ⟨⟨-7865796987141, -7865655519173⟩, ⟨-7262574323065, -7262381744542⟩⟩,
  ⟨⟨9948027709649, 9948203276070⟩, ⟨3812799510304, 3812894530816⟩⟩,
  ⟨⟨-10602300634138, -10602052604051⟩, ⟨12444725258, 12583301218⟩⟩,
  ⟨⟨9888993161651, 9889164599602⟩, ⟨-3678370184524, -3678168761325⟩⟩,
  ⟨⟨-8038970090749, -8038853332970⟩, ⟨6754973739044, 6755047264520⟩⟩,
  ⟨⟨5384501354596, 5384607605321⟩, ⟨-8955788902926, -8955646207003⟩⟩,
  ⟨⟨-2297174000423, -2296946949682⟩, ⟨10142811644057, 10143045820441⟩⟩,
  ⟨⟨-868222079684, -868058678923⟩, ⟨-10313818256303, -10313531003697⟩⟩,
  ⟨⟨3809359413969, 3809569463619⟩, ⟨9570475403485, 9570718510004⟩⟩,
  ⟨⟨-6300978166887, -6300872310269⟩, ⟨-8087197605620, -8087104439057⟩⟩,
  ⟨⟨8199125275750, 8199276057199⟩, ⟨6073126023566, 6073386022949⟩⟩,
  ⟨⟨-9439441376534, -9439230547304⟩, ⟨-3745726030181, -3745629623635⟩⟩,
  ⟨⟨10022832199400, 10022996824125⟩, ⟨1305386374852, 1305480439993⟩⟩,
  ⟨⟨-10002440422860, -10002196782201⟩, ⟨1077061817038, 1077196988915⟩⟩,
  ⟨⟨9463937426081, 9464138215264⟩, ⟨-3270206171186, -3270070737421⟩⟩,
  ⟨⟨-8513289594253, -8513042706033⟩, ⟨5181965137827, 5182301447191⟩⟩,
  ⟨⟨7260323717445, 7260446870022⟩, ⟨-6759739805340, -6759622961322⟩⟩
]

def chunkBox11 : Box := ⟨⟨4606736172372, 4611322373881⟩, ⟨1870970440012, 1875372459039⟩⟩

private theorem chunk11_eq : sumBoxes chunkBoxes11 = chunkBox11 := by decide

private theorem pair_275 : Encloses ⟨⟨5093951039621, 5094033942409⟩, ⟨9903254645861, 9903424915438⟩⟩ (paired 275) := by
  let box1 : Box := ⟨mulBoundsE ⟨9793767012406, 9793767012407⟩ ⟨279087889848170, 279088459691223⟩, negBoundsE (mulBoundsE ⟨9793767012406, 9793767012407⟩ ⟨-36580046851668, -36576038722813⟩)⟩
  have h1 : Encloses box1 (value 826) := by
    exact endpoint_power_boxE (n := 826) (Nat.succ_pos 825)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig826.1 FixedTrigs.trig826.2
  let box2 : Box := ⟨mulBoundsE ⟨9787843959543, 9787843959544⟩ ⟨132765118665135, 132766932563018⟩, negBoundsE (mulBoundsE ⟨9787843959543, 9787843959544⟩ ⟨248195739465919, 248196625457154⟩)⟩
  have h2 : Encloses box2 (value 827) := by
    exact endpoint_power_boxE (n := 827) (Nat.succ_pos 826)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig827.1 FixedTrigs.trig827.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5093951039621, 5094033942409⟩, ⟨9903254645861, 9903424915438⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_276 : Encloses ⟨⟨-9056626288903, -9056466813706⟩, ⟨-6385476901199, -6385411517636⟩⟩ (paired 276) := by
  let box1 : Box := ⟨mulBoundsE ⟨9776030021672, 9776030021673⟩ ⟨-264073822589378, -264073169306527⟩, negBoundsE (mulBoundsE ⟨9776030021672, 9776030021673⟩ ⟨-97434720399044, -97432939849625⟩)⟩
  have h1 : Encloses box1 (value 829) := by
    exact endpoint_power_boxE (n := 829) (Nat.succ_pos 828)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig829.1 FixedTrigs.trig829.2
  let box2 : Box := ⟨mulBoundsE ⟨9770139072043, 9770139072044⟩ ⟨-3318115059619, -3314174300619⟩, negBoundsE (mulBoundsE ⟨9770139072043, 9770139072044⟩ ⟨-281455492787118, -281455390728036⟩)⟩
  have h2 : Encloses box2 (value 830) := by
    exact endpoint_power_boxE (n := 830) (Nat.succ_pos 829)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig830.1 FixedTrigs.trig830.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9056626288903, -9056466813706⟩, ⟨-6385476901199, -6385411517636⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_277 : Encloses ⟨⟨10909470474729, 10909936384393⟩, ⟨1599577040285, 1599861782267⟩⟩ (paired 277) := by
  let box1 : Box := ⟨mulBoundsE ⟨9758389050868, 9758389050869⟩ ⟨191165323714026, 191174630996313⟩, negBoundsE (mulBoundsE ⟨9758389050868, 9758389050869⟩ ⟨206593535223086, 206599901738568⟩)⟩
  have h1 : Encloses box1 (value 832) := by
    exact endpoint_power_boxE (n := 832) (Nat.succ_pos 831)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig832.1 FixedTrigs.trig832.2
  let box2 : Box := ⟨mulBoundsE ⟨9752529915515, 9752529915516⟩ ⟨-123590255475691, -123586121386436⟩, negBoundsE (mulBoundsE ⟨9752529915515, 9752529915516⟩ ⟨252890598702409, 252892446510815⟩)⟩
  have h2 : Encloses box2 (value 833) := by
    exact endpoint_power_boxE (n := 833) (Nat.succ_pos 832)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig833.1 FixedTrigs.trig833.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10909470474729, 10909936384393⟩, ⟨1599577040285, 1599861782267⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_278 : Encloses ⟨⟨-10449194470015, -10448977565740⟩, ⟨3346330109072, 3346549935303⟩⟩ (paired 278) := by
  let box1 : Box := ⟨mulBoundsE ⟨9740843236762, 9740843236763⟩ ⟨-80204636577853, -80201783264938⟩, negBoundsE (mulBoundsE ⟨9740843236762, 9740843236763⟩ ⟨-269807038216337, -269806184864576⟩)⟩
  have h1 : Encloses box1 (value 835) := by
    exact endpoint_power_boxE (n := 835) (Nat.succ_pos 834)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig835.1 FixedTrigs.trig835.2
  let box2 : Box := ⟨mulBoundsE ⟨9735015630356, 9735015630357⟩ ⟨221868438725431, 221871855201806⟩, negBoundsE (mulBoundsE ⟨9735015630356, 9735015630357⟩ ⟨-173213030731962, -173207528612736⟩)⟩
  have h2 : Encloses box2 (value 836) := by
    exact endpoint_power_boxE (n := 836) (Nat.succ_pos 835)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig836.1 FixedTrigs.trig836.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10449194470015, -10448977565740⟩, ⟨3346330109072, 3346549935303⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_279 : Encloses ⟨⟨7969140356283, 7969254837489⟩, ⟨-7462648422119, -7462570593095⟩⟩ (paired 279) := by
  let box1 : Box := ⟨mulBoundsE ⟨9723391726950, 9723391726951⟩ ⟨-43689205166874, -43686322698585⟩, negBoundsE (mulBoundsE ⟨9723391726950, 9723391726951⟩ ⟨278063669269110, 278064164218387⟩)⟩
  have h1 : Encloses box1 (value 838) := by
    exact endpoint_power_boxE (n := 838) (Nat.succ_pos 837)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig838.1 FixedTrigs.trig838.2
  let box2 : Box := ⟨mulBoundsE ⟨9717595367730, 9717595367731⟩ ⟨-274545805575617, -274545373758349⟩, negBoundsE (mulBoundsE ⟨9717595367730, 9717595367731⟩ ⟨62070705795210, 62072464906938⟩)⟩
  have h2 : Encloses box2 (value 839) := by
    exact endpoint_power_boxE (n := 839) (Nat.succ_pos 838)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig839.1 FixedTrigs.trig839.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7969140356283, 7969254837489⟩, ⟨-7462648422119, -7462570593095⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_280 : Encloses ⟨⟨-4114137409825, -4114010859626⟩, ⟨10055003608967, 10055162248841⟩⟩ (paired 280) := by
  let box1 : Box := ⟨mulBoundsE ⟨9706033679677, 9706033679678⟩ ⟨156086888819802, 156089924800211⟩, negBoundsE (mulBoundsE ⟨9706033679677, 9706033679678⟩ ⟨-234232732167758, -234231020782545⟩)⟩
  have h1 : Encloses box1 (value 841) := by
    exact endpoint_power_boxE (n := 841) (Nat.succ_pos 840)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig841.1 FixedTrigs.trig841.2
  let box2 : Box := ⟨mulBoundsE ⟨9700268289397, 9700268289398⟩ ⟨275559922501509, 275560556853597⟩, negBoundsE (mulBoundsE ⟨9700268289397, 9700268289398⟩ ⟨57398178432643, 57401069320892⟩)⟩
  have h2 : Encloses box2 (value 842) := by
    exact endpoint_power_boxE (n := 842) (Nat.succ_pos 841)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig842.1 FixedTrigs.trig842.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-4114137409825, -4114010859626⟩, ⟨10055003608967, 10055162248841⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_281 : Encloses ⟨⟨-310953468491, -310788968002⟩, ⟨-10806630766254, -10806339520617⟩⟩ (paired 281) := by
  let box1 : Box := ⟨mulBoundsE ⟨9688768263672, 9688768263673⟩ ⟨-237920287657472, -237918009198984⟩, negBoundsE (mulBoundsE ⟨9688768263672, 9688768263673⟩ ⟨150406144743329, 150410353777780⟩)⟩
  have h1 : Encloses box1 (value 844) := by
    exact endpoint_power_boxE (n := 844) (Nat.succ_pos 843)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig844.1 FixedTrigs.trig844.2
  let box2 : Box := ⟨mulBoundsE ⟨9683033567541, 9683033567542⟩ ⟨-229024625793542, -229022123755948⟩, negBoundsE (mulBoundsE ⟨9683033567541, 9683033567542⟩ ⟨-163637259954680, -163633005296437⟩)⟩
  have h2 : Encloses box2 (value 845) := by
    exact endpoint_power_boxE (n := 845) (Nat.succ_pos 844)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig845.1 FixedTrigs.trig845.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-310953468491, -310788968002⟩, ⟨-10806630766254, -10806339520617⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_282 : Encloses ⟨⟨4516599033101, 4516847936048⟩, ⟨9763938029113, 9764196360493⟩⟩ (paired 282) := by
  let box1 : Box := ⟨mulBoundsE ⟨9671594657975, 9671594657976⟩ ⟨278006557111952, 278007241491424⟩, negBoundsE (mulBoundsE ⟨9671594657975, 9671594657976⟩ ⟨-44051171646731, -44047101911775⟩)⟩
  have h1 : Encloses box1 (value 847) := by
    exact endpoint_power_boxE (n := 847) (Nat.succ_pos 846)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig847.1 FixedTrigs.trig847.2
  let box2 : Box := ⟨mulBoundsE ⟨9665890384604, 9665890384605⟩ ⟨146638708663672, 146645272043416⟩, negBoundsE (mulBoundsE ⟨9665890384604, 9665890384605⟩ ⟨240257071143597, 240260521730127⟩)⟩
  have h2 : Encloses box2 (value 848) := by
    exact endpoint_power_boxE (n := 848) (Nat.succ_pos 847)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig848.1 FixedTrigs.trig848.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4516599033101, 4516847936048⟩, ⟨9763938029113, 9764196360493⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_283 : Encloses ⟨⟨-7865796987141, -7865655519173⟩, ⟨-7262574323065, -7262381744542⟩⟩ (paired 283) := by
  let box1 : Box := ⟨mulBoundsE ⟨9654512051779, 9654512051780⟩ ⟨-273612587165565, -273611343814022⟩, negBoundsE (mulBoundsE ⟨9654512051779, 9654512051780⟩ ⟨-66068091291082, -66062977713276⟩)⟩
  have h1 : Encloses box1 (value 850) := by
    exact endpoint_power_boxE (n := 850) (Nat.succ_pos 849)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig850.1 FixedTrigs.trig850.2
  let box2 : Box := ⟨mulBoundsE ⟨9648837933128, 9648837933129⟩ ⟨-44316094357267, -44313211550040⟩, negBoundsE (mulBoundsE ⟨9648837933128, 9648837933129⟩ ⟨-277964949928787, -277964448631549⟩)⟩
  have h2 : Encloses box2 (value 851) := by
    exact endpoint_power_boxE (n := 851) (Nat.succ_pos 850)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig851.1 FixedTrigs.trig851.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7865796987141, -7865655519173⟩, ⟨-7262574323065, -7262381744542⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_284 : Encloses ⟨⟨9948027709649, 9948203276070⟩, ⟨3812799510304, 3812894530816⟩⟩ (paired 284) := by
  let box1 : Box := ⟨mulBoundsE ⟨9637519644266, 9637519644267⟩ ⟨229326434325017, 229327535656214⟩, negBoundsE (mulBoundsE ⟨9637519644266, 9637519644267⟩ ⟨163208437374818, 163210292303583⟩)⟩
  have h1 : Encloses box1 (value 853) := by
    exact endpoint_power_boxE (n := 853) (Nat.succ_pos 852)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig853.1 FixedTrigs.trig853.2
  let box2 : Box := ⟨mulBoundsE ⟨9631875415586, 9631875415587⟩ ⟨-61257193446597, -61253164796860⟩, negBoundsE (mulBoundsE ⟨9631875415586, 9631875415587⟩ ⟨274728434226403, 274729355021442⟩)⟩
  have h2 : Encloses box2 (value 854) := by
    exact endpoint_power_boxE (n := 854) (Nat.succ_pos 853)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig854.1 FixedTrigs.trig854.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9948027709649, 9948203276070⟩, ⟨3812799510304, 3812894530816⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_285 : Encloses ⟨⟨-10602300634138, -10602052604051⟩, ⟨12444725258, 12583301218⟩⟩ (paired 285) := by
  let box1 : Box := ⟨mulBoundsE ⟨9620616644449, 9620616644450⟩ ⟨-154971067563766, -154965652740291⟩, negBoundsE (mulBoundsE ⟨9620616644449, 9620616644450⟩ ⟨-234975908537651, -234972897320400⟩)⟩
  have h1 : Encloses box1 (value 856) := by
    exact endpoint_power_boxE (n := 856) (Nat.succ_pos 855)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig856.1 FixedTrigs.trig856.2
  let box2 : Box := ⟨mulBoundsE ⟨9615002044237, 9615002044238⟩ ⟨155314306213226, 155316149199997⟩, negBoundsE (mulBoundsE ⟨9615002044237, 9615002044238⟩ ⟨-234745793897715, -234744750122853⟩)⟩
  have h2 : Encloses box2 (value 857) := by
    exact endpoint_power_boxE (n := 857) (Nat.succ_pos 856)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig857.1 FixedTrigs.trig857.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10602300634138, -10602052604051⟩, ⟨12444725258, 12583301218⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_286 : Encloses ⟨⟨9888993161651, 9889164599602⟩, ⟨-3678370184524, -3678168761325⟩⟩ (paired 286) := by
  let box1 : Box := ⟨mulBoundsE ⟨9603802271019, 9603802271020⟩ ⟨63094157703602, 63095917288443⟩, negBoundsE (mulBoundsE ⟨9603802271019, 9603802271020⟩ ⟨274311973082610, 274312411198533⟩)⟩
  have h1 : Encloses box1 (value 859) := by
    exact endpoint_power_boxE (n := 859) (Nat.succ_pos 858)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig859.1 FixedTrigs.trig859.2
  let box2 : Box := ⟨mulBoundsE ⟨9598217040962, 9598217040963⟩ ⟨-226874601013921, -226871334075168⟩, negBoundsE (mulBoundsE ⟨9598217040962, 9598217040963⟩ ⟨166601045672481, 166606514189198⟩)⟩
  have h2 : Encloses box2 (value 860) := by
    exact endpoint_power_boxE (n := 860) (Nat.succ_pos 859)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig860.1 FixedTrigs.trig860.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9888993161651, 9889164599602⟩, ⟨-3678370184524, -3678168761325⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_287 : Encloses ⟨⟨-8038970090749, -8038853332970⟩, ⟨6754973739044, 6755047264520⟩⟩ (paired 287) := by
  let box1 : Box := ⟨mulBoundsE ⟨9587075752191, 9587075752192⟩ ⟨33324653506268, 33327531179312⟩, negBoundsE (mulBoundsE ⟨9587075752191, 9587075752192⟩ ⟨-279495336598101, -279494946256484⟩)⟩
  have h1 : Encloses box1 (value 862) := by
    exact endpoint_power_boxE (n := 862) (Nat.succ_pos 861)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig862.1 FixedTrigs.trig862.2
  let box2 : Box := ⟨mulBoundsE ⟨9581519637119, 9581519637120⟩ ⟨269503139222738, 269503689858031⟩, negBoundsE (mulBoundsE ⟨9581519637119, 9581519637120⟩ ⟨-81217090368639, -81215320988947⟩)⟩
  have h2 : Encloses box2 (value 863) := by
    exact endpoint_power_boxE (n := 863) (Nat.succ_pos 862)
      (sqrt_from_checked_block FixedSqrtTable.block17_checked (by
        simp only [FixedSqrtTable.block17, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig863.1 FixedTrigs.trig863.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8038970090749, -8038853332970⟩, ⟨6754973739044, 6755047264520⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_288 : Encloses ⟨⟨5384501354596, 5384607605321⟩, ⟨-8955788902926, -8955646207003⟩⟩ (paired 288) := by
  let box1 : Box := ⟨mulBoundsE ⟨9570436325558, 9570436325559⟩ ⟨-122767885060823, -122764917458979⟩, negBoundsE (mulBoundsE ⟨9570436325558, 9570436325559⟩ ⟨253290815428370, 253292142233144⟩)⟩
  have h1 : Encloses box1 (value 865) := by
    exact endpoint_power_boxE (n := 865) (Nat.succ_pos 864)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig865.1 FixedTrigs.trig865.2
  let box2 : Box := ⟨mulBoundsE ⟨9564909073393, 9564909073394⟩ ⟨-281293434700897, -281293277284407⟩, negBoundsE (mulBoundsE ⟨9564909073393, 9564909073394⟩ ⟨-10111351098868, -10108479432208⟩)⟩
  have h2 : Encloses box2 (value 866) := by
    exact endpoint_power_boxE (n := 866) (Nat.succ_pos 865)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig866.1 FixedTrigs.trig866.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨5384501354596, 5384607605321⟩, ⟨-8955788902926, -8955646207003⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_289 : Encloses ⟨⟨-2297174000423, -2296946949682⟩, ⟨10142811644057, 10143045820441⟩⟩ (paired 289) := by
  let box1 : Box := ⟨mulBoundsE ⟨9553883237944, 9553883237945⟩ ⟨196332502509849, 196338143762563⟩, negBoundsE (mulBoundsE ⟨9553883237944, 9553883237945⟩ ⟨-201696323405256, -201692352189167⟩)⟩
  have h1 : Encloses box1 (value 868) := by
    exact endpoint_power_boxE (n := 868) (Nat.succ_pos 867)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig868.1 FixedTrigs.trig868.2
  let box2 : Box := ⟨mulBoundsE ⟨9548384599653, 9548384599654⟩ ⟨264162462614018, 264163511297293⟩, negBoundsE (mulBoundsE ⟨9548384599653, 9548384599654⟩ ⟨97189475225388, 97192404962465⟩)⟩
  have h2 : Encloses box2 (value 869) := by
    exact endpoint_power_boxE (n := 869) (Nat.succ_pos 868)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig869.1 FixedTrigs.trig869.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2297174000423, -2296946949682⟩, ⟨10142811644057, 10143045820441⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_290 : Encloses ⟨⟨-868222079684, -868058678923⟩, ⟨-10313818256303, -10313531003697⟩⟩ (paired 290) := by
  let box1 : Box := ⟨mulBoundsE ⟨9537415745257, 9537415745258⟩ ⟨-248329945967564, -248328509674430⟩, negBoundsE (mulBoundsE ⟨9537415745257, 9537415745258⟩ ⟨132515514460127, 132518499613236⟩)⟩
  have h1 : Encloses box1 (value 871) := by
    exact endpoint_power_boxE (n := 871) (Nat.succ_pos 870)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig871.1 FixedTrigs.trig871.2
  let box2 : Box := ⟨mulBoundsE ⟨9531945474807, 9531945474808⟩ ⟨-222837556860260, -222834168811129⟩, negBoundsE (mulBoundsE ⟨9531945474807, 9531945474808⟩ ⟨-171968852851012, -171963357249558⟩)⟩
  have h2 : Encloses box2 (value 872) := by
    exact endpoint_power_boxE (n := 872) (Nat.succ_pos 871)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig872.1 FixedTrigs.trig872.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-868222079684, -868058678923⟩, ⟨-10313818256303, -10313531003697⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_291 : Encloses ⟨⟨3809359413969, 3809569463619⟩, ⟨9570475403485, 9570718510004⟩⟩ (paired 291) := by
  let box1 : Box := ⟨mulBoundsE ⟨9521033112358, 9521033112359⟩ ⟨276227656520827, 276228474887241⟩, negBoundsE (mulBoundsE ⟨9521033112358, 9521033112359⟩ ⟨-54096541266995, -54092519693708⟩)⟩
  have h1 : Encloses box1 (value 874) := by
    exact endpoint_power_boxE (n := 874) (Nat.succ_pos 873)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig874.1 FixedTrigs.trig874.2
  let box2 : Box := ⟨mulBoundsE ⟨9515590966664, 9515590966665⟩ ⟨163697870724507, 163703265242402⟩, negBoundsE (mulBoundsE ⟨9515590966664, 9515590966665⟩ ⟨228975024021573, 228978191335992⟩)⟩
  have h2 : Encloses box2 (value 875) := by
    exact endpoint_power_boxE (n := 875) (Nat.succ_pos 874)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig875.1 FixedTrigs.trig875.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨3809359413969, 3809569463619⟩, ⟨9570475403485, 9570718510004⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_292 : Encloses ⟨⟨-6300978166887, -6300872310269⟩, ⟨-8087197605620, -8087104439057⟩⟩ (paired 292) := by
  let box1 : Box := ⟨mulBoundsE ⟨9504734612911, 9504734612912⟩ ⟨-280294048410976, -280293837350691⟩, negBoundsE (mulBoundsE ⟨9504734612911, 9504734612912⟩ ⟨-25758748245738, -25757000719847⟩)⟩
  have h1 : Encloses box1 (value 877) := by
    exact endpoint_power_boxE (n := 877) (Nat.succ_pos 876)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig877.1 FixedTrigs.trig877.2
  let box2 : Box := ⟨mulBoundsE ⟨9499320351798, 9499320351799⟩ ⟨-93752038870216, -93749113406603⟩, negBoundsE (mulBoundsE ⟨9499320351798, 9499320351799⟩ ⟨-265403957398414, -265402945295958⟩)⟩
  have h2 : Encloses box2 (value 878) := by
    exact endpoint_power_boxE (n := 878) (Nat.succ_pos 877)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig878.1 FixedTrigs.trig878.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6300978166887, -6300872310269⟩, ⟨-8087197605620, -8087104439057⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_293 : Encloses ⟨⟨8199125275750, 8199276057199⟩, ⟨6073126023566, 6073386022949⟩⟩ (paired 293) := by
  let box1 : Box := ⟨mulBoundsE ⟨9488519529258, 9488519529259⟩ ⟨262935013313566, 262937740660255⟩, negBoundsE (mulBoundsE ⟨9488519529258, 9488519529259⟩ ⟨100458284230367, 100465822444572⟩)⟩
  have h1 : Encloses box1 (value 880) := by
    exact endpoint_power_boxE (n := 880) (Nat.succ_pos 879)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig880.1 FixedTrigs.trig880.2
  let box2 : Box := ⟨mulBoundsE ⟨9483132915410, 9483132915411⟩ ⟨19719100392047, 19720846937393⟩, negBoundsE (mulBoundsE ⟨9483132915410, 9483132915411⟩ ⟨280783254656906, 280783429369903⟩)⟩
  have h2 : Encloses box2 (value 881) := by
    exact endpoint_power_boxE (n := 881) (Nat.succ_pos 880)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig881.1 FixedTrigs.trig881.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨8199125275750, 8199276057199⟩, ⟨6073126023566, 6073386022949⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_294 : Encloses ⟨⟨-9439441376534, -9439230547304⟩, ⟨-3745726030181, -3745629623635⟩⟩ (paired 294) := by
  let box1 : Box := ⟨mulBoundsE ⟨9472387152281, 9472387152282⟩ ⟨-227992438719439, -227991323623696⟩, negBoundsE (mulBoundsE ⟨9472387152281, 9472387152282⟩ ⟨-165070202210681, -165068344321100⟩)⟩
  have h1 : Encloses box1 (value 883) := by
    exact endpoint_power_boxE (n := 883) (Nat.succ_pos 882)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig883.1 FixedTrigs.trig883.2
  let box2 : Box := ⟨mulBoundsE ⟨9467027951200, 9467027951201⟩ ⟨52528112973587, 52533265650145⟩, negBoundsE (mulBoundsE ⟨9467027951200, 9467027951201⟩ ⟨-276530229402430, -276529221971181⟩)⟩
  have h2 : Encloses box2 (value 884) := by
    exact endpoint_power_boxE (n := 884) (Nat.succ_pos 883)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig884.1 FixedTrigs.trig884.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-9439441376534, -9439230547304⟩, ⟨-3745726030181, -3745629623635⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_295 : Encloses ⟨⟨10022832199400, 10022996824125⟩, ⟨1305386374852, 1305480439993⟩⟩ (paired 295) := by
  let box1 : Box := ⟨mulBoundsE ⟨9456336781272, 9456336781273⟩ ⟨180029778762613, 180032881261257⟩, negBoundsE (mulBoundsE ⟨9456336781272, 9456336781273⟩ ⟨216371089864672, 216373100802587⟩)⟩
  have h1 : Encloses box1 (value 886) := by
    exact endpoint_power_boxE (n := 886) (Nat.succ_pos 885)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig886.1 FixedTrigs.trig886.2
  let box2 : Box := ⟨mulBoundsE ⟨9451004761236, 9451004761237⟩ ⟨-118375904890075, -118374106195849⟩, negBoundsE (mulBoundsE ⟨9451004761236, 9451004761237⟩ ⟨255372901827021, 255373691253760⟩)⟩
  have h2 : Encloses box2 (value 887) := by
    exact endpoint_power_boxE (n := 887) (Nat.succ_pos 886)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig887.1 FixedTrigs.trig887.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨10022832199400, 10022996824125⟩, ⟨1305386374852, 1305480439993⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_296 : Encloses ⟨⟨-10002440422860, -10002196782201⟩, ⟨1077061817038, 1077196988915⟩⟩ (paired 296) := by
  let box1 : Box := ⟨mulBoundsE ⟨9440367723807, 9440367723808⟩ ⟨-123771244330806, -123768275009699⟩, negBoundsE (mulBoundsE ⟨9440367723807, 9440367723808⟩ ⟨-252803376880564, -252802038909297⟩)⟩
  have h1 : Encloses box1 (value 889) := by
    exact endpoint_power_boxE (n := 889) (Nat.succ_pos 888)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig889.1 FixedTrigs.trig889.2
  let box2 : Box := ⟨mulBoundsE ⟨9435062655827, 9435062655828⟩ ⟨174556347718131, 174560645226914⟩, negBoundsE (mulBoundsE ⟨9435062655827, 9435062655828⟩ ⟨-220812339542653, -220809645701611⟩)⟩
  have h2 : Encloses box2 (value 890) := by
    exact endpoint_power_boxE (n := 890) (Nat.succ_pos 889)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig890.1 FixedTrigs.trig890.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-10002440422860, -10002196782201⟩, ⟨1077061817038, 1077196988915⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_297 : Encloses ⟨⟨9463937426081, 9464138215264⟩, ⟨-3270206171186, -3270070737421⟩⟩ (paired 297) := by
  let box1 : Box := ⟨mulBoundsE ⟨9424479295619, 9424479295620⟩ ⟨63614442874734, 63618474060906⟩, negBoundsE (mulBoundsE ⟨9424479295619, 9424479295620⟩ ⟨274191259803165, 274192214501247⟩)⟩
  have h1 : Encloses box1 (value 892) := by
    exact endpoint_power_boxE (n := 892) (Nat.succ_pos 891)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig892.1 FixedTrigs.trig892.2
  let box2 : Box := ⟨mulBoundsE ⟨9419200953399, 9419200953400⟩ ⟨-219163717000473, -219161750241390⟩, negBoundsE (mulBoundsE ⟨9419200953399, 9419200953400⟩ ⟨176621950306038, 176625042254346⟩)⟩
  have h2 : Encloses box2 (value 893) := by
    exact endpoint_power_boxE (n := 893) (Nat.succ_pos 892)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig893.1 FixedTrigs.trig893.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨9463937426081, 9464138215264⟩, ⟨-3270206171186, -3270070737421⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_298 : Encloses ⟨⟨-8513289594253, -8513042706033⟩, ⟨5181965137827, 5182301447191⟩⟩ (paired 298) := by
  let box1 : Box := ⟨mulBoundsE ⟨9408670820478, 9408670820479⟩ ⟨-3375609878172, -3372738745594⟩, negBoundsE (mulBoundsE ⟨9408670820478, 9408670820479⟩ ⟨-281454797083943, -281454707046150⟩)⟩
  have h1 : Encloses box1 (value 895) := by
    exact endpoint_power_boxE (n := 895) (Nat.succ_pos 894)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig895.1 FixedTrigs.trig895.2
  let box2 : Box := ⟨mulBoundsE ⟨9403418980370, 9403418980371⟩ ⟨251448490568458, 251453008001349⟩, negBoundsE (mulBoundsE ⟨9403418980370, 9403418980371⟩ ⟨-126498795328468, -126488818581310⟩)⟩
  have h2 : Encloses box2 (value 896) := by
    exact endpoint_power_boxE (n := 896) (Nat.succ_pos 895)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig896.1 FixedTrigs.trig896.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-8513289594253, -8513042706033⟩, ⟨5181965137827, 5182301447191⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_299 : Encloses ⟨⟨7260323717445, 7260446870022⟩, ⟨-6759739805340, -6759622961322⟩⟩ (paired 299) := by
  let box1 : Box := ⟨mulBoundsE ⟨9392941630063, 9392941630064⟩ ⟨-53925832398097, -53922943871678⟩, negBoundsE (mulBoundsE ⟨9392941630063, 9392941630064⟩ ⟨276261031316830, 276261630215214⟩)⟩
  have h1 : Encloses box1 (value 898) := by
    exact endpoint_power_boxE (n := 898) (Nat.succ_pos 897)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig898.1 FixedTrigs.trig898.2
  let box2 : Box := ⟨mulBoundsE ⟨9387716071032, 9387716071033⟩ ⟨-271645324449545, -271644522059726⟩, negBoundsE (mulBoundsE ⟨9387716071032, 9387716071033⟩ ⟨73735907405214, 73738811545954⟩)⟩
  have h2 : Encloses box2 (value 899) := by
    exact endpoint_power_boxE (n := 899) (Nat.succ_pos 898)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig899.1 FixedTrigs.trig899.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7260323717445, 7260446870022⟩, ⟨-6759739805340, -6759622961322⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk11_list_sound : List.Forall₂ Encloses chunkBoxes11 ((List.range' 275 25).map paired) := by
  dsimp only [chunkBoxes11]
  refine List.Forall₂.cons pair_275 ?_
  refine List.Forall₂.cons pair_276 ?_
  refine List.Forall₂.cons pair_277 ?_
  refine List.Forall₂.cons pair_278 ?_
  refine List.Forall₂.cons pair_279 ?_
  refine List.Forall₂.cons pair_280 ?_
  refine List.Forall₂.cons pair_281 ?_
  refine List.Forall₂.cons pair_282 ?_
  refine List.Forall₂.cons pair_283 ?_
  refine List.Forall₂.cons pair_284 ?_
  refine List.Forall₂.cons pair_285 ?_
  refine List.Forall₂.cons pair_286 ?_
  refine List.Forall₂.cons pair_287 ?_
  refine List.Forall₂.cons pair_288 ?_
  refine List.Forall₂.cons pair_289 ?_
  refine List.Forall₂.cons pair_290 ?_
  refine List.Forall₂.cons pair_291 ?_
  refine List.Forall₂.cons pair_292 ?_
  refine List.Forall₂.cons pair_293 ?_
  refine List.Forall₂.cons pair_294 ?_
  refine List.Forall₂.cons pair_295 ?_
  refine List.Forall₂.cons pair_296 ?_
  refine List.Forall₂.cons pair_297 ?_
  refine List.Forall₂.cons pair_298 ?_
  refine List.Forall₂.cons pair_299 ?_
  exact List.Forall₂.nil

theorem chunk11_encloses : Encloses chunkBox11 (blockValue 275 25) := by
  rw [← chunk11_eq]
  exact sum_sound chunk11_list_sound

end F8Direct.FixedEndpoint