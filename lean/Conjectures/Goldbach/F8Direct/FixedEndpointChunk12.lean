import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedTrigs18
import Conjectures.Goldbach.F8Direct.FixedTrigs19
import Conjectures.Goldbach.F8Direct.FixedTrigs20

namespace F8Direct.FixedEndpoint
open FixedPoint FixedFastMul

def chunkBoxes12 : List Box := [
  ⟨⟨-5812084138632, -5811974401880⟩, ⟨7982139079199, 7982310395829⟩⟩,
  ⟨⟨4263197008596, 4263388200283⟩, ⟨-8855602788168, -8855409420629⟩⟩,
  ⟨⟨-2694322897423, -2694222309766⟩, ⟨9404559307592, 9404736986507⟩⟩,
  ⟨⟨1168279917192, 1168420193964⟩, ⟨-9667745909927, -9667503695457⟩⟩,
  ⟨⟨267610734367, 267716432463⟩, ⟨9689500335461, 9689699785326⟩⟩,
  ⟨⟨-1582228142108, -1582108749637⟩, ⟨-9518473279042, -9518235222385⟩⟩,
  ⟨⟨2756576745323, 2756817677054⟩, ⟨9200734881095, 9200945361291⟩⟩,
  ⟨⟨-3783554713529, -3783439687389⟩, ⟨-8780881990546, -8780727611032⟩⟩,
  ⟨⟨4663021500525, 4663125573556⟩, ⟨8297233425678, 8297412877538⟩⟩,
  ⟨⟨-5401918443370, -5401841379930⟩, ⟨-7784201882796, -7783934155923⟩⟩,
  ⟨⟨6010201155193, 6010356325553⟩, ⟨7269049901497, 7269227603088⟩⟩,
  ⟨⟨-6500901604917, -6500746346396⟩, ⟨-6775344791637, -6775213211458⟩⟩,
  ⟨⟨6886799720122, 6886949257132⟩, ⟨6320296264634, 6320382890431⟩⟩,
  ⟨⟨-7181586163878, -7181469451963⟩, ⟨-5917963343945, -5917782333233⟩⟩,
  ⟨⟨7396702676742, 7396944491302⟩, ⟨5577704651953, 5577825876086⟩⟩,
  ⟨⟨-7543244897338, -7543130536539⟩, ⟨-5306917262987, -5306774947701⟩⟩,
  ⟨⟨7628964284130, 7629172057316⟩, ⟨5109379182678, 5109487774534⟩⟩,
  ⟨⟨-7660790593165, -7660638217707⟩, ⟨-4987873971925, -4987659328365⟩⟩,
  ⟨⟨7641999035057, 7642173270736⟩, ⟨4942297780398, 4942402471315⟩⟩,
  ⟨⟨-7574915536089, -7574778401240⟩, ⟨-4972213962120, -4972110607107⟩⟩,
  ⟨⟨7458352392625, 7458524329288⟩, ⟨5074701034559, 5074808495887⟩⟩,
  ⟨⟨-7290296905282, -7290148152535⟩, ⟨-5246313347659, -5246169299164⟩⟩,
  ⟨⟨7065581276446, 7065807815653⟩, ⟨5481144167884, 5481232320255⟩⟩,
  ⟨⟨-6778815834693, -6778713438254⟩, ⟨-5772493155664, -5772350086042⟩⟩,
  ⟨⟨6422078074307, 6422199522930⟩, ⟨6110715897982, 6110833382777⟩⟩
]

def chunkBox12 : Box := ⟨⟨-175295349799, -171615926006⟩, ⟨6873430224194, 6877436302368⟩⟩

private theorem chunk12_eq : sumBoxes chunkBoxes12 = chunkBox12 := by decide

private theorem pair_300 : Encloses ⟨⟨-5812084138632, -5811974401880⟩, ⟨7982139079199, 7982310395829⟩⟩ (paired 300) := by
  let box1 : Box := ⟨mulBoundsE ⟨9377291063851, 9377291063852⟩ ⟨106065340846669, 106068282467352⟩, negBoundsE (mulBoundsE ⟨9377291063851, 9377291063852⟩ ⟨-260726470124678, -260725326230203⟩)⟩
  have h1 : Encloses box1 (value 901) := by
    exact endpoint_power_boxE (n := 901) (Nat.succ_pos 900)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig901.1 FixedTrigs.trig901.2
  let box2 : Box := ⟨mulBoundsE ⟨9372091567436, 9372091567437⟩ ⟨280679984592930, 280680337098624⟩, negBoundsE (mulBoundsE ⟨9372091567436, 9372091567437⟩ ⟨-21139876721616, -21135876044498⟩)⟩
  have h2 : Encloses box2 (value 902) := by
    exact endpoint_power_boxE (n := 902) (Nat.succ_pos 901)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig902.1 FixedTrigs.trig902.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5812084138632, -5811974401880⟩, ⟨7982139079199, 7982310395829⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_301 : Encloses ⟨⟨4263197008596, 4263388200283⟩, ⟨-8855602788168, -8855409420629⟩⟩ (paired 301) := by
  let box1 : Box := ⟨mulBoundsE ⟨9361718468997, 9361718468998⟩ ⟨-151629251142716, -151623850551514⟩, negBoundsE (mulBoundsE ⟨9361718468997, 9361718468998⟩ ⟨237143110094600, 237146049477851⟩)⟩
  have h1 : Encloses box1 (value 904) := by
    exact endpoint_power_boxE (n := 904) (Nat.succ_pos 903)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig904.1 FixedTrigs.trig904.2
  let box2 : Box := ⟨mulBoundsE ⟨9356544819268, 9356544819269⟩ ⟨-279964126398111, -279963778314468⟩, negBoundsE (mulBoundsE ⟨9356544819268, 9356544819269⟩ ⟨-29127850352415, -29124974243244⟩)⟩
  have h2 : Encloses box2 (value 905) := by
    exact endpoint_power_boxE (n := 905) (Nat.succ_pos 904)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig905.1 FixedTrigs.trig905.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4263197008596, 4263388200283⟩, ⟨-8855602788168, -8855409420629⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_302 : Encloses ⟨⟨-2694322897423, -2694222309766⟩, ⟨9404559307592, 9404736986507⟩⟩ (paired 302) := by
  let box1 : Box := ⟨mulBoundsE ⟨9346223200220, 9346223200221⟩ ⟨189871832174982, 189873735913356⟩, negBoundsE (mulBoundsE ⟨9346223200220, 9346223200221⟩ ⟨-207790186998000, -207788879267721⟩)⟩
  have h1 : Encloses box1 (value 907) := by
    exact endpoint_power_boxE (n := 907) (Nat.succ_pos 906)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig907.1 FixedTrigs.trig907.2
  let box2 : Box := ⟨mulBoundsE ⟨9341075183746, 9341075183747⟩ ⟨271163482551610, 271164608775676⟩, negBoundsE (mulBoundsE ⟨9341075183746, 9341075183747⟩ ⟨75484551194493, 75488596748974⟩)⟩
  have h2 : Encloses box2 (value 908) := by
    exact endpoint_power_boxE (n := 908) (Nat.succ_pos 907)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig908.1 FixedTrigs.trig908.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-2694322897423, -2694222309766⟩, ⟨9404559307592, 9404736986507⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_303 : Encloses ⟨⟨1168279917192, 1168420193964⟩, ⟨-9667745909927, -9667503695457⟩⟩ (paired 303) := by
  let box1 : Box := ⟨mulBoundsE ⟨9330804619690, 9330804619691⟩ ⟨-220651306970544, -220647854850782⟩, negBoundsE (mulBoundsE ⟨9330804619690, 9330804619691⟩ ⟨174759728212920, 174765238587526⟩)⟩
  have h1 : Encloses box1 (value 910) := by
    exact endpoint_power_boxE (n := 910) (Nat.succ_pos 909)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig910.1 FixedTrigs.trig910.2
  let box2 : Box := ⟨mulBoundsE ⟨9325682025497, 9325682025498⟩ ⟨-256035222273498, -256034442347145⟩, negBoundsE (mulBoundsE ⟨9325682025497, 9325682025498⟩ ⟨-116938177420734, -116936380117059⟩)⟩
  have h2 : Encloses box2 (value 911) := by
    exact endpoint_power_boxE (n := 911) (Nat.succ_pos 910)
      (sqrt_from_checked_block FixedSqrtTable.block18_checked (by
        simp only [FixedSqrtTable.block18, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig911.1 FixedTrigs.trig911.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨1168279917192, 1168420193964⟩, ⟨-9667745909927, -9667503695457⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_304 : Encloses ⟨⟨267610734367, 267716432463⟩, ⟨9689500335461, 9689699785326⟩⟩ (paired 304) := by
  let box1 : Box := ⟨mulBoundsE ⟨9315462096919, 9315462096920⟩ ⟨244243770494523, 244245291267890⟩, negBoundsE (mulBoundsE ⟨9315462096919, 9315462096920⟩ ⟨-139904222154315, -139901222421645⟩)⟩
  have h1 : Encloses box1 (value 913) := by
    exact endpoint_power_boxE (n := 913) (Nat.succ_pos 912)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig913.1 FixedTrigs.trig913.2
  let box2 : Box := ⟨mulBoundsE ⟨9310364716457, 9310364716458⟩ ⟨236285295319995, 236286969224523⟩, negBoundsE (mulBoundsE ⟨9310364716457, 9310364716458⟩ ⟨152959351201714, 152962379681266⟩)⟩
  have h2 : Encloses box2 (value 914) := by
    exact endpoint_power_boxE (n := 914) (Nat.succ_pos 913)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig914.1 FixedTrigs.trig914.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨267610734367, 267716432463⟩, ⟨9689500335461, 9689699785326⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_305 : Encloses ⟨⟨-1582228142108, -1582108749637⟩, ⟨-9518473279042, -9518235222385⟩⟩ (paired 305) := by
  let box1 : Box := ⟨mulBoundsE ⟨9300195008653, 9300195008654⟩ ⟨-261262124873904, -261260565968705⟩, negBoundsE (mulBoundsE ⟨9300195008653, 9300195008654⟩ ⟨104738928707710, 104743021847179⟩)⟩
  have h1 : Encloses box1 (value 916) := by
    exact endpoint_power_boxE (n := 916) (Nat.succ_pos 915)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig916.1 FixedTrigs.trig916.2
  let box2 : Box := ⟨mulBoundsE ⟨9295122635759, 9295122635760⟩ ⟨-213493706956295, -213491651268582⟩, negBoundsE (mulBoundsE ⟨9295122635759, 9295122635760⟩ ⟨-183438302255943, -183435188795595⟩)⟩
  have h2 : Encloses box2 (value 917) := by
    exact endpoint_power_boxE (n := 917) (Nat.succ_pos 916)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig917.1 FixedTrigs.trig917.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-1582228142108, -1582108749637⟩, ⟨-9518473279042, -9518235222385⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_306 : Encloses ⟨⟨2756576745323, 2756817677054⟩, ⟨9200734881095, 9200945361291⟩⟩ (paired 306) := by
  let box1 : Box := ⟨mulBoundsE ⟨9285002738762, 9285002738763⟩ ⟨272505672695098, 272506156482910⟩, negBoundsE (mulBoundsE ⟨9285002738762, 9285002738763⟩ ⟨-70489810031370, -70488046777958⟩)⟩
  have h1 : Encloses box1 (value 919) := by
    exact endpoint_power_boxE (n := 919) (Nat.succ_pos 918)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig919.1 FixedTrigs.trig919.2
  let box2 : Box := ⟨mulBoundsE ⟨9279955169627, 9279955169628⟩ ⟨189035958230824, 189042782001008⟩, negBoundsE (mulBoundsE ⟨9279955169627, 9279955169628⟩ ⟨208545719631076, 208550339598949⟩)⟩
  have h2 : Encloses box2 (value 920) := by
    exact endpoint_power_boxE (n := 920) (Nat.succ_pos 919)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig920.1 FixedTrigs.trig920.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨2756576745323, 2756817677054⟩, ⟨9200734881095, 9200945361291⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_307 : Encloses ⟨⟨-3783554713529, -3783439687389⟩, ⟨-8780881990546, -8780727611032⟩⟩ (paired 307) := by
  let box1 : Box := ⟨mulBoundsE ⟨9269884678142, 9269884678143⟩ ⟨-278890883754239, -278890445740797⟩, negBoundsE (mulBoundsE ⟨9269884678142, 9269884678143⟩ ⟨38053252753140, 38056132449885⟩)⟩
  have h1 : Encloses box1 (value 922) := by
    exact endpoint_power_boxE (n := 922) (Nat.succ_pos 921)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig922.1 FixedTrigs.trig922.2
  let box2 : Box := ⟨mulBoundsE ⟨9264861711272, 9264861711273⟩ ⟨-164097287076481, -164094230728074⟩, negBoundsE (mulBoundsE ⟨9264861711272, 9264861711273⟩ ⟨-228694465250690, -228692656317826⟩)⟩
  have h2 : Encloses box2 (value 923) := by
    exact endpoint_power_boxE (n := 923) (Nat.succ_pos 922)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig923.1 FixedTrigs.trig923.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-3783554713529, -3783439687389⟩, ⟨-8780881990546, -8780727611032⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_308 : Encloses ⟨⟨4663021500525, 4663125573556⟩, ⟨8297233425678, 8297412877538⟩⟩ (paired 308) := by
  let box1 : Box := ⟨mulBoundsE ⟨9254840224606, 9254840224607⟩ ⟨281359046085790, 281359213829139⟩, negBoundsE (mulBoundsE ⟨9254840224606, 9254840224607⟩ ⟨-8076777107813, -8072835899685⟩)⟩
  have h1 : Encloses box1 (value 925) := by
    exact endpoint_power_boxE (n := 925) (Nat.succ_pos 924)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig925.1 FixedTrigs.trig925.2
  let box2 : Box := ⟨mulBoundsE ⟨9249841660793, 9249841660794⟩ ⟨139611190639980, 139614189774001⟩, negBoundsE (mulBoundsE ⟨9249841660793, 9249841660794⟩ ⟨244409673349023, 244411190775626⟩)⟩
  have h2 : Encloses box2 (value 926) := by
    exact endpoint_power_boxE (n := 926) (Nat.succ_pos 925)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig926.1 FixedTrigs.trig926.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨4663021500525, 4663125573556⟩, ⟨8297233425678, 8297412877538⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_309 : Encloses ⟨⟨-5401918443370, -5401841379930⟩, ⟨-7784201882796, -7783934155923⟩⟩ (paired 309) := by
  let box1 : Box := ⟨mulBoundsE ⟨9239868782787, 9239868782788⟩ ⟨-280830244809008, -280829692978581⟩, negBoundsE (mulBoundsE ⟨9239868782787, 9239868782788⟩ ⟨-19048140028185, -19040759773514⟩)⟩
  have h1 : Encloses box1 (value 928) := by
    exact endpoint_power_boxE (n := 928) (Nat.succ_pos 927)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
      FixedTrigs.trig928.1 FixedTrigs.trig928.2
  let box2 : Box := ⟨mulBoundsE ⟨9234894425074, 9234894425075⟩ ⟨-116335529933555, -116333733206109⟩, negBoundsE (mulBoundsE ⟨9234894425074, 9234894425075⟩ ⟨-256309607511649, -256308831560204⟩)⟩
  have h2 : Encloses box2 (value 929) := by
    exact endpoint_power_boxE (n := 929) (Nat.succ_pos 928)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
      FixedTrigs.trig929.1 FixedTrigs.trig929.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-5401918443370, -5401841379930⟩, ⟨-7784201882796, -7783934155923⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_310 : Encloses ⟨⟨6010201155193, 6010356325553⟩, ⟨7269049901497, 7269227603088⟩⟩ (paired 310) := by
  let box1 : Box := ⟨mulBoundsE ⟨9224969764039, 9224969764040⟩ ⟨278158039414402, 278158701246325⟩, negBoundsE (mulBoundsE ⟨9224969764039, 9224969764040⟩ ⟨43080281593037, 43084294088614⟩)⟩
  have h1 : Encloses box1 (value 931) := by
    exact endpoint_power_boxE (n := 931) (Nat.succ_pos 930)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
      FixedTrigs.trig931.1 FixedTrigs.trig931.2
  let box2 : Box := ⟨mulBoundsE ⟨9220019417686, 9220019417687⟩ ⟨94819833043694, 94823908001800⟩, negBoundsE (mulBoundsE ⟨9220019417686, 9220019417687⟩ ⟨265021888925539, 265023299269600⟩)⟩
  have h2 : Encloses box2 (value 932) := by
    exact endpoint_power_boxE (n := 932) (Nat.succ_pos 931)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
      FixedTrigs.trig932.1 FixedTrigs.trig932.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6010201155193, 6010356325553⟩, ⟨7269049901497, 7269227603088⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_311 : Encloses ⟨⟨-6500901604917, -6500746346396⟩, ⟨-6775344791637, -6775213211458⟩⟩ (paired 311) := by
  let box1 : Box := ⟨mulBoundsE ⟨9210142586337, 9210142586338⟩ ⟨-274112320428583, -274111618896009⟩, negBoundsE (mulBoundsE ⟨9210142586337, 9210142586338⟩ ⟨-63960736504340, -63957840727060⟩)⟩
  have h1 : Encloses box1 (value 934) := by
    exact endpoint_power_boxE (n := 934) (Nat.succ_pos 933)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
      FixedTrigs.trig934.1 FixedTrigs.trig934.2
  let box2 : Box := ⟨mulBoundsE ⟨9205216058792, 9205216058793⟩ ⟨-75479995658161, -75475950106967⟩, negBoundsE (mulBoundsE ⟨9205216058792, 9205216058793⟩ ⟨-271167002936167, -271165876834930⟩)⟩
  have h2 : Encloses box2 (value 935) := by
    exact endpoint_power_boxE (n := 935) (Nat.succ_pos 934)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
      FixedTrigs.trig935.1 FixedTrigs.trig935.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6500901604917, -6500746346396⟩, ⟨-6775344791637, -6775213211458⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_312 : Encloses ⟨⟨6886799720122, 6886949257132⟩, ⟨6320296264634, 6320382890431⟩⟩ (paired 312) := by
  let box1 : Box := ⟨mulBoundsE ⟨9195386674185, 9195386674186⟩ ⟨269357881809866, 269358435457121⟩, negBoundsE (mulBoundsE ⟨9195386674185, 9195386674186⟩ ⟨81695779055277, 81697548732275⟩)⟩
  have h1 : Encloses box1 (value 937) := by
    exact endpoint_power_boxE (n := 937) (Nat.succ_pos 936)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
      FixedTrigs.trig937.1 FixedTrigs.trig937.2
  let box2 : Box := ⟨mulBoundsE ⟨9190483775050, 9190483775051⟩ ⟨58577012853772, 58581038749047⟩, negBoundsE (mulBoundsE ⟨9190483775050, 9190483775051⟩ ⟨275311491402439, 275312373851004⟩)⟩
  have h2 : Encloses box2 (value 938) := by
    exact endpoint_power_boxE (n := 938) (Nat.succ_pos 937)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))
      FixedTrigs.trig938.1 FixedTrigs.trig938.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6886799720122, 6886949257132⟩, ⟨6320296264634, 6320382890431⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_313 : Encloses ⟨⟨-7181586163878, -7181469451963⟩, ⟨-5917963343945, -5917782333233⟩⟩ (paired 313) := by
  let box1 : Box := ⟨mulBoundsE ⟨9180701458521, 9180701458522⟩ ⟨-264460682910251, -264458855860661⟩, negBoundsE (mulBoundsE ⟨9180701458521, 9180701458522⟩ ⟨-96383072364884, -96377845728836⟩)⟩
  have h1 : Encloses box1 (value 940) := by
    exact endpoint_power_boxE (n := 940) (Nat.succ_pos 939)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))
      FixedTrigs.trig940.1 FixedTrigs.trig940.2
  let box2 : Box := ⟨mulBoundsE ⟨9175821999522, 9175821999523⟩ ⟨-44302718274165, -44300966073039⟩, negBoundsE (mulBoundsE ⟨9175821999522, 9175821999523⟩ ⟨-277966902953817, -277966579734854⟩)⟩
  have h2 : Encloses box2 (value 941) := by
    exact endpoint_power_boxE (n := 941) (Nat.succ_pos 940)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))
      FixedTrigs.trig941.1 FixedTrigs.trig941.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7181586163878, -7181469451963⟩, ⟨-5917963343945, -5917782333233⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_314 : Encloses ⟨⟨7396702676742, 7396944491302⟩, ⟨5577704651953, 5577825876086⟩⟩ (paired 314) := by
  let box1 : Box := ⟨mulBoundsE ⟨9166086376621, 9166086376622⟩ ⟨259875847850264, 259877014077454⟩, negBoundsE (mulBoundsE ⟨9166086376621, 9166086376622⟩ ⟨108129943805269, 108132888375258⟩)⟩
  have h1 : Encloses box1 (value 943) := by
    exact endpoint_power_boxE (n := 943) (Nat.succ_pos 942)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))
      FixedTrigs.trig943.1 FixedTrigs.trig943.2
  let box2 : Box := ⟨mulBoundsE ⟨9161230171578, 9161230171579⟩ ⟨32746735350508, 32752998156524⟩, negBoundsE (mulBoundsE ⟨9161230171578, 9161230171579⟩ ⟨279562857175496, 279563635605489⟩)⟩
  have h2 : Encloses box2 (value 944) := by
    exact endpoint_power_boxE (n := 944) (Nat.succ_pos 943)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))
      FixedTrigs.trig944.1 FixedTrigs.trig944.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7396702676742, 7396944491302⟩, ⟨5577704651953, 5577825876086⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_315 : Encloses ⟨⟨-7543244897338, -7543130536539⟩, ⟨-5306917262987, -5306774947701⟩⟩ (paired 315) := by
  let box1 : Box := ⟨mulBoundsE ⟨9151540872017, 9151540872018⟩ ⟨-255970181556825, -255968410435204⟩, negBoundsE (mulBoundsE ⟨9151540872017, 9151540872018⟩ ⟨-117082753109740, -117078576119316⟩)⟩
  have h1 : Encloses box1 (value 946) := by
    exact endpoint_power_boxE (n := 946) (Nat.succ_pos 945)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))
      FixedTrigs.trig946.1 FixedTrigs.trig946.2
  let box2 : Box := ⟨mulBoundsE ⟨9146707736812, 9146707736813⟩ ⟨-23976154508847, -23974407299796⟩, negBoundsE (mulBoundsE ⟨9146707736812, 9146707736813⟩ ⟨-280452143154601, -280451942831990⟩)⟩
  have h2 : Encloses box2 (value 947) := by
    exact endpoint_power_boxE (n := 947) (Nat.succ_pos 946)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))
      FixedTrigs.trig947.1 FixedTrigs.trig947.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7543244897338, -7543130536539⟩, ⟨-5306917262987, -5306774947701⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_316 : Encloses ⟨⟨7628964284130, 7629172057316⟩, ⟨5109379182678, 5109487774534⟩⟩ (paired 316) := by
  let box1 : Box := ⟨mulBoundsE ⟨9137064394398, 9137064394399⟩ ⟨253006754393004, 253008087698041⟩, negBoundsE (mulBoundsE ⟨9137064394398, 9137064394399⟩ ⟨123349265285071, 123352233885050⟩)⟩
  have h1 : Encloses box1 (value 949) := by
    exact endpoint_power_boxE (n := 949) (Nat.succ_pos 948)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))
      FixedTrigs.trig949.1 FixedTrigs.trig949.2
  let box2 : Box := ⟨mulBoundsE ⟨9132254146950, 9132254146951⟩ ⟨17994479763915, 17999549756208⟩, negBoundsE (mulBoundsE ⟨9132254146950, 9132254146951⟩ ⟨280898850313735, 280899227175791⟩)⟩
  have h2 : Encloses box2 (value 950) := by
    exact endpoint_power_boxE (n := 950) (Nat.succ_pos 949)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))
      FixedTrigs.trig950.1 FixedTrigs.trig950.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7628964284130, 7629172057316⟩, ⟨5109379182678, 5109487774534⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_317 : Encloses ⟨⟨-7660790593165, -7660638217707⟩, ⟨-4987873971925, -4987659328365⟩⟩ (paired 317) := by
  let box1 : Box := ⟨mulBoundsE ⟨9122656399530, 9122656399531⟩ ⟨-251175547610513, -251172591167920⟩, negBoundsE (mulBoundsE ⟨9122656399530, 9122656399531⟩ ⟨-127045552180759, -127039074608556⟩)⟩
  have h1 : Encloses box1 (value 952) := by
    exact endpoint_power_boxE (n := 952) (Nat.succ_pos 951)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))
      FixedTrigs.trig952.1 FixedTrigs.trig952.2
  let box2 : Box := ⟨mulBoundsE ⟨9117868859762, 9117868859763⟩ ⟨-14815225395761, -14813479454047⟩, negBoundsE (mulBoundsE ⟨9117868859762, 9117868859763⟩ ⟨-281084930751885, -281084785528824⟩)⟩
  have h2 : Encloses box2 (value 953) := by
    exact endpoint_power_boxE (n := 953) (Nat.succ_pos 952)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))
      FixedTrigs.trig953.1 FixedTrigs.trig953.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7660790593165, -7660638217707⟩, ⟨-4987873971925, -4987659328365⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_318 : Encloses ⟨⟨7641999035057, 7642173270736⟩, ⟨4942297780398, 4942402471315⟩⟩ (paired 318) := by
  let box1 : Box := ⟨mulBoundsE ⟨9108316349167, 9108316349168⟩ ⟨250571832866359, 250573220690578⟩, negBoundsE (mulBoundsE ⟨9108316349167, 9108316349168⟩ ⟨128223202310592, 128226179506973⟩)⟩
  have h1 : Encloses box1 (value 955) := by
    exact endpoint_power_boxE (n := 955) (Nat.succ_pos 954)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))
      FixedTrigs.trig955.1 FixedTrigs.trig955.2
  let box2 : Box := ⟨mulBoundsE ⟨9103551338980, 9103551338981⟩ ⟨14414113173497, 14418111859215⟩, negBoundsE (mulBoundsE ⟨9103551338980, 9103551338981⟩ ⟨281105435070403, 281105693280165⟩)⟩
  have h2 : Encloses box2 (value 956) := by
    exact endpoint_power_boxE (n := 956) (Nat.succ_pos 955)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))
      FixedTrigs.trig956.1 FixedTrigs.trig956.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7641999035057, 7642173270736⟩, ⟨4942297780398, 4942402471315⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_319 : Encloses ⟨⟨-7574915536089, -7574778401240⟩, ⟨-4972213962120, -4972110607107⟩⟩ (paired 319) := by
  let box1 : Box := ⟨mulBoundsE ⟨9094043710966, 9094043710967⟩ ⟨-251230900425281, -251229527123408⟩, negBoundsE (mulBoundsE ⟨9094043710966, 9094043710967⟩ ⟨-126932737404982, -126929762538797⟩)⟩
  have h1 : Encloses box1 (value 958) := by
    exact endpoint_power_boxE (n := 958) (Nat.succ_pos 957)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))))))))))))))))
      FixedTrigs.trig958.1 FixedTrigs.trig958.2
  let box2 : Box := ⟨mulBoundsE ⟨9089301054211, 9089301054212⟩ ⟨-16786959322616, -16784086586825⟩, negBoundsE (mulBoundsE ⟨9089301054211, 9089301054212⟩ ⟨-280974147814659, -280973923563559⟩)⟩
  have h2 : Encloses box2 (value 959) := by
    exact endpoint_power_boxE (n := 959) (Nat.succ_pos 958)
      (sqrt_from_checked_block FixedSqrtTable.block19_checked (by
        simp only [FixedSqrtTable.block19, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))))))))))))))))))
      FixedTrigs.trig959.1 FixedTrigs.trig959.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7574915536089, -7574778401240⟩, ⟨-4972213962120, -4972110607107⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_320 : Encloses ⟨⟨7458352392625, 7458524329288⟩, ⟨5074701034559, 5074808495887⟩⟩ (paired 320) := by
  let box1 : Box := ⟨mulBoundsE ⟨9079837958408, 9079837958409⟩ ⟨253100460240662, 253101791404505⟩, negBoundsE (mulBoundsE ⟨9079837958408, 9079837958409⟩ ⟨123156879910660, 123159848180645⟩)⟩
  have h1 : Encloses box1 (value 961) := by
    exact endpoint_power_boxE (n := 961) (Nat.succ_pos 960)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inl trivial))
      FixedTrigs.trig961.1 FixedTrigs.trig961.2
  let box2 : Box := ⟨mulBoundsE ⟨9075117480855, 9075117480856⟩ ⟨21898922132250, 21902923084857⟩, negBoundsE (mulBoundsE ⟨9075117480855, 9075117480856⟩ ⟨280621471330957, 280621834550875⟩)⟩
  have h2 : Encloses box2 (value 962) := by
    exact endpoint_power_boxE (n := 962) (Nat.succ_pos 961)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inl trivial)))
      FixedTrigs.trig962.1 FixedTrigs.trig962.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7458352392625, 7458524329288⟩, ⟨5074701034559, 5074808495887⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_321 : Encloses ⟨⟨-7290296905282, -7290148152535⟩, ⟨-5246313347659, -5246169299164⟩⟩ (paired 321) := by
  let box1 : Box := ⟨mulBoundsE ⟨9065698570709, 9065698570710⟩ ⟨-256067316270652, -256065572576975⟩, negBoundsE (mulBoundsE ⟨9065698570709, 9065698570710⟩ ⟨-116870098320820, -116865979847326⟩)⟩
  have h1 : Encloses box1 (value 964) := by
    exact endpoint_power_boxE (n := 964) (Nat.succ_pos 963)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inl trivial))))
      FixedTrigs.trig964.1 FixedTrigs.trig964.2
  let box2 : Box := ⟨mulBoundsE ⟨9061000100028, 9061000100029⟩ ⟨-29733915781069, -29731039456863⟩, negBoundsE (mulBoundsE ⟨9061000100028, 9061000100029⟩ ⟨-279900413399951, -279900059221986⟩)⟩
  have h2 : Encloses box2 (value 965) := by
    exact endpoint_power_boxE (n := 965) (Nat.succ_pos 964)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
      FixedTrigs.trig965.1 FixedTrigs.trig965.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-7290296905282, -7290148152535⟩, ⟨-5246313347659, -5246169299164⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_322 : Encloses ⟨⟨7065581276446, 7065807815653⟩, ⟨5481144167884, 5481232320255⟩⟩ (paired 322) := by
  let box1 : Box := ⟨mulBoundsE ⟨9051625032747, 9051625032748⟩ ⟨259933172601796, 259933893964992⟩, negBoundsE (mulBoundsE ⟨9051625032747, 9051625032748⟩ ⟨107993183006245, 107994972151378⟩)⟩
  have h1 : Encloses box1 (value 967) := by
    exact endpoint_power_boxE (n := 967) (Nat.succ_pos 966)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
      FixedTrigs.trig967.1 FixedTrigs.trig967.2
  let box2 : Box := ⟨mulBoundsE ⟨9046948398474, 9046948398475⟩ ⟨40231914131601, 40238240641451⟩, negBoundsE (mulBoundsE ⟨9046948398474, 9046948398475⟩ ⟨278583983165472, 278584935753510⟩)⟩
  have h2 : Encloses box2 (value 968) := by
    exact endpoint_power_boxE (n := 968) (Nat.succ_pos 967)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
      FixedTrigs.trig968.1 FixedTrigs.trig968.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨7065581276446, 7065807815653⟩, ⟨5481144167884, 5481232320255⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_323 : Encloses ⟨⟨-6778815834693, -6778713438254⟩, ⟨-5772493155664, -5772350086042⟩⟩ (paired 323) := by
  let box1 : Box := ⟨mulBoundsE ⟨9037616834981, 9037616834982⟩ ⟨-264434483800466, -264433049187871⟩, negBoundsE (mulBoundsE ⟨9037616834981, 9037616834982⟩ ⟨-96453817782066, -96449739982321⟩)⟩
  have h1 : Encloses box1 (value 970) := by
    exact endpoint_power_boxE (n := 970) (Nat.succ_pos 969)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
      FixedTrigs.trig970.1 FixedTrigs.trig970.2
  let box2 : Box := ⟨mulBoundsE ⟨9032961868494, 9032961868495⟩ ⟨-53338691884128, -53336936473690⟩, negBoundsE (mulBoundsE ⟨9032961868494, 9032961868495⟩ ⟨-276375369086152, -276374990813097⟩)⟩
  have h2 : Encloses box2 (value 971) := by
    exact endpoint_power_boxE (n := 971) (Nat.succ_pos 970)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
      FixedTrigs.trig971.1 FixedTrigs.trig971.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨-6778815834693, -6778713438254⟩, ⟨-5772493155664, -5772350086042⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

private theorem pair_324 : Encloses ⟨⟨6422078074307, 6422199522930⟩, ⟨6110715897982, 6110833382777⟩⟩ (paired 324) := by
  let box1 : Box := ⟨mulBoundsE ⟨9023673473371, 9023673473372⟩ ⟨269219417413398, 269220307378959⟩, negBoundsE (mulBoundsE ⟨9023673473371, 9023673473372⟩ ⟨82149795794571, 82152708191217⟩)⟩
  have h1 : Encloses box1 (value 973) := by
    exact endpoint_power_boxE (n := 973) (Nat.succ_pos 972)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
      FixedTrigs.trig973.1 FixedTrigs.trig973.2
  let box2 : Box := ⟨mulBoundsE ⟨9019040007867, 9019040007868⟩ ⟨68928365380223, 68931265244150⟩, negBoundsE (mulBoundsE ⟨9019040007867, 9019040007868⟩ ⟨272904081431505, 272904834118355⟩)⟩
  have h2 : Encloses box2 (value 974) := by
    exact endpoint_power_boxE (n := 974) (Nat.succ_pos 973)
      (sqrt_from_checked_block FixedSqrtTable.block20_checked (by
        simp only [FixedSqrtTable.block20, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
      FixedTrigs.trig974.1 FixedTrigs.trig974.2
  have hp := box_sub_sound h1 h2
  have hbox : boxSub box1 box2 = ⟨⟨6422078074307, 6422199522930⟩, ⟨6110715897982, 6110833382777⟩⟩ := by decide
  rw [hbox] at hp
  exact hp

theorem chunk12_list_sound : List.Forall₂ Encloses chunkBoxes12 ((List.range' 300 25).map paired) := by
  dsimp only [chunkBoxes12]
  refine List.Forall₂.cons pair_300 ?_
  refine List.Forall₂.cons pair_301 ?_
  refine List.Forall₂.cons pair_302 ?_
  refine List.Forall₂.cons pair_303 ?_
  refine List.Forall₂.cons pair_304 ?_
  refine List.Forall₂.cons pair_305 ?_
  refine List.Forall₂.cons pair_306 ?_
  refine List.Forall₂.cons pair_307 ?_
  refine List.Forall₂.cons pair_308 ?_
  refine List.Forall₂.cons pair_309 ?_
  refine List.Forall₂.cons pair_310 ?_
  refine List.Forall₂.cons pair_311 ?_
  refine List.Forall₂.cons pair_312 ?_
  refine List.Forall₂.cons pair_313 ?_
  refine List.Forall₂.cons pair_314 ?_
  refine List.Forall₂.cons pair_315 ?_
  refine List.Forall₂.cons pair_316 ?_
  refine List.Forall₂.cons pair_317 ?_
  refine List.Forall₂.cons pair_318 ?_
  refine List.Forall₂.cons pair_319 ?_
  refine List.Forall₂.cons pair_320 ?_
  refine List.Forall₂.cons pair_321 ?_
  refine List.Forall₂.cons pair_322 ?_
  refine List.Forall₂.cons pair_323 ?_
  refine List.Forall₂.cons pair_324 ?_
  exact List.Forall₂.nil

theorem chunk12_encloses : Encloses chunkBox12 (blockValue 300 25) := by
  rw [← chunk12_eq]
  exact sum_sound chunk12_list_sound

end F8Direct.FixedEndpoint