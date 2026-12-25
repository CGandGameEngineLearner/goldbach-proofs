import Mathlib
import Conjectures.TriangleLogSaving.Nx06.Adaptive
import Conjectures.TriangleLogSaving.Nx06.Tape

/- NX06 supplies the incidence table, inverse and triangle extension. -/
namespace EdgeFour
open XFour Finset XFour.PairCuts

def W := range 177
def R (i : ℕ) : Finset ℕ :=
  if i < 175 then r i else if i = 175 then {48,49} else {48,67}
def inc (x : ℕ) : Finset ℕ :=
  pts x ∪ (if x = 48 ∨ x = 49 then {175} else ∅) ∪ (if x = 48 ∨ x = 67 then {176} else ∅)
def park : Finset ℕ := {28,43,50,131,85}
def scarce (i : ℕ) := park.filter (fun k => ¬ Disjoint (r k) (R i))
def childTable : List (Finset ℕ) := [
{28,29,30,31},
{32,33,34,35,36},
{37,38,39,40,41},
{42,43,44,45,46},
{47,48,49,50},
{51,52,53,54,55,56},
{57,58,59,60,61},
{62,63,64,65,66,67,68},
{69,70,71,72,73},
{74,75,76,77,78},
{79,80,81,82},
{83,84,85,86,87},
{88,89,90,91,92},
{93,94,95,96,97},
{98,99,100,101,102,103},
{104,105,106,107,108},
{109,110,111,112,113,114,115},
{116,117,118,119,120,121},
{122,123,124,125,126},
{127,128,129,130,131},
{132,133,134,135,136,137},
{138,139,140,141},
{142,143,144,145,146,147},
{148,149,150,151,152},
{153,154,155,156,157,158,159,160},
{161,162,163,164},
{165,166,167,168},
{169,170,171,172,173,174}]
def ch (i : ℕ) : Finset ℕ := childTable.getD i ∅
def free (i : ℕ) : Finset ℕ := R i \ (ch i).biUnion r

/- For each point x in row i, two rows j,k encoded by x+256*j+65536*k. -/
def guides : List (List ℕ) := [
[1581059,10838533,1450258,10770707,10640217,9920606,8933985,6655348,1778586,10901659,10953887],
[1580035,10905606,1449234,10710292,1403434,10646827,8552027,9983855,1777562,10844060,1341854,10952351],
[9075204,7310860,5940017,10972213,7838792,6198865,6455123,10840916,10446678,689003,10319212,6264196,6008464,6850963,764052,5867157,8873386],
[1732107,10703885,822805,6199839,9793569,9200685,8097590,10638911,6859840,9858371,9467724,6135632,7700565,5330800,7116913,8224637,7505030,10779784,10314147],
[5875970,8670986,10776078,9786142,8480315,10384961,8868171,5934415,10968408,9396319,7509856,9852003,9132149,10903420,1214865,7122322,9597093],
[11168015,893222,6003497,8093746,6659650,10712644,10778445,1538150,5872743,10968173,9463667,9138807,10645375,5938560,8229505,5801858,6456963,762008,10910873],
[5806359,10974232,1663769,9796379,1088028,6127389,1022759,5931048,10249262,6261807,8736823,11294270,6197577,9141582,6656594,7832430,9862312],
[960768,5808385,7178759,10648072,1157920,9133346,9721124,1274181,7115078,5942618,693093,10321001,8101758,6262921,9401228,8233111,1335713,10837666],
[6138384,9398545,10056726,9724698,6269731,10769701,10709548,9855536,1272627,10904884,9261113,5997882,9466183,5526114,7309412,9791353,6204795,7112586,1224334,5932175,9532061,9130406,10836391],
[5459721,9468984,6193468,10315325,7177802,10970967,9666140,5866077,10451048,1530986,10845554,9134710,8097144,10775674,10643589,5799815,1799051,9532813,6006934,10910112,8876196,6266025],
[611081,3113994,427319,4558137,8859979,34913,4674658,9651045,8595563,2971504,9127590],
[610057,10693133,9777182,496676,10765861,437310,10628159,4674146,9842531,104559,2969968,11020692,10499992],
[10567169,3123458,10755347,9317141,3774743,8404264,10171177,10692145,4687162,9253199,10624601,4173146,4948573,10237543,1527146,10958189,9121909,10303616,8860802,5013383,8669583,2600592,8792469,4892822,10887067,10831271],
[4565520,8338461,2923039,9126178,4631331,10564390,3771439,4882748,9517641,10432080,9840465,10956632,38750,9384031,4697467,10891644,9774468,9453449,1328289,10829986,10300835,5020841],
[11091456,10820613,1653529,4559898,232493,10238510,4625968,10897460,295227,10308413,3513922,3773010,8332883,10430294,10964055,9450611,9248372,9128566,4691321,3704451,8857002],
[10887174,371215,4624145,10173735,1385002,4694828,1263667,10954293,2993216,9519686,10822996,2922609,10767226,10636421,4556682,11350674,2591123],
[4164103,1714699,2461196,10760206,10690836,10107932,9775905,9841987,1262149,4558919,5015114,3250016,4622436,9123191,10631295,3048582,1789579,9388172,4690333,4884388,3117733],
[563478,10959384,11223328,10625579,302657,10695748,10233416,9448524,10761549,3047509,1521254,4890472,10299500,3769198,9522829,10822556,1320094,10898336],
[166404,10633224,9779995,3440690,2985782,4886584,9124430,98907,5018460,10306409,10833266,4951416,2916221,10436478,3707521,10759816,11422094,8991377,10503319,10893209,9845160],
[6110237,5913896,8074290,7030835,288315,6179388,7422533,6432339,7679573,97883,5851997,665707,7813486,8203389,5786759],
[3100426,413751,4676410,5008714,3232075,21089,4616036,5780610,6436995,7483014,7095690,5917071,1192593,6825875,5843349,7939230,6374561,4878500,6628778],
[162308,7159559,6111522,6955562,222253,6240559,4542521,8206926,5910863,6626932,5779573,4874870,7484791,8080248,4608422],
[2453260,4614417,2170130,797461,8072502,4881464,7094854,4550983,6175305,7810124,6633810,5013084,3170399,672613,6763635,8206465,6242185,4223884,7687821,4682397,3109029],
[4547354,8076059,3167006,7351073,480548,4612656,2977091,6170449,24670,7483744,3101795,7878246,6049130,87919,7089265,4679545,6235524,8141224],
[2104323,554006,5781783,1063964,6171679,998695,5976873,3826734,4941373,292417,6632770,7808584,6106704,6760278,5846631,4880488,8143721,7678060,8077182,5912704,8209559,735128,2974115,6245545],
[5783041,4225544,5515789,3173902,5840147,7151892,6503193,4609317,865062,7676459,4680236,5908017,2905663,3438148,7812429,5971545,7097210,3698559,5007493,8138376],
[6429701,6823942,7219723,3830808,6637620,7087669,2452308,5007191,6106968,3497069,8211826,6238588,731540,4873110,8140697,5775259,7807900,1975455,4946336,6176930,5850535],
[933376,5844738,354575,4545808,1130784,6243875,415294,2975808,5914458,6178683,7556747,1198478,5973904,7090834,2301850],
[1581059,10838533],
[1450258,10770707],
[10640217,6655348,10953887],
[1778586,10901659],
[1580035,10905606],
[1449234,10710292],
[1403434,10646827],
[1777562,10844060],
[1341854,10952351],
[7310860,10840916,6264196,8873386],
[5940017,10972213,7838792,6455123],
[6198865,10446678,6008464,6850963],
[689003,10319212],
[764052,5867157],
[1732107,10703885],
[822805,9793569],
[6199839,10638911,9467724,7116913,8224637],
[8097590,6859840,9858371,5330800,10314147],
[6135632,7700565,7505030,10779784],
[5875970,8670986,10968408,9852003,9597093],
[10776078,9786142,9396319,9132149],
[8868171,5934415,7509856,10903420],
[1214865,7122322],
[893222,6003497],
[8093746,10712644,9463667,5801858],
[6659650,10778445,10968173,9138807],
[1538150,5872743],
[762008,10910873],
[10645375,5938560,8229505,6456963],
[5806359,6261807,6656594,7832430,9862312],
[10974232,10249262,6197577,9141582],
[1663769,9796379],
[1088028,6127389],
[1022759,5931048],
[960768,5808385],
[7178759,5942618,8101758,6262921],
[10648072,9401228,10837666],
[1157920,9133346],
[1274181,7115078],
[693093,10321001],
[8233111,1335713],
[6138384,9724698,9261113,9466183,7112586,10836391],
[9398545,6269731,10769701,9855536,7309412,9130406],
[10709548,5997882,5526114,9791353,6204795,9532061],
[1272627,10904884],
[1224334,5932175],
[9468984,6193468,10451048,9134710,6006934,8876196],
[10315325,5866077,8097144,10775674,10910112],
[7177802,10970967,9666140,10643589,5799815,6266025],
[1530986,10845554],
[1799051,9532813],
[611081,3113994],
[427319,4558137],
[8859979,2971504,9127590],
[34913,4674658],
[610057,9777182],
[10693133,4674146,9842531],
[496676,10765861],
[437310,10628159],
[104559,2969968],
[10567169,3774743,9121909,8860802,5013383,10887067],
[3123458,10755347,4948573,10237543,8792469,10831271],
[8404264,10692145,9253199,4173146,10303616,8669583],
[10171177,4687162,10624601,2600592,4892822],
[1527146,10958189],
[4565520,8338461,9126178,10432080,10956632],
[2923039,4882748,9517641,9840465,4697467,10829986],
[4631331,3771439,10891644,9774468,9453449,5020841],
[38750,9384031],
[1328289,10300835],
[10820613,4625968,8332883,9128566,3704451],
[1653529,4559898],
[232493,10238510],
[10897460,3513922,3773010,9248372,8857002],
[295227,10308413],
[10430294,10964055,9450611,4691321],
[10887174,2993216,10636421,2591123],
[371215,4624145],
[1385002,4694828],
[1263667,10822996],
[10954293,9519686,2922609,10767226,4556682,11350674],
[4164103,10690836,9841987,5015114],
[1714699,10760206],
[2461196,4622436,10631295],
[9775905,4884388,3117733],
[1262149,4558919],
[3250016,9123191,3048582,4690333],
[1789579,9388172],
[563478,10959384],
[10625579,3047509,10299500,9522829],
[302657,10695748],
[10233416,9448524,10761549,3769198,10822556],
[1521254,4890472],
[1320094,10898336],
[166404,10633224],
[9779995,3440690,2985782,4951416,10436478],
[4886584,10306409,10759816,10893209,9845160],
[9124430,10833266,2916221,3707521,10503319],
[98907,5018460],
[6110237,6432339,8203389,5786759],
[5913896,8074290,7679573],
[288315,6179388],
[97883,5851997],
[665707,7813486],
[3100426,7483014,5917071],
[413751,4676410],
[5008714,6436995,5843349],
[3232075,5780610,7095690,4878500,6628778],
[21089,4616036],
[1192593,6825875],
[162308,7159559],
[6111522,8206926,5779573,4874870,7484791,4608422],
[222253,6240559],
[4542521,5910863,6626932,8080248],
[2453260,797461],
[4614417,8072502,3170399,4223884],
[4881464,4550983,7810124,6763635,6242185],
[7094854,6175305,7687821,4682397],
[6633810,8206465,3109029],
[5013084,672613],
[4547354,480548],
[8076059,3167006,7351073,4679545,6235524],
[4612656,2977091,6170449,3101795,8141224],
[24670,7483744],
[87919,7089265],
[554006,5781783],
[1063964,6171679],
[998695,5976873],
[3826734,7808584,5846631,6245545],
[4941373,8143721,7678060,5912704,2974115],
[292417,6632770],
[6106704,6760278,4880488,8077182],
[8209559,735128],
[5783041,865062],
[4225544,7676459,2905663,5971545,3698559,5007493],
[5515789,7151892,4680236,5908017,3438148],
[3173902,5840147,4609317,7812429,7097210,8138376],
[6429701,2452308,8211826,7807900,6176930,5850535],
[6823942,6637620,6238588,8140697,5775259,4946336],
[3830808,7087669,5007191,6106968,3497069,1975455],
[731540,4873110],
[933376,5844738],
[354575,4545808],
[1130784,6243875],
[415294,2975808],
[5914458,6178683,7090834],
[1198478,5973904],
[9855536,5940017],
[4612656,2977091]]
def guide (i : ℕ) : List ℕ := guides.getD i []

/- Residual row pairs encoded by x+256*q. -/
def routes : List (List ℕ) := [
[1118,2145],
[2395,879],
[1796],
[1581],
[2363,1345],
[2063],
[2103,830],
[2084],
[1558],
[1033],
[4709,4459],
[3220,4760],
[4117],
[3110],
[3072],
[3111],
[3356],
[3360],
[3214,3985],
[6707,5701],
[6814,6305],
[6442],
[6418],
[6246,6762],
[6659],
[5913],
[6411],
[5771,6810],
[3843,517,2053,2309],
[4114,1043,1299,2067,2323,19219],
[1369,2393,2164,4511],
[4506,1179,1435,2459],
[3587,2310],
[3090,788],
[2090,811,2347],
[3226,668],
[2462,3231,3743],
[2132,1156,1668,2180,1450,2218],
[1329,2097,1077,2357,1352,1608,2387],
[849,1617,2129,2390,2192],
[1643,876,2412],
[2452,1429,2453],
[1035,2061,18189],
[533,1057],
[1567,1356,1661,2429],
[1846,1955],
[1872,1158,2182,1416,2440],
[1624,867,2147],
[782,1397,1653,1909,2421],
[2123,2127,2172,2428],
[657,1938,2194],
[1830],
[818,1586,2163,2419,1154,2434],
[845,2413,1143,2167],
[2406,615,2407],
[1944,2457],
[640,1920,1665,643,2435],
[1362,622,936],
[1865,2121,2377,18249,1358,1870,2382],
[2073,795],
[796,797],
[1319,1320],
[1024,1281],
[1114,2138,894,2430,2185,2441],
[674,2210,2466],
[2080,1058,1570,2082],
[2117,2118,2374],
[2405,873,1385,2409],
[1431,929],
[1863,650,1162,2442,167,679,2471],
[1827,560,1190],
[300,633,1915],
[563,52,1332],
[654,1167],
[824,1336,1848,1398,2166,18038,662,1188],
[890,1146,2170,416],
[599,1367,389,901,1671,681,1705],
[1386,1906],
[1931],
[5897,3082,4106],
[3127,3129,3641],
[3147,4171,6000,3494,3750,4262,25254],
[5986,6498,41826],
[5129,3358,4126],
[4109,5218,3427,4195],
[3620,3877,4133],
[3902,3903,4415,4671],
[3951],
[4375,3445,4213,3714,3463,3719,4743,411],
[4701,4455,3495,3751,4007],
[3889,4401,2639,3418,3712,4736],
[2618,345],
[4714,3693,4461],
[3856,4432,4688,3160],
[3644,4425,3665,3195,3963,4770],
[3631,3196,3716,4228,4233,4745,3241,3753],
[4191],
[4769,4771],
[261,2864,3376,4144,3155,3190,3446,4214,4726,3203,4227],
[4633],
[3373,3374,4398],
[3892,4418,4690,3188,4010,4266],
[3387,3133,4413,4669],
[3414,3159,3415,3927,4467,4723,2937,3449,4217],
[6,2880,3205,4229,4741],
[3343,3345,4113],
[2860,3116,4140,21548],
[3635,3412,3668],
[3125,3637,4405,4166,2929,3194,4474,4730,22906,2698,3210,3722,4234],
[4615,2883,3395,4675,3146,3658],
[2827,2830,3086],
[2660,3199,4735],
[3236,3748],
[3909,3399,3655],
[3424,3191,3703,3485,3997,24221],
[4491,3468,4748],
[3094,3352,3608],
[3883,4693,4237],
[3649,3140],
[3144,3656,3404,4684,3149,4173,156],
[3174,3432,3688,4712],
[158,3232,3744,4000,4768],
[4100,4104],
[3611,3122,4402,3382,3894,4150,3192,3704,3454],
[3384,3640,4152,4408,4232,4488,3496,3752],
[3406,3662,3186,3453,3713,4225],
[],
[6173,6739,44883,5757,6269,5255,6279,6535,6791],
[6184,5682,6229,6485],
[6203,5692,6204,6716],
[5723,6237,6493,6749,42077],
[5742,6254],
[2826,7055],
[5431,6458,6970],
[6474,6805],
[5451,4994,6530,5770,6026,6794,7050,5796,5802,6826],
[5732,6500],
[7057,7059],
[6404],
[6946,5710,6222,6734,6517,4982,5238,6774,2982,5286],
[6189,5679,5935,6191],
[5177,5199,6772,4984,6264],
[5132,5909],
[6929,5942,6198,5983],
[6200,6712,4940,6220,6476,5513,6281,7049],
[6217,6729,5277,6045],
[5458,6226,6273,5285,6053],
[4956],
[6436],
[5665,5753,5764,6788],
[5168,5424,35632,6225,6993,2659,5800,6312],
[5726,5216,5472],
[5745,6513],
[6678,4887,5399],
[4892,4895,5663,5919],
[4903,6441],
[5422,4936,6472,6728,5801,6825],
[4925,5737,4972,5248,6528],
[6465,5442,6722],
[4944,5974,5502,5758],
[6808],
[6182],
[6745,5247,5759,5253,6789],
[4913,6193],
[5925,6221,6733,6778,6280],
[5794,5287,7079],
[5500,6012,6297],
[6168,6453,5719,6231,7000],
[5270,6294],
[6400,5122,6658],
[5647,5392,6672],
[5411,5667,5923],
[6462],
[5466,6234,5755,6011,37243,5266],
[5262,5264,6288],
[1329],
[5168,5424,35632]]
def route (i : ℕ) : List ℕ := routes.getD i []

def Info (i : ℕ) : Prop :=
  R i ⊆ D ∧ (scarce i).card ≤ 2 ∧
  (∀ k ∈ ch i, k ∈ I ∧ 28 ≤ k ∧ i < 28 ∧ r k ⊆ R i) ∧
  (∀ j ∈ ch i, ∀ k ∈ ch i, j ≠ k → Disjoint (r j) (r k))

instance (i : ℕ) : Decidable (Info i) := by unfold Info; infer_instance

def Split (i x a b : ℕ) : Prop :=
  a ∈ I ∧ b ∈ I ∧ r a ∩ R i = {x} ∧ r b ∩ R i = {x} ∧ r a ∩ r b = {x}
instance (i x a b : ℕ) : Decidable (Split i x a b) := by unfold Split; infer_instance



section
variable {i j k x y z a b q : ℕ} {A B C : Finset ℕ}

local instance maskComm : Std.Commutative (fun a b : ℕ => a ||| b) := ⟨Nat.or_comm⟩
local instance maskAssoc : Std.Associative (fun a b : ℕ => a ||| b) := ⟨Nat.or_assoc⟩
def gather (S : Finset ℕ) (m : ℕ → ℕ) := S.fold (fun a b : ℕ => a ||| b) 0 m

lemma bitGather (S : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) :
    (gather S m).testBit i = true ↔ ∃ t ∈ S, (m t).testBit i = true := by
  induction S using Finset.induction_on with
  | empty => simp [gather]
  | @insert a s ha ih =>
    rw [gather,fold_insert ha,Nat.testBit_or]
    simp only [Bool.or_eq_true,mem_insert]
    rw [← gather,ih]
    exact ⟨fun h => h.elim (fun hi => ⟨a,Or.inl rfl,hi⟩)
      (fun ⟨t,ht,hi⟩ => ⟨t,Or.inr ht,hi⟩),fun ⟨t,ht,hi⟩ =>
        ht.elim (fun h => Or.inl (h ▸ hi)) fun h => Or.inr ⟨t,h,hi⟩⟩

def mask (S : Finset ℕ) : ℕ := gather S (fun x => 2^x)
lemma memMask (S : Finset ℕ) (i : ℕ) : (mask S).testBit i = true ↔ i ∈ S := by
  simp only [mask,bitGather,Nat.testBit_two_pow,decide_eq_true_eq,exists_eq_right]

lemma interOne (h : (mask A &&& mask B) = 2^x) : A ∩ B = {x} := by
  ext i
  have hi := congrArg (fun y : ℕ => y.testBit i) h
  change (mask A &&& mask B).testBit i = (2^x).testBit i at hi
  rw [mem_inter,mem_singleton,← memMask,← memMask,← Bool.and_eq_true,← Nat.testBit_and,hi,
    Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

def fullMask (i : ℕ) : ℕ := gather (R i) (fun x => mask (inc x))
def choices (i x : ℕ) := gather (route i).toFinset (fun v => if v % 256=x then 2^(v/256) else 0)
def TestM (i : ℕ) : Prop := Info i ∧ ∀ x ∈ R i, ∃ t ∈ guide i,
  let a := t/256 % 256
  let b := t/65536
  t % 256=x ∧ a < 175 ∧ b < 175 ∧
    (mask (r a) &&& mask (R i)) = 2^x ∧ (mask (r b) &&& mask (R i)) = 2^x ∧
    (mask (r a) &&& mask (r b)) = 2^x ∧
    (x ∈ free i → (fullMask a &&& fullMask b ||| fullMask i) = (choices i x ||| fullMask i))
instance (i : ℕ) : Decidable (TestM i) := by unfold TestM; infer_instance


end

section
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr0 : ∀ i : Fin 2, TestM (0+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr1 : ∀ i : Fin 2, TestM (2+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr2 : ∀ i : Fin 2, TestM (4+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr3 : ∀ i : Fin 2, TestM (6+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr4 : ∀ i : Fin 2, TestM (8+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr5 : ∀ i : Fin 2, TestM (10+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr6 : ∀ i : Fin 2, TestM (12+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr7 : ∀ i : Fin 2, TestM (14+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr8 : ∀ i : Fin 2, TestM (16+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr9 : ∀ i : Fin 2, TestM (18+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr10 : ∀ i : Fin 2, TestM (20+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr11 : ∀ i : Fin 2, TestM (22+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr12 : ∀ i : Fin 2, TestM (24+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr13 : ∀ i : Fin 2, TestM (26+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr14 : ∀ i : Fin 8, TestM (28+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr15 : ∀ i : Fin 8, TestM (36+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr16 : ∀ i : Fin 8, TestM (44+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr17 : ∀ i : Fin 8, TestM (52+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr18 : ∀ i : Fin 8, TestM (60+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr19 : ∀ i : Fin 8, TestM (68+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr20 : ∀ i : Fin 8, TestM (76+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr21 : ∀ i : Fin 8, TestM (84+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr22 : ∀ i : Fin 8, TestM (92+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr23 : ∀ i : Fin 8, TestM (100+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr24 : ∀ i : Fin 8, TestM (108+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr25 : ∀ i : Fin 8, TestM (116+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr26 : ∀ i : Fin 8, TestM (124+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr27 : ∀ i : Fin 8, TestM (132+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr28 : ∀ i : Fin 8, TestM (140+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr29 : ∀ i : Fin 8, TestM (148+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr30 : ∀ i : Fin 8, TestM (156+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr31 : ∀ i : Fin 8, TestM (164+i.val) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 32768 in
lemma pr32 : ∀ i : Fin 5, TestM (172+i.val) := by decide +kernel

set_option maxHeartbeats 9000000 in
lemma infoAll (i : ℕ) (hi : i ∈ W) : TestM i := by
  have h : i < 177 := mem_range.mp hi
  by_cases hx0 : i < 2
  · exact Eq.mp (congrArg TestM (show 0+(i-0)=i by omega)) (pr0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 4
  · exact Eq.mp (congrArg TestM (show 2+(i-2)=i by omega)) (pr1 ⟨i-2,by omega⟩)
  by_cases hx2 : i < 6
  · exact Eq.mp (congrArg TestM (show 4+(i-4)=i by omega)) (pr2 ⟨i-4,by omega⟩)
  by_cases hx3 : i < 8
  · exact Eq.mp (congrArg TestM (show 6+(i-6)=i by omega)) (pr3 ⟨i-6,by omega⟩)
  by_cases hx4 : i < 10
  · exact Eq.mp (congrArg TestM (show 8+(i-8)=i by omega)) (pr4 ⟨i-8,by omega⟩)
  by_cases hx5 : i < 12
  · exact Eq.mp (congrArg TestM (show 10+(i-10)=i by omega)) (pr5 ⟨i-10,by omega⟩)
  by_cases hx6 : i < 14
  · exact Eq.mp (congrArg TestM (show 12+(i-12)=i by omega)) (pr6 ⟨i-12,by omega⟩)
  by_cases hx7 : i < 16
  · exact Eq.mp (congrArg TestM (show 14+(i-14)=i by omega)) (pr7 ⟨i-14,by omega⟩)
  by_cases hx8 : i < 18
  · exact Eq.mp (congrArg TestM (show 16+(i-16)=i by omega)) (pr8 ⟨i-16,by omega⟩)
  by_cases hx9 : i < 20
  · exact Eq.mp (congrArg TestM (show 18+(i-18)=i by omega)) (pr9 ⟨i-18,by omega⟩)
  by_cases hx10 : i < 22
  · exact Eq.mp (congrArg TestM (show 20+(i-20)=i by omega)) (pr10 ⟨i-20,by omega⟩)
  by_cases hx11 : i < 24
  · exact Eq.mp (congrArg TestM (show 22+(i-22)=i by omega)) (pr11 ⟨i-22,by omega⟩)
  by_cases hx12 : i < 26
  · exact Eq.mp (congrArg TestM (show 24+(i-24)=i by omega)) (pr12 ⟨i-24,by omega⟩)
  by_cases hx13 : i < 28
  · exact Eq.mp (congrArg TestM (show 26+(i-26)=i by omega)) (pr13 ⟨i-26,by omega⟩)
  by_cases hx14 : i < 36
  · exact Eq.mp (congrArg TestM (show 28+(i-28)=i by omega)) (pr14 ⟨i-28,by omega⟩)
  by_cases hx15 : i < 44
  · exact Eq.mp (congrArg TestM (show 36+(i-36)=i by omega)) (pr15 ⟨i-36,by omega⟩)
  by_cases hx16 : i < 52
  · exact Eq.mp (congrArg TestM (show 44+(i-44)=i by omega)) (pr16 ⟨i-44,by omega⟩)
  by_cases hx17 : i < 60
  · exact Eq.mp (congrArg TestM (show 52+(i-52)=i by omega)) (pr17 ⟨i-52,by omega⟩)
  by_cases hx18 : i < 68
  · exact Eq.mp (congrArg TestM (show 60+(i-60)=i by omega)) (pr18 ⟨i-60,by omega⟩)
  by_cases hx19 : i < 76
  · exact Eq.mp (congrArg TestM (show 68+(i-68)=i by omega)) (pr19 ⟨i-68,by omega⟩)
  by_cases hx20 : i < 84
  · exact Eq.mp (congrArg TestM (show 76+(i-76)=i by omega)) (pr20 ⟨i-76,by omega⟩)
  by_cases hx21 : i < 92
  · exact Eq.mp (congrArg TestM (show 84+(i-84)=i by omega)) (pr21 ⟨i-84,by omega⟩)
  by_cases hx22 : i < 100
  · exact Eq.mp (congrArg TestM (show 92+(i-92)=i by omega)) (pr22 ⟨i-92,by omega⟩)
  by_cases hx23 : i < 108
  · exact Eq.mp (congrArg TestM (show 100+(i-100)=i by omega)) (pr23 ⟨i-100,by omega⟩)
  by_cases hx24 : i < 116
  · exact Eq.mp (congrArg TestM (show 108+(i-108)=i by omega)) (pr24 ⟨i-108,by omega⟩)
  by_cases hx25 : i < 124
  · exact Eq.mp (congrArg TestM (show 116+(i-116)=i by omega)) (pr25 ⟨i-116,by omega⟩)
  by_cases hx26 : i < 132
  · exact Eq.mp (congrArg TestM (show 124+(i-124)=i by omega)) (pr26 ⟨i-124,by omega⟩)
  by_cases hx27 : i < 140
  · exact Eq.mp (congrArg TestM (show 132+(i-132)=i by omega)) (pr27 ⟨i-132,by omega⟩)
  by_cases hx28 : i < 148
  · exact Eq.mp (congrArg TestM (show 140+(i-140)=i by omega)) (pr28 ⟨i-140,by omega⟩)
  by_cases hx29 : i < 156
  · exact Eq.mp (congrArg TestM (show 148+(i-148)=i by omega)) (pr29 ⟨i-148,by omega⟩)
  by_cases hx30 : i < 164
  · exact Eq.mp (congrArg TestM (show 156+(i-156)=i by omega)) (pr30 ⟨i-156,by omega⟩)
  by_cases hx31 : i < 172
  · exact Eq.mp (congrArg TestM (show 164+(i-164)=i by omega)) (pr31 ⟨i-164,by omega⟩)
  exact Eq.mp (congrArg TestM (show 172+(i-172)=i by omega)) (pr32 ⟨i-172,by omega⟩)

end

section
variable {i j k x y z a b q : ℕ} {A B C : Finset ℕ}

lemma R_eq (hi : i ∈ I) : R i = r i := by unfold R; rw [ite_eq_left (show i<175 from mem_range.mp hi)]
lemma IW (hi : i ∈ I) : i ∈ W :=
  mem_range.mpr (lt_trans (mem_range.mp hi) (by decide : 175 < 177))
lemma R_in (hi : i ∈ W) : R i ⊆ D := (infoAll _ hi).1.1

lemma incident (hi : i ∈ W) (hx : x ∈ D) : i ∈ inc x ↔ x ∈ R i := by
  unfold inc R
  rw [← ptsOK x hx]
  have bi : i < 177 := mem_range.mp hi
  simp only [mem_union,mem_filter,I,mem_range]
  by_cases h : i < 175
  · rw [ite_eq_left h]
    split_ifs <;> simp [h,show i ≠ 175 by omega, show i ≠ 176 by omega]
  · rw [ite_eq_right h]
    rcases (show i = 175 ∨ i = 176 by omega) with rfl|rfl <;>
      split_ifs <;> simp_all

lemma maskSpec (hi : i ∈ W) (hj : j ∈ W) :
    (fullMask i).testBit j = true ↔ ¬ Disjoint (R i) (R j) := by
  rw [fullMask,bitGather,not_disjoint_iff]
  exact exists_congr (fun x => and_congr_right (fun h => (memMask _ _).trans
    (incident hj (R_in hi h))))

lemma options (h : (choices i x).testBit q = true) : (x+256*q) ∈ route i := by
  rw [choices,bitGather] at h
  obtain ⟨t,ht,hm⟩ := h
  by_cases e : t % 256=x
  · rw [ite_eq_left e,Nat.testBit_two_pow,decide_eq_true_eq] at hm
    have eq : x+256*q = t := by omega
    exact eq.symm ▸ List.mem_toFinset.mp ht
  · rw [ite_eq_right e] at hm
    simp at hm

def Way (i x a b : ℕ) :=
  ∀ j ∈ W, Disjoint (R i) (R j) → ¬ Disjoint (r a) (R j) → ¬ Disjoint (r b) (R j) →
    (x+256*j) ∈ route i

lemma usable (hi : i ∈ W) (hx : x ∈ R i) :
    ∃ a b, Split i x a b ∧ (x ∈ free i → Way i x a b) := by
  obtain ⟨t,_,_,ha,hb,wa,wb,wc,step⟩ := (infoAll i hi).2 x hx
  let a := t / 256 % 256
  let b := t / 65536
  have ai : a ∈ I := mem_range.mpr ha
  have bi : b ∈ I := mem_range.mpr hb
  refine ⟨a,b,⟨ai,bi,interOne wa,interOne wb,interOne wc⟩,?_⟩
  intro fr j hj dis av bv
  have ea : (fullMask a).testBit j = true :=
    (maskSpec (IW ai) hj).mpr (by rwa [R_eq ai])
  have eb : (fullMask b).testBit j = true :=
    (maskSpec (IW bi) hj).mpr (by rwa [R_eq bi])
  have ei : (fullMask i).testBit j ≠ true := fun h => (maskSpec hi hj).mp h dis
  have hs := congrArg (fun n : ℕ => n.testBit j) (step fr)
  change (fullMask a &&& fullMask b ||| fullMask i).testBit j =
    (choices i x ||| fullMask i).testBit j at hs
  rw [Nat.testBit_or,Nat.testBit_and,ea,eb,Nat.testBit_or] at hs
  apply options
  have ei' : (fullMask i).testBit j = false := by simpa using ei
  simpa [ei'] using hs.symm

lemma spare (hi : i ∈ W) (hj : j ∈ W) :
    ∃ k ∈ I, Disjoint (r k) (R i) ∧ Disjoint (r k) (R j) := by
  by_contra! h
  have ss : park ⊆ scarce i ∪ scarce j := by
    intro t ht
    have ti := (by decide : park ⊆ I) ht
    by_cases h1 : Disjoint (r t) (R i)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,h t ti h1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h1⟩)
  have h1 := (card_le_card ss).trans (card_union_le _ _)
  have h2 := (infoAll i hi).1.2.1
  have h3 := (infoAll j hj).1.2.1
  have h4 : park.card = 5 := by decide
  omega

end

section
variable {i j k x y u v q : ℕ} {a b c d p : ℕ → ℝ} {A B C : Finset ℕ}

def Wide (a : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ a x) ∧ 3 ≤ (D.filter fun x => 0 < a x).card
def EqS (a b : ℕ → ℝ) (C : Finset ℕ) := sc a C ^ 2 = sc b C ^ 2
def Active (a b : ℕ → ℝ) (i : ℕ) :=
  i ∈ W ∧ EqS a b (R i) ∧ sc a (R i) ≠ sc b (R i)

structure Pair (a b : ℕ → ℝ) : Prop where
  l : Wide a
  rgt : Wide b
  agr : ∀ i ∈ I, EqS a b (r i)

lemma Pair.pos (h : Pair a b) (hx : x ∈ D) : 0 ≤ (a+b) x := by
  rw [Pi.add_apply]
  linarith only [h.l.1 x hx,h.rgt.1 x hx]

lemma Pair.zero (h : Pair a b) (hx : x ∈ D) (hz : (a+b) x = 0) : a x = 0 ∧ b x = 0 := by
  rw [Pi.add_apply] at hz
  constructor <;> linarith only [hz,h.l.1 x hx,h.rgt.1 x hx]

lemma Active.half (h : Active a b i) :
    2 * ∑ x ∈ R i, (a+b) x = ∑ x ∈ D, (a+b) x := by
  have hr := (sq_eq_sq_iff_eq_or_eq_neg.mp h.2.1).resolve_left h.2.2
  simp only [measure _ _ (R_in h.1),Pi.add_apply,sum_add_distrib] at hr ⊢
  linarith only [hr]

lemma Pair.strictZero (h : Pair a b) (sub : A ⊆ B) (bd : B ⊆ D)
    (eq : ∑ x ∈ A, (a+b) x = ∑ x ∈ B, (a+b) x) (hx : x ∈ B) (hn : x ∉ A) :
    (a+b) x = 0 := by
  have hh := sum_sdiff_eq_sub (f:=a+b) sub
  rw [eq,sub_self] at hh
  exact (sum_eq_zero_iff_of_nonneg (fun x hx => h.pos (bd (mem_sdiff.mp hx).1))).mp hh _
    (mem_sdiff.mpr ⟨hx,hn⟩)

structure Flat (a b : ℕ → ℝ) (i j : ℕ) : Prop where
  pair : Pair a b
  left : Active a b i
  right : Active a b j
  dis : Disjoint (R i) (R j)
  zero : ∀ x ∈ D, x ∉ R i → x ∉ R j → (a+b) x = 0
  tot : ∑ x ∈ D, a x = ∑ x ∈ D, b x

lemma Flat.symm (h : Flat a b i j) : Flat a b j i :=
  ⟨h.pair,h.right,h.left,h.dis.symm,fun z hz hf hg => h.zero z hz hg hf,h.tot⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma flatten (h : Pair a b) (ha : Active a b i) (hb : Active a b j)
    (hd : Disjoint (R i) (R j)) : Flat a b i j := by
  have hh : ∑ x ∈ R i ∪ R j, (a+b) x = ∑ x ∈ D, (a+b) x := by
    rw [sum_union hd]
    linarith only [ha.half,hb.half]
  have remains (x) (hx : x ∈ D) (h1 : x ∉ R i) (h2 : x ∉ R j) : (a+b) x = 0 :=
    h.strictZero (union_subset (R_in ha.1) (R_in hb.1)) Subset.rfl hh hx
      (fun hu => (mem_union.mp hu).elim h1 h2)
  refine ⟨h,ha,hb,hd,remains,?_⟩
  obtain ⟨k,hk,pi,pj⟩ := spare ha.1 hb.1
  have sk := (rowOK k hk).1
  have zz (x) (hx : x ∈ r k) : a x = 0 ∧ b x = 0 :=
    h.zero (sk hx) (remains _ (sk hx) (disjoint_left.mp pi hx) (disjoint_left.mp pj hx))
  have t := h.agr k hk
  unfold EqS at t
  rw [measure a _ sk,measure b _ sk,sum_eq_zero (fun x hx => (zz x hx).1),
    sum_eq_zero (fun x hx => (zz x hx).2),mul_zero,sub_zero,sub_zero] at t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with ht|ht
  · exact ht
  · linarith only [ht,sum_nonneg (s:=D) (f:=a) h.l.1,sum_nonneg (s:=D) (f:=b) h.rgt.1]

lemma Flat.diff (h : Flat a b i j) (hk : Active a b k) :
    ∑ x ∈ R k, a x ≠ ∑ x ∈ R k, b x := by
  intro he
  apply hk.2.2
  rw [measure _ _ (R_in hk.1),measure _ _ (R_in hk.1),h.tot,he]

lemma Flat.trigger (h : Flat a b i j) (hk : k ∈ I)
    (ne : ∑ x ∈ r k, a x ≠ ∑ x ∈ r k, b x) : Active a b k := by
  refine ⟨IW hk,by rw [R_eq hk]; exact h.pair.agr k hk,?_⟩
  rw [R_eq hk,measure _ _ (rowOK _ hk).1,measure b _ (rowOK _ hk).1,h.tot]
  exact fun he => ne (mul_left_cancel₀ two_ne_zero (sub_right_inj.mp he))


lemma headPoint (h : Split i x u v) : x ∈ r u ∧ x ∈ r v :=
  mem_inter.mp (show x ∈ r u ∩ r v by rw [h.2.2.2.2]; simp)

lemma avoid (hi : i ∈ W) (hx : x ∈ R i) (hne : x ≠ y) :
    ∃ k ∈ I, r k ∩ R i = {x} ∧ y ∉ r k := by
  obtain ⟨u,v,h,_⟩ := usable hi hx
  obtain ⟨hu,hv,h1,h2,h3⟩ := h
  by_cases hy : y ∈ r u
  · refine ⟨v,hv,h2,fun h => hne (mem_singleton.mp ?_).symm⟩
    rw [← h3]
    exact mem_inter.mpr ⟨hy,h⟩
  · exact ⟨u,hu,h1,hy⟩

lemma restrict_one {f : ℕ → ℝ} (hx : x ∈ A) (zero : ∀ y ∈ A, y ≠ x → f y = 0) :
    ∑ y ∈ A, f y = f x := by
  rw [sum_eq_single_of_mem x hx zero]

lemma Flat.witness (h : Flat a b i j) : ∃ x ∈ R i, a x ≠ b x := by
  by_contra! hn
  exact h.diff h.left (sum_congr rfl hn)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma Flat.onlyPoint (h : Flat a b i j) (hx : x ∈ R i) (hne : a x ≠ b x)
    (hk : k ∈ I) (hmem : x ∈ r k)
    (hz : ∀ y ∈ r k, y ≠ x → (a+b) y = 0) :
    ∀ y ∈ R i, y ≠ x → (a+b) y = 0 := by
  have ha : Active a b k := by
    apply h.trigger hk
    have hh (y) (hy : y ∈ r k) (ne : y ≠ x) :=
      h.pair.zero ((rowOK k hk).1 hy) (hz y hy ne)
    rw [restrict_one hmem (fun y hy ne => (hh y hy ne).1),restrict_one hmem (fun y hy ne => (hh y hy ne).2)]
    exact hne
  have eq : ∑ y ∈ ({x} : Finset ℕ), (a+b) y = ∑ y ∈ R i, (a+b) y := by
    rw [sum_singleton,← restrict_one hmem hz,← R_eq hk]
    exact mul_left_cancel₀ two_ne_zero (ha.half.trans h.left.half.symm)
  exact fun y hy ny => h.pair.strictZero (singleton_subset_iff.mpr hx) (R_in h.left.1) eq hy
    (fun h => ny (mem_singleton.mp h))

lemma Flat.noIso (h : Flat a b i j) (hx : x ∈ R i) (ne : a x ≠ b x)
    (hk : k ∈ I) (hm : x ∈ r k)
    (hz : ∀ y ∈ r k, y ≠ x → (a+b) y = 0) : False := by
  have z1 := h.onlyPoint hx ne hk hm hz
  obtain ⟨y,hy,ny⟩ := h.symm.witness
  have nxy : y ≠ x := fun hh => disjoint_left.mp h.dis (hh ▸ hx) hy
  obtain ⟨s,hs,eq,no⟩ := avoid h.right.1 hy nxy
  have mem := (mem_inter.mp (show y ∈ r s ∩ R j by rw [eq]; simp)).1
  have z2 := h.symm.onlyPoint hy ny hs mem (by
    intro w hw nwy
    by_cases hw1 : w ∈ R i
    · exact z1 w hw1 (fun e => no (e ▸ hw))
    · apply h.zero w ((rowOK _ hs).1 hw) hw1
      intro h2
      exact nwy (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨hw,h2⟩)))
  have sub : D.filter (fun t => 0 < a t) ⊆ ({x,y} : Finset ℕ) := by
    intro w hw
    obtain ⟨wd,wp⟩ := mem_filter.mp hw
    have hn : (a+b) w ≠ 0 := by
      rw [Pi.add_apply]
      linarith only [wp,h.pair.rgt.1 w wd]
    by_cases hw1 : w ∈ R i
    · exact mem_insert.mpr (Or.inl (by_contra fun h => hn (z1 w hw1 h)))
    by_cases hw2 : w ∈ R j
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by_contra fun h => hn (z2 w hw2 h))))
    · exact (hn (h.zero _ wd hw1 hw2)).elim
  have lim := h.pair.l.2.trans (card_le_card sub)
  rw [card_pair nxy.symm] at lim
  omega

end

section
variable {i j k x y u v q : ℕ} {a b c d p : ℕ → ℝ} {A B C : Finset ℕ}

def Low (a b : ℕ → ℝ) (i : ℕ) := ∀ k ∈ ch i, ¬ Active a b k

lemma trivLow (hi : i ∈ W) (lo : 28 ≤ i) : Low a b i := by
  intro k hk _
  exact lo.not_gt (((infoAll _ hi).1.2.2.1 k hk).2.2.1)

lemma bottom (h : Active a b i) : ∃ k, Active a b k ∧ Low a b k ∧ R k ⊆ R i := by
  by_cases hl : Low a b i
  · exact ⟨i,h,hl,Subset.rfl⟩
  unfold Low at hl
  push Not at hl
  obtain ⟨k,hk,ha⟩ := hl
  obtain ⟨ki,lo,_,sub⟩ := (infoAll _ h.1).1.2.2.1 k hk
  exact ⟨k,ha,trivLow ha.1 lo,by rwa [R_eq ki]⟩

lemma Flat.freePoint (h : Flat a b i j) (hl : Low a b i) : ∃ x ∈ free i, a x ≠ b x := by
  by_contra! hz
  have H := (infoAll _ h.left.1).1.2.2
  have sub : (ch i).biUnion r ⊆ R i := by
    intro y hy
    obtain ⟨k,hk,hy⟩ := mem_biUnion.mp hy
    exact (H.1 k hk).2.2.2 hy
  have dis : (↑(ch i) : Set ℕ).PairwiseDisjoint r := fun j hj k hk => H.2 j hj k hk
  apply h.diff h.left
  rw [← sum_sdiff (f:=a) sub,← sum_sdiff (f:=b) sub,sum_biUnion dis,sum_biUnion dis]
  congr 1
  · exact sum_congr rfl hz
  · exact sum_congr rfl (fun k hk => by_contra fun ne => hl k hk (h.trigger (H.1 k hk).1 ne))

lemma Flat.touch (h : Flat a b i j) (hx : x ∈ R i) (ne : a x ≠ b x)
    (hk : k ∈ I) (eq : r k ∩ R i = {x}) : ¬ Disjoint (r k) (R j) := by
  intro hd
  have hm := (mem_inter.mp (show x ∈ r k ∩ R i by rw [eq]; simp)).1
  apply h.noIso hx ne hk hm
  intro y hy he
  apply h.zero y ((rowOK _ hk).1 hy) _ (disjoint_left.mp hd hy)
  exact fun ht => he (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨hy,ht⟩))

lemma Flat.pick (h : Flat a b i j) (hl : Low a b i) :
    ∃ x ∈ R i, a x ≠ b x ∧ x + 256*j ∈ route i := by
  obtain ⟨x,hx,ne⟩ := h.freePoint hl
  have hxi := (mem_sdiff.mp hx).1
  obtain ⟨u,v,⟨hu,hv,ui,vi,_⟩,w⟩ := usable h.left.1 hxi
  exact ⟨x,hxi,ne,w hx j h.right.1 h.dis (h.touch hxi ne hu ui) (h.touch hxi ne hv vi)⟩

def LeftProof (i j x k t z : ℕ) : Prop :=
  k ∈ I ∧ 28 ≤ k ∧ t ∈ I ∧ z ∈ R j ∧
  r k ∩ (R i ∪ R j) = {x,z} ∧ r t ∩ (R i ∪ R j) = {z}

instance (i j x k t z : ℕ) : Decidable (LeftProof i j x k t z) := by unfold LeftProof; infer_instance

def Double (i j x y : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  LeftProof i j x s.1 s.2.1 s.2.2.1 ∧
  LeftProof j i y s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 ∧ Disjoint (r s.1) (r s.2.2.2.1)
instance (i j x y : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Double i j x y s) := by
  unfold Double; infer_instance
def checks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
 (100,156,46,86,162,63),(102,157,61,79,132,10),(80,141,57,116,167,24),
 (86,162,63,100,156,46),(79,132,10,102,157,61),(116,167,24,80,141,57)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma backCheck : ∀ i ∈ W, ∀ s ∈ route i, ∀ t ∈ route (s/256), t/256=i →
    i < 28 ∧ ∃ v ∈ checks, Double i (s/256) (s % 256) (t % 256) v := by decide +kernel

lemma Flat.back (h : Flat a b i j) (hl : Low a b i) (hr : Low a b j) :
    i < 28 ∧ ∃ x ∈ R i, ∃ y ∈ R j, a x ≠ b x ∧ a y ≠ b y ∧ ∃ v, Double i j x y v := by
  obtain ⟨x,hx,ne,sx⟩ := h.pick hl
  obtain ⟨y,hy,nf,sy⟩ := h.symm.pick hr
  have lx : x < 171 := mem_range.mp (R_in h.left.1 hx)
  have ly : y < 171 := mem_range.mp (R_in h.right.1 hy)
  have ht := backCheck _ h.left.1 _ sx
  rw [show (x+256*j)/256=j by omega,show (x+256*j) % 256=x by omega] at ht
  obtain ⟨lo,z,_,hh⟩ := ht _ sy (by omega)
  rw [show (y+256*i) % 256=y by omega] at hh
  exact ⟨lo,x,hx,y,hy,ne,nf,z,hh⟩

end

section
variable {i j k x y u v q : ℕ} {a b c d p : ℕ → ℝ} {A B C : Finset ℕ}

lemma Flat.force {z t : ℕ} (h : Flat a b i j) (_hx : x ∈ R i) (ne : a x ≠ b x)
    (p : LeftProof i j x k t z) : Active a b k := by
  obtain ⟨ki,_,ti,hz,ek,et⟩ := p
  have htz : z ∈ r t := (mem_inter.mp (show z ∈ r t ∩ (R i ∪ R j) by rw [et]; simp)).1
  have hkx : x ∈ r k := (mem_inter.mp (show x ∈ r k ∩ (R i ∪ R j) by rw [ek]; simp)).1
  have eq : a z = b z := by
    by_contra hn
    apply h.symm.noIso hz hn ti htz
    intro w hw nw
    have no : w ∉ R i ∪ R j := fun m => nw (mem_singleton.mp (et ▸ mem_inter.mpr ⟨hw,m⟩))
    exact h.zero w ((rowOK _ ti).1 hw) (fun u => no (mem_union_left _ u)) (fun u => no (mem_union_right _ u))
  apply h.trigger ki
  intro hh
  apply ne
  have zz (w) (hw : w ∈ r k) (ny : w ≠ x) : a w - b w = 0 := by
    by_cases m : w ∈ R i ∪ R j
    · have h1 : w ∈ ({x,z} : Finset ℕ) := ek ▸ mem_inter.mpr ⟨hw,m⟩
      rw [mem_singleton.mp ((mem_insert.mp h1).resolve_left ny),eq,sub_self]
    · have z' := h.pair.zero ((rowOK _ ki).1 hw) (h.zero w ((rowOK _ ki).1 hw)
        (fun u => m (mem_union_left _ u)) (fun u => m (mem_union_right _ u)))
      rw [z'.1,z'.2,sub_self]
  have hl := sum_eq_single_of_mem (f:=fun w => a w - b w) x hkx zz
  rw [sum_sub_distrib,hh,sub_self] at hl
  exact sub_eq_zero.mp hl.symm

lemma touchAll (ab : Pair a b) (hi : Active a b i) (hj : Active a b j) :
    ¬ Disjoint (R i) (R j) := by
  intro dis
  obtain ⟨p,hp,lp,ps⟩ := bottom hi
  obtain ⟨q,hq,lq,qs⟩ := bottom hj
  have h := flatten ab hp hq (Disjoint.mono ps qs dis)
  obtain ⟨_,x,hx,y,hy,nx,ny,⟨k,t,z,l,s,w⟩,a1,a2,a3⟩ := h.back lp lq
  have ck : Active a b k := h.force hx nx a1
  have cl : Active a b l := h.symm.force hy ny a2
  have dh : Disjoint (R k) (R l) := by
    rw [R_eq (show k ∈ I from a1.1),R_eq (show l ∈ I from a2.1)]
    exact a3
  have h' := flatten ab ck cl dh
  exact a1.2.1.not_gt (h'.back (trivLow ck.1 a1.2.1) (trivLow cl.1 a2.2.1)).1

lemma touchOrd (h : Pair a b) (hi : i ∈ delta a b) : Active a b i := by
  obtain ⟨ii,ne⟩ := mem_filter.mp hi
  exact ⟨IW ii,by rw [R_eq ii]; exact h.agr i ii,by rwa [R_eq ii]⟩

lemma coverD (h : Pair a b) (hi : i ∈ delta a b) (hj : j ∈ delta a b) :
    ¬ Disjoint (r i) (r j) := by
  have t := touchAll h (touchOrd h hi) (touchOrd h hj)
  rwa [R_eq (deltaSub _ _ hi),R_eq (deltaSub _ _ hj)] at t

end

section
def father (i : ℕ) : ℕ := (0x1b1b1b1b1b1b1a1a1a1a19191919181818181818181817171717171616161616161515151514141414141413131313131212121212111111111111101010101010100f0f0f0f0f0e0e0e0e0e0e0d0d0d0d0d0c0c0c0c0c0b0b0b0b0b0a0a0a0a09090909090808080808070707070707070606060606050505050505040404040303030303020202020201010101010000000000000000000000000000000000000000000000000000000000000000 >>> (8*i)) % 256
def spareX (i : ℕ) : ℕ := (0x3e3e5a3e003e34343534313f31083d3d3d413d033d3d30305e301b3636363638364e043939373737374a3732321d333232323638324141414841414343434343434533353333333030303000342f3c3c503c31313a31313e623e3e3e37374b37383838383d303030333045455a45454507373737373732323232420f3b3b3b3b363f36363631313151315b5b5b5b5b595e595900000000000000000000000000000000000000000000000000000000 >>> (8*i)) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
lemma hierarchy : ∀ i ∈ I,
    (28 ≤ i → father i < 28 ∧ i ∈ ch (father i) ∧
      spareX i ∈ r (father i) ∧ spareX i ∉ r i) ∧
    (∃ x ∈ r i, ∀ j ∈ pts x, i ≠ j → r i ⊆ r j → 28 ≤ i ∧ father i = j) :=
  by decide +kernel

end

section
def coeff (z : ℕ → ℤ) (i : ℕ) (b : Bool) : ℤ :=
  if b then z i + z (father i) else z i

def ax (i j k : ℕ) (b c : Bool) := spareX (if b then i else if c then j else k)

def det3 (a b c d e f g h i : ℤ) := a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)
def blockDet (i j k : ℕ) (b c d : Bool) : ℤ :=
  let z := adj (ax i j k b c)
  det3 (coeff u i b) (coeff u j c) (coeff u k d)
       (coeff v i b) (coeff v j c) (coeff v k d)
       (coeff z i b) (coeff z j c) (coeff z k d)
def opts (i : ℕ) : List Bool := if i < 28 then [false] else [false,true]
def nonflat (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, ∀ b ∈ opts i, ∀ c ∈ opts j, ∀ d ∈ opts k,
    (b = true ∨ c = true ∨ d = true) → blockDet i j k b c d ≠ 0
instance (i : ℕ) : Decidable (nonflat i) := by unfold nonflat; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf0 : ∀ i : Fin 2, nonflat (0+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf1 : ∀ i : Fin 1, nonflat (2+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf2 : ∀ i : Fin 1, nonflat (3+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf3 : ∀ i : Fin 1, nonflat (4+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf4 : ∀ i : Fin 1, nonflat (5+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf5 : ∀ i : Fin 1, nonflat (6+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf6 : ∀ i : Fin 1, nonflat (7+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf7 : ∀ i : Fin 1, nonflat (8+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf8 : ∀ i : Fin 1, nonflat (9+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf9 : ∀ i : Fin 2, nonflat (10+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf10 : ∀ i : Fin 1, nonflat (12+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf11 : ∀ i : Fin 1, nonflat (13+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf12 : ∀ i : Fin 1, nonflat (14+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf13 : ∀ i : Fin 1, nonflat (15+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf14 : ∀ i : Fin 1, nonflat (16+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf15 : ∀ i : Fin 1, nonflat (17+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf16 : ∀ i : Fin 2, nonflat (18+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf17 : ∀ i : Fin 3, nonflat (20+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf18 : ∀ i : Fin 2, nonflat (23+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf19 : ∀ i : Fin 5, nonflat (25+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf20 : ∀ i : Fin 19, nonflat (30+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf21 : ∀ i : Fin 20, nonflat (49+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma nf22 : ∀ i : Fin 106, nonflat (69+i.val) := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma nonflatAll (i : ℕ) (hi : i ∈ I) : nonflat i := by
  have h : i < 175 := mem_range.mp hi
  by_cases hx0 : i < 2
  · exact Eq.mp (congrArg nonflat (show 0+(i-0)=i by omega)) (nf0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 3
  · exact Eq.mp (congrArg nonflat (show 2+(i-2)=i by omega)) (nf1 ⟨i-2,by omega⟩)
  by_cases hx2 : i < 4
  · exact Eq.mp (congrArg nonflat (show 3+(i-3)=i by omega)) (nf2 ⟨i-3,by omega⟩)
  by_cases hx3 : i < 5
  · exact Eq.mp (congrArg nonflat (show 4+(i-4)=i by omega)) (nf3 ⟨i-4,by omega⟩)
  by_cases hx4 : i < 6
  · exact Eq.mp (congrArg nonflat (show 5+(i-5)=i by omega)) (nf4 ⟨i-5,by omega⟩)
  by_cases hx5 : i < 7
  · exact Eq.mp (congrArg nonflat (show 6+(i-6)=i by omega)) (nf5 ⟨i-6,by omega⟩)
  by_cases hx6 : i < 8
  · exact Eq.mp (congrArg nonflat (show 7+(i-7)=i by omega)) (nf6 ⟨i-7,by omega⟩)
  by_cases hx7 : i < 9
  · exact Eq.mp (congrArg nonflat (show 8+(i-8)=i by omega)) (nf7 ⟨i-8,by omega⟩)
  by_cases hx8 : i < 10
  · exact Eq.mp (congrArg nonflat (show 9+(i-9)=i by omega)) (nf8 ⟨i-9,by omega⟩)
  by_cases hx9 : i < 12
  · exact Eq.mp (congrArg nonflat (show 10+(i-10)=i by omega)) (nf9 ⟨i-10,by omega⟩)
  by_cases hx10 : i < 13
  · exact Eq.mp (congrArg nonflat (show 12+(i-12)=i by omega)) (nf10 ⟨i-12,by omega⟩)
  by_cases hx11 : i < 14
  · exact Eq.mp (congrArg nonflat (show 13+(i-13)=i by omega)) (nf11 ⟨i-13,by omega⟩)
  by_cases hx12 : i < 15
  · exact Eq.mp (congrArg nonflat (show 14+(i-14)=i by omega)) (nf12 ⟨i-14,by omega⟩)
  by_cases hx13 : i < 16
  · exact Eq.mp (congrArg nonflat (show 15+(i-15)=i by omega)) (nf13 ⟨i-15,by omega⟩)
  by_cases hx14 : i < 17
  · exact Eq.mp (congrArg nonflat (show 16+(i-16)=i by omega)) (nf14 ⟨i-16,by omega⟩)
  by_cases hx15 : i < 18
  · exact Eq.mp (congrArg nonflat (show 17+(i-17)=i by omega)) (nf15 ⟨i-17,by omega⟩)
  by_cases hx16 : i < 20
  · exact Eq.mp (congrArg nonflat (show 18+(i-18)=i by omega)) (nf16 ⟨i-18,by omega⟩)
  by_cases hx17 : i < 23
  · exact Eq.mp (congrArg nonflat (show 20+(i-20)=i by omega)) (nf17 ⟨i-20,by omega⟩)
  by_cases hx18 : i < 25
  · exact Eq.mp (congrArg nonflat (show 23+(i-23)=i by omega)) (nf18 ⟨i-23,by omega⟩)
  by_cases hx19 : i < 30
  · exact Eq.mp (congrArg nonflat (show 25+(i-25)=i by omega)) (nf19 ⟨i-25,by omega⟩)
  by_cases hx20 : i < 49
  · exact Eq.mp (congrArg nonflat (show 30+(i-30)=i by omega)) (nf20 ⟨i-30,by omega⟩)
  by_cases hx21 : i < 69
  · exact Eq.mp (congrArg nonflat (show 49+(i-49)=i by omega)) (nf21 ⟨i-49,by omega⟩)
  exact Eq.mp (congrArg nonflat (show 69+(i-69)=i by omega)) (nf22 ⟨i-69,by omega⟩)

end

section
variable {i j k x y u v q : ℕ} {a b c d p : ℕ → ℝ} {A B C : Finset ℕ}

lemma incl (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (sub : r i ⊆ r j) :
    28 ≤ i ∧ father i = j := by
  obtain ⟨x,hx,h⟩ := (hierarchy i hi).2
  apply h j _ ne sub
  rw [←ptsOK _ ((rowOK i hi).1 hx)]
  exact mem_filter.mpr ⟨hj,sub hx⟩

lemma home (hi : i ∈ I) (lo : 28 ≤ i) :
    father i ∈ I ∧ father i < 28 ∧ i ∈ ch (father i) ∧ r i ⊆ r (father i) ∧
      spareX i ∈ r (father i) ∧ spareX i ∉ r i := by
  obtain ⟨sm,hch,h⟩ := (hierarchy _ hi).1 lo
  have hf : father i ∈ I := mem_range.mpr (lt_trans sm (by decide : 28 < 175))
  have hs := ((infoAll _ (IW hf)).1.2.2.1 _ hch).2.2.2
  rw [R_eq hf] at hs
  exact ⟨hf,sm,hch,hs,h⟩

def core (S : Finset ℕ) := S.filter fun i => ¬ ∃ k ∈ S, 28 ≤ k ∧ father k = i
def flag (S : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ S ∧ 28 ≤ i ∧ father i ∈ S)
def block (S : Finset ℕ) (i : ℕ) : Finset ℕ := if flag S i then {i,father i} else {i}
noncomputable def amp (S : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ core S then sc a (r i) else 0

variable {S : Finset ℕ}
lemma coreSub (S : Finset ℕ) : core S ⊆ S := filter_subset ..
lemma inCore (hs : S ⊆ I) (hi : i ∈ S) (lo : 28 ≤ i) : i ∈ core S := by
  refine mem_filter.mpr ⟨hi,?_⟩
  rintro ⟨j,hj,lj,rfl⟩
  exact (home (hs hj) lj).2.1.not_ge lo

lemma flagged (h : flag S i = true) : i ∈ S ∧ 28 ≤ i ∧ father i ∈ S :=
  of_decide_eq_true h
lemma flagOpt (S : Finset ℕ) (i : ℕ) : flag S i ∈ opts i := by
  by_cases hi : i < 28
  · simp [opts,hi,flag,hi.not_ge]
  · cases e : flag S i <;> simp [opts,hi]

lemma memBlock (hi : i ∈ core S) (hk : k ∈ block S i) :
    k ∈ S ∧ (k ∈ core S → k = i) ∧ (k ∉ core S → 28 ≤ i ∧ father i = k) := by
  by_cases hf : flag S i = true
  · rw [block,ite_eq_left hf] at hk
    rcases mem_insert.mp hk with h|h
    · subst k
      exact ⟨coreSub S hi,fun _ => rfl,fun e => False.elim (e hi)⟩
    · rw [mem_singleton.mp h]
      obtain ⟨h1,h2,h3⟩ := flagged hf
      exact ⟨h3,fun e => False.elim ((mem_filter.mp e).2 ⟨i,h1,h2,rfl⟩),fun _ => ⟨h2,rfl⟩⟩
  · rw [block,ite_eq_right hf,mem_singleton] at hk
    subst k
    exact ⟨coreSub S hi,fun _ => rfl,fun e => False.elim (e hi)⟩

lemma unionBlock (hs : S ⊆ I) : (core S).biUnion (block S) = S := by
  apply Subset.antisymm
  · intro k hk
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hk
    exact (memBlock hi h).1
  intro i hi
  by_cases hn : ∃ k ∈ S, 28 ≤ k ∧ father k = i
  · obtain ⟨k,hk,lo,rfl⟩ := hn
    have hf : flag S k = true := decide_eq_true ⟨hk,lo,hi⟩
    exact mem_biUnion.mpr ⟨k,inCore hs hk lo,by simp [block,hf]⟩
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩,by unfold block; split <;> simp⟩

lemma noSibs (ab : Pair a b) (hi : i ∈ delta a b) (hj : j ∈ delta a b)
    (li : 28 ≤ i) (lj : 28 ≤ j) (same : father i = father j) : i = j := by
  obtain ⟨hf,_,hc,_⟩ := home (deltaSub a b hi) li
  have h' := (home (deltaSub a b hj) lj).2.2.1
  rw [← same] at h'
  exact by_contra fun ne => coverD ab hi hj ((infoAll _ (IW hf)).1.2.2.2 i hc j h' ne)

lemma sepBlock (ab : Pair a b) : (↑(core (delta a b)) : Set ℕ).PairwiseDisjoint (block (delta a b)) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro k hki hkj
  obtain ⟨_,p,q⟩ := memBlock hi hki
  obtain ⟨_,s,t⟩ := memBlock hj hkj
  apply ne
  by_cases h : k ∈ core (delta a b)
  · exact (p h).symm.trans (s h)
  exact noSibs ab (coreSub _ hi) (coreSub _ hj) (q h).1 (t h).1 ((q h).2.trans (t h).2.symm)

lemma coreAnti (hi : i ∈ core (delta a b)) (hj : j ∈ core (delta a b)) (ne : i ≠ j) :
    ¬ r i ⊆ r j := by
  intro sub
  obtain ⟨lo,eq⟩ := incl (deltaSub _ _ (coreSub _ hi)) (deltaSub _ _ (coreSub _ hj)) ne sub
  exact (mem_filter.mp hj).2 ⟨i,coreSub _ hi,lo,eq⟩

lemma coverCore (ab : Pair a b) (hn : (core (delta a b)).Nonempty) :
    Extension.Covered (core (delta a b)) := by
  apply extend (Subset.trans (coreSub _) (deltaSub ..)) hn
  exact fun i hi j hj ij => ⟨coverD ab (coreSub _ hi) (coreSub _ hj),
    coreAnti hi hj ij.ne,coreAnti hj hi ij.ne'⟩

end

section
variable {i j k x : ℕ} {a b : ℕ → ℝ}

def Moment (a b : ℕ → ℝ) (w : ℕ → ℤ) :=
  (∑ i ∈ I, (w i:ℝ)*sc (a-b) (r i)) = 0

lemma ptMoment (hx : x ∈ D) (he : a x = b x) : Moment a b (adj x) := by
  have xi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  unfold Moment
  rw [expand_sum adj ptsOK mat _ x xi,ite_eq_left hx,Pi.sub_apply,he,sub_self,mul_zero]

lemma markFacts (ab : Pair a b) (hf : flag (delta a b) i = true) :
    sc (a-b) (r (father i)) = sc (a-b) (r i) ∧ Moment a b (adj (spareX i)) := by
  obtain ⟨hi,lo,hj⟩ := flagged hf
  have ii := deltaSub a b hi
  obtain ⟨ji,_,_,sub,hx,hn⟩ := home ii lo
  have hi' := (touchOrd ab hi).half
  have hj' := (touchOrd ab hj).half
  rw [R_eq ii] at hi'
  rw [R_eq ji] at hj'
  have eq := mul_left_cancel₀ two_ne_zero (hi'.trans hj'.symm)
  have bd := (rowOK _ ji).1
  have z (x) (h : x ∈ r (father i)) (e : x ∉ r i) : (a-b) x = 0 := by
    obtain ⟨l,r⟩ := ab.zero (bd h) (ab.strictZero sub bd eq h e)
    exact sub_eq_zero.mpr (l.trans r.symm)
  refine ⟨?_,ptMoment (bd hx) (sub_eq_zero.mp (z _ hx hn))⟩
  rw [measure _ _ bd,measure _ _ (rowOK _ ii).1,sum_subset sub z]

lemma contract (ab : Pair a b) (z : ℕ → ℤ) (hi : i ∈ core (delta a b)) :
    (∑ j ∈ block (delta a b) i, (z j:ℝ) * sc (a-b) (r j)) =
    (coeff z i (flag (delta a b) i) : ℝ) * amp (delta a b) (a-b) i := by
  rw [amp,ite_eq_left hi]
  by_cases hf : flag (delta a b) i = true
  · obtain ⟨h,lo,_⟩ := flagged hf
    have ne := ne_of_gt (lt_of_lt_of_le (home (deltaSub _ _ h) lo).2.1 lo)
    rw [block,ite_eq_left hf,sum_insert (by simp [ne]),sum_singleton,
      (markFacts ab hf).1,coeff,ite_eq_left hf,Int.cast_add,add_mul]
  rw [block,ite_eq_right hf,sum_singleton,coeff,ite_eq_right hf]

lemma retire (z : ℕ → ℤ) (hz : Moment a b z) :
    (∑ i ∈ delta a b, (z i:ℝ) * sc (a-b) (r i)) = 0 := by
  refine Eq.trans (sum_subset (deltaSub a b) ?_) hz
  intro i hi out
  have e : sc a (r i) = sc b (r i) := by_contra fun ne => out (mem_filter.mpr ⟨hi,ne⟩)
  rw [difference,e,sub_self,mul_zero]

lemma folded (ab : Pair a b) (ij : i < j) (jk : j < k)
    (sub : core (delta a b) ⊆ {i,j,k}) (z : ℕ → ℤ) (hz : Moment a b z) :
    (coeff z i (flag (delta a b) i) : ℝ) * amp (delta a b) (a-b) i +
    (coeff z j (flag (delta a b) j) : ℝ) * amp (delta a b) (a-b) j +
    (coeff z k (flag (delta a b) k) : ℝ) * amp (delta a b) (a-b) k = 0 := by
  let S := delta a b
  have c : (∑ l ∈ core S, (coeff z l (flag S l) : ℝ) * amp S (a-b) l) = 0 := by
    rw [sum_congr rfl (fun l hl => (contract ab z hl).symm),← sum_biUnion (sepBlock ab),
      unionBlock (deltaSub a b)]
    exact retire z hz
  have he : (∑ l ∈ core S, (coeff z l (flag S l) : ℝ) * amp S (a-b) l) =
      ∑ l ∈ ({i,j,k} : Finset ℕ), (coeff z l (flag S l) : ℝ) * amp S (a-b) l :=
    sum_subset sub (by intro l _ hl; rw [amp,ite_eq_right hl,mul_zero])
  rw [he,sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
    sum_singleton,←add_assoc] at c
  exact c

end

section
variable {i j k x : ℕ} {a b : ℕ → ℝ}

lemma markPt (ab : Pair a b)
    (h : flag (delta a b) i = true ∨ flag (delta a b) j = true ∨ flag (delta a b) k = true) :
    Moment a b (adj (ax i j k (flag (delta a b) i) (flag (delta a b) j))) := by
  unfold ax
  split
  · rename_i hi; exact (markFacts ab hi).2
  rename_i hi
  split
  · rename_i hj; exact (markFacts ab hj).2
  rename_i hj
  exact (markFacts ab ((h.resolve_left hi).resolve_left hj)).2

lemma ampNe (hx : x ∈ core (delta a b)) : amp (delta a b) (a-b) x ≠ 0 := by
  rw [amp,ite_eq_left hx,difference]
  exact sub_ne_zero.mpr (mem_filter.mp (coreSub _ hx)).2

lemma noFlag (ab : Pair a b) (hf : flag (delta a b) x = true) : False := by
  obtain ⟨h,lo,_⟩ := flagged hf
  have hc := inCore (deltaSub a b) h lo
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,_,_,sub⟩ := coverCore ab ⟨x,hc⟩
  have ha : x = i ∨ x = j ∨ x = k := by simpa only [mem_insert,mem_singleton] using sub hc
  have hmark : flag (delta a b) i = true ∨ flag (delta a b) j = true ∨
      flag (delta a b) k = true := by
    rcases ha with rfl|rfl|rfl <;> simp [hf]
  have hn := nonflatAll _ hi _ hj _ hk _ (flagOpt _ _) _ (flagOpt _ _) _ (flagOpt _ _) hmark
  have hd : (blockDet i j k (flag (delta a b) i) (flag (delta a b) j)
      (flag (delta a b) k) : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [blockDet,det3,Int.cast_add,Int.cast_sub,Int.cast_mul] at hd
  have hz := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ hd
    (folded ab ij jk sub u (avgZero (a-b)).1) (folded ab ij jk sub v (avgZero (a-b)).2)
    (folded ab ij jk sub _ (markPt ab hmark))
  apply ampNe hc
  rcases ha with he|he|he
  · rw [he]; exact hz.1
  · rw [he]; exact hz.2.1
  · rw [he]; exact hz.2.2

lemma noNested (ab : Pair a b) (hi : i ∈ delta a b) (hj : j ∈ delta a b)
    (ne : i ≠ j) : ¬ r i ⊆ r j := by
  intro sub
  obtain ⟨lo,he⟩ := incl (deltaSub _ _ hi) (deltaSub _ _ hj) ne sub
  exact noFlag ab (show flag (delta a b) i = true from decide_eq_true ⟨hi,lo,he.symm ▸ hj⟩)

end

section
/- SPDX-License-Identifier: Apache-2.0
   Family, sizes and transport follow NX06 (XFour).  The new intersection
   and non-containment results above replace the positivity argument. -/
open scoped Classical
def Duo (a b : ℕ → ℝ) : Prop :=
  Wide a ∧ Wide b ∧
  (∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2) ∧ ¬ ∀ x ∈ D, a x = b x
def Triple (a b c : ℕ → ℝ) := Duo a b ∧ Duo a c ∧ Duo b c
def Good (a b : ℕ → ℝ) : Prop :=
  Wide b ∧ ∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2

noncomputable def Changes (a : ℕ → ℝ) :=
  I.filter fun i => ∃ b, Good a b ∧ sc a (r i) ≠ sc b (r i)

variable {a b c d : ℕ → ℝ}

lemma Good.join (h : Good a b) (g : Good a c) (ne : ¬ sameD b c) : Duo b c :=
  ⟨h.1,g.1,fun i hi => (h.2 i hi).symm.trans (g.2 i hi),ne⟩
lemma Duo.symm (h : Duo a b) : Duo b a :=
  ⟨h.2.1,h.1,fun i hi => (h.2.2.1 i hi).symm,fun e => h.2.2.2 (sameD.symm e)⟩
lemma Duo.right (h : Duo a b) : Good a b := ⟨h.2.1,h.2.2.1⟩
lemma Duo.left (h : Duo a b) : Good a a := ⟨h.1,fun _ _ => rfl⟩
lemma Duo.ne (h : Duo a b) : ¬ sameD a b := h.2.2.2
lemma Duo.pair (h : Duo a b) : Pair a b := ⟨h.1,h.2.1,h.2.2.1⟩
lemma wDeltaNonempty (h : Duo a b) : (delta a b).Nonempty := by
  by_contra none
  have hf (i : ℕ) (hi : i ∈ I) : sc (a-b) (r i) = 0 := by
    rw [difference,sub_eq_zero]
    exact by_contra fun p => none ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
  exact h.ne fun x hx => sub_eq_zero.mp (inject _ hf x hx)

lemma wSubsetChanges (p : Good a b) (q : Good a c) : delta b c ⊆ Changes a := by
  intro i hi
  obtain ⟨ii,ne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨ii,?_⟩
  by_cases h : sc a (r i) = sc b (r i)
  · exact ⟨c,q,fun z => ne (h.symm.trans z)⟩
  · exact ⟨b,p,h⟩

/-- Every two varying rows already vary together on some pair of solutions. -/
lemma wCoverChanges (h : Duo a b) : Extension.Covered (Changes a) := by
  apply extend (filter_subset ..) ((wDeltaNonempty h).mono (wSubsetChanges h.left h.right))
  intro i hi j hj ij
  obtain ⟨ii,x,hx,ix⟩ := mem_filter.mp hi
  obtain ⟨ji,y,hy,jy⟩ := mem_filter.mp hj
  have both (p q : ℕ → ℝ) (hp : Good a p) (hq : Good a q)
      (ip : sc p (r i) ≠ sc q (r i)) (jp : sc p (r j) ≠ sc q (r j)) :
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i :=
    let ab : Pair p q := ⟨hp.1,hq.1,fun k hk => (hp.2 k hk).symm.trans (hq.2 k hk)⟩
    let im : i ∈ delta p q := mem_filter.mpr ⟨ii,ip⟩
    let jm : j ∈ delta p q := mem_filter.mpr ⟨ji,jp⟩
    ⟨coverD ab im jm,noNested ab im jm ij.ne,noNested ab jm im ij.ne'⟩
  by_cases jx : sc a (r j) = sc x (r j)
  · by_cases iy : sc a (r i) = sc y (r i)
    · exact both x y hx hy (fun r => ix (iy.trans r.symm)) (fun r => jy (jx.trans r))
    · exact both a y h.left hy iy jy
  · exact both a x h.left hx ix jx

lemma wBound (h : Duo a b) : (Changes a).card ≤ 3 := by
  obtain ⟨i,_,j,_,k,_,ij,jk,_,_,s⟩ := wCoverChanges h
  exact (card_le_card s).trans (triCard ij jk).le

lemma wReverseRow (h : Duo a b) {i : ℕ} (hi : i ∈ delta a b) :
    sc a (r i) = -sc b (r i) :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (h.2.2.1 i (deltaSub a b hi))).resolve_left (mem_filter.mp hi).2

lemma wNonzeroRow (h : Duo a b) {i : ℕ} (hi : i ∈ delta a b) : sc a (r i) ≠ 0 := by
  have ne : sc a (r i) ≠ sc b (r i) := (mem_filter.mp hi).2
  intro t
  exact ne (by linarith only [wReverseRow h hi,t])

lemma wCancellation (h : Duo a b) (f : ℕ → ℤ)
    (hf : ∑ i ∈ I, (f i : ℝ) * sc (a-b) (r i) = 0) :
    (∑ i ∈ delta a b, (f i : ℝ) * sc a (r i)) = 0 := by
  rw [← sum_subset (deltaSub a b)] at hf
  · have z : 2 * ∑ i ∈ delta a b, (f i : ℝ) * sc a (r i) = 0 := by
      rw [mul_sum]
      refine Eq.trans (sum_congr rfl ?_) hf
      intro i hi
      rw [difference,wReverseRow h hi]
      ring
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  · intro i hi out
    have e : sc a (r i) = sc b (r i) := by_contra fun ne => out (mem_filter.mpr ⟨hi,ne⟩)
    rw [difference,e,sub_self,mul_zero]

lemma Duo.two (h : Duo a b) : 2 ≤ (delta a b).card := by
  have pos := card_pos.mpr (wDeltaNonempty h)
  by_contra! lt
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (delta a b).card = 1 by omega)
  have hh : i ∈ delta a b := by rw [hi]; exact mem_singleton_self i
  have z := wCancellation h u (avgZero (a-b)).1
  rw [hi,sum_singleton] at z
  exact wNonzeroRow h hh ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast full i (deltaSub a b hh)))

lemma Triple.sizes (h : Triple a b c) :
    (delta a b).card = 2 ∧ (delta a c).card = 2 ∧ (delta b c).card = 2 ∧
    (delta a b ∪ delta a c).card = 3 := by
  obtain ⟨p,q,t⟩ := h
  have less := (card_le_card (union_subset (wSubsetChanges p.left p.right)
    (wSubsetChanges q.left q.right))).trans (wBound p)
  have step : delta b c ⊆ (delta a b ∪ delta a c) \ (delta a b ∩ delta a c) := by
    intro i hi
    have ii := deltaSub b c hi
    have neq : sc b (r i) ≠ sc c (r i) := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_union.mpr ?_,?_⟩
    · by_cases e : sc a (r i) = sc b (r i)
      · exact Or.inr (mem_filter.mpr ⟨ii,fun z => neq (e.symm.trans z)⟩)
      · exact Or.inl (mem_filter.mpr ⟨ii,e⟩)
    · intro hh
      have ⟨r,s⟩ := mem_inter.mp hh
      exact neq (neg_injective ((wReverseRow p r).symm.trans (wReverseRow q s)))
  have step' := card_le_card step
  have sub : delta a b ∩ delta a c ⊆ delta a b ∪ delta a c :=
    fun _ hi => mem_union.mpr (Or.inl (mem_inter.mp hi).1)
  rw [card_sdiff_of_subset sub] at step'
  have := card_union_add_card_inter (delta a b) (delta a c)
  have := p.two
  have := q.two
  have := t.two
  omega

def Resolves (p : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  ∀ a b : ℕ → ℝ, Good p a → Good p b → sc a C ^ 2 = sc b C ^ 2 → sameD a b

variable {p : ℕ → ℝ}
/-- If one solution pair differs on more than two rows,
    there cannot be a third solution in that fibre. -/
lemma wTransport (pa : Good p a) (pb : Good p b) (pc : Good p c) (pd : Good p d)
    (ab : Duo a b) (cd : Duo c d) (size : (delta a b).card ≠ 2)
    (C : Finset ℕ) (eq : sc c C ^ 2 = sc d C ^ 2) :
    sc a C ^ 2 = sc b C ^ 2 := by
  have dich (q : ℕ → ℝ) (pq : Good p q) : sameD q a ∨ sameD q b := by
    by_contra! h
    exact size (Triple.sizes (a := a) (b := b) (c := q)
      ⟨ab,pa.join pq (fun x => h.1 x.symm),pb.join pq (fun x => h.2 x.symm)⟩).1
  rcases dich c pc with ca|cb <;> rcases dich d pd with da|db
  · exact (cd.ne (ca.trans da.symm)).elim
  · rwa [ca.atSet C,db.atSet C] at eq
  · rw [cb.atSet C,da.atSet C] at eq
    exact eq.symm
  · exact (cd.ne (cb.trans db.symm)).elim


end

section
def test (q : ℕ) : Finset ℕ := {48,q}

def f (q i : ℕ) : ℤ := (if i < 28 then denominator else 0) - 44*(adj 48 i + adj q i)
def minor (u v w : ℕ → ℤ) (i j k : ℕ) :=
  u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
   u k * (v i * w j - v j * w i)

def J : Finset ℕ := Ico 49 91
def Base (q : ℕ) : Prop := q = 49 ∨ q = 67
def hit (q i : ℕ) : Prop :=
  if q = 49 then i ∈ ([2,8,12,14,23,25,38,70,90,98,150,163] : List ℕ)
  else i ∈ ([3,8,14,16,23,45,70,98,109,150] : List ℕ)
instance (q i : ℕ) : Decidable (hit q i) := by unfold hit; infer_instance
def probe (q : ℕ) := if q = 49 then 175 else 176

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
lemma hitCheck : ∀ i ∈ I, (¬ Disjoint (r i) (test 49) → hit 49 i) ∧
    (¬ Disjoint (r i) (test 67) → hit 67 i) := by decide +kernel

def obstruction (i j k : ℕ) : Prop :=
  minor u v (adj 174) i j k = 0 →
  (minor u v (f 49) i j k = 0 →
    ((minor u v (f 67) i j k = 0 → minor (adj 174) (f 49) (f 67) i j k ≠ 0) ∧
     (hit 67 i → hit 67 j → hit 67 k →
       (150 ∈ ({i,j,k} : Finset ℕ) → minor u v (adj 99) i j k = 0 ∧
         minor (adj 174) (f 49) (adj 99) i j k = 0) → False))) ∧
  (hit 49 i → hit 49 j → hit 49 k →
    minor u v (f 67) i j k ≠ 0 ∧
    (hit 67 i → hit 67 j → hit 67 k →
      (150 ∈ ({i,j,k} : Finset ℕ) → minor u v (adj 99) i j k = 0) → False))
set_option synthInstance.maxSize 1200 in
instance (i j k : ℕ) : Decidable (obstruction i j k) := by unfold obstruction; infer_instance
def triEx (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, obstruction i j k
instance (i : ℕ) : Decidable (triEx i) := by unfold triEx; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt0 : ∀ i : Fin 2, triEx (0+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt1 : ∀ i : Fin 1, triEx (2+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt2 : ∀ i : Fin 1, triEx (3+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt3 : ∀ i : Fin 1, triEx (4+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt4 : ∀ i : Fin 1, triEx (5+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt5 : ∀ i : Fin 1, triEx (6+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt6 : ∀ i : Fin 1, triEx (7+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt7 : ∀ i : Fin 1, triEx (8+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt8 : ∀ i : Fin 1, triEx (9+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt9 : ∀ i : Fin 3, triEx (10+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt10 : ∀ i : Fin 2, triEx (13+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt11 : ∀ i : Fin 2, triEx (15+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt12 : ∀ i : Fin 3, triEx (17+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt13 : ∀ i : Fin 8, triEx (20+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma xt14 : ∀ i : Fin 147, triEx (28+i.val) := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma triAll (i : ℕ) (hi : i ∈ I) : triEx i := by
  have h : i < 175 := mem_range.mp hi
  by_cases hx0 : i < 2
  · exact Eq.mp (congrArg triEx (show 0+(i-0)=i by omega)) (xt0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 3
  · exact Eq.mp (congrArg triEx (show 2+(i-2)=i by omega)) (xt1 ⟨i-2,by omega⟩)
  by_cases hx2 : i < 4
  · exact Eq.mp (congrArg triEx (show 3+(i-3)=i by omega)) (xt2 ⟨i-3,by omega⟩)
  by_cases hx3 : i < 5
  · exact Eq.mp (congrArg triEx (show 4+(i-4)=i by omega)) (xt3 ⟨i-4,by omega⟩)
  by_cases hx4 : i < 6
  · exact Eq.mp (congrArg triEx (show 5+(i-5)=i by omega)) (xt4 ⟨i-5,by omega⟩)
  by_cases hx5 : i < 7
  · exact Eq.mp (congrArg triEx (show 6+(i-6)=i by omega)) (xt5 ⟨i-6,by omega⟩)
  by_cases hx6 : i < 8
  · exact Eq.mp (congrArg triEx (show 7+(i-7)=i by omega)) (xt6 ⟨i-7,by omega⟩)
  by_cases hx7 : i < 9
  · exact Eq.mp (congrArg triEx (show 8+(i-8)=i by omega)) (xt7 ⟨i-8,by omega⟩)
  by_cases hx8 : i < 10
  · exact Eq.mp (congrArg triEx (show 9+(i-9)=i by omega)) (xt8 ⟨i-9,by omega⟩)
  by_cases hx9 : i < 13
  · exact Eq.mp (congrArg triEx (show 10+(i-10)=i by omega)) (xt9 ⟨i-10,by omega⟩)
  by_cases hx10 : i < 15
  · exact Eq.mp (congrArg triEx (show 13+(i-13)=i by omega)) (xt10 ⟨i-13,by omega⟩)
  by_cases hx11 : i < 17
  · exact Eq.mp (congrArg triEx (show 15+(i-15)=i by omega)) (xt11 ⟨i-15,by omega⟩)
  by_cases hx12 : i < 20
  · exact Eq.mp (congrArg triEx (show 17+(i-17)=i by omega)) (xt12 ⟨i-17,by omega⟩)
  by_cases hx13 : i < 28
  · exact Eq.mp (congrArg triEx (show 20+(i-20)=i by omega)) (xt13 ⟨i-20,by omega⟩)
  exact Eq.mp (congrArg triEx (show 28+(i-28)=i by omega)) (xt14 ⟨i-28,by omega⟩)

end

section
variable {a b c d p : ℕ → ℝ} {q e i j k : ℕ}

lemma baseMem (hq : Base q) : q ∈ J := by rcases hq with rfl|rfl <;> decide
lemma rangeQ (hq : q ∈ J) : q ∈ D ∧ 48 ≠ q ∧ test q ⊆ D ∧ (test q).card = 2 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hq
  have h : 48 ≠ q := by omega
  have r : q ∈ D := mem_range.mpr (by omega : q < 171)
  refine ⟨r,h,?_,card_pair h⟩
  intro x hx
  rcases mem_insert.mp hx with h'|h'
  · rw [h']; decide
  · rwa [mem_singleton.mp h']

lemma parentMoment (w : ℕ → ℝ) :
    ∑ i ∈ parents, sc w (r i) = 22 * ∑ x ∈ D, w x := by
  unfold sc
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  have term (i : ℕ) : (if x ∈ r i then -w x else w x) =
      w x - 2 * (if x ∈ r i then w x else 0) := by split <;> ring
  simp_rw [term]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,parentDegree x hx]
  norm_num [parents]
  ring

lemma scoreSub (w z : ℕ → ℝ) (B : Finset ℕ) :
    sc (w-z) B = sc w B - sc z B := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma tailMoment (w : ℕ → ℝ) :
    (∑ i ∈ I, (adj 174 i : ℝ)*sc w (r i)) = 0 := by
  rw [expand_sum adj ptsOK mat _ _ (by decide),ite_eq_right (by decide : 174 ∉ D)]

lemma testMoment (w : ℕ → ℝ) (hq : q ∈ J) :
    (∑ i ∈ I, (f q i : ℝ)*sc w (r i)) = 22 * denominator * sc w (test q) := by
  obtain ⟨hqD,hn,hsub,_⟩ := rangeQ hq
  have hqi : q ∈ I := mem_range.mpr (lt_trans (mem_range.mp hqD) (by decide : 171<175))
  have hpar : I.filter (fun i => i < 28) = parents := by
    ext i
    simp only [I,parents,mem_filter,mem_range]
    omega
  simp only [f,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_add,apply_ite Int.cast,
    Int.cast_zero,sub_mul,sum_sub_distrib,mul_assoc,add_mul,ite_mul,zero_mul]
  rw [← sum_filter,hpar,← mul_sum, parentMoment,← mul_sum, sum_add_distrib,
    expand_sum adj ptsOK mat w 48 (by decide), ite_eq_left (by decide : 48 ∈ D),
    expand_sum adj ptsOK mat w q hqi,ite_eq_left hqD,measure w _ hsub]
  unfold test
  rw [sum_insert (by simp [hn]),sum_singleton]
  ring


lemma tridet (ab : Duo a b) (hij : i < j) (hjk : j < k)
    (he : delta a b = {i,j,k}) (w y z : ℕ → ℤ)
    (hw : Moment a b w) (hy : Moment a b y) (hz : Moment a b z) :
    minor w y z i j k = 0 := by
  have h1 := wCancellation ab w hw
  have h2 := wCancellation ab y hy
  have h3 := wCancellation ab z hz
  rw [he, sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
    sum_insert (by simp [hjk.ne]),sum_singleton,← add_assoc] at h1 h2 h3
  by_contra hn
  have hd : ((minor w y z i j k:ℤ):ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [minor,Int.cast_add,Int.cast_mul,Int.cast_sub] at hd
  have hzz := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ hd h1 h2 h3
  exact wNonzeroRow ab (show i ∈ delta a b by rw [he]; simp) hzz.1


lemma vanishes (hq : q ∈ J) (h : sc a (test q) = sc b (test q)) : Moment a b (f q) := by
  unfold Moment
  rw [testMoment _ hq,scoreSub,h,sub_self,mul_zero]

lemma twoDet (ab : Duo a b) (hne : i ≠ j) (he : delta a b = {i,j})
    (w z : ℕ → ℤ) (hw : Moment a b w) (hz : Moment a b z) :
    w i*z j - w j*z i = 0 := by
  have h1 := wCancellation ab w hw
  have h2 := wCancellation ab z hz
  rw [he,sum_insert (by simp [hne]),sum_singleton] at h1 h2
  have hh : ((w i:ℝ) * z j - (w j:ℝ) * z i) = 0 := by
    apply mul_right_cancel₀ (wNonzeroRow ab (show i ∈ delta a b by rw [he]; simp))
    linear_combination (z j:ℝ)*h1 - (w j:ℝ)*h2
  exact_mod_cast hh

end

section
variable {a b : ℕ → ℝ} {i j k q : ℕ}

lemma miss (ab : Duo a b) (hq : Base q) (he : sc a (test q)^2 = sc b (test q)^2) :
    Moment a b (f q) ∨ ((∀ i ∈ delta a b, hit q i) ∧
    (q = 67 → 150 ∈ delta a b → Moment a b (adj 99))) := by
  by_cases hl : sc a (test q) = sc b (test q)
  · exact Or.inl (vanishes (baseMem hq) hl)
  have hr : R (probe q) = test q := by rcases hq with rfl|rfl <;> decide
  have ht : Active a b (probe q) := by
    refine ⟨by rcases hq with rfl|rfl <;> decide,?_,?_⟩
    · rw [hr]; exact he
    · rwa [hr]
  refine Or.inr ⟨?_,?_⟩
  · intro i hi
    have hj := deltaSub _ _ hi
    have touch := touchAll ab.pair (touchOrd ab.pair hi) ht
    rw [R_eq hj,hr] at touch
    rcases hq with rfl|rfl
    · exact (hitCheck _ hj).1 touch
    · exact (hitCheck _ hj).2 touch
  rintro rfl hm
  have hh := ht.half
  rw [hr] at hh
  have hm' := (touchOrd ab.pair hm).half
  have hi : 150 ∈ I := by decide
  rw [R_eq hi] at hm'
  have hd := (rowOK _ hi).1
  have hz : (a+b) 99 = 0 := ab.pair.strictZero (show test 67 ⊆ r 150 by decide +kernel) hd
    (mul_left_cancel₀ two_ne_zero (hh.trans hm'.symm)) (by decide +kernel) (by decide)
  obtain ⟨ha,hb⟩ := ab.pair.zero (by decide : 99 ∈ D) hz
  exact ptMoment (by decide) (ha.trans hb.symm)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16384 in
lemma cutThree (ab : Duo a b) (size : (delta a b).card ≠ 2)
    (h : sc a {48,49}^2 = sc b {48,49}^2)
    (h' : sc a {48,67}^2 = sc b {48,67}^2) : False := by
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,_,_,sub⟩ := wCoverChanges ab
  have eq : delta a b = {i,j,k} :=
    eq_of_subset_of_card_le ((wSubsetChanges ab.left ab.right).trans sub)
      (by rw [triCard ij jk]; have := ab.two; omega)
  have nil : Moment a b (adj 174) := tailMoment _
  have tri := tridet ab ij jk eq
  have tv := tri u v
  have any (z : ℕ → ℤ) (hz : Moment a b z) := tv z (avgZero _).1 (avgZero _).2 hz
  have tab := triAll _ hi _ hj _ hk (any _ nil)
  have h49 := miss ab (show Base 49 from Or.inl rfl) h
  have h67 := miss ab (show Base 67 from Or.inr rfl) h'
  rw [eq] at h49 h67
  rcases h49 with m|⟨s,_⟩
  · have t := tab.1 (any _ m)
    rcases h67 with n|⟨r,n⟩
    · exact t.1 (any _ n) (tri _ _ _ nil m n)
    · exact t.2 (r i (by simp)) (r j (by simp)) (r k (by simp))
        (fun h150 => ⟨any _ (n rfl h150),tri _ _ _ nil m (n rfl h150)⟩)
  · have t := tab.2 (s i (by simp)) (s j (by simp)) (s k (by simp))
    rcases h67 with n|⟨r,n⟩
    · exact t.1 (any _ n)
    · exact t.2 (r i (by simp)) (r j (by simp)) (r k (by simp))
        (fun h150 => any _ (n rfl h150))

end

section
def feasible (q i j : ℕ) : Prop :=
  u i*v j-u j*v i = 0 ∧
  (u i*f q j-u j*f q i = 0 ∨ (hit q i ∧ hit q j ∧
  (q = 67 → 150 ∈ ({i,j} : Finset ℕ) → u i*adj 99 j-u j*adj 99 i = 0)))
instance (q i j : ℕ) : Decidable (feasible q i j) := by unfold feasible; infer_instance
def forcePair (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, (feasible 49 i j → (i=38 ∧ j=90) ∨ (i=70 ∧ j=150)) ∧
  (feasible 67 i j → i=45 ∧ j=109)
instance (i : ℕ) : Decidable (forcePair i) := by unfold forcePair; infer_instance

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp0 : ∀ i : Fin 5, forcePair (0+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp1 : ∀ i : Fin 5, forcePair (5+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp2 : ∀ i : Fin 6, forcePair (10+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp3 : ∀ i : Fin 8, forcePair (16+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp4 : ∀ i : Fin 13, forcePair (24+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp5 : ∀ i : Fin 23, forcePair (37+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp6 : ∀ i : Fin 30, forcePair (60+i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
lemma fp7 : ∀ i : Fin 85, forcePair (90+i.val) := by decide +kernel

set_option maxHeartbeats 1200000 in
lemma forces (i : ℕ) (hi : i ∈ I) : forcePair i := by
  have h : i < 175 := mem_range.mp hi
  by_cases hx0 : i < 5
  · exact Eq.mp (congrArg forcePair (show 0+(i-0)=i by omega)) (fp0 ⟨i-0,by omega⟩)
  by_cases hx1 : i < 10
  · exact Eq.mp (congrArg forcePair (show 5+(i-5)=i by omega)) (fp1 ⟨i-5,by omega⟩)
  by_cases hx2 : i < 16
  · exact Eq.mp (congrArg forcePair (show 10+(i-10)=i by omega)) (fp2 ⟨i-10,by omega⟩)
  by_cases hx3 : i < 24
  · exact Eq.mp (congrArg forcePair (show 16+(i-16)=i by omega)) (fp3 ⟨i-16,by omega⟩)
  by_cases hx4 : i < 37
  · exact Eq.mp (congrArg forcePair (show 24+(i-24)=i by omega)) (fp4 ⟨i-24,by omega⟩)
  by_cases hx5 : i < 60
  · exact Eq.mp (congrArg forcePair (show 37+(i-37)=i by omega)) (fp5 ⟨i-37,by omega⟩)
  by_cases hx6 : i < 90
  · exact Eq.mp (congrArg forcePair (show 60+(i-60)=i by omega)) (fp6 ⟨i-60,by omega⟩)
  exact Eq.mp (congrArg forcePair (show 90+(i-90)=i by omega)) (fp7 ⟨i-90,by omega⟩)

end

section
variable {a b : ℕ → ℝ} {i j q : ℕ}

lemma extract (ab : Duo a b) (h : (delta a b).card = 2) :
    ∃ i ∈ I, ∃ j ∈ nbr i, i < j ∧ delta a b = {i,j} := by
  obtain ⟨i,j,ij,he⟩ := card_eq_two.mp h
  have edge (i j) (ij : i < j) (he : delta a b = {i,j}) :
      i ∈ I ∧ j ∈ nbr i := by
    have ii : i ∈ delta a b := by rw [he]; simp
    have jj : j ∈ delta a b := by rw [he]; simp
    have hi := deltaSub _ _ ii
    have hj := deltaSub _ _ jj
    exact ⟨hi,Extension.fromRows hi hj ij
      ⟨coverD ab.pair ii jj,noNested ab.pair ii jj ij.ne,noNested ab.pair jj ii ij.ne'⟩⟩
  rcases lt_or_gt_of_ne ij with lt|lt
  · obtain ⟨hi,hj⟩ := edge _ _ lt he
    exact ⟨i,hi,j,hj,lt,he⟩
  · rw [pair_comm] at he
    obtain ⟨hj,hi⟩ := edge _ _ lt he
    exact ⟨j,hj,i,hi,lt,he⟩

lemma possible (ab : Duo a b) (hq : Base q) (he : delta a b = {i,j})
    (hne : i ≠ j) (h : sc a (test q)^2 = sc b (test q)^2) : feasible q i j := by
  have det := twoDet ab hne he
  refine ⟨det u v (avgZero _).1 (avgZero _).2,?_⟩
  rcases miss ab hq h with z|⟨s,t⟩
  · exact Or.inl (det u _ (avgZero _).1 z)
  rw [he] at s t
  exact Or.inr ⟨s i (by simp),s j (by simp),fun hq he => det u _ (avgZero _).1 (t hq he)⟩

lemma wOnlyFirst (a b : ℕ → ℝ) (ab : Duo a b) (size : (delta a b).card = 2)
    (h : sc a {48,49}^2 = sc b {48,49}^2) : delta a b = {38,90} ∨ delta a b = {70,150} := by
  obtain ⟨i,hi,j,hj,ij,eq⟩ := extract ab size
  have z := (forces i hi j hj).1 (possible ab (show Base 49 from Or.inl rfl) eq ij.ne h)
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl eq
  · exact Or.inr eq

lemma wOnlySecond (a b : ℕ → ℝ) (ab : Duo a b) (size : (delta a b).card = 2)
    (h : sc a {48,67}^2 = sc b {48,67}^2) : delta a b = {45,109} := by
  obtain ⟨i,hi,j,hj,ij,eq⟩ := extract ab size
  obtain ⟨rfl,rfl⟩ := (forces i hi j hj).2 (possible ab (show Base 67 from Or.inr rfl) eq ij.ne h)
  exact eq

end

section
lemma wAdaptive (both : ∀ a b : ℕ → ℝ, Duo a b → (delta a b).card ≠ 2 →
    sc a {48,49} ^ 2 = sc b {48,49} ^ 2 → sc a {48,67} ^ 2 = sc b {48,67} ^ 2 → False)
    (p : ℕ → ℝ) (pos : Wide p) : Resolves p {48,49} ∨ Resolves p {48,67} := by
  by_contra! bad
  obtain ⟨h,k⟩ := bad
  unfold Resolves at h k
  push Not at h k
  obtain ⟨a,b,pa,pb,h,ne⟩ := h
  obtain ⟨c,d,pc,pd,k,nf⟩ := k
  have ab := pa.join pb ne
  have cd := pc.join pd nf
  have two : (delta a b).card = 2 :=
    by_contra fun z => both a b ab z h (wTransport pa pb pc pd ab cd z _ k)
  have second : (delta c d).card = 2 :=
    by_contra fun z => both c d cd z (wTransport pc pd pa pb cd ab z _ h) k
  have le := (card_le_card
    (union_subset (wSubsetChanges pa pb) (wSubsetChanges pc pd)))
  have lim : (Changes p).card ≤ 3 := by
    have pp : Good p p := ⟨pos,fun _ _ => rfl⟩
    by_cases same : sameD p a
    · exact wBound (pp.join pb (fun eq => ne (same.symm.trans eq)))
    · exact wBound (pp.join pa same)
  have t := le.trans lim
  rw [wOnlySecond c d cd second k] at t
  rcases wOnlyFirst a b ab two h with e|e
  · rw [e] at t
    exact (by decide : ¬ (({38,90} : Finset ℕ) ∪ {45,109}).card ≤ 3) t
  · rw [e] at t
    exact (by decide : ¬ (({70,150} : Finset ℕ) ∪ {45,109}).card ≤ 3) t

end

end EdgeFour

theorem Conjectures.TriangleLogSaving.Ob04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 38086905657974679416458459674960642042429604120152930183427235069972042300920925141034520202509965471485292652143646161443788466431523250817845715439930498404139966620442262521391409417795854279646471003676840593361650723822663047211708165098205435044696935734712669698861355319560043588680053307588839762779885607883872277115220015422263550403027910391043838676820041846917164321207792012864154890817809877823718064224323343506369236982840436377248957602840987153077147395844441996667105443432536383469341163271596971347547999138285646030552434514289175899600496269371469068060223653812260960369047337954418916910255918424157098862818725971794474900279963005477665295674036957694401812506280164649153218900730101162953749033016669277461528140867097412997980097344947530945273450686232756486828975655568204309247125866653146153806465574783830421459882376476535782992209760649814539352212899388958148131178564374916188577961437752485512317206058673548559580180457488421571576339531660856056594346846818239245353258620697921255807274620932800005210190506375138340582177254891512535149821853910244466139700447347599321271147447109790518162710473711088249556043201798914409733885825942602913696044705160358396730981486766056937194722679184985831070009804025703372439067357435640346492012459996044377718936346873798427575872674483837027320934713545850076708495233188167261691052956512001525176331132641451049403160974627526644165111531423514806158617631391558873843290738024963705171399031118879786599010689962533842466908104341673920260572119829812205449829874233380089852564678587919544297505569614045147100899043121358428000742250342624994168587031324246354216706361254363419423792134347764930931390522489799052983077938678806287866743335286773416161278137627609524934947776904972900506114115647276031689794237010516109127986561372466357745711553133688228773728456046509756294916752955508304999960300572486969596975274119589165751107034614962947260936075614731943057549765567255109004170758677907358461739768616145275253924687660849817658548180307007120735875449651485472375152815752049182453987047636749045647096738700843483699315921344443440133012986188455459044718225646896366259179279234449733147083050852267502337223332566753642464822917263769867134541100928841686672712420589545165252591873364515828145100650036990024874926141634305524099412308268264414506656503808530953202132515831762829838201608127182145996901353565837823656255975277468890266128414567861917060872
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let agree := fun w v : ℕ → ℝ => ∀ i ∈ I, (lin (row i) w)^2 = (lin (row i) v)^2
let separates := fun (p : ℕ → ℝ) (C : Finset ℕ) => ∀ w v, good w → good v →
  agree p w → agree p v → (lin C w)^2 = (lin C v)^2 → eqD w v
∀ p, good p → separates p {48,49} ∨ separates p {48,67}) := by
  intro D I tape row lin eqD good agree separates
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have er : row = XFour.tapeRow := by
    funext i
    apply Finset.ext
    intro x
    simp only [row,XFour.tapeRow,Finset.mem_filter]
    rfl
  have el (U w) : lin U w = XFour.sc w U := by
    unfold lin XFour.sc
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ U <;> simp only [h, ite_true,ite_false]
  have get (i) (hi : i ∈ I) (w) : lin (row i) w = XFour.sc w (XFour.r i) := by
    rw [el,er,XFour.tapeOK i hi]
  have liftWide (w : ℕ → ℝ) (hw : good w) : EdgeFour.Wide w := by
    refine ⟨hw.1,?_⟩
    apply le_trans hw.2
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
  have transport (w v : ℕ → ℝ) (hv : good v) (hw : agree w v) : EdgeFour.Good w v := by
    refine ⟨liftWide v hv,fun i hi => ?_⟩
    rw [← get i hi,← get i hi]
    exact hw i hi
  intro p hp
  have hwp := liftWide p hp
  have useCut (C) (hs : EdgeFour.Resolves p C) : separates p C := by
    intro w v hw hv pw pv e
    apply hs w v (transport _ _ hw pw) (transport _ _ hv pv)
    rw [el,el] at e
    exact e
  rw [dn]
  exact (EdgeFour.wAdaptive (fun _ _ => EdgeFour.cutThree) p hwp).imp (useCut _) (useCut _)
