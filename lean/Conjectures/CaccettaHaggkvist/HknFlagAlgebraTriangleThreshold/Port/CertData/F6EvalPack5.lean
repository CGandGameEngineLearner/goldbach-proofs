import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalCore

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_0 : List DelWit6 := [⟨5609747,5265059,3167906,11141833,11341981,9244768⟩, ⟨5609633,11641074,1415315,11141830,11341982,9244768⟩, ⟨5609751,11641075,11403966,11141833,11341982,9244768⟩, ⟨5150881,11641076,956565,11141830,11341983,9244768⟩, ⟨11114777,11641077,11403967,11141833,11341983,9244768⟩, ⟨5150995,5265135,11403973,11141830,11341981,9244769⟩, ⟨5620527,11641078,11403976,11141833,11341981,9244769⟩, ⟨6986009,11641079,11403974,11141830,11341982,9244769⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_0 : dw_28_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_0 : checkF6List 4608 dw_28_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_1 : List DelWit6 := [⟨11354928,11641080,11403977,11141833,11341982,9244769⟩, ⟨5150999,11641081,11403975,11141830,11341983,9244769⟩, ⟨7684912,11641082,11403978,11141833,11341983,9244769⟩, ⟨5150965,11641083,11403968,11141830,11341981,9244770⟩, ⟨5620522,11641084,11403971,11141833,11341981,9244770⟩, ⟨5150975,11641085,11403969,11141830,11341982,9244770⟩, ⟨5150970,11641086,11403970,11141830,11341983,9244770⟩, ⟨11125548,11641087,11403972,11141833,11341983,9244770⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_1 : dw_28_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_1 : checkF6List 4616 dw_28_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_2 : List DelWit6 := [⟨4577423,4347520,2250373,11141831,11341984,9244768⟩, ⟨5609746,5265052,3167906,11141834,11341984,9244768⟩, ⟨5150879,11641088,956565,11141831,11341985,9244768⟩, ⟨5609753,11641089,11403967,11141834,11341985,9244768⟩, ⟨2767629,4340424,11403973,11141831,11341984,9244769⟩, ⟨5161774,5265142,11403976,11141834,11341984,9244769⟩, ⟨6986005,11641090,11403975,11141831,11341985,9244769⟩, ⟨6996784,11641091,11403978,11141834,11341985,9244769⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_2 : dw_28_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_2 : checkF6List 4624 dw_28_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_3 : List DelWit6 := [⟨5150963,4311777,11403968,11141831,11341984,9244770⟩, ⟨5620521,11641092,11403971,11141834,11341984,9244770⟩, ⟨5150968,11641093,11403970,11141831,11341985,9244770⟩, ⟨5620524,11641094,11403972,11141834,11341985,9244770⟩, ⟨11114747,5265043,3167906,11141827,11341978,9244771⟩, ⟨5609579,11641095,1415315,11141824,11341979,9244771⟩, ⟨11114749,11641096,11403966,11141827,11341979,9244771⟩, ⟨5150823,871104,956565,11141824,11341980,9244771⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_3 : dw_28_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_3 : checkF6List 4632 dw_28_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_4 : List DelWit6 := [⟨11114750,9196786,11403967,11141827,11341980,9244771⟩, ⟨2968217,871021,11403968,11141824,11341978,9244772⟩, ⟨3255054,8497854,11403971,11141827,11341978,9244772⟩, ⟨6985935,9196808,11403969,11141824,11341979,9244772⟩, ⟨6985932,871129,11403970,11141824,11341980,9244772⟩, ⟨11354918,9196787,11403972,11141827,11341980,9244772⟩, ⟨5609580,5637896,1415315,11141825,11341982,9244771⟩, ⟨5150828,11641097,956565,11141825,11341983,9244771⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_4 : dw_28_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_4 : checkF6List 4640 dw_28_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_5 : List DelWit6 := [⟨5150928,4311817,11403968,11141825,11341981,9244772⟩, ⟨6985942,11641098,11403969,11141825,11341982,9244772⟩, ⟨5150932,11641099,11403970,11141825,11341983,9244772⟩, ⟨11114748,5265051,3167906,11141828,11341984,9244771⟩, ⟨5150826,645371,956565,11141826,11341985,9244771⟩, ⟨11114751,11641100,11403967,11141828,11341985,9244771⟩, ⟨5150925,641757,11403968,11141826,11341984,9244772⟩, ⟨11354919,11641101,11403971,11141828,11341984,9244772⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_5 : dw_28_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_5 : checkF6List 4648 dw_28_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_6 : List DelWit6 := [⟨6985938,11641102,11403970,11141826,11341985,9244772⟩, ⟨11354920,11641103,11403972,11141828,11341985,9244772⟩, ⟨11344035,7361637,11636974,3167386,11341987,9244765⟩, ⟨3036412,7361639,11636977,3167386,11341987,9244766⟩, ⟨3036406,7361638,11404017,3167386,11341987,9244767⟩, ⟨11344036,5265050,3167898,11604206,11341988,9244765⟩, ⟨11344037,11641070,11636974,11604206,11341989,9244765⟩, ⟨6871190,4340421,2243269,579738,11341988,9244766⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_6 : dw_28_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_6 : checkF6List 4656 dw_28_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_7 : List DelWit6 := [⟨11344155,11641071,11636975,11604206,11341988,9244766⟩, ⟨6871198,11641072,11636976,579738,11341989,9244766⟩, ⟨11344156,11641073,11636977,11604206,11341989,9244766⟩, ⟨11344130,11404528,11404016,11604206,11341988,9244767⟩, ⟨6871145,11404527,11404015,579738,11341989,9244767⟩, ⟨11344131,11404529,11404017,11604206,11341989,9244767⟩, ⟨3254999,5265044,3167898,11604207,11341986,9244768⟩, ⟨5036183,7361718,841882,2239173,11341987,9244768⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_7 : dw_28_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_7 : checkF6List 4664 dw_28_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_8 : List DelWit6 := [⟨11114781,9196747,11636974,11604207,11341987,9244768⟩, ⟨3255003,9196723,11636975,11604207,11341986,9244769⟩, ⟨3025630,7361720,11636976,2239173,11341987,9244769⟩, ⟨3255079,9196748,11636977,11604207,11341987,9244769⟩, ⟨3255007,9196724,11404016,11604207,11341986,9244770⟩, ⟨3025626,7361719,11404015,2239173,11341987,9244770⟩, ⟨3025702,9196749,11404017,11604207,11341987,9244770⟩, ⟨4577409,4347520,2250364,11604208,11341988,9244768⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_8 : dw_28_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_8 : checkF6List 4672 dw_28_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_9 : List DelWit6 := [⟨4609810,5265052,3167898,11604209,11341988,9244768⟩, ⟨5036191,11641088,841882,11604208,11341989,9244768⟩, ⟨11114782,11641089,11636974,11604209,11341989,9244768⟩, ⟨4602594,4340424,2243269,11604208,11341988,9244769⟩, ⟨4602665,5265142,11636975,11604209,11341988,9244769⟩, ⟨6871317,11641090,11636976,11604208,11341989,9244769⟩, ⟨11354935,11641091,11636977,11604209,11341989,9244769⟩, ⟨4573897,4311777,379589,11604208,11341988,9244770⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_9 : dw_28_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_9 : checkF6List 4680 dw_28_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_10 : List DelWit6 := [⟨5290798,11641092,11404016,11604209,11341988,9244770⟩, ⟨5036280,11641093,11404015,11604208,11341989,9244770⟩, ⟨11125557,11641094,11404017,11604209,11341989,9244770⟩, ⟨3255009,5265043,3167898,11141872,11341986,9244771⟩, ⟨11114757,9196786,11636974,11141872,11341987,9244771⟩, ⟨8760036,8497854,11404016,11141872,11341986,9244772⟩, ⟨6871226,871129,11404015,346821,11341987,9244772⟩, ⟨8760107,9196787,11404017,11141872,11341987,9244772⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_10 : dw_28_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_10 : checkF6List 4688 dw_28_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_11 : List DelWit6 := [⟨11114756,5265051,3167898,11141873,11341988,9244771⟩, ⟨5036138,645371,841882,11141871,11341989,9244771⟩, ⟨11114758,11641100,11636974,11141873,11341989,9244771⟩, ⟨5036219,641757,379589,11141871,11341988,9244772⟩, ⟨5290797,11641101,11404016,11141873,11341988,9244772⟩, ⟨6871250,11641102,11404015,11141871,11341989,9244772⟩, ⟨11354930,11641103,11404017,11141873,11341989,9244772⟩, ⟨7412466,7361645,7361241,3167380,11341971,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_11 : dw_28_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_11 : checkF6List 4696 dw_28_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_12 : List DelWit6 := [⟨7412427,7361637,9196235,3167380,11341972,9244773⟩, ⟨7412467,7361646,7361242,3167380,11341971,9244774⟩, ⟨7412429,7361639,9196236,3167380,11341972,9244774⟩, ⟨5348084,5265058,3167892,5264089,11341973,9244773⟩, ⟨3516580,1419411,7361216,5264064,11341974,9244773⟩, ⟨3516699,11404478,7361241,5264089,11341974,9244773⟩, ⟨3057827,960661,7361206,5264064,11341975,9244773⟩, ⟨3516701,11404479,9196235,5264089,11341975,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_12 : dw_28_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_12 : checkF6List 4704 dw_28_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_13 : List DelWit6 := [⟨5348089,11404488,9196211,5264089,11341973,9244774⟩, ⟨6953746,11404486,7361218,5264064,11341974,9244774⟩, ⟨6968105,11404489,7361242,5264089,11341974,9244774⟩, ⟨5118716,11404487,7361208,5264064,11341975,9244774⟩, ⟨5362471,11404490,9196236,5264089,11341975,9244774⟩, ⟨5348094,11404483,9196212,5264089,11341973,9244775⟩, ⟨3057924,11404481,7361217,5264064,11341974,9244775⟩, ⟨5118710,11404482,7361207,5264064,11341975,9244775⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_13 : dw_28_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_13 : checkF6List 4712 dw_28_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_14 : List DelWit6 := [⟨5133094,11404484,9196237,5264089,11341975,9244775⟩, ⟨5348046,5265050,3167892,8934091,11341976,9244773⟩, ⟨2971801,874650,7361206,5264054,11341977,9244773⟩, ⟨10856735,11641070,9196235,8934091,11341977,9244773⟩, ⟨5348051,11641071,9196211,8934091,11341976,9244774⟩, ⟨6953679,11641072,7361208,5264054,11341977,9244774⟩, ⟨7426850,11641073,9196236,8934091,11341977,9244774⟩, ⟨9018069,11404528,9196212,8934091,11341976,9244775⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_14 : dw_28_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_14 : checkF6List 4720 dw_28_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_15 : List DelWit6 := [⟨6953676,11404527,7361207,5264054,11341977,9244775⟩, ⟨7426849,11404529,9196237,8934091,11341977,9244775⟩, ⟨7412471,7361753,7361241,8934067,11341971,9244776⟩, ⟨9247441,9196747,9196235,8934067,11341972,9244776⟩, ⟨7412472,7361754,7361242,8934067,11341971,9244777⟩, ⟨9247442,9196748,9196236,8934067,11341972,9244777⟩, ⟨7412434,9196749,9196237,8934067,11341972,9244778⟩, ⟨5348085,5265059,3167892,5264090,11341973,9244776⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_15 : dw_28_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_15 : checkF6List 4728 dw_28_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_16 : List DelWit6 := [⟨5118739,11641074,7361216,5264066,11341974,9244776⟩, ⟨5133098,11641075,7361241,5264090,11341974,9244776⟩, ⟨5118709,11641076,7361206,5264066,11341975,9244776⟩, ⟨5362469,11641077,9196235,5264090,11341975,9244776⟩, ⟨5348090,11641078,9196211,5264090,11341973,9244777⟩, ⟨6953753,11641079,7361218,5264066,11341974,9244777⟩, ⟨6968108,11641080,7361242,5264090,11341974,9244777⟩, ⟨5118719,11641081,7361208,5264066,11341975,9244777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_16 : dw_28_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_16 : checkF6List 4736 dw_28_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_17 : List DelWit6 := [⟨5362472,11641082,9196236,5264090,11341975,9244777⟩, ⟨5348095,11641084,9196212,5264090,11341973,9244778⟩, ⟨5118743,11641085,7361217,5264066,11341974,9244778⟩, ⟨5118714,11641086,7361207,5264066,11341975,9244778⟩, ⟨5133096,11641087,9196237,5264090,11341975,9244778⟩, ⟨5348048,5265052,3167892,8934092,11341976,9244776⟩, ⟨5118672,11641088,7361206,5264056,11341977,9244776⟩, ⟨5362467,11641089,9196235,8934092,11341977,9244776⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_17 : dw_28_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_17 : checkF6List 4744 dw_28_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_18 : List DelWit6 := [⟨5348052,5265142,9196211,8934092,11341976,9244777⟩, ⟨6953686,11641090,7361208,5264056,11341977,9244777⟩, ⟨9261860,11641091,9196236,8934092,11341977,9244777⟩, ⟨9018070,11641092,9196212,8934092,11341976,9244778⟩, ⟨5118676,11641093,7361207,5264056,11341977,9244778⟩, ⟨7426852,11641094,9196237,8934092,11341977,9244778⟩, ⟨7412477,11641096,7361241,8934068,11341971,9244779⟩, ⟨9247443,9196786,9196235,8934068,11341972,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_18 : dw_28_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_18 : checkF6List 4752 dw_28_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_19 : List DelWit6 := [⟨9247444,9196787,9196237,8934068,11341972,9244780⟩, ⟨2799885,5637896,7361216,5264065,11341974,9244779⟩, ⟨5118707,11641097,7361206,5264065,11341975,9244779⟩, ⟨6953749,11641098,7361217,5264065,11341974,9244780⟩, ⟨5118712,11641099,7361207,5264065,11341975,9244780⟩, ⟨5348047,5265051,3167892,8934093,11341976,9244779⟩, ⟨5118669,645371,7361206,5264055,11341977,9244779⟩, ⟨5133090,11641100,9196235,8934093,11341977,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_19 : dw_28_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_19 : checkF6List 4760 dw_28_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_28_20 : List DelWit6 := [⟨5348054,11641101,9196212,8934093,11341976,9244780⟩, ⟨6953682,11641102,7361207,5264055,11341977,9244780⟩, ⟨6968100,11641103,9196237,8934093,11341977,9244780⟩, ⟨3036428,7361645,11636979,3167395,11341979,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_28_20 : dw_28_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_28_20 : checkF6List 4768 dw_28_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_28 (j : Fin 6583) (hlo : 4608 ≤ j.val) (hhi : j.val < 4772) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 4616 then
    exact checkF6List_sound_off f6_ok_28_0 (by omega) (by rw [dw_len_28_0]; omega)
  else
  if hc1 : j.val < 4624 then
    exact checkF6List_sound_off f6_ok_28_1 (by omega) (by rw [dw_len_28_1]; omega)
  else
  if hc2 : j.val < 4632 then
    exact checkF6List_sound_off f6_ok_28_2 (by omega) (by rw [dw_len_28_2]; omega)
  else
  if hc3 : j.val < 4640 then
    exact checkF6List_sound_off f6_ok_28_3 (by omega) (by rw [dw_len_28_3]; omega)
  else
  if hc4 : j.val < 4648 then
    exact checkF6List_sound_off f6_ok_28_4 (by omega) (by rw [dw_len_28_4]; omega)
  else
  if hc5 : j.val < 4656 then
    exact checkF6List_sound_off f6_ok_28_5 (by omega) (by rw [dw_len_28_5]; omega)
  else
  if hc6 : j.val < 4664 then
    exact checkF6List_sound_off f6_ok_28_6 (by omega) (by rw [dw_len_28_6]; omega)
  else
  if hc7 : j.val < 4672 then
    exact checkF6List_sound_off f6_ok_28_7 (by omega) (by rw [dw_len_28_7]; omega)
  else
  if hc8 : j.val < 4680 then
    exact checkF6List_sound_off f6_ok_28_8 (by omega) (by rw [dw_len_28_8]; omega)
  else
  if hc9 : j.val < 4688 then
    exact checkF6List_sound_off f6_ok_28_9 (by omega) (by rw [dw_len_28_9]; omega)
  else
  if hc10 : j.val < 4696 then
    exact checkF6List_sound_off f6_ok_28_10 (by omega) (by rw [dw_len_28_10]; omega)
  else
  if hc11 : j.val < 4704 then
    exact checkF6List_sound_off f6_ok_28_11 (by omega) (by rw [dw_len_28_11]; omega)
  else
  if hc12 : j.val < 4712 then
    exact checkF6List_sound_off f6_ok_28_12 (by omega) (by rw [dw_len_28_12]; omega)
  else
  if hc13 : j.val < 4720 then
    exact checkF6List_sound_off f6_ok_28_13 (by omega) (by rw [dw_len_28_13]; omega)
  else
  if hc14 : j.val < 4728 then
    exact checkF6List_sound_off f6_ok_28_14 (by omega) (by rw [dw_len_28_14]; omega)
  else
  if hc15 : j.val < 4736 then
    exact checkF6List_sound_off f6_ok_28_15 (by omega) (by rw [dw_len_28_15]; omega)
  else
  if hc16 : j.val < 4744 then
    exact checkF6List_sound_off f6_ok_28_16 (by omega) (by rw [dw_len_28_16]; omega)
  else
  if hc17 : j.val < 4752 then
    exact checkF6List_sound_off f6_ok_28_17 (by omega) (by rw [dw_len_28_17]; omega)
  else
  if hc18 : j.val < 4760 then
    exact checkF6List_sound_off f6_ok_28_18 (by omega) (by rw [dw_len_28_18]; omega)
  else
  if hc19 : j.val < 4768 then
    exact checkF6List_sound_off f6_ok_28_19 (by omega) (by rw [dw_len_28_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_28_20 (by omega) (by rw [dw_len_28_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_0 : List DelWit6 := [⟨3036417,7361637,11636981,3167395,11341980,9244773⟩, ⟨3036431,7361646,11636984,3167395,11341979,9244774⟩, ⟨3036422,7361639,11636986,3167395,11341980,9244774⟩, ⟨3036419,7361638,11636991,3167395,11341980,9244775⟩, ⟨2799762,4347525,2250376,11604210,11341981,9244773⟩, ⟨3516698,5265058,3167907,11604211,11341981,9244773⟩, ⟨3516581,1419411,11636978,11604210,11341982,9244773⟩, ⟨3516700,11404478,11636979,11604211,11341982,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_0 : dw_29_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_0 : checkF6List 4772 dw_29_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_1 : List DelWit6 := [⟨3057829,960661,11636980,11604210,11341983,9244773⟩, ⟨3516702,11404479,11636981,11604211,11341983,9244773⟩, ⟨3057946,11404485,3167983,11604210,11341981,9244774⟩, ⟨3523894,11404488,11636982,11604211,11341981,9244774⟩, ⟨3057950,11404486,11636983,11604210,11341982,9244774⟩, ⟨3523895,11404489,11636984,11604211,11341982,9244774⟩, ⟨3057948,11404487,11636985,11604210,11341983,9244774⟩, ⟨3065143,11404490,11636986,11604211,11341983,9244774⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_1 : dw_29_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_1 : checkF6List 4780 dw_29_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_2 : List DelWit6 := [⟨3057921,11404480,11636987,11604210,11341981,9244775⟩, ⟨3523892,11404483,11636988,11604211,11341981,9244775⟩, ⟨3057926,11404481,11636989,11604210,11341982,9244775⟩, ⟨3057923,11404482,11636990,11604210,11341983,9244775⟩, ⟨3523893,11404484,11636991,11604211,11341983,9244775⟩, ⟨2742409,4347516,2250376,11604212,11341984,9244773⟩, ⟨2774810,5265050,3167907,11604213,11341984,9244773⟩, ⟨2971813,874650,11636980,11604212,11341985,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_2 : dw_29_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_2 : checkF6List 4788 dw_29_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_3 : List DelWit6 := [⟨10856736,11641070,11636981,11604213,11341985,9244773⟩, ⟨2767628,4340421,3167983,11604212,11341984,9244774⟩, ⟨2767668,11641071,11636982,11604213,11341984,9244774⟩, ⟨2971932,11641072,11636985,11604212,11341985,9244774⟩, ⟨10863930,11641073,11636986,11604213,11341985,9244774⟩, ⟨2971889,641733,11636987,11604212,11341984,9244775⟩, ⟨3226422,11404528,11636988,11604213,11341984,9244775⟩, ⟨2971907,11404527,11636990,11604212,11341985,9244775⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_3 : dw_29_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_3 : checkF6List 4796 dw_29_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_4 : List DelWit6 := [⟨10863928,11404529,11636991,11604213,11341985,9244775⟩, ⟨3255041,5265044,3167907,11604214,11341978,9244776⟩, ⟨3025690,7361728,11636978,3167471,11341979,9244776⟩, ⟨3036468,7361753,11636979,11604214,11341979,9244776⟩, ⟨3025665,7361718,11636980,3167471,11341980,9244776⟩, ⟨3265841,9196747,11636981,11604214,11341980,9244776⟩, ⟨3255043,9196723,11636982,11604214,11341978,9244777⟩, ⟨3025694,7361730,11636983,3167471,11341979,9244777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_4 : dw_29_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_4 : checkF6List 4804 dw_29_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_5 : List DelWit6 := [⟨3036469,7361754,11636984,11604214,11341979,9244777⟩, ⟨3025670,7361720,11636985,3167471,11341980,9244777⟩, ⟨3265842,9196748,11636986,11604214,11341980,9244777⟩, ⟨3255046,9196724,11636988,11604214,11341978,9244778⟩, ⟨3025692,7361729,11636989,3167471,11341979,9244778⟩, ⟨3025667,7361719,11636990,3167471,11341980,9244778⟩, ⟨3036466,9196749,11636991,11604214,11341980,9244778⟩, ⟨4638481,4347528,2250376,11604215,11341981,9244776⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_5 : dw_29_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_5 : checkF6List 4812 dw_29_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_6 : List DelWit6 := [⟨4609824,5265059,3167907,11604216,11341981,9244776⟩, ⟨4634912,11641074,11636978,11604215,11341982,9244776⟩, ⟨4638522,11641075,11636979,11604216,11341982,9244776⟩, ⟨4577568,11641076,11636980,11604215,11341983,9244776⟩, ⟨11061051,11641077,11636981,11604216,11341983,9244776⟩, ⟨4602656,5265135,3167983,11604215,11341981,9244777⟩, ⟨4609848,11641078,11636982,11604216,11341981,9244777⟩, ⟨6871355,11641079,11636983,11604215,11341982,9244777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_6 : dw_29_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_6 : checkF6List 4820 dw_29_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_7 : List DelWit6 := [⟨9806652,11641080,11636984,11604216,11341982,9244777⟩, ⟨4574010,11641081,11636985,11604215,11341983,9244777⟩, ⟨9347900,11641082,11636986,11604216,11341983,9244777⟩, ⟨4573984,11641083,11636987,11604215,11341981,9244778⟩, ⟨4602682,11641084,11636988,11604216,11341981,9244778⟩, ⟨4577594,11641085,11636989,11604215,11341982,9244778⟩, ⟨4577592,11641086,11636990,11604215,11341983,9244778⟩, ⟨7512892,11641087,11636991,11604216,11341983,9244778⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_7 : dw_29_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_7 : checkF6List 4828 dw_29_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_8 : List DelWit6 := [⟨2767597,4347520,2250376,11604217,11341984,9244776⟩, ⟨2774814,5265052,3167907,11604218,11341984,9244776⟩, ⟨2742558,11641088,11636980,11604217,11341985,9244776⟩, ⟨5556027,11641089,11636981,11604218,11341985,9244776⟩, ⟨2767631,4340424,3167983,11604217,11341984,9244777⟩, ⟨2767669,5265142,11636982,11604218,11341984,9244777⟩, ⟨2968375,11641090,11636985,11604217,11341985,9244777⟩, ⟨9261884,11641091,11636986,11604218,11341985,9244777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_8 : dw_29_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_8 : checkF6List 4836 dw_29_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_9 : List DelWit6 := [⟨2738959,4311777,11636987,11604217,11341984,9244778⟩, ⟨3226423,11641092,11636988,11604218,11341984,9244778⟩, ⟨2738997,11641093,11636990,11604217,11341985,9244778⟩, ⟨7426876,11641094,11636991,11604218,11341985,9244778⟩, ⟨3255052,5265043,3167907,11604220,11341978,9244779⟩, ⟨2799884,11641095,11636978,11604219,11341979,9244779⟩, ⟨3265849,11641096,11636979,11604220,11341979,9244779⟩, ⟨2968305,871104,11636980,11604219,11341980,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_9 : dw_29_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_9 : checkF6List 4844 dw_29_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_10 : List DelWit6 := [⟨3255092,9196786,11636981,11604220,11341980,9244779⟩, ⟨2968229,871021,11636987,11604219,11341978,9244780⟩, ⟨3255055,8497854,11636988,11604220,11341978,9244780⟩, ⟨2968348,9196808,11636989,11604219,11341979,9244780⟩, ⟨2968323,871129,11636990,11604219,11341980,9244780⟩, ⟨3255093,9196787,11636991,11604220,11341980,9244780⟩, ⟨2799853,4347527,2250376,11604221,11341981,9244779⟩, ⟨2799887,5637896,11636978,11604221,11341982,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_10 : dw_29_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_10 : checkF6List 4852 dw_29_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_11 : List DelWit6 := [⟨2742543,11641097,11636980,11604221,11341983,9244779⟩, ⟨2738974,4311817,11636987,11604221,11341981,9244780⟩, ⟨2971959,11641098,11636989,11604221,11341982,9244780⟩, ⟨2742581,11641099,11636990,11604221,11341983,9244780⟩, ⟨2742506,4347518,2250376,11604222,11341984,9244779⟩, ⟨2774812,5265051,3167907,11604223,11341984,9244779⟩, ⟨2742534,645371,11636980,11604222,11341985,9244779⟩, ⟨10828090,11641100,11636981,11604223,11341985,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_11 : dw_29_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_11 : checkF6List 4860 dw_29_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_12 : List DelWit6 := [⟨2738950,641757,11636987,11604222,11341984,9244780⟩, ⟨2767671,11641101,11636988,11604223,11341984,9244780⟩, ⟨2971954,11641102,11636990,11604222,11341985,9244780⟩, ⟨6968124,11641103,11636991,11604223,11341985,9244780⟩, ⟨2742402,4347516,2250368,11604224,11341988,9244773⟩, ⟨2774803,5265050,3167900,11604225,11341988,9244773⟩, ⟨2971809,874650,11636992,11604224,11341989,9244773⟩, ⟨3516704,11641070,11636993,11604225,11341989,9244773⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_12 : dw_29_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_12 : checkF6List 4868 dw_29_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_13 : List DelWit6 := [⟨2767587,4340421,2243272,11604224,11341988,9244774⟩, ⟨2767658,11641071,3167990,11604225,11341988,9244774⟩, ⟨2971927,11641072,11636994,11604224,11341989,9244774⟩, ⟨3523898,11641073,11636995,11604225,11341989,9244774⟩, ⟨2738890,641733,2214625,11604224,11341988,9244775⟩, ⟨3226415,11404528,11636996,11604225,11341988,9244775⟩, ⟨2971898,11404527,11636997,11604224,11341989,9244775⟩, ⟨3523896,11404529,11636998,11604225,11341989,9244775⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_13 : dw_29_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_13 : checkF6List 4876 dw_29_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_14 : List DelWit6 := [⟨3255000,5265044,3167900,3167478,11341986,9244776⟩, ⟨3025624,7361718,11636992,2239176,11341987,9244776⟩, ⟨3255077,9196747,11636993,3167478,11341987,9244776⟩, ⟨3255004,9196723,3167990,3167478,11341986,9244777⟩, ⟨3025632,7361720,11636994,2239176,11341987,9244777⟩, ⟨3255080,9196748,11636995,3167478,11341987,9244777⟩, ⟨3255008,9196724,11636996,3167478,11341986,9244778⟩, ⟨3025628,7361719,11636997,2239176,11341987,9244778⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_14 : dw_29_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_14 : checkF6List 4884 dw_29_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_15 : List DelWit6 := [⟨3025704,9196749,11636998,3167478,11341987,9244778⟩, ⟨4602546,4347520,2250368,11604226,11341988,9244776⟩, ⟨4609817,5265052,3167900,11604227,11341988,9244776⟩, ⟨4577561,11641088,11636992,11604226,11341989,9244776⟩, ⟨4638523,11641089,11636993,11604227,11341989,9244776⟩, ⟨4602597,4340424,2243272,11604226,11341988,9244777⟩, ⟨4602668,5265142,3167990,11604227,11341988,9244777⟩, ⟨6867760,11641090,11636994,11604226,11341989,9244777⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_15 : dw_29_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_15 : checkF6List 4892 dw_29_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_16 : List DelWit6 := [⟨9247548,11641091,11636995,11604227,11341989,9244777⟩, ⟨4573925,4311777,2214625,11604226,11341988,9244778⟩, ⟨8960816,11641092,11636996,11604227,11341988,9244778⟩, ⟨4573996,11641093,11636997,11604226,11341989,9244778⟩, ⟨7412540,11641094,11636998,11604227,11341989,9244778⟩, ⟨3255011,5265043,3167900,11604228,11341986,9244779⟩, ⟨2968260,871104,11636992,2181857,11341987,9244779⟩, ⟨3255082,9196786,11636993,11604228,11341987,9244779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_16 : dw_29_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_16 : checkF6List 4900 dw_29_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_17 : List DelWit6 := [⟨8760037,8497854,11636996,11604228,11341986,9244780⟩, ⟨2968284,871129,11636997,2181857,11341987,9244780⟩, ⟨8760108,9196787,11636998,11604228,11341987,9244780⟩, ⟨2738864,4347518,2250368,11604229,11341988,9244779⟩, ⟨2774807,5265051,3167900,11604230,11341988,9244779⟩, ⟨2742527,645371,11636992,11604229,11341989,9244779⟩, ⟨3488058,11641100,11636993,11604230,11341989,9244779⟩, ⟨2738912,641757,2214625,11604229,11341988,9244780⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_17 : dw_29_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_17 : checkF6List 4908 dw_29_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_18 : List DelWit6 := [⟨5290800,11641101,11636996,11604230,11341988,9244780⟩, ⟨2968360,11641102,11636997,11604229,11341989,9244780⟩, ⟨6953788,11641103,11636998,11604230,11341989,9244780⟩, ⟨3036424,7361645,11637000,3167379,11341971,9244781⟩, ⟨5348105,5265058,3167891,11604232,11341973,9244781⟩, ⟨3516527,1419411,11636999,11604231,11341974,9244781⟩, ⟨10856714,11404478,11637000,11604232,11341974,9244781⟩, ⟨3057774,960661,838336,11604231,11341975,9244781⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_18 : dw_29_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_18 : checkF6List 4916 dw_29_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_19 : List DelWit6 := [⟨10856715,11404479,9196274,11604232,11341975,9244781⟩, ⟨5348107,11404483,8493758,11604232,11341973,9244782⟩, ⟨3057886,11404481,9196296,11604231,11341974,9244782⟩, ⟨3057882,11404482,838361,11604231,11341975,9244782⟩, ⟨9032499,11404484,9196275,11604232,11341975,9244782⟩, ⟨9018077,5265050,3167891,8934130,11341976,9244781⟩, ⟨10856718,11641070,9196274,8934130,11341977,9244781⟩, ⟨9018079,11404528,8493758,8934130,11341976,9244782⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_19 : dw_29_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_19 : checkF6List 4924 dw_29_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_29_20 : List DelWit6 := [⟨6867642,11404527,838361,576192,11341977,9244782⟩, ⟨9247526,11404529,9196275,8934130,11341977,9244782⟩, ⟨7412490,11641096,11637000,8460990,11341971,9244783⟩, ⟨9247451,9196786,9196274,8460990,11341972,9244783⟩, ⟨6867614,9196808,9196296,576109,11341971,9244784⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_29_20 : dw_29_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_29_20 : checkF6List 4932 dw_29_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_29 (j : Fin 6583) (hlo : 4772 ≤ j.val) (hhi : j.val < 4937) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 4780 then
    exact checkF6List_sound_off f6_ok_29_0 (by omega) (by rw [dw_len_29_0]; omega)
  else
  if hc1 : j.val < 4788 then
    exact checkF6List_sound_off f6_ok_29_1 (by omega) (by rw [dw_len_29_1]; omega)
  else
  if hc2 : j.val < 4796 then
    exact checkF6List_sound_off f6_ok_29_2 (by omega) (by rw [dw_len_29_2]; omega)
  else
  if hc3 : j.val < 4804 then
    exact checkF6List_sound_off f6_ok_29_3 (by omega) (by rw [dw_len_29_3]; omega)
  else
  if hc4 : j.val < 4812 then
    exact checkF6List_sound_off f6_ok_29_4 (by omega) (by rw [dw_len_29_4]; omega)
  else
  if hc5 : j.val < 4820 then
    exact checkF6List_sound_off f6_ok_29_5 (by omega) (by rw [dw_len_29_5]; omega)
  else
  if hc6 : j.val < 4828 then
    exact checkF6List_sound_off f6_ok_29_6 (by omega) (by rw [dw_len_29_6]; omega)
  else
  if hc7 : j.val < 4836 then
    exact checkF6List_sound_off f6_ok_29_7 (by omega) (by rw [dw_len_29_7]; omega)
  else
  if hc8 : j.val < 4844 then
    exact checkF6List_sound_off f6_ok_29_8 (by omega) (by rw [dw_len_29_8]; omega)
  else
  if hc9 : j.val < 4852 then
    exact checkF6List_sound_off f6_ok_29_9 (by omega) (by rw [dw_len_29_9]; omega)
  else
  if hc10 : j.val < 4860 then
    exact checkF6List_sound_off f6_ok_29_10 (by omega) (by rw [dw_len_29_10]; omega)
  else
  if hc11 : j.val < 4868 then
    exact checkF6List_sound_off f6_ok_29_11 (by omega) (by rw [dw_len_29_11]; omega)
  else
  if hc12 : j.val < 4876 then
    exact checkF6List_sound_off f6_ok_29_12 (by omega) (by rw [dw_len_29_12]; omega)
  else
  if hc13 : j.val < 4884 then
    exact checkF6List_sound_off f6_ok_29_13 (by omega) (by rw [dw_len_29_13]; omega)
  else
  if hc14 : j.val < 4892 then
    exact checkF6List_sound_off f6_ok_29_14 (by omega) (by rw [dw_len_29_14]; omega)
  else
  if hc15 : j.val < 4900 then
    exact checkF6List_sound_off f6_ok_29_15 (by omega) (by rw [dw_len_29_15]; omega)
  else
  if hc16 : j.val < 4908 then
    exact checkF6List_sound_off f6_ok_29_16 (by omega) (by rw [dw_len_29_16]; omega)
  else
  if hc17 : j.val < 4916 then
    exact checkF6List_sound_off f6_ok_29_17 (by omega) (by rw [dw_len_29_17]; omega)
  else
  if hc18 : j.val < 4924 then
    exact checkF6List_sound_off f6_ok_29_18 (by omega) (by rw [dw_len_29_18]; omega)
  else
  if hc19 : j.val < 4932 then
    exact checkF6List_sound_off f6_ok_29_19 (by omega) (by rw [dw_len_29_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_29_20 (by omega) (by rw [dw_len_29_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_0 : List DelWit6 := [⟨9247452,9196787,9196275,8460990,11341972,9244784⟩, ⟨4634850,5637896,11636999,8934152,11341974,9244783⟩, ⟨4577481,11641097,838336,8934152,11341975,9244783⟩, ⟨5032607,4311817,838253,8934152,11341973,9244784⟩, ⟨6867733,11641098,9196296,8934152,11341974,9244784⟩, ⟨5032696,11641099,838361,8934152,11341975,9244784⟩, ⟨9018078,5265051,3167891,8934131,11341976,9244783⟩, ⟨5032635,645371,838336,576217,11341977,9244783⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_0 : dw_30_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_0 : checkF6List 4937 dw_30_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_1 : List DelWit6 := [⟨9247527,11641100,9196274,8934131,11341977,9244783⟩, ⟨9018080,11641101,8493758,8934131,11341976,9244784⟩, ⟨6867666,11641102,838361,576217,11341977,9244784⟩, ⟨9247528,11641103,9196275,8934131,11341977,9244784⟩, ⟨3057880,11404480,2214665,3540232,11341981,9244782⟩, ⟨3057888,11404481,11637002,3540232,11341982,9244782⟩, ⟨3057884,11404482,11637003,3540232,11341983,9244782⟩, ⟨2971760,874650,11637001,11604233,11341985,9244781⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_1 : dw_30_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_1 : checkF6List 4945 dw_30_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_2 : List DelWit6 := [⟨2971844,641733,2214665,11604233,11341984,9244782⟩, ⟨2971868,11404527,11637003,11604233,11341985,9244782⟩, ⟨2799843,11641095,3540744,2181897,11341979,9244783⟩, ⟨2742474,871104,11637001,2181897,11341980,9244783⟩, ⟨2968343,9196808,11637002,2181897,11341979,9244784⟩, ⟨2968314,871129,11637003,2181897,11341980,9244784⟩, ⟨4634802,4347527,2250375,11604234,11341981,9244783⟩, ⟨4634853,5637896,3540744,11604234,11341982,9244783⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_2 : dw_30_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_2 : checkF6List 4953 dw_30_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_3 : List DelWit6 := [⟨4577509,11641097,11637001,11604234,11341983,9244783⟩, ⟨4573977,4311817,2214665,11604234,11341981,9244784⟩, ⟨6871344,11641098,11637002,11604234,11341982,9244784⟩, ⟨4577580,11641099,11637003,11604234,11341983,9244784⟩, ⟨2742448,4347518,2250375,11604235,11341984,9244783⟩, ⟨2742496,645371,11637001,11604235,11341985,9244783⟩, ⟨2738943,641757,2214665,11604235,11341984,9244784⟩, ⟨2971944,11641102,11637003,11604235,11341985,9244784⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_3 : dw_30_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_3 : checkF6List 4961 dw_30_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_4 : List DelWit6 := [⟨10856717,5265050,3167899,11604236,11341988,9244781⟩, ⟨10856719,11641070,11637004,11604236,11341989,9244781⟩, ⟨2971837,641733,379613,350459,11341988,9244782⟩, ⟨2767662,11404528,11637005,11604236,11341988,9244782⟩, ⟨2971860,11404527,11637006,350459,11341989,9244782⟩, ⟨10856757,11404529,11637007,11604236,11341989,9244782⟩, ⟨3255010,5265043,3167899,11604237,11341986,9244783⟩, ⟨2968253,871104,383227,346845,11341987,9244783⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_4 : dw_30_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_4 : checkF6List 4969 dw_30_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_5 : List DelWit6 := [⟨3255081,9196786,11637004,11604237,11341987,9244783⟩, ⟨3255013,8497854,11637005,11604237,11341986,9244784⟩, ⟨2968276,871129,11637006,346845,11341987,9244784⟩, ⟨3255084,9196787,11637007,11604237,11341987,9244784⟩, ⟨4577451,4347518,2250366,11604238,11341988,9244783⟩, ⟨4609813,5265051,3167899,11604239,11341988,9244783⟩, ⟨4577494,645371,383227,11604238,11341989,9244783⟩, ⟨11057463,11641100,11637004,11604239,11341989,9244783⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_5 : dw_30_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_5 : checkF6List 4977 dw_30_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_6 : List DelWit6 := [⟨4573910,641757,379613,11604238,11341988,9244784⟩, ⟨4602672,11641101,11637005,11604239,11341988,9244784⟩, ⟨6871332,11641102,11637006,11604238,11341989,9244784⟩, ⟨6867772,11641103,11637007,11604239,11341989,9244784⟩, ⟨11641616,11641104,11637008,11604240,11341937,9244785⟩, ⟨11641617,11641105,11637009,11604241,11341937,9244785⟩, ⟨4577536,4315392,11568784,11568305,11341940,9244786⟩, ⟨11641618,11641106,11568785,11568306,11341940,9244786⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_6 : dw_30_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_6 : checkF6List 4985 dw_30_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_7 : List DelWit6 := [⟨11641619,11641107,11568786,9733298,11341940,9244786⟩, ⟨11641620,11641108,11568817,11568305,11341939,9244787⟩, ⟨11641621,11641109,11568818,11568306,11341939,9244787⟩, ⟨11641622,11641110,11568876,11568305,11341940,9244787⟩, ⟨11641623,11641111,11568877,9733298,11341940,9244787⟩, ⟨11641624,11641112,11637008,11568305,11341940,9244788⟩, ⟨11641625,11641113,11637009,11568306,11341940,9244788⟩, ⟨4577524,4315380,11568784,11568364,11341942,9244786⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_7 : dw_30_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_7 : checkF6List 4993 dw_30_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_8 : List DelWit6 := [⟨11641626,11641114,11568786,11568365,11341942,9244786⟩, ⟨11641627,11641115,11568876,11568364,11341942,9244787⟩, ⟨11641628,11641116,11568877,11568365,11341942,9244787⟩, ⟨4573911,4311767,9733776,11568364,11341941,9244788⟩, ⟨8967954,8935186,9733777,11568365,11341941,9244788⟩, ⟨11641629,11641117,11637008,11568364,11341942,9244788⟩, ⟨11641630,11641118,9802001,11568365,11341942,9244788⟩, ⟨4577486,4315342,11568784,11604240,11341942,9244789⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_8 : dw_30_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_8 : checkF6List 5001 dw_30_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_9 : List DelWit6 := [⟨11061011,11028243,11568785,11604241,11341942,9244789⟩, ⟨11061018,11028250,11568786,9769233,11341942,9244789⟩, ⟨11641631,11641119,11637008,11604240,11341942,9244790⟩, ⟨11641632,11641120,11637009,11604241,11341942,9244790⟩, ⟨4638480,4376195,2279043,11543210,11341943,9244791⟩, ⟨4638495,4376228,2279076,11543211,11341943,9244791⟩, ⟨4634911,4372720,2275568,11543210,11341944,9244791⟩, ⟨11641633,5523204,3426052,11543211,11341944,9244791⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_9 : dw_30_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_9 : checkF6List 5009 dw_30_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_10 : List DelWit6 := [⟨11641634,5523213,3426061,9708203,11341944,9244791⟩, ⟨4577567,4315392,2218240,11543210,11341945,9244791⟩, ⟨11412258,11641106,11637010,11543211,11341945,9244791⟩, ⟨11641635,11641107,11637011,9708203,11341945,9244791⟩, ⟨7742243,11641108,11637012,11543210,11341944,9244792⟩, ⟨11641636,11641109,11637013,11543211,11341944,9244792⟩, ⟨7512866,11641110,11637014,11543210,11341945,9244792⟩, ⟨9347876,11641111,11637015,9708203,11341945,9244792⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_10 : dw_30_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_10 : checkF6List 5017 dw_30_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_11 : List DelWit6 := [⟨7742241,11641112,11637016,11543210,11341945,9244793⟩, ⟨7742244,11641113,11637017,11543211,11341945,9244793⟩, ⟨2767596,4347514,2279043,11543215,11341946,9244791⟩, ⟨2774813,4347552,2250404,11543216,11341946,9244791⟩, ⟨2742557,4315380,2218240,11543215,11341947,9244791⟩, ⟨11641637,11641114,11637011,11543216,11341947,9244791⟩, ⟨2767630,4340419,2243312,11543215,11341946,9244792⟩, ⟨11641638,5265148,3168004,11543216,11341946,9244792⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_11 : dw_30_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_11 : checkF6List 5025 dw_30_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_12 : List DelWit6 := [⟨11641639,11641115,11637014,11543215,11341947,9244792⟩, ⟨11641640,11641116,11637015,11543216,11341947,9244792⟩, ⟨2738958,4311767,2214656,11543215,11341946,9244793⟩, ⟨11412263,8935186,9802002,11543216,11341946,9244793⟩, ⟨11412262,11641117,11637016,11543215,11341947,9244793⟩, ⟨11412264,11641118,9802009,11543216,11341947,9244793⟩, ⟨2742505,4376183,2279043,11600561,11341946,9244794⟩, ⟨2803483,4376221,2279076,11600562,11341946,9244794⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_12 : dw_30_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_12 : checkF6List 5033 dw_30_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_13 : List DelWit6 := [⟨2742533,4315342,2218240,11600561,11341947,9244794⟩, ⟨11641641,11028243,11637010,11600562,11341947,9244794⟩, ⟨11641642,11028250,11637011,9765554,11341947,9244794⟩, ⟨11641643,11641119,11637016,11600561,11341947,9244795⟩, ⟨11641644,11641120,11637017,11600562,11341947,9244795⟩, ⟨3488004,11028149,3426052,11539585,11341953,9244796⟩, ⟨11408658,11028159,3426061,11539586,11341953,9244796⟩, ⟨11408659,11028206,11637011,11539586,11341954,9244796⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_13 : dw_30_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_13 : checkF6List 5041 dw_30_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_14 : List DelWit6 := [⟨2767616,4340406,2243312,11539584,11341952,9244797⟩, ⟨7738646,8935127,3168013,11539585,11341952,9244797⟩, ⟨11408664,8935118,3168004,11539586,11341952,9244797⟩, ⟨7738643,6379776,11637012,11539584,11341953,9244797⟩, ⟨7738647,11612434,11637013,11539585,11341953,9244797⟩, ⟨11408665,11612435,9802005,11539586,11341953,9244797⟩, ⟨7738642,6379764,11637014,11539584,11341954,9244797⟩, ⟨7738649,11612442,11637015,11539586,11341954,9244797⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_14 : dw_30_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_14 : checkF6List 5049 dw_30_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_15 : List DelWit6 := [⟨2799901,5523143,2275568,11543210,11341951,9244798⟩, ⟨7742246,5523166,3426052,11543211,11341951,9244798⟩, ⟨7512871,11028194,3426061,9708203,11341951,9244798⟩, ⟨7742245,11612436,11637012,11543210,11341951,9244799⟩, ⟨7742248,11612437,11637013,11543211,11341951,9244799⟩, ⟨2799899,5523142,2275568,11543215,11341953,9244798⟩, ⟨11412265,11028195,3426061,11543216,11341953,9244798⟩, ⟨2742555,4315378,2218240,11543215,11341954,9244798⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_15 : dw_30_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_15 : checkF6List 5057 dw_30_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_16 : List DelWit6 := [⟨11412266,11028236,11637011,11543216,11341954,9244798⟩, ⟨2767621,4340412,2243312,11543215,11341952,9244799⟩, ⟨11412267,8935119,3168004,11543216,11341952,9244799⟩, ⟨7742250,11612438,11637012,11543215,11341953,9244799⟩, ⟨11412268,11612439,9802005,11543216,11341953,9244799⟩, ⟨7742249,11612443,11637014,11543215,11341954,9244799⟩, ⟨7742252,11612444,11637015,11543216,11341954,9244799⟩, ⟨2799874,4372665,2275568,11600561,11341953,9244800⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_16 : dw_30_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_16 : checkF6List 5065 dw_30_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_17 : List DelWit6 := [⟨11641645,11028176,3426052,11600562,11341953,9244800⟩, ⟨11641646,11028184,3426061,9765554,11341953,9244800⟩, ⟨2742530,4315339,2218240,11600561,11341954,9244800⟩, ⟨11412270,11028213,11637010,11600562,11341954,9244800⟩, ⟨11641647,11028225,11637011,9765554,11341954,9244800⟩, ⟨7742255,11612440,11637012,11600561,11341953,9244801⟩, ⟨11641648,11612441,11637013,11600562,11341953,9244801⟩, ⟨7512878,11612445,11637014,11600561,11341954,9244801⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_17 : dw_30_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_17 : checkF6List 5073 dw_30_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_18 : List DelWit6 := [⟨9347888,11612446,11637015,9765554,11341954,9244801⟩, ⟨7742253,11612447,11637016,11600561,11341954,9244802⟩, ⟨7742256,11612448,11637017,11600562,11341954,9244802⟩, ⟨4609816,4347552,2250400,11543274,11341955,9244791⟩, ⟨4577560,4315380,2218228,11543273,11341956,9244791⟩, ⟨11641649,11641114,11637018,11543274,11341956,9244791⟩, ⟨4602596,4340419,2243267,11543273,11341955,9244792⟩, ⟨4602667,5265148,3167996,11543274,11341955,9244792⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_18 : dw_30_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_18 : checkF6List 5081 dw_30_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_19 : List DelWit6 := [⟨6867757,11641115,11637019,11543273,11341956,9244792⟩, ⟨11641650,11641116,11637020,11543274,11341956,9244792⟩, ⟨4573924,4311767,2214615,11543273,11341955,9244793⟩, ⟨8960813,8935186,8673042,11543274,11341955,9244793⟩, ⟨4573995,11641117,11637021,11543273,11341956,9244793⟩, ⟨11412274,11641118,11637022,11543274,11341956,9244793⟩, ⟨4573931,4376186,2250362,11543275,11313274,9244794⟩, ⟨2742539,4315351,2218228,11543275,11313275,9244794⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_19 : dw_30_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_19 : checkF6List 5089 dw_30_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_30_20 : List DelWit6 := [⟨11641651,9806109,11637021,11543275,11313275,9244795⟩, ⟨2774806,4347549,2250400,11600621,11341955,9244794⟩, ⟨2742526,4315342,2218228,11600620,11341956,9244794⟩, ⟨11641652,11028250,11637018,11600621,11341956,9244794⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_30_20 : dw_30_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_30_20 : checkF6List 5097 dw_30_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_30 (j : Fin 6583) (hlo : 4937 ≤ j.val) (hhi : j.val < 5101) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 4945 then
    exact checkF6List_sound_off f6_ok_30_0 (by omega) (by rw [dw_len_30_0]; omega)
  else
  if hc1 : j.val < 4953 then
    exact checkF6List_sound_off f6_ok_30_1 (by omega) (by rw [dw_len_30_1]; omega)
  else
  if hc2 : j.val < 4961 then
    exact checkF6List_sound_off f6_ok_30_2 (by omega) (by rw [dw_len_30_2]; omega)
  else
  if hc3 : j.val < 4969 then
    exact checkF6List_sound_off f6_ok_30_3 (by omega) (by rw [dw_len_30_3]; omega)
  else
  if hc4 : j.val < 4977 then
    exact checkF6List_sound_off f6_ok_30_4 (by omega) (by rw [dw_len_30_4]; omega)
  else
  if hc5 : j.val < 4985 then
    exact checkF6List_sound_off f6_ok_30_5 (by omega) (by rw [dw_len_30_5]; omega)
  else
  if hc6 : j.val < 4993 then
    exact checkF6List_sound_off f6_ok_30_6 (by omega) (by rw [dw_len_30_6]; omega)
  else
  if hc7 : j.val < 5001 then
    exact checkF6List_sound_off f6_ok_30_7 (by omega) (by rw [dw_len_30_7]; omega)
  else
  if hc8 : j.val < 5009 then
    exact checkF6List_sound_off f6_ok_30_8 (by omega) (by rw [dw_len_30_8]; omega)
  else
  if hc9 : j.val < 5017 then
    exact checkF6List_sound_off f6_ok_30_9 (by omega) (by rw [dw_len_30_9]; omega)
  else
  if hc10 : j.val < 5025 then
    exact checkF6List_sound_off f6_ok_30_10 (by omega) (by rw [dw_len_30_10]; omega)
  else
  if hc11 : j.val < 5033 then
    exact checkF6List_sound_off f6_ok_30_11 (by omega) (by rw [dw_len_30_11]; omega)
  else
  if hc12 : j.val < 5041 then
    exact checkF6List_sound_off f6_ok_30_12 (by omega) (by rw [dw_len_30_12]; omega)
  else
  if hc13 : j.val < 5049 then
    exact checkF6List_sound_off f6_ok_30_13 (by omega) (by rw [dw_len_30_13]; omega)
  else
  if hc14 : j.val < 5057 then
    exact checkF6List_sound_off f6_ok_30_14 (by omega) (by rw [dw_len_30_14]; omega)
  else
  if hc15 : j.val < 5065 then
    exact checkF6List_sound_off f6_ok_30_15 (by omega) (by rw [dw_len_30_15]; omega)
  else
  if hc16 : j.val < 5073 then
    exact checkF6List_sound_off f6_ok_30_16 (by omega) (by rw [dw_len_30_16]; omega)
  else
  if hc17 : j.val < 5081 then
    exact checkF6List_sound_off f6_ok_30_17 (by omega) (by rw [dw_len_30_17]; omega)
  else
  if hc18 : j.val < 5089 then
    exact checkF6List_sound_off f6_ok_30_18 (by omega) (by rw [dw_len_30_18]; omega)
  else
  if hc19 : j.val < 5097 then
    exact checkF6List_sound_off f6_ok_30_19 (by omega) (by rw [dw_len_30_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_30_20 (by omega) (by rw [dw_len_30_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_0 : List DelWit6 := [⟨2738911,4311758,2214615,11600620,11341955,9244795⟩, ⟨8960814,8935187,8673042,11600621,11341955,9244795⟩, ⟨2968358,11641119,11637021,11600620,11341956,9244795⟩, ⟨11641653,9806112,11637022,11600621,11341956,9244795⟩, ⟨11408666,11028206,11637018,11539593,11341961,9244796⟩, ⟨2767575,4340406,2243267,11539592,11341960,9244797⟩, ⟨11408669,8935118,3167996,11539593,11341960,9244797⟩, ⟨6641938,6379764,11637019,11539592,11341961,9244797⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_0 : dw_31_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_0 : checkF6List 5101 dw_31_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_1 : List DelWit6 := [⟨11408670,11612442,11637020,11539593,11341961,9244797⟩, ⟨4602635,5265095,2243267,11539631,11341959,9244799⟩, ⟨11412275,5265118,3167996,11539632,11341959,9244799⟩, ⟨2742550,4315378,2218228,11543273,11341961,9244798⟩, ⟨11412276,11028236,11637018,11543274,11341961,9244798⟩, ⟨2767583,4340412,2243267,11543273,11341960,9244799⟩, ⟨3226406,8935119,3167996,11543274,11341960,9244799⟩, ⟨6867758,11612443,11637019,11543273,11341961,9244799⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_1 : dw_31_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_1 : checkF6List 5109 dw_31_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_2 : List DelWit6 := [⟨11412277,11612444,11637020,11543274,11341961,9244799⟩, ⟨2968263,645302,2218228,9704590,11341958,9244800⟩, ⟨9229588,11028224,11637018,9704591,11341958,9244800⟩, ⟨3226334,8935093,3167996,9704591,11341957,9244801⟩, ⟨6638306,6376151,11637019,9704590,11341958,9244801⟩, ⟨9229589,9196818,11637020,9704591,11341958,9244801⟩, ⟨8731362,8469183,8673042,9704591,11341957,9244802⟩, ⟨2968286,6376142,11637021,9704590,11341958,9244802⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_2 : dw_31_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_2 : checkF6List 5117 dw_31_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_3 : List DelWit6 := [⟨7394581,9196819,11637022,9704591,11341958,9244802⟩, ⟨4602634,5265094,2243267,11543275,11341959,9244801⟩, ⟨4573962,4311794,2214615,11543275,11341959,9244802⟩, ⟨2742521,4315339,2218228,11600620,11341961,9244800⟩, ⟨11641654,11028225,11637018,11600621,11341961,9244800⟩, ⟨2767579,4340409,2243267,11600620,11341960,9244801⟩, ⟨2767655,8935120,3167996,11600621,11341960,9244801⟩, ⟨6638377,11612445,11637019,11600620,11341961,9244801⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_3 : dw_31_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_3 : checkF6List 5125 dw_31_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_4 : List DelWit6 := [⟨11641655,11612446,11637020,11600621,11341961,9244801⟩, ⟨2738907,4311755,2214615,11600620,11341960,9244802⟩, ⟨8731433,8935157,8673042,11600621,11341960,9244802⟩, ⟨2738983,11612447,11637021,11600620,11341961,9244802⟩, ⟨11412279,9777440,11637022,11600621,11341961,9244802⟩, ⟨4638484,4376221,2279069,11604241,11341955,9244803⟩, ⟨4577493,4315342,2218190,11604240,11341956,9244803⟩, ⟨11057455,11028243,10766099,11604241,11341956,9244803⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_4 : dw_31_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_4 : checkF6List 5133 dw_31_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_5 : List DelWit6 := [⟨11057462,11028250,10766106,9769233,11341956,9244803⟩, ⟨6871329,11641119,11637023,11604240,11341956,9244804⟩, ⟨11641656,11641120,11637024,11604241,11341956,9244804⟩, ⟨10828003,10565823,10766099,11568273,11341961,9244805⟩, ⟨10828044,11028206,10766106,11568274,11341961,9244805⟩, ⟨2738876,641718,2214606,11568272,11341960,9244806⟩, ⟨11322646,8935168,8673050,11568273,11341960,9244806⟩, ⟨11322651,8935156,8673043,11568274,11341960,9244806⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_5 : dw_31_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_5 : checkF6List 5141 dw_31_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_6 : List DelWit6 := [⟨6641871,6379726,11637023,11568272,11341961,9244806⟩, ⟨11322647,11289875,11637024,11568273,11341961,9244806⟩, ⟨11322652,11289882,9802016,11568274,11341961,9244806⟩, ⟨4577533,4315378,2218190,11568364,11341961,9244807⟩, ⟨11641657,11028236,10766106,11568365,11341961,9244807⟩, ⟨2742483,4315339,2218190,11604240,11341961,9244808⟩, ⟨10828074,11028213,10766099,11604241,11341961,9244808⟩, ⟨10828084,11028225,10766106,9769233,11341961,9244808⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_6 : dw_31_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_6 : checkF6List 5149 dw_31_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_7 : List DelWit6 := [⟨6871330,11612447,11637023,11604240,11341961,9244809⟩, ⟨11641658,11612448,11637024,11604241,11341961,9244809⟩, ⟨11057358,11028174,10766005,11543179,11313291,9244810⟩, ⟨11057396,11028183,10766015,9704587,11313291,9244810⟩, ⟨11057408,11028224,10766062,9704587,7636107,9244810⟩, ⟨7684890,9777427,11579666,11543179,11313291,9244811⟩, ⟨11057359,11028175,10766005,11543183,11313295,9244810⟩, ⟨4602610,5265094,2243254,11543182,11313294,9244811⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_7 : dw_31_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_7 : checkF6List 5157 dw_31_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_8 : List DelWit6 := [⟨7684891,8935139,8672983,11543183,11313294,9244811⟩, ⟨6871308,9777430,6347008,11543182,11313295,9244811⟩, ⟨7684892,9777431,11579666,11543183,11313295,9244811⟩, ⟨11057360,11028176,10766005,11600529,11341969,9244810⟩, ⟨11057397,11028184,10766015,11600530,11341969,9244810⟩, ⟨11057409,11028225,10766062,11600530,11341970,9244810⟩, ⟨4602571,4340409,2243254,11600528,11341968,9244811⟩, ⟨7684893,8935128,8672983,11600529,11341968,9244811⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_8 : dw_31_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_8 : checkF6List 5165 dw_31_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_9 : List DelWit6 := [⟨11354911,8935120,8672974,11600530,11341968,9244811⟩, ⟨6871297,11612440,6347008,11600528,11341969,9244811⟩, ⟨7684894,11612441,11579666,11600529,11341969,9244811⟩, ⟨11354912,9777433,11579667,11600530,11341969,9244811⟩, ⟨6871285,11612445,6346996,11600528,11341970,9244811⟩, ⟨7684896,11612446,11579674,11600530,11341970,9244811⟩, ⟨4634904,5523143,3425991,11543210,11341965,9244812⟩, ⟨4638507,5523166,3426014,11543211,11341965,9244812⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_9 : dw_31_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_9 : checkF6List 5173 dw_31_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_10 : List DelWit6 := [⟨11061037,11028194,10766050,9708203,11341965,9244812⟩, ⟨7742257,11612436,11579668,11543210,11341965,9244813⟩, ⟨7742258,11612437,11579669,11543211,11341965,9244813⟩, ⟨2799894,5523142,3425991,11543215,11341967,9244812⟩, ⟨11061038,11028195,10766050,11543216,11341967,9244812⟩, ⟨2767614,4340412,3167943,11543215,11341966,9244813⟩, ⟨3233574,8935119,3167966,11543216,11341966,9244813⟩, ⟨7742260,11612438,11579668,11543215,11341967,9244813⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_10 : dw_31_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_10 : checkF6List 5181 dw_31_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_11 : List DelWit6 := [⟨7742261,11612439,9744661,11543216,11341967,9244813⟩, ⟨2799865,4372665,3425991,11600561,11341967,9244814⟩, ⟨2803495,11028176,3426014,11600562,11341967,9244814⟩, ⟨10831657,11028184,10766050,9765554,11341967,9244814⟩, ⟨7742262,11612440,11579668,11600561,11341967,9244815⟩, ⟨7742263,11612441,11579669,11600562,11341967,9244815⟩, ⟨4634900,5523142,3425990,11543273,11341969,9244812⟩, ⟨11061039,11028195,10766051,11543274,11341969,9244812⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_11 : dw_31_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_11 : checkF6List 5189 dw_31_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_12 : List DelWit6 := [⟨4577556,4315378,2218226,11543273,11341970,9244812⟩, ⟨11061046,11028236,10766092,11543274,11341970,9244812⟩, ⟨4602581,4340412,2243260,11543273,11341968,9244813⟩, ⟨8967969,8935119,8672975,11543274,11341968,9244813⟩, ⟨6867766,11612438,11579670,11543273,11341969,9244813⟩, ⟨11412280,11612439,11579671,11543274,11341969,9244813⟩, ⟨6867759,11612443,11579675,11543273,11341970,9244813⟩, ⟨7742264,11612444,11579676,11543274,11341970,9244813⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_12 : dw_31_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_12 : checkF6List 5197 dw_31_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_13 : List DelWit6 := [⟨2799869,4372668,3425990,11543275,11313295,9244814⟩, ⟨7742265,9777430,11579670,11543275,11313295,9244815⟩, ⟨2799863,4372665,3425990,11600620,11341969,9244814⟩, ⟨10831658,11028184,10766051,11600621,11341969,9244814⟩, ⟨2742519,4315339,2218226,11600620,11341970,9244814⟩, ⟨10831668,11028225,10766092,11600621,11341970,9244814⟩, ⟨2767571,4340409,2243260,11600620,11341968,9244815⟩, ⟨8967970,8935120,8672975,11600621,11341968,9244815⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_13 : dw_31_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_13 : checkF6List 5205 dw_31_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_14 : List DelWit6 := [⟨6638388,11612440,11579670,11600620,11341969,9244815⟩, ⟨11412282,9777433,11579671,11600621,11341969,9244815⟩, ⟨6638378,11612445,11579675,11600620,11341970,9244815⟩, ⟨7742266,11612446,11579676,11600621,11341970,9244815⟩, ⟨4634833,4372665,2275513,11604240,11341969,9244816⟩, ⟨11061027,11028176,10766032,11604241,11341969,9244816⟩, ⟨11061029,11028184,10766040,9769233,11341969,9244816⟩, ⟨4577489,4315339,2218187,11604240,11341970,9244816⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_14 : dw_31_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_14 : checkF6List 5213 dw_31_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_15 : List DelWit6 := [⟨11057445,11028213,10766069,11604241,11341970,9244816⟩, ⟨11061041,11028225,10766081,9769233,11341970,9244816⟩, ⟨6871345,11612440,11579672,11604240,11341969,9244817⟩, ⟨11641659,11612441,11579673,11604241,11341969,9244817⟩, ⟨6867749,11612445,11579677,11604240,11341970,9244817⟩, ⟨9347899,11612446,11579678,9769233,11341970,9244817⟩, ⟨6871331,11612447,11579679,11604240,11341970,9244818⟩, ⟨7742267,11612448,11579680,11604241,11341970,9244818⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_15 : dw_31_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_15 : checkF6List 5221 dw_31_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_16 : List DelWit6 := [⟨7674103,7619805,7619293,10557620,11341981,9244819⟩, ⟨11344148,11289825,11289313,11027134,11341981,9244819⟩, ⟨7674104,7619806,7619294,10557620,11341982,9244819⟩, ⟨11344149,11289826,11289314,11027134,11341982,9244819⟩, ⟨7674133,11289827,11289315,11027134,11341983,9244819⟩, ⟨11344081,11289806,11289294,10557620,11341981,9244820⟩, ⟨11344119,11289815,11289303,11027134,11341981,9244820⟩, ⟨11344082,11289807,11289295,10557620,11341982,9244820⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_16 : dw_31_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_16 : checkF6List 5229 dw_31_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_17 : List DelWit6 := [⟨7674066,11289808,11289296,10557620,11341983,9244820⟩, ⟨11344120,11289816,11289304,11027134,11341983,9244820⟩, ⟨7674109,11289865,7619293,11027125,11341984,9244819⟩, ⟨11344150,5265147,11289313,11027135,11341984,9244819⟩, ⟨11344151,11289868,11289315,11027135,11341985,9244819⟩, ⟨11344083,11289844,11289294,11027125,11341984,9244820⟩, ⟨11344121,11289856,11289303,11027135,11341984,9244820⟩, ⟨11344084,11289845,11289296,11027125,11341985,9244820⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_17 : dw_31_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_17 : checkF6List 5237 dw_31_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_18 : List DelWit6 := [⟨11344122,11289857,11289304,11027135,11341985,9244820⟩, ⟨5609716,4376226,2279064,5522141,11341978,9244821⟩, ⟨3255040,4347544,2250402,11027169,11341978,9244821⟩, ⟨5609721,9196769,10590388,5522141,11341979,9244821⟩, ⟨5609750,7361757,11289278,11027169,11341979,9244821⟩, ⟨5609726,9196759,11289269,5522141,11341980,9244821⟩, ⟨11114776,9196750,11289279,11027169,11341980,9244821⟩, ⟨3255067,9196734,7619293,5522141,11341978,9244822⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_18 : dw_31_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_18 : checkF6List 5245 dw_31_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_19 : List DelWit6 := [⟨3255042,8497844,11289313,11027169,11341978,9244822⟩, ⟨6986002,7361735,7619271,5522117,11341979,9244822⟩, ⟨6996777,9196770,7619294,5522141,11341979,9244822⟩, ⟨7684910,7361758,11289314,11027169,11341979,9244822⟩, ⟨3025668,6433468,7619270,5522117,11341980,9244822⟩, ⟨7684909,9196751,11289315,11027169,11341980,9244822⟩, ⟨3255069,9196735,11289294,5522141,11341978,9244823⟩, ⟨3255045,9196725,11289303,11027169,11341978,9244823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_19 : dw_31_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_19 : checkF6List 5253 dw_31_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_31_20 : List DelWit6 := [⟨5150972,7361734,6461628,5522117,11341979,9244823⟩, ⟨5620519,9196771,11289295,5522141,11341979,9244823⟩, ⟨5150966,6433465,6461625,5522117,11341980,9244823⟩, ⟨5161766,9196760,11289296,5522141,11341980,9244823⟩, ⟨11125547,9196752,11289304,11027169,11341980,9244823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_31_20 : dw_31_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_31_20 : checkF6List 5261 dw_31_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_31 (j : Fin 6583) (hlo : 5101 ≤ j.val) (hhi : j.val < 5266) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 5109 then
    exact checkF6List_sound_off f6_ok_31_0 (by omega) (by rw [dw_len_31_0]; omega)
  else
  if hc1 : j.val < 5117 then
    exact checkF6List_sound_off f6_ok_31_1 (by omega) (by rw [dw_len_31_1]; omega)
  else
  if hc2 : j.val < 5125 then
    exact checkF6List_sound_off f6_ok_31_2 (by omega) (by rw [dw_len_31_2]; omega)
  else
  if hc3 : j.val < 5133 then
    exact checkF6List_sound_off f6_ok_31_3 (by omega) (by rw [dw_len_31_3]; omega)
  else
  if hc4 : j.val < 5141 then
    exact checkF6List_sound_off f6_ok_31_4 (by omega) (by rw [dw_len_31_4]; omega)
  else
  if hc5 : j.val < 5149 then
    exact checkF6List_sound_off f6_ok_31_5 (by omega) (by rw [dw_len_31_5]; omega)
  else
  if hc6 : j.val < 5157 then
    exact checkF6List_sound_off f6_ok_31_6 (by omega) (by rw [dw_len_31_6]; omega)
  else
  if hc7 : j.val < 5165 then
    exact checkF6List_sound_off f6_ok_31_7 (by omega) (by rw [dw_len_31_7]; omega)
  else
  if hc8 : j.val < 5173 then
    exact checkF6List_sound_off f6_ok_31_8 (by omega) (by rw [dw_len_31_8]; omega)
  else
  if hc9 : j.val < 5181 then
    exact checkF6List_sound_off f6_ok_31_9 (by omega) (by rw [dw_len_31_9]; omega)
  else
  if hc10 : j.val < 5189 then
    exact checkF6List_sound_off f6_ok_31_10 (by omega) (by rw [dw_len_31_10]; omega)
  else
  if hc11 : j.val < 5197 then
    exact checkF6List_sound_off f6_ok_31_11 (by omega) (by rw [dw_len_31_11]; omega)
  else
  if hc12 : j.val < 5205 then
    exact checkF6List_sound_off f6_ok_31_12 (by omega) (by rw [dw_len_31_12]; omega)
  else
  if hc13 : j.val < 5213 then
    exact checkF6List_sound_off f6_ok_31_13 (by omega) (by rw [dw_len_31_13]; omega)
  else
  if hc14 : j.val < 5221 then
    exact checkF6List_sound_off f6_ok_31_14 (by omega) (by rw [dw_len_31_14]; omega)
  else
  if hc15 : j.val < 5229 then
    exact checkF6List_sound_off f6_ok_31_15 (by omega) (by rw [dw_len_31_15]; omega)
  else
  if hc16 : j.val < 5237 then
    exact checkF6List_sound_off f6_ok_31_16 (by omega) (by rw [dw_len_31_16]; omega)
  else
  if hc17 : j.val < 5245 then
    exact checkF6List_sound_off f6_ok_31_17 (by omega) (by rw [dw_len_31_17]; omega)
  else
  if hc18 : j.val < 5253 then
    exact checkF6List_sound_off f6_ok_31_18 (by omega) (by rw [dw_len_31_18]; omega)
  else
  if hc19 : j.val < 5261 then
    exact checkF6List_sound_off f6_ok_31_19 (by omega) (by rw [dw_len_31_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_31_20 (by omega) (by rw [dw_len_31_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_0 : List DelWit6 := [⟨5609717,4376228,2279064,5522142,11341981,9244821⟩, ⟨5609747,4347556,2250402,11027170,11341981,9244821⟩, ⟨5609722,5523204,10590388,5522142,11341982,9244821⟩, ⟨5609751,5523213,11289278,11027170,11341982,9244821⟩, ⟨5609727,11641106,11289269,5522142,11341983,9244821⟩, ⟨11114777,11641107,11289279,11027170,11341983,9244821⟩, ⟨5150995,4340464,7619269,5522119,11341981,9244822⟩, ⟨5161770,5265165,7619293,5522142,11341981,9244822⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_0 : dw_32_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_0 : checkF6List 5266 dw_32_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_1 : List DelWit6 := [⟨5620527,5265156,11289313,11027170,11341981,9244822⟩, ⟨6986009,11641108,7619271,5522119,11341982,9244822⟩, ⟨6996780,11641109,7619294,5522142,11341982,9244822⟩, ⟨11354928,9806101,11289314,11027170,11341982,9244822⟩, ⟨5150999,11641110,7619270,5522119,11341983,9244822⟩, ⟨7684912,11641111,11289315,11027170,11341983,9244822⟩, ⟨5150965,4311808,6461622,5522119,11341981,9244823⟩, ⟨5620517,9806099,11289294,5522142,11341981,9244823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_1 : dw_32_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_1 : checkF6List 5274 dw_32_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_2 : List DelWit6 := [⟨5620522,9806098,11289303,11027170,11341981,9244823⟩, ⟨5150975,9806102,6461628,5522119,11341982,9244823⟩, ⟨5620520,9806103,11289295,5522142,11341982,9244823⟩, ⟨5150970,11641112,6461625,5522119,11341983,9244823⟩, ⟨5161768,11641113,11289296,5522142,11341983,9244823⟩, ⟨11125548,9806105,11289304,11027170,11341983,9244823⟩, ⟨5609746,4347552,2250402,11027171,11341984,9244821⟩, ⟨5609753,11641114,11289279,11027171,11341985,9244821⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_2 : dw_32_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_2 : checkF6List 5282 dw_32_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_3 : List DelWit6 := [⟨2767629,4340419,7619269,5522118,11341984,9244822⟩, ⟨5161774,5265148,11289313,11027171,11341984,9244822⟩, ⟨6986005,11641115,7619270,5522118,11341985,9244822⟩, ⟨6996784,11641116,11289315,11027171,11341985,9244822⟩, ⟨5150963,4311767,6461622,5522118,11341984,9244823⟩, ⟨5620521,8935186,11289303,11027171,11341984,9244823⟩, ⟨5150968,11641117,6461625,5522118,11341985,9244823⟩, ⟨5620524,11641118,11289304,11027171,11341985,9244823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_3 : dw_32_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_3 : checkF6List 5290 dw_32_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_4 : List DelWit6 := [⟨5609678,4376218,2279064,11027150,11341978,9244824⟩, ⟨11114747,4347541,2250402,11027159,11341978,9244824⟩, ⟨5609683,5523195,10590388,11027150,11341979,9244824⟩, ⟨11114749,9196809,11289278,11027159,11341979,9244824⟩, ⟨11114709,9196800,11289269,11027150,11341980,9244824⟩, ⟨11114750,9196788,11289279,11027159,11341980,9244824⟩, ⟨8760095,9196782,11289294,11027150,11341978,9244825⟩, ⟨3255054,8497855,11289303,11027159,11341978,9244825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_4 : dw_32_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_4 : checkF6List 5298 dw_32_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_5 : List DelWit6 := [⟨6985935,6376178,6461628,4364470,11341979,9244825⟩, ⟨7684898,9196812,11289295,11027150,11341979,9244825⟩, ⟨6985932,6376139,6461625,4364470,11341980,9244825⟩, ⟨7684897,9196801,11289296,11027150,11341980,9244825⟩, ⟨11354918,9196789,11289304,11027159,11341980,9244825⟩, ⟨5609680,4376224,2279064,11027151,11341981,9244824⟩, ⟨5609684,5523196,10590388,11027151,11341982,9244824⟩, ⟨11114710,11028242,11289269,11027151,11341983,9244824⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_5 : dw_32_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_5 : checkF6List 5306 dw_32_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_6 : List DelWit6 := [⟨5150928,4311796,6461622,4364476,11341981,9244825⟩, ⟨5620515,9806106,11289294,11027151,11341981,9244825⟩, ⟨6985942,9806107,6461628,4364476,11341982,9244825⟩, ⟨11354916,9806108,11289295,11027151,11341982,9244825⟩, ⟨5150932,9806109,6461625,4364476,11341983,9244825⟩, ⟨7684900,9806110,11289296,11027151,11341983,9244825⟩, ⟨11114748,4347549,2250402,11027160,11341984,9244824⟩, ⟨5609686,11028243,11289269,11027152,11341985,9244824⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_6 : dw_32_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_6 : checkF6List 5314 dw_32_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_7 : List DelWit6 := [⟨11114751,11028250,11289279,11027160,11341985,9244824⟩, ⟨5150925,4311758,6461622,4364473,11341984,9244825⟩, ⟨5161762,8935194,11289294,11027152,11341984,9244825⟩, ⟨11354919,8935187,11289303,11027160,11341984,9244825⟩, ⟨6985938,11641119,6461625,4364473,11341985,9244825⟩, ⟨6996772,11641120,11289296,11027152,11341985,9244825⟩, ⟨11354920,9806112,11289304,11027160,11341985,9244825⟩, ⟨7674122,11289865,11289353,10557631,11341988,9244819⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_7 : dw_32_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_7 : checkF6List 5322 dw_32_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_8 : List DelWit6 := [⟨11344155,5265147,3167995,11027182,11341988,9244819⟩, ⟨11344156,11289868,11289356,11027182,11341989,9244819⟩, ⟨11344091,11289844,11289332,10557631,11341988,9244820⟩, ⟨11344130,11289856,11289344,11027182,11341988,9244820⟩, ⟨11344092,11289845,11289333,10557631,11341989,9244820⟩, ⟨11344131,11289857,11289345,11027182,11341989,9244820⟩, ⟨5609737,4376226,2279061,11027209,11341986,9244821⟩, ⟨5609739,9196759,10590399,11027209,11341987,9244821⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_8 : dw_32_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_8 : checkF6List 5330 dw_32_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_9 : List DelWit6 := [⟨11114781,9196750,11289326,3167483,11341987,9244821⟩, ⟨8760074,9196734,11289353,11027209,11341986,9244822⟩, ⟨3255003,8497844,3167995,3167483,11341986,9244822⟩, ⟨3025630,6433468,6346994,2239168,11341987,9244822⟩, ⟨3255079,9196751,11289356,3167483,11341987,9244822⟩, ⟨8760075,9196735,11289332,11027209,11341986,9244823⟩, ⟨3255007,9196725,11289344,3167483,11341986,9244823⟩, ⟨3025626,6433465,6346955,2239168,11341987,9244823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_9 : dw_32_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_9 : checkF6List 5338 dw_32_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_10 : List DelWit6 := [⟨11125555,9196760,11289333,11027209,11341987,9244823⟩, ⟨3025702,9196752,11289345,3167483,11341987,9244823⟩, ⟨4609810,4347552,2250394,11027212,11341988,9244821⟩, ⟨11114782,11641114,11289326,11027212,11341989,9244821⟩, ⟨4602594,4340419,2243264,4249842,11341988,9244822⟩, ⟨4602665,5265148,3167995,11027212,11341988,9244822⟩, ⟨6871317,11641115,6346994,4249842,11341989,9244822⟩, ⟨11354935,11641116,11289356,11027212,11341989,9244822⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_10 : dw_32_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_10 : checkF6List 5346 dw_32_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_11 : List DelWit6 := [⟨4573897,4311767,841910,4249842,11341988,9244823⟩, ⟨5290798,8935186,11289344,11027212,11341988,9244823⟩, ⟨5036280,11641117,6346955,4249842,11341989,9244823⟩, ⟨11125557,11641118,11289345,11027212,11341989,9244823⟩, ⟨11114719,9196800,10590399,11027188,11341987,9244824⟩, ⟨11114757,9196788,11289326,11027200,11341987,9244824⟩, ⟨8760078,9196782,11289332,11027188,11341986,9244825⟩, ⟨8760036,8497855,11289344,11027200,11341986,9244825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_11 : dw_32_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_11 : checkF6List 5354 dw_32_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_12 : List DelWit6 := [⟨6871226,6376139,6346955,579766,11341987,9244825⟩, ⟨11344166,9196801,11289333,11027188,11341987,9244825⟩, ⟨8760107,9196789,11289345,11027200,11341987,9244825⟩, ⟨11114756,4347549,2250394,11027201,11341988,9244824⟩, ⟨11114720,11028243,10590399,11027189,11341989,9244824⟩, ⟨11114758,11028250,11289326,11027201,11341989,9244824⟩, ⟨5036219,4311758,841910,4249803,11341988,9244825⟩, ⟨11344167,8935194,11289332,11027189,11341988,9244825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_12 : dw_32_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_12 : checkF6List 5362 dw_32_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_13 : List DelWit6 := [⟨5290797,8935187,11289344,11027201,11341988,9244825⟩, ⟨6871250,11641119,6346955,4249803,11341989,9244825⟩, ⟨11344168,11641120,11289333,11027189,11341989,9244825⟩, ⟨11354930,9806112,11289345,11027201,11341989,9244825⟩, ⟨3516698,4347554,2250404,3425549,11341981,9244826⟩, ⟨3516675,10594484,3426052,3425540,11341982,9244826⟩, ⟨3516700,11289790,3426061,3425549,11341982,9244826⟩, ⟨3516678,11289781,11637010,3425540,11341983,9244826⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_13 : dw_32_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_13 : checkF6List 5370 dw_32_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_14 : List DelWit6 := [⟨3516702,11289791,11637011,3425549,11341983,9244826⟩, ⟨3057946,7619781,2243312,2271472,11341981,9244827⟩, ⟨3065140,7619805,3168013,3425540,11341981,9244827⟩, ⟨3523894,11289825,3168004,3425549,11341981,9244827⟩, ⟨3057950,7619783,11637012,2271472,11341982,9244827⟩, ⟨3065141,7619806,11637013,3425540,11341982,9244827⟩, ⟨3523895,11289826,9802005,3425549,11341982,9244827⟩, ⟨3057948,7619782,11637014,2271472,11341983,9244827⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_14 : dw_32_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_14 : checkF6List 5378 dw_32_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_15 : List DelWit6 := [⟨3065143,11289827,11637015,3425549,11341983,9244827⟩, ⟨3057921,6465718,2214656,2271472,11341981,9244828⟩, ⟨3523889,11289806,9802003,3425540,11341981,9244828⟩, ⟨3523892,11289815,9802002,3425549,11341981,9244828⟩, ⟨3057926,6465724,9802006,2271472,11341982,9244828⟩, ⟨3523890,11289807,9802007,3425540,11341982,9244828⟩, ⟨3057923,6465721,11637016,2271472,11341983,9244828⟩, ⟨3065138,11289808,11637017,3425540,11341983,9244828⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_15 : dw_32_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_15 : checkF6List 5386 dw_32_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_16 : List DelWit6 := [⟨3523893,11289816,9802009,3425549,11341983,9244828⟩, ⟨2774810,4347546,2250404,11604243,11341984,9244826⟩, ⟨3516687,10594495,11637010,11604242,11341985,9244826⟩, ⟨10856736,11289838,11637011,11604243,11341985,9244826⟩, ⟨2767628,4340416,2243312,2185472,11341984,9244827⟩, ⟨3523897,11289865,3168013,11604242,11341984,9244827⟩, ⟨2767668,5265147,3168004,11604243,11341984,9244827⟩, ⟨2971932,6379762,11637014,2185472,11341985,9244827⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_16 : dw_32_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_16 : checkF6List 5394 dw_32_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_17 : List DelWit6 := [⟨10863930,11289868,11637015,11604243,11341985,9244827⟩, ⟨2971889,874678,2214656,2185472,11341984,9244828⟩, ⟨3516724,11289844,9802003,11604242,11341984,9244828⟩, ⟨3226422,11289856,9802002,11604243,11341984,9244828⟩, ⟨2971907,6379723,11637016,2185472,11341985,9244828⟩, ⟨3516725,11289845,11637017,11604242,11341985,9244828⟩, ⟨10863928,11289857,9802009,11604243,11341985,9244828⟩, ⟨4638496,4376228,2279076,11604245,11341981,9244829⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_17 : dw_32_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_17 : checkF6List 5402 dw_32_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_18 : List DelWit6 := [⟨4634912,4372720,2275568,11604244,11341982,9244829⟩, ⟨4638520,5523204,3426052,11604245,11341982,9244829⟩, ⟨4638522,5523213,3426061,9769237,11341982,9244829⟩, ⟨4577568,4315392,2218240,11604244,11341983,9244829⟩, ⟨4634938,11641106,11637010,11604245,11341983,9244829⟩, ⟨11061051,11641107,11637011,9769237,11341983,9244829⟩, ⟨6871355,11641108,11637012,11604244,11341982,9244830⟩, ⟨11641660,11641109,11637013,11604245,11341982,9244830⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_18 : dw_32_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_18 : checkF6List 5410 dw_32_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_19 : List DelWit6 := [⟨4574010,11641110,11637014,11604244,11341983,9244830⟩, ⟨9347900,11641111,11637015,9769237,11341983,9244830⟩, ⟨4577592,11641112,11637016,11604244,11341983,9244831⟩, ⟨7742268,11641113,11637017,11604245,11341983,9244831⟩, ⟨2774814,4347552,2250404,11604247,11341984,9244829⟩, ⟨2742558,4315380,2218240,11604246,11341985,9244829⟩, ⟨5556027,11641114,11637011,11604247,11341985,9244829⟩, ⟨2767631,4340419,2243312,11604246,11341984,9244830⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_19 : dw_32_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_19 : checkF6List 5418 dw_32_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_32_20 : List DelWit6 := [⟨2767669,5265148,3168004,11604247,11341984,9244830⟩, ⟨2968375,11641115,11637014,11604246,11341985,9244830⟩, ⟨9261884,11641116,11637015,11604247,11341985,9244830⟩, ⟨2738959,4311767,2214656,11604246,11341984,9244831⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_32_20 : dw_32_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_32_20 : checkF6List 5426 dw_32_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_32 (j : Fin 6583) (hlo : 5266 ≤ j.val) (hhi : j.val < 5430) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 5274 then
    exact checkF6List_sound_off f6_ok_32_0 (by omega) (by rw [dw_len_32_0]; omega)
  else
  if hc1 : j.val < 5282 then
    exact checkF6List_sound_off f6_ok_32_1 (by omega) (by rw [dw_len_32_1]; omega)
  else
  if hc2 : j.val < 5290 then
    exact checkF6List_sound_off f6_ok_32_2 (by omega) (by rw [dw_len_32_2]; omega)
  else
  if hc3 : j.val < 5298 then
    exact checkF6List_sound_off f6_ok_32_3 (by omega) (by rw [dw_len_32_3]; omega)
  else
  if hc4 : j.val < 5306 then
    exact checkF6List_sound_off f6_ok_32_4 (by omega) (by rw [dw_len_32_4]; omega)
  else
  if hc5 : j.val < 5314 then
    exact checkF6List_sound_off f6_ok_32_5 (by omega) (by rw [dw_len_32_5]; omega)
  else
  if hc6 : j.val < 5322 then
    exact checkF6List_sound_off f6_ok_32_6 (by omega) (by rw [dw_len_32_6]; omega)
  else
  if hc7 : j.val < 5330 then
    exact checkF6List_sound_off f6_ok_32_7 (by omega) (by rw [dw_len_32_7]; omega)
  else
  if hc8 : j.val < 5338 then
    exact checkF6List_sound_off f6_ok_32_8 (by omega) (by rw [dw_len_32_8]; omega)
  else
  if hc9 : j.val < 5346 then
    exact checkF6List_sound_off f6_ok_32_9 (by omega) (by rw [dw_len_32_9]; omega)
  else
  if hc10 : j.val < 5354 then
    exact checkF6List_sound_off f6_ok_32_10 (by omega) (by rw [dw_len_32_10]; omega)
  else
  if hc11 : j.val < 5362 then
    exact checkF6List_sound_off f6_ok_32_11 (by omega) (by rw [dw_len_32_11]; omega)
  else
  if hc12 : j.val < 5370 then
    exact checkF6List_sound_off f6_ok_32_12 (by omega) (by rw [dw_len_32_12]; omega)
  else
  if hc13 : j.val < 5378 then
    exact checkF6List_sound_off f6_ok_32_13 (by omega) (by rw [dw_len_32_13]; omega)
  else
  if hc14 : j.val < 5386 then
    exact checkF6List_sound_off f6_ok_32_14 (by omega) (by rw [dw_len_32_14]; omega)
  else
  if hc15 : j.val < 5394 then
    exact checkF6List_sound_off f6_ok_32_15 (by omega) (by rw [dw_len_32_15]; omega)
  else
  if hc16 : j.val < 5402 then
    exact checkF6List_sound_off f6_ok_32_16 (by omega) (by rw [dw_len_32_16]; omega)
  else
  if hc17 : j.val < 5410 then
    exact checkF6List_sound_off f6_ok_32_17 (by omega) (by rw [dw_len_32_17]; omega)
  else
  if hc18 : j.val < 5418 then
    exact checkF6List_sound_off f6_ok_32_18 (by omega) (by rw [dw_len_32_18]; omega)
  else
  if hc19 : j.val < 5426 then
    exact checkF6List_sound_off f6_ok_32_19 (by omega) (by rw [dw_len_32_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_32_20 (by omega) (by rw [dw_len_32_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_0 : List DelWit6 := [⟨3226423,8935186,9802002,11604247,11341984,9244831⟩, ⟨2738997,11641117,11637016,11604246,11341985,9244831⟩, ⟨7426876,11641118,9802009,11604247,11341985,9244831⟩, ⟨2803484,4376221,2279076,11604249,11341984,9244832⟩, ⟨2742534,4315342,2218240,11604248,11341985,9244832⟩, ⟨2799927,11028243,11637010,11604249,11341985,9244832⟩, ⟨10828090,11028250,11637011,9769241,11341985,9244832⟩, ⟨2971954,11641119,11637016,11604248,11341985,9244833⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_0 : dw_33_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_0 : checkF6List 5430 dw_33_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_1 : List DelWit6 := [⟨6996796,11641120,11637017,11604249,11341985,9244833⟩, ⟨3516704,11289838,11637018,11604250,11341989,9244826⟩, ⟨2767587,4340416,2243267,2185460,11341988,9244827⟩, ⟨2767658,5265147,3167996,11604250,11341988,9244827⟩, ⟨2971927,6379762,11637019,2185460,11341989,9244827⟩, ⟨3523898,11289868,11637020,11604250,11341989,9244827⟩, ⟨2738890,874678,2214615,2185460,11341988,9244828⟩, ⟨3226415,11289856,8673042,11604250,11341988,9244828⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_1 : dw_33_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_1 : checkF6List 5438 dw_33_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_2 : List DelWit6 := [⟨2971898,6379723,11637021,2185460,11341989,9244828⟩, ⟨3523896,11289857,11637022,11604250,11341989,9244828⟩, ⟨3025624,6433462,2218228,2239171,11341987,9244829⟩, ⟨3255077,9196750,11637018,3167484,11341987,9244829⟩, ⟨3255004,8497844,3167996,3167484,11341986,9244830⟩, ⟨3025632,6433468,11637019,2239171,11341987,9244830⟩, ⟨3255080,9196751,11637020,3167484,11341987,9244830⟩, ⟨3255008,9196725,8673042,3167484,11341986,9244831⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_2 : dw_33_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_2 : checkF6List 5446 dw_33_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_3 : List DelWit6 := [⟨3025628,6433465,11637021,2239171,11341987,9244831⟩, ⟨3025704,9196752,11637022,3167484,11341987,9244831⟩, ⟨4577561,4315380,2218228,11604251,11341989,9244829⟩, ⟨4638523,11641114,11637018,11604252,11341989,9244829⟩, ⟨4602597,4340419,2243267,11604251,11341988,9244830⟩, ⟨4602668,5265148,3167996,11604252,11341988,9244830⟩, ⟨6867760,11641115,11637019,11604251,11341989,9244830⟩, ⟨9247548,11641116,11637020,11604252,11341989,9244830⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_3 : dw_33_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_3 : checkF6List 5454 dw_33_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_4 : List DelWit6 := [⟨4573925,4311767,2214615,11604251,11341988,9244831⟩, ⟨8960816,8935186,8673042,11604252,11341988,9244831⟩, ⟨4573996,11641117,11637021,11604251,11341989,9244831⟩, ⟨7412540,11641118,11637022,11604252,11341989,9244831⟩, ⟨2968260,871094,2218228,2181847,11341987,9244832⟩, ⟨3255082,9196788,11637018,8672530,11341987,9244832⟩, ⟨8760037,8497855,8673042,8672530,11341986,9244833⟩, ⟨2968284,6376139,11637021,2181847,11341987,9244833⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_4 : dw_33_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_4 : checkF6List 5462 dw_33_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_5 : List DelWit6 := [⟨8760108,9196789,11637022,8672530,11341987,9244833⟩, ⟨2742527,4315342,2218228,11604253,11341989,9244832⟩, ⟨3488058,11028250,11637018,11604254,11341989,9244832⟩, ⟨2738912,4311758,2214615,11604253,11341988,9244833⟩, ⟨5290800,8935187,8673042,11604254,11341988,9244833⟩, ⟨2968360,11641119,11637021,11604253,11341989,9244833⟩, ⟨6953788,9806112,11637022,11604254,11341989,9244833⟩, ⟨3516645,10594495,10766099,10765587,11341989,9244834⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_5 : dw_33_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_5 : checkF6List 5470 dw_33_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_6 : List DelWit6 := [⟨10856719,11289838,10766106,10765594,11341989,9244834⟩, ⟨2971837,874678,2214606,2185422,11341988,9244835⟩, ⟨3516713,11289844,8673050,10765587,11341988,9244835⟩, ⟨2767662,11289856,8673043,10765594,11341988,9244835⟩, ⟨2971860,6379723,11637023,2185422,11341989,9244835⟩, ⟨3516716,11289845,11637024,10765587,11341989,9244835⟩, ⟨10856757,11289857,9802016,10765594,11341989,9244835⟩, ⟨4577494,4315342,2218190,11604255,11341989,9244836⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_6 : dw_33_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_6 : checkF6List 5478 dw_33_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_7 : List DelWit6 := [⟨4634928,11028243,10766099,11604256,11341989,9244836⟩, ⟨11057463,11028250,10766106,9769248,11341989,9244836⟩, ⟨6871332,11641119,11637023,11604255,11341989,9244837⟩, ⟨6871356,11641120,11637024,11604256,11341989,9244837⟩, ⟨4638480,4376336,2279184,11604134,11341990,9244838⟩, ⟨4638495,4376351,2279199,11604135,11341990,9244838⟩, ⟨11641633,11641121,11637025,11604135,11341991,9244838⟩, ⟨11641634,11641122,11637026,9769127,11341991,9244838⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_7 : dw_33_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_7 : checkF6List 5486 dw_33_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_8 : List DelWit6 := [⟨11641635,11641123,11637027,9769127,7671975,9244838⟩, ⟨11641636,11641124,11637028,11604135,11341991,9244839⟩, ⟨2767596,670444,2279184,11604136,11341992,9244838⟩, ⟨2774813,677661,2250527,11604137,11341992,9244838⟩, ⟨11641637,11641125,11637027,11604137,11341993,9244838⟩, ⟨2767630,670478,2243359,11604136,11341992,9244839⟩, ⟨11641638,11641126,9802017,11604137,11341992,9244839⟩, ⟨11641639,11641127,7508258,11604136,11341993,9244839⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_8 : dw_33_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_8 : checkF6List 5494 dw_33_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_9 : List DelWit6 := [⟨11641640,11641128,9343268,11604137,11341993,9244839⟩, ⟨2742505,645353,2279184,11604138,11341992,9244840⟩, ⟨2803483,706331,2279199,11604139,11341992,9244840⟩, ⟨2742533,645381,2218271,11604138,11341993,9244840⟩, ⟨11641641,11641129,11407650,11604139,11341993,9244840⟩, ⟨11641642,11641130,11637027,9769131,11341993,9244840⟩, ⟨11641643,11641131,7737633,11604138,11341993,9244841⟩, ⟨11641644,11641132,7737636,11604139,11341993,9244841⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_9 : dw_33_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_9 : checkF6List 5502 dw_33_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_10 : List DelWit6 := [⟨2803430,706278,2279184,11604138,11341994,9244842⟩, ⟨2803458,706306,2279199,11604139,11341994,9244842⟩, ⟨11641645,11641133,11637025,11604139,11341995,9244842⟩, ⟨11641646,11641134,11637026,9769131,11341995,9244842⟩, ⟨11641647,11641135,11637027,9769131,7671979,9244842⟩, ⟨11641648,11641136,11637028,11604139,11341995,9244843⟩, ⟨4602545,670444,408300,11604140,11341996,9244838⟩, ⟨4609816,677661,415517,11604141,11341996,9244838⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_10 : dw_33_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_10 : checkF6List 5510 dw_33_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_11 : List DelWit6 := [⟨11641649,11641125,11637029,11604141,11341997,9244838⟩, ⟨4602596,670478,408334,11604140,11341996,9244839⟩, ⟨4602667,11641126,11637030,11604141,11341996,9244839⟩, ⟨6867757,11641127,11637031,11604140,11341997,9244839⟩, ⟨11641650,11641128,11637032,11604141,11341997,9244839⟩, ⟨4573931,702700,408300,11604142,11313320,9244840⟩, ⟨2742539,645390,383261,11604142,11313321,9244840⟩, ⟨11641651,9347366,11407654,11604142,11313321,9244841⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_11 : dw_33_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_11 : checkF6List 5518 dw_33_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_12 : List DelWit6 := [⟨2738863,645353,408300,11604143,11341996,9244840⟩, ⟨2774806,677659,415517,11604144,11341996,9244840⟩, ⟨2742526,645381,383261,11604143,11341997,9244840⟩, ⟨11641652,11641130,11637029,11604144,11341997,9244840⟩, ⟨2738911,641797,379662,11604143,11341996,9244841⟩, ⟨8960814,9806121,11407655,11604144,11341996,9244841⟩, ⟨2968358,11641131,11407654,11604143,11341997,9244841⟩, ⟨11641653,9806124,11407656,11604144,11341997,9244841⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_12 : dw_33_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_12 : checkF6List 5526 dw_33_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_13 : List DelWit6 := [⟨2803432,706281,408300,11604142,11341998,9244842⟩, ⟨4602634,670491,408334,11604142,11341998,9244843⟩, ⟨2767532,706278,408300,11604143,11341999,9244842⟩, ⟨2774777,677634,415517,11604144,11341999,9244842⟩, ⟨11641654,11641135,11637029,11604144,11342000,9244842⟩, ⟨2767579,670466,408334,11604143,11341999,9244843⟩, ⟨2767655,9806125,11637030,11604144,11341999,9244843⟩, ⟨6638377,7512366,11637031,11604143,11342000,9244843⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_13 : dw_33_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_13 : checkF6List 5534 dw_33_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_14 : List DelWit6 := [⟨11641655,9347376,11637032,11604144,11342000,9244843⟩, ⟨4577450,645353,383209,11604145,11341996,9244844⟩, ⟨4638484,706331,444187,11604146,11341996,9244844⟩, ⟨4577493,645381,383237,11604145,11341997,9244844⟩, ⟨11057455,11641129,11637033,11604146,11341997,9244844⟩, ⟨11057462,11641130,11637034,9769138,11341997,9244844⟩, ⟨6871329,11641131,11637035,11604145,11341997,9244845⟩, ⟨11641656,11641132,11637036,11604146,11341997,9244845⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_14 : dw_33_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_14 : checkF6List 5542 dw_33_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_15 : List DelWit6 := [⟨4573870,677609,383209,11575471,11341999,9244846⟩, ⟨2774781,677637,415515,11575472,11341999,9244846⟩, ⟨11641657,11411754,11637034,11575472,11342000,9244846⟩, ⟨2742440,706278,383209,11604145,11341999,9244847⟩, ⟨2803447,706306,444187,11604146,11341999,9244847⟩, ⟨2742483,645378,383237,11604145,11342000,9244847⟩, ⟨10828074,11411758,11637033,11604146,11342000,9244847⟩, ⟨10828084,11641135,11637034,9769138,11342000,9244847⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_15 : dw_33_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_15 : checkF6List 5550 dw_33_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_16 : List DelWit6 := [⟨6871330,7741741,11637035,11604145,11342000,9244848⟩, ⟨11641658,7741744,11637036,11604146,11342000,9244848⟩, ⟨4638374,706278,444134,11604145,11342001,9244849⟩, ⟨4638417,706306,444162,11604146,11342001,9244849⟩, ⟨11061027,11641133,11637037,11604146,11342002,9244849⟩, ⟨11061029,11641134,11637038,9769138,11342002,9244849⟩, ⟨11061041,11641135,11637039,9769138,7671986,9244849⟩, ⟨11641659,11641136,11637040,11604146,11342002,9244850⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_16 : dw_33_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_16 : checkF6List 5558 dw_33_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_17 : List DelWit6 := [⟨11605713,11633873,11633361,11604177,11342003,9244851⟩, ⟨11605714,11633874,11633362,11604178,11342003,9244851⟩, ⟨11605751,11633875,11633363,11604177,11342004,9244851⟩, ⟨11605752,11633876,11633364,9769170,11342004,9244851⟩, ⟨11605780,11633877,11633365,11604177,11342004,9244852⟩, ⟨11605781,11633878,11633366,11604178,11342004,9244852⟩, ⟨11605753,11633913,11633363,11604179,11342005,9244851⟩, ⟨11605754,11633914,11633364,11604180,11342005,9244851⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_17 : dw_33_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_17 : checkF6List 5566 dw_33_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_18 : List DelWit6 := [⟨9770749,11633917,9798355,11604179,11109044,9244852⟩, ⟨11605782,11633918,11633365,11604179,11342005,9244852⟩, ⟨11605783,11633919,9798358,11604180,11342005,9244852⟩, ⟨11605784,11633944,11633365,11604181,11342005,9244853⟩, ⟨11605785,11633945,11633366,11604182,11342005,9244853⟩, ⟨5641974,11404492,11633356,11604172,11342010,9244854⟩, ⟨5641980,11404495,11633357,11604173,11342010,9244854⟩, ⟨3516676,11404493,11633359,11604172,11342011,9244854⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_18 : dw_33_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_18 : checkF6List 5574 dw_33_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_19 : List DelWit6 := [⟨11147026,11404496,11633360,11604173,11342011,9244854⟩, ⟨5412596,7734478,9798347,11604171,11342009,9244855⟩, ⟨5412606,7734483,9798349,11604172,11342009,9244855⟩, ⟨5412601,11404501,9798348,11604173,11342009,9244855⟩, ⟨3057949,7734480,11633361,11604171,11342010,9244855⟩, ⟨5649190,7734484,11633362,11604172,11342010,9244855⟩, ⟨5419815,11404502,9798354,11604173,11342010,9244855⟩, ⟨3057947,7734479,11633363,11604171,11342011,9244855⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_19 : dw_33_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_19 : checkF6List 5582 dw_33_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_33_20 : List DelWit6 := [⟨11154217,7734486,11633364,11604173,11342011,9244855⟩, ⟨3057920,7734475,9798350,11604171,11342009,9244856⟩, ⟨9082648,11404497,9798352,11604172,11342009,9244856⟩, ⟨5412630,11404499,9798351,11604173,11342009,9244856⟩, ⟨3057925,7734477,9798355,11604171,11342010,9244856⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_33_20 : dw_33_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_33_20 : checkF6List 5590 dw_33_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_33 (j : Fin 6583) (hlo : 5430 ≤ j.val) (hhi : j.val < 5595) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 5438 then
    exact checkF6List_sound_off f6_ok_33_0 (by omega) (by rw [dw_len_33_0]; omega)
  else
  if hc1 : j.val < 5446 then
    exact checkF6List_sound_off f6_ok_33_1 (by omega) (by rw [dw_len_33_1]; omega)
  else
  if hc2 : j.val < 5454 then
    exact checkF6List_sound_off f6_ok_33_2 (by omega) (by rw [dw_len_33_2]; omega)
  else
  if hc3 : j.val < 5462 then
    exact checkF6List_sound_off f6_ok_33_3 (by omega) (by rw [dw_len_33_3]; omega)
  else
  if hc4 : j.val < 5470 then
    exact checkF6List_sound_off f6_ok_33_4 (by omega) (by rw [dw_len_33_4]; omega)
  else
  if hc5 : j.val < 5478 then
    exact checkF6List_sound_off f6_ok_33_5 (by omega) (by rw [dw_len_33_5]; omega)
  else
  if hc6 : j.val < 5486 then
    exact checkF6List_sound_off f6_ok_33_6 (by omega) (by rw [dw_len_33_6]; omega)
  else
  if hc7 : j.val < 5494 then
    exact checkF6List_sound_off f6_ok_33_7 (by omega) (by rw [dw_len_33_7]; omega)
  else
  if hc8 : j.val < 5502 then
    exact checkF6List_sound_off f6_ok_33_8 (by omega) (by rw [dw_len_33_8]; omega)
  else
  if hc9 : j.val < 5510 then
    exact checkF6List_sound_off f6_ok_33_9 (by omega) (by rw [dw_len_33_9]; omega)
  else
  if hc10 : j.val < 5518 then
    exact checkF6List_sound_off f6_ok_33_10 (by omega) (by rw [dw_len_33_10]; omega)
  else
  if hc11 : j.val < 5526 then
    exact checkF6List_sound_off f6_ok_33_11 (by omega) (by rw [dw_len_33_11]; omega)
  else
  if hc12 : j.val < 5534 then
    exact checkF6List_sound_off f6_ok_33_12 (by omega) (by rw [dw_len_33_12]; omega)
  else
  if hc13 : j.val < 5542 then
    exact checkF6List_sound_off f6_ok_33_13 (by omega) (by rw [dw_len_33_13]; omega)
  else
  if hc14 : j.val < 5550 then
    exact checkF6List_sound_off f6_ok_33_14 (by omega) (by rw [dw_len_33_14]; omega)
  else
  if hc15 : j.val < 5558 then
    exact checkF6List_sound_off f6_ok_33_15 (by omega) (by rw [dw_len_33_15]; omega)
  else
  if hc16 : j.val < 5566 then
    exact checkF6List_sound_off f6_ok_33_16 (by omega) (by rw [dw_len_33_16]; omega)
  else
  if hc17 : j.val < 5574 then
    exact checkF6List_sound_off f6_ok_33_17 (by omega) (by rw [dw_len_33_17]; omega)
  else
  if hc18 : j.val < 5582 then
    exact checkF6List_sound_off f6_ok_33_18 (by omega) (by rw [dw_len_33_18]; omega)
  else
  if hc19 : j.val < 5590 then
    exact checkF6List_sound_off f6_ok_33_19 (by omega) (by rw [dw_len_33_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_33_20 (by omega) (by rw [dw_len_33_20]; omega)
end HknPort.CH96a.CertData
